(** The identity equivalence of [bool], typed in C2: the identity
    function, with the contraction of each of its homotopy fibers onto
    the fiber's centre; and the line of Glue types along it, in which
    coercion computes by the equation of [com] in Glue types.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (contractible types, homotopy fibers and
    equivalences, pp. 442–443), whose definitions [Equivalences.v]
    states, and §2.11 (Glue types and their Kan operation,
    pp. 447–449).

    The centre of the fiber over [b] is [(b, Λ_.b)]. Its path to an
    element [(t, p)], with [p : Path(t, b)] up to β, is
    [Λi.(q i, Λk.q' i k)], where [q' i k] composes in [bool] from [1]
    to [k] the tube [i = 0 ↦ j.b, i = 1 ↦ j.p j] on the base [b], and
    [q i] is [q' i 0]: as Cartesian cubes have no reversal of
    dimensions, [p] is turned around by composition.

    System: CartesianGlue. Layer: specification.
    Dependencies: CartesianGlue.Examples, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue Require Import Examples.
Import ListNotations.

(** * The terms *)

(** The identity function of [bool]. *)
Definition id_bool : tm := lam (var 0).

(** [q' i k], for the fiber's element [y] and point [b], the term
    indices 0 and 1; under the composition [j] is the dimension index
    0. *)
Definition sq_at (i k : dim) : tm :=
  hcom TBool d1 k (cor (ceq i d0) (ceq i d1))
    (tsplit (ceq (dshift_dim i) d0) (var 1) (ceq (dshift_dim i) d1)
       (papp (snd (var 0)) (dvar 0)))
    (var 1).

(** The centre of the fiber over the point [b], term index 0. *)
Definition centre : tm := pair (var 0) (plam (var 0)).

(** The contraction of the fiber over [b] onto its centre, with [i]
    and then [k] the dimension index 0. *)
Definition contraction : tm :=
  lam (plam (pair (sq_at (dvar 0) d0) (plam (sq_at (dvar 1) (dvar 0))))).

Definition id_equiv : tm := pair id_bool (lam (pair centre contraction)).

(** The homotopy fiber of the identity over the point [var n]. *)
Definition fib (n : nat) : ty :=
  TSigma TBool (TPath TBool (app id_bool (var 0)) (var n)).

(** * The identity function *)

Lemma id_bool_typed phi Gamma :
  wf_ctx phi Gamma -> has_ty phi Gamma id_bool (TPi TBool TBool).
Proof.
  intros HG; apply T_lam; [now apply W_bool |].
  apply var_at with TBool; [now apply C_cons, W_bool | constructor | reflexivity].
Qed.

Lemma id_bool_beta phi Gamma t :
  wf_ctx phi Gamma -> has_ty phi Gamma t TBool ->
  tm_eq phi Gamma (app id_bool t) t TBool.
Proof.
  intros HG Ht.
  exact (E_app_beta _ _ TBool TBool (var 0) t (W_bool _ _ HG)
    (var_at _ _ _ _ _ (C_cons _ _ _ HG (W_bool _ _ HG)) (in_here _ _) eq_refl) Ht).
Qed.

(** Well-formedness of types built from [bool], [Π], [Σ], paths and
    applications of the identity. *)
Ltac wf_id :=
  repeat (cbn [dshift_ctx map ty_dshift tm_dshift ty_dsubst1 tm_dsubst1 ty_dsubst
               tm_dsubst ty_subst1 ty_subst tm_subst scons fib];
  match goal with
  | |- wf_ctx _ [] => apply C_nil
  | |- wf_ctx _ (_ :: _) => apply C_cons
  | |- wf_ty _ _ TBool => apply W_bool
  | |- wf_ty _ _ (TPi _ _) => apply W_pi
  | |- wf_ty _ _ (TSigma _ _) => apply W_sigma
  | |- wf_ty _ _ (TPath _ _ _) => apply W_path
  | |- has_ty _ _ (var _) _ => eapply var_at; [| repeat constructor | reflexivity]
  | |- has_ty _ _ (app id_bool _) _ =>
      eapply app_at; [apply id_bool_typed | | reflexivity]
  | |- has_ty _ _ (app (lam (var 0)) _) _ =>
      eapply app_at; [apply id_bool_typed | | reflexivity]
  | |- has_ty _ _ (app _ _) _ => eapply app_at
  | |- _ = _ => reflexivity
  end).

(** * The square [q'] *)

(** A partial element agrees with its left side when its right side
    does. *)
Lemma split_same psi Gamma a b x y A :
  entails psi (cor a b) -> has_ty psi Gamma x A -> has_ty (a :: psi) Gamma x A ->
  has_ty psi Gamma (tsplit a x b y) A -> tm_eq (b :: psi) Gamma y x A ->
  tm_eq psi Gamma (tsplit a x b y) x A.
Proof.
  intros Hab Hx Hax Hs Hy. apply E_trans with (tsplit a x b x).
  - apply E_split; try (apply E_hyp; now left); [exact Hs | now apply E_refl | exact Hy].
  - now apply E_sym, E_split_eta.
Qed.

(** The context of the fiber's element and point. *)
Definition ctx_fib : list ty := [fib 1; TBool].

Lemma ctx_fib_wf psi : wf_ctx psi ctx_fib.
Proof. unfold ctx_fib, fib; wf_id. Qed.

Lemma snd_y_typed psi :
  has_ty psi ctx_fib (snd (var 0)) (TPath TBool (app id_bool (fst (var 0))) (var 1)).
Proof.
  exact (T_snd _ _ TBool (TPath TBool (app id_bool (var 0)) (var 2)) (var 0)
    (var_at _ _ _ _ _ (ctx_fib_wf psi) (in_here _ _) eq_refl)).
Qed.

Lemma b_typed psi : has_ty psi ctx_fib (var 1) TBool.
Proof. eapply var_at; [apply ctx_fib_wf | repeat constructor | reflexivity]. Qed.

(** The tube of [q'], at the line [r] of its composition. *)
Lemma tube_typed psi i r :
  entails psi (cor (ceq i d0) (ceq i d1)) ->
  has_ty psi ctx_fib (tsplit (ceq i d0) (var 1) (ceq i d1) (papp (snd (var 0)) r)) TBool.
Proof.
  intros Hi; apply T_split; [exact Hi | apply W_bool, ctx_fib_wf | apply b_typed
    | exact (T_papp _ _ _ _ _ _ _ (snd_y_typed _)) | apply tm_eq_absurd].
  - eapply entails_bot01; apply E_hyp; [right; now left | now left].
  - apply b_typed.
  - exact (T_papp _ _ _ _ _ _ _ (snd_y_typed _)).
Qed.

Lemma tube_end psi i :
  entails psi (cor (ceq i d0) (ceq i d1)) ->
  tm_eq psi ctx_fib (tsplit (ceq i d0) (var 1) (ceq i d1) (papp (snd (var 0)) d1))
    (var 1) TBool.
Proof.
  intros Hi; apply split_same; [exact Hi | apply b_typed | apply b_typed
    | now apply tube_typed | exact (E_papp1 _ _ _ _ _ _ (snd_y_typed _))].
Qed.

Lemma sq_at_typed psi i k : has_ty psi ctx_fib (sq_at i k) TBool.
Proof.
  unfold sq_at, hcom; destruct i; apply T_com; cbn;
    first [apply W_bool, ctx_fib_wf | apply b_typed
      | apply tube_typed, E_hyp | apply tube_end, E_hyp]; now left.
Qed.

(** Its sides: [q' i 1 ≡ b], [q' 0 k ≡ b] and [q' 1 k ≡ p k]. *)
Lemma sq_at_k1 psi i : tm_eq psi ctx_fib (sq_at i d1) (var 1) TBool.
Proof. exact (E_com_refl _ _ _ _ _ _ _ _ (sq_at_typed _ _ _) (Entailment.E_refl _ _)). Qed.

Lemma sq_at_i0 psi k : tm_eq psi ctx_fib (sq_at d0 k) (var 1) TBool.
Proof.
  eapply E_trans;
    [exact (E_com_tube _ _ _ _ _ _ _ _ (sq_at_typed _ _ _) (E_or_l _ _ _ (Entailment.E_refl _ _))) |].
  apply E_split_l; [apply tube_typed, E_or_l | ]; apply Entailment.E_refl.
Qed.

Lemma sq_at_i1 psi k :
  tm_eq psi ctx_fib (sq_at d1 k) (papp (snd (var 0)) k) TBool.
Proof.
  eapply E_trans;
    [exact (E_com_tube _ _ _ _ _ _ _ _ (sq_at_typed _ _ _) (E_or_r _ _ _ (Entailment.E_refl _ _))) |].
  apply E_split_r; [apply tube_typed, E_or_r | ]; apply Entailment.E_refl.
Qed.

(** [Λk.q' i k], a path from [q i] to [b]. *)
Lemma plam_sq_typed psi i :
  has_ty psi ctx_fib (plam (sq_at (dshift_dim i) (dvar 0)))
    (TPath TBool (app id_bool (sq_at i d0)) (var 1)).
Proof.
  destruct i; apply T_plam; cbn; first [apply sq_at_typed | apply sq_at_k1 | apply E_sym, id_bool_beta];
    first [apply ctx_fib_wf | apply sq_at_typed].
Qed.

(** [q 1 ≡ fst y]. *)
Lemma sq_at_fst psi : tm_eq psi ctx_fib (sq_at d1 d0) (fst (var 0)) TBool.
Proof.
  eapply E_trans; [apply sq_at_i1 |].
  eapply E_trans; [exact (E_papp0 _ _ _ _ _ _ (snd_y_typed _)) |].
  apply id_bool_beta; [apply ctx_fib_wf |].
  exact (T_fst _ _ _ _ _ (var_at _ _ _ _ _ (ctx_fib_wf psi) (in_here _ _) eq_refl)).
Qed.

(** * The centre and the contraction *)

Lemma centre_typed psi : has_ty psi [TBool] centre (fib 1).
Proof.
  unfold centre, fib. apply T_pair; [wf_id | wf_id | wf_id | apply T_plam; cbn].
  - wf_id.
  - apply E_sym, id_bool_beta; wf_id.
  - apply E_refl; wf_id.
Qed.

Lemma contraction_typed psi :
  has_ty psi [TBool] contraction
    (TPi (fib 1) (TPath (fib 2) (pair (var 1) (plam (var 1))) (var 0))).
Proof.
  unfold contraction. apply T_lam; [unfold fib; wf_id |].
  apply T_plam; cbn -[sq_at].
  - apply T_pair; [wf_id | unfold fib; wf_id | apply sq_at_typed
      | exact (plam_sq_typed _ (dvar 0))].
  - (* At [i = 0], the centre. *)
    change (tm_eq psi ctx_fib (pair (sq_at d0 d0) (plam (sq_at d0 (dvar 0))))
      (pair (var 1) (plam (var 1))) (fib 2)).
    apply E_pair; [apply W_bool, ctx_fib_wf | unfold ctx_fib, fib, id_bool; wf_id
      | apply sq_at_i0 |].
    apply E_plam; [exact (plam_sq_typed _ d0) | apply sq_at_i0].
  - (* At [i = 1], the element [y], by η for pairs and for paths. *)
    change (tm_eq psi ctx_fib (pair (sq_at d1 d0) (plam (sq_at d1 (dvar 0))))
      (var 0) (fib 2)).
    assert (Hy : has_ty psi ctx_fib (var 0) (fib 2))
      by exact (var_at _ _ _ _ _ (ctx_fib_wf psi) (in_here _ _) eq_refl).
    eapply E_trans; [| apply E_sym, E_pair_eta, Hy].
    apply E_pair; [apply W_bool, ctx_fib_wf | unfold ctx_fib, fib, id_bool; wf_id
      | apply sq_at_fst |].
    eapply E_trans; [apply E_plam; [exact (plam_sq_typed _ d1) | apply sq_at_i1] |].
    apply E_sym; eapply E_conv; [exact (E_path_eta _ _ _ _ _ _ (snd_y_typed _)) |].
    apply TE_path; [apply TE_refl, W_bool, ctx_fib_wf | | apply E_refl, b_typed].
    cbn -[sq_at].
    exact (E_app _ _ TBool TBool _ _ _ _ (E_refl _ _ _ _ (id_bool_typed _ _ (ctx_fib_wf _)))
      (E_sym _ _ _ _ _ (sq_at_fst _))).
Qed.

(** * Typing *)

Example id_equiv_typed phi : has_ty phi [] id_equiv (equiv TBool TBool).
Proof.
  unfold id_equiv, equiv, contractible, hfiber. apply T_pair; cbn.
  - wf_id.
  - wf_id.
  - apply id_bool_typed, C_nil.
  - apply T_lam; [wf_id |]. cbn.
    apply T_pair; [wf_id | wf_id | exact (centre_typed _) | exact (contraction_typed _)].
Qed.

(** * Glue along the identity equivalence *)

Lemma glue_id_typed phi a : wf_ty phi [] (TGlue a TBool id_equiv TBool).
Proof. apply W_glue; [wf_id | wf_id | apply id_equiv_typed]. Qed.

(** The line [z ↦ Glue (z = 0 ↦ (bool, id)) (bool)], and the coercion
    of [true] along it, computed by the equation of [com] in Glue
    types. *)
Definition ua_id : ty := TGlue (ceq (dvar 0) d0) TBool id_equiv TBool.

Example coe_ua_id_typed :
  has_ty [] [] (coe ua_id d0 d1 ttrue) (ty_dsubst1 d1 ua_id).
Proof.
  assert (Hface : forall phi, entails phi (ceq d0 d0) ->
    ty_eq phi [] TBool (ty_dsubst1 d0 ua_id)).
  { intros phi H; apply TE_sym, TE_glue_face; [apply glue_id_typed | exact H]. }
  apply T_com; [apply glue_id_typed | | |].
  - apply T_abort; [apply entails_head | apply glue_id_typed].
  - eapply T_conv; [apply T_true, C_nil | apply Hface, Entailment.E_refl].
  - apply tm_eq_absurd; [apply entails_head | apply T_abort; [apply entails_head | apply glue_id_typed] |].
    eapply T_conv; [apply T_true, C_nil | apply Hface, Entailment.E_refl].
Qed.

Example coe_ua_id_com :
  tm_eq [] [] (coe ua_id d0 d1 ttrue)
    (com_glue (ceq (dvar 0) d0) TBool id_equiv TBool d0 d1 cbot abort ttrue)
    (ty_dsubst1 d1 ua_id).
Proof. exact (E_com_glue _ _ _ _ _ _ _ _ _ _ _ coe_ua_id_typed). Qed.
