(** The typing of the right side of C1b's Kan equation of path types:
    the [com] under [Λx] in [com_path] has the premises of a [com] when
    the left side does, and [com_path] has the type of the left side.
    At a closed dimension [x], its line, cofibration, tube and base
    are those of the [com] in the line at [x], which is well typed, and
    its tube is an endpoint of the line where [x] is one.

    Source: Written here, for the equation of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.10 (p. 447). At the start
    of the composition the tube is the base: on [α] by the left side's
    agreement with its base, on [x = 0] and [x = 1] because the base is
    a path with the line's endpoints. At [x = 0] and [x = 1] the
    composition is its tube, so [com_path] has the endpoints of the
    left side's type. The parts at [x] are moved from C1b's
    GluingCom.v, since they mention no gluing. The proofs of the two
    theorems are LibCubical.ComPathTyping's, taken at this row's
    judgments.

    System: CartesianPaths. Layer: syntactic metatheory.
    Dependencies: CartesianPaths.KanTyping, CartesianInterval.Unify,
    CartesianInterval.Stages, LibCubical.ComPathTyping, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export KanTyping.
From Loquat.CartesianInterval Require Import Unify Stages.
From Loquat.LibCubical Require ComPathTyping.
Import ListNotations.

(** * The [com] under [Λx] and the type of [com_path]

    The theorems below are proved by LibCubical.ComPathTyping's, taken
    at C1a's and this row's syntax, judgments, definitions and rules:
    [gen x] applies the library's [x] to them. *)

Local Notation gen x := (x dim cof dvar d0 d1 dsubst dscons dshift dup
  dshift_dim dins1 dswap csubst cshift cshift_ctx csubst1 ceq cor entails
  cof_le entails_unifier
  ty tm ty_dsubst tm_dsubst ty_dshift tm_dshift ty_dsubst1 tm_dsubst1
  dshift_ctx TPath papp plam tsplit com com_path wf_ty has_ty ty_eq tm_eq
  kan_ok com_path_cof com_path_tube com_path_base
  (fun _ _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
  (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ => eq_refl)
  (fun _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ _ => eq_refl)
  (fun _ _ _ => eq_refl) (fun _ _ H => H)
  dsubst_shift_dim csubst1_shift map_csubst_id E_hyp Entailment.E_refl
  E_or_l E_or_r unifier_pin0 dswap_dscons_shift dins1_dscons_shift
  dvar0_dup_dshift dup_dshift_dscons dshift_dscons dup_dscons_swap
  dup_dscons2 dins1_dscons2
  (fun _ => eq_refl) (fun _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ _ => eq_refl) (fun _ => eq_refl) (fun _ _ _ _ => eq_refl)
  (fun _ _ _ _ _ _ _ => eq_refl) (fun _ _ _ _ _ _ _ _ => eq_refl)
  (fun _ => eq_refl) (fun _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ _ _ _ _ => eq_refl) (fun _ => eq_refl)
  ty_dsubst_ext tm_dsubst_ext ty_dsubst_comp tm_dsubst_comp dctx_id
  ty_dsubst_dsubst1 ty_dsubst_id
  T_papp (fun phi Gamma A t a0 a1 _ => T_plam phi Gamma A t a0 a1)
  TE_sym E_trans E_com_tube wf_ty_dsubst1 has_ty_dsubst1
  has_ty_dshift (proj2 (proj2 (proj2 (proj2 judg_dsubst)))) ty_eq_dsubst_conv
  wf_ty_incl tm_eq_cof_le wf_path_inv split3_eq has_ty_kan ctx_dsubst_shift2
  com_path_parts com_path_tube_typed).

Theorem kan_ok_path_body phi Gamma A a0 a1 r r' a t b :
  kan_ok phi Gamma (TPath A a0 a1) r r' a t b ->
  kan_ok (cshift_ctx phi) (dshift_ctx Gamma) (ty_dsubst dswap A)
    (dshift_dim r) (dshift_dim r') (com_path_cof a)
    (com_path_tube a0 a1 a t) (com_path_base b).
Proof. apply (gen LibCubical.ComPathTyping.kan_ok_path_body). Qed.

Theorem has_ty_com_path phi Gamma A a0 a1 r r' a t b :
  kan_ok phi Gamma (TPath A a0 a1) r r' a t b ->
  has_ty phi Gamma (com_path A a0 a1 r r' a t b)
    (ty_dsubst1 r' (TPath A a0 a1)).
Proof. apply (gen LibCubical.ComPathTyping.has_ty_com_path). Qed.

(** * The parts of [com_path] at [x] *)

(** The line of [com_path] at [x], after a substitution [θ] of the
    direction and the dimensions. *)
Lemma ty_line_swap th x B :
  ty_dsubst th (ty_dsubst (dup (dscons x dvar)) (ty_dsubst dswap B))
  = ty_dsubst1 (dsubst th (dshift_dim x)) (ty_dsubst (dup th) B).
Proof.
  unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [|[|n]]; cbn;
    try reflexivity; symmetry; apply dsubst_shift_dim.
Qed.

Lemma cof_com_path x a :
  csubst (dscons x dvar) (com_path_cof a) = cor a (cor (ceq x d0) (ceq x d1)).
Proof.
  unfold com_path_cof; cbn [csubst].
  change (csubst (dscons x dvar) (cshift a)) with (csubst1 x (cshift a)).
  now rewrite csubst1_shift.
Qed.

Lemma tube_com_path x a0 a1 a t :
  tm_dsubst (dup (dscons x dvar)) (com_path_tube a0 a1 a t)
  = tsplit (cshift a) (papp t (dshift_dim x))
      (cor (ceq (dshift_dim x) d0) (ceq (dshift_dim x) d1))
      (tsplit (ceq (dshift_dim x) d0) a0 (ceq (dshift_dim x) d1) a1).
Proof.
  unfold com_path_tube; cbn [tm_dsubst csubst]; rewrite !tm_dsubst_dup_ins1, csubst_up_shift.
  change (csubst (dscons x dvar) (cshift a)) with (csubst1 x (cshift a)).
  now rewrite csubst1_shift.
Qed.

Lemma base_com_path x b : tm_dsubst (dscons x dvar) (com_path_base b) = papp b x.
Proof.
  unfold com_path_base; cbn [tm_dsubst dsubst dscons].
  change (tm_dsubst (dscons x dvar) (tm_dshift b)) with (tm_dsubst1 x (tm_dshift b)).
  now rewrite tm_dsubst1_shift.
Qed.

(** The [com] of [com_path] at [x] is well typed. *)
Lemma kan_ok_com_path Delta B a0 a1 r r' a t b x :
  kan_ok [] Delta (TPath B a0 a1) r r' a t b ->
  kan_ok [] Delta (ty_dsubst (dup (dscons x dvar)) (ty_dsubst dswap B)) r r'
    (cor a (cor (ceq x d0) (ceq x d1)))
    (tsplit (cshift a) (papp t (dshift_dim x))
       (cor (ceq (dshift_dim x) d0) (ceq (dshift_dim x) d1))
       (tsplit (ceq (dshift_dim x) d0) a0 (ceq (dshift_dim x) d1) a1))
    (papp b x).
Proof.
  intros HK; pose proof (kan_ok_dsubst (dscons x dvar) _ _ _ _ _ _ _ _
    (kan_ok_path_body _ _ _ _ _ _ _ _ _ _ HK)) as K.
  cbn [cshift_ctx map] in K.
  rewrite !dsubst_shift_dim, cof_com_path, tube_com_path, base_com_path in K.
  rewrite dctx_dscons_dshift, dctx_id in K; exact K.
Qed.

(** Its tube is an endpoint of the line where [x] is one. *)
Lemma tube_com_path_ends Delta B a0 a1 a t x :
  wf_ty [] (dshift_ctx Delta) (TPath B a0 a1) ->
  has_ty [cshift a] (dshift_ctx Delta) t (TPath B a0 a1) ->
  forall c e, (c = d0 /\ e = a0) \/ (c = d1 /\ e = a1) ->
  tm_eq [ceq (dshift_dim x) c; cshift (cor a (cor (ceq x d0) (ceq x d1)))] (dshift_ctx Delta)
    (tsplit (cshift a) (papp t (dshift_dim x))
       (cor (ceq (dshift_dim x) d0) (ceq (dshift_dim x) d1))
       (tsplit (ceq (dshift_dim x) d0) a0 (ceq (dshift_dim x) d1) a1))
    e (ty_dsubst (dup (dscons x dvar)) (ty_dsubst dswap B)).
Proof.
  intros HP Ht c e Hce.
  destruct (com_path_tube_typed [] Delta B a0 a1 a t HP Ht) as (_ & _ & E0 & E1).
  set (tx := tsplit (cshift a) (papp t (dshift_dim x))
    (cor (ceq (dshift_dim x) d0) (ceq (dshift_dim x) d1))
    (tsplit (ceq (dshift_dim x) d0) a0 (ceq (dshift_dim x) d1) a1)).
  assert (G : forall c' e', dsubst (dup (dscons x dvar)) c' = c' ->
    tm_eq (ceq (dvar 1) c' :: cshift (com_path_cof a) :: cshift_ctx (cshift_ctx []))
      (dshift_ctx (dshift_ctx Delta)) (com_path_tube a0 a1 a t) (tm_dsubst dins1 e')
      (ty_dsubst dswap B) ->
    tm_eq [ceq (dshift_dim x) c'; cshift (cor a (cor (ceq x d0) (ceq x d1)))]
      (dshift_ctx Delta) tx e' (ty_dsubst (dup (dscons x dvar)) (ty_dsubst dswap B))).
  { intros c' e' Hc E.
    pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ E (dup (dscons x dvar)))
      as E'.
    cbn [map cshift_ctx csubst] in E'.
    rewrite Hc, csubst_up_shift, cof_com_path, tube_com_path, tm_dsubst_dup_ins1 in E'.
    rewrite <- dshift_ctx_dsubst, dctx_dscons_dshift, dctx_id in E'; exact E'. }
  destruct Hce as [[-> ->] | [-> ->]]; apply G; auto.
Qed.
