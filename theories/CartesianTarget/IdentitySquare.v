(** The square of the contraction of the fibers of the identity of
    any type of C5, typed: the identity function, and the square [q']
    with its sides, in any context in which the fiber's point and
    element have the types [fib_ctx] states, so that one lemma serves
    the contexts weakened by the dimensions of the contraction
    (IdentityTyping.v); the laws of [is_equiv] under single
    substitution, which the row of IsEquivTyping.v takes; and the
    homotopy fiber of the identity [fibX] with its laws, which the row
    of IdentityTyping.v takes, and the laws of the identity
    equivalence's types, which the row of IdentityEquivTyping.v takes,
    both moved from IdentityTyping.v on 2026-11-13.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (contractible types, homotopy fibers and
    equivalences, pp. 442–443); C4's [IdentitySquare.v]
    (CartesianUniverses), whose statements hold unchanged
    over C5's judgments; and C3's [IdentityFibers.v] (CartesianCircle),
    whose typing at [bool] these lemmas state at any type, where C3's
    lemmas compute their types.

    The proofs are LibCubical.IdentitySquare's, taken at this row's judgments; the
    row keeps the laws of its syntax that the library takes.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export EquivTyping.
From Loquat.LibCubical Require IdentitySquare.
Import ListNotations.

(** * Laws of this row's syntax, which the library takes *)

Lemma ty_subst1_shift u A : ty_subst1 u (ty_ren S A) = A.
Proof.
  unfold ty_subst1; rewrite ty_subst_ren; transitivity (ty_subst var A);
    [now apply ty_subst_ext | apply ty_subst_id].
Qed.

Lemma has_ty_at phi Gamma t A B : has_ty phi Gamma t A -> A = B -> has_ty phi Gamma t B.
Proof. now intros H <-. Qed.

Lemma tm_eq_at phi Gamma t u A B :
  tm_eq phi Gamma t u A -> A = B -> tm_eq phi Gamma t u B.
Proof. now intros H <-. Qed.

(** [fib_ctx ψ Δ A]: in [Δ], the fiber's point [b], index 1, is in [A],
    and its element [y], index 0, has a first projection in [A] and a
    second from the identity at it to [b]. *)
Definition fib_ctx (psi : list cof) (Delta : list ty) (A : ty) : Prop :=
  wf_ty psi Delta A /\ has_ty psi Delta (var 1) A /\ has_ty psi Delta (fst (var 0)) A /\
  has_ty psi Delta (snd (var 0)) (TPath (ty_dshift A) (app id_fun (fst (var 0))) (var 1)).

Lemma fib_ctx_dshift psi Delta A :
  fib_ctx psi Delta A -> fib_ctx (cshift_ctx psi) (dshift_ctx Delta) (ty_dshift A).
Proof.
  intros (HA & Hb & Hf & Hy); repeat split.
  - exact (wf_ty_dshift _ _ _ HA).
  - exact (has_ty_dshift _ _ _ _ Hb).
  - exact (has_ty_dshift _ _ _ _ Hf).
  - eapply has_ty_at; [exact (has_ty_dshift _ _ _ _ Hy) |].
    cbn [ty_dshift ty_dsubst]; now rewrite ty_dsubst_up_shift.
Qed.

Lemma tm_dsubst1_tube i k :
  tm_dsubst1 k (tsplit (ceq (dshift_dim i) d0) (var 1) (ceq (dshift_dim i) d1)
    (papp (snd (var 0)) (dvar 0))) =
  tsplit (ceq i d0) (var 1) (ceq i d1) (papp (snd (var 0)) k).
Proof. now destruct i. Qed.

Lemma tm_dsubst1_sq_at_shift r A i :
  tm_dsubst1 r (sq_at (ty_dshift A) (dshift_dim i) (dvar 0)) = sq_at A i r.
Proof.
  unfold tm_dsubst1; rewrite tm_dsubst_sq_at, dsubst_shift_dim; cbn.
  f_equal; apply ty_dsubst1_shift.
Qed.

(** The lemmas below are LibCubical.IdentitySquare's, taken at C1a's
    and this row's syntax, judgments, definitions and rules: [gen x]
    applies the library's [x] to them. *)

Local Notation gen x := (x dim cof dvar d0 d1 dshift_dim ceq cor cbot cshift cshift_ctx entails
  ty tm ty_dsubst1 tm_dsubst1 ty_dshift dshift_ctx ty_ren ty_subst1 tm_subst1 TPi TPath
  var lam snd fst plam app papp abort tsplit com hcom id_fun sq_at in_ctx wf_ctx wf_ty has_ty tm_eq
  (fun _ => eq_refl) (fun _ _ _ _ _ _ => eq_refl) eq_refl (fun _ => eq_refl) (fun _ _ _ => eq_refl)
  ty_subst1_shift ty_dsubst1_shift tm_dsubst1_tube tm_dsubst1_sq_at_shift
  CartesianInterval_Conj.Entailment.E_hyp E_or_l E_or_r CartesianInterval_Conj.Entailment.E_refl entails_bot01
  in_here C_cons T_var T_lam T_plam T_papp T_com T_split Typing.E_refl E_sym E_trans
  E_split E_split_eta E_split_l E_split_r E_app_beta E_papp0 E_papp1 E_com_refl E_com_tube
  Typing.E_absurd
  wf_ty_wf_ctx wf_ty_weaken wf_ty_cof_cons has_ty_cof_weaken wf_ty_dshift
  has_ty_at tm_eq_at fib_ctx_dshift).

(** Under [0 = 1] any two terms of a type are equal. *)
Lemma tm_eq_absurd phi Gamma t u A :
  entails phi cbot -> has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  tm_eq phi Gamma t u A.
Proof. apply (gen LibCubical.IdentitySquare.tm_eq_absurd). Qed.

(** * The identity function *)

Lemma id_fun_typed phi Gamma A :
  wf_ty phi Gamma A -> has_ty phi Gamma id_fun (TPi A (ty_ren S A)).
Proof. apply (gen LibCubical.IdentitySquare.id_fun_typed). Qed.

Lemma id_fun_beta phi Gamma A t :
  wf_ty phi Gamma A -> has_ty phi Gamma t A -> tm_eq phi Gamma (app id_fun t) t A.
Proof. apply (gen LibCubical.IdentitySquare.id_fun_beta). Qed.

(** * The square [q'] *)

Lemma fib_ctx_cof psi a Delta A : fib_ctx psi Delta A -> fib_ctx (a :: psi) Delta A.
Proof. apply (gen LibCubical.IdentitySquare.fib_ctx_cof). Qed.

(** A partial element agrees with its left side when its right side
    does. *)
Lemma split_same psi Gamma a b x y A :
  entails psi (cor a b) -> has_ty psi Gamma x A -> has_ty (a :: psi) Gamma x A ->
  has_ty psi Gamma (tsplit a x b y) A -> tm_eq (b :: psi) Gamma y x A ->
  tm_eq psi Gamma (tsplit a x b y) x A.
Proof. apply (gen LibCubical.IdentitySquare.split_same). Qed.

Lemma papp_y_typed psi Delta A r :
  fib_ctx psi Delta A -> has_ty psi Delta (papp (snd (var 0)) r) A.
Proof. apply (gen LibCubical.IdentitySquare.papp_y_typed). Qed.

(** The tube of [q'], at the line [r] of its composition. *)
Lemma tube_typed psi Delta A i r :
  fib_ctx psi Delta A -> entails psi (cor (ceq i d0) (ceq i d1)) ->
  has_ty psi Delta (tsplit (ceq i d0) (var 1) (ceq i d1) (papp (snd (var 0)) r)) A.
Proof. apply (gen LibCubical.IdentitySquare.tube_typed). Qed.

Lemma tube_end psi Delta A i :
  fib_ctx psi Delta A -> entails psi (cor (ceq i d0) (ceq i d1)) ->
  tm_eq psi Delta (tsplit (ceq i d0) (var 1) (ceq i d1) (papp (snd (var 0)) d1))
    (var 1) A.
Proof. apply (gen LibCubical.IdentitySquare.tube_end). Qed.

Lemma sq_at_typed psi Delta A i k :
  fib_ctx psi Delta A -> has_ty psi Delta (sq_at A i k) A.
Proof. apply (gen LibCubical.IdentitySquare.sq_at_typed). Qed.

(** Its sides: [q' i 1 ≡ b], [q' 0 k ≡ b] and [q' 1 k ≡ p k]. *)
Lemma sq_at_k1 psi Delta A i :
  fib_ctx psi Delta A -> tm_eq psi Delta (sq_at A i d1) (var 1) A.
Proof. apply (gen LibCubical.IdentitySquare.sq_at_k1). Qed.

Lemma sq_at_i0 psi Delta A k :
  fib_ctx psi Delta A -> tm_eq psi Delta (sq_at A d0 k) (var 1) A.
Proof. apply (gen LibCubical.IdentitySquare.sq_at_i0). Qed.

Lemma sq_at_i1 psi Delta A k :
  fib_ctx psi Delta A -> tm_eq psi Delta (sq_at A d1 k) (papp (snd (var 0)) k) A.
Proof. apply (gen LibCubical.IdentitySquare.sq_at_i1). Qed.

(** [Λk.q' i k], a path from [q i] to [b]. *)
Lemma plam_sq_typed psi Delta A i :
  fib_ctx psi Delta A ->
  has_ty psi Delta (plam (sq_at (ty_dshift A) (dshift_dim i) (dvar 0)))
    (TPath (ty_dshift A) (app id_fun (sq_at A i d0)) (var 1)).
Proof. apply (gen LibCubical.IdentitySquare.plam_sq_typed). Qed.

(** [q 1 ≡ fst y]. *)
Lemma sq_at_fst psi Delta A :
  fib_ctx psi Delta A -> tm_eq psi Delta (sq_at A d1 d0) (fst (var 0)) A.
Proof. apply (gen LibCubical.IdentitySquare.sq_at_fst). Qed.

(** * Laws of [is_equiv] under single substitution

    The laws that the row of `IsEquivTyping.v` ([RowIsEquivTyping.v])
    takes for LibCubical's [IsEquivTypingRow.v]. *)

Lemma is_equiv_subst1 T B f :
  ty_subst1 f (is_equiv (ty_ren S T) (ty_ren S B) (var 0)) = is_equiv T B f.
Proof.
  pose proof (ty_subst1_shift f) as E; unfold ty_subst1 in *.
  now rewrite ty_subst_is_equiv, !E.
Qed.

Lemma is_equiv_El_subst1 u :
  ty_subst1 u (is_equiv (TEl (var 0)) (TEl (var 0)) id_fun) = is_equiv (TEl u) (TEl u) id_fun.
Proof. unfold ty_subst1; now rewrite ty_subst_is_equiv. Qed.

Lemma id_is_equiv_El_subst1 u :
  tm_subst (scons u var) (id_is_equiv (TEl (var 0))) = id_is_equiv (TEl u).
Proof. now rewrite tm_subst_id_is_equiv. Qed.

(** * The fibers of the identity, and their laws

    Moved from [IdentityTyping.v], whose row ([RowIdentityTyping.v])
    takes them. *)

(** The homotopy fiber of the identity of [A] over the point [b], term
    index 0, in [A :: Γ]. *)
Definition fibX (A : ty) : ty := hfiber (ty_ren S A) (ty_ren S A) id_fun (var 0).

(** The homotopy fiber of the identity of [A] over [b], whose element
    has [A] for its first component's type. *)
Definition fiberTy (A : ty) (b : tm) : ty :=
  TSigma A (TPath (ty_dshift (ty_ren S A)) (app id_fun (var 0)) (tm_ren S b)).

Lemma tm_subst1_shift u t : tm_subst1 u (tm_ren S t) = t.
Proof.
  unfold tm_subst1; rewrite tm_subst_ren; transitivity (tm_subst var t);
    [now apply tm_subst_ext | apply tm_subst_id].
Qed.

Lemma fiberTy_subst1 u A b :
  ty_subst1 u (TPath (ty_dshift (ty_ren S A)) (app id_fun (var 0)) (tm_ren S b))
  = TPath (ty_dshift A) (app id_fun u) b.
Proof.
  unfold ty_subst1; cbn [ty_subst tm_subst id_fun]; rewrite ty_subst_dshift.
  f_equal; [f_equal; apply ty_subst1_shift | apply tm_subst1_shift].
Qed.

Lemma fibX_dshift A :
  ty_dshift (ty_ren S (fibX A)) = fiberTy (ty_dshift (ty_ren S (ty_ren S A))) (var 1).
Proof.
  unfold fibX, hfiber, fiberTy, ty_dshift;
    cbn [ty_ren tm_ren ty_dsubst tm_dsubst id_fun up_ren].
  rewrite !ty_dsubst_ren, ty_ren_up_shift, !ty_dsubst_comp; f_equal.
Qed.

Lemma fibX_ren A : ty_ren S (fibX A) = fiberTy (ty_ren S (ty_ren S A)) (var 1).
Proof.
  unfold fibX, hfiber, fiberTy; cbn [ty_ren tm_ren id_fun up_ren].
  now rewrite ty_ren_dshift, ty_ren_up_shift.
Qed.

(** The body of the contraction at an end [r] of its dimension [i]. *)
Lemma pair_sq_dsubst1 r A :
  tm_dsubst1 r (pair (sq_at (ty_dshift A) (dvar 0) d0)
    (plam (sq_at (ty_dshift (ty_dshift A)) (dvar 1) (dvar 0))))
  = pair (sq_at A r d0) (plam (sq_at (ty_dshift A) (dshift_dim r) (dvar 0))).
Proof.
  unfold tm_dsubst1; cbn [tm_dsubst]; rewrite !tm_dsubst_sq_at, ty_dsubst_up_shift.
  fold (ty_dsubst1 r (ty_dshift A)); now rewrite ty_dsubst1_shift.
Qed.

Lemma hfiber_centre A :
  hfiber (ty_ren S A) (ty_ren S A) id_fun (var 0) = fiberTy (ty_ren S A) (var 0).
Proof. reflexivity. Qed.

(** * Laws of the identity equivalence's types

    The laws that the row of `IdentityEquivTyping.v`
    ([RowIdentityEquivTyping.v]) takes for LibCubical's
    [IdentityEquivTypingRow.v]. *)

(** The contraction's type is the family of [contractible] at the centre. *)
Lemma contraction_type_eq A :
  TPi (fibX A) (TPath (ty_dshift (ty_ren S (fibX A))) (pair (var 1) (plam (var 1))) (var 0))
  = ty_subst1 centre (TPi (ty_ren S (fibX A))
      (TPath (ty_dshift (ty_ren S (ty_ren S (fibX A)))) (var 1) (var 0))).
Proof.
  unfold ty_subst1; cbn [ty_subst tm_subst]; rewrite ty_subst_dshift, ty_subst_up_shift.
  fold (ty_subst1 centre (ty_ren S (fibX A))); now rewrite ty_subst1_shift.
Qed.

(** The type of the proof that the identity is an equivalence is the family of [equiv] at the
    identity. *)
Lemma is_equiv_id_eq A :
  is_equiv A A id_fun = ty_subst1 id_fun (is_equiv (ty_ren S A) (ty_ren S A) (var 0)).
Proof.
  unfold ty_subst1, is_equiv; cbn [ty_subst].
  rewrite ty_subst_contractible, ty_subst_hfiber, !ty_subst_up_shift.
  fold (ty_subst1 id_fun (ty_ren S A)); now rewrite ty_subst1_shift.
Qed.

Lemma ty_ren_pi2 T B :
  ty_ren S (ty_ren S (TPi T (ty_ren S B))) =
  TPi (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S (ty_ren S B))).
Proof. cbn; f_equal; rewrite !ty_ren_comp; now apply ty_ren_ext. Qed.

Lemma equiv_snd_id A :
  ty_subst1 id_fun (TPi (ty_ren S A)
    (contractible (hfiber (ty_ren S (ty_ren S A)) (ty_ren S (ty_ren S A)) (var 1) (var 0))))
  = is_equiv A A id_fun.
Proof. symmetry; exact (is_equiv_id_eq A). Qed.
