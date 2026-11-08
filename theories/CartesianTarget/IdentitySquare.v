(** The square of the contraction of the fibers of the identity of
    any type of C5, typed: the identity function, and the square [q']
    with its sides, in any context in which the fiber's point and
    element have the types [fib_ctx] states, so that one lemma serves
    the contexts weakened by the dimensions of the contraction
    (IdentityTyping.v).

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (contractible types, homotopy fibers and
    equivalences, pp. 442–443); C4's [IdentitySquare.v]
    (CartesianUniverses), whose statements and proofs hold unchanged
    over C5's judgments; and C3's [IdentityFibers.v] (CartesianCircle),
    whose typing at [bool] these lemmas state at any type, where C3's
    lemmas compute their types.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export EquivTyping.
Import ListNotations.

(** * Laws and typing at a computed type *)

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

(** Under [0 = 1] any two terms of a type are equal. *)
Lemma tm_eq_absurd phi Gamma t u A :
  entails phi cbot -> has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  tm_eq phi Gamma t u A.
Proof.
  intros Hbot Ht Hu. apply E_trans with abort.
  - now apply Typing.E_absurd.
  - now apply E_sym, Typing.E_absurd.
Qed.

(** * The identity function *)

Lemma id_fun_typed phi Gamma A :
  wf_ty phi Gamma A -> has_ty phi Gamma id_fun (TPi A (ty_ren S A)).
Proof.
  intros HA; apply T_lam;
    [exact HA | exact (wf_ty_weaken _ _ _ _ HA (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA)) |].
  apply T_var; [apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HA) | exact HA] | apply in_here].
Qed.

Lemma id_fun_beta phi Gamma A t :
  wf_ty phi Gamma A -> has_ty phi Gamma t A -> tm_eq phi Gamma (app id_fun t) t A.
Proof.
  intros HA Ht; eapply tm_eq_at; [apply (E_app_beta _ _ A (ty_ren S A) (var 0) t HA) |].
  - apply T_var; [| apply in_here].
    apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HA) | exact HA].
  - exact Ht.
  - apply ty_subst1_shift.
Qed.

(** * The square [q'] *)

(** [fib_ctx ψ Δ A]: in [Δ], the fiber's point [b], index 1, is in [A],
    and its element [y], index 0, has a first projection in [A] and a
    second from the identity at it to [b]. *)
Definition fib_ctx (psi : list cof) (Delta : list ty) (A : ty) : Prop :=
  wf_ty psi Delta A /\ has_ty psi Delta (var 1) A /\ has_ty psi Delta (fst (var 0)) A /\
  has_ty psi Delta (snd (var 0)) (TPath (ty_dshift A) (app id_fun (fst (var 0))) (var 1)).

Lemma fib_ctx_cof psi a Delta A : fib_ctx psi Delta A -> fib_ctx (a :: psi) Delta A.
Proof.
  intros (HA & Hb & Hf & Hy); repeat split;
    auto using wf_ty_cof_cons, has_ty_cof_weaken.
Qed.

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

(** A partial element agrees with its left side when its right side
    does. *)
Lemma split_same psi Gamma a b x y A :
  entails psi (cor a b) -> has_ty psi Gamma x A -> has_ty (a :: psi) Gamma x A ->
  has_ty psi Gamma (tsplit a x b y) A -> tm_eq (b :: psi) Gamma y x A ->
  tm_eq psi Gamma (tsplit a x b y) x A.
Proof.
  intros Hab Hx Hax Hs Hy. apply E_trans with (tsplit a x b x).
  - apply E_split; try (apply E_hyp; now left);
      [exact Hs | now apply Typing.E_refl | exact Hy].
  - now apply E_sym, E_split_eta.
Qed.

Lemma papp_y_typed psi Delta A r :
  fib_ctx psi Delta A -> has_ty psi Delta (papp (snd (var 0)) r) A.
Proof.
  intros (_ & _ & _ & Hy); eapply has_ty_at; [exact (T_papp _ _ _ _ _ _ r Hy) |].
  apply ty_dsubst1_shift.
Qed.

(** The tube of [q'], at the line [r] of its composition. *)
Lemma tube_typed psi Delta A i r :
  fib_ctx psi Delta A -> entails psi (cor (ceq i d0) (ceq i d1)) ->
  has_ty psi Delta (tsplit (ceq i d0) (var 1) (ceq i d1) (papp (snd (var 0)) r)) A.
Proof.
  intros HF Hi; pose proof HF as (HA & Hb & _ & _).
  apply T_split; [exact Hi | exact HA | apply fib_ctx_cof, HF
    | apply papp_y_typed, fib_ctx_cof, HF | apply tm_eq_absurd].
  - eapply entails_bot01; apply E_hyp; [right; now left | now left].
  - now apply fib_ctx_cof, fib_ctx_cof.
  - now apply papp_y_typed, fib_ctx_cof, fib_ctx_cof.
Qed.

Lemma tube_end psi Delta A i :
  fib_ctx psi Delta A -> entails psi (cor (ceq i d0) (ceq i d1)) ->
  tm_eq psi Delta (tsplit (ceq i d0) (var 1) (ceq i d1) (papp (snd (var 0)) d1))
    (var 1) A.
Proof.
  intros HF Hi; pose proof HF as (_ & Hb & _ & _).
  apply split_same; [exact Hi | exact Hb | apply fib_ctx_cof, HF
    | now apply tube_typed |].
  pose proof (fib_ctx_cof _ (ceq i d1) _ _ HF) as (_ & _ & _ & Hy).
  eapply tm_eq_at; [exact (E_papp1 _ _ _ _ _ _ Hy) | apply ty_dsubst1_shift].
Qed.

Lemma sq_at_typed psi Delta A i k :
  fib_ctx psi Delta A -> has_ty psi Delta (sq_at A i k) A.
Proof.
  intros HF; pose proof (fib_ctx_dshift _ _ _ HF) as HF'.
  pose proof HF as (_ & Hb & _ & _); pose proof HF' as (HA' & _ & _ & _).
  unfold sq_at, hcom; eapply has_ty_at; [apply T_com | apply ty_dsubst1_shift].
  - exact HA'.
  - destruct i; apply tube_typed; try (apply fib_ctx_cof, HF'); apply E_hyp; now left.
  - eapply has_ty_at; [exact Hb | symmetry; apply ty_dsubst1_shift].
  - eapply tm_eq_at; [| symmetry; apply ty_dsubst1_shift].
    destruct i; apply tube_end; try (apply fib_ctx_cof, HF); apply E_hyp; now left.
Qed.

Lemma tm_dsubst1_sq_at_shift r A i :
  tm_dsubst1 r (sq_at (ty_dshift A) (dshift_dim i) (dvar 0)) = sq_at A i r.
Proof.
  unfold tm_dsubst1; rewrite tm_dsubst_sq_at, dsubst_shift_dim; cbn.
  f_equal; apply ty_dsubst1_shift.
Qed.

(** Its sides: [q' i 1 ≡ b], [q' 0 k ≡ b] and [q' 1 k ≡ p k]. *)
Lemma sq_at_k1 psi Delta A i :
  fib_ctx psi Delta A -> tm_eq psi Delta (sq_at A i d1) (var 1) A.
Proof.
  intros HF; eapply tm_eq_at; [| apply ty_dsubst1_shift].
  apply E_com_refl; [| apply CartesianInterval_Conj.Entailment.E_refl].
  eapply has_ty_at; [now apply sq_at_typed | symmetry; apply ty_dsubst1_shift].
Qed.

Lemma sq_at_i0 psi Delta A k :
  fib_ctx psi Delta A -> tm_eq psi Delta (sq_at A d0 k) (var 1) A.
Proof.
  intros HF; eapply tm_eq_at; [| apply ty_dsubst1_shift].
  eapply E_trans; [apply E_com_tube; [| apply E_or_l, CartesianInterval_Conj.Entailment.E_refl] |].
  - eapply has_ty_at; [now apply sq_at_typed | symmetry; apply ty_dsubst1_shift].
  - eapply tm_eq_at; [| symmetry; apply ty_dsubst1_shift].
    apply E_split_l; [apply tube_typed, E_or_l | ]; [exact HF | |];
      apply CartesianInterval_Conj.Entailment.E_refl.
Qed.

Lemma sq_at_i1 psi Delta A k :
  fib_ctx psi Delta A -> tm_eq psi Delta (sq_at A d1 k) (papp (snd (var 0)) k) A.
Proof.
  intros HF; eapply tm_eq_at; [| apply ty_dsubst1_shift].
  eapply E_trans; [apply E_com_tube; [| apply E_or_r, CartesianInterval_Conj.Entailment.E_refl] |].
  - eapply has_ty_at; [now apply sq_at_typed | symmetry; apply ty_dsubst1_shift].
  - eapply tm_eq_at; [| symmetry; apply ty_dsubst1_shift].
    apply E_split_r; [apply tube_typed, E_or_r | ]; [exact HF | |];
      apply CartesianInterval_Conj.Entailment.E_refl.
Qed.

(** [Λk.q' i k], a path from [q i] to [b]. *)
Lemma plam_sq_typed psi Delta A i :
  fib_ctx psi Delta A ->
  has_ty psi Delta (plam (sq_at (ty_dshift A) (dshift_dim i) (dvar 0)))
    (TPath (ty_dshift A) (app id_fun (sq_at A i d0)) (var 1)).
Proof.
  intros HF; pose proof HF as (HA & _ & _ & _); apply T_plam.
  - exact (wf_ty_dshift _ _ _ HA).
  - now apply sq_at_typed, fib_ctx_dshift.
  - rewrite tm_dsubst1_sq_at_shift, ty_dsubst1_shift.
    apply E_sym, id_fun_beta; [exact HA | now apply sq_at_typed].
  - rewrite tm_dsubst1_sq_at_shift, ty_dsubst1_shift; now apply sq_at_k1.
Qed.

(** [q 1 ≡ fst y]. *)
Lemma sq_at_fst psi Delta A :
  fib_ctx psi Delta A -> tm_eq psi Delta (sq_at A d1 d0) (fst (var 0)) A.
Proof.
  intros HF; pose proof HF as (HA & _ & Hf & Hy).
  eapply E_trans; [now apply sq_at_i1 |].
  eapply E_trans;
    [eapply tm_eq_at; [exact (E_papp0 _ _ _ _ _ _ Hy) | apply ty_dsubst1_shift] |].
  now apply id_fun_beta.
Qed.
