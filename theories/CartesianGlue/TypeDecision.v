(** Decision of the judgmental equality of types in C2, under no
    cofibration hypotheses, from a decision of the equality of terms:
    a Glue type whose cofibration holds is read as its partial type;
    then two types of different heads are not equal, two Π or two Σ
    types are equal exactly when their domains are, and their families
    under the binder, two path types when their lines and endpoints
    are, and two Glue types when their cofibrations are equivalent,
    their bases equal, and their partial types and equivalences equal
    on the cofibration, compared face by face. The recursion is on the
    sum of the two types' sizes, which instances at faces keep. Part
    (d5b2) of C2's Dec (backlog, 2026-10-23).

    Source: Written here, following C1c's Inversion.v
    ([fam_eq_binder], [pi_inj], [sigma_inj]) (CartesianPiSigma) for
    the families under the binder, and Huber, Canonicity for Cubical
    Type Theory, arXiv 1607.04156v2, §3 (p. 7), rule Gl-E, read through
    Injectivity.v's inversion. Departure from C1c: C1c decides the
    equality of types by comparing their normal forms; in C2 readback
    leaves placeholders in a Glue type's parts (backlog, 2026-10-23),
    so types are compared by inversion instead, and only terms by
    their normal forms.

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.FaceDecision, CartesianGlue.Injectivity,
    CartesianGlue.NormalForms, CartesianGlue.Presupposition,
    CartesianGlue.TypingInversion, CartesianGlue.Renaming,
    CartesianGlue.ContextLaws, CartesianGlue.SubstLaws,
    CartesianGlue.CofStability, CartesianGlue.DimStability,
    CartesianGlue.Restriction, CartesianInterval.Unify,
    CartesianInterval.Unifiers, CartesianInterval.Decision,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Unify Unifiers Decision Stability.
From Loquat.CartesianGlue Require NormalForms.
From Loquat.CartesianGlue Require Import FaceDecision Injectivity Presupposition TypingInversion
  Renaming ContextLaws SubstLaws CofStability DimStability Restriction.
Import ListNotations.

Local Notation ty_size := NormalForms.ty_size.

(** * Families under the binder *)

(** Two families equal at the variable of their domain are equal under
    the binder. *)
Lemma fam_eq_binder Gamma A B A' B' :
  wf_ty [] Gamma A ->
  fam_eq [] (A :: Gamma) (ty_ren S A) (ty_ren (up_ren S) B) (ty_ren S A')
    (ty_ren (up_ren S) B') ->
  ty_eq [] (A :: Gamma) B B'.
Proof.
  intros HA [_ H]; pose proof (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA) as HG'.
  specialize (H (var 0) HG' (T_var _ _ _ _ HG' (in_here _ _))).
  now rewrite !ty_subst1_var0_shift in H.
Qed.

Theorem pi_inj Gamma A B A' B' :
  ty_eq [] Gamma (TPi A B) (TPi A' B') -> ty_eq [] Gamma A A' /\ ty_eq [] (A :: Gamma) B B'.
Proof.
  intros E; destruct (ty_eq_wf_ty _ _ _ _ E) as [[HA _]%wf_pi_inv _].
  pose proof (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA) as HG'.
  split; [exact (proj1 (pi_eq_inv _ _ _ _ _ E)) |].
  apply (fam_eq_binder _ _ _ A' _ HA), pi_eq_inv.
  exact (ty_eq_ren _ _ _ _ _ _ (ren_ok_shift Gamma A) HG' E).
Qed.

Theorem sigma_inj Gamma A B A' B' :
  ty_eq [] Gamma (TSigma A B) (TSigma A' B') ->
  ty_eq [] Gamma A A' /\ ty_eq [] (A :: Gamma) B B'.
Proof.
  intros E; destruct (ty_eq_wf_ty _ _ _ _ E) as [[HA _]%wf_sigma_inv _].
  pose proof (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA) as HG'.
  split; [exact (proj1 (sigma_eq_inv _ _ _ _ _ E)) |].
  apply (fam_eq_binder _ _ _ A' _ HA), sigma_eq_inv.
  exact (ty_eq_ren _ _ _ _ _ _ (ren_ok_shift Gamma A) HG' E).
Qed.

(** * The head a type is read with *)

Lemma whd_idem psi A : whd psi (whd psi A) = whd psi A.
Proof.
  induction A as [| | | | a T IHT f B _]; cbn; auto.
  destruct (entails_dec psi a) as [Ha | Ha]; [exact IHT |]; cbn.
  now destruct (entails_dec psi a).
Qed.

Lemma whd_size psi A : ty_size (whd psi A) <= ty_size A.
Proof.
  induction A as [| | | | a T IHT f B _]; cbn; auto.
  destruct (entails_dec psi a); cbn; lia.
Qed.

Lemma whd_eq Gamma A :
  wf_ty [] Gamma A -> wf_ty [] Gamma (whd [] A) /\ ty_eq [] Gamma A (whd [] A).
Proof.
  induction A as [| | | | a T IHT f B _]; intros HA; try (split; [exact HA | exact (TE_refl _ _ _ HA)]).
  cbn; destruct (entails_dec [] a) as [Ha | Ha]; [| split; [exact HA | exact (TE_refl _ _ _ HA)]].
  pose proof (proj1 (proj2 (wf_glue_inv _ _ _ _ _ _ HA))) as HT.
  destruct (IHT (proj1 (proj2 judg_cof_le) _ _ _ HT _ (cof_le_cut _ _ Ha))) as [HT' E].
  split; [exact HT' | exact (TE_trans _ _ _ _ _ (TE_glue_face _ _ _ _ _ _ HA Ha) E)].
Qed.

Lemma whd_iff Gamma A B :
  wf_ty [] Gamma A -> wf_ty [] Gamma B ->
  ty_eq [] Gamma A B <-> ty_eq [] Gamma (whd [] A) (whd [] B).
Proof.
  intros HA HB; destruct (whd_eq _ _ HA) as [_ EA], (whd_eq _ _ HB) as [_ EB]; split; intros E.
  - exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EA) (TE_trans _ _ _ _ _ E EB)).
  - exact (TE_trans _ _ _ _ _ EA (TE_trans _ _ _ _ _ E (TE_sym _ _ _ _ EB))).
Qed.

(** Two types read with their own heads are equal only if their heads
    agree, with the views of Injectivity.v. *)
Lemma head_eq_whd Gamma A B :
  whd [] A = A -> whd [] B = B -> ty_eq [] Gamma A B ->
  head_eq [] Gamma A B /\ head_eq [] Gamma A B = match A, B with
  | TBool, TBool => True
  | TPi A B, TPi A' B' => fam_eq [] Gamma A B A' B'
  | TSigma A B, TSigma A' B' => fam_eq [] Gamma A B A' B'
  | TPath A a0 a1, TPath B b0 b1 => path_eq [] Gamma A a0 a1 B b0 b1
  | TGlue a T f B, TGlue a' T' f' B' => glue_eq [] Gamma a T f B a' T' f' B'
  | _, _ => False
  end.
Proof.
  intros EA EB E; split; [exact (ty_eq_inv _ _ _ _ E _ cof_prime_nil (cof_le_refl _)) |].
  unfold head_eq; now rewrite EA, EB.
Qed.

Lemma whd_glue_not psi a T f B : whd psi (TGlue a T f B) = TGlue a T f B -> ~ entails psi a.
Proof.
  cbn; destruct (entails_dec psi a) as [Ha | Ha]; [| auto].
  intros E; pose proof (f_equal ty_size E) as Es; pose proof (whd_size psi T); cbn in Es; lia.
Qed.

(** * Deciders bounded by size *)

(** A decider of equality for pairs of valid types whose sizes sum to
    less than [n]. *)
Definition ty_eq_decider_below (n : nat) : Type := forall Gamma A B,
  ty_size A + ty_size B < n -> wf_ty [] Gamma A -> wf_ty [] Gamma B ->
  {ty_eq [] Gamma A B} + {~ ty_eq [] Gamma A B}.

(** As FaceDecision.v's [ty_eq_hyp_dec], from a decider bounded by
    size, which the instances at faces keep. *)
Definition ty_eq_hyp_dec_below n (dec : ty_eq_decider_below n) phi Gamma A B :
  ty_size A + ty_size B < n -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  {ty_eq phi Gamma A B} + {~ ty_eq phi Gamma A B}.
Proof.
  intros Hn HA HB.
  assert (D : forall C, In C (choices (map nf phi)) ->
    {face_ty Gamma A B C} + {~ face_ty Gamma A B C}).
  { intros C HC; pose proof (face_solve phi C HC) as Hf; unfold face_ty.
    destruct (solve dvar C) as [theta |]; [| now left].
    refine (dec _ _ _ _ (wf_ty_inst _ _ _ _ HA (proj1 Hf)) (wf_ty_inst _ _ _ _ HB (proj1 Hf))).
    abstract (now rewrite !NormalForms.ty_size_dsubst). }
  destruct (Forall_in_dec _ _ D) as [E | E];
    [left | right]; rewrite (ty_eq_on_faces _ _ _ _ HA HB); exact E.
Defined. (* computes: a decider, run by reduction *)

(** * The decision *)

Section Decision.

Variable tmdec : tm_eq_decider.

(** Two Glue types read with their own heads. *)
Definition glue_dec n (rec : ty_eq_decider_below n) Gamma a T f B a' T' f' B' :
  ty_size T + ty_size T' < n -> ty_size B + ty_size B' < n ->
  ~ entails [] a -> ~ entails [] a' ->
  wf_ty [] Gamma (TGlue a T f B) -> wf_ty [] Gamma (TGlue a' T' f' B') ->
  {ty_eq [] Gamma (TGlue a T f B) (TGlue a' T' f' B')} +
  {~ ty_eq [] Gamma (TGlue a T f B) (TGlue a' T' f' B')}.
Proof.
  intros HnT HnB Na Na' HG HG'.
  pose proof (proj1 (wf_glue_inv _ _ _ _ _ _ HG)) as HB.
  pose proof (proj1 (proj2 (wf_glue_inv _ _ _ _ _ _ HG))) as HT.
  pose proof (proj2 (proj2 (wf_glue_inv _ _ _ _ _ _ HG))) as Hf.
  pose proof (proj1 (wf_glue_inv _ _ _ _ _ _ HG')) as HB'.
  pose proof (proj1 (proj2 (wf_glue_inv _ _ _ _ _ _ HG'))) as HT'.
  pose proof (proj2 (proj2 (wf_glue_inv _ _ _ _ _ _ HG'))) as Hf'.
  destruct (entails_dec [a] a') as [Ha | Ha];
    [| right; intros E; exact (Ha (proj1 (glue_eq_inv _ _ _ _ _ _ _ _ _ Na Na' E)))].
  destruct (entails_dec [a'] a) as [Ha' | Ha'];
    [| right; intros E; exact (Ha' (proj1 (proj2 (glue_eq_inv _ _ _ _ _ _ _ _ _ Na Na' E))))].
  destruct (rec Gamma B B' HnB HB HB') as [EB | EB];
    [| right; intros E; exact (EB (proj1 (proj2 (proj2 (glue_eq_inv _ _ _ _ _ _ _ _ _ Na Na' E)))))].
  pose proof (proj1 (proj2 judg_cof_le) _ _ _ HT' _ (cof_le_swap [] a' a Ha)) as HTa.
  destruct (ty_eq_hyp_dec_below n rec [a] Gamma T T' HnT HT HTa) as [ET | ET];
    [| right; intros E;
       exact (ET (proj1 (proj2 (proj2 (proj2 (glue_eq_inv _ _ _ _ _ _ _ _ _ Na Na' E))))))].
  assert (Hfa : has_ty [a] Gamma f' (equiv T B)).
  { apply (T_conv _ _ _ (equiv T' B')).
    - exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hf' _ (cof_le_swap [] a' a Ha)).
    - apply TE_sym, equiv_eq; [exact HT | | exact ET |].
      + exact (proj1 (proj2 judg_cof_le) _ _ _ HB _ (cof_le_tl _ _)).
      + exact (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ EB _ (cof_le_tl _ _)). }
  destruct (tm_eq_hyp_dec tmdec [a] Gamma f f' (equiv T B) (has_ty_wf_ty _ _ _ _ Hf) Hf Hfa)
    as [Ef | Ef].
  - left; exact (TE_glue _ _ _ _ _ _ _ _ _ _ HG Ha Ha' ET Ef EB).
  - right; intros E;
      exact (Ef (proj2 (proj2 (proj2 (proj2 (proj2 (glue_eq_inv _ _ _ _ _ _ _ _ _ Na Na' E))))))).
Defined. (* computes: a decider, run by reduction *)

(** Two types read with their own heads. *)
Definition heads_dec n (rec : ty_eq_decider_below n) Gamma A B :
  ty_size A + ty_size B < S n -> whd [] A = A -> whd [] B = B ->
  wf_ty [] Gamma A -> wf_ty [] Gamma B -> {ty_eq [] Gamma A B} + {~ ty_eq [] Gamma A B}.
Proof.
  intros Hn EA EB HA HB.
  destruct A as [| A1 B1 | A1 B1 | A1 a0 a1 | a T f B1];
    destruct B as [| A2 B2 | A2 B2 | A2 b0 b1 | a' T' f' B2];
    try (right; intros E; destruct (head_eq_whd _ _ _ EA EB E) as [H R];
      rewrite R in H; exact H); cbn in Hn.
  - left; exact (TE_refl _ _ _ HA).
  - pose proof (wf_pi_inv _ _ _ _ HA) as HA1; pose proof (proj2 HA1) as HB1; apply proj1 in HA1.
    pose proof (wf_pi_inv _ _ _ _ HB) as HA2; pose proof (proj2 HA2) as HB2; apply proj1 in HA2.
    destruct (rec Gamma A1 A2 ltac:(lia) HA1 HA2) as [E1 | E1];
      [| right; intros E; exact (E1 (proj1 (pi_inj _ _ _ _ _ E)))].
    pose proof (wf_ty_binder _ _ _ _ (wf_ty_wf_ctx _ _ _ HA1) HA1 E1 _ HB2) as HB2'.
    destruct (rec (A1 :: Gamma) B1 B2 ltac:(lia) HB1 HB2') as [E2 | E2];
      [left; exact (TE_pi _ _ _ _ _ _ HA1 E1 E2)
      | right; intros E; exact (E2 (proj2 (pi_inj _ _ _ _ _ E)))].
  - pose proof (wf_sigma_inv _ _ _ _ HA) as HA1; pose proof (proj2 HA1) as HB1; apply proj1 in HA1.
    pose proof (wf_sigma_inv _ _ _ _ HB) as HA2; pose proof (proj2 HA2) as HB2; apply proj1 in HA2.
    destruct (rec Gamma A1 A2 ltac:(lia) HA1 HA2) as [E1 | E1];
      [| right; intros E; exact (E1 (proj1 (sigma_inj _ _ _ _ _ E)))].
    pose proof (wf_ty_binder _ _ _ _ (wf_ty_wf_ctx _ _ _ HA1) HA1 E1 _ HB2) as HB2'.
    destruct (rec (A1 :: Gamma) B1 B2 ltac:(lia) HB1 HB2') as [E2 | E2];
      [left; exact (TE_sigma _ _ _ _ _ _ HA1 E1 E2)
      | right; intros E; exact (E2 (proj2 (sigma_inj _ _ _ _ _ E)))].
  - pose proof (proj1 (wf_path_inv _ _ _ _ _ HA)) as HA1.
    pose proof (proj1 (proj2 (wf_path_inv _ _ _ _ _ HA))) as Ha0.
    pose proof (proj2 (proj2 (wf_path_inv _ _ _ _ _ HA))) as Ha1.
    pose proof (proj1 (wf_path_inv _ _ _ _ _ HB)) as HA2.
    pose proof (proj1 (proj2 (wf_path_inv _ _ _ _ _ HB))) as Hb0.
    pose proof (proj2 (proj2 (wf_path_inv _ _ _ _ _ HB))) as Hb1.
    destruct (rec (dshift_ctx Gamma) A1 A2 ltac:(lia) HA1 HA2) as [E1 | E1];
      [| right; intros E; exact (E1 (proj1 (path_eq_inv _ _ _ _ _ _ _ E)))].
    pose proof (T_conv _ _ _ _ _ Hb0 (TE_sym _ _ _ _ (ty_eq_dsubst1 [] _ _ _ d0 E1))) as Hb0'.
    pose proof (T_conv _ _ _ _ _ Hb1 (TE_sym _ _ _ _ (ty_eq_dsubst1 [] _ _ _ d1 E1))) as Hb1'.
    destruct (tmdec Gamma a0 b0 _ Ha0 Hb0') as [F0 | F0];
      [| right; intros E; exact (F0 (proj1 (proj2 (path_eq_inv _ _ _ _ _ _ _ E))))].
    destruct (tmdec Gamma a1 b1 _ Ha1 Hb1') as [F1 | F1];
      [left; exact (TE_path [] _ _ _ _ _ _ _ E1 F0 F1)
      | right; intros E; exact (F1 (proj2 (proj2 (path_eq_inv _ _ _ _ _ _ _ E))))].
  - exact (glue_dec n rec Gamma a T f B1 a' T' f' B2 ltac:(lia) ltac:(lia)
      (whd_glue_not _ _ _ _ _ EA) (whd_glue_not _ _ _ _ _ EB) HA HB).
Defined. (* computes: a decider, run by reduction *)

Fixpoint ty_eq_dec_below (n : nat) : ty_eq_decider_below n.
Proof.
  intros Gamma A B Hn HA HB; destruct n as [| n]; [exfalso; abstract lia |].
  pose proof (proj1 (whd_eq _ _ HA)) as HA'; pose proof (proj1 (whd_eq _ _ HB)) as HB'.
  assert (Hn' : ty_size (whd [] A) + ty_size (whd [] B) < S n).
  { abstract (pose proof (whd_size [] A); pose proof (whd_size [] B); lia). }
  destruct (heads_dec n (ty_eq_dec_below n) Gamma _ _ Hn' (whd_idem _ _) (whd_idem _ _) HA' HB')
    as [E | E]; [left | right]; rewrite (whd_iff _ _ _ HA HB); exact E.
Defined. (* computes: a decider, run by reduction *)

(** A decider of type equality under no hypotheses, from one of term
    equality. *)
Definition ty_eq_dec_of : ty_eq_decider :=
  fun Gamma A B => ty_eq_dec_below (S (ty_size A + ty_size B)) Gamma A B (le_n _).

End Decision.

(** Under any cofibration hypotheses, face by face. *)
Definition ty_eq_hyp_dec_of (tmdec : tm_eq_decider) phi Gamma A B :
  wf_ty phi Gamma A -> wf_ty phi Gamma B -> {ty_eq phi Gamma A B} + {~ ty_eq phi Gamma A B} :=
  ty_eq_hyp_dec (ty_eq_dec_of tmdec) phi Gamma A B.

(** * Examples *)

(** The decider runs by reduction, and compares heads before it asks
    the decider of terms anything. *)
Example ty_eq_dec_of_heads tmdec H1 H2 :
  (if ty_eq_dec_of tmdec [] TBool (TPi TBool TBool) H1 H2 then true else false) = false.
Proof. reflexivity. Qed.
