(** Decision of the judgmental equality of types in C2, under no
    cofibration hypotheses, from a decision of the equality of terms:
    a Glue type whose cofibration holds is read as its partial type;
    then two types of different heads are not equal, two Π or two Σ
    types are equal exactly when their domains are, and their families
    under the binder, two path types when their lines and endpoints
    are, and two Glue types when their cofibrations are equivalent,
    their bases equal, and their partial types and equivalences equal
    on the cofibration, compared face by face. The recursion is on the
    sum of the two types' sizes, which instances at faces keep. The
    types are plain (Plain.v), as the decider of terms asks of the
    terms they mention, and plainness is kept by their parts, by the
    head they are read with and by the type of equivalences. Parts
    (d5b2) and (d7b) of C2's Dec (docs/plans/c2-dec.md).

    Source: Written here, following Huber, Canonicity for Cubical
    Type Theory, arXiv 1607.04156v2, §3 (p. 7), rule Gl-E, read through
    Injectivity.v's inversion, with Inversion.v's [pi_inj] and
    [sigma_inj] for the families under the binder. Departure from C1c: C1c decides the
    equality of types by comparing their normal forms; in C2 readback
    leaves placeholders in a Glue type's parts (backlog, 2026-10-23),
    so types are compared by inversion instead, and only terms by
    their normal forms.

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.FaceDecision, CartesianGlue.Plain,
    CartesianGlue.Equivalences, CartesianGlue.Inversion,
    CartesianGlue.NormalForms, CartesianGlue.TypingInversion,
    CartesianGlue.Renaming, CartesianGlue.ContextLaws,
    CartesianGlue.SubstLaws,
    CartesianGlue.CofStability, CartesianGlue.DimStability,
    CartesianGlue.Restriction, CartesianInterval.Unify,
    CartesianInterval.Unifiers, CartesianInterval.Decision,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Unify Unifiers Decision Stability.
From Loquat.CartesianGlue Require NormalForms.
From Loquat.CartesianGlue Require Import FaceDecision Plain Equivalences Inversion TypingInversion
  Renaming ContextLaws SubstLaws CofStability DimStability Restriction.
Import ListNotations.

Local Notation ty_size := NormalForms.ty_size.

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

(** A plain type's head is plain, and so is the type of the
    equivalences between two plain types. *)
Lemma plain_whd psi A : plain_ty A -> plain_ty (whd psi A).
Proof.
  induction A as [| | | | a T IHT f B _]; cbn; auto.
  destruct (entails_dec psi a); cbn; tauto.
Qed.

Lemma plain_equiv T B : plain_ty T -> plain_ty B -> plain_ty (equiv T B).
Proof.
  intros PT PB; unfold equiv, contractible, hfiber, ty_dshift; cbn.
  repeat split; auto; repeat (apply plain_ty_ren || apply plain_ty_dsubst); assumption.
Qed.

(** * Deciders bounded by size *)

(** A decider of equality for pairs of valid plain types whose sizes
    sum to less than [n], in plain contexts. *)
Definition ty_eq_decider_below (n : nat) : Type := forall Gamma A B,
  ty_size A + ty_size B < n -> plain_ctx Gamma -> plain_ty A -> plain_ty B ->
  wf_ty [] Gamma A -> wf_ty [] Gamma B ->
  {ty_eq [] Gamma A B} + {~ ty_eq [] Gamma A B}.

(** As FaceDecision.v's [ty_eq_hyp_dec], from a decider bounded by
    size, which the instances at faces keep. *)
Definition ty_eq_hyp_dec_below n (dec : ty_eq_decider_below n) phi Gamma A B :
  ty_size A + ty_size B < n -> plain_ctx Gamma -> plain_ty A -> plain_ty B ->
  wf_ty phi Gamma A -> wf_ty phi Gamma B -> {ty_eq phi Gamma A B} + {~ ty_eq phi Gamma A B}.
Proof.
  intros Hn PG PA PB HA HB.
  assert (D : forall C, In C (choices (map nf phi)) ->
    {face_ty Gamma A B C} + {~ face_ty Gamma A B C}).
  { intros C HC; pose proof (face_solve phi C HC) as Hf; unfold face_ty.
    destruct (solve dvar C) as [theta |]; [| now left].
    refine (dec _ _ _ _ (plain_ctx_dsubst _ _ PG) (plain_ty_dsubst _ _ PA) (plain_ty_dsubst _ _ PB)
      (wf_ty_inst _ _ _ _ HA (proj1 Hf)) (wf_ty_inst _ _ _ _ HB (proj1 Hf))).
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
  ~ entails [] a -> ~ entails [] a' -> plain_ctx Gamma ->
  plain_ty (TGlue a T f B) -> plain_ty (TGlue a' T' f' B') ->
  wf_ty [] Gamma (TGlue a T f B) -> wf_ty [] Gamma (TGlue a' T' f' B') ->
  {ty_eq [] Gamma (TGlue a T f B) (TGlue a' T' f' B')} +
  {~ ty_eq [] Gamma (TGlue a T f B) (TGlue a' T' f' B')}.
Proof.
  intros HnT HnB Na Na' PG (PT & Pf & PB) (PT' & Pf' & PB') HG HG'.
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
  destruct (rec Gamma B B' HnB PG PB PB' HB HB') as [EB | EB];
    [| right; intros E; exact (EB (proj1 (proj2 (proj2 (glue_eq_inv _ _ _ _ _ _ _ _ _ Na Na' E)))))].
  pose proof (proj1 (proj2 judg_cof_le) _ _ _ HT' _ (cof_le_swap [] a' a Ha)) as HTa.
  destruct (ty_eq_hyp_dec_below n rec [a] Gamma T T' HnT PG PT PT' HT HTa) as [ET | ET];
    [| right; intros E;
       exact (ET (proj1 (proj2 (proj2 (proj2 (glue_eq_inv _ _ _ _ _ _ _ _ _ Na Na' E))))))].
  assert (Hfa : has_ty [a] Gamma f' (equiv T B)).
  { apply (T_conv _ _ _ (equiv T' B')).
    - exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hf' _ (cof_le_swap [] a' a Ha)).
    - apply TE_sym, equiv_eq; [exact HT | | exact ET |].
      + exact (proj1 (proj2 judg_cof_le) _ _ _ HB _ (cof_le_tl _ _)).
      + exact (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ EB _ (cof_le_tl _ _)). }
  destruct (tm_eq_hyp_dec tmdec [a] Gamma f f' (equiv T B) PG (plain_equiv _ _ PT PB) Pf Pf'
              (has_ty_wf_ty _ _ _ _ Hf) Hf Hfa) as [Ef | Ef].
  - left; exact (TE_glue _ _ _ _ _ _ _ _ _ _ HG Ha Ha' ET Ef EB).
  - right; intros E;
      exact (Ef (proj2 (proj2 (proj2 (proj2 (proj2 (glue_eq_inv _ _ _ _ _ _ _ _ _ Na Na' E))))))).
Defined. (* computes: a decider, run by reduction *)

(** Two types read with their own heads. *)
Definition heads_dec n (rec : ty_eq_decider_below n) Gamma A B :
  ty_size A + ty_size B < S n -> whd [] A = A -> whd [] B = B ->
  plain_ctx Gamma -> plain_ty A -> plain_ty B ->
  wf_ty [] Gamma A -> wf_ty [] Gamma B -> {ty_eq [] Gamma A B} + {~ ty_eq [] Gamma A B}.
Proof.
  intros Hn EA EB PG PA PB HA HB.
  destruct A as [| A1 B1 | A1 B1 | A1 a0 a1 | a T f B1];
    destruct B as [| A2 B2 | A2 B2 | A2 b0 b1 | a' T' f' B2];
    try (right; intros E; destruct (head_eq_whd _ _ _ EA EB E) as [H R];
      rewrite R in H; exact H); cbn in Hn.
  - left; exact (TE_refl _ _ _ HA).
  - pose proof (wf_pi_inv _ _ _ _ HA) as HA1; pose proof (proj2 HA1) as HB1; apply proj1 in HA1.
    pose proof (wf_pi_inv _ _ _ _ HB) as HA2; pose proof (proj2 HA2) as HB2; apply proj1 in HA2.
    destruct (rec Gamma A1 A2 ltac:(lia) PG (proj1 PA) (proj1 PB) HA1 HA2) as [E1 | E1];
      [| right; intros E; exact (E1 (proj1 (pi_inj _ _ _ _ _ E)))].
    pose proof (wf_ty_binder _ _ _ _ (wf_ty_wf_ctx _ _ _ HA1) HA1 E1 _ HB2) as HB2'.
    destruct (rec (A1 :: Gamma) B1 B2 ltac:(lia) (Forall_cons _ (proj1 PA) PG) (proj2 PA) (proj2 PB)
                HB1 HB2') as [E2 | E2];
      [left; exact (TE_pi _ _ _ _ _ _ HA1 E1 E2)
      | right; intros E; exact (E2 (proj2 (pi_inj _ _ _ _ _ E)))].
  - pose proof (wf_sigma_inv _ _ _ _ HA) as HA1; pose proof (proj2 HA1) as HB1; apply proj1 in HA1.
    pose proof (wf_sigma_inv _ _ _ _ HB) as HA2; pose proof (proj2 HA2) as HB2; apply proj1 in HA2.
    destruct (rec Gamma A1 A2 ltac:(lia) PG (proj1 PA) (proj1 PB) HA1 HA2) as [E1 | E1];
      [| right; intros E; exact (E1 (proj1 (sigma_inj _ _ _ _ _ E)))].
    pose proof (wf_ty_binder _ _ _ _ (wf_ty_wf_ctx _ _ _ HA1) HA1 E1 _ HB2) as HB2'.
    destruct (rec (A1 :: Gamma) B1 B2 ltac:(lia) (Forall_cons _ (proj1 PA) PG) (proj2 PA) (proj2 PB)
                HB1 HB2') as [E2 | E2];
      [left; exact (TE_sigma _ _ _ _ _ _ HA1 E1 E2)
      | right; intros E; exact (E2 (proj2 (sigma_inj _ _ _ _ _ E)))].
  - pose proof (proj1 (wf_path_inv _ _ _ _ _ HA)) as HA1.
    pose proof (proj1 (proj2 (wf_path_inv _ _ _ _ _ HA))) as Ha0.
    pose proof (proj2 (proj2 (wf_path_inv _ _ _ _ _ HA))) as Ha1.
    pose proof (proj1 (wf_path_inv _ _ _ _ _ HB)) as HA2.
    pose proof (proj1 (proj2 (wf_path_inv _ _ _ _ _ HB))) as Hb0.
    pose proof (proj2 (proj2 (wf_path_inv _ _ _ _ _ HB))) as Hb1.
    destruct (rec (dshift_ctx Gamma) A1 A2 ltac:(lia) (plain_ctx_dsubst _ _ PG) (proj1 PA) (proj1 PB)
                HA1 HA2) as [E1 | E1];
      [| right; intros E; exact (E1 (proj1 (path_eq_inv _ _ _ _ _ _ _ E)))].
    pose proof (T_conv _ _ _ _ _ Hb0 (TE_sym _ _ _ _ (ty_eq_dsubst1 [] _ _ _ d0 E1))) as Hb0'.
    pose proof (T_conv _ _ _ _ _ Hb1 (TE_sym _ _ _ _ (ty_eq_dsubst1 [] _ _ _ d1 E1))) as Hb1'.
    destruct (tmdec Gamma a0 b0 _ PG (plain_ty_dsubst _ _ (proj1 PA)) (proj1 (proj2 PA))
                (proj1 (proj2 PB)) Ha0 Hb0') as [F0 | F0];
      [| right; intros E; exact (F0 (proj1 (proj2 (path_eq_inv _ _ _ _ _ _ _ E))))].
    destruct (tmdec Gamma a1 b1 _ PG (plain_ty_dsubst _ _ (proj1 PA)) (proj2 (proj2 PA))
                (proj2 (proj2 PB)) Ha1 Hb1') as [F1 | F1];
      [left; exact (TE_path [] _ _ _ _ _ _ _ E1 F0 F1)
      | right; intros E; exact (F1 (proj2 (proj2 (path_eq_inv _ _ _ _ _ _ _ E))))].
  - exact (glue_dec n rec Gamma a T f B1 a' T' f' B2 ltac:(lia) ltac:(lia)
      (whd_glue_not _ _ _ _ _ EA) (whd_glue_not _ _ _ _ _ EB) PG PA PB HA HB).
Defined. (* computes: a decider, run by reduction *)

Fixpoint ty_eq_dec_below (n : nat) : ty_eq_decider_below n.
Proof.
  intros Gamma A B Hn PG PA PB HA HB; destruct n as [| n]; [exfalso; abstract lia |].
  pose proof (proj1 (whd_eq _ _ HA)) as HA'; pose proof (proj1 (whd_eq _ _ HB)) as HB'.
  assert (Hn' : ty_size (whd [] A) + ty_size (whd [] B) < S n).
  { abstract (pose proof (whd_size [] A); pose proof (whd_size [] B); lia). }
  destruct (heads_dec n (ty_eq_dec_below n) Gamma _ _ Hn' (whd_idem _ _) (whd_idem _ _) PG
              (plain_whd _ _ PA) (plain_whd _ _ PB) HA' HB')
    as [E | E]; [left | right]; rewrite (whd_iff _ _ _ HA HB); exact E.
Defined. (* computes: a decider, run by reduction *)

(** A decider of type equality under no hypotheses, from one of term
    equality. *)
Definition ty_eq_dec_of : ty_eq_decider :=
  fun Gamma A B => ty_eq_dec_below (S (ty_size A + ty_size B)) Gamma A B (le_n _).

End Decision.

(** Under any cofibration hypotheses, face by face. *)
Definition ty_eq_hyp_dec_of (tmdec : tm_eq_decider) phi Gamma A B :
  plain_ctx Gamma -> plain_ty A -> plain_ty B -> wf_ty phi Gamma A -> wf_ty phi Gamma B -> {ty_eq phi Gamma A B} + {~ ty_eq phi Gamma A B} :=
  ty_eq_hyp_dec (ty_eq_dec_of tmdec) phi Gamma A B.

(** * Examples *)

(** The decider runs by reduction, and compares heads before it asks
    the decider of terms anything. *)
Example ty_eq_dec_of_heads tmdec P0 P1 P2 H1 H2 :
  (if ty_eq_dec_of tmdec [] TBool (TPi TBool TBool) P0 P1 P2 H1 H2 then true else false) = false.
Proof. reflexivity. Qed.
