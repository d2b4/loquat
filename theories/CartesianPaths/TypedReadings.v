(** Well-typed readings of C1b and C1b-SNe: a reading of a path type
    is a function whose values at [0] and [1] are the type's endpoints
    and whose values on its line are again well typed, and a reading of
    a type is well formed when its line is and its endpoints are well
    typed. Both respect equality of readings and renaming of term
    variables, and reflected neutrals are well typed.

    Source: Written here, following Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023, §6.1
    (the PER model, pp. 23-26) and §6.2 (p. 27), first written in
    CartesianPaths_SNe's Model.v. Departure: the model needs no partial
    equivalence of its own, since two values are related when their
    readings are equal at every stage. C1b-SNe uses this file.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.ReadingLaws.

    License: MIT. *)

From Loquat.CartesianPaths Require Export ReadingLaws.

(** * Well-typed readings *)

Fixpoint rtyped (s : shape) (A : rty) (a : rd) : Prop :=
  match s with
  | SBool => match a with RNf _ => True | RPath _ => False end
  | SPath s =>
      match a with
      | RPath f =>
          req (f d0) (rend0 A) /\ req (f d1) (rend1 A) /\
          forall r, rtyped s (rline A r) (f r)
      | RNf _ => False
      end
  end.

Fixpoint rwf (s : shape) (A : rty) : Prop :=
  match s with
  | SBool => match A with RTBool => True | RTPath _ _ _ => False end
  | SPath s =>
      match A with
      | RTPath L e0 e1 =>
          (forall r, rwf s (L r)) /\ rtyped s (L d0) e0 /\ rtyped s (L d1) e1
      | RTBool => False
      end
  end.

Lemma rtyped_req s A a b : rtyped s A a -> req a b -> rtyped s A b.
Proof.
  revert A a b; induction s as [| s IH]; intros A [t | f] [t' | g];
    simpl; try tauto.
  intros (H0 & H1 & H) Hfg; split; [| split].
  - eapply req_trans; [apply req_sym, Hfg | exact H0].
  - eapply req_trans; [apply req_sym, Hfg | exact H1].
  - intros r; eapply IH; [apply H | apply Hfg].
Qed.

Lemma rtyped_rteq s A B a : rtyped s A a -> rteq A B -> rtyped s B a.
Proof.
  revert A B a; induction s as [| s IH]; intros A B [t | f]; simpl; try tauto.
  intros (H0 & H1 & H) HAB; split; [| split].
  - eapply req_trans; [exact H0 | now apply rend0_rteq].
  - eapply req_trans; [exact H1 | now apply rend1_rteq].
  - intros r; eapply IH; [apply H | now apply rline_rteq].
Qed.

Lemma rwf_rteq s A B : rwf s A -> rteq A B -> rwf s B.
Proof.
  revert A B; induction s as [| s IH]; intros [| L e0 e1] [| L' e0' e1'];
    simpl; try tauto.
  intros (HL & H0 & H1) (HLL & H0' & H1'); split; [| split].
  - intros r; eapply IH; [apply HL | apply HLL].
  - eapply rtyped_rteq; [eapply rtyped_req; [exact H0 | exact H0'] | apply HLL].
  - eapply rtyped_rteq; [eapply rtyped_req; [exact H1 | exact H1'] | apply HLL].
Qed.

(** Reflection: a neutral read at a well-formed type is well typed. *)
Lemma rreflect_typed s A e : rwf s A -> rtyped s A (rreflect A e).
Proof.
  revert A e; induction s as [| s IH]; intros [| L e0 e1] e; simpl; try tauto.
  intros (HL & H0 & H1); split; [| split]; try apply req_refl.
  intros [| | j]; auto.
Qed.

Lemma rtyped_path s A a : rtyped (SPath s) A a -> exists f, a = RPath f.
Proof. destruct a; simpl; [tauto | eauto]. Qed.

(** Renaming the term variables of a reading keeps it well typed. *)
Lemma rtyped_ren xi s A a :
  rtyped s A a -> rtyped s (rty_ren xi A) (rd_ren xi a).
Proof.
  revert A a; induction s as [| s IH]; intros A [t | f]; simpl; try tauto.
  intros (H0 & H1 & H); split; [| split].
  - rewrite <- rend0_ren. now apply rd_ren_req.
  - rewrite <- rend1_ren. now apply rd_ren_req.
  - intros r. rewrite <- rline_ren. apply IH, H.
Qed.

Lemma rwf_ren xi s A : rwf s A -> rwf s (rty_ren xi A).
Proof.
  revert A; induction s as [| s IH]; intros [| L e0 e1]; simpl; try tauto.
  intros (HL & H0 & H1); split; [| split].
  - intros r; apply IH, HL.
  - exact (rtyped_ren xi _ _ _ H0).
  - exact (rtyped_ren xi _ _ _ H1).
Qed.
