(** Canonical forms of C5 at the types where readback may write a stuck
    composition, for C5's consistency (part (w1) of
    docs/plans/c5-cons.md). A normal form at the booleans, the natural
    numbers, the empty type, a sum or an identity type whose head is
    not neutral is canonical there ([nf_canon]): NfOfInv.v's inversion
    gives its head's type, which NbeDistinct.v's distinct formers make
    the given one. Canonical forms of different heads are not equal in
    the empty context ([canon_head_eq]): [zero] and a successor, and the two
    injections, read back at any fuel that reads them at all to normal
    forms of their own heads, as [true] and [false] do in
    Consistency.v.

    Source: Written here, following C5's Consistency.v, through
    LibCubical's ConsistencyRow.v, whose argument it repeats at the
    natural numbers and sums.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianTarget Require Import Evaluation NfOfInv NbeDistinct NbeCompleteness
  ConsistencyWritten.
From Loquat.CartesianTarget Require Consistency.
Import ListNotations.

(** * Canonical forms *)

(** The types whose compositions readback tests before it writes one
    stuck. *)
Definition stuck_type (T : ty) : Prop :=
  match T with TBool | TNat | TEmpty | TSum _ _ | TId _ _ _ => True | _ => False end.

(** A normal form there whose head is not neutral is canonical. *)
Theorem nf_canon Gamma T u v : nf_of Gamma T u v -> ~ ne_head v -> stuck_type T ->
  canon_head T v <> None.
Proof.
  intros H Hn HT; destruct (nf_of_inv _ _ _ _ H) as (w0 & A0 & Hr & _ & EA).
  destruct v; cbn in Hn, Hr; try (exfalso; exact (Hn I));
    try match goal with |- canon_head _ (com ?X _ _ _ _ _) <> None => destruct X; cbn in Hn, Hr end;
    try (exfalso; exact (Hn I));
    repeat match goal with
           | H : exists _, _ |- _ => destruct H as [? H]
           | H : _ /\ _ |- _ => destruct H
           end; subst;
    try match goal with Hne : ne_of _ _ _ _ |- _ => exfalso; exact (Hn (ne_of_head _ _ _ _ Hne)) end;
    destruct T; cbn in HT; try contradiction; cbn; try discriminate; exfalso;
    try match goal with
        | Hg : nfglue_of _ _ _ _ _ _ _ _ _ |- _ =>
            inversion Hg; subst;
              refine (ty_eq_glue_former _ _ _ _ _ _ _ _ _ EA); [reflexivity | assumption]
        end;
    pose proof (ty_eq_former _ _ _ _ _ EA eq_refl eq_refl) as E; lia.
Qed.

(** A canonical normal form there is the normal form of a canonical
    term of its head, equal to the given one. *)
Lemma nf_canon_eq Gamma T u v : nf_of Gamma T u v -> canon_head T v <> None ->
  exists u', tm_eq [] Gamma u u' T /\ canon_head T u' = canon_head T v.
Proof.
  intros H Hc; destruct (nf_of_inv _ _ _ _ H) as (w0 & A0 & Hr & E & EA).
  destruct T, v; cbn in Hc; try (exfalso; exact (Hc eq_refl)); cbn in Hr;
    repeat match goal with
           | H : exists _, _ |- _ => destruct H as [? H]
           | H : _ /\ _ |- _ => destruct H
           end; subst;
    match goal with
    | H' : tm_eq [] _ w0 ?c _ |- _ =>
        assert_fails (constr_eq c u); exists c;
        split; [exact (E_conv _ _ _ _ _ _ (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ E) H') EA) | reflexivity]
    end.
Qed.

(** The head of a canonical form is kept by a dimension substitution,
    of the term or of its type. *)
Lemma canon_head_tm_dsubst sigma T t : canon_head T (tm_dsubst sigma t) = canon_head T t.
Proof. destruct t; destruct T; reflexivity. Qed.

Lemma canon_head_ty_dsubst sigma T t : canon_head (ty_dsubst sigma T) t = canon_head T t.
Proof. destruct T; reflexivity. Qed.

Lemma stuck_type_dsubst sigma T : stuck_type T -> stuck_type (ty_dsubst sigma T).
Proof. destruct T; easy. Qed.

(** * Different heads are not equal *)

Lemma nat_zero_succ x : ~ tm_eq [] [] tzero (tsucc x) TNat.
Proof.
  intros H; destruct (nbe_complete _ _ _ _ H) as (v & ([| n] & Hn) & ([| m] & Hm));
    try discriminate.
  unfold norm in Hn, Hm; cbn in Hn, Hm; injection Hn as <-.
  destruct (eval m x _ _ _); discriminate.
Qed.

Lemma sum_inl_inr A B x y : ~ tm_eq [] [] (tinl x) (tinr y) (TSum A B).
Proof.
  intros H; destruct (nbe_complete _ _ _ _ H) as (v & ([| n] & Hn) & ([| m] & Hm));
    try discriminate.
  unfold norm in Hn, Hm; cbn in Hn, Hm.
  destruct (readback n A _ _ _); [| discriminate]; injection Hn as <-.
  destruct (readback m B _ _ _); discriminate.
Qed.

(** Two canonical forms equal in the empty context have one head. *)
Theorem canon_head_eq T u u' : tm_eq [] [] u u' T -> canon_head T u <> None -> canon_head T u' <> None ->
  canon_head T u = canon_head T u'.
Proof.
  intros H Hu Hu'; destruct T; cbn in Hu, Hu' |- *; try contradiction;
    destruct u; try contradiction; destruct u'; try contradiction; try reflexivity; exfalso.
  - exact (Consistency.consistency H).
  - exact (Consistency.consistency (E_sym _ _ _ _ _ H)).
  - exact (nat_zero_succ _ H).
  - exact (nat_zero_succ _ (E_sym _ _ _ _ _ H)).
  - exact (sum_inl_inr _ _ _ _ H).
  - exact (sum_inl_inr _ _ _ _ (E_sym _ _ _ _ _ H)).
Qed.
