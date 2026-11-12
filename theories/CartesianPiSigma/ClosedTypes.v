(** Computability of closed types for the canonicity of C1c, after
    Huber, judged under no cofibrations: a type is computable when it
    is well formed and, at every stage, its parts are: the domain of a
    Π or Σ type, with its codomain a computable family; and the line of
    a path type, with its endpoints computable terms
    (ClosedComputability.v) at the line's ends. A family sends
    computable arguments to computable types, and equal ones to equal
    types. Both are closed under substitution of dimensions.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §3: the predicate [I ⊩ A] (p. 6) and
    its monotonicity under substitutions [f : J → I] (Lemma 3.6 (1),
    p. 10); and C1c's OpenTypes.v, whose predicate for open types this
    specializes to closed ones. Departures, as in ClosedComputability.v:
    the predicate recurses on a fuel bounded below by the size of the
    type, and a stage [I] is implicit in the free dimension variables.
    Departures from the paper's rules Pi-C, Si-C and Pa-C (p. 6): the
    family's instances are compared at computable, judgmentally equal
    arguments by judgmental equality of types, where the paper's are
    forced equal at forced equal arguments; and a path type is over a
    line, computable at every stage and dimension, with its endpoints
    computable at the line's ends, where the paper's [Path A a0 a1] is
    over one type [A].
    Moved from ClosedComputability.v, which held both subjects.

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianPiSigma Require Export ClosedComputability.
Import ListNotations.

(** * Types *)

(** [ccomptyn n A], for [n] at least the size of [A]. *)
Fixpoint ccomptyn (n : nat) (A : ty) : Prop :=
  match n with
  | 0 => False
  | S n =>
      wf_ty [] [] A /\
      match A with
      | TBool => True
      | TPi A B | TSigma A B =>
          forall rho,
          ccomptyn n (ty_dsubst rho A) /\
          (forall a, ccomp (ty_dsubst rho A) a -> ccomptyn n (ty_subst1 a (ty_dsubst rho B))) /\
          (forall a a', ccomp (ty_dsubst rho A) a -> ccomp (ty_dsubst rho A) a' ->
             tm_eq [] [] a a' (ty_dsubst rho A) ->
             ty_eq [] [] (ty_subst1 a (ty_dsubst rho B)) (ty_subst1 a' (ty_dsubst rho B)))
      | TPath B a0 a1 =>
          (forall rho r, ccomptyn n (ty_dsubst (dscons r rho) B)) /\
          ccomp (ty_dsubst1 d0 B) a0 /\ ccomp (ty_dsubst1 d1 B) a1
      end
  end.

Lemma ccomptyn_fuel n m A :
  ty_size A <= n -> ty_size A <= m -> ccomptyn n A <-> ccomptyn m A.
Proof.
  revert m A; induction n as [|n IH]; intros m A Hn Hm;
    [pose proof (ty_size_pos A); lia |].
  destruct m as [|m]; [pose proof (ty_size_pos A); lia |].
  cbn [ccomptyn]; destruct A as [| A B | A B | B a0 a1]; cbn [ty_size] in Hn, Hm;
    [reflexivity | | |].
  1-2: split; intros (HA & H); (split; [exact HA |]);
    intros rho; destruct (H rho) as (H1 & H2 & H3);
    (split; [| split; [intros a Ha | exact H3]]);
    first [ refine (proj1 (IH m _ _ _) H1) | refine (proj2 (IH m _ _ _) H1)
          | refine (proj1 (IH m _ _ _) (H2 a Ha)) | refine (proj2 (IH m _ _ _) (H2 a Ha)) ];
    csize_tac.
  split; intros (HA & H & H0 & H1);
    (split; [exact HA | split; [intros rho r | split; assumption]]).
  - refine (proj1 (IH m _ _ _) (H rho r)); csize_tac.
  - refine (proj2 (IH m _ _ _) (H rho r)); csize_tac.
Qed.

Definition ccompty (A : ty) : Prop := ccomptyn (ty_size A) A.

Lemma ccompty_fuel n A : ty_size A <= n -> ccomptyn n A <-> ccompty A.
Proof. intros H; apply ccomptyn_fuel; [exact H | lia]. Qed.

(** The family of a Π or a Σ type. *)
Definition ccompfam (A B : ty) : Prop :=
  forall rho,
  ccompty (ty_dsubst rho A) /\
  (forall a, ccomp (ty_dsubst rho A) a -> ccompty (ty_subst1 a (ty_dsubst rho B))) /\
  (forall a a', ccomp (ty_dsubst rho A) a -> ccomp (ty_dsubst rho A) a' ->
     tm_eq [] [] a a' (ty_dsubst rho A) ->
     ty_eq [] [] (ty_subst1 a (ty_dsubst rho B)) (ty_subst1 a' (ty_dsubst rho B))).

Lemma ccomptyn_fam n A B :
  ty_size A + ty_size B <= n ->
  (forall rho,
   ccomptyn n (ty_dsubst rho A) /\
   (forall a, ccomp (ty_dsubst rho A) a -> ccomptyn n (ty_subst1 a (ty_dsubst rho B))) /\
   (forall a a', ccomp (ty_dsubst rho A) a -> ccomp (ty_dsubst rho A) a' ->
      tm_eq [] [] a a' (ty_dsubst rho A) ->
      ty_eq [] [] (ty_subst1 a (ty_dsubst rho B)) (ty_subst1 a' (ty_dsubst rho B)))) <->
  ccompfam A B.
Proof.
  intros Hn; split; intros H rho; destruct (H rho) as (H1 & H2 & H3);
    (split; [| split; [intros a Ha | exact H3]]).
  - refine (proj1 (ccompty_fuel _ _ _) H1); csize_tac.
  - refine (proj1 (ccompty_fuel _ _ _) (H2 a Ha)); csize_tac.
  - refine (proj2 (ccompty_fuel _ _ _) H1); csize_tac.
  - refine (proj2 (ccompty_fuel _ _ _) (H2 a Ha)); csize_tac.
Qed.

Lemma ccompty_bool : ccompty TBool <-> wf_ty [] [] TBool /\ True.
Proof. reflexivity. Qed.

Lemma ccompty_pi A B :
  ccompty (TPi A B) <-> wf_ty [] [] (TPi A B) /\ ccompfam A B.
Proof. unfold ccompty at 1; cbn [ty_size ccomptyn]; rewrite ccomptyn_fam; [reflexivity | lia]. Qed.

Lemma ccompty_sigma A B :
  ccompty (TSigma A B) <-> wf_ty [] [] (TSigma A B) /\ ccompfam A B.
Proof. unfold ccompty at 1; cbn [ty_size ccomptyn]; rewrite ccomptyn_fam; [reflexivity | lia]. Qed.

Lemma ccompty_path B a0 a1 :
  ccompty (TPath B a0 a1) <->
  wf_ty [] [] (TPath B a0 a1) /\
  (forall rho r, ccompty (ty_dsubst (dscons r rho) B)) /\
  ccomp (ty_dsubst1 d0 B) a0 /\ ccomp (ty_dsubst1 d1 B) a1.
Proof.
  unfold ccompty at 1; cbn [ty_size ccomptyn].
  split; intros (HA & H & H0 & H1);
    (split; [exact HA | split; [intros rho r | split; assumption]]).
  - refine (proj1 (ccompty_fuel _ _ _) (H rho r)); csize_tac.
  - refine (proj2 (ccompty_fuel _ _ _) (H rho r)); csize_tac.
Qed.

Lemma ccompty_wf A : ccompty A -> wf_ty [] [] A.
Proof.
  unfold ccompty; destruct (ty_size A) eqn:E; [pose proof (ty_size_pos A); lia |].
  now intros (H & _).
Qed.

(** * Substitution of dimensions *)

Lemma ccompfam_dsubst sigma A B :
  ccompfam A B -> ccompfam (ty_dsubst sigma A) (ty_dsubst sigma B).
Proof. intros H rho; rewrite !ty_dsubst_comp; exact (H _). Qed.

Theorem ccompty_dsubst sigma A : ccompty A -> ccompty (ty_dsubst sigma A).
Proof.
  intros HA; pose proof (wf_ty_dsubst sigma _ _ (ccompty_wf _ HA)) as Hw'.
  revert HA Hw'; destruct A as [| A B | A B | B a0 a1]; cbn [ty_dsubst map]; intros HA Hw'.
  - exact HA.
  - rewrite ccompty_pi in *; destruct HA as (_ & H).
    split; [exact Hw' | exact (ccompfam_dsubst _ _ _ H)].
  - rewrite ccompty_sigma in *; destruct HA as (_ & H).
    split; [exact Hw' | exact (ccompfam_dsubst _ _ _ H)].
  - rewrite ccompty_path in *; destruct HA as (_ & H & H0 & H1).
    split; [exact Hw' | split; [| split]].
    + intros rho r; rewrite ty_dsubst_dup_dscons; apply H.
    + rewrite ty_dsubst1_dup; apply ccomp_dsubst with (sigma := sigma) in H0.
      unfold ty_dsubst1 in H0; rewrite ty_dsubst_dscons_comp in H0; exact H0.
    + rewrite ty_dsubst1_dup; apply ccomp_dsubst with (sigma := sigma) in H1.
      unfold ty_dsubst1 in H1; rewrite ty_dsubst_dscons_comp in H1; exact H1.
Qed.

(** * Examples *)

Example ccompty_bool_closed : ccompty TBool.
Proof. apply ccompty_bool; split; [apply W_bool, C_nil | exact I]. Qed.
