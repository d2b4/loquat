(** Computability predicates for the canonicity of C1c, after Huber,
    for closed terms and types judged under no cofibrations: a term is
    computable at [bool] when it is judgmentally equal to [true] or
    [false]; at a Π type when, after every substitution of dimensions,
    its application to a computable argument is computable; at a Σ
    type when, after every substitution of dimensions, its projections
    are computable; and at a path type when each of its applications,
    at any dimension term and after any substitution of dimensions, is
    computable at the line's instance. A type is computable when its
    parts are, at every stage, and a family sends computable arguments
    to computable types, and equal ones to equal types. Both are
    closed under substitution of dimensions.

    Source: Written here, following C1b's Computability.v
    (CartesianPaths), whose predicates at [bool] and path types these
    restate for C1c's judgments, and through it Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, §3 (pp. 5–13): the
    predicates [I ⊩ A] (p. 6) and [I ⊩ u : A] (Cases Pi-C, Si-C and
    Pa-C, pp. 7–8), and their monotonicity under substitutions
    [f : J → I] (Lemma 3.6, p. 10); and C1c's OpenComputability.v and
    OpenTypes.v, whose predicates for open terms these specialize to
    closed ones, with [bool] read by constants instead of normal forms.
    Departures, as in C1b and C1c's predicates for open terms: the
    predicates recurse on a fuel bounded below by the size of the type;
    a stage [I] is implicit in the free dimension variables; and forced
    equality is judgmental equality.

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.Consistency,
    CartesianPiSigma.Injectivity, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianPiSigma Require Export Consistency Injectivity.
Import ListNotations.

Ltac csize_tac :=
  repeat rewrite ?ty_size_dsubst, ?ty_size_subst1 in *; cbn [ty_size] in *; lia.

(** * Terms *)

(** [ccompn n A u], for [n] at least the size of [A]. *)
Fixpoint ccompn (n : nat) (A : ty) (u : tm) : Prop :=
  match n with
  | 0 => False
  | S n =>
      has_ty [] [] u A /\
      match A with
      | TBool => exists c, is_bool c /\ tm_eq [] [] u c TBool
      | TPi A B =>
          forall rho a, ccompn n (ty_dsubst rho A) a ->
          ccompn n (ty_subst1 a (ty_dsubst rho B)) (app (tm_dsubst rho u) a)
      | TSigma A B =>
          forall rho,
          ccompn n (ty_dsubst rho A) (fst (tm_dsubst rho u)) /\
          ccompn n (ty_subst1 (fst (tm_dsubst rho u)) (ty_dsubst rho B)) (snd (tm_dsubst rho u))
      | TPath B a0 a1 =>
          forall rho r, ccompn n (ty_dsubst (dscons r rho) B) (papp (tm_dsubst rho u) r)
      end
  end.

Lemma ccompn_fuel n m A u :
  ty_size A <= n -> ty_size A <= m -> ccompn n A u <-> ccompn m A u.
Proof.
  revert m A u; induction n as [|n IH]; intros m A u Hn Hm;
    [pose proof (ty_size_pos A); lia |].
  destruct m as [|m]; [pose proof (ty_size_pos A); lia |].
  cbn [ccompn]; destruct A as [| A B | A B | B a0 a1]; cbn [ty_size] in Hn, Hm.
  - reflexivity.
  - split; intros [Hu H]; split; try exact Hu; intros rho a Ha.
    + refine (proj1 (IH m _ _ _ _) (H _ _ (proj2 (IH m _ _ _ _) Ha))); csize_tac.
    + refine (proj2 (IH m _ _ _ _) (H _ _ (proj1 (IH m _ _ _ _) Ha))); csize_tac.
  - split; intros [Hu H]; split; try exact Hu; intros rho;
      destruct (H rho) as [H1 H2]; split.
    + refine (proj1 (IH m _ _ _ _) H1); csize_tac.
    + refine (proj1 (IH m _ _ _ _) H2); csize_tac.
    + refine (proj2 (IH m _ _ _ _) H1); csize_tac.
    + refine (proj2 (IH m _ _ _ _) H2); csize_tac.
  - split; intros [Hu H]; split; try exact Hu; intros rho r.
    + refine (proj1 (IH m _ _ _ _) (H rho r)); csize_tac.
    + refine (proj2 (IH m _ _ _ _) (H rho r)); csize_tac.
Qed.

Definition ccomp (A : ty) (u : tm) : Prop := ccompn (ty_size A) A u.

Lemma ccomp_fuel n A u : ty_size A <= n -> ccompn n A u <-> ccomp A u.
Proof. intros H; apply ccompn_fuel; [exact H | lia]. Qed.

Lemma ccomp_bool u :
  ccomp TBool u <-> has_ty [] [] u TBool /\ exists c, is_bool c /\ tm_eq [] [] u c TBool.
Proof. reflexivity. Qed.

Lemma ccomp_pi A B u :
  ccomp (TPi A B) u <->
  has_ty [] [] u (TPi A B) /\
  forall rho a, ccomp (ty_dsubst rho A) a ->
  ccomp (ty_subst1 a (ty_dsubst rho B)) (app (tm_dsubst rho u) a).
Proof.
  unfold ccomp at 1; cbn [ty_size ccompn].
  split; intros [Hu H]; split; try exact Hu; intros rho a Ha.
  - refine (proj1 (ccomp_fuel _ _ _ _) (H _ _ (proj2 (ccomp_fuel _ _ _ _) Ha))); csize_tac.
  - refine (proj2 (ccomp_fuel _ _ _ _) (H _ _ (proj1 (ccomp_fuel _ _ _ _) Ha))); csize_tac.
Qed.

Lemma ccomp_sigma A B u :
  ccomp (TSigma A B) u <->
  has_ty [] [] u (TSigma A B) /\
  forall rho,
  ccomp (ty_dsubst rho A) (fst (tm_dsubst rho u)) /\
  ccomp (ty_subst1 (fst (tm_dsubst rho u)) (ty_dsubst rho B)) (snd (tm_dsubst rho u)).
Proof.
  unfold ccomp at 1; cbn [ty_size ccompn].
  split; intros [Hu H]; split; try exact Hu; intros rho;
    destruct (H rho) as [H1 H2]; split.
  - refine (proj1 (ccomp_fuel _ _ _ _) H1); csize_tac.
  - refine (proj1 (ccomp_fuel _ _ _ _) H2); csize_tac.
  - refine (proj2 (ccomp_fuel _ _ _ _) H1); csize_tac.
  - refine (proj2 (ccomp_fuel _ _ _ _) H2); csize_tac.
Qed.

Lemma ccomp_path B a0 a1 u :
  ccomp (TPath B a0 a1) u <->
  has_ty [] [] u (TPath B a0 a1) /\
  forall rho r, ccomp (ty_dsubst (dscons r rho) B) (papp (tm_dsubst rho u) r).
Proof.
  unfold ccomp at 1; cbn [ty_size ccompn].
  split; intros [Hu H]; split; try exact Hu; intros rho r.
  - refine (proj1 (ccomp_fuel _ _ _ _) (H rho r)); csize_tac.
  - refine (proj2 (ccomp_fuel _ _ _ _) (H rho r)); csize_tac.
Qed.

Lemma ccomp_typed A u : ccomp A u -> has_ty [] [] u A.
Proof.
  unfold ccomp; destruct (ty_size A) eqn:E; [pose proof (ty_size_pos A); lia |].
  now intros [H _].
Qed.

(** * The constants of [bool] *)

Lemma bool_const_unique c c' :
  is_bool c -> is_bool c' -> tm_eq [] [] c c' TBool -> c = c'.
Proof.
  intros [-> | ->] [-> | ->] H; try reflexivity; exfalso; apply consistency;
    [exact H | apply E_sym, H].
Qed.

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

Theorem ccomp_dsubst sigma A u :
  ccomp A u -> ccomp (ty_dsubst sigma A) (tm_dsubst sigma u).
Proof.
  intros Hu'; pose proof (has_ty_dsubst sigma _ _ _ (ccomp_typed _ _ Hu')) as Hs.
  revert Hu' Hs; destruct A as [| A B | A B | B a0 a1]; cbn [ty_dsubst map]; intros Hu' Hs.
  - rewrite ccomp_bool in *; destruct Hu' as [_ (c & Hc & Huc)].
    split; [exact Hs |]; exists c; split; [exact Hc |].
    pose proof (tm_eq_dsubst sigma _ _ _ _ Huc) as H.
    destruct Hc as [-> | ->]; exact H.
  - rewrite ccomp_pi in *; destruct Hu' as [_ H]; split; [exact Hs |].
    intros rho a Ha; rewrite tm_dsubst_comp, !ty_dsubst_comp in *; exact (H _ a Ha).
  - rewrite ccomp_sigma in *; destruct Hu' as [_ H]; split; [exact Hs |].
    intros rho; rewrite tm_dsubst_comp, !ty_dsubst_comp; apply H.
  - rewrite ccomp_path in *; destruct Hu' as [_ H]; split; [exact Hs |].
    intros rho r; rewrite tm_dsubst_comp, ty_dsubst_dup_dscons; apply H.
Qed.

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

Example ccomp_true : ccomp TBool ttrue.
Proof.
  apply ccomp_bool; split; [apply T_true, C_nil |].
  exists ttrue; split; [now left | apply E_refl, T_true, C_nil].
Qed.

Example ccompty_bool_closed : ccompty TBool.
Proof. apply ccompty_bool; split; [apply W_bool, C_nil | exact I]. Qed.
