(** Computability of the types of C2 for normalization, for open types
    judged under no cofibration hypotheses (the terms' predicates are
    in OpenComputability.v): C1c's, at [bool], Π, Σ and path types, and
    a Glue type is computable when its context and itself are well
    formed, its [B] is computable after every substitution of
    dimensions, and, after every substitution of dimensions at which
    its cofibration holds, its [T] is computable and its equivalence is
    a computable term.

    Source: Written here, following C1c's OpenTypes.v
    (CartesianPiSigma), whose computability of types this restates for
    C2's judgments, keeping its departures (the computability of a
    type carries the well-formedness of its context, and the equality
    of a family's instances is judgmental), and Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, §3, rule Gl-C (p. 7).
    Departures from Huber's rule: it asks for [T] computable under the
    cofibration where Huber's asks for the type of equivalences from
    [T] to [B]; it does not ask that the cofibration fail, since a Glue
    type here is not reduced before its computability is asked; and
    [B] is computable at every substitution of dimensions, as C1c's
    families are, where Huber's asks it at every stage through the
    induction.

    System: CartesianGlue. Layer: semantic metatheory.
    Dependencies: CartesianGlue.OpenComputability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianGlue Require Export OpenComputability.
Import ListNotations.

(** [ocomptyn n Γ A], for [n] at least the size of [A]. *)
Fixpoint ocomptyn (n : nat) (Gamma : list ty) (A : ty) : Prop :=
  match n with
  | 0 => False
  | S n =>
      wf_ctx [] Gamma /\ wf_ty [] Gamma A /\
      match A with
      | TBool => True
      | TPi A B | TSigma A B =>
          forall rho xi Delta, ren_ok xi (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
          ocomptyn n Delta (ty_ren xi (ty_dsubst rho A)) /\
          (forall a, ocomp Delta (ty_ren xi (ty_dsubst rho A)) a ->
             ocomptyn n Delta (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst rho B)))) /\
          (forall a a', ocomp Delta (ty_ren xi (ty_dsubst rho A)) a ->
             ocomp Delta (ty_ren xi (ty_dsubst rho A)) a' ->
             tm_eq [] Delta a a' (ty_ren xi (ty_dsubst rho A)) ->
             ty_eq [] Delta (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst rho B)))
               (ty_subst1 a' (ty_ren (up_ren xi) (ty_dsubst rho B))))
      | TPath B a0 a1 =>
          (forall rho r, ocomptyn n (dctx rho Gamma) (ty_dsubst (dscons r rho) B)) /\
          ocomp Gamma (ty_dsubst1 d0 B) a0 /\ ocomp Gamma (ty_dsubst1 d1 B) a1
      | TGlue a T f B =>
          (forall rho, ocomptyn n (dctx rho Gamma) (ty_dsubst rho B)) /\
          (forall rho, entails [] (csubst rho a) ->
           ocomptyn n (dctx rho Gamma) (ty_dsubst rho T) /\
           ocomp (dctx rho Gamma) (equiv (ty_dsubst rho T) (ty_dsubst rho B))
             (tm_dsubst rho f))
      end
  end.

Lemma ocomptyn_fuel n m Gamma A :
  ty_size A <= n -> ty_size A <= m -> ocomptyn n Gamma A <-> ocomptyn m Gamma A.
Proof.
  revert m Gamma A; induction n as [|n IH]; intros m Gamma A Hn Hm;
    [pose proof (ty_size_pos A); lia |].
  destruct m as [|m]; [pose proof (ty_size_pos A); lia |].
  cbn [ocomptyn]; destruct A as [| A B | A B | B a0 a1 | a T f B]; cbn [ty_size] in Hn, Hm;
    [reflexivity | | | |].
  1-2: split; intros (HG & HA & H); (split; [exact HG | split; [exact HA |]]);
    intros rho xi Delta Hxi HD; destruct (H _ _ _ Hxi HD) as (H1 & H2 & H3);
    (split; [| split; [intros a Ha | exact H3]]);
    first [ refine (proj1 (IH m _ _ _ _) H1) | refine (proj2 (IH m _ _ _ _) H1)
          | refine (proj1 (IH m _ _ _ _) (H2 a Ha)) | refine (proj2 (IH m _ _ _ _) (H2 a Ha)) ];
    size_tac.
  - split; intros (HG & HA & H & H0 & H1);
      (split; [exact HG | split; [exact HA | split; [intros rho r | split; assumption]]]).
    + refine (proj1 (IH m _ _ _ _) (H rho r)); size_tac.
    + refine (proj2 (IH m _ _ _ _) (H rho r)); size_tac.
  - split; intros (HG & HA & HB & HT);
      (split; [exact HG | split; [exact HA | split; intros rho; [| intros Ha]]]);
      try (destruct (HT rho Ha) as [HT' Hf]; split; [| exact Hf]).
    + refine (proj1 (IH m _ _ _ _) (HB rho)); size_tac.
    + refine (proj1 (IH m _ _ _ _) HT'); size_tac.
    + refine (proj2 (IH m _ _ _ _) (HB rho)); size_tac.
    + refine (proj2 (IH m _ _ _ _) HT'); size_tac.
Qed.

Definition ocompty (Gamma : list ty) (A : ty) : Prop := ocomptyn (ty_size A) Gamma A.

Lemma ocompty_fuel n Gamma A : ty_size A <= n -> ocomptyn n Gamma A <-> ocompty Gamma A.
Proof. intros H; apply ocomptyn_fuel; [exact H | lia]. Qed.

(** The family of a Π or a Σ type: computable at every stage, sending
    computable arguments to computable types, and equal ones to equal
    types. *)
Definition ocompfam (Gamma : list ty) (A B : ty) : Prop :=
  forall rho xi Delta, ren_ok xi (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
  ocompty Delta (ty_ren xi (ty_dsubst rho A)) /\
  (forall a, ocomp Delta (ty_ren xi (ty_dsubst rho A)) a ->
     ocompty Delta (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst rho B)))) /\
  (forall a a', ocomp Delta (ty_ren xi (ty_dsubst rho A)) a ->
     ocomp Delta (ty_ren xi (ty_dsubst rho A)) a' ->
     tm_eq [] Delta a a' (ty_ren xi (ty_dsubst rho A)) ->
     ty_eq [] Delta (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst rho B)))
       (ty_subst1 a' (ty_ren (up_ren xi) (ty_dsubst rho B)))).

Lemma ocomptyn_fam n Gamma A B :
  ty_size A + ty_size B <= n ->
  (forall rho xi Delta, ren_ok xi (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
   ocomptyn n Delta (ty_ren xi (ty_dsubst rho A)) /\
   (forall a, ocomp Delta (ty_ren xi (ty_dsubst rho A)) a ->
      ocomptyn n Delta (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst rho B)))) /\
   (forall a a', ocomp Delta (ty_ren xi (ty_dsubst rho A)) a ->
      ocomp Delta (ty_ren xi (ty_dsubst rho A)) a' ->
      tm_eq [] Delta a a' (ty_ren xi (ty_dsubst rho A)) ->
      ty_eq [] Delta (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst rho B)))
        (ty_subst1 a' (ty_ren (up_ren xi) (ty_dsubst rho B))))) <->
  ocompfam Gamma A B.
Proof.
  intros Hn; split; intros H rho xi Delta Hxi HD; destruct (H _ _ _ Hxi HD) as (H1 & H2 & H3);
    (split; [| split; [intros a Ha | exact H3]]).
  - refine (proj1 (ocompty_fuel _ _ _ _) H1); size_tac.
  - refine (proj1 (ocompty_fuel _ _ _ _) (H2 a Ha)); size_tac.
  - refine (proj2 (ocompty_fuel _ _ _ _) H1); size_tac.
  - refine (proj2 (ocompty_fuel _ _ _ _) (H2 a Ha)); size_tac.
Qed.

Lemma ocompty_bool Gamma : ocompty Gamma TBool <-> wf_ctx [] Gamma /\ wf_ty [] Gamma TBool /\ True.
Proof. reflexivity. Qed.

Lemma ocompty_pi Gamma A B :
  ocompty Gamma (TPi A B) <->
  wf_ctx [] Gamma /\ wf_ty [] Gamma (TPi A B) /\ ocompfam Gamma A B.
Proof.
  unfold ocompty at 1; cbn [ty_size ocomptyn].
  rewrite ocomptyn_fam; [reflexivity | lia].
Qed.

Lemma ocompty_sigma Gamma A B :
  ocompty Gamma (TSigma A B) <->
  wf_ctx [] Gamma /\ wf_ty [] Gamma (TSigma A B) /\ ocompfam Gamma A B.
Proof.
  unfold ocompty at 1; cbn [ty_size ocomptyn].
  rewrite ocomptyn_fam; [reflexivity | lia].
Qed.

Lemma ocompty_path Gamma B a0 a1 :
  ocompty Gamma (TPath B a0 a1) <->
  wf_ctx [] Gamma /\ wf_ty [] Gamma (TPath B a0 a1) /\
  (forall rho r, ocompty (dctx rho Gamma) (ty_dsubst (dscons r rho) B)) /\
  ocomp Gamma (ty_dsubst1 d0 B) a0 /\ ocomp Gamma (ty_dsubst1 d1 B) a1.
Proof.
  unfold ocompty at 1; cbn [ty_size ocomptyn].
  split; intros (HG & HA & H & H0 & H1);
    (split; [exact HG | split; [exact HA | split; [intros rho r | split; assumption]]]).
  - refine (proj1 (ocompty_fuel _ _ _ _) (H rho r)); size_tac.
  - refine (proj2 (ocompty_fuel _ _ _ _) (H rho r)); size_tac.
Qed.

Lemma ocompty_glue Gamma a T f B :
  ocompty Gamma (TGlue a T f B) <->
  wf_ctx [] Gamma /\ wf_ty [] Gamma (TGlue a T f B) /\
  (forall rho, ocompty (dctx rho Gamma) (ty_dsubst rho B)) /\
  (forall rho, entails [] (csubst rho a) ->
   ocompty (dctx rho Gamma) (ty_dsubst rho T) /\
   ocomp (dctx rho Gamma) (equiv (ty_dsubst rho T) (ty_dsubst rho B)) (tm_dsubst rho f)).
Proof.
  unfold ocompty at 1; cbn [ty_size ocomptyn].
  split; intros (HG & HA & HB & HT);
    (split; [exact HG | split; [exact HA | split; intros rho; [| intros Ha]]]);
    try (destruct (HT rho Ha) as [HT' Hf]; split; [| exact Hf]).
  - refine (proj1 (ocompty_fuel _ _ _ _) (HB rho)); size_tac.
  - refine (proj1 (ocompty_fuel _ _ _ _) HT'); size_tac.
  - refine (proj2 (ocompty_fuel _ _ _ _) (HB rho)); size_tac.
  - refine (proj2 (ocompty_fuel _ _ _ _) HT'); size_tac.
Qed.

Lemma ocompty_wf Gamma A : ocompty Gamma A -> wf_ctx [] Gamma /\ wf_ty [] Gamma A.
Proof.
  unfold ocompty; destruct (ty_size A) eqn:E; [pose proof (ty_size_pos A); lia |].
  now intros (H1 & H2 & _).
Qed.

(** * Examples *)

Example ocompty_bool_empty : ocompty [] TBool.
Proof. apply ocompty_bool; split; [constructor | split; [repeat constructor | exact I]]. Qed.
