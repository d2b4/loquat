(** Computability of the types of C1c for normalization, for open
    types judged under no cofibration hypotheses (the terms' predicates
    are in OpenComputability.v): a type is computable when its context
    and itself are well formed and its parts are computable, Kripke over
    substitutions of dimensions and typed renamings at Π and Σ, as the
    terms' predicate at Π is; the family of a Π or Σ type sends
    computable arguments to computable types, and equal ones to equal
    types.

    Source: Written here, following C1b's OpenComputability.v
    (CartesianPaths), whose computability of types this extends with Π
    and Σ, and Huber, Canonicity for Cubical Type Theory, arXiv
    1607.04156v2, §3, rules Pi-C and Si-C (p. 6). Departures: the
    computability of a type carries the well-formedness of its context;
    it is over open contexts and their typed renamings, as C1b's, where
    Huber's is over contexts of dimension names; and the family is
    compared at computable arguments that are judgmentally equal,
    giving judgmentally equal types, where Huber's is compared at
    forced-equal arguments, giving forced-equal types: C1c has no lemma that a type family sends equal
    terms to equal types, which closure under judgmental equality at Σ
    needs (OpenConversion.v).

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianPiSigma Require Export OpenComputability.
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
      end
  end.

Lemma ocomptyn_fuel n m Gamma A :
  ty_size A <= n -> ty_size A <= m -> ocomptyn n Gamma A <-> ocomptyn m Gamma A.
Proof.
  revert m Gamma A; induction n as [|n IH]; intros m Gamma A Hn Hm;
    [pose proof (ty_size_pos A); lia |].
  destruct m as [|m]; [pose proof (ty_size_pos A); lia |].
  cbn [ocomptyn]; destruct A as [| A B | A B | B a0 a1]; cbn [ty_size] in Hn, Hm;
    [reflexivity | | |].
  1-2: split; intros (HG & HA & H); (split; [exact HG | split; [exact HA |]]);
    intros rho xi Delta Hxi HD; destruct (H _ _ _ Hxi HD) as (H1 & H2 & H3);
    (split; [| split; [intros a Ha | exact H3]]);
    first [ refine (proj1 (IH m _ _ _ _) H1) | refine (proj2 (IH m _ _ _ _) H1)
          | refine (proj1 (IH m _ _ _ _) (H2 a Ha)) | refine (proj2 (IH m _ _ _ _) (H2 a Ha)) ];
    size_tac.
  split; intros (HG & HA & H & H0 & H1);
    (split; [exact HG | split; [exact HA | split; [intros rho r | split; assumption]]]).
  - refine (proj1 (IH m _ _ _ _) (H rho r)); size_tac.
  - refine (proj2 (IH m _ _ _ _) (H rho r)); size_tac.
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

Lemma ocompty_wf Gamma A : ocompty Gamma A -> wf_ctx [] Gamma /\ wf_ty [] Gamma A.
Proof.
  unfold ocompty; destruct (ty_size A) eqn:E; [pose proof (ty_size_pos A); lia |].
  now intros (H1 & H2 & _).
Qed.

(** * Examples *)

Example ocompty_bool_empty : ocompty [] TBool.
Proof. apply ocompty_bool; split; [constructor | split; [repeat constructor | exact I]]. Qed.
