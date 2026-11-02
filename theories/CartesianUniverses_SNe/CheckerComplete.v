(** Completeness of C4-SNe's checker: it accepts every well-formed
    type, and infers for every typed term a type equal to each of its
    types.

    Source: Written here, for the rules of [Typing.v], after
    CartesianPaths_SNe.CheckerComplete (C1b-SNe), by induction on the
    fuel of Checker.v, given at least the size of the input. The
    inversion of typing follows C1b-SNe's [has_ty_inv]: a derivation is
    its head's rule followed by conversions. Where C1b-SNe inverts
    equality of path types, the normal form of a type equal to a path
    type is read by completeness of normalization (Completeness.v) and
    the normal form of path types (NormLaws.v).

    System: CartesianUniverses_SNe. Layer: algorithms.
    Dependencies: CartesianUniverses_SNe.CheckerSound, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool PeanoNat Lia.
From Loquat.CartesianUniverses_SNe Require Export CheckerSound.
Import ListNotations.

(** * Inversion of typing *)

(** Equal, or judgmentally equal. *)
Definition ty_eq_rc (Gamma : list ty) (A B : ty) : Prop := A = B \/ ty_eq Gamma A B.

(** The premises of the rule of [t]'s head, with [X] the type it
    gives. *)
Definition typed_as (Gamma : list ty) (t : tm) (X : ty) : Prop :=
  match t with
  | var n => wf_ctx Gamma /\ in_ctx Gamma n X
  | ttrue | tfalse => wf_ctx Gamma /\ X = TBool
  | tif C u v1 v2 =>
      C = ty_ren S X /\ wf_ty Gamma X /\ has_ty Gamma u TBool /\
      has_ty Gamma v1 X /\ has_ty Gamma v2 X
  | plam t =>
      exists A a0 a1, X = TPath A a0 a1 /\ has_ty (dshift_ctx Gamma) t A /\
        tm_eq Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) /\
        tm_eq Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A)
  | papp t r => exists A a0 a1, has_ty Gamma t (TPath A a0 a1) /\ X = ty_dsubst1 r A
  | cbool l => wf_ctx Gamma /\ l = 0 /\ X = TU 0
  | cpath a a0 a1 =>
      X = TU 0 /\ has_ty (dshift_ctx Gamma) a (TU 0) /\
      has_ty Gamma a0 (TEl (tm_dsubst1 d0 a)) /\ has_ty Gamma a1 (TEl (tm_dsubst1 d1 a))
  | _ => False
  end.

Theorem has_ty_inv Gamma t B :
  has_ty Gamma t B -> exists X, typed_as Gamma t X /\ ty_eq_rc Gamma X B.
Proof.
  induction 1 as [| | | | | | | | Gamma t A B _ (X & HX & HXA) HAB];
    try solve [eexists; split; [simpl; eauto 10 | left; reflexivity]].
  exists X; split; [exact HX | right].
  destruct HXA as [-> | HXA]; [exact HAB | exact (TE_trans _ _ _ _ HXA HAB)].
Qed.

Lemma rc_to_eq Gamma T X : wf_ty Gamma T -> ty_eq_rc Gamma T X -> ty_eq Gamma T X.
Proof. intros HT [<- | H]; [exact (TE_refl _ _ HT) | exact H]. Qed.

(** * Completeness *)

Definition infer_complete_k k t : Prop :=
  forall Gamma B, has_ty Gamma t B -> exists T, infer_k k Gamma t = Some T /\ ty_eq Gamma T B.

Lemma against_complete k Gamma t A :
  infer_complete_k k t -> has_ty Gamma t A -> wf_ty Gamma A ->
  against Gamma (infer_k k Gamma t) A = true.
Proof.
  intros IH Ht HA; destruct (IH _ _ Ht) as (T & -> & HT); simpl.
  exact (proj2 (conv_ty_spec _ _ _ (proj1 (ty_eq_wf _ _ _ HT)) HA) HT).
Qed.

(** A term whose type is inferred as the one its rule gives. *)
Lemma infer_complete_of k t :
  (forall Gamma B, has_ty Gamma t B ->
     exists X, wf_ty Gamma X /\ ty_eq_rc Gamma X B /\ infer_k k Gamma t = Some X) ->
  infer_complete_k k t.
Proof.
  intros H Gamma B Ht; destruct (H _ _ Ht) as (X & HX & HXB & E).
  exists X; split; [exact E | exact (rc_to_eq _ _ _ HX HXB)].
Qed.

Lemma has_ty_wf_ctx Gamma t A : has_ty Gamma t A -> wf_ctx Gamma.
Proof. apply judg_wf_ctx. Qed.

Theorem checker_complete_k k :
  (forall Gamma A, ty_weight A < k -> wf_ty Gamma A -> check_ty_k k Gamma A = true) /\
  (forall t, tm_weight t < k -> infer_complete_k k t).
Proof.
  induction k as [| k [IHA IHt]]; [split; intros; lia |].
  split.
  - intros Gamma A Hk H; pose proof (proj1 (proj2 judg_wf_ctx) _ _ H) as HG.
    destruct A as [| | | A a0 a1 | | | l | a]; cbn [check_ty_k]; simpl in Hk;
      try (inversion H; fail).
    + reflexivity.
    + destruct (wf_path_inv _ _ _ _ H) as (HA & H0 & H1).
      rewrite (IHA (dshift_ctx Gamma) A ltac:(lia) HA),
        (against_complete _ _ _ _ (IHt a0 ltac:(lia)) H0 (wf_ty_line _ _ _ HA)),
        (against_complete _ _ _ _ (IHt a1 ltac:(lia)) H1 (wf_ty_line _ _ _ HA)).
      reflexivity.
    + inversion H; subst; reflexivity.
    + inversion H as [| | | ? ? Ha]; subst.
      exact (against_complete _ _ _ _ (IHt a ltac:(lia)) Ha (W_U _ HG)).
  - intros t Hk;
      destruct t as [n | | | C' u v1 v2 | | | | | | t | t r | | | | | | | | | | l | | | | a a0 a1 | |];
      simpl in Hk; apply infer_complete_of; intros Gamma B Ht;
      destruct (has_ty_inv _ _ _ Ht) as (X & HX & HXB); simpl in HX; try contradiction.
    + destruct HX as [HG Hn].
      exists X; split; [exact (in_ctx_wf _ _ _ HG Hn) | split; [exact HXB |]].
      cbn [infer_k]; now apply lookup_in_ctx.
    + destruct HX as [HG ->]; exists TBool; split; [apply W_bool, HG | now split].
    + destruct HX as [HG ->]; exists TBool; split; [apply W_bool, HG | now split].
    + destruct HX as (-> & HX & Hu & H1 & H2).
      pose proof (has_ty_wf_ctx _ _ _ Hu) as HG.
      rewrite (proj1 (weight_ren_all S)) in Hk.
      exists X; split; [exact HX | split; [exact HXB |]].
      cbn [infer_k]; rewrite (proj2 (unshift_spec _ _) eq_refl).
      rewrite (IHA Gamma X ltac:(lia) HX),
        (against_complete _ _ _ _ (IHt u ltac:(lia)) Hu (W_bool _ HG)),
        (against_complete _ _ _ _ (IHt v1 ltac:(lia)) H1 HX),
        (against_complete _ _ _ _ (IHt v2 ltac:(lia)) H2 HX).
      reflexivity.
    + destruct HX as (A & a0 & a1 & -> & HtA & H0 & H1).
      destruct (IHt t ltac:(lia) _ _ HtA) as (T & E & HTA).
      assert (H0' : tm_eq Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 T))
        by (apply (E_conv _ _ _ _ _ H0), TE_sym, ty_eq_line, HTA).
      assert (H1' : tm_eq Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 T))
        by (apply (E_conv _ _ _ _ _ H1), TE_sym, ty_eq_line, HTA).
      exists (TPath T (tm_dsubst1 d0 t) (tm_dsubst1 d1 t)); split; [| split].
      * apply W_path; [exact (proj1 (ty_eq_wf _ _ _ HTA)) | apply (tm_eq_typed _ _ _ _ H0')
          | apply (tm_eq_typed _ _ _ _ H1')].
      * right; eapply TE_trans; [| apply rc_to_eq; [| exact HXB]].
        -- exact (TE_path _ _ _ _ _ _ _ HTA H0' H1').
        -- apply (proj2 (ty_eq_wf _ _ _ (TE_path _ _ _ _ _ _ _ HTA H0' H1'))).
      * cbn [infer_k]; now rewrite E.
    + destruct HX as (A & a0 & a1 & HtP & ->).
      destruct (IHt t ltac:(lia) _ _ HtP) as (T & E & HT).
      pose proof (completeness_ty _ _ _ HT) as N; rewrite normty_path in N.
      destruct (wf_path_inv _ _ _ _ (has_ty_wf _ _ _ HtP)) as (HA & _ & _).
      pose proof (ty_eq_line r _ _ _ (TE_sym _ _ _ (normty_sound _ _ HA))) as HNA.
      exists (ty_dsubst1 r (normty (dshift_ctx Gamma) A)); split; [| split].
      * exact (proj1 (ty_eq_wf _ _ _ HNA)).
      * right; exact (TE_trans _ _ _ _ HNA (rc_to_eq _ _ _ (wf_ty_line _ _ _ HA) HXB)).
      * cbn [infer_k]; now rewrite E, N.
    + destruct HX as (HG & -> & ->); exists (TU 0); split; [apply W_U, HG | now split].
    + destruct HX as (-> & Ha & H0 & H1).
      pose proof (has_ty_wf_ctx _ _ _ H0) as HG.
      pose proof (has_ty_wf_ctx _ _ _ Ha) as HG'.
      exists (TU 0); split; [apply W_U, HG | split; [exact HXB |]].
      cbn [infer_k].
      rewrite (against_complete _ _ _ _ (IHt a ltac:(lia)) Ha (W_U _ HG')),
        (against_complete _ _ _ _ (IHt a0 ltac:(lia)) H0 (has_ty_wf _ _ _ H0)),
        (against_complete _ _ _ _ (IHt a1 ltac:(lia)) H1 (has_ty_wf _ _ _ H1)).
      reflexivity.
Qed.
