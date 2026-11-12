(** The equations that unfold the relations of C2's model
    (Model.v), type former by type former, with a face of a Glue type
    on either side of an equality of types, and examples.

    Source: Written here, following C1c's Model.v (CartesianPiSigma),
    whose unfolding equations these extend with those of Glue types,
    and Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2,
    §3 (pp. 6–8): the rules Gl-C and Gl-E (p. 7) and the cases Gl-C of
    elements and of their equality (p. 8), with the departures that
    Model.v's header lists, among them: two Glue types' cofibrations
    hold together where Gl-E has one, their bases are equal at the
    instance and their partial types where the cofibration holds,
    where Gl-E asks the bases equal after every substitution and the
    Glue types equal there; and two terms are equal when they reduce
    to [glue]s with equal bases, where the cases Gl-C ask their
    [unglue]s equal after every substitution and the terms related
    where the cofibration holds.

    System: CartesianGlue. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Decision InstanceLaws.
From Loquat.CartesianGlue Require Export Model.
Import ListNotations.

Ltac teq_fold :=
  match goal with |- exists n, ?x = S n /\ _ => exists (pred x); split; [cbn [ty_msize]; lia |] end.

Ltac size_le := cbn [ty_msize] in *; rewrite ?ty_msize_subst1, ?ty_msize_dsubst1, ?ty_msize_equiv, ?ty_msize_dsubst in *; lia.

(** * Unfolding *)

(** A face, on the left or on the right. *)
Lemma teq_face_l a T f B A' :
  sat dvar a ->
  teq (TGlue a T f B) A' <-> teq B B /\ sty (equiv T B) f f /\ teq T A'.
Proof.
  intros Ha; rewrite teq_unfold; cbn [teqn]; rewrite (face_glue _ _ _ _ Ha).
  split.
  - intros (n & En & HB & Hf & HT); split; [| split].
    + apply (teq_of _ _ _ HB); size_le.
    + apply (sty_of _ _ _ _ Hf); size_le.
    + apply (teq_of _ _ _ HT); size_le.
  - intros (HB & Hf & HT); teq_fold; split; [| split].
    + apply (teqn_of _ _ _ HB); size_le.
    + apply (stmn_of _ _ _ _ Hf); size_le.
    + apply (teqn_of _ _ _ HT); size_le.
Qed.

Lemma teq_face_r A a' T' f' B' :
  face A = None -> sat dvar a' ->
  teq A (TGlue a' T' f' B') <-> teq B' B' /\ sty (equiv T' B') f' f' /\ teq A T'.
Proof.
  intros HA Ha; rewrite teq_unfold; cbn [teqn]; rewrite HA, (face_glue _ _ _ _ Ha).
  split.
  - intros (n & En & HB & Hf & HT); split; [| split].
    + apply (teq_of _ _ _ HB); size_le.
    + apply (sty_of _ _ _ _ Hf); size_le.
    + apply (teq_of _ _ _ HT); size_le.
  - intros (HB & Hf & HT); teq_fold; split; [| split].
    + apply (teqn_of _ _ _ HB); size_le.
    + apply (stmn_of _ _ _ _ Hf); size_le.
    + apply (teqn_of _ _ _ HT); size_le.
Qed.

Lemma teq_bool : teq TBool TBool.
Proof. exact I. Qed.

Lemma teq_pi A B A' B' :
  teq (TPi A B) (TPi A' B') <->
  kteq A A' /\
  forall u u', ksty A u u' -> teq (ty_subst1 u B) (ty_subst1 u' B').
Proof.
  rewrite teq_unfold; cbn [teqn face]; unfold kteq, ksty.
  split.
  - intros (n & En & HA & HB); split.
    + intros sigma; apply (teq_of _ _ _ (HA sigma)); size_le.
    + intros u u' Hu; eapply teq_of;
        [apply HB; intros sigma; eapply stmn_of; [exact (Hu sigma) | size_le] | size_le].
  - intros [HA HB]; teq_fold; split.
    + intros sigma; apply (teqn_of _ _ _ (HA sigma)); size_le.
    + intros u u' Hu; eapply teqn_of;
        [apply HB; intros sigma; eapply sty_of; [exact (Hu sigma) | size_le] | size_le].
Qed.

Lemma teq_sigma A B A' B' :
  teq (TSigma A B) (TSigma A' B') <->
  teq A A' /\
  forall u u', sty A u u' -> teq (ty_subst1 u B) (ty_subst1 u' B').
Proof.
  rewrite teq_unfold; cbn [teqn face].
  split.
  - intros (n & En & HA & HB); split.
    + apply (teq_of _ _ _ HA); size_le.
    + intros u u' Hu; eapply teq_of;
        [apply HB; eapply stmn_of; [exact Hu | size_le] | size_le].
  - intros [HA HB]; teq_fold; split.
    + apply (teqn_of _ _ _ HA); size_le.
    + intros u u' Hu; eapply teqn_of;
        [apply HB; eapply sty_of; [exact Hu | size_le] | size_le].
Qed.

Lemma teq_path A a0 a1 A' a0' a1' :
  teq (TPath A a0 a1) (TPath A' a0' a1') <->
  (forall r, teq (ty_dsubst1 r A) (ty_dsubst1 r A')) /\
  sty (ty_dsubst1 d0 A) a0 a0' /\ sty (ty_dsubst1 d1 A) a1 a1'.
Proof.
  rewrite teq_unfold; cbn [teqn face].
  split.
  - intros (n & En & HA & H0 & H1); split; [| split].
    + intros z; apply (teq_of _ _ _ (HA z)); size_le.
    + apply (sty_of _ _ _ _ H0); size_le.
    + apply (sty_of _ _ _ _ H1); size_le.
  - intros (HA & H0 & H1); teq_fold; split; [| split].
    + intros z; apply (teqn_of _ _ _ (HA z)); size_le.
    + apply (stmn_of _ _ _ _ H0); size_le.
    + apply (stmn_of _ _ _ _ H1); size_le.
Qed.

(** Two Glue types off their cofibrations are equal when their bases
    are, their cofibrations hold at the same instances, and at each
    instance where they hold, their partial types, equivalence types
    and equivalences are. *)
Lemma teq_glue a T f B a' T' f' B' :
  ~ sat dvar a -> ~ sat dvar a' ->
  teq (TGlue a T f B) (TGlue a' T' f' B') <->
  teq B B' /\
  (forall tau, sat dvar (csubst tau a) <-> sat dvar (csubst tau a')) /\
  forall tau, sat dvar (csubst tau a) ->
    teq (ty_dsubst tau T) (ty_dsubst tau T') /\
    teq (equiv (ty_dsubst tau T) (ty_dsubst tau B)) (equiv (ty_dsubst tau T') (ty_dsubst tau B')) /\
    sty (equiv (ty_dsubst tau T) (ty_dsubst tau B)) (tm_dsubst tau f) (tm_dsubst tau f').
Proof.
  intros Ha Ha'; rewrite teq_unfold; cbn [teqn].
  rewrite (face_glue_off _ _ _ _ Ha), (face_glue_off _ _ _ _ Ha').
  split.
  - intros (n & En & HB & Hc & HT); split; [apply (teq_of _ _ _ HB); size_le |].
    split; [exact Hc |]; intros tau Ht; destruct (HT tau Ht) as (H1 & H2 & H3).
    split; [apply (teq_of _ _ _ H1); size_le | split].
    + apply (teq_of _ _ _ H2); size_le.
    + apply (sty_of _ _ _ _ H3); size_le.
  - intros (HB & Hc & HT); teq_fold; split; [apply (teqn_of _ _ _ HB); size_le |].
    split; [exact Hc |]; intros tau Ht; destruct (HT tau Ht) as (H1 & H2 & H3).
    split; [apply (teqn_of _ _ _ H1); size_le | split].
    + apply (teqn_of _ _ _ H2); size_le.
    + apply (stmn_of _ _ _ _ H3); size_le.
Qed.

Lemma sty_bool t t' :
  sty TBool t t' <-> exists c, ConstSystems.is_bool c /\ whsteps t c /\ whsteps t' c.
Proof. reflexivity. Qed.

Lemma sty_pi A B t t' :
  sty (TPi A B) t t' <->
  forall u u', ksty A u u' -> sty (ty_subst1 u B) (app t u) (app t' u').
Proof.
  unfold sty at 1; cbn [ty_msize stmn]; unfold ksty.
  split; intros H u u' Hu.
  - eapply sty_of;
      [apply H; intros sigma; eapply stmn_of; [exact (Hu sigma) | size_le] | size_le].
  - eapply stmn_of;
      [apply H; intros sigma; eapply sty_of; [exact (Hu sigma) | size_le] | size_le].
Qed.

Lemma sty_sigma A B t t' :
  sty (TSigma A B) t t' <->
  sty A (fst t) (fst t') /\
  forall u, sty A u (fst t) -> sty (ty_subst1 u B) (snd t) (snd t').
Proof.
  unfold sty at 1; cbn [ty_msize stmn].
  split; intros [H1 H2]; split.
  - apply (sty_of _ _ _ _ H1); size_le.
  - intros u Hu; eapply sty_of;
      [apply H2; eapply stmn_of; [exact Hu | size_le] | size_le].
  - apply (stmn_of _ _ _ _ H1); size_le.
  - intros u Hu; eapply stmn_of;
      [apply H2; eapply sty_of; [exact Hu | size_le] | size_le].
Qed.

Lemma sty_path A a0 a1 t t' :
  sty (TPath A a0 a1) t t' <->
  (forall r, sty (ty_dsubst1 r A) (papp t r) (papp t' r)) /\
  sty (ty_dsubst1 d0 A) (papp t d0) a0 /\ sty (ty_dsubst1 d0 A) (papp t' d0) a0 /\
  sty (ty_dsubst1 d1 A) (papp t d1) a1 /\ sty (ty_dsubst1 d1 A) (papp t' d1) a1.
Proof.
  unfold sty at 1; cbn [ty_msize stmn].
  split; intros (H0 & H1 & H2 & H3 & H4);
    (split; [intros r; first [apply (sty_of _ _ _ _ (H0 r)) | apply (stmn_of _ _ _ _ (H0 r))];
             size_le |]);
    repeat split;
    first [ apply (sty_of _ _ _ _ H1) | apply (sty_of _ _ _ _ H2)
          | apply (sty_of _ _ _ _ H3) | apply (sty_of _ _ _ _ H4)
          | apply (stmn_of _ _ _ _ H1) | apply (stmn_of _ _ _ _ H2)
          | apply (stmn_of _ _ _ _ H3) | apply (stmn_of _ _ _ _ H4) ]; size_le.
Qed.

(** At a Glue type whose cofibration holds, terms are equal as at its
    partial type; otherwise, when both reduce to [glue]s whose bases
    are equal at its base. *)
Lemma sty_glue_face a T f B t t' :
  sat dvar a -> sty (TGlue a T f B) t t' <-> sty T t t'.
Proof.
  intros Ha; unfold sty at 1; cbn [ty_msize stmn].
  rewrite (proj2 (InstanceLaws.decide_nil a) Ha).
  split; intros H; [apply (sty_of _ _ _ _ H) | apply (stmn_of _ _ _ _ H)]; size_le.
Qed.

Lemma sty_glue a T f B t t' :
  ~ sat dvar a ->
  sty (TGlue a T f B) t t' <-> exists u u', glue_red t u /\ glue_red t' u' /\ sty B u u'.
Proof.
  intros Ha; unfold sty at 1; cbn [ty_msize stmn].
  destruct (Decision.decide [] a) eqn:E;
    [exact (False_ind _ (Ha (proj1 (InstanceLaws.decide_nil a) E))) |].
  split; intros (u & u' & Hu & Hu' & H); exists u, u'; (split; [exact Hu | split; [exact Hu' |]]);
    [apply (sty_of _ _ _ _ H) | apply (stmn_of _ _ _ _ H)]; size_le.
Qed.

(** Equal types without faces have the same head. *)
Definition same_head (A A' : ty) : Prop :=
  match A, A' with
  | TBool, TBool | TPi _ _, TPi _ _ | TSigma _ _, TSigma _ _
  | TPath _ _ _, TPath _ _ _ | TGlue _ _ _ _, TGlue _ _ _ _ => True
  | _, _ => False
  end.

Lemma teq_head A A' : face A = None -> face A' = None -> teq A A' -> same_head A A'.
Proof.
  intros HA HA'; rewrite teq_unfold; intros (n & _ & H); cbn [teqn] in H.
  rewrite HA, HA' in H; destruct A, A'; cbn; tauto.
Qed.

(** * Examples *)

Example sty_true : sty TBool ttrue ttrue.
Proof. exists ttrue; repeat split; [now left | apply whs_refl..]. Qed.

(** [true] and [false] are not equal in the model. *)
Example sty_true_false : ~ sty TBool ttrue tfalse.
Proof.
  intros (c & Hc & H1 & H2).
  assert (E1 := whsteps_nf_unique _ _ _ (whs_refl _) H1 whnf_true).
  assert (E2 := whsteps_nf_unique _ _ _ (whs_refl _) H2 whnf_false).
  destruct Hc as [-> | ->]; [discriminate E2 | discriminate E1];
    auto using whnf_true, whnf_false.
Qed.

(** [glue (0 = 1 ↦ abort)(true)] is equal to itself at the Glue type
    on [0 = 1], by its base; on [1 = 1], [true] is equal to itself at
    the Glue type of [bool] as at [bool]. *)
Example sty_glue_true : sty glue_bot glue_true glue_true.
Proof.
  apply sty_glue; [exact sat_cbot |].
  assert (H : glue_red glue_true ttrue) by (exists cbot, abort; split; [exact sat_cbot | apply whs_refl]).
  exists ttrue, ttrue; split; [exact H | split; [exact H | exact sty_true]].
Qed.

Example sty_glue_ctop : sty (TGlue ctop TBool abort TBool) ttrue ttrue.
Proof. apply sty_glue_face; [exact sat_ctop | exact sty_true]. Qed.

(** A line of Glue types with a face at 0 only, such as ua(not), is not
    equal to [bool] with its variable free, though it may be at 0 and
    at 1. *)
Example teq_glue_line_bool f :
  ~ teq (TGlue (ceq (dvar 0) d0) TBool f TBool) TBool.
Proof.
  intros H; assert (Ha : ~ sat dvar (ceq (dvar 0) d0)) by (cbn; discriminate).
  exact (teq_head _ TBool (face_glue_off _ _ _ _ Ha) eq_refl H).
Qed.
