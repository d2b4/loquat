(** Completeness of C1b-SNe's checker: it accepts every well-formed
    type, infers a type for every typed term, equal to each of its
    types, and accepts every typed term at each well-formed type of
    it.

    Source: Written here, for the rules of [Typing.v], after
    CartesianPaths.CheckerComplete (C1b) without cofibrations, by
    induction on the fuel of Checker.v, given at least the size of the
    input. The inversion of typing follows CartesianPaths.Inversion's
    [has_ty_inv]: a derivation is its head's rule followed by
    conversions.

    System: CartesianPaths_SNe. Layer: algorithms.
    Dependencies: CartesianPaths_SNe.CheckerSound, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool Lia.
From Loquat.CartesianPaths_SNe Require Export CheckerSound.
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
  | com _ _ _ _ _ _ | abort | tsplit _ _ _ _ => False
  end.

Theorem has_ty_inv Gamma t B :
  has_ty Gamma t B -> exists X, typed_as Gamma t X /\ ty_eq_rc Gamma X B.
Proof.
  induction 1 as [| | | | | | Gamma t A B _ (X & HX & HXA) HAB];
    try solve [eexists; split; [simpl; eauto 10 | left; reflexivity]].
  exists X; split; [exact HX | right].
  destruct HXA as [-> | HXA]; [exact HAB | exact (TE_trans _ _ _ _ HXA HAB)].
Qed.

Lemma rc_trans Gamma X Y B : ty_eq Gamma X Y -> ty_eq_rc Gamma Y B -> ty_eq_rc Gamma X B.
Proof. intros H [<- | H']; right; [exact H | exact (TE_trans _ _ _ _ H H')]. Qed.

Lemma has_ty_rc Gamma t X B : has_ty Gamma t X -> ty_eq_rc Gamma X B -> has_ty Gamma t B.
Proof. intros Ht [<- | H]; [exact Ht | exact (T_conv _ _ _ _ Ht H)]. Qed.

Lemma rc_to_eq Gamma T X : wf_ty Gamma T -> ty_eq_rc Gamma T X -> ty_eq Gamma T X.
Proof. intros HT [<- | H]; [exact (TE_refl _ _ HT) | exact H]. Qed.

(** A path type is equal only to path types. *)
Lemma rc_path Gamma A a0 a1 B :
  wf_ty Gamma B -> ty_eq_rc Gamma (TPath A a0 a1) B ->
  exists C c0 c1, B = TPath C c0 c1 /\ ty_eq (dshift_ctx Gamma) A C /\
    tm_eq Gamma a0 c0 (ty_dsubst1 d0 A) /\ tm_eq Gamma a1 c1 (ty_dsubst1 d1 A).
Proof. intros HB [<- | H]; apply ty_eq_path_inv; [exact (TE_refl _ _ HB) | exact H]. Qed.

Lemma rc_path_bool Gamma A a0 a1 : ~ ty_eq_rc Gamma (TPath A a0 a1) TBool.
Proof. intros [E | E]; [discriminate | apply ty_eq_inv in E; exact E]. Qed.

(** * Completeness *)

Lemma finish_complete Gamma X B :
  wf_ty Gamma X -> wf_ty Gamma B -> ty_eq_rc Gamma X B -> finish Gamma X (Some B) = Some B.
Proof.
  intros HX HB H; simpl.
  now rewrite (proj2 (conv_ty_spec _ _ _ HX HB) (rc_to_eq _ _ _ HX H)).
Qed.

Definition tc_complete k t : Prop :=
  (forall Gamma B, has_ty Gamma t B ->
     exists T, tc_k k Gamma t None = Some T /\ ty_eq_rc Gamma T B) /\
  (forall Gamma A, has_ty Gamma t A -> wf_ty Gamma A -> tc_k k Gamma t (Some A) = Some A).

(** A term whose type is inferred by its own rule. *)
Lemma tc_complete_of k t :
  (forall Gamma B, has_ty Gamma t B -> exists X, wf_ty Gamma X /\ ty_eq_rc Gamma X B /\
     forall mode, tc_k k Gamma t mode = finish Gamma X mode) ->
  tc_complete k t.
Proof.
  intros H; split.
  - intros Gamma B Ht; destruct (H _ _ Ht) as (X & _ & HXB & Htc).
    exists X; now rewrite Htc.
  - intros Gamma A Ht HA; destruct (H _ _ Ht) as (X & HX & HXA & Htc).
    rewrite Htc; exact (finish_complete _ _ _ HX HA HXA).
Qed.

Lemma has_ty_wf_ctx Gamma t A : has_ty Gamma t A -> wf_ctx Gamma.
Proof. apply judg_wf_ctx. Qed.

Theorem checker_complete_k k :
  (forall Gamma A, ty_weight A < k -> wf_ty Gamma A -> check_ty_k k Gamma A = true) /\
  (forall t, tm_weight t < k -> tc_complete k t).
Proof.
  induction k as [| k [IHA IHt]]; [split; intros; lia |].
  split.
  - intros Gamma [| A a0 a1] Hk H; cbn [check_ty_k]; [reflexivity |].
    destruct (wf_path_inv _ _ _ _ H) as (HA & H0 & H1); simpl in Hk.
    rewrite (IHA (dshift_ctx Gamma) A ltac:(lia) HA), (proj2 (IHt a0 ltac:(lia)) _ _ H0 (wf_ty_dsubst1 _ _ _ HA)),
      (proj2 (IHt a1 ltac:(lia)) _ _ H1 (wf_ty_dsubst1 _ _ _ HA)); reflexivity.
  - intros t Hk; destruct t as [n | | | C' u v1 v2 | t | t r | | |]; simpl in Hk.
    + apply tc_complete_of; intros Gamma B Ht.
      destruct (has_ty_inv _ _ _ Ht) as (X & [HG Hn] & HXB).
      exists X; split; [exact (in_ctx_wf _ _ _ HG Hn) | split; [exact HXB |]].
      intros mode; cbn [tc_k]; now rewrite (proj2 (lookup_in_ctx _ _ _) Hn).
    + apply tc_complete_of; intros Gamma B Ht.
      destruct (has_ty_inv _ _ _ Ht) as (X & [HG ->] & HXB).
      exists TBool; split; [apply W_bool, HG | split; [exact HXB | reflexivity]].
    + apply tc_complete_of; intros Gamma B Ht.
      destruct (has_ty_inv _ _ _ Ht) as (X & [HG ->] & HXB).
      exists TBool; split; [apply W_bool, HG | split; [exact HXB | reflexivity]].
    + apply tc_complete_of; intros Gamma B Ht.
      destruct (has_ty_inv _ _ _ Ht) as (X & (-> & HX & Hu & H1 & H2) & HXB).
      pose proof (has_ty_wf_ctx _ _ _ Hu) as HG.
      rewrite (proj1 (weight_ren_all S)) in Hk.
      exists X; split; [exact HX | split; [exact HXB |]].
      intros mode; cbn [tc_k]; rewrite (proj2 (unshift_spec _ _) eq_refl).
      rewrite (IHA Gamma X ltac:(lia) HX), (proj2 (IHt u ltac:(lia)) _ _ Hu (W_bool _ HG)),
        (proj2 (IHt v1 ltac:(lia)) _ _ H1 HX), (proj2 (IHt v2 ltac:(lia)) _ _ H2 HX).
      reflexivity.
    + destruct (IHt t ltac:(lia)) as [IHi IHc]; split.
      * intros Gamma B Ht.
        destruct (has_ty_inv _ _ _ Ht) as (X & (A & a0 & a1 & -> & HtA & H0 & H1) & HXB).
        pose proof (has_ty_wf_ctx _ _ _ HtA) as HG'.
        destruct (IHi _ _ HtA) as (T' & E & HT').
        destruct (proj2 (checker_sound_k k) _ _ None _ HG' I E) as (Ht' & HwT' & _).
        pose proof (rc_to_eq _ _ _ HwT' HT') as HTA.
        exists (TPath T' (tm_dsubst1 d0 t) (tm_dsubst1 d1 t)); split; [cbn [tc_k]; now rewrite E |].
        apply (rc_trans _ _ (TPath A a0 a1)); [| exact HXB].
        apply TE_path; [exact HTA | |].
        -- apply (E_conv _ _ _ (ty_dsubst1 d0 A)); [exact H0 |].
           apply TE_sym, ty_eq_dsubst1, HTA.
        -- apply (E_conv _ _ _ (ty_dsubst1 d1 A)); [exact H1 |].
           apply TE_sym, ty_eq_dsubst1, HTA.
      * intros Gamma A0 Ht HA0.
        destruct (has_ty_inv _ _ _ Ht) as (X & (A & a0 & a1 & -> & HtA & H0 & H1) & HXB).
        destruct A0 as [| C c0 c1]; [exfalso; exact (rc_path_bool _ _ _ _ HXB) |].
        pose proof HA0 as (HC & Hc0 & Hc1)%wf_path_inv.
        destruct (rc_path _ _ _ _ _ HA0 HXB) as (C' & c0' & c1' & E & HAC & Ha0 & Ha1).
        injection E as <- <- <-.
        pose proof (T_conv _ _ _ _ HtA HAC) as HtC.
        pose proof (E_conv _ _ _ _ _ (E_trans _ _ _ _ _ H0 Ha0) (ty_eq_dsubst1 _ _ _ d0 HAC)) as Hc0'.
        pose proof (E_conv _ _ _ _ _ (E_trans _ _ _ _ _ H1 Ha1) (ty_eq_dsubst1 _ _ _ d1 HAC)) as Hc1'.
        cbn [tc_k]; rewrite (IHc _ _ HtC HC).
        rewrite (proj2 (conv_tm_spec _ _ _ _ (has_ty_dsubst1 _ _ _ _ HtC) Hc0) Hc0').
        rewrite (proj2 (conv_tm_spec _ _ _ _ (has_ty_dsubst1 _ _ _ _ HtC) Hc1) Hc1').
        reflexivity.
    + apply tc_complete_of; intros Gamma B Ht.
      destruct (has_ty_inv _ _ _ Ht) as (X & (A & a0 & a1 & HtP & ->) & HXB).
      pose proof (has_ty_wf_ctx _ _ _ HtP) as HG.
      destruct (proj1 (IHt t ltac:(lia)) _ _ HtP) as (T & E & HT).
      destruct (proj2 (checker_sound_k k) _ _ None _ HG I E) as (_ & HwT & _).
      destruct T as [| A' x0 x1].
      * exfalso; destruct HT as [E' | E']; [discriminate |].
        apply ty_eq_bool_inv in E'; discriminate.
      * destruct (ty_eq_path_inv _ _ _ _ _ (rc_to_eq _ _ _ HwT HT)) as (? & ? & ? & E' & HAA & _).
        injection E' as <- <- <-.
        exists (ty_dsubst1 r A'); split;
          [apply wf_ty_dsubst1; exact (proj1 (wf_path_inv _ _ _ _ HwT)) | split].
        -- exact (rc_trans _ _ _ _ (ty_eq_dsubst1 _ _ _ _ HAA) HXB).
        -- intros mode; cbn [tc_k]; now rewrite E.
    + split; [intros ? ? Ht | intros ? ? Ht _]; destruct (has_ty_inv _ _ _ Ht) as (? & [] & _).
    + split; [intros ? ? Ht | intros ? ? Ht _]; destruct (has_ty_inv _ _ _ Ht) as (? & [] & _).
    + split; [intros ? ? Ht | intros ? ? Ht _]; destruct (has_ty_inv _ _ _ Ht) as (? & [] & _).
Qed.
