(** Functionality of the substitution of terms in C2-Plain: two
    substitutions that send each variable to judgmentally equal terms
    give judgmentally equal instances of a well-formed type and of a
    typed term. Part (q1) of the experiment "Soundness of (a′) on
    C2-Plain" (docs/experiments/plainness-soundness.md).

    Source: Written here, following C2's Functionality.v (CartesianGlue)
    for the rules the fragment keeps, and through it the functionality
    principles of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.5 (p. 441), which the paper states admissible for one
    variable and two equal types or terms, and which hold here for
    substitutions of every variable at one well-formed type or typed
    term, and its admissible substitution of terms (§2.6, p. 441). By
    induction on the typing derivation, each rule answered by its
    congruence rule. The case of [unglue] reads its equivalence's open
    terms from the Glue type's formation, a premise of [T_unglue] here
    (Typing.v).

    System: CartesianGlue_Plain. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue_Plain Require Export Substitution.
Import ListNotations.

(** * Equal substitutions *)

(** [subst_eq φ τ τ' Γ Δ]: [τ] is a substitution from [Γ] to [Δ], and
    [τ'] sends each variable to a term equal to its image under [τ]. *)
Definition subst_eq (phi : list cof) (tau tau' : nat -> tm)
  (Gamma Delta : list ty) : Prop :=
  subst_ok phi tau Gamma Delta /\
  forall n A, in_ctx Gamma n A ->
    tm_eq phi Delta (tau n) (tau' n) (ty_subst tau A).

Lemma subst_eq_up phi tau tau' Gamma Delta B :
  subst_eq phi tau tau' Gamma Delta -> wf_ctx phi (ty_subst tau B :: Delta) ->
  subst_eq phi (up tau) (up tau') (B :: Gamma) (ty_subst tau B :: Delta).
Proof.
  intros [Hok Heq] HD; pose proof (subst_ok_up _ _ _ _ _ Hok HD) as Hok'.
  split; [exact Hok' |]; intros n A Hn; inversion Hn; subst.
  - change (up tau' 0) with (up tau 0); apply E_refl, Hok'; constructor.
  - rewrite ty_subst_up_shift; unfold up; simpl.
    exact (tm_eq_ren _ _ _ _ _ _ _ (ren_ok_shift _ _) HD (Heq _ _ H3)).
Qed.

Lemma subst_eq_up_bool phi tau tau' Gamma Delta :
  subst_eq phi tau tau' Gamma Delta -> wf_ctx phi Delta ->
  subst_eq phi (up tau) (up tau') (TBool :: Gamma) (TBool :: Delta).
Proof.
  intros Hs HD; exact (subst_eq_up _ _ _ _ _ TBool Hs (wf_ctx_cons_bool _ _ HD)).
Qed.

Lemma subst_eq_cof phi a tau tau' Gamma Delta :
  subst_eq phi tau tau' Gamma Delta -> subst_eq (a :: phi) tau tau' Gamma Delta.
Proof.
  intros [Hok Heq]; split; [now apply subst_ok_cof |].
  intros n A Hn; apply (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ (Heq _ _ Hn)).
  apply cof_le_tl.
Qed.

Lemma subst_eq_ok phi tau tau' Gamma Delta :
  subst_eq phi tau tau' Gamma Delta -> subst_ok phi tau Gamma Delta.
Proof. now intros [H _]. Qed.

(** * Equal instances *)

Lemma wf_ty_subst phi Gamma A tau Delta :
  wf_ty phi Gamma A -> subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
  wf_ty phi Delta (ty_subst tau A).
Proof. intros H; now apply judg_subst. Qed.

Lemma has_ty_subst phi Gamma t A tau Delta :
  has_ty phi Gamma t A -> subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
  has_ty phi Delta (tm_subst tau t) (ty_subst tau A).
Proof. intros H; now apply judg_subst. Qed.

Lemma ty_eq_subst phi Gamma A B tau Delta :
  ty_eq phi Gamma A B -> subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
  ty_eq phi Delta (ty_subst tau A) (ty_subst tau B).
Proof. intros H; now apply judg_subst. Qed.

#[local] Hint Resolve subst_eq_up_bool subst_eq_cof subst_eq_ok
  wf_ctx_cons_bool wf_ctx_cof_weaken : fsubst.

#[local] Hint Rewrite ty_subst_subst1 : fnorm.

Ltac fnorm := repeat progress (cbn [ty_subst tm_subst qeqv] in *;
  autorewrite with fnorm in *).

(** [open_eq φ A τ τ' Δ]: if [A] is a Glue type, the open terms of its
    equivalence at [τ] and [τ'] are equal, under the binder of their
    argument. *)
Definition open_eq (phi : list cof) (A : ty) (tau tau' : nat -> tm) (Delta : list ty)
  : Prop :=
  forall a T f g B, A = TGlue a T (qeqv f g) B ->
  tm_eq (a :: phi) (ty_subst tau T :: Delta) (tm_subst (up tau) f)
    (tm_subst (up tau') f) (ty_ren S (ty_subst tau B)) /\
  tm_eq (a :: phi) (ty_subst tau B :: Delta) (tm_subst (up tau) g)
    (tm_subst (up tau') g) (ty_ren S (ty_subst tau T)).

(** The open terms of an equivalence at two equal substitutions, under
    the binder of their argument, from the Glue type's formation. *)
Lemma glue_open_eq phi Gamma a T f g B tau tau' Delta :
  wf_ty phi Gamma (TGlue a T (qeqv f g) B) ->
  subst_eq phi tau tau' Gamma Delta -> wf_ctx phi Delta ->
  (forall s s' D, subst_eq (a :: phi) s s' (T :: Gamma) D -> wf_ctx (a :: phi) D ->
     tm_eq (a :: phi) D (tm_subst s f) (tm_subst s' f) (ty_subst s (ty_ren S B))) ->
  (forall s s' D, subst_eq (a :: phi) s s' (B :: Gamma) D -> wf_ctx (a :: phi) D ->
     tm_eq (a :: phi) D (tm_subst s g) (tm_subst s' g) (ty_subst s (ty_ren S T))) ->
  tm_eq (a :: phi) (ty_subst tau T :: Delta) (tm_subst (up tau) f)
    (tm_subst (up tau') f) (ty_ren S (ty_subst tau B)) /\
  tm_eq (a :: phi) (ty_subst tau B :: Delta) (tm_subst (up tau) g)
    (tm_subst (up tau') g) (ty_ren S (ty_subst tau T)).
Proof.
  intros Hw Hs HD IHf IHg.
  pose proof (subst_eq_cof _ a _ _ _ _ Hs) as Hs'.
  pose proof (wf_ctx_cof_weaken _ a _ HD) as HD'.
  pose proof (wf_ty_subst _ _ _ _ _ (wf_glue_inv_T _ _ _ _ _ _ Hw)
    (subst_eq_ok _ _ _ _ _ Hs') HD') as HT.
  pose proof (wf_ty_subst _ _ _ _ _ (proj1 (proj2 judg_cof_le) _ _ _
    (wf_glue_inv_B _ _ _ _ _ _ Hw) _ (cof_le_tl _ a)) (subst_eq_ok _ _ _ _ _ Hs') HD') as HB.
  rewrite <- !ty_subst_up_shift; split.
  - apply IHf; [apply subst_eq_up |]; try apply C_cons; assumption.
  - apply IHg; [apply subst_eq_up |]; try apply C_cons; assumption.
Qed.

Theorem judg_subst_eq :
  (forall phi Gamma, wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> forall tau tau' Delta,
     subst_eq phi tau tau' Gamma Delta -> wf_ctx phi Delta ->
     ty_eq phi Delta (ty_subst tau A) (ty_subst tau' A) /\
     open_eq phi A tau tau' Delta) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> forall tau tau' Delta,
     subst_eq phi tau tau' Gamma Delta -> wf_ctx phi Delta ->
     tm_eq phi Delta (tm_subst tau t) (tm_subst tau' t) (ty_subst tau A)) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> True) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> True).
Proof.
  apply judg_mut; try (intros; exact I).
  - (* W_bool *)
    intros phi Gamma _ _ tau tau' Delta Hs HD; split; [apply TE_refl, W_bool, HD |].
    intros ? ? ? ? ? E; discriminate E.
  - (* W_glue *)
    intros phi Gamma a T f g B HB IHB HT IHT Hf IHf Hg IHg tau tau' Delta Hs HD.
    pose proof (W_glue _ _ _ _ _ _ _ HB HT Hf Hg) as Hw0.
    pose proof (wf_ty_subst _ _ _ _ _ Hw0 (subst_eq_ok _ _ _ _ _ Hs) HD) as Hw.
    destruct (glue_open_eq _ _ _ _ _ _ _ _ _ _ Hw0 Hs HD IHf IHg) as [Hff Hgg].
    split; [| intros ? ? ? ? ? E; injection E as <- <- <- <- <-; exact (conj Hff Hgg)].
    fnorm; apply TE_glue; [exact Hw | apply E_hyp; now left
      | apply E_hyp; now left | eapply proj1, IHT; eauto with fsubst | exact Hff | exact Hgg
      | eapply proj1, IHB; eauto].
  - (* T_var *)
    intros phi Gamma n A _ _ Hn tau tau' Delta [_ Hs] HD; exact (Hs _ _ Hn).
  - (* T_true *)
    intros; apply E_refl, T_true; assumption.
  - (* T_false *)
    intros; apply E_refl, T_false; assumption.
  - (* T_if *)
    intros phi Gamma C u v1 v2 _ IHC _ IHu _ IHv1 _ IHv2 tau tau' Delta Hs HD.
    pose proof (IHv1 _ _ _ Hs HD) as H1; pose proof (IHv2 _ _ _ Hs HD) as H2.
    fnorm; apply E_if; [eapply proj1, IHC; eauto with fsubst | now apply IHu | exact H1 | exact H2].
  - (* T_glue *)
    intros phi Gamma a T f g B t u Hw _ Hu IHu Ht IHt Htu _ tau tau' Delta Hs HD.
    pose proof (wf_ty_subst _ _ _ tau Delta Hw (subst_eq_ok _ _ _ _ _ Hs) HD) as Hw'.
    pose proof (proj2 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ _ Htu tau Delta
      (subst_ok_cof _ a _ _ _ (subst_eq_ok _ _ _ _ _ Hs)) (wf_ctx_cof_weaken _ _ _ HD)) as Htu'.
    fnorm; rewrite tm_subst_subst1 in Htu'; eapply E_glue; [exact Hw' | apply E_hyp; now left
      | apply E_hyp; now left | apply IHt; eauto with fsubst | now apply IHu | exact Htu'].
  - (* T_unglue *)
    intros phi Gamma a T f g B h Hw IHw Hh IHh tau tau' Delta Hs HD.
    pose proof (wf_ty_subst _ _ _ tau Delta Hw (subst_eq_ok _ _ _ _ _ Hs) HD) as Hw'.
    pose proof (has_ty_subst _ _ _ _ tau Delta Hh (subst_eq_ok _ _ _ _ _ Hs) HD) as Hh'.
    destruct (proj2 (IHw _ _ _ Hs HD) _ _ _ _ _ eq_refl) as [Hff Hgg]; fnorm.
    eapply E_unglue; [exact Hw' | exact Hh' | apply E_hyp; now left
      | apply E_hyp; now left | exact Hff | exact Hgg | now apply IHh].
  - (* T_abort *)
    intros phi Gamma A Hbot HA _ tau tau' Delta Hs HD; apply E_refl.
    exact (has_ty_subst _ _ abort A tau Delta (T_abort _ _ _ Hbot HA)
      (subst_eq_ok _ _ _ _ _ Hs) HD).
  - (* T_split *)
    intros phi Gamma A a t b u Hab HA _ Ht IHt Hu IHu Htu _ tau tau' Delta Hs HD.
    pose proof (has_ty_subst _ _ (tsplit a t b u) A tau Delta
      (T_split _ _ _ _ _ _ _ Hab HA Ht Hu Htu) (subst_eq_ok _ _ _ _ _ Hs) HD) as Hl.
    fnorm; eapply E_split; [exact Hl | apply E_hyp; now left | apply E_hyp; now left
      | apply E_hyp; now left | apply E_hyp; now left
      | apply IHt; eauto with fsubst | apply IHu; eauto with fsubst].
  - (* T_conv *)
    intros phi Gamma t A B _ IHt HAB _ tau tau' Delta Hs HD.
    eapply E_conv; [now apply IHt | exact (ty_eq_subst _ _ _ _ _ _ HAB (subst_eq_ok _ _ _ _ _ Hs) HD)].
Qed.

(** * Substitution of one term *)

Lemma subst_eq_one phi Gamma u u' B :
  wf_ctx phi Gamma -> has_ty phi Gamma u B -> tm_eq phi Gamma u u' B ->
  subst_eq phi (scons u var) (scons u' var) (B :: Gamma) Gamma.
Proof.
  intros HG Hu Huu; split; [now apply subst_ok_one |].
  intros n A Hn; inversion Hn; subst; simpl;
    rewrite ty_subst_ren, (ty_subst_ext _ _ var), ty_subst_id by reflexivity;
    [exact Huu | now apply E_refl, T_var].
Qed.

(** The paper's [C[u/x]] respects judgmental equality of [u]. *)
Corollary ty_eq_subst1_arg phi Gamma C u u' B :
  wf_ctx phi Gamma -> wf_ty phi (B :: Gamma) C -> has_ty phi Gamma u B ->
  tm_eq phi Gamma u u' B -> ty_eq phi Gamma (ty_subst1 u C) (ty_subst1 u' C).
Proof.
  intros HG HC Hu Huu.
  exact (proj1 (proj1 (proj2 judg_subst_eq) _ _ _ HC _ _ _
    (subst_eq_one _ _ _ _ _ HG Hu Huu) HG)).
Qed.

Corollary tm_eq_subst1_arg phi Gamma t A u u' B :
  wf_ctx phi Gamma -> has_ty phi (B :: Gamma) t A -> has_ty phi Gamma u B ->
  tm_eq phi Gamma u u' B ->
  tm_eq phi Gamma (tm_subst1 u t) (tm_subst1 u' t) (ty_subst1 u A).
Proof.
  intros HG Ht Hu Huu.
  exact (proj1 (proj2 (proj2 judg_subst_eq)) _ _ _ _ Ht _ _ _
    (subst_eq_one _ _ _ _ _ HG Hu Huu) HG).
Qed.
