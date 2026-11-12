(** Functionality of the substitution of terms in C1b: two
    substitutions that send each variable to judgmentally equal terms
    give judgmentally equal instances of a well-formed type and of a
    typed term.

    Source: Written here, for the admissible substitution of terms of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, Mathematical Structures
    in Computer Science 31, 2021, published version, §2.5 (p. 441),
    which the paper states admissible for one variable and two equal
    types or terms, and which hold here for substitutions of every
    variable at one well-formed type or typed term, and its admissible
    substitution of terms (§2.6, p. 441); and for Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, Lemma 4.10 (p. 19), whose
    computability of [natrec] (here [if]) reads the motive at a term and
    at its value. By induction on the typing derivation, each rule
    answered by its congruence rule; only the left substitution need be
    typed, since every rule of judgmental equality types only its left
    side.

    System: CartesianPaths. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export Substitution.
Import ListNotations.

(** * Equal substitutions *)

(** [subst_eq φ τ τ' Γ Δ]: [τ] is a substitution from [Γ] to [Δ], and
    [τ'] sends each variable to a term equal to its image under [τ]. *)
Definition subst_eq (phi : list cof) (tau tau' : nat -> tm)
  (Gamma Delta : list ty) : Prop :=
  subst_ok phi tau Gamma Delta /\
  forall n A, in_ctx Gamma n A ->
    tm_eq phi Delta (tau n) (tau' n) (ty_subst tau A).

Lemma subst_eq_up_bool phi tau tau' Gamma Delta :
  subst_eq phi tau tau' Gamma Delta -> wf_ctx phi Delta ->
  subst_eq phi (up tau) (up tau') (TBool :: Gamma) (TBool :: Delta).
Proof.
  intros [Hok Heq] HD; pose proof (subst_ok_up_bool _ _ _ _ Hok HD) as Hok'.
  split; [exact Hok' |]; intros n A Hn; inversion Hn; subst.
  - change (up tau' 0) with (up tau 0); apply E_refl, Hok'; constructor.
  - rewrite ty_subst_up_shift; unfold up; simpl.
    exact (proj2 (proj2 (proj2 (proj2 judg_ren))) _ _ _ _ _ (Heq _ _ H3) _ _
      (ren_ok_shift _ _) (wf_ctx_cons_bool _ _ HD)).
Qed.

Lemma subst_eq_dshift phi tau tau' Gamma Delta :
  subst_eq phi tau tau' Gamma Delta ->
  subst_eq (cshift_ctx phi) (dlift tau) (dlift tau') (dshift_ctx Gamma)
    (dshift_ctx Delta).
Proof.
  intros [Hok Heq]; split; [now apply subst_ok_dshift |].
  intros n B Hn; apply in_ctx_dshift_inv in Hn; destruct Hn as [A [HA ->]].
  rewrite ty_subst_dshift.
  exact (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ (Heq _ _ HA) dshift).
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

#[local] Hint Resolve subst_eq_up_bool subst_eq_dshift subst_eq_cof subst_eq_ok
  wf_ctx_cons_bool wf_ctx_cof_weaken wf_ctx_dshift : fsubst.

#[local] Hint Rewrite ty_subst_subst1 ty_subst_dsubst1 tm_subst_dsubst1
  ty_subst_dshift tm_subst_dshift : fnorm.

Ltac fnorm := repeat progress (cbn [ty_subst tm_subst] in *;
  autorewrite with fnorm in *).

Theorem judg_subst_eq :
  (forall phi Gamma, wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> forall tau tau' Delta,
     subst_eq phi tau tau' Gamma Delta -> wf_ctx phi Delta ->
     ty_eq phi Delta (ty_subst tau A) (ty_subst tau' A)) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> forall tau tau' Delta,
     subst_eq phi tau tau' Gamma Delta -> wf_ctx phi Delta ->
     tm_eq phi Delta (tm_subst tau t) (tm_subst tau' t) (ty_subst tau A)) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> True) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> True).
Proof.
  apply judg_mut; try (intros; exact I).
  - (* W_bool *)
    intros phi Gamma _ _ tau tau' Delta Hs HD; apply TE_refl, W_bool, HD.
  - (* W_path *)
    intros phi Gamma A a0 a1 _ IHA _ IHa0 _ IHa1 tau tau' Delta Hs HD.
    pose proof (IHa0 _ _ _ Hs HD) as H0; pose proof (IHa1 _ _ _ Hs HD) as H1.
    fnorm; apply TE_path; [apply IHA; eauto with fsubst | exact H0 | exact H1].
  - (* T_var *)
    intros phi Gamma n A _ _ Hn tau tau' Delta [_ Hs] HD; exact (Hs _ _ Hn).
  - (* T_true *)
    intros; apply E_refl, T_true; assumption.
  - (* T_false *)
    intros; apply E_refl, T_false; assumption.
  - (* T_if *)
    intros phi Gamma C u v1 v2 _ IHC _ IHu _ IHv1 _ IHv2 tau tau' Delta Hs HD.
    pose proof (IHv1 _ _ _ Hs HD) as H1; pose proof (IHv2 _ _ _ Hs HD) as H2.
    fnorm; apply E_if; [apply IHC; eauto with fsubst | now apply IHu | exact H1 | exact H2].
  - (* T_plam *)
    intros phi Gamma A t a0 a1 Ht IHt H0 _ H1 _ tau tau' Delta Hs HD.
    pose proof (has_ty_subst _ _ (plam t) (TPath A a0 a1) tau Delta
      (T_plam _ _ _ _ _ _ Ht H0 H1) (subst_eq_ok _ _ _ _ _ Hs) HD) as Hl.
    fnorm; eapply E_plam; [exact Hl | apply IHt; eauto with fsubst].
  - (* T_papp *)
    intros phi Gamma A a0 a1 t r _ IHt tau tau' Delta Hs HD.
    pose proof (IHt _ _ _ Hs HD) as H; fnorm.
    eapply E_papp; [exact H | apply Entailment.E_refl].
  - (* T_com *)
    intros phi Gamma A r r' a t b HA IHA Ht IHt Hb IHb Htb _ tau tau' Delta Hs HD.
    pose proof (has_ty_subst _ _ (com A r r' a t b) (ty_dsubst1 r' A) tau Delta
      (T_com _ _ _ _ _ _ _ _ HA Ht Hb Htb) (subst_eq_ok _ _ _ _ _ Hs) HD) as Hl.
    pose proof (IHb _ _ _ Hs HD) as Hbb; fnorm.
    eapply E_com; [exact Hl | apply IHA; eauto with fsubst | apply Entailment.E_refl
      | apply Entailment.E_refl | apply E_hyp; now left | apply E_hyp; now left
      | apply IHt; eauto with fsubst | exact Hbb].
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
Corollary ty_eq_subst1 phi Gamma C u u' B :
  wf_ctx phi Gamma -> wf_ty phi (B :: Gamma) C -> has_ty phi Gamma u B ->
  tm_eq phi Gamma u u' B -> ty_eq phi Gamma (ty_subst1 u C) (ty_subst1 u' C).
Proof.
  intros HG HC Hu Huu.
  exact (proj1 (proj2 judg_subst_eq) _ _ _ HC _ _ _ (subst_eq_one _ _ _ _ _ HG Hu Huu) HG).
Qed.

Corollary tm_eq_subst1 phi Gamma t A u u' B :
  wf_ctx phi Gamma -> has_ty phi (B :: Gamma) t A -> has_ty phi Gamma u B ->
  tm_eq phi Gamma u u' B ->
  tm_eq phi Gamma (tm_subst (scons u var) t) (tm_subst (scons u' var) t) (ty_subst1 u A).
Proof.
  intros HG Ht Hu Huu.
  exact (proj1 (proj2 (proj2 judg_subst_eq)) _ _ _ _ Ht _ _ _
    (subst_eq_one _ _ _ _ _ HG Hu Huu) HG).
Qed.

(** * Examples *)

(** The motive [x. Path_bool(x, x)] at [if true then true else false]
    and at [true] are equal types. *)
Example ty_eq_motive_if :
  ty_eq [] [] (ty_subst1 (tif TBool ttrue ttrue tfalse) (TPath TBool (var 0) (var 0)))
    (ty_subst1 ttrue (TPath TBool (var 0) (var 0))).
Proof.
  assert (Hif : has_ty [] [] (tif TBool ttrue ttrue tfalse) TBool).
  { change TBool with (ty_subst1 ttrue TBool) at 2.
    apply T_if; [apply W_bool, C_cons; [apply C_nil | apply W_bool, C_nil]
      | apply T_true, C_nil | apply T_true, C_nil | apply T_false, C_nil]. }
  apply (ty_eq_subst1 _ _ _ _ _ TBool); [apply C_nil | | exact Hif |].
  - assert (HG : wf_ctx [] [TBool]) by (apply C_cons; [apply C_nil | apply W_bool, C_nil]).
    apply W_path; [apply W_bool, (wf_ctx_dshift _ _ HG) | |];
      apply T_var; [exact HG | exact (in_here [] TBool) | exact HG | exact (in_here [] TBool)].
  - exact (E_if_true _ _ _ _ _ Hif).
Qed.
