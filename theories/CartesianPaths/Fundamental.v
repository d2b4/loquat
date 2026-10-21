(** The fundamental lemma of C1b's computability predicates, after
    Huber: a type or term judged without variables of terms, under
    cofibrations that an instance of its dimensions satisfies, has a
    computable instance.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Theorem 4.3 (Soundness, p. 17), by
    induction on the typing derivation, each rule answered by the
    paper's lemma for it: [if] as [natrec] (Lemma 4.10, p. 19), the
    abstraction and application of paths by rule Pa-C (§3, p. 6), [com]
    by Theorem 4.19 (1) (p. 23). Departures:
    - C1b has no term binder but the motive of [if], and the motive
      needs no computability (its instances are equal by
      Functionality.v), so the lemma is stated for terms without
      variables of terms, and substitutions of terms are not needed;
      the paper's [Γ ⊨ J] quantifies over them.
    - The instances are substitutions of dimensions under which each
      cofibration of the context holds without hypotheses, the paper's
      substitutions [σ : Γ ⇒ I] for a context of dimension names [I].
    - Only the judgments of types and terms are treated, which is what
      canonicity needs: judgmental equalities enter through the closure
      of the predicates under them (Computability.v).

    System: CartesianPaths. Layer: semantic metatheory.
    Dependencies: CartesianPaths.KanComputability,
    CartesianPaths.Functionality, CartesianPaths.CofStability,
    CartesianPaths.DimLaws,
    CartesianInterval.Stability, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability Decision.
From Loquat.CartesianPaths Require Export KanComputability Functionality.
From Loquat.CartesianPaths Require Import CofStability DimLaws.
Import ListNotations.

(** * Instances satisfying the cofibrations *)

(** [sat ρ φ]: each cofibration of [φ] holds at [ρ] without
    hypotheses. *)
Definition sat (rho : nat -> dim) (phi : list cof) : Prop :=
  forall c, In c phi -> entails [] (csubst rho c).

Lemma sat_le rho phi : sat rho phi -> cof_le [] (map (csubst rho) phi).
Proof.
  intros H c Hc; apply in_map_iff in Hc; destruct Hc as (c' & <- & Hc'); now apply H.
Qed.

Lemma sat_entails rho phi a :
  sat rho phi -> entails phi a -> entails [] (csubst rho a).
Proof. intros H Ha; exact (entails_le _ _ _ (entails_subst _ _ Ha rho) (sat_le _ _ H)). Qed.

Lemma sat_cons rho phi a :
  sat rho phi -> entails [] (csubst rho a) -> sat rho (a :: phi).
Proof. intros H Ha c [<- | Hc]; auto. Qed.

Lemma sat_comp rho sigma phi :
  sat rho phi -> sat (fun n => dsubst sigma (rho n)) phi.
Proof.
  intros H c Hc; rewrite <- csubst_comp; exact (entails_subst _ _ (H c Hc) sigma).
Qed.

Lemma sat_up rho phi : sat rho phi -> sat (dup rho) (cshift_ctx phi).
Proof.
  intros H c Hc; unfold cshift_ctx in Hc; apply in_map_iff in Hc.
  destruct Hc as (c' & <- & Hc'); rewrite csubst_up_shift.
  exact (entails_shift _ _ (H c' Hc')).
Qed.

Lemma sat_shift rho r phi : sat rho phi -> sat (dscons r rho) (cshift_ctx phi).
Proof.
  intros H c Hc; unfold cshift_ctx in Hc; apply in_map_iff in Hc.
  destruct Hc as (c' & <- & Hc'); unfold cshift; rewrite csubst_comp.
  rewrite (csubst_ext _ rho); [apply H, Hc' | reflexivity].
Qed.

(** * Judgments at an instance *)

Lemma wf_ty_inst phi Gamma A rho :
  wf_ty phi Gamma A -> sat rho phi ->
  wf_ty [] (map (ty_dsubst rho) Gamma) (ty_dsubst rho A).
Proof.
  intros H Hs; exact (proj1 (proj2 judg_cof_le) _ _ _
    (proj1 (proj2 judg_dsubst) _ _ _ H rho) _ (sat_le _ _ Hs)).
Qed.

Lemma has_ty_inst phi Gamma t A rho :
  has_ty phi Gamma t A -> sat rho phi ->
  has_ty [] (map (ty_dsubst rho) Gamma) (tm_dsubst rho t) (ty_dsubst rho A).
Proof.
  intros H Hs; exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _
    (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ H rho) _ (sat_le _ _ Hs)).
Qed.

Lemma ty_eq_inst phi Gamma A B rho :
  ty_eq phi Gamma A B -> sat rho phi ->
  ty_eq [] (map (ty_dsubst rho) Gamma) (ty_dsubst rho A) (ty_dsubst rho B).
Proof.
  intros H Hs; exact (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _
    (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ H rho) _ (sat_le _ _ Hs)).
Qed.

Lemma tm_eq_inst phi Gamma t u A rho :
  tm_eq phi Gamma t u A -> sat rho phi ->
  tm_eq [] (map (ty_dsubst rho) Gamma) (tm_dsubst rho t) (tm_dsubst rho u) (ty_dsubst rho A).
Proof.
  intros H Hs; exact (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _
    (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ H rho) _ (sat_le _ _ Hs)).
Qed.

Lemma kan_ok_inst phi A r r' a t b rho :
  kan_ok phi [] A r r' a t b -> sat rho phi ->
  kan_ok [] [] (ty_dsubst (dup rho) A) (dsubst rho r) (dsubst rho r')
    (csubst rho a) (tm_dsubst (dup rho) t) (tm_dsubst rho b).
Proof.
  intros HK Hs; destruct (kan_ok_dsubst rho _ _ _ _ _ _ _ _ HK) as (HA & Ht & Hb & Htb).
  pose proof (sat_le _ _ Hs) as Hle.
  split; [| split; [| split]].
  - exact (proj1 (proj2 judg_cof_le) _ _ _ HA _ (cof_le_shift _ _ Hle)).
  - exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht _
      (cof_le_cons _ _ _ (cof_le_shift _ _ Hle))).
  - exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hb _ Hle).
  - exact (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ Htb _ (cof_le_cons _ _ _ Hle)).
Qed.

(** * The rules of [if] and of paths at instances *)

Lemma computable_false : computable TBool tfalse.
Proof. exists tfalse; split; [now right | apply E_refl, T_false, C_nil]. Qed.

(** The paper's Lemma 4.10, for [if]: its scrutinee equals a constant,
    at which the motive is equal to the motive at the scrutinee. *)
Lemma computable_if C u v1 v2 c :
  wf_ty [] [TBool] C -> has_ty [] [] u TBool ->
  has_ty [] [] v1 (ty_subst1 ttrue C) -> has_ty [] [] v2 (ty_subst1 tfalse C) ->
  is_bool c -> tm_eq [] [] u c TBool ->
  computable (ty_subst1 ttrue C) v1 -> computable (ty_subst1 tfalse C) v2 ->
  computable (ty_subst1 u C) (tif C u v1 v2).
Proof.
  intros HC Hu Hv1 Hv2 Hc Huc Cv1 Cv2.
  assert (Hcong : tm_eq [] [] (tif C u v1 v2) (tif C c v1 v2) (ty_subst1 u C))
    by (apply E_if; [apply TE_refl, HC | exact Huc | apply E_refl, Hv1 | apply E_refl, Hv2]).
  assert (Hty : ty_eq [] [] (ty_subst1 c C) (ty_subst1 u C)).
  { apply (ty_eq_subst1 _ _ _ _ _ TBool); [apply C_nil | exact HC | | apply E_sym, Huc].
    destruct Hc as [-> | ->]; [apply T_true, C_nil | apply T_false, C_nil]. }
  destruct Hc as [-> | ->].
  - apply (computable_tm_eq _ v1); [exact (computable_conv _ _ _ Cv1 Hty) |].
    apply E_sym, (E_trans _ _ _ (tif C ttrue v1 v2)); [exact Hcong |].
    apply (E_conv _ _ _ _ (ty_subst1 ttrue C)); [| exact Hty].
    apply E_if_true, T_if; [exact HC | apply T_true, C_nil | exact Hv1 | exact Hv2].
  - apply (computable_tm_eq _ v2); [exact (computable_conv _ _ _ Cv2 Hty) |].
    apply E_sym, (E_trans _ _ _ (tif C tfalse v1 v2)); [exact Hcong |].
    apply (E_conv _ _ _ _ (ty_subst1 tfalse C)); [| exact Hty].
    apply E_if_false, T_if; [exact HC | apply T_false, C_nil | exact Hv1 | exact Hv2].
Qed.

(** * The fundamental lemma *)

(** The paper's Theorem 4.3, for the judgments of types and terms
    without variables of terms. *)
Theorem fundamental :
  (forall phi Gamma, wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> Gamma = [] ->
     forall rho, sat rho phi -> ty_computable (ty_dsubst rho A)) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> Gamma = [] ->
     forall rho, sat rho phi -> computable (ty_dsubst rho A) (tm_dsubst rho t)) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> True) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> True).
Proof.
  apply judg_mut; try (intros; exact I).
  - (* W_path *)
    intros phi Gamma A a0 a1 _ IHA _ IHa0 _ IHa1 -> rho Hs; cbn [ty_dsubst ty_computable].
    pose proof (IHa0 eq_refl rho Hs) as H0; pose proof (IHa1 eq_refl rho Hs) as H1.
    rewrite ty_dsubst_dsubst1 in H0, H1.
    split; [exact (IHA eq_refl _ (sat_up _ _ Hs)) | split; [exact H0 | exact H1]].
  - (* T_var *)
    intros phi Gamma n A _ _ Hn -> rho Hs; inversion Hn.
  - (* T_true *)
    intros; exact computable_true.
  - (* T_false *)
    intros; exact computable_false.
  - (* T_if *)
    intros phi Gamma C u v1 v2 HC _ Hu IHu Hv1 IHv1 Hv2 IHv2 -> rho Hs.
    pose proof (wf_ty_inst _ _ _ _ HC Hs) as HC'.
    pose proof (has_ty_inst _ _ _ _ _ Hu Hs) as Hu'.
    pose proof (has_ty_inst _ _ _ _ _ Hv1 Hs) as Hv1'.
    pose proof (has_ty_inst _ _ _ _ _ Hv2 Hs) as Hv2'.
    pose proof (IHv1 eq_refl rho Hs) as Cv1; pose proof (IHv2 eq_refl rho Hs) as Cv2.
    destruct (IHu eq_refl rho Hs) as (c & Hc & Huc).
    rewrite ty_dsubst_subst1 in *; cbn [tm_dsubst ty_dsubst map] in *.
    exact (computable_if _ _ _ _ c HC' Hu' Hv1' Hv2' Hc Huc Cv1 Cv2).
  - (* T_plam *)
    intros phi Gamma A t a0 a1 Ht IHt H0 _ H1 _ -> rho Hs.
    pose proof (T_plam _ _ _ _ _ _ Ht H0 H1) as Hl.
    apply (proj2 (computable_path _ _ _ _)); intros rho' r.
    rewrite ty_dsubst_dup_dscons, tm_dsubst_comp.
    pose proof (sat_comp _ rho' _ Hs) as Hs'.
    apply (computable_tm_eq _ (tm_dsubst (dscons r (fun m => dsubst rho' (rho m))) t)).
    { exact (IHt eq_refl _ (sat_shift _ r _ Hs')). }
    pose proof (has_ty_inst _ _ _ _ _ Hl Hs') as Hl'; cbn [tm_dsubst ty_dsubst map] in Hl'.
    rewrite <- tm_dsubst1_dup, <- ty_dsubst1_dup.
    apply E_sym; exact (E_path_beta _ _ _ _ _ _ r Hl').
  - (* T_papp *)
    intros phi Gamma A a0 a1 t r _ IHt -> rho Hs.
    pose proof (proj1 (computable_path _ _ _ _) (IHt eq_refl rho Hs) dvar (dsubst rho r)) as H.
    rewrite tm_dsubst_id in H; rewrite ty_dsubst_dsubst1; exact H.
  - (* T_com *)
    intros phi Gamma A r r' a t b HA IHA Ht IHt Hb IHb Htb _ -> rho Hs.
    pose proof (kan_ok_inst _ _ _ r' _ _ _ rho (conj HA (conj Ht (conj Hb Htb))) Hs) as HK.
    pose proof (IHb eq_refl rho Hs) as Cb; rewrite ty_dsubst_dsubst1 in Cb |- *.
    apply (computable_com _ _ _ _ _ _ HK); [exact (IHA eq_refl _ (sat_up _ _ Hs)) | | exact Cb].
    intros rho' Ha; rewrite ty_dsubst_comp, tm_dsubst_comp.
    apply (IHt eq_refl); apply sat_cons; [apply sat_comp, sat_up, Hs |].
    rewrite <- csubst_comp, csubst_up_shift; exact Ha.
  - (* T_abort *)
    intros phi Gamma A Hbot _ _ -> rho Hs.
    pose proof (entails_nil_eq _ _ (sat_entails _ _ _ Hs Hbot)) as H; discriminate H.
  - (* T_split *)
    intros phi Gamma A a t b u Hab HA _ Ht IHt Hu IHu Htu _ -> rho Hs.
    pose proof (has_ty_inst _ _ _ _ rho (T_split _ _ _ _ _ _ _ Hab HA Ht Hu Htu) Hs) as Hsp.
    destruct (entails_nil_or _ _ (sat_entails _ _ _ Hs Hab)) as [Ha | Hb].
    + apply (computable_tm_eq _ _ _ (IHt eq_refl rho (sat_cons _ _ _ Hs Ha))).
      apply E_sym, E_split_l; [exact Hsp | exact Ha].
    + apply (computable_tm_eq _ _ _ (IHu eq_refl rho (sat_cons _ _ _ Hs Hb))).
      apply E_sym, E_split_r; [exact Hsp | exact Hb].
  - (* T_conv *)
    intros phi Gamma t A B _ IHt HAB _ -> rho Hs.
    exact (computable_conv _ _ _ (IHt eq_refl rho Hs) (ty_eq_inst _ _ _ _ _ HAB Hs)).
Qed.
