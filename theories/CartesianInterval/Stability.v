(** Stability of entailment: under weakening of the formula context,
    under substitution of dimension terms for dimension variables, and
    under cut; and the order on formula contexts in which one entails
    every cofibration of the other.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.3 (the admissible weakening and substitution
    of the dimension context, p. 436) and §2.4 (the admissible weakening
    and cut of [φ ⊢Ψ α], p. 439), which the paper states without proof.

    Cut is proved in the general form that replaces every hypothesis by
    a derivation of it, since the rules for ∨ and ∀ extend or shift the
    context; it needs weakening, and substitution for the shift.

    System: CartesianInterval. Layer: syntactic metatheory.
    Dependencies: CartesianInterval.Entailment, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Export Entailment.
Import ListNotations.

(** * Weakening *)

Theorem entails_weaken phi a :
  entails phi a -> forall psi, incl phi psi -> entails psi a.
Proof.
  induction 1; intros psi Hinc.
  - apply E_hyp; auto.
  - now apply E_or_l, IHentails.
  - now apply E_or_r, IHentails.
  - apply (E_or_elim _ a b).
    + apply IHentails1; intros x [<- | Hx]; [now left | right; auto].
    + apply IHentails2; intros x [<- | Hx]; [now left | right; auto].
    + now apply IHentails3.
  - apply E_all_intro, IHentails; now apply incl_map.
  - now apply E_all_elim, IHentails.
  - now apply E_absurd, IHentails.
  - apply E_refl.
  - apply (E_transport _ a r s); auto.
  - now apply (E_all_fresh _ a r), IHentails.
Qed.

(** * Substitution of dimension terms *)

Lemma map_cshift_csubst sigma phi :
  map cshift (map (csubst sigma) phi)
  = map (csubst (dup sigma)) (map cshift phi).
Proof.
  rewrite !map_map; apply map_ext; intros a.
  symmetry; apply csubst_up_shift.
Qed.

Lemma cshift_ctx_dsubst sigma phi :
  cshift_ctx (map (csubst sigma) phi) = map (csubst (dup sigma)) (cshift_ctx phi).
Proof. apply map_cshift_csubst. Qed.

Lemma cshift_ctx_dsubst1 r phi :
  map (csubst (dscons r dvar)) (cshift_ctx phi) = phi.
Proof.
  unfold cshift_ctx; rewrite map_map; rewrite <- (map_id phi) at 2.
  apply map_ext, csubst1_shift.
Qed.

Theorem entails_subst phi a :
  entails phi a ->
  forall sigma, entails (map (csubst sigma) phi) (csubst sigma a).
Proof.
  induction 1; intros sigma; simpl.
  - now apply E_hyp, in_map.
  - now apply E_or_l.
  - now apply E_or_r.
  - apply (E_or_elim _ (csubst sigma a) (csubst sigma b)); auto.
    + exact (IHentails1 sigma).
    + exact (IHentails2 sigma).
  - apply E_all_intro; rewrite map_cshift_csubst; apply IHentails.
  - rewrite csubst_csubst1; apply E_all_elim, IHentails.
  - apply E_absurd, (IHentails sigma).
  - apply E_refl.
  - rewrite csubst_csubst1.
    apply (E_transport _ _ (dsubst sigma r)).
    + exact (IHentails1 sigma).
    + rewrite <- csubst_csubst1; apply IHentails2.
  - apply (E_all_fresh _ _ (dsubst sigma r)).
    rewrite <- dsubst_up_shift; exact (IHentails sigma).
Qed.

(** Weakening by one dimension variable. *)
Corollary entails_shift phi a :
  entails phi a -> entails (map cshift phi) (cshift a).
Proof. intros H; exact (entails_subst phi a H dshift). Qed.

Lemma entails_cshift_bot phi :
  entails phi cbot -> entails (cshift_ctx phi) cbot.
Proof. intros H; exact (entails_shift _ _ H). Qed.

(** Absurd hypotheses stay absurd when one is added. *)
Lemma entails_bot_cons phi a : entails phi cbot -> entails (a :: phi) cbot.
Proof. intros H; exact (entails_weaken _ _ H _ (incl_tl _ (incl_refl _))). Qed.

(** * Cut *)

Lemma entails_cut_all psi b :
  entails psi b ->
  forall phi, (forall c, In c psi -> entails phi c) -> entails phi b.
Proof.
  induction 1; intros phi' Hc.
  - now apply Hc.
  - now apply E_or_l, IHentails.
  - now apply E_or_r, IHentails.
  - apply (E_or_elim _ a b).
    + apply IHentails1; intros d [<- | Hin].
      * apply E_hyp; now left.
      * apply (entails_weaken phi'); [now apply Hc | apply incl_tl, incl_refl].
    + apply IHentails2; intros d [<- | Hin].
      * apply E_hyp; now left.
      * apply (entails_weaken phi'); [now apply Hc | apply incl_tl, incl_refl].
    + now apply IHentails3.
  - apply E_all_intro, IHentails; intros d Hin.
    apply in_map_iff in Hin as (c0 & <- & Hin).
    now apply entails_shift, Hc.
  - now apply E_all_elim, IHentails.
  - now apply E_absurd, IHentails.
  - apply E_refl.
  - apply (E_transport _ a r s); auto.
  - now apply (E_all_fresh _ a r), IHentails.
Qed.

Theorem entails_cut phi a b :
  entails phi a -> entails (a :: phi) b -> entails phi b.
Proof.
  intros Ha Hb; apply (entails_cut_all _ _ Hb).
  intros c [<- | Hin]; [exact Ha | now apply E_hyp].
Qed.

(** * Entailment between formula contexts *)

(** [cof_le ψ φ]: [ψ] entails every cofibration of [φ]. *)
Definition cof_le (psi phi : list cof) : Prop :=
  forall c, In c phi -> entails psi c.

Lemma cof_le_refl phi : cof_le phi phi.
Proof. intros c Hc; now apply E_hyp. Qed.

Lemma cof_le_incl phi psi : incl phi psi -> cof_le psi phi.
Proof. intros H c Hc; apply E_hyp; auto. Qed.

Lemma incl_cons2 {X} (l m : list X) x y : incl l m -> incl l (x :: y :: m).
Proof. intros H z Hz; right; right; auto. Qed.

Lemma entails_le phi psi a : entails phi a -> cof_le psi phi -> entails psi a.
Proof. intros H Hle; exact (entails_cut_all _ _ H _ Hle). Qed.

Lemma cof_le_cons phi psi a : cof_le psi phi -> cof_le (a :: psi) (a :: phi).
Proof.
  intros H c [<- | Hc]; [now apply E_hyp; left|].
  apply (entails_weaken psi); [now apply H | intros x Hx; now right].
Qed.

Lemma cof_le_tl phi a : cof_le (a :: phi) phi.
Proof. apply cof_le_incl, incl_tl, incl_refl. Qed.

Lemma cof_le_tl2 phi a b : cof_le (b :: a :: phi) phi.
Proof. apply cof_le_incl, incl_tl, incl_tl, incl_refl. Qed.

Lemma cof_le_csubst psi phi sigma : cof_le psi phi ->
  cof_le (map (csubst sigma) psi) (map (csubst sigma) phi).
Proof.
  intros H c Hc; apply in_map_iff in Hc; destruct Hc as (c0 & <- & Hc).
  exact (entails_subst _ _ (H _ Hc) sigma).
Qed.

Lemma cof_le_shift phi psi :
  cof_le psi phi -> cof_le (cshift_ctx psi) (cshift_ctx phi).
Proof. exact (cof_le_csubst psi phi dshift). Qed.

Lemma cof_le_cons_r psi phi a : cof_le psi phi -> entails psi a -> cof_le psi (a :: phi).
Proof. intros H Ha c [<- | Hc]; [exact Ha | exact (H c Hc)]. Qed.

Lemma cof_le_cut phi a : entails phi a -> cof_le phi (a :: phi).
Proof. exact (cof_le_cons_r phi phi a (cof_le_refl phi)). Qed.

Lemma cof_le_mid phi a b : cof_le (b :: a :: phi) (b :: phi).
Proof. apply cof_le_incl; intros c [<- | Hc]; [now left | now right; right]. Qed.

Lemma cof_le_swap phi a a' : entails (a' :: phi) a -> cof_le (a' :: phi) (a :: phi).
Proof. intros H c [<- | Hc]; [exact H | apply Entailment.E_hyp; now right]. Qed.

Lemma cof_le_swap_shift phi a a' :
  entails (a' :: phi) a -> cof_le (cshift a' :: cshift_ctx phi) (cshift a :: cshift_ctx phi).
Proof. intros H; apply cof_le_swap, (entails_shift _ _ H). Qed.

(** * Inconsistent hypotheses *)

(** Of [a ∨ b], if one side is inconsistent the other holds. *)
Lemma entails_or_r phi a b :
  entails phi (cor a b) -> entails (a :: phi) cbot -> entails phi b.
Proof.
  intros Hab Ha; apply (E_or_elim _ a b); [| now apply E_hyp; left | exact Hab].
  now apply Entailment.E_absurd.
Qed.

Lemma entails_or_l phi a b :
  entails phi (cor a b) -> entails (b :: phi) cbot -> entails phi a.
Proof.
  intros Hab Hb; apply (E_or_elim _ a b); [now apply E_hyp; left | | exact Hab].
  now apply Entailment.E_absurd.
Qed.

Lemma entails_unshift phi : entails (cshift_ctx phi) cbot -> entails phi cbot.
Proof.
  intros H; pose proof (entails_subst _ _ H (dscons d0 dvar)) as H'.
  rewrite cshift_ctx_dsubst1 in H'; exact H'.
Qed.
