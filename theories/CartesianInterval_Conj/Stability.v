(** Stability of entailment with conjunction, under weakening of the
    formula context, under substitution of dimension terms for
    dimension variables, and under cut; and the laws of the equality of
    cofibrations: an equivalence, a congruence for the connectives,
    stable under weakening and substitution, and respected by
    entailment on both sides.

    Source: Written here, following C1a's [Stability.v], whose
    statements follow Angiuli, Brunerie, Coquand, Harper, Hou (Favonia)
    and Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.3 (p. 436) and §2.4 (p. 439). The laws of equality are
    what §2.16 (p. 454) uses of "propositional univalence": that a
    judgment under [α] holds under an equal [β].

    System: CartesianInterval_Conj. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require Export Entailment.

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
  - apply E_and_intro; auto.
  - apply (E_and_elim _ a b); [now apply IHentails1|].
    apply IHentails2; intros x [<- | [<- | Hx]]; [now left | right; now left | right; right; auto].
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
  - apply E_and_intro; auto.
  - apply (E_and_elim _ (csubst sigma a) (csubst sigma b)); auto.
    exact (IHentails2 sigma).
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
      * apply entails_head.
      * apply (entails_weaken phi'); [now apply Hc | apply incl_tl, incl_refl].
    + apply IHentails2; intros d [<- | Hin].
      * apply entails_head.
      * apply (entails_weaken phi'); [now apply Hc | apply incl_tl, incl_refl].
    + now apply IHentails3.
  - apply E_and_intro; auto.
  - apply (E_and_elim _ a b); [now apply IHentails1|].
    apply IHentails2; intros d [<- | [<- | Hin]].
    + apply entails_head.
    + apply E_hyp; right; now left.
    + apply (entails_weaken phi'); [now apply Hc | apply incl_tl, incl_tl, incl_refl].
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

(** A hypothesis may be replaced by one that entails it. *)
Lemma entails_hyp_le phi a b c :
  entails (b :: phi) a -> entails (a :: phi) c -> entails (b :: phi) c.
Proof.
  intros Hba Hc; apply (entails_cut_all _ _ Hc); intros d [<- | Hd]; [exact Hba|].
  apply E_hyp; now right.
Qed.

(** * Universal quantification *)

Lemma csubst1_var0_up_shift a : csubst1 (dvar 0) (csubst (dup dshift) a) = a.
Proof.
  unfold csubst1; rewrite csubst_comp.
  rewrite (csubst_ext _ dvar a); [apply csubst_id | now intros [|n]].
Qed.

(** Monotonicity of ∀. *)
Lemma all_mono phi a b :
  entails phi (call a) -> entails (a :: map cshift phi) b ->
  entails phi (call b).
Proof.
  intros Ha Hb; apply E_all_intro, (entails_cut _ a); [|exact Hb].
  rewrite <- (csubst1_var0_up_shift a).
  exact (E_all_elim _ _ (dvar 0) (entails_shift _ _ Ha)).
Qed.

(** * Entailment between formula contexts *)

(** [cof_le ψ φ]: [ψ] entails every cofibration of [φ]. *)
Definition cof_le (psi phi : list cof) : Prop :=
  forall c, In c phi -> entails psi c.

Lemma cof_le_incl phi psi : incl phi psi -> cof_le psi phi.
Proof. intros H c Hc; apply E_hyp; auto. Qed.

Lemma entails_le phi psi a : entails phi a -> cof_le psi phi -> entails psi a.
Proof. intros H Hle; exact (entails_cut_all _ _ H _ Hle). Qed.

Lemma cof_le_cons phi psi a : cof_le psi phi -> cof_le (a :: psi) (a :: phi).
Proof.
  intros H c [<- | Hc]; [now apply E_hyp; left|].
  apply (entails_weaken psi); [now apply H | intros x Hx; now right].
Qed.

Lemma cof_le_tl phi a : cof_le (a :: phi) phi.
Proof. apply cof_le_incl, incl_tl, incl_refl. Qed.

Lemma cof_le_csubst psi phi sigma : cof_le psi phi ->
  cof_le (map (csubst sigma) psi) (map (csubst sigma) phi).
Proof.
  intros H c Hc; apply in_map_iff in Hc; destruct Hc as (c0 & <- & Hc).
  exact (entails_subst _ _ (H _ Hc) sigma).
Qed.

Lemma cof_le_shift phi psi :
  cof_le psi phi -> cof_le (cshift_ctx psi) (cshift_ctx phi).
Proof. exact (cof_le_csubst psi phi dshift). Qed.

(** * Equality of cofibrations *)

Lemma cof_eq_refl phi a : cof_eq phi a a.
Proof. split; apply entails_head. Qed.

Lemma cof_eq_sym phi a b : cof_eq phi a b -> cof_eq phi b a.
Proof. intros [H1 H2]; now split. Qed.

Lemma cof_eq_trans phi a b c : cof_eq phi a b -> cof_eq phi b c -> cof_eq phi a c.
Proof.
  intros [Hab Hba] [Hbc Hcb]; split.
  - exact (entails_hyp_le _ _ _ _ Hab Hbc).
  - exact (entails_hyp_le _ _ _ _ Hcb Hba).
Qed.

(** Equal cofibrations are entailed together, and as hypotheses entail
    the same: a judgment under one holds under the other. *)
Theorem cof_eq_entails phi a b : cof_eq phi a b -> entails phi a -> entails phi b.
Proof. intros [Hab _] Ha; exact (entails_cut _ _ _ Ha Hab). Qed.

Theorem cof_eq_hyp phi a b c :
  cof_eq phi a b -> entails (a :: phi) c -> entails (b :: phi) c.
Proof. intros [_ Hba] Hc; exact (entails_hyp_le _ _ _ _ Hba Hc). Qed.

Lemma cof_eq_weaken phi psi a b : cof_eq phi a b -> incl phi psi -> cof_eq psi a b.
Proof.
  intros [Hab Hba] Hinc; split; (eapply entails_weaken; [eassumption|]);
    apply incl_cons; [now left | | now left |]; now apply incl_tl.
Qed.

Lemma cof_eq_le phi psi a b : cof_eq phi a b -> cof_le psi phi -> cof_eq psi a b.
Proof.
  intros [Hab Hba] Hle; split;
    [exact (entails_le _ _ _ Hab (cof_le_cons _ _ _ Hle))
    | exact (entails_le _ _ _ Hba (cof_le_cons _ _ _ Hle))].
Qed.

Theorem cof_eq_subst phi a b sigma :
  cof_eq phi a b ->
  cof_eq (map (csubst sigma) phi) (csubst sigma a) (csubst sigma b).
Proof. intros [Hab Hba]; split; [exact (entails_subst _ _ Hab sigma) | exact (entails_subst _ _ Hba sigma)]. Qed.

(** A congruence for the connectives. *)
Lemma cof_eq_or phi a a' b b' :
  cof_eq phi a a' -> cof_eq phi b b' -> cof_eq phi (cor a b) (cor a' b').
Proof.
  intros [Ha Ha'] [Hb Hb']; split.
  - apply (E_or_elim _ a b); [| | apply entails_head].
    + apply E_or_l; apply (entails_weaken _ _ Ha); intros x [<- | Hx]; [now left | right; now right].
    + apply E_or_r; apply (entails_weaken _ _ Hb); intros x [<- | Hx]; [now left | right; now right].
  - apply (E_or_elim _ a' b'); [| | apply entails_head].
    + apply E_or_l; apply (entails_weaken _ _ Ha'); intros x [<- | Hx]; [now left | right; now right].
    + apply E_or_r; apply (entails_weaken _ _ Hb'); intros x [<- | Hx]; [now left | right; now right].
Qed.

Lemma cof_eq_and phi a a' b b' :
  cof_eq phi a a' -> cof_eq phi b b' -> cof_eq phi (cand a b) (cand a' b').
Proof.
  intros [Ha Ha'] [Hb Hb']; split.
  - apply (E_and_elim _ a b); [apply entails_head|].
    apply E_and_intro; [apply (entails_weaken _ _ Ha) | apply (entails_weaken _ _ Hb)];
      intros x [<- | Hx]; [right; now left | now right; right; right | now left | now right; right; right].
  - apply (E_and_elim _ a' b'); [apply entails_head|].
    apply E_and_intro; [apply (entails_weaken _ _ Ha') | apply (entails_weaken _ _ Hb')];
      intros x [<- | Hx]; [right; now left | now right; right; right | now left | now right; right; right].
Qed.

Lemma cof_eq_all phi a b :
  cof_eq (cshift_ctx phi) a b -> cof_eq phi (call a) (call b).
Proof.
  intros [Hab Hba]; split; (eapply all_mono; [apply entails_head|]); simpl.
  - apply (entails_weaken _ _ Hab); intros x [<- | Hx]; [now left | right; now right].
  - apply (entails_weaken _ _ Hba); intros x [<- | Hx]; [now left | right; now right].
Qed.
