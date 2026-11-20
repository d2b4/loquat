(** The judgments of D5-Lvl over a signature, with no local context
    (part (l3a) of docs/plans/d5-levels.md): a judgment holds when, at
    every assignment meeting its constraints, each use of a constant in
    it meets its declaration's constraints, and D5-Sig's judgment of
    its instance holds at every list of uses that fits the signature
    and covers it ([PSigWfType], [PSigTyping], [PSigConvTerm]); a
    signature is well formed when each declaration is closed and checked
    over the signature before it ([PWfSig]). The instance of a well-formed
    signature at a fitting list is a well-formed signature of D5-Sig
    ([isig_wf]); a constant used at levels at which the constraints
    entail its declaration's has its declared type at them
    ([psig_const]); two uses at levels that agree under the constraints
    are convertible ([psig_const_conv]); and every term whose uses meet
    their declarations' constraints has a fitting list that covers it
    ([fits_exist]), so the judgments are not vacuous. Examples: an axiom
    [T@{u} : U u] used at two levels in one type ([T_two_levels]), and
    [T@{max(u, v)}] convertible to [T@{v}] under [u <= v] ([T_max]).

    Source: Written here, following the scratch file `LevelSig.v` of
    the experiment docs/experiments/level-variables.md (batch 2), on
    LevelTerms.v's terms.

    System: MLTTTarget. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import DeclarativeProperties.
From Loquat.MLTTTarget.Signature Require Import Judgments Properties Stability.
From Loquat.MLTTTarget.Levels Require Import LevelExpr LevelTerms LevelConstRen LevelSig.
Import DeclarativeTypingData.

(** ** Judgments over a signature, by instantiation *)

(** A judgment holds at every assignment meeting the constraints, its
    uses meeting their declarations' constraints, and at every list of
    uses that fits the signature and covers them, in D5-Sig. *)
Definition PSigWfType (Σ : psig) (C : list cstr) (A : pterm) : Type :=
  forall s, csat s C -> uses_ok Σ s A /\
    forall V, uok Σ V -> covers s V A -> inhabited (SigWfType (isig Σ V) (pinst s (kappa V) A)).

Definition PSigTyping (Σ : psig) (C : list cstr) (t A : pterm) : Type :=
  forall s, csat s C -> uses_ok Σ s t /\ uses_ok Σ s A /\
    forall V, uok Σ V -> covers s V t -> covers s V A ->
      inhabited (SigTyping (isig Σ V) (pinst s (kappa V) t) (pinst s (kappa V) A)).

Definition PSigConvTerm (Σ : psig) (C : list cstr) (t u A : pterm) : Type :=
  forall s, csat s C -> uses_ok Σ s t /\ uses_ok Σ s u /\ uses_ok Σ s A /\
    forall V, uok Σ V -> covers s V t -> covers s V u -> covers s V A ->
      inhabited (SigConvTerm (isig Σ V) (pinst s (kappa V) t) (pinst s (kappa V) u) (pinst s (kappa V) A)).

Inductive PWfSig : psig -> Type :=
  | pwfNil : PWfSig nil
  | pwfAx {Σ C A} : PWfSig Σ -> pclosed 0 A -> PSigWfType Σ C A -> PWfSig (cons (PAx C A) Σ)
  | pwfDef {Σ C A t} : PWfSig Σ -> pclosed 0 A -> pclosed 0 t -> PSigWfType Σ C A ->
      PSigTyping Σ C t A ->
      PWfSig (cons (PDef C A t) Σ).

(** ** Weakening of D5-Sig past several declarations *)

Lemma sig_wk_app P T : WfSig (P ++ T) ->
  (forall A, SigWfType T A -> SigWfType (P ++ T) (ren_term (Nat.add (length P)) A)) ×
  (forall t A, SigTyping T t A ->
    SigTyping (P ++ T) (ren_term (Nat.add (length P)) t) (ren_term (Nat.add (length P)) A)).
Proof.
  induction P as [|e P IH]; cbn; intros H.
  - split; intros; asimpl; assumption.
  - destruct (IH (WfSig_tail H)) as (IH1 & IH2).
    destruct (sig_wk H) as (W1 & W2 & _).
    split; intros.
    + pose proof (W1 _ (IH1 _ X)) as K; asimpl in K; asimpl; exact K.
    + pose proof (W2 _ _ (IH2 _ _ X)) as K; asimpl in K; asimpl; exact K.
Qed.

(** ** The instance is a well-formed signature of D5-Sig *)

Lemma kren_add_S n κ c ls : ren_term ↑ (kren (Nat.add n) κ c ls) = kren (Nat.add (S n)) κ c ls.
Proof. unfold kren; now asimpl. Qed.

Lemma entry_type_ientry e κ ls : entry_type (ientry e κ ls) = pinst (tup ls) κ (etype e).
Proof. now destruct e. Qed.

Definition eclosed (e : pentry) : Prop :=
  match e with PAx _ A => pclosed 0 A | PDef _ A t => pclosed 0 A /\ pclosed 0 t end.

Definition echeck (T : signature) (κ : nat -> list nat -> term) (e : pentry) (ls : list nat) : Prop :=
  match e with
  | PAx _ A => inhabited (SigWfType T (pinst (tup ls) κ A))
  | PDef _ A t => inhabited (SigWfType T (pinst (tup ls) κ A)) /\
      inhabited (SigTyping T (pinst (tup ls) κ t) (pinst (tup ls) κ A))
  end.

Lemma ientries_wf e κ us T : eclosed e -> WfSig T -> (forall ls, In ls us -> echeck T κ e ls) ->
  inhabited (WfSig (ientries e κ us ++ T)).
Proof.
  intros Hc HT; induction us as [|ls us IH]; intros Hus; [now constructor |].
  destruct IH as [H]; [intros; apply Hus; now right |].
  destruct (sig_wk_app _ _ H) as (W1 & W2); rewrite ientries_length in W1, W2.
  specialize (Hus ls (or_introl eq_refl)).
  destruct e as [C A|C A t]; cbn in Hc, Hus |- *.
  - destruct Hus as [HA]; constructor; apply wfSigAxiom; [exact H |].
    rewrite <- pinst_kren with (d := 0) by (auto || lia); exact (W1 _ HA).
  - destruct Hc as (HcA & Hct); destruct Hus as ([HA] & [Ht]); constructor;
      apply wfSigDef; [exact H | |].
    + rewrite <- pinst_kren with (d := 0) by (auto || lia); exact (W1 _ HA).
    + rewrite <- !pinst_kren with (d := 0) by (auto || lia); exact (W2 _ _ Ht).
Qed.

Lemma covers_app s V A t : (forall c ls, In (c, ls) (uses s A ++ uses s t) -> In ls (nth c V nil)) ->
  covers s V A /\ covers s V t.
Proof. intros H; split; intros c ls Hin; apply H, in_or_app; auto. Qed.

Theorem isig_wf Σ V : PWfSig Σ -> uok Σ V -> inhabited (WfSig (isig Σ V)).
Proof.
  intros HΣ; induction HΣ as [|Σ C A HΣ IH Hc HA|Σ C A t HΣ IH HcA Hct HA Ht] in V |- *.
  1: destruct V; cbn; [constructor; constructor | easy].
  all: destruct V as [|us V]; cbn; [easy |]; intros (HU & Hus).
  all: destruct (IH V HU) as [H]; apply ientries_wf; cbn; auto.
  - intros ls Hls; destruct (Hus ls Hls) as (Hs & Hcov).
    exact (proj2 (HA _ Hs) V HU Hcov).
  - intros ls Hls; destruct (Hus ls Hls) as (Hs & Hcov).
    destruct (covers_app _ _ _ _ Hcov) as (HcovA & Hcovt); split.
    + exact (proj2 (HA _ Hs) V HU HcovA).
    + exact (proj2 (proj2 (Ht _ Hs)) V HU Hcovt HcovA).
Qed.

(** ** A constant used at levels has its declared type at them *)

Lemma pwf_tail e Σ : PWfSig (cons e Σ) -> PWfSig Σ.
Proof. now inversion 1. Qed.

Lemma WfSig_app_r P T : WfSig (P ++ T) -> WfSig T.
Proof. induction P; cbn; auto; intros H; exact (IHP (WfSig_tail H)). Qed.

Lemma pwf_nth Σ c e : PWfSig Σ -> nth_error Σ c = Some e -> eclosed e /\
  forall s, csat s (ecstr e) -> forall c' ls, In (c', ls) (uses s (etype e)) ->
    exists e', nth_error Σ (S c + c') = Some e' /\ csat (tup ls) (ecstr e').
Proof.
  intros HΣ; induction HΣ as [|Σ C A HΣ IH Hc HA|Σ C A t HΣ IH HcA Hct HA Ht] in c |- *;
    destruct c; cbn; intros Hn; try discriminate; try (exact (IH _ Hn)).
  all: injection Hn as <-; split; cbn; auto.
  all: intros s Hs; exact (proj1 (HA s Hs)).
Qed.

Lemma ientries_const e κ us T ls : pclosed 0 (etype e) -> WfSig (ientries e κ us ++ T) -> In ls us ->
  inhabited (SigTyping (ientries e κ us ++ T) (tRel (index ls us))
    (pinst (tup ls) (kren (Nat.add (length us)) κ) (etype e))).
Proof.
  intros Hc; induction us as [|ls0 us IH]; cbn; intros H Hin; [easy |].
  rewrite (pinst_ext (tup ls) (tup ls) (kren (Nat.add (S (length us))) κ)
    (kren ↑ (kren (Nat.add (length us)) κ))) by (reflexivity || (intros; symmetry; apply kren_add_S)).
  rewrite <- pinst_kren with (d := 0) by (auto || lia).
  destruct (list_eq_dec Nat.eq_dec ls ls0) as [<-|Hne].
  - constructor; pose proof (sig_const_typed H (in_sig_here _ _)) as K.
    rewrite entry_type_ientry, pinst_kren with (d := 0) in K by (auto || lia).
    rewrite <- pinst_kren with (d := 0) in K by (auto || lia); exact K.
  - destruct Hin as [->|Hin]; [contradiction |].
    destruct (IH (WfSig_tail H) Hin) as [K]; constructor.
    exact (fst (snd (sig_wk H)) _ _ K).
Qed.

Lemma iconst Σ V c e ls : PWfSig Σ -> uok Σ V -> WfSig (isig Σ V) -> nth_error Σ c = Some e ->
  In ls (nth c V nil) ->
  inhabited (SigTyping (isig Σ V) (tRel (upos V c ls))
    (pinst (tup ls) (fun c' => kappa V (S c + c')) (etype e))).
Proof.
  induction Σ as [|e0 Σ IH] in V, c |- *; intros HΣ HV HW Hn Hin; [destruct c; discriminate |].
  destruct V as [|us V]; [cbn in HV; contradiction |]; destruct HV as (HV & _); cbn in HW.
  destruct c as [|c]; cbn in Hn, Hin |- *.
  - injection Hn as <-.
    assert (Hc : pclosed 0 (etype e0))
      by (destruct (pwf_nth _ 0 _ HΣ eq_refl) as (Hc & _); destruct e0; cbn in *; tauto).
    exact (ientries_const _ _ _ _ _ Hc HW Hin).
  - assert (Hc : pclosed 0 (etype e))
      by (destruct (pwf_nth _ (S c) _ HΣ Hn) as (Hc & _); destruct e; cbn in *; tauto).
    destruct (IH V c (pwf_tail _ _ HΣ) HV (WfSig_app_r _ _ HW) Hn Hin) as [K].
    pose proof (snd (sig_wk_app _ _ HW) _ _ K) as K'.
    rewrite pinst_kren with (d := 0), ientries_length in K' by (auto || lia).
    constructor; exact K'.
Qed.

(** The rule of a constant: used at levels meeting its constraints, it
    has its declared type at them, its constants past it. *)
Theorem psig_const Σ C c e es : PWfSig Σ -> nth_error Σ c = Some e ->
  (forall s, csat s C -> csat (lcomp s (tupl es)) (ecstr e)) ->
  PSigTyping Σ C (pConst c es) (pcren (Nat.add (S c)) (plsub (tupl es) (etype e))).
Proof.
  intros HΣ Hn Hes s Hs.
  pose proof (csat_ext _ _ _ (lcomp_tupl s es) (Hes s Hs)) as Hes'.
  destruct (pwf_nth _ _ _ HΣ Hn) as (_ & Hty).
  split; [| split].
  - intros c' ls [[= <- <-] | []]; eauto.
  - intros c' ls Hin; rewrite uses_pcren, uses_plsub, in_map_iff in Hin.
    destruct Hin as ([c'' ls'] & [= <- <-] & Hin); cbn.
    exact (Hty _ (Hes s Hs) _ _ Hin).
  - intros V HV Hct _; destruct (isig_wf _ _ HΣ HV) as [HW].
    destruct (iconst _ _ _ _ (map (leval s) es) HΣ HV HW Hn (Hct _ _ (or_introl eq_refl))) as [K].
    constructor; cbn; rewrite pinst_pcren, pinst_plsub.
    erewrite pinst_ext; [exact K | apply lcomp_tupl | reflexivity].
Qed.

(** ** A list of uses that fits exists *)

Lemma ufrom_fits Σ L : PWfSig Σ ->
  (forall c ls, In (c, ls) L -> exists e, nth_error Σ c = Some e /\ csat (tup ls) (ecstr e)) ->
  uok Σ (ufrom Σ L) /\ forall c ls, In (c, ls) L -> In ls (nth c (ufrom Σ L) nil).
Proof.
  intros HΣ; induction HΣ as [|Σ C A HΣ IH Hc HA|Σ C A t HΣ IH HcA Hct HA Ht] in L |- *; intros HL.
  1: split; [exact I |]; intros c ls Hin; destruct (HL c ls Hin) as (e & He & _);
       destruct c; discriminate.
  all: cbn [ufrom]; match goal with |- context [ufrom ?S ?L2] => set (Σ' := S) in *; set (L' := L2) end.
  all: assert (HL' : forall c ls, In (c, ls) L' -> exists e, nth_error Σ' c = Some e /\ csat (tup ls) (ecstr e)).
  all: try (intros c ls Hin; apply in_app_or in Hin; destruct Hin as [Hin | Hin];
    [apply in_pickS in Hin; exact (HL _ _ Hin) |];
    apply in_flat_map in Hin as (ls0 & Hls0 & Hin); apply in_pick0 in Hls0;
    destruct (HL _ _ Hls0) as (e & He & Hs); cbn in He; injection He as <-; cbn in Hs, Hin).
  1: exact (proj1 (HA _ Hs) _ _ Hin).
  2: apply in_app_or in Hin as [Hin | Hin];
       [exact (proj1 (HA _ Hs) _ _ Hin) | exact (proj1 (Ht _ Hs) _ _ Hin)].
  all: destruct (IH L' HL') as (IH1 & IH2); split; [split; [exact IH1 |] |].
  all: try (intros ls Hls; pose proof Hls as Hls'; apply in_pick0 in Hls;
    destruct (HL _ _ Hls) as (e & He & Hs); cbn in He; injection He as <-; split; [exact Hs |];
    intros c ls' Hin; apply IH2, in_or_app; right; apply in_flat_map; exists ls; split; assumption).
  all: intros [|c] ls Hin; cbn; [apply in_pick0; exact Hin | apply IH2, in_or_app; left; apply in_pickS; exact Hin].
Qed.

(** Every term whose uses meet their declarations' constraints has a
    list of uses that fits the signature and covers it. *)
Corollary fits_exist Σ s t A : PWfSig Σ -> uses_ok Σ s t -> uses_ok Σ s A ->
  exists V, uok Σ V /\ covers s V t /\ covers s V A.
Proof.
  intros HΣ Ht HA; destruct (ufrom_fits Σ (uses s t ++ uses s A) HΣ) as (H1 & H2).
  - intros c ls Hin; apply in_app_or in Hin as [Hin | Hin]; auto.
  - exists (ufrom Σ (uses s t ++ uses s A)); split; [exact H1 | split];
      intros c ls Hin; apply H2, in_or_app; auto.
Qed.

(** * Example: an axiom used at two levels *)

(** [T@{u} : U u]. *)
Definition sigT : psig := cons (PAx nil (pSort (LVar 0))) nil.

Lemma sigT_wf : PWfSig sigT.
Proof.
  constructor; [constructor | exact I |].
  intros s _; split; [intros c ls [] |].
  intros V _ _; constructor; unfold SigWfType; cbn; apply wfTypeU, connil.
Qed.

Lemma T_at k : PSigTyping sigT nil (pConst 0 (cons (LNum k) nil))
  (pcren (Nat.add 1) (plsub (tupl (cons (LNum k) nil)) (pSort (LVar 0)))).
Proof.
  exact (psig_const sigT nil 0 (PAx nil (pSort (LVar 0))) _ sigT_wf eq_refl
    (fun s _ c H => match H with end)).
Qed.

(** [T@{0} -> T@{1}], whose instance holds two axioms. *)
Example T_two_levels : PSigWfType sigT nil
  (pProd (pEl (pConst 0 (cons (LNum 0) nil))) (pEl (pConst 0 (cons (LNum 1) nil)))).
Proof.
  intros s _; split.
  - intros c ls Hin; cbn in Hin.
    destruct Hin as [[= <- <-] | [[= <- <-] | []]]; eexists; split; [reflexivity | intros ? [] | reflexivity | intros ? []].
  - intros V HV Hcov.
    assert (Hc0 : covers s V (pConst 0 (cons (LNum 0) nil)))
      by (intros c ls [[= <- <-] | []]; apply Hcov; cbn; auto).
    assert (Hc1 : covers s V (pConst 0 (cons (LNum 1) nil)))
      by (intros c ls [[= <- <-] | []]; apply Hcov; cbn; auto).
    assert (Hn : forall k, covers s V (pcren (Nat.add 1) (plsub (tupl (cons (LNum k) nil)) (pSort (LVar 0)))))
      by (intros k c ls []).
    destruct (proj2 (proj2 (T_at 0 s ltac:(intros ? []))) V HV Hc0 (Hn 0)) as [K0].
    destruct (proj2 (proj2 (T_at 1 s ltac:(intros ? []))) V HV Hc1 (Hn 1)) as [K1].
    destruct (isig_wf _ _ sigT_wf HV) as [HW]; pose proof (wf_sig_ctx HW) as HΓ.
    unfold SigWfType, SigTyping in *.
    set (σ := sig_subst (isig sigT V)) in *; set (Γ := sig_ctx (isig sigT V)) in *.
    set (p0 := upos V 0 (cons 0 nil)) in *; set (p1 := upos V 0 (cons 1 nil)) in *.
    change [Γ |-[de] σ p0 : U 0] in K0; change [Γ |-[de] σ p1 : U 1] in K1.
    assert (E : (pinst s (kappa V) (pProd (pEl (pConst 0 (cons (LNum 0) nil)))
      (pEl (pConst 0 (cons (LNum 1) nil)))))[σ] = tProd (tEl (σ p0)) (tEl (σ p1)⟨↑⟩))
      by (cbn; unfold kup, kappa; now asimpl).
    rewrite E; constructor; apply wfTypeProd; [exact (wfTypeEl K0) |].
    assert (Hw : [Γ ,, tEl (σ p0) |-[de] (σ p1)⟨@wk1 Γ (tEl (σ p0))⟩ : (U 1)⟨@wk1 Γ (tEl (σ p0))⟩])
      by (apply typing_wk; [exact K1 | exact (concons HΓ (wfTypeEl K0))]).
    rewrite !wk1_ren_on in Hw; exact (wfTypeEl Hw).
Qed.

(** * Conversion of uses at levels that agree *)

(** Two uses of a constant whose levels agree at every assignment meeting
    the constraints are one constant at each instance: convertible by
    the levels' arithmetic, as lifts are in batch 1. *)
Theorem psig_const_conv Σ C c es es' A : PSigTyping Σ C (pConst c es) A ->
  (forall s, csat s C -> map (leval s) es = map (leval s) es') ->
  PSigConvTerm Σ C (pConst c es) (pConst c es') A.
Proof.
  intros D Hes s Hs; destruct (D s Hs) as (H1 & H2 & H3).
  assert (Hu : uses s (pConst c es') = uses s (pConst c es)) by (cbn; now rewrite (Hes s Hs)).
  unfold uses_ok, covers in *; rewrite Hu; split; [| split; [| split]]; auto.
  intros V HV Ht _ HA; destruct (H3 V HV Ht HA) as [K]; constructor.
  unfold SigConvTerm, SigTyping in *; cbn in *; rewrite <- (Hes s Hs); exact (TermRefl K).
Qed.

(** [T@{max(u, v)}] is [T@{v}] when [u <= v]. *)
Example T_max : PSigConvTerm sigT (cons (CLe (LVar 0) (LVar 1)) nil)
  (pConst 0 (cons (LMax (LVar 0) (LVar 1)) nil)) (pConst 0 (cons (LVar 1) nil))
  (pcren (Nat.add 1) (plsub (tupl (cons (LMax (LVar 0) (LVar 1)) nil)) (pSort (LVar 0)))).
Proof.
  apply psig_const_conv.
  - exact (psig_const sigT _ 0 (PAx nil (pSort (LVar 0))) _ sigT_wf eq_refl
      (fun s _ c H => match H with end)).
  - intros s Hs; specialize (Hs _ (or_introl eq_refl)); cbn in *; f_equal; lia.
Qed.
