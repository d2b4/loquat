(** The instance of D5-Lvl's local contexts (part (l3b) of
    docs/plans/d5-levels.md): constants past [n] local variables ([kn]),
    the constants of a signature's instance elaborated into its context
    ([kel]), the instance of a local context after the signature's
    elaborated context ([ictx]) and of a term in it ([iat]), the
    instance's variables ([in_pctx]) and weakening past it ([wk_pctx]);
    the instance at [kel] of a closed term is its instance at the
    signature's variables, elaborated ([pinst_kel]); the uses of a
    substituted term ([uses_psubst1]); and lists of uses that contain
    one another, whose union fits a signature that both fit
    ([uok_union]). LevelCtxJudgments.v states the judgments with these.

    Source: Written here, on LevelTerms.v's terms, LevelTermSubst.v's
    substitution and LevelSig.v's instance of a signature; the scratch
    files of the experiment docs/experiments/level-variables.md stop
    before local contexts.

    System: MLTTTarget. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import DeclarativeProperties.
From Loquat.MLTTTarget.Signature Require Import Judgments Stability.
From Loquat.MLTTTarget.Levels Require Import LevelTerms LevelTermSubst LevelConstRen LevelSig.
Import DeclarativeTypingData.

(** * Constants past local variables *)

(** Constants past [n] local variables, shifted [n] times. *)
Definition kn (n : nat) (κ : nat -> list nat -> term) : nat -> list nat -> term := Nat.iter n kup κ.

Lemma kn_ren n κ c ls : kn n κ c ls = ren_term (Nat.add n) (κ c ls).
Proof.
  induction n; cbn.
  - symmetry; apply rinstId'_term.
  - change (ren_term shift (kn n κ c ls) = ren_term (Nat.add (S n)) (κ c ls)).
    rewrite IHn, renRen_term; apply extRen_term; intros m; reflexivity.
Qed.

(** For a closed term, past [n] locals is a renaming. *)
Lemma pinst_kn s κ n t : pclosed 0 t -> pinst s (kn n κ) t = (pinst s κ t)⟨Nat.add n⟩.
Proof.
  intros Hc; transitivity (pinst s (kren (Nat.add n) κ) t);
    [| symmetry; exact (pinst_kren s κ (Nat.add n) 0 t Hc (fun m Hm => ltac:(lia)))].
  apply pinst_ext; [reflexivity |]; intros c ls; unfold kren; apply kn_ren.
Qed.
(** * Elaborated constants *)

Lemma up_fix_rel sg d : (forall n, n < d -> sg n = tRel n) -> forall n, n < S d -> up_term_term sg n = tRel n.
Proof. intros H [|n] Hn; cbn; [reflexivity |]; unfold funcomp; rewrite H by lia; reflexivity. Qed.

Lemma kup_ksubst sg κ κ' : (forall c ls, subst_term sg (κ c ls) = κ' c ls) ->
  forall c ls, subst_term (up_term_term sg) (kup κ c ls) = kup κ' c ls.
Proof.
  intros Hk c ls; unfold kup; rewrite <- Hk, renSubst_term, substRen_term.
  apply ext_term; intros n; reflexivity.
Qed.

(** On a term with no free variable below [d], a substitution that fixes
    them moves only the constants. *)
Lemma pinst_ksubst s d t : pclosed d t -> forall sg κ κ', (forall n, n < d -> sg n = tRel n) ->
  (forall c ls, subst_term sg (κ c ls) = κ' c ls) -> subst_term sg (pinst s κ t) = pinst s κ' t.
Proof.
  induction t in d |- *; cbn; intros Hc sg κ κ' Hs Hk; rewrite ?iter_cLift_subst;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; try reflexivity.
  all: try (rewrite Hs by lia; reflexivity).
  all: try apply Hk.
  all: f_equal; eauto 6 using up_fix_rel, kup_ksubst.
Qed.

(** A constant at levels: the variable of the signature's instance,
    elaborated by the instance's substitution. *)
Definition kel (Σ : psig) (V : puses) : nat -> list nat -> term :=
  fun c ls => (kappa V c ls)[sig_subst (isig Σ V)].

(** The constants' terms of the instance, elaborated: the instance at
    [kel] of a closed term is its instance at [kappa], elaborated. *)
Lemma pinst_kel Σ V s t : pclosed 0 t ->
  pinst s (kel Σ V) t = (pinst s (kappa V) t)[sig_subst (isig Σ V)].
Proof. intros Hc; symmetry; apply (pinst_ksubst s 0 t Hc); [intros; lia | reflexivity]. Qed.
(** * The instance of a local context *)

(** A local context's types, each past the variables before it. *)
Fixpoint pctx (s : nat -> nat) (κ : nat -> list nat -> term) (Γ : list pterm) : context :=
  match Γ with nil => nil | cons A Γ' => cons (pinst s (kn (length Γ') κ) A) (pctx s κ Γ') end.

(** The context of the instance: the local context after the signature's
    elaborated context. *)
Definition ictx Σ V s Γ : context := sig_ctx (isig Σ V) ,,, pctx s (kel Σ V) Γ.
Definition iat Σ V s (Γ : list pterm) t : term := pinst s (kn (length Γ) (kel Σ V)) t.

(** The local variable [n] of a context instance. *)
Lemma in_pctx Δ s κ Γ n A : nth_error Γ n = Some A ->
  in_ctx (Δ ,,, pctx s κ Γ) n (pinst s (kn (length Γ - S n) κ) A)⟨Nat.add (S n)⟩.
Proof.
  induction Γ as [|B Γ IH] in n |- *; [destruct n; discriminate |].
  destruct n as [|n]; cbn; intros Hn.
  - injection Hn as <-; rewrite Nat.sub_0_r; apply in_here.
  - specialize (IH n Hn); replace ((pinst s (kn (length Γ - S n) κ) A)⟨fun x => S (S (n + x))⟩)
      with ((pinst s (kn (length Γ - S n) κ) A)⟨Nat.add (S n)⟩⟨↑⟩)
      by (rewrite renRen_term; apply extRen_term; intros m; reflexivity).
    now apply in_there.
Qed.

(** Weakening past a local context's instance. *)
Lemma wk_pctx Δ s κ Γ : [|-[de] Δ ,,, pctx s κ Γ] -> forall t A, [Δ |-[de] t : A] ->
  [Δ ,,, pctx s κ Γ |-[de] t⟨Nat.add (length Γ)⟩ : A⟨Nat.add (length Γ)⟩].
Proof.
  induction Γ as [|B Γ IH]; cbn; intros HΓ t A H.
  - rewrite !rinstId'_term; exact H.
  - pose proof HΓ as HΓ'; inversion HΓ' as [|? ? HΓ0 _]; subst.
    pose proof (fst (snd (wk_shift_all HΓ)) _ _ (IH HΓ0 _ _ H)) as K.
    rewrite !renRen_term in K; exact K.
Qed.
(** * Uses *)

Lemma uses_pren s xi t : uses s (pren xi t) = uses s t.
Proof. induction t in xi |- *; cbn; rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3, ?IHt4, ?IHt5, ?IHt6; reflexivity. Qed.

Lemma uses_psubst s tau t p : In p (uses s (psubst tau t)) -> In p (uses s t) \/ exists n, In p (uses s (tau n)).
Proof.
  assert (Hup : forall tau, (forall n, In p (uses s (pup tau n)) -> exists m, In p (uses s (tau m)))).
  { intros tau' [|n]; cbn; [intros [] |]; rewrite uses_pren; eauto. }
  induction t in tau |- *; cbn; intros H; rewrite ?in_app_iff in *; eauto.
  all: repeat match goal with H : _ \/ _ |- _ => destruct H end.
  all: match goal with H : In _ (uses _ (psubst ?tau' ?t)), IH : forall _, In _ (uses _ (psubst _ ?t)) -> _ |- _ =>
    destruct (IH _ H) as [? | [m Hm]] end; [left; tauto | right].
  all: repeat match goal with Hm : In _ (uses _ (pup _ _)) |- _ => apply Hup in Hm; destruct Hm as [? Hm] end; eauto.
Qed.

(** The uses of [psubst1 a B] are those of [B] and of [a]. *)
Lemma uses_psubst1 s a B p : In p (uses s (psubst1 a B)) -> In p (uses s B) \/ In p (uses s a).
Proof.
  intros H; destruct (uses_psubst _ _ _ _ H) as [H' | [[|n] Hn]]; auto; destruct Hn.
Qed.

Lemma pclosed_pcren f d t : pclosed d (pcren f t) <-> pclosed d t.
Proof. induction t in d |- *; cbn; rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3, ?IHt4, ?IHt5, ?IHt6; tauto. Qed.

Lemma pclosed_plsub th d t : pclosed d (plsub th t) <-> pclosed d t.
Proof. induction t in d |- *; cbn; rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3, ?IHt4, ?IHt5, ?IHt6; tauto. Qed.
(** * Lists of uses that contain one another *)

Definition vincl (V V' : puses) : Prop := forall c ls, In ls (nth c V nil) -> In ls (nth c V' nil).

Fixpoint vunion (V1 V2 : puses) : puses :=
  match V1, V2 with
  | cons us1 V1', cons us2 V2' => cons (us1 ++ us2) (vunion V1' V2')
  | nil, _ => V2
  | _, nil => V1
  end.

Lemma nth_vunion V1 V2 c : nth c (vunion V1 V2) nil = nth c V1 nil ++ nth c V2 nil.
Proof.
  induction V1 as [|us1 V1 IH] in V2, c |- *; [destruct c; reflexivity |].
  destruct V2 as [|us2 V2]; destruct c; cbn; rewrite ?app_nil_r; auto.
Qed.

Lemma vincl_ul V1 V2 : vincl V1 (vunion V1 V2).
Proof. intros c ls Hin; rewrite nth_vunion; apply in_or_app; auto. Qed.

Lemma vincl_ur V1 V2 : vincl V2 (vunion V1 V2).
Proof. intros c ls Hin; rewrite nth_vunion; apply in_or_app; auto. Qed.

Lemma vincl_union_l V1 V2 V : vincl (vunion V1 V2) V -> vincl V1 V.
Proof. intros H c ls Hin; apply H; rewrite nth_vunion; apply in_or_app; auto. Qed.

Lemma vincl_union_r V1 V2 V : vincl (vunion V1 V2) V -> vincl V2 V.
Proof. intros H c ls Hin; apply H; rewrite nth_vunion; apply in_or_app; auto. Qed.

(** Two lists that fit a signature have a union that fits it. *)
Lemma uok_union Σ V1 V2 : uok Σ V1 -> uok Σ V2 -> uok Σ (vunion V1 V2).
Proof.
  induction Σ as [|e Σ IH] in V1, V2 |- *; destruct V1 as [|us1 V1], V2 as [|us2 V2]; cbn; try tauto.
  intros (H1 & K1) (H2 & K2); split; [auto |].
  intros ls Hls; apply in_app_or in Hls as [Hls | Hls];
    [destruct (K1 _ Hls) as (Hc & Hu) | destruct (K2 _ Hls) as (Hc & Hu)]; split; auto;
    intros c ls' Hin; rewrite nth_vunion; apply in_or_app; auto.
Qed.

Lemma covers_vincl s V V' t : covers s V t -> vincl V V' -> covers s V' t.
Proof. intros H Hv c ls Hin; exact (Hv _ _ (H _ _ Hin)). Qed.
