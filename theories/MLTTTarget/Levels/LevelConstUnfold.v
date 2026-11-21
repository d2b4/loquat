(** A constant's instance, for the stuck forms of D5-Lvl's decider
    (part (l5d3b2b1) of docs/plans/d5-levels.md). At levels its uses
    cover, a use of a definition has the instance of its unfolding
    [pdelta], the definition's body at the levels with its constants
    past it ([pinst_pdelta]), and a use of an axiom a variable
    ([pinst_pax]): in the signature of the uses, the use's body is the
    body's instance ([isig_body]) or there is none ([isig_nobody]), and
    D5-Sig's [sig_subst_body] and [sig_subst_rigid] elaborate it.
    Example: a definition of [ℕ] at [u], used at [3], unfolds to [ℕ]
    at [3] ([pdelta_nat]).

    Source: Written here, after LevelSigJudgments.v's [ientries_const]
    and [iconst].

    System: MLTTTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget.Signature Require Import Reduction.
From Loquat.MLTTTarget.Levels Require Import LevelExpr LevelTerms LevelConstRen LevelSig
  LevelSigJudgments LevelCtx.

(** The body of a definition's use, among the uses of its declaration. *)
Lemma ientries_body C A t κ us T ls : pclosed 0 t -> In ls us ->
  sig_body (ientries (PDef C A t) κ us ++ T) (index ls us) =
    Some (pinst (tup ls) (kren (Nat.add (length us)) κ) t).
Proof.
  intros Hc; induction us as [|ls0 us IH]; cbn; intros Hin; [easy |].
  destruct (list_eq_dec Nat.eq_dec ls ls0) as [<-|Hne]; cbn.
  - f_equal; rewrite (pinst_kren _ _ ↑ 0 t Hc) by lia.
    apply pinst_ext; [reflexivity |]; intros c ls'; apply kren_add_S.
  - destruct Hin as [->|Hin]; [contradiction |].
    rewrite (IH Hin); cbn; f_equal.
    rewrite (pinst_kren _ _ ↑ 0 t Hc) by lia.
    apply pinst_ext; [reflexivity |]; intros c ls'; apply kren_add_S.
Qed.

Lemma sig_body_app P T m : sig_body (P ++ T) (length P + m) =
  option_map (fun b => b⟨Nat.add (length P)⟩) (sig_body T m).
Proof.
  induction P as [|e P IH]; cbn.
  - destruct (sig_body T m); cbn; [now rewrite rinstId'_term | reflexivity].
  - destruct e; rewrite IH; destruct (sig_body T m); cbn; try reflexivity.
    all: f_equal; now asimpl.
Qed.

(** The body of a definition's use, in the signature of the uses. *)
Lemma isig_body Σ V c C A t ls : PWfSig Σ -> nth_error Σ c = Some (PDef C A t) ->
  In ls (nth c V nil) ->
  sig_body (isig Σ V) (upos V c ls) = Some (pinst (tup ls) (fun c' => kappa V (S c + c')) t).
Proof.
  induction Σ as [|e0 Σ IH] in V, c |- *; intros HΣ Hn Hin; [destruct c; discriminate |].
  destruct V as [|us V]; [destruct c; destruct Hin |]; cbn in Hin |- *.
  assert (Hc : pclosed 0 t) by (destruct (pwf_nth _ c _ HΣ Hn) as (Hc & _); cbn in Hc; tauto).
  destruct c as [|c]; cbn in Hn |- *.
  - injection Hn as ->; exact (ientries_body _ _ _ _ _ _ _ Hc Hin).
  - rewrite <- ientries_length with (e := e0) (κ := kappa V) at 1.
    rewrite sig_body_app, (IH V c (pwf_tail _ _ HΣ) Hn Hin); cbn; f_equal.
    rewrite (pinst_kren _ _ _ 0 t Hc) by lia.
    apply pinst_ext; [reflexivity |]; intros c' ls'; unfold kren, kappa; cbn.
    now rewrite ientries_length.
Qed.

(** A constant's unfolding, when it is a definition: its body at the
    constant's levels, its constants past it. *)
Definition pdelta (Σ : psig) (c : nat) (es : list lvl) : option pterm :=
  match nth_error Σ c with
  | Some (PDef _ _ t) => Some (pcren (Nat.add (S c)) (plsub (tupl es) t))
  | _ => None
  end.

(** A use of a definition, at levels its uses cover, has the instance of
    its unfolding. *)
Theorem pinst_pdelta Σ V s c es u : PWfSig Σ -> pdelta Σ c es = Some u ->
  In (map (leval s) es) (nth c V nil) ->
  pinst s (kel Σ V) (pConst c es) = pinst s (kel Σ V) u.
Proof.
  unfold pdelta; intros HΣ Hu Hin.
  destruct (nth_error Σ c) as [[C A|C A t]|] eqn:Hn; try discriminate; injection Hu as <-.
  assert (Hc : pclosed 0 t) by (destruct (pwf_nth _ c _ HΣ Hn) as (Hc & _); cbn in Hc; tauto).
  cbn [pinst]; unfold kel at 1, kappa; cbn.
  rewrite (sig_subst_body (isig_body Σ V c C A t _ HΣ Hn Hin)).
  rewrite pinst_pcren, pinst_plsub.
  rewrite (pinst_ksubst _ 0 t Hc _ _ (fun c' => kel Σ V (S c + c'))) by (intros; lia || reflexivity).
  apply pinst_ext; [intros n; symmetry; apply lcomp_tupl | reflexivity].
Qed.

(** An axiom's use has no body. *)
Lemma ientries_nobody C A κ us T ls : In ls us ->
  sig_body (ientries (PAx C A) κ us ++ T) (index ls us) = None.
Proof.
  induction us as [|ls0 us IH]; cbn; intros Hin; [easy |].
  destruct (list_eq_dec Nat.eq_dec ls ls0) as [<-|Hne]; cbn; [reflexivity |].
  destruct Hin as [->|Hin]; [contradiction |]; now rewrite (IH Hin).
Qed.

Lemma isig_nobody Σ V c C A ls : nth_error Σ c = Some (PAx C A) -> In ls (nth c V nil) ->
  sig_body (isig Σ V) (upos V c ls) = None.
Proof.
  induction Σ as [|e0 Σ IH] in V, c |- *; intros Hn Hin; [destruct c; discriminate |].
  destruct V as [|us V]; [destruct c; destruct Hin |]; cbn in Hin |- *.
  destruct c as [|c]; cbn in Hn |- *.
  - injection Hn as ->; exact (ientries_nobody _ _ _ _ _ _ Hin).
  - rewrite <- ientries_length with (e := e0) (κ := kappa V) at 1.
    now rewrite sig_body_app, (IH V c Hn Hin).
Qed.

(** A use of an axiom, at levels its uses cover, has a variable as its
    instance. *)
Theorem pinst_pax Σ V s c es C A : nth_error Σ c = Some (PAx C A) ->
  In (map (leval s) es) (nth c V nil) ->
  { w & pinst s (kel Σ V) (pConst c es) = tRel w }.
Proof.
  intros Hn Hin; cbn [pinst]; unfold kel, kappa; cbn.
  exact (sig_subst_rigid (isig_nobody Σ V c C A _ Hn Hin)).
Qed.

(** * Example *)

Example pdelta_nat :
  pdelta (cons (PDef nil (pSort (LSucc (LVar 0))) (pcNat (LVar 0))) nil) 0 (cons (LNum 3) nil)
  = Some (pcNat (LNum 3)).
Proof. vm_compute; reflexivity. Qed.
