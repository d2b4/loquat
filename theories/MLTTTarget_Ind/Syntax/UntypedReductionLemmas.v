(** Untyped reduction of D5-Ind is stable under renaming and under
    strengthening by a weakening, and is a congruence for the
    eliminators, a family's included. The ι-step's reduct commutes with
    a renaming ([iota_eta_ren]), by the step's premises: the
    constructor scoped over its family's parameters, as many parameters
    as the family declares, a branch for the constructor and as many
    arguments as it takes.

    Source: Adapted from D5's file
    MLTTTarget/Syntax/UntypedReductionLemmas.v, itself adapted from
    LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet,
    Martin-Löf à la Coq, CPP 2024) at commit 9ca549d, as D5's file's
    header and ledger row record. The family's cases ([iota_eta_ren],
    the ι-step's cases of [oredalg_wk] and [oredalg_str], and
    [redalg_elim]) are written here, by Families/IotaEtaSubst.v.

    System: MLTTTarget_Ind. Layer: syntactic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import List.
From Loquat.LibLogRel Require Import Utils Tactics.
From Loquat.MLTTTarget_Ind Require Import Notations.
From Loquat.MLTTTarget_Ind.AutoSubst Require Import Extra AstLaws FamilyInstances.
From Loquat.MLTTTarget_Ind.Syntax Require Import NormalFormsCanonical Weakening UntypedReduction.
From Loquat.MLTTTarget.Families Require Import Schema SchemaLaws IotaEta IotaEtaSubst.

(** *** The ι-reduct under a renaming *)

Lemma iota_eta_ren (ρ : nat -> nat) d (D : decl term) ps P bs k c xs :
  length ps = length (d_pars D) -> ctor_scoped (length (d_pars D)) c ->
  k < length bs -> length (c_args c) + length (c_recs c) <= length xs ->
  (iota_eta (Lam := tLambda) (App := tApp) d ps P bs k c xs)⟨ρ⟩ =
  iota_eta (Lam := tLambda) (App := tApp) d (map (ren_term ρ) ps) P⟨ρ⟩ (map (ren_term ρ) bs) k c (map (ren_term ρ) xs).
Proof.
  intros Hps Hc Hk Hxs.
  assert (R : forall ts, map (ren_term ρ) ts = map (subst_term (funcomp tRel ρ)) ts)
    by (intros ts; apply map_ext; intros t; apply rinstInst'_term).
  change (ren1 ρ ?t) with (ren_term ρ t). rewrite !R, rinstInst'_term, rinstInst'_term.
  exact (iota_eta_subst (Rel := tRel) (Prod := tProd) (PLaws := PiLaws_term) d D ps P bs k c xs (funcomp tRel ρ) Hps Hc Hk Hxs).
Qed.

Section Reduction.
Context {Σ : Signature}.

(** *** Stability by weakening *)

Lemma oredalg_wk (ρ : nat -> nat) (t u : term) :
[t ⤳ u] ->
[t⟨ρ⟩ ⤳ u⟨ρ⟩].
Proof.
  intros Hred.
  induction Hred in ρ |- *.
  (* The ι-step: its reduct renamed by iota_eta_ren. *)
  all: try match goal with H : ctor_scoped _ _ |- _ =>
    erewrite iota_eta_ren; [eapply elimCon | eassumption ..];
      [eassumption | eassumption | assumption | rewrite length_map; assumption ..] end.
  all: cbn; asimpl.
  all: try solve [first [now econstructor | econstructor; now eapply whne_ren]].
  (* β and the computation rules of sums substitute into a body. *)
  all: match goal with |- [ _ ⤳ subst_term _ ?t ] =>
    let t' := fresh "t'" in
    evar (t' : term);
    replace (subst_term _ t) with t';
    subst t'; [econstructor|now asimpl]
  end.
Qed.

Lemma oredalg_str (Γ Δ : context) (ρ : Δ ≤ Γ) (t u : term) :
  [t⟨ρ⟩ ⤳ u] ->
  ∑ u', u = u'⟨ρ⟩ × [t ⤳ u'].
Proof.
  intros Hred.
  remember t⟨ρ⟩ as t' eqn:eqt in *.
  induction Hred in t, eqt |- *.
  all: repeat match goal with
    | eq : _ = ?t⟨_⟩ |- _ =>
        destruct t ; cbn in * ; try solve [congruence] ;
        inversion eq ; subst ; clear eq
  end.
  all: try (edestruct IHHred as [? [->]]; [reflexivity|..]).
  (* The ι-step: the reduct before the renaming, by iota_eta_ren. *)
  all: try match goal with H : ctor_scoped _ _ |- _ =>
    rewrite ?length_map in *; eexists; split; cycle -1;
      [eapply elimCon; eassumption | symmetry; eapply iota_eta_ren; eassumption] end.
  all: eexists ; split ; cycle -1 ;
    [first [now econstructor | econstructor; now eapply whne_ren] | now bsimpl].
Qed.

Lemma credalg_wk (ρ : nat -> nat) (t u : term) :
[t ⤳* u] ->
[t⟨ρ⟩ ⤳* u⟨ρ⟩].
Proof.
  induction 1 ; econstructor ; eauto using oredalg_wk.
Qed.

Lemma credalg_str (Γ Δ : context) (ρ : Δ ≤ Γ) (t u : term) :
  [t⟨ρ⟩ ⤳* u] ->
  ∑ u', u = u'⟨ρ⟩ × [t ⤳* u'].
Proof.
  intros Hred.
  remember t⟨ρ⟩ as t' eqn:eqt in *.
  induction Hred in t, eqt |- *.
  - eexists ; split ; tea.
    now constructor.
  - subst.
    eapply oredalg_str in o as [? [-> ]].
    edestruct IHHred as [? [->]]; [reflexivity|..].
    eexists ; split ; [reflexivity|..].
    now econstructor.
Qed.

(** Derived rules *)

Lemma redalg_app {t t' u} : [t ⤳* t'] -> [tApp t u ⤳* tApp t' u].
Proof.
induction 1.
+ reflexivity.
+ econstructor; [|eassumption].
  now econstructor.
Qed.

Lemma redalg_natElim {P hs hz t t'} : [t ⤳* t'] -> [tNatElim P hs hz t ⤳* tNatElim P hs hz t'].
Proof.
induction 1.
+ reflexivity.
+ econstructor; [|eassumption].
  now econstructor.
Qed.

Lemma redalg_natEmpty {P t t'} : [t ⤳* t'] -> [tEmptyElim P t ⤳* tEmptyElim P t'].
Proof.
induction 1.
+ reflexivity.
+ econstructor; [|eassumption].
  now econstructor.
Qed.

Lemma redalg_fst {t t'} : [t ⤳* t'] -> [tFst t ⤳* tFst t'].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_snd {t t'} : [t ⤳* t'] -> [tSnd t ⤳* tSnd t'].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_idElim {A x P hr y t t'} : [t ⤳* t'] -> [tIdElim A x P hr y t ⤳* tIdElim A x P hr y t'].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_boolElim {P ht hf t t'} : [t ⤳* t'] -> [tBoolElim P ht hf t ⤳* tBoolElim P ht hf t'].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_sumElim {A B P hl hr t t'} : [t ⤳* t'] -> [tSumElim A B P hl hr t ⤳* tSumElim A B P hl hr t'].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_el {a a'} : [a ⤳* a'] -> [tEl a ⤳* tEl a'].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_lift {a a'} : [a ⤳* a'] -> [cLift a ⤳* cLift a'].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

(** A family's eliminator, at its scrutinee. *)
Lemma redalg_elim {d ps P bs is t t'} : [t ⤳* t'] -> [tElim d ps P bs is t ⤳* tElim d ps P bs is t'].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_one_step {t t'} : [t ⤳ t'] -> [t ⤳* t'].
Proof. intros; econstructor;[tea|reflexivity]. Qed.

End Reduction.
