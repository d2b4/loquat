(** Validity of abstraction in D2-W, of its congruence and of
    β-reduction.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Lambda.v at commit 9ca549d, up to betaValid;
    the rest is in MLTTSigmaId_WeakJ.Validity.Introductions.Eta.
    Upstream's equations consWkEq' and singleSubst_subst_eq are used as
    they are stated in MLTTSigmaId_WeakJ.Validity.Introductions.Poly
    (eq_subst_2) and LibLogRel.Syntax.SubstLemmas (singleSubstComm'),
    and its unused consWkEq and singleSubst_subst_eq' are left out.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, LibLogRel.NotationsLogRel,
    MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Properties,
    MLTTSigmaId_WeakJ.Validity.Validity, MLTTSigmaId_WeakJ.Validity.Induction,
    MLTTSigmaId_WeakJ.Validity.Irrelevance,
    MLTTSigmaId_WeakJ.Validity.IrrelevancePER,
    MLTTSigmaId_WeakJ.Validity.Properties, MLTTSigmaId_WeakJ.Validity.Escape,
    MLTTSigmaId_WeakJ.Validity.Introductions.Poly,
    MLTTSigmaId_WeakJ.Validity.Introductions.Pi,
    MLTTSigmaId_WeakJ.Validity.Introductions.Application,
    MLTTSigmaId_WeakJ.Validity.Introductions.Var,
    MLTTSigmaId_WeakJ.Validity.ValidityTactics.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ Require Import LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Validity Induction Irrelevance
  IrrelevancePER Properties Escape.
From Loquat.MLTTSigmaId_WeakJ.Validity.Introductions Require Import Poly Pi Application Var.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import ValidityTactics.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Lemma isLRFun_isWfFun `{GenericTypingProperties}
  {l Γ F F' G G' t} (RΠFG : [Γ ||-< l > tProd F G ≅ tProd F' G'])
  (Rt : isLRFun (normRedΠ RΠFG) t)
  : isWfFun Γ F G t.
Proof.
  assert (wfΓ: [|- Γ]) by (escape ; gen_typing).
  destruct Rt as [?? wtA convtyA eqt|]; cbn in *.
  2: now constructor.
  epose proof (instKripkeFamTm wfΓ eqt).
  escape; now constructor.
Qed.

Section LambdaValid.
Context `{GenericTypingProperties}.

  Lemma irrPiRedTm {l l1 l2 Γ A1 A2 B1 B2} {t} (ΠA1: [Γ ||-Π< l1 > A1 ≅ B1]) (ΠA2: [Γ ||-Π< l2 > A2 ≅ B2]) :
    [Γ ||-<l> A1 ≅ A2] -> PiRedTm ΠA1 t -> PiRedTm ΠA2 t.
  Proof.
    intros RA Rt; exists Rt.(PiRedTmEq.nf); destruct Rt;
    pose proof (invLREqL_whred (LRPi' ΠA1) RA) as (R&[? e1 e2]); subst; cbn in e1,e2;
    pose proof (whredty_det (whredtyR R) (whredtyL ΠA2)) as [= e3 e4].
    all: assert [Γ |- PiRedTy.outTy ΠA1 ≅ PiRedTy.outTy ΠA2 ]
    by (cbn; rewrite <-e1,<-e2,<-e3,<-e4; apply R.(ParamRedTy.eq)).
    all: assert [Γ |- PiRedTy.domL ΠA1 ≅ PiRedTy.domL ΠA2 ]
    by (cbn; rewrite <-e1,<-e3; apply R.(ParamRedTy.eqdom)).
    1: now eapply redtmwf_conv.
    destruct isfun as [???? app|]; constructor; tea.
    3: now eapply convneu_conv.
    1: etransitivity ; tea; cbn; now symmetry.
    intros; eapply irrLRCum; [|eapply app].
    rewrite <-e2,<-e4; eapply R.(PolyRed.posRed), lrefl, irrLRCum; tea.
    rewrite <-e3; symmetry; now eapply R.(PolyRed.shpRed).
    Unshelve.
    2: now eapply irrLRCum; tea; symmetry; rewrite <-e1,<-e3; eapply R.(PolyRed.shpRed).
    all: tea.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

Lemma lamPiRedTm
  {Γ Γ' F F' G G' l}
  {VΓ : [||-v Γ ≅ Γ']}
  {VF : [Γ ||-v<l> F ≅ F' | VΓ]}
  (VΓF := validSnoc VΓ VF)
  {VG : [Γ ,, F ||-v<l> G ≅ G' | VΓF]}
  {t t'} (Vtt' : [Γ ,, F ||-v<l> t ≅ t' : G | VΓF | VG])
  {Δ} {wfΔ : [|-Δ]} {σ σ'} (Vσσ' : [VΓ | Δ ||-v σ ≅ σ' : Γ | wfΔ])
  (R0 : [Δ ||-<l> (tProd F G)[σ] ≅ (tProd F' G')[σ']])
  (R := normRedΠ R0)
  : PiRedTm R (tLambda F t)[σ].
Proof.
  exists (tLambda F[σ] t[up_term_term σ]);
  instValid (liftSubst' VF  Vσσ'); instValid Vσσ'; escape.
  1: now eapply redtmwf_refl, (ty_lam (term := term) (Prod := tProd) (Lam := tLambda)).
  constructor; tea; [now eapply lrefl|].
  intros; rewrite 2!eq_subst_2.
  pose (Vaσ := consWkSubstEq VF (lrefl Vσσ') ρ h ha).
  eapply irrLREq.
  2: now unshelve eapply (validTmExt (lrefl Vtt')).
  cbn; now rewrite eq_subst_2.
Defined. (* data: a witness in Type; matches and projections on it reduce *)

Lemma lamPiRedTm'
  {Γ Γ' F F' G G' l}
  {VΓ : [||-v Γ ≅ Γ']}
  {VF : [Γ ||-v<l> F ≅ F' | VΓ]}
  (VΓF := validSnoc VΓ VF)
  {VG : [Γ ,, F ||-v<l> G ≅ G' | VΓF]}
  (VΠFG := PiValid VΓ VF VG)
  {t t'} (Vtt' : [Γ ,, F ||-v<l> t ≅ t' : G | VΓF | VG])
  {Δ} {wfΔ : [|-Δ]} {σ σ'} (Vσσ' : [VΓ | Δ ||-v σ ≅ σ' : Γ | wfΔ])
  (R0 : [Δ ||-<l> (tProd F G)[σ] ≅ (tProd F' G')[σ']])
  (R := normRedΠ R0)
  : PiRedTm R (tLambda F' t')[σ'].
Proof.
  eapply irrPiRedTm; [|eapply lamPiRedTm]; refold.
  + symmetry; rewrite <-2!subst_prod; now eapply validTyExt.
  + now eapply symValidTm.
  + now eapply symSubst.
  Unshelve. 1-3: irrValid.
  1: now symmetry.
  tea.
Defined. (* data: a witness in Type; matches and projections on it reduce *)

Lemma eq_subst_3 t a ρ σ : t[up_term_term σ][a .: ρ >> tRel] = t[up_term_term σ⟨ρ⟩][a..].
Proof.
  bsimpl ; now substify.
Qed.

Lemma eq_subst_4 t a σ : t[up_term_term σ][a..] = t[a .: σ].
Proof.
  bsimpl ; now substify.
Qed.

Lemma eq_upren t σ ρ : t[up_term_term σ]⟨upRen_term_term ρ⟩ = t[up_term_term σ⟨ρ⟩].
Proof. asimpl; unfold Ren1_subst; asimpl; substify; now asimpl. Qed.

Lemma eq_substren {Γ Δ} t σ (ρ : Γ ≤ Δ) : t[σ]⟨ρ⟩ = t[σ⟨ρ⟩].
Proof. now asimpl. Qed.

Context {Γ Γ' F F' G G' l}
  {VΓ : [||-v Γ ≅ Γ']}
  (VF : [Γ ||-v<l> F ≅ F' | VΓ])
  (VΓF := validSnoc VΓ VF)
  (VG : [Γ ,, F ||-v<l> G ≅ G' | VΓF])
  (VΠFG := PiValid VΓ VF VG).

Lemma lamCongValid {t t'} (Vtt' : [Γ ,, F ||-v<l> t ≅ t' : G | VΓF | VG]) :
  [Γ ||-v<l> tLambda F t ≅ tLambda F' t' : tProd F G | VΓ | VΠFG ].
Proof.
  constructor; intros.
  match goal with | [|- [LRAd.pack ?R | _ ||- ?t ≅ ?t' : _]] =>
    enough [_ ||-<_> t ≅ t' : _| LRPi' (normRedΠ R)] by now eapply irrLREq
  end; refold.
  exists (lamPiRedTm Vtt' Vσσ' _)  (lamPiRedTm' Vtt' Vσσ' _); cbn; refold.
  + pose proof (Vuσ := liftSubst' VF Vσσ').
    pose proof (Vuσ' := liftSubstSym' VF Vσσ').
    pose proof (symValidTm' Vtt'); pose proof (symValidTy' VG).
    instValid Vσσ'; instValid Vuσ'; instValid Vuσ; escape.
    eapply lambda_cong; tea; now symmetry.
  + cbn; intros.
    set (RF := PolyRed.shpRed _ _ _) in hab.
    pose proof (Vσρ := wkSubst VΓ wfΔ h ρ Vσσ').
    pose proof (symValidTm' Vtt').
    instValid Vσρ; instValid (liftSubst' VF Vσρ); instValid (liftSubstSym' VF Vσρ).
    instValid (consWkSubstEq VF Vσσ' ρ h hab).
    escape. eapply irrLREq.
    1: now rewrite eq_subst_3.
    eapply redSubstTmEq; cycle 1.
    * eapply redtm_beta; tea.
      now rewrite eq_upren, eq_substren.
    * eapply redtm_beta.
      1,3: rewrite eq_substren; tea.
      1: eapply ty_conv; tea; cbn; now rewrite eq_substren.
      now rewrite eq_upren, eq_substren.
      Unshelve. now rewrite 2!eq_subst_4.
    * now rewrite !eq_upren, !eq_subst_4.
  Qed.

Lemma lamValid {t t'} (Vtt' : [Γ ,, F ||-v<l> t ≅ t' : G | VΓF | VG]) :
  [Γ ||-v<l> tLambda F t : tProd F G | VΓ | VΠFG ].
Proof.
  now eapply lrefl, lamCongValid.
Qed.

Lemma betaValid {t t' a a'} (Vt : [Γ ,, F ||-v<l> t ≅ t' : G | VΓF | VG])
  (Va : [Γ ||-v<l> a ≅ a' : F | VΓ | VF]) :
  [Γ ||-v<l> tApp (tLambda F t) a ≅ t[a..] : G[a..] | VΓ | substS VG Va].
Proof.
  eapply redSubstValid.
  2: now eapply lrefl, substSTm.
  constructor; intros; cbn.
  rewrite 2!singleSubstComm'.
  instValid (lrefl Vσσ').
  instValid (liftSubst' VF (lrefl Vσσ')).
  escape; now eapply redtm_beta.
Qed.

End LambdaValid.
