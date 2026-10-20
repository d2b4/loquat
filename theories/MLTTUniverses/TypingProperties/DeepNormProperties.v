(** Properties of deep normalisation for D3: deep normal forms are
    weak-head normal, and the inferred type of a deep neutral is unique;
    then each of these for one judgment at a time.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/NormalisationDefinition.v at commit
    9ca549d, its lemmas dnf_whnf and dnf_det, as adapted for D2 in
    MLTTSigmaId.TypingProperties.DeepNormProperties, with the cases of
    codes, decodings and lifts. Upstream's dnf_ren is left out: D3's
    checker does not use it.

    System: MLTTUniverses. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTUniverses.Syntax.All,
    MLTTUniverses.TypingProperties.DeepNormDefinition.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses.TypingProperties Require Import DeepNormDefinition.

Lemma dnf_whnf :
  DeepNormInductionConcl
  (fun (Γ : context) (A t : term) => True)
  (fun (Γ : context) (A t : term) => isType A × whnf t)
  (fun (Γ : context) (A t : term) => whne t)
  (fun (Γ : context) (A t : term) => whnf A × whne t)
  (fun (Γ : context) (A : term) => True)
  (fun (Γ : context) (A : term) => isType A).
Proof.
  apply DeepNormInduction.
  all: intros ; prod_splitter ; prod_hyp_splitter ;
    try solve [eauto using isPosType_isType, isFun_whnf, isPair_whnf | econstructor ; eauto].
Qed.

Lemma dnf_det :
  DeepNormInductionConcl
    (fun (Γ : context) (A t : term) => True)
    (fun (Γ : context) (A t : term) => True)
    (fun (Γ : context) (A t : term) => forall T, dneu Γ T t -> T = A)
    (fun (Γ : context) (A t : term) => forall T, dneu_red Γ T t -> T = A)
    (fun (Γ : context) (A : term) => True)
    (fun (Γ : context) (A : term) => True).
Proof.
  apply DeepNormInduction.
  all: try easy.
  all: intros until T ; intros HT.
  all: inversion HT ; subst ; eauto using in_ctx_inj.
  all: match goal with | H : forall _ : _, _ -> _ = _, H' : _ |- _ => apply H in H' end.
  all: try congruence.
  all: subst ; now eapply whred_det.
Qed.

(** ** Projections of the properties of deep normal forms *)

Lemma dnf_tm_whnf {Γ A t} : dnf_tm Γ A t -> isType A × whnf t.
Proof. intros h; now eapply dnf_whnf in h. Qed.

Lemma dneu_whne {Γ A t} : dneu Γ A t -> whne t.
Proof. intros h; now eapply dnf_whnf in h. Qed.

Lemma dneu_red_whnf {Γ A t} : dneu_red Γ A t -> whnf A × whne t.
Proof. intros h; now eapply dnf_whnf in h. Qed.

Lemma dnf_ty_isType {Γ A} : dnf_ty Γ A -> isType A.
Proof. intros h; now eapply dnf_whnf in h. Qed.

Lemma dneu_uniq {Γ A A' t} : dneu Γ A t -> dneu Γ A' t -> A' = A.
Proof. intros h h'; now eapply dnf_det in h'. Qed.

Lemma dneu_red_uniq {Γ A A' t} : dneu_red Γ A t -> dneu_red Γ A' t -> A' = A.
Proof. intros h h'; now eapply dnf_det in h'. Qed.
