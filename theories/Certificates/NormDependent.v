(** Certificates of the Norm cells of map section 6: for each of D1 to
    D5, D2-W, D5-Sig and D5-Lvl, the record [Normalizing] of
    [LibCert/Normalizing.v] over the [inhabited] of its system's
    declarative typing, built from its weak-head normalisation theorem
    ([_tm_norm] or [tm_norm]): a typed term reduces, by the system's
    untyped reduction, to a weak-head normal form. The relation and the
    normal forms are those of the record [normalising] of
    [LibLogRel/NormalisationDefinition.v], through [inhabited]. Deep
    normalisation is a predicate of a term, not a relation to a normal
    one, so it stays outside the certificate. D4's contexts are those
    after the axioms of univalence and resizing, as in its Dec
    certificate, and its theorem D3's there. D5-Sig's contexts are
    signatures, its reduction unfolds their definitions, and its normal
    forms are the weak-head normal forms whose head no definition
    unfolds. D5-Lvl's contexts are a signature, constraints, a local
    context and an assignment meeting the constraints; its reduction is
    its own weak-head reduction, and its normal forms the terms with no
    step of it, whose instances may still step at a lift or a defined
    constant (LevelNormalisation.v's header).

    Source: Written here (owner request of 2026-11-16, recorded in
    docs/process/decisions.md, item 5); each certificate restates its
    system's [Normalisation.v].

    System: Certificates. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibCert Require Import Normalizing.
From Loquat.MLTT.Syntax Require All.
From Loquat.MLTT Require DeclarativeTyping DeclarativeInstances.
From Loquat.MLTT.TypingProperties Require Normalisation.
From Loquat.MLTTSigmaId.Syntax Require All.
From Loquat.MLTTSigmaId Require DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTSigmaId.TypingProperties Require Normalisation.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require All.
From Loquat.MLTTSigmaId_WeakJ Require DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Normalisation.
From Loquat.MLTTUniverses.Syntax Require All.
From Loquat.MLTTUniverses Require DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTUniverses.TypingProperties Require Normalisation.
From Loquat.MLTTUnivalence Require Axioms.
From Loquat.MLTTTarget.Syntax Require All.
From Loquat.MLTTTarget Require DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Normalisation.
From Loquat.MLTTTarget.Signature Require Judgments Reduction Normalisation.
From Loquat.MLTTTarget.Levels Require LevelExpr LevelTerms LevelSig LevelCtxJudgments LevelReduction
  LevelNormalisation.

(** * D1 *)

Module D1.
Import Loquat.MLTT.Syntax.All Loquat.MLTT.DeclarativeTyping
  Loquat.MLTT.DeclarativeInstances.
Import DeclarativeTypingData.

(** A typed term reduces to a weak-head normal form. *)
Definition normalizing :
  Normalizing (fun Γ t A => inhabited ([Γ |-[de] t : A]))
    (fun _ t n _ => inhabited (RedClosureAlg t n)) (fun _ _ n => inhabited (whnf n)).
Proof.
  constructor; intros Γ t A [H].
  destruct (Loquat.MLTT.TypingProperties.Normalisation._tm_norm H) as [n Hr Hw].
  exists n; split; constructor; assumption.
Qed.

End D1.

(** * D2 *)

Module D2.
Import Loquat.MLTTSigmaId.Syntax.All Loquat.MLTTSigmaId.DeclarativeTyping
  Loquat.MLTTSigmaId.DeclarativeInstances.
Import DeclarativeTypingData.

(** A typed term reduces to a weak-head normal form. *)
Definition normalizing :
  Normalizing (fun Γ t A => inhabited ([Γ |-[de] t : A]))
    (fun _ t n _ => inhabited (RedClosureAlg t n)) (fun _ _ n => inhabited (whnf n)).
Proof.
  constructor; intros Γ t A [H].
  destruct (Loquat.MLTTSigmaId.TypingProperties.Normalisation._tm_norm H) as [n Hr Hw].
  exists n; split; constructor; assumption.
Qed.

End D2.

(** * D2-W *)

Module D2W.
Import Loquat.MLTTSigmaId_WeakJ.Syntax.All Loquat.MLTTSigmaId_WeakJ.DeclarativeTyping
  Loquat.MLTTSigmaId_WeakJ.DeclarativeInstances.
Import DeclarativeTypingData.

(** A typed term reduces to a weak-head normal form. *)
Definition normalizing :
  Normalizing (fun Γ t A => inhabited ([Γ |-[de] t : A]))
    (fun _ t n _ => inhabited (RedClosureAlg t n)) (fun _ _ n => inhabited (whnf n)).
Proof.
  constructor; intros Γ t A [H].
  destruct (Loquat.MLTTSigmaId_WeakJ.TypingProperties.Normalisation._tm_norm H) as [n Hr Hw].
  exists n; split; constructor; assumption.
Qed.

End D2W.

(** * D3 *)

Module D3.
Import Loquat.MLTTUniverses.Syntax.All Loquat.MLTTUniverses.DeclarativeTyping
  Loquat.MLTTUniverses.DeclarativeInstances.
Import DeclarativeTypingData.

(** A typed term reduces to a weak-head normal form. *)
Definition normalizing :
  Normalizing (fun Γ t A => inhabited ([Γ |-[de] t : A]))
    (fun _ t n _ => inhabited (RedClosureAlg t n)) (fun _ _ n => inhabited (whnf n)).
Proof.
  constructor; intros Γ t A [H].
  destruct (Loquat.MLTTUniverses.TypingProperties.Normalisation.tm_norm H) as [[n Hr Hw]].
  exists n; split; constructor; assumption.
Qed.

End D3.

(** * D4 *)

(** A context of D4 is the number of its resizing axioms and the local
    part after the axioms. *)
Module D4.
Import Loquat.MLTTUniverses.Syntax.All Loquat.MLTTUniverses.DeclarativeTyping
  Loquat.MLTTUniverses.DeclarativeInstances Loquat.MLTTUnivalence.Axioms.
Import DeclarativeTypingData.

(** A typed term reduces to a weak-head normal form. *)
Definition normalizing :
  Normalizing (fun '(k, Γ) t A => inhabited ([axioms k ,,, Γ |-[de] t : A]))
    (fun _ t n _ => inhabited (RedClosureAlg t n)) (fun _ _ n => inhabited (whnf n)).
Proof.
  constructor; intros [k Γ] t A [H].
  destruct (Loquat.MLTTUniverses.TypingProperties.Normalisation.tm_norm H) as [[n Hr Hw]].
  exists n; split; constructor; assumption.
Qed.

End D4.

(** * D5 *)

Module D5.
Import Loquat.MLTTTarget.Syntax.All Loquat.MLTTTarget.DeclarativeTyping
  Loquat.MLTTTarget.DeclarativeInstances.
Import DeclarativeTypingData.

(** A typed term reduces to a weak-head normal form. *)
Definition normalizing :
  Normalizing (fun Γ t A => inhabited ([Γ |-[de] t : A]))
    (fun _ t n _ => inhabited (RedClosureAlg t n)) (fun _ _ n => inhabited (whnf n)).
Proof.
  constructor; intros Γ t A [H].
  destruct (Loquat.MLTTTarget.TypingProperties.Normalisation.tm_norm H) as [[n Hr Hw]].
  exists n; split; constructor; assumption.
Qed.

End D5.

(** * D5-Sig *)

(** The judgments over a signature of D5, the signature in the place of
    a context. *)
Module D5Sig.
Import Loquat.MLTTTarget.Syntax.All Loquat.MLTTTarget.Signature.Judgments
  Loquat.MLTTTarget.Signature.Reduction Loquat.MLTTTarget.Signature.Normalisation.

(** A typed term reduces, unfolding the signature's definitions, to a
    weak-head normal form whose head no definition unfolds. *)
Definition normalizing :
  Normalizing (fun Σ t A => inhabited (SigTyping Σ t A))
    (fun Σ t n _ => inhabited (SigRedStar Σ t n)) (fun Σ _ n => inhabited (sig_whnf Σ n)).
Proof.
  constructor; intros Σ t A [H].
  destruct (sig_tm_norm H) as [[n [Hr Hw]]].
  exists n; split; constructor; assumption.
Qed.

End D5Sig.

(** * D5-Lvl *)

(** The judgments with a local context of D5-Lvl, at an assignment
    meeting their constraints: the signature, the constraints, the local
    context and the assignment in the place of a context. *)
Module D5Lvl.
Import Loquat.MLTTTarget.Levels.LevelExpr Loquat.MLTTTarget.Levels.LevelTerms Loquat.MLTTTarget.Levels.LevelSig
  Loquat.MLTTTarget.Levels.LevelCtxJudgments Loquat.MLTTTarget.Levels.LevelReduction
  Loquat.MLTTTarget.Levels.LevelNormalisation.

Definition lctx : Type := psig * list cstr * list pterm * (nat -> nat).

(** A typed term reduces, by D5-Lvl's weak-head reduction, to a term
    with no step of it. *)
Definition normalizing :
  Normalizing (fun (G : lctx) t A => let '(Σ, C, Γ, s) := G in inhabited (PTyping Σ C Γ t A) /\ csat s C)
    (fun _ t n _ => inhabited (PRedStar t n)) (fun _ _ n => forall w, PRed n w -> False).
Proof.
  constructor; intros [[[Σ C] Γ] s] t A [[H] Hs].
  destruct (ptm_norm Σ C Γ t A H s Hs) as [[n [Hr Hw]]].
  exists n; split; [exact Hw | constructor; exact Hr].
Qed.

End D5Lvl.
