(** Certificates of the Dec cells of map section 6: for each of D1 to
    D5, D2-W and D5-Sig, a bundle of one [Decider] for each declarative
    judgment, built from its decision procedures. D1, D2 and D2-W
    decide their judgments, D3, D4, D5 and D5-Sig their [inhabited]; each
    procedure for typing presupposes a well-formed context and type,
    and each for conversion takes the derivations of its two sides
    (LibCert's [TypeDeciders.v]). D4's judgments are D3's in D4's
    contexts, those after the axioms of univalence and resizing, and
    its deciders are D3's procedures there. D5-Sig's judgments are D5's
    of a signature's elaboration, the signature in the place of a
    context, and its deciders D5's procedures there.

    Source: Written here (owner request of 2026-10-22, recorded in
    docs/process/backlog.md); each bundle restates its system's
    [Decidability.v] and [ConvDecisionClosed.v].

    System: Certificates. Layer: algorithms.

    License: MIT. *)

From Loquat.LibCert Require Import TypeDeciders.
From Loquat.MLTT.Syntax Require All.
From Loquat.MLTT Require DeclarativeTyping DeclarativeInstances.
From Loquat.MLTT.Checker Require Decidability ConvDecisionClosed.
From Loquat.MLTTSigmaId.Syntax Require All.
From Loquat.MLTTSigmaId Require DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTSigmaId.Checker Require Decidability ConvDecisionClosed.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require All.
From Loquat.MLTTSigmaId_WeakJ Require DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTSigmaId_WeakJ.Checker Require Decidability ConvDecisionClosed.
From Loquat.MLTTUniverses.Syntax Require All.
From Loquat.MLTTUniverses Require DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTUniverses.Checker Require Decidability ConvDecisionClosed.
From Loquat.MLTTUnivalence Require Axioms.
From Loquat.MLTTTarget.Syntax Require All.
From Loquat.MLTTTarget Require DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTTarget.Checker Require Decidability ConvDecisionClosed.
From Loquat.MLTTTarget.Signature Require Judgments Decidability.

(** * D1 *)

Module D1.
Import Loquat.MLTT.Syntax.All Loquat.MLTT.DeclarativeTyping
  Loquat.MLTT.DeclarativeInstances.
Import DeclarativeTypingData.

Definition deciders :
  TypeDeciders (fun G => [|-[de] G]) (fun G A => [G |-[de] A]) (fun G t A => [G |-[de] t : A])
    (fun G A B => [G |-[de] A ≅ B]) (fun G A t u => [G |-[de] t ≅ u : A]) :=
  build_deciders _ _ _ _ _ (fun _ => inh_self _) (fun _ _ => inh_self _)
    (fun _ _ _ => inh_self _) (fun _ _ _ => inh_self _) (fun _ _ _ _ => inh_self _)
    Loquat.MLTT.Checker.Decidability.wf_ctx_dec Loquat.MLTT.Checker.Decidability.wf_ty_dec
    Loquat.MLTT.Checker.Decidability.typing_dec
    Loquat.MLTT.Checker.ConvDecisionClosed.conv_ty_dec_closed
    Loquat.MLTT.Checker.ConvDecisionClosed.conv_tm_dec_closed.

End D1.


(** * D2 *)

Module D2.
Import Loquat.MLTTSigmaId.Syntax.All Loquat.MLTTSigmaId.DeclarativeTyping
  Loquat.MLTTSigmaId.DeclarativeInstances.
Import DeclarativeTypingData.

Definition deciders :
  TypeDeciders (fun G => [|-[de] G]) (fun G A => [G |-[de] A]) (fun G t A => [G |-[de] t : A])
    (fun G A B => [G |-[de] A ≅ B]) (fun G A t u => [G |-[de] t ≅ u : A]) :=
  build_deciders _ _ _ _ _ (fun _ => inh_self _) (fun _ _ => inh_self _)
    (fun _ _ _ => inh_self _) (fun _ _ _ => inh_self _) (fun _ _ _ _ => inh_self _)
    Loquat.MLTTSigmaId.Checker.Decidability.wf_ctx_dec Loquat.MLTTSigmaId.Checker.Decidability.wf_ty_dec
    Loquat.MLTTSigmaId.Checker.Decidability.typing_dec
    Loquat.MLTTSigmaId.Checker.ConvDecisionClosed.conv_ty_dec_closed
    Loquat.MLTTSigmaId.Checker.ConvDecisionClosed.conv_tm_dec_closed.

End D2.

(** * D2-W *)

Module D2W.
Import Loquat.MLTTSigmaId_WeakJ.Syntax.All Loquat.MLTTSigmaId_WeakJ.DeclarativeTyping
  Loquat.MLTTSigmaId_WeakJ.DeclarativeInstances.
Import DeclarativeTypingData.

Definition deciders :
  TypeDeciders (fun G => [|-[de] G]) (fun G A => [G |-[de] A]) (fun G t A => [G |-[de] t : A])
    (fun G A B => [G |-[de] A ≅ B]) (fun G A t u => [G |-[de] t ≅ u : A]) :=
  build_deciders _ _ _ _ _ (fun _ => inh_self _) (fun _ _ => inh_self _)
    (fun _ _ _ => inh_self _) (fun _ _ _ => inh_self _) (fun _ _ _ _ => inh_self _)
    Loquat.MLTTSigmaId_WeakJ.Checker.Decidability.wf_ctx_dec Loquat.MLTTSigmaId_WeakJ.Checker.Decidability.wf_ty_dec
    Loquat.MLTTSigmaId_WeakJ.Checker.Decidability.typing_dec
    Loquat.MLTTSigmaId_WeakJ.Checker.ConvDecisionClosed.conv_ty_dec_closed
    Loquat.MLTTSigmaId_WeakJ.Checker.ConvDecisionClosed.conv_tm_dec_closed.

End D2W.

(** * D3 *)

Module D3.
Import Loquat.MLTTUniverses.Syntax.All Loquat.MLTTUniverses.DeclarativeTyping
  Loquat.MLTTUniverses.DeclarativeInstances.
Import DeclarativeTypingData.

Definition deciders :
  TypeDeciders (fun G => [|-[de] G]) (fun G A => [G |-[de] A]) (fun G t A => [G |-[de] t : A])
    (fun G A B => [G |-[de] A ≅ B]) (fun G A t u => [G |-[de] t ≅ u : A]) :=
  build_deciders (fun G => inhabited ([|-[de] G])) (fun G A => inhabited ([G |-[de] A]))
    (fun G t A => inhabited ([G |-[de] t : A])) (fun G A B => inhabited ([G |-[de] A ≅ B]))
    (fun G A t u => inhabited ([G |-[de] t ≅ u : A]))
    (fun _ => inh_inh _) (fun _ _ => inh_inh _)
    (fun _ _ _ => inh_inh _) (fun _ _ _ => inh_inh _) (fun _ _ _ _ => inh_inh _)
    Loquat.MLTTUniverses.Checker.Decidability.wf_ctx_dec Loquat.MLTTUniverses.Checker.Decidability.wf_ty_dec
    Loquat.MLTTUniverses.Checker.Decidability.typing_dec
    Loquat.MLTTUniverses.Checker.ConvDecisionClosed.conv_ty_dec
    Loquat.MLTTUniverses.Checker.ConvDecisionClosed.conv_tm_dec.

End D3.

(** * D4 *)

(** A context of D4 is the number of its resizing axioms and the local
    part after the axioms. *)
Module D4.
Import Loquat.MLTTUniverses.Syntax.All Loquat.MLTTUniverses.DeclarativeTyping
  Loquat.MLTTUniverses.DeclarativeInstances Loquat.MLTTUnivalence.Axioms.
Import DeclarativeTypingData.

Definition deciders :
  TypeDeciders (fun '(n, G) => [|-[de] axioms n ,,, G])
    (fun '(n, G) A => [axioms n ,,, G |-[de] A])
    (fun '(n, G) t A => [axioms n ,,, G |-[de] t : A])
    (fun '(n, G) A B => [axioms n ,,, G |-[de] A ≅ B])
    (fun '(n, G) A t u => [axioms n ,,, G |-[de] t ≅ u : A]) :=
  build_deciders (fun '(n, G) => inhabited ([|-[de] axioms n ,,, G]))
    (fun '(n, G) A => inhabited ([axioms n ,,, G |-[de] A]))
    (fun '(n, G) t A => inhabited ([axioms n ,,, G |-[de] t : A]))
    (fun '(n, G) A B => inhabited ([axioms n ,,, G |-[de] A ≅ B]))
    (fun '(n, G) A t u => inhabited ([axioms n ,,, G |-[de] t ≅ u : A]))
    (fun '(_, _) => inh_inh _) (fun '(_, _) _ => inh_inh _)
    (fun '(_, _) _ _ => inh_inh _) (fun '(_, _) _ _ => inh_inh _)
    (fun '(_, _) _ _ _ => inh_inh _)
    (fun '(n, G) => Loquat.MLTTUniverses.Checker.Decidability.wf_ctx_dec (axioms n ,,, G))
    (fun '(n, G) => Loquat.MLTTUniverses.Checker.Decidability.wf_ty_dec (axioms n ,,, G))
    (fun '(n, G) => Loquat.MLTTUniverses.Checker.Decidability.typing_dec (axioms n ,,, G))
    (fun '(n, G) => Loquat.MLTTUniverses.Checker.ConvDecisionClosed.conv_ty_dec
       (axioms n ,,, G))
    (fun '(n, G) => Loquat.MLTTUniverses.Checker.ConvDecisionClosed.conv_tm_dec
       (axioms n ,,, G)).

End D4.

(** * D5 *)

Module D5.
Import Loquat.MLTTTarget.Syntax.All Loquat.MLTTTarget.DeclarativeTyping
  Loquat.MLTTTarget.DeclarativeInstances.
Import DeclarativeTypingData.

Definition deciders :
  TypeDeciders (fun G => [|-[de] G]) (fun G A => [G |-[de] A]) (fun G t A => [G |-[de] t : A])
    (fun G A B => [G |-[de] A ≅ B]) (fun G A t u => [G |-[de] t ≅ u : A]) :=
  build_deciders (fun G => inhabited ([|-[de] G])) (fun G A => inhabited ([G |-[de] A]))
    (fun G t A => inhabited ([G |-[de] t : A])) (fun G A B => inhabited ([G |-[de] A ≅ B]))
    (fun G A t u => inhabited ([G |-[de] t ≅ u : A]))
    (fun _ => inh_inh _) (fun _ _ => inh_inh _)
    (fun _ _ _ => inh_inh _) (fun _ _ _ => inh_inh _) (fun _ _ _ _ => inh_inh _)
    Loquat.MLTTTarget.Checker.Decidability.wf_ctx_dec Loquat.MLTTTarget.Checker.Decidability.wf_ty_dec
    Loquat.MLTTTarget.Checker.Decidability.typing_dec
    Loquat.MLTTTarget.Checker.ConvDecisionClosed.conv_ty_dec
    Loquat.MLTTTarget.Checker.ConvDecisionClosed.conv_tm_dec.

End D5.

(** * D5-Sig *)

(** The judgments over a signature of D5, the signature in the place of
    a context. *)
Module D5Sig.
Import Loquat.MLTTTarget.Syntax.All Loquat.MLTTTarget.Signature.Judgments.

Definition deciders :
  TypeDeciders WfSig SigWfType SigTyping SigConvType (fun Σ A t u => SigConvTerm Σ t u A) :=
  build_deciders (fun Σ => inhabited (WfSig Σ)) (fun Σ A => inhabited (SigWfType Σ A))
    (fun Σ t A => inhabited (SigTyping Σ t A)) (fun Σ A B => inhabited (SigConvType Σ A B))
    (fun Σ A t u => inhabited (SigConvTerm Σ t u A))
    (fun _ => inh_inh _) (fun _ _ => inh_inh _)
    (fun _ _ _ => inh_inh _) (fun _ _ _ => inh_inh _) (fun _ _ _ _ => inh_inh _)
    Loquat.MLTTTarget.Signature.Decidability.sig_wf_dec
    Loquat.MLTTTarget.Signature.Decidability.sig_wf_ty_dec
    Loquat.MLTTTarget.Signature.Decidability.sig_typing_dec
    Loquat.MLTTTarget.Signature.Decidability.sig_conv_ty_dec
    Loquat.MLTTTarget.Signature.Decidability.sig_conv_tm_dec.

End D5Sig.
