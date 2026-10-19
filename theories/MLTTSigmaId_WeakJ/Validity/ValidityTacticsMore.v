(** Examples of the validity tactic of D2-W, and an Ltac2
    tactic that moves the let-ins of a hypothesis's type into the
    context.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/ValidityTactics.v at commit 9ca549d, from its
    module Examples to the end.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, LibLogRel.PackedPER,
    LibLogRel.PERTacticsUF, LibLogRel.PERTactics,
    MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Properties,
    MLTTSigmaId_WeakJ.Validity.Validity, .Induction, .Irrelevance,
    .IrrelevancePER, .Properties, .Escape, .ValidityTactics, Stdlib, Ltac2
    (shipped with rocq-core).

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Ltac2 Require Import Ltac2 Printf.
From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils PackedPER PERTacticsUF PERTactics.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Validity Induction Irrelevance IrrelevancePER
  Properties Escape.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import ValidityTactics.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Module Examples.
Section Examples.
Context `{GenericTypingProperties}.

Context {Γ0 Γ1 Γ2} (VΓ01 : [||-v Γ0 ≅ Γ1]) (VΓ02 : [||-v Γ0 ≅ Γ2]).

Lemma VΓ12 : [||-v Γ1 ≅ Γ2].
Proof.
  irrValid ().
Qed.

Context {l A B C D} (VAB : [_ ||-v<l> A ≅ B | VΓ01]) (VDC : [_ ||-v<l> C ≅ D | VΓ12]).

Lemma VBB2 (VΓ22 := urefl VΓ02) : [_ ||-v<l> B |VΓ22].
Proof.
  irrValid ().
Qed.

Lemma VAD10 (VΓ10 := symmetry VΓ01) (VCB : [_ ||-v<l> C ≅ B | VΓ12]) :
  [_ ||-v<l> A ≅ D | VΓ10].
Proof.
  irrValid ().
Qed.

Context {t u v} (Vtu : [_ ||-v<l> t ≅ u : _ | _ | VAB]) (Vvu : [_ ||-v<l> v ≅ u : _ | _ | VBB2]).

Lemma Vtt :  [_ ||-v<l> t ≅ t : _ | _ | VAB].
Proof.
  irrValid ().
Qed.

Lemma Vvt (VCB : [_ ||-v<l> C ≅ B | VΓ12]) : [_ ||-v<l> v ≅ t : _ | _ | VAD10 VCB].
Proof.
  irrValid ().
Qed.

End Examples.
End Examples.


(** Hoisting the let-in in the type of an hypothesis to the global context *)
(* Nothing to do with the rest of the file,
   to be moved to another place using Ltac2 when reasonable *)
Module HoistLetIn.

  Ltac2 rec hoist_let_in_aux cl t :=
    (* printf "Analysing %t" t ; *)
    lazy_match! t with
    | let x := ?b in @?t' x =>
      (* printf "Match: %t/ continuation %t" b t'; *)
      let h := Fresh.in_goal @hli in
      Std.set true (fun _ =>  Some h, b) cl ;
      let x := Control.hyp h in
      let k := Std.eval_cbn RedFlags.beta constr:($t' $x) in
      hoist_let_in_aux cl k
    | _ => ()
    end.

  Ltac2 hoist_let_in h :=
    hoist_let_in_aux {
      Std.on_hyps := Some [h, Std.AllOccurrences, Std.InHypTypeOnly] ;
      Std.on_concl := Std.NoOccurrences }
      (Constr.type (Control.hyp h)).

  (* Ltac hoist_let_in := ltac2:(h |- hoist_let_in (Option.get (Ltac1.to_ident h))). *)

End HoistLetIn.
