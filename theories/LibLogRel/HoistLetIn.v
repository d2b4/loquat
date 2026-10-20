(** An Ltac2 tactic that moves the let-ins of a hypothesis's type into
    the context, as local definitions: [HoistLetIn.hoist_let_in @h]
    turns h : let x := b in T x into hli : b's definition and
    h : T hli. It mentions no terms of any system.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/ValidityTactics.v at commit 9ca549d, module
    HoistLetIn. Moved here from the three copies of
    Validity/ValidityTacticsMore.v in MLTT, MLTTSigmaId and
    MLTTSigmaId_WeakJ, without its commented-out debugging lines; a file that uses it requires this module without
    importing it, so that Ltac2 does not become its proof mode.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: Ltac2 (shipped with rocq-core).

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Ltac2 Require Import Ltac2.

Ltac2 rec hoist_let_in_aux cl t :=
  lazy_match! t with
  | let x := ?b in @?t' x =>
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
