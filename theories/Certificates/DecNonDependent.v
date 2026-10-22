(** Certificates of the Dec cells of map sections 1 to 5: for each
    system, a [Decider] of the judgment its checker decides, built from
    the checker and its correctness theorem. The domain is [True] but
    for Graded and Fuzz, whose grade vectors give one grade for each
    variable of the context, and Session, whose checker reads a context
    within a bound on its channels. The judgment is the system's own:
    typing, or for Graded and Fuzz typing with its usage or
    sensitivities, for NumFuzz its annotated typing, and for
    STLC_Intrinsic the erasure of an intrinsically typed term.

    Source: Written here (owner request of 2026-10-22, recorded in
    docs/process/backlog.md); each certificate restates its system's
    [check_correct].

    System: Certificates. Layer: algorithms.
    Dependencies: LibCert.Decider, LibGrades.Grades, and the checkers of
    STLC, SystemT, STLC_Intrinsic, STLC_Scoped, STLC_NbE, SystemF,
    Linear, Graded, Fuzz, NumFuzz, Cost, AARA and Session.

    License: MIT. *)

From Loquat.LibCert Require Import Decider.
From Loquat.LibGrades Require Grades.
From Loquat.STLC Require Syntax Typing Checker.
From Loquat.SystemT Require Typing Checker.
From Loquat.STLC_Intrinsic Require Syntax Checker.
From Loquat.STLC_Scoped Require Typing Checker.
From Loquat.STLC_NbE Require Checker.
From Loquat.SystemF Require Typing Checker.
From Loquat.Linear Require Typing Checker.
From Loquat.Graded Require Typing Usage Checker.
From Loquat.Fuzz Require Typing Sensitivity Checker.
From Loquat.NumFuzz Require Annotated CheckerComplete.
From Loquat.Cost Require Typing Checker.
From Loquat.AARA Require Typing Checker.
From Loquat.Session Require Typing Checker.

(** * Simple types (section 1) *)

Definition stlc_dec :
  Decider (fun _ => True) (fun '(G, t, A) => Loquat.STLC.Typing.has_type G t A) :=
  {| decide '(G, t, A) := Loquat.STLC.Checker.check G t A;
     decide_correct '(G, t, A) _ := Loquat.STLC.Checker.check_correct G t A |}.

Definition systemt_dec :
  Decider (fun _ => True) (fun '(G, t, A) => Loquat.SystemT.Typing.has_type G t A) :=
  {| decide '(G, t, A) := Loquat.SystemT.Checker.check G t A;
     decide_correct '(G, t, A) _ := Loquat.SystemT.Checker.check_correct G t A |}.

Definition stlc_intrinsic_dec :
  Decider (fun _ => True)
    (fun '(G, r, A) => exists t : Loquat.STLC_Intrinsic.Syntax.tm G A,
       Loquat.STLC_Intrinsic.Checker.erase t = r) :=
  {| decide '(G, r, A) := Loquat.STLC_Intrinsic.Checker.check G r A;
     decide_correct '(G, r, A) _ := Loquat.STLC_Intrinsic.Checker.check_correct G r A |}.

Definition stlc_scoped_dec :
  Decider (fun _ => True)
    (fun '(existT _ n (G, t, A)) => @Loquat.STLC_Scoped.Typing.has_type n G t A) :=
  {| decide '(existT _ n (G, t, A)) := Loquat.STLC_Scoped.Checker.check G t A;
     decide_correct '(existT _ n (G, t, A)) _ :=
       Loquat.STLC_Scoped.Checker.check_correct G t A |}.

(** STLC_NbE's typing is STLC's; its checker is its own. *)
Definition stlc_nbe_dec :
  Decider (fun _ => True) (fun '(G, t, A) => Loquat.STLC.Typing.has_type G t A) :=
  {| decide '(G, t, A) := Loquat.STLC_NbE.Checker.check G t A;
     decide_correct '(G, t, A) _ := Loquat.STLC_NbE.Checker.check_correct G t A |}.

(** The certificate runs: the identity on booleans is a function, and
    applying [true] to it is not. *)
Example stlc_dec_runs :
  let bool := Loquat.STLC.Syntax.TBool in
  let id := Loquat.STLC.Syntax.lam bool (Loquat.STLC.Syntax.var 0) in
  let bad := Loquat.STLC.Syntax.app Loquat.STLC.Syntax.tru Loquat.STLC.Syntax.tru in
  (decide stlc_dec (nil, id, Loquat.STLC.Syntax.TArr bool bool) = true) /\
  (decide stlc_dec (nil, bad, bool) = false).
Proof. split; reflexivity. Qed.

(** * Polymorphism (section 2) *)

Definition systemf_dec :
  Decider (fun _ => True) (fun '(G, t, A) => Loquat.SystemF.Typing.has_type G t A) :=
  {| decide '(G, t, A) := Loquat.SystemF.Checker.check G t A;
     decide_correct '(G, t, A) _ := Loquat.SystemF.Checker.check_correct G t A |}.

(** * Substructural and graded systems (section 3) *)

Definition linear_dec :
  Decider (fun _ => True) (fun '(G, t, A) => Loquat.Linear.Typing.has_type G t A) :=
  {| decide '(G, t, A) := Loquat.Linear.Checker.check G t A;
     decide_correct '(G, t, A) _ := Loquat.Linear.Checker.check_correct G t A |}.

(** Graded decides typing with usage, over a semiring whose equality
    and order are decided; a vector of grades gives one grade to each
    variable of the context. *)
Definition graded_dec {R} gr_eq_dec gle_dec :
  Decider (fun '(gs, G, _, _) => length gs = length G)
    (fun '(gs, G, t, A) => @Loquat.Graded.Typing.has_type R G t A /\
       Loquat.Graded.Usage.usage (Loquat.LibGrades.Grades.vof gs) t) :=
  {| decide '(gs, G, t, A) := Loquat.Graded.Checker.check gr_eq_dec gle_dec gs G t A;
     decide_correct '(gs, G, t, A) H :=
       Loquat.Graded.Checker.check_correct gr_eq_dec gle_dec gs G t A H |}.

(** Fuzz decides typing with sensitivities, a vector of sensitivities
    giving one to each variable of the context. *)
Definition fuzz_dec :
  Decider (fun '(gs, G, _, _) => length gs = length G)
    (fun '(gs, G, t, A) => Loquat.Fuzz.Typing.has_type G t A /\
       Loquat.Fuzz.Sensitivity.sens (Loquat.LibGrades.Grades.vof gs) t) :=
  {| decide '(gs, G, t, A) := Loquat.Fuzz.Checker.check gs G t A;
     decide_correct '(gs, G, t, A) H := Loquat.Fuzz.Checker.check_correct gs G t A H |}.

(** NumFuzz decides its annotated typing, whose terms carry the
    annotations its checker reads. *)
Definition numfuzz_dec {R Ops} op_ty eps :
  Decider (fun _ => True)
    (fun '(G, g, a, A) => @Loquat.NumFuzz.Annotated.atyped R Ops op_ty eps G g a A) :=
  {| decide '(G, g, a, A) := Loquat.NumFuzz.Checker.check op_ty eps G g a A;
     decide_correct '(G, g, a, A) _ :=
       Loquat.NumFuzz.CheckerComplete.check_correct op_ty eps G g a A |}.

(** * Cost (section 4) *)

Definition cost_dec :
  Decider (fun _ => True) (fun '(G, t, T) => Loquat.Cost.Typing.has_type G t T) :=
  {| decide '(G, t, T) := Loquat.Cost.Checker.check G t T;
     decide_correct '(G, t, T) _ := Loquat.Cost.Checker.check_correct G t T |}.

(** AARA decides typing at a potential, over a signature of functions. *)
Definition aara_dec sig :
  Decider (fun _ => True) (fun '(G, t, A, q) => Loquat.AARA.Typing.has_type sig G t A q) :=
  {| decide '(G, t, A, q) := Loquat.AARA.Checker.check sig G t A q;
     decide_correct '(G, t, A, q) _ := Loquat.AARA.Checker.check_correct sig G t A q |}.

(** * Communication (section 5) *)

(** Session's checker reads a context whose channels lie below a bound. *)
Definition session_dec :
  Decider (fun '(n, G, _) => Loquat.Session.Checker.support n G)
    (fun '(_, G, P) => Loquat.Session.Typing.proc_ok G P) :=
  {| decide '(n, G, P) := Loquat.Session.Checker.check n G P;
     decide_correct '(n, G, P) H := Loquat.Session.Checker.check_correct n G P H |}.
