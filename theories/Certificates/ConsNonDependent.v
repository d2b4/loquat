(** Certificates of the Cons cells of map sections 1 to 5: for each
    system, a record of [LibCert/Consistency.v] over its own judgments
    of closed terms, built from the theorem its Cons cell names. Most
    of these systems have no equality judgment, and give their
    reduction as the record's equality; STLC_NbE gives its conversion.
    STLC_Intrinsic's terms are typed by construction, so its typing
    judgment is the erasure of an intrinsically typed term, as its Dec
    certificate's is.

    Source: Written here (owner request of 2026-11-16, recorded in
    docs/process/decisions.md, items 2 and 3); each certificate
    restates its system's Cons theorem.

    System: Certificates. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCert Require Import Consistency.
From Loquat.STLC Require Syntax Typing Canonicity.
From Loquat.SystemT Require Syntax Typing Canonicity.
From Loquat.STLC_Intrinsic Require Syntax Safety Checker Canonicity.
From Loquat.STLC_Scoped Require Syntax Typing Canonicity.
From Loquat.STLC_NbE Require Conversion Canonicity.
From Loquat.SystemF Require Syntax Typing Consistency.
From Loquat.Cost Require Syntax Typing Determinism Canonicity.
From Loquat.Session Require Typing Progress.

(** * Simple types (section 1) *)

(** A closed boolean reduces to [tru] or to [fls]. *)
Definition stlc_canonical :
  Canonical (Loquat.STLC.Typing.has_type nil)
    (fun t u _ => Loquat.STLC.Typing.steps t u) Loquat.STLC.Syntax.TBool
    (fun c => c = Loquat.STLC.Syntax.tru \/ c = Loquat.STLC.Syntax.fls).
Proof.
  constructor; intros t H.
  destruct (Loquat.STLC.Canonicity.canonicity t H); eauto.
Qed.

(** A closed natural number reduces to a numeral. *)
Definition systemt_canonical :
  Canonical (Loquat.SystemT.Typing.has_type nil)
    (fun t u _ => Loquat.SystemT.Typing.steps t u) Loquat.SystemT.Syntax.TNat
    (fun c => exists n, c = Loquat.SystemT.Canonicity.numeral n).
Proof.
  constructor; intros t H.
  destruct (Loquat.SystemT.Canonicity.canonicity t H) as [n Hn]; eauto.
Qed.

(** A raw term is a closed term of type [A] when it erases one, and
    reduces to a raw term when a term it erases reduces to one that
    erases it. *)
Definition stlc_intrinsic_canonical :
  Canonical
    (fun r A => exists t : Loquat.STLC_Intrinsic.Syntax.tm nil A,
       Loquat.STLC_Intrinsic.Checker.erase t = r)
    (fun r c A => exists t u : Loquat.STLC_Intrinsic.Syntax.tm nil A,
       Loquat.STLC_Intrinsic.Checker.erase t = r /\
       Loquat.STLC_Intrinsic.Checker.erase u = c /\
       Loquat.STLC_Intrinsic.Safety.steps t u)
    Loquat.STLC_Intrinsic.Syntax.TBool
    (fun c => c = Loquat.STLC_Intrinsic.Checker.erase
                    (@Loquat.STLC_Intrinsic.Syntax.tru nil) \/
              c = Loquat.STLC_Intrinsic.Checker.erase
                    (@Loquat.STLC_Intrinsic.Syntax.fls nil)).
Proof.
  constructor; intros r [t <-].
  destruct (Loquat.STLC_Intrinsic.Canonicity.canonicity t);
    eexists; split; [left; reflexivity | eauto | right; reflexivity | eauto].
Qed.

Definition stlc_scoped_canonical :
  Canonical
    (Loquat.STLC_Scoped.Typing.has_type Loquat.STLC_Scoped.Typing.empty)
    (fun t u _ => Loquat.STLC_Scoped.Typing.steps t u)
    Loquat.STLC_Scoped.Syntax.TBool
    (fun c => c = Loquat.STLC_Scoped.Syntax.tru \/
              c = Loquat.STLC_Scoped.Syntax.fls).
Proof.
  constructor; intros t H.
  destruct (Loquat.STLC_Scoped.Canonicity.canonicity t H); eauto.
Qed.

(** STLC_NbE's typing is STLC's; its equality is its conversion. *)
Definition stlc_nbe_canonical :
  Canonical (Loquat.STLC.Typing.has_type nil)
    (Loquat.STLC_NbE.Conversion.conv nil) Loquat.STLC.Syntax.TBool
    (fun c => c = Loquat.STLC.Syntax.tru \/ c = Loquat.STLC.Syntax.fls).
Proof.
  constructor; intros t H.
  destruct (Loquat.STLC_NbE.Canonicity.canonicity t H); eauto.
Qed.

(** * Polymorphism (section 2) *)

(** No closed term has the type [forall X, X]. *)
Definition systemf_consistent :
  Consistent (Loquat.SystemF.Typing.has_type nil)
    (Loquat.SystemF.Syntax.TAll (Loquat.SystemF.Syntax.TVar 0)) :=
  {| consistent := Loquat.SystemF.Consistency.consistency |}.

(** * Cost (section 4) *)

(** A closed boolean reduces to [tru] or to [fls]. The cell's other
    theorem, that a computation of type [TM n TBool] returns one of
    them within [n] counted steps, fixes its type's cost [n], so it
    fits a record only once for each [n], and is not restated here. *)
Definition cost_canonical :
  Canonical (Loquat.Cost.Typing.has_type nil)
    (fun t u _ => Loquat.Cost.Determinism.steps t u) Loquat.Cost.Syntax.TBool
    (fun c => c = Loquat.Cost.Syntax.tru \/ c = Loquat.Cost.Syntax.fls).
Proof.
  constructor; intros t H.
  destruct (Loquat.Cost.Canonicity.canonicity t H); eauto.
Qed.

(** * Session types (section 5) *)

(** A process is typed by a context of channels, which stands for the
    record's type: no process is typed in the empty context. *)
Definition session_consistent :
  Consistent (fun P G => Loquat.Session.Typing.proc_ok G P)
    ((fun _ => None) : Loquat.Session.Typing.ctx) :=
  {| consistent P :=
       Loquat.Session.Progress.no_closed (fun _ => None) P (fun _ => eq_refl) |}.

