(** Certificates of the Norm cells of map sections 1 to 5: for each
    system, the record [Normalizing] of [LibCert/Normalizing.v] over its
    own typing judgment, built from the theorem its Norm cell names.
    Each system but STLC_NbE and Session normalizes closed terms, so its
    contexts are [unit], its relation is its reduction and its normal
    forms are its values (NumFuzz's results). STLC_Intrinsic's terms are
    typed by construction, so its typing judgment is the erasure of an
    intrinsically typed term, as its Cons certificate's is. STLC_NbE
    relates a term in any context to a normal form by conversion.
    Session's processes have no type, so its types are [unit], and its
    normal forms are the processes with a subject, by its top-level cut
    elimination.

    Source: Written here (owner request of 2026-11-16, recorded in
    docs/process/decisions.md, item 5); each certificate restates its
    system's Norm theorem.

    System: Certificates. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibCert Require Import Normalizing.
From Loquat.LibGrades Require Grades.
From Loquat.STLC Require Typing Normalization.
From Loquat.SystemT Require Typing Normalization.
From Loquat.STLC_Intrinsic Require Syntax Safety Checker Normalization.
From Loquat.STLC_Scoped Require Typing Normalization.
From Loquat.STLC_NbE Require Normal Conversion Normalization.
From Loquat.SystemF Require Typing Normalization.
From Loquat.Linear Require Typing Normalization.
From Loquat.Graded Require Typing Normalization.
From Loquat.Fuzz Require Typing Normalization.
From Loquat.NumFuzz Require Typing Normalization.
From Loquat.Cost Require Typing Determinism Normalization.
From Loquat.Session Require Syntax Typing Normalization.

(** * Simple types (section 1) *)

(** A closed term reduces to a value. *)
Definition stlc_normalizing :
  Normalizing (fun (_ : unit) t A => Loquat.STLC.Typing.has_type nil t A)
    (fun _ t v _ => Loquat.STLC.Typing.steps t v)
    (fun _ _ v => Loquat.STLC.Typing.value v).
Proof.
  constructor; intros _ t A H.
  destruct (Loquat.STLC.Normalization.normalization t A H) as [v [? ?]]; eauto.
Qed.

Definition systemt_normalizing :
  Normalizing (fun (_ : unit) t A => Loquat.SystemT.Typing.has_type nil t A)
    (fun _ t v _ => Loquat.SystemT.Typing.steps t v)
    (fun _ _ v => Loquat.SystemT.Typing.value v).
Proof.
  constructor; intros _ t A H.
  destruct (Loquat.SystemT.Normalization.normalization t A H) as [v [? ?]]; eauto.
Qed.

(** A raw term is a closed term of type [A] when it erases one, reduces
    to a raw term when a term it erases reduces to one that erases it,
    and is normal at [A] when it erases a value of type [A]. *)
Definition stlc_intrinsic_normalizing :
  Normalizing
    (fun (_ : unit) r A => exists t : Loquat.STLC_Intrinsic.Syntax.tm nil A,
       Loquat.STLC_Intrinsic.Checker.erase t = r)
    (fun _ r c A => exists t u : Loquat.STLC_Intrinsic.Syntax.tm nil A,
       Loquat.STLC_Intrinsic.Checker.erase t = r /\
       Loquat.STLC_Intrinsic.Checker.erase u = c /\
       Loquat.STLC_Intrinsic.Safety.steps t u)
    (fun _ A c => exists v : Loquat.STLC_Intrinsic.Syntax.tm nil A,
       Loquat.STLC_Intrinsic.Checker.erase v = c /\
       Loquat.STLC_Intrinsic.Safety.value v).
Proof.
  constructor; intros _ r A [t <-].
  destruct (Loquat.STLC_Intrinsic.Normalization.normalization A t) as [v [? ?]].
  exists (Loquat.STLC_Intrinsic.Checker.erase v); split; eauto.
Qed.

Definition stlc_scoped_normalizing :
  Normalizing
    (fun (_ : unit) t A => Loquat.STLC_Scoped.Typing.has_type Loquat.STLC_Scoped.Typing.empty t A)
    (fun _ t v _ => Loquat.STLC_Scoped.Typing.steps t v)
    (fun _ _ v => Loquat.STLC_Scoped.Typing.value v).
Proof.
  constructor; intros _ t A H.
  destruct (Loquat.STLC_Scoped.Normalization.normalization t A H) as [v [? ?]]; eauto.
Qed.

(** A term in any context is convertible to the embedding of a normal
    form of its type. *)
Definition stlc_nbe_normalizing :
  Normalizing Loquat.STLC.Typing.has_type Loquat.STLC_NbE.Conversion.conv
    (fun G A u => exists n, Loquat.STLC_NbE.Normal.nf_ty G n A /\
       u = Loquat.STLC_NbE.Normal.emb_nf n).
Proof.
  constructor; intros G t A H.
  destruct (Loquat.STLC_NbE.Normalization.normalization G t A H) as [n [? ?]]; eauto.
Qed.

(** * Polymorphism (section 2) *)

Definition systemf_normalizing :
  Normalizing (fun (_ : unit) t A => Loquat.SystemF.Typing.has_type nil t A)
    (fun _ t v _ => Loquat.SystemF.Typing.steps t v)
    (fun _ _ v => Loquat.SystemF.Typing.value v).
Proof.
  constructor; intros _ t A H.
  destruct (Loquat.SystemF.Normalization.normalization t A H) as [v [? ?]]; eauto.
Qed.

(** * Substructural and graded systems (section 3) *)

Definition linear_normalizing :
  Normalizing (fun (_ : unit) t A => Loquat.Linear.Typing.has_type nil t A)
    (fun _ t v _ => Loquat.Linear.Typing.steps t v)
    (fun _ _ v => Loquat.Linear.Typing.value v).
Proof.
  constructor; intros _ t A H.
  destruct (Loquat.Linear.Normalization.normalization t A H) as [v [? ?]]; eauto.
Qed.

Definition graded_normalizing {R : Loquat.LibGrades.Grades.semiring} :
  Normalizing (fun (_ : unit) t A => @Loquat.Graded.Typing.has_type R nil t A)
    (fun _ t v _ => Loquat.Graded.Typing.steps t v)
    (fun _ _ v => Loquat.Graded.Typing.value v).
Proof.
  constructor; intros _ t A H.
  destruct (Loquat.Graded.Normalization.normalization t A H) as [v [? ?]]; eauto.
Qed.

Definition fuzz_normalizing :
  Normalizing (fun (_ : unit) t A => Loquat.Fuzz.Typing.has_type nil t A)
    (fun _ t v _ => Loquat.Fuzz.Typing.steps t v)
    (fun _ _ v => Loquat.Fuzz.Typing.value v).
Proof.
  constructor; intros _ t A H.
  destruct (Loquat.Fuzz.Normalization.normalization t A H) as [v [? ?]]; eauto.
Qed.

(** NumFuzz's closed terms, at any grade vector, reduce to results. *)
Definition numfuzz_normalizing {R Ops} op_ty eps op_fun rho :
  Normalizing
    (fun (_ : unit) e A => exists g, @Loquat.NumFuzz.Typing.has_type R Ops op_ty eps nil g e A)
    (fun _ e v _ => Loquat.NumFuzz.Typing.steps op_fun rho e v)
    (fun _ _ v => Loquat.NumFuzz.Typing.result v).
Proof.
  constructor; intros _ e A [g H].
  destruct (Loquat.NumFuzz.Normalization.normalization op_ty eps op_fun rho g e A H)
    as [v [? ?]]; eauto.
Qed.

(** * Cost (section 4) *)

Definition cost_normalizing :
  Normalizing (fun (_ : unit) t A => Loquat.Cost.Typing.has_type nil t A)
    (fun _ t v _ => Loquat.Cost.Determinism.steps t v)
    (fun _ _ v => Loquat.Cost.Typing.value v).
Proof.
  constructor; intros _ t A H.
  destruct (Loquat.Cost.Normalization.normalization t A H) as [v [? ?]]; eauto.
Qed.

(** * Communication (section 5) *)

(** A well-typed process reduces to one with a subject. *)
Definition session_normalizing :
  Normalizing (fun G P (_ : unit) => Loquat.Session.Typing.proc_ok G P)
    (fun _ P Q _ => Loquat.Session.Typing.steps P Q)
    (fun _ _ Q => Loquat.Session.Syntax.subject Q <> None).
Proof.
  constructor; intros G P _ H.
  destruct (Loquat.Session.Normalization.top_cut_elim G P H) as [Q [? ?]]; eauto.
Qed.
