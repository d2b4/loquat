(** Certificates of the present Cons cells of map section 6: for each
    of D1, D2 and D3, a [Consistent] record (no closed term of the empty
    type) and a [Canonical] one (a closed natural number is convertible
    to a numeral), and for D2-W a [Consistent] record, which it proves
    through its translation into D2. Each record is over the
    [inhabited] of its system's declarative judgments in the empty
    context, as D3's Dec certificate is. For D4 and D5, whose Cons
    cells are not present, T2 of the owner's decision of 2026-11-20 on
    D4's and D5's Cons, items 3 and 7
    (docs/process/decisions-archive.md): a [Consistent] record of D5
    for [lem_axioms (S n)] gives one for [axioms n], of D4 and of D5.

    Source: Written here (owner request of 2026-11-16, recorded in
    docs/process/decisions.md, items 2 and 3); each certificate
    restates its system's [Consistency.v] or [Canonicity.v], D4's
    MLTTUnivalence_to_MLTTTarget.Consistency and D5's
    MLTTTarget.ExcludedMiddleCons.

    System: Certificates. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibCert Require Import Consistency.
From Loquat.MLTT.Syntax Require All.
From Loquat.MLTT Require DeclarativeTyping DeclarativeInstances.
From Loquat.MLTT.TypingProperties Require Consistency Canonicity.
From Loquat.MLTTSigmaId.Syntax Require All.
From Loquat.MLTTSigmaId Require DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTSigmaId.TypingProperties Require Consistency Canonicity.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require All.
From Loquat.MLTTSigmaId_WeakJ Require DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTSigmaId_WeakJ_to_MLTTSigmaId Require Consistency.
From Loquat.MLTTUniverses.Syntax Require All.
From Loquat.MLTTUniverses Require DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTUniverses.TypingProperties Require Consistency Canonicity.
From Loquat.MLTTUnivalence Require Axioms.
From Loquat.MLTTTarget.Syntax Require All.
From Loquat.MLTTTarget Require DeclarativeTyping DeclarativeInstances Axioms
  ExcludedMiddle ExcludedMiddleCons.
From Loquat.MLTTUnivalence_to_MLTTTarget Require Consistency.

(** * D1 *)

Module D1.
Import Loquat.MLTT.Syntax.All Loquat.MLTT.DeclarativeTyping
  Loquat.MLTT.DeclarativeInstances.
Import DeclarativeTypingData.

(** No closed term has the empty type. *)
Definition consistent :
  Consistent (fun t A => inhabited ([ε |-[de] t : A])) tEmpty :=
  {| consistent t '(inhabits H) := Loquat.MLTT.TypingProperties.Consistency.consistency_closed t H |}.

(** A closed natural number is convertible to a numeral. *)
Definition canonical :
  Canonical (fun t A => inhabited ([ε |-[de] t : A]))
    (fun t u A => inhabited ([ε |-[de] t ≅ u : A])) tNat
    (fun c => exists n, c = Nat.iter n tSucc tZero).
Proof.
  constructor; intros t [H].
  destruct (Loquat.MLTT.TypingProperties.Canonicity.nat_canonicity H) as [n Hn]; eauto.
Qed.

End D1.

(** * D2 *)

Module D2.
Import Loquat.MLTTSigmaId.Syntax.All Loquat.MLTTSigmaId.DeclarativeTyping
  Loquat.MLTTSigmaId.DeclarativeInstances.
Import DeclarativeTypingData.

(** No closed term has the empty type. *)
Definition consistent :
  Consistent (fun t A => inhabited ([ε |-[de] t : A])) tEmpty :=
  {| consistent t '(inhabits H) := Loquat.MLTTSigmaId.TypingProperties.Consistency.consistency_closed t H |}.

(** A closed natural number is convertible to a numeral. *)
Definition canonical :
  Canonical (fun t A => inhabited ([ε |-[de] t : A]))
    (fun t u A => inhabited ([ε |-[de] t ≅ u : A])) tNat
    (fun c => exists n, c = Nat.iter n tSucc tZero).
Proof.
  constructor; intros t [H].
  destruct (Loquat.MLTTSigmaId.TypingProperties.Canonicity.nat_canonicity H) as [n Hn]; eauto.
Qed.

End D2.

(** * D2-W *)

Module D2W.
Import Loquat.MLTTSigmaId_WeakJ.Syntax.All Loquat.MLTTSigmaId_WeakJ.DeclarativeTyping
  Loquat.MLTTSigmaId_WeakJ.DeclarativeInstances.
Import DeclarativeTypingData.

(** No closed term has the empty type. *)
Definition consistent :
  Consistent (fun t A => inhabited ([ε |-[de] t : A])) tEmpty :=
  {| consistent t '(inhabits H) := Loquat.MLTTSigmaId_WeakJ_to_MLTTSigmaId.Consistency.consistency_closed t H |}.

End D2W.

(** * D3 *)

Module D3.
Import Loquat.MLTTUniverses.Syntax.All Loquat.MLTTUniverses.DeclarativeTyping
  Loquat.MLTTUniverses.DeclarativeInstances.
Import DeclarativeTypingData.

(** No closed term has the empty type. *)
Definition consistent :
  Consistent (fun t A => inhabited ([ε |-[de] t : A])) tEmpty :=
  {| consistent t '(inhabits H) := Loquat.MLTTUniverses.TypingProperties.Consistency.consistency H |}.

(** A closed natural number is convertible to a numeral. *)
Definition canonical :
  Canonical (fun t A => inhabited ([ε |-[de] t : A]))
    (fun t u A => inhabited ([ε |-[de] t ≅ u : A])) tNat
    (fun c => exists n, c = Nat.iter n tSucc tZero).
Proof.
  constructor; intros t [H].
  destruct (Loquat.MLTTUniverses.TypingProperties.Canonicity.nat_canonicity H) as [n Hn]; eauto.
Qed.

End D3.

(** * D4 *)

Module D4.
Import Loquat.MLTTUniverses.Syntax.All Loquat.MLTTUniverses.DeclarativeTyping
  Loquat.MLTTUniverses.DeclarativeInstances Loquat.MLTTUnivalence.Axioms.
Import DeclarativeTypingData.

(** T2: consistency of D5 under univalence and excluded middle up to
    [S n] gives consistency of D4 under univalence and resizing up to
    [n]. *)
Definition cons_axioms_of_lem_axioms n :
  Consistent (fun t A => inhabited (Loquat.MLTTTarget.DeclarativeTyping.TypingDecl
    (Loquat.MLTTTarget.ExcludedMiddle.lem_axioms (S n)) A t))
    Loquat.MLTTTarget.AutoSubst.Ast.tEmpty ->
  Consistent (fun t A => inhabited ([axioms n |-[de] t : A])) tEmpty :=
  fun H => {| consistent t '(inhabits Ht) :=
    Loquat.MLTTUnivalence_to_MLTTTarget.Consistency.no_empty_d4_axioms_of_lem_axioms n
      (fun u Hu => consistent H u (inhabits Hu)) t Ht |}.

End D4.

(** * D5 *)

Module D5.
Import Loquat.MLTTTarget.Syntax.All Loquat.MLTTTarget.DeclarativeTyping
  Loquat.MLTTTarget.DeclarativeInstances Loquat.MLTTTarget.Axioms
  Loquat.MLTTTarget.ExcludedMiddle.
Import DeclarativeTypingData.

(** T2: consistency under univalence and excluded middle up to [S n]
    gives consistency under univalence and resizing up to [n]. *)
Definition cons_axioms_of_lem_axioms n :
  Consistent (fun t A => inhabited ([lem_axioms (S n) |-[de] t : A])) tEmpty ->
  Consistent (fun t A => inhabited ([axioms n |-[de] t : A])) tEmpty :=
  fun H => {| consistent t '(inhabits Ht) :=
    Loquat.MLTTTarget.ExcludedMiddleCons.no_empty_axioms_of_lem_axioms n
      (fun u Hu => consistent H u (inhabits Hu)) t Ht |}.

End D5.
