(** Bounded types, for NumFuzz's checker: a type whose monad grades,
    where [T_sub] may raise them, are bounds of NumFuzz.Bounds, with a
    leaf for a type taken exactly from a variable or an annotation.
    Membership is decidable, every bounded type holds a type, the
    shapes that eliminators read are projected out, and two bounded
    types meet in the types both hold.

    Source: Written here, for the strict lower bounds of the owner
    decision of 2026-10-21 (docs/process/backlog.md), as
    NumFuzz.Bounds; equality of grades is decided by Fuzz.Checker's
    decider.

    System: NumFuzz. Layer: algorithms.
    Dependencies: NumFuzz.Syntax, NumFuzz.Bounds, Fuzz.Grade,
    Fuzz.Checker, Stdlib.

    License: MIT. *)

From Loquat.Fuzz Require Import Grade.
From Loquat.Fuzz Require Checker.
From Loquat.NumFuzz Require Import Syntax Bounds.

(** * Equality of types *)

Definition ty_eq_dec (A B : ty) : {A = B} + {A <> B}.
Proof. decide equality; apply Loquat.Fuzz.Checker.grade_eq_dec. Defined. (* computes: a decider, run by reduction *)

(** * Bounded types *)

(** [bexact A] holds [A] alone; [barr A B] the functions from exactly
    [A]; [bbang s B] the boxes at [s]; [bmon b B] the computations whose
    error meets [b]. *)
Inductive bty : Type :=
| bexact (A : ty)
| bwith (B1 B2 : bty)
| btensor (B1 B2 : bty)
| bsum (B1 B2 : bty)
| barr (A : ty) (B : bty)
| bbang (s : grade) (B : bty)
| bmon (b : bnd) (B : bty).

Fixpoint bin (T : ty) (B : bty) {struct B} : Prop :=
  match B with
  | bexact A => T = A
  | bwith B1 B2 =>
      match T with TWith T1 T2 => bin T1 B1 /\ bin T2 B2 | _ => False end
  | btensor B1 B2 =>
      match T with TTensor T1 T2 => bin T1 B1 /\ bin T2 B2 | _ => False end
  | bsum B1 B2 =>
      match T with TSum T1 T2 => bin T1 B1 /\ bin T2 B2 | _ => False end
  | barr A B =>
      match T with TArr T1 T2 => T1 = A /\ bin T2 B | _ => False end
  | bbang s B =>
      match T with TBang s' T => s' = s /\ bin T B | _ => False end
  | bmon b B =>
      match T with TMon r T => sat r b /\ bin T B | _ => False end
  end.

Definition bin_dec (T : ty) (B : bty) : {bin T B} + {~ bin T B}.
Proof.
  revert T. induction B as [A | B1 IH1 B2 IH2 | B1 IH1 B2 IH2
    | B1 IH1 B2 IH2 | A B IH | s B IH | b B IH]; intros T.
  - apply ty_eq_dec.
  - destruct T as [| |T1 T2| | | | |]; cbn; try (right; tauto).
    destruct (IH1 T1), (IH2 T2); [left | right ..]; tauto.
  - destruct T as [| | |T1 T2| | | |]; cbn; try (right; tauto).
    destruct (IH1 T1), (IH2 T2); [left | right ..]; tauto.
  - destruct T as [| | | |T1 T2| | |]; cbn; try (right; tauto).
    destruct (IH1 T1), (IH2 T2); [left | right ..]; tauto.
  - destruct T as [| | | | |T1 T2| |]; cbn; try (right; tauto).
    destruct (ty_eq_dec T1 A), (IH T2); [left | right ..]; tauto.
  - destruct T as [| | | | | |s' T|]; cbn; try (right; tauto).
    destruct (Loquat.Fuzz.Checker.grade_eq_dec s' s), (IH T);
      [left | right ..]; tauto.
  - destruct T as [| | | | | | |r T]; cbn; try (right; tauto).
    destruct (sat_dec r b), (IH T); [left | right ..]; tauto.
Defined. (* computes: a decider, run by reduction *)

(** Every bounded type holds a type. *)
Fixpoint bwit (B : bty) : ty :=
  match B with
  | bexact A => A
  | bwith B1 B2 => TWith (bwit B1) (bwit B2)
  | btensor B1 B2 => TTensor (bwit B1) (bwit B2)
  | bsum B1 B2 => TSum (bwit B1) (bwit B2)
  | barr A B => TArr A (bwit B)
  | bbang s B => TBang s (bwit B)
  | bmon _ B => TMon inf (bwit B)
  end.

Lemma bin_bwit B : bin (bwit B) B.
Proof. induction B; cbn; auto using sat_inf. Qed.

(** The types a term of type [A] also has: [A], and if [A] is [TMon r
    A0], each [TMon r' A0] with [r <= r']. *)
Definition blift (A : ty) : bty :=
  match A with
  | TMon r A0 => bmon (ge r) (bexact A0)
  | _ => bexact A
  end.

Lemma bin_blift A : bin A (blift A).
Proof. destruct A; cbn; auto using le_refl. Qed.

(** * Shapes of bounded types *)

Definition arr_of (B : bty) : option (ty * bty) :=
  match B with
  | bexact (TArr A C) => Some (A, blift C)
  | barr A C => Some (A, C)
  | _ => None
  end.

Definition with_of (B : bty) : option (bty * bty) :=
  match B with
  | bexact (TWith A1 A2) => Some (blift A1, blift A2)
  | bwith B1 B2 => Some (B1, B2)
  | _ => None
  end.

Definition mon_of (B : bty) : option (bnd * bty) :=
  match B with
  | bexact (TMon r A) => Some (ge r, bexact A)
  | bmon b C => Some (b, C)
  | _ => None
  end.

Definition bang_of (B : bty) : option grade :=
  match B with
  | bexact (TBang s _) | bbang s _ => Some s
  | _ => None
  end.

Lemma arr_of_sound B A C T : arr_of B = Some (A, C) -> bin T C ->
  exists T', bin (TArr A T') B /\ bin T (blift T').
Proof.
  destruct B as [[]| | | | | |]; cbn; intros E H; try discriminate;
    injection E as <- <-; eauto using bin_blift.
Qed.

Lemma with_of_fst B B1 B2 T : with_of B = Some (B1, B2) -> bin T B1 ->
  exists T1 T2, bin (TWith T1 T2) B /\ bin T (blift T1).
Proof.
  destruct B as [[]| | | | | |]; cbn; intros E H; try discriminate;
    injection E as <- <-; eauto using bin_blift, bin_bwit.
Qed.

Lemma with_of_snd B B1 B2 T : with_of B = Some (B1, B2) -> bin T B2 ->
  exists T1 T2, bin (TWith T1 T2) B /\ bin T (blift T2).
Proof.
  destruct B as [[]| | | | | |]; cbn; intros E H; try discriminate;
    injection E as <- <-; eauto using bin_blift, bin_bwit.
Qed.

Lemma mon_of_sound B b C r T : mon_of B = Some (b, C) -> sat r b ->
  bin T C -> exists r', bin (TMon r' T) B /\ gle r' r.
Proof.
  destruct B as [[]| | | | | |]; cbn; intros E Hr H; try discriminate;
    injection E as <- <-; cbn in *; subst; eauto using le_refl.
Qed.

(** * Meets *)

(** [bmeet B1 B2] holds the types in both, as the branches of a case
    need. *)
Fixpoint bmeet (B1 B2 : bty) {struct B1} : option bty :=
  match B1, B2 with
  | bexact A, _ => if bin_dec A B2 then Some (bexact A) else None
  | _, bexact A => if bin_dec A B1 then Some (bexact A) else None
  | bwith C1 C2, bwith D1 D2 =>
      match bmeet C1 D1, bmeet C2 D2 with
      | Some E1, Some E2 => Some (bwith E1 E2)
      | _, _ => None
      end
  | btensor C1 C2, btensor D1 D2 =>
      match bmeet C1 D1, bmeet C2 D2 with
      | Some E1, Some E2 => Some (btensor E1 E2)
      | _, _ => None
      end
  | bsum C1 C2, bsum D1 D2 =>
      match bmeet C1 D1, bmeet C2 D2 with
      | Some E1, Some E2 => Some (bsum E1 E2)
      | _, _ => None
      end
  | barr A C, barr A' D =>
      if ty_eq_dec A A' then option_map (barr A) (bmeet C D) else None
  | bbang s C, bbang s' D =>
      if Loquat.Fuzz.Checker.grade_eq_dec s s'
      then option_map (bbang s) (bmeet C D) else None
  | bmon b C, bmon b' D => option_map (bmon (bmax b b')) (bmeet C D)
  | _, _ => None
  end.

Lemma bmeet_sound B1 : forall B2 B T, bmeet B1 B2 = Some B -> bin T B ->
  bin T B1 /\ bin T B2.
Proof.
  induction B1 as [A | C1 IH1 C2 IH2 | C1 IH1 C2 IH2 | C1 IH1 C2 IH2
    | A C IH | s C IH | b C IH];
    intros [A'|D1 D2|D1 D2|D1 D2|A' D|s' D|b' D] B T E H; cbn in E;
    repeat match goal with
    | E : None = Some _ |- _ => discriminate E
    | E : Some _ = Some _ |- _ => injection E as <-
    | E : (if ?c then _ else _) = Some _ |- _ => destruct c
    | E : match ?c with _ => _ end = Some _ |- _ => destruct c eqn:?
    | E : option_map _ ?c = Some _ |- _ => destruct c eqn:?; cbn in E
    end;
    cbn in H |- *; subst; auto;
    destruct T; try contradiction; destruct H as [H1 H2]; subst;
    repeat match goal with
    | IH : forall B2 B T, bmeet ?C B2 = Some B -> _, E : bmeet ?C _ = Some _,
      H : bin _ _ |- _ => specialize (IH _ _ _ E H); clear E
    end; try apply sat_bmax in H1; tauto.
Qed.
