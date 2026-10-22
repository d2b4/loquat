(** A synthesizing checker for NumFuzz's annotated typing. Synthesis
    gives every annotated term a bounded type (NumFuzz.BoundedTypes)
    and a vector of bounds (NumFuzz.BoundVectors), one for each
    variable of the context; NumFuzz.CheckerSound proves that the term
    has every type in the bounded type at every vector meeting the
    bounds. Since every variable a rule binds has its type annotated,
    the types and the vectors a term may take form a product: a rule
    that scales by [s] bounds [s] by the bounds of the variables it
    binds, and a vector meeting the scaled bounds splits at one scale.
    Checking at a type and a vector is synthesis and a membership
    test.

    Source: Written here, following the bottom-up algorithm of Kellison
    and Hsu (Numerical Fuzz: A Type System for Rounding Error Analysis,
    arXiv 2405.04612v2, §6.1, Fig. 10, p. 26), which infers a type and
    the least sensitivities of a term; here synthesis returns bounds,
    attained or strict, for the annotated typing of NumFuzz.Annotated,
    as the owner decided on 2026-10-21 (docs/process/backlog.md).

    System: NumFuzz. Layer: algorithms.
    Dependencies: NumFuzz.Syntax, NumFuzz.Typing, NumFuzz.Bounds,
    NumFuzz.ScaledBounds, NumFuzz.Annotated, NumFuzz.BoundedTypes,
    NumFuzz.BoundVectors, Fuzz.Grade, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool Arith.
From Loquat.Fuzz Require Import Grade.
From Loquat.NumFuzz Require Import Syntax Typing Bounds ScaledBounds
  Annotated BoundedTypes BoundVectors.
Import ListNotations.

(** * Values *)

Section Values.

Context {R Ops : Type}.

Fixpoint is_value (t : tm R Ops) : bool :=
  match t with
  | var _ | unit | const _ | lam _ _ => true
  | wpair v w | tpair v w => is_value v && is_value w
  | inl v | inr v | box _ v | rnd v | ret v => is_value v
  | letbind (rnd v) _ => is_value v
  | _ => false
  end.

Lemma is_value_spec t : is_value t = true <-> value t.
Proof.
  split.
  - induction t; cbn; intros H; try discriminate;
      rewrite ?andb_true_iff in H;
      repeat match goal with H : _ /\ _ |- _ => destruct H end;
      try (constructor; auto; fail).
    destruct t1; try discriminate. specialize (IHt1 H).
    inversion IHt1; subst. constructor; assumption.
  - induction 1; cbn; rewrite ?andb_true_iff; auto.
Qed.

End Values.

(** * Synthesis *)

Section Checker.

Context {R Ops : Type}.
Variable op_ty : Ops -> ty.
Variable eps : grade.

Local Notation atm := (atm R Ops).

(** The scale of [letin] and [case] is positive. *)
Definition bpos (c : bnd) : bnd := bmax c (gt q0).

Fixpoint synth (G : ctx) (a : atm) : option (bty * bvec) :=
  match a with
  | avar x =>
      match nth_error G x with
      | Some A => Some (blift A, bvar x)
      | None => None
      end
  | aunit => Some (bexact TUnit, bzero)
  | aconst _ => Some (bexact TNum, bzero)
  | awpair v w =>
      if is_value (erase v) && is_value (erase w) then
        match synth G v, synth G w with
        | Some (B1, u), Some (B2, d) =>
            Some (bwith B1 B2, fun x => bmax (u x) (d x))
        | _, _ => None
        end
      else None
  | atpair v w =>
      if is_value (erase v) && is_value (erase w) then
        match synth G v, synth G w with
        | Some (B1, u), Some (B2, d) =>
            Some (btensor B1 B2, fun x => badd (u x) (d x))
        | _, _ => None
        end
      else None
  | ainl B v =>
      if is_value (erase v) then
        match synth G v with
        | Some (B1, u) => Some (bsum B1 (bexact B), u)
        | None => None
        end
      else None
  | ainr A v =>
      if is_value (erase v) then
        match synth G v with
        | Some (B2, u) => Some (bsum (bexact A) B2, u)
        | None => None
        end
      else None
  | alam A e =>
      match synth (A :: G) e with
      | Some (B, u) =>
          if sat_dec gone (u 0) then Some (barr A B, fun x => u (S x))
          else None
      | None => None
      end
  | abox s v =>
      if is_value (erase v) then
        match synth G v with
        | Some (B, u) => Some (bbang s B, fun x => bmul (ge s) (u x))
        | None => None
        end
      else None
  | arnd v =>
      if is_value (erase v) then
        match synth G v with
        | Some (B, u) =>
            if bin_dec TNum B then Some (bmon (ge eps) (bexact TNum), u)
            else None
        | None => None
        end
      else None
  | aret v =>
      if is_value (erase v) then
        match synth G v with
        | Some (B, u) => Some (bmon (ge gzero) B, u)
        | None => None
        end
      else None
  | aapp v w =>
      if is_value (erase v) && is_value (erase w) then
        match synth G v, synth G w with
        | Some (B1, u), Some (B2, d) =>
            match arr_of B1 with
            | Some (A, C) =>
                if bin_dec A B2 then Some (C, fun x => badd (u x) (d x))
                else None
            | None => None
            end
        | _, _ => None
        end
      else None
  | afst v =>
      if is_value (erase v) then
        match synth G v with
        | Some (B, u) =>
            match with_of B with
            | Some (B1, _) => Some (B1, u)
            | None => None
            end
        | None => None
        end
      else None
  | asnd v =>
      if is_value (erase v) then
        match synth G v with
        | Some (B, u) =>
            match with_of B with
            | Some (_, B2) => Some (B2, u)
            | None => None
            end
        | None => None
        end
      else None
  | aletpair A B v e =>
      if is_value (erase v) then
        match synth G v, synth (B :: A :: G) e with
        | Some (Bv, u), Some (C, d) =>
            if bin_dec (TTensor A B) Bv then
              Some (C, fun x => badd (bmul (bmax (d 0) (d 1)) (u x))
                (d (S (S x))))
            else None
        | _, _ => None
        end
      else None
  | acase A B v e f =>
      if is_value (erase v) then
        match synth G v, synth (A :: G) e, synth (B :: G) f with
        | Some (Bv, u), Some (C1, d1), Some (C2, d2) =>
            if bin_dec (TSum A B) Bv then
              match bmeet C1 C2 with
              | Some C =>
                  Some (C, fun x =>
                    badd (bmul (bpos (bmax (d1 0) (d2 0))) (u x))
                      (bmax (d1 (S x)) (d2 (S x))))
              | None => None
              end
            else None
        | _, _, _ => None
        end
      else None
  | aletbox A v e =>
      if is_value (erase v) then
        match synth G v, synth (A :: G) e with
        | Some (Bv, u), Some (C, d) =>
            match bang_of Bv with
            | Some s =>
                if bin_dec (TBang s A) Bv then
                  match bdiv (d 0) s with
                  | Some c =>
                      Some (C, fun x => badd (bmul c (u x)) (d (S x)))
                  | None => None
                  end
                else None
            | None => None
            end
        | _, _ => None
        end
      else None
  | aletin A e f =>
      match synth G e, synth (A :: G) f with
      | Some (Be, u), Some (C, d) =>
          if bin_dec A Be then
            Some (C, fun x => badd (bmul (bpos (d 0)) (u x)) (d (S x)))
          else None
      | _, _ => None
      end
  | aletbind A e f =>
      match synth G e, synth (A :: G) f with
      | Some (Be, u), Some (Bf, d) =>
          match mon_of Be, mon_of Bf with
          | Some (br, BA), Some (bq, BB) =>
              if bin_dec A BA then
                Some (bmon (badd (bmul (d 0) br) bq) BB,
                  fun x => badd (bmul (d 0) (u x)) (d (S x)))
              else None
          | _, _ => None
          end
      | _, _ => None
      end
  | aop o v =>
      if is_value (erase v) then
        match synth G v with
        | Some (B, u) =>
            if bin_dec (op_ty o) B then Some (bexact TNum, u) else None
        | None => None
        end
      else None
  end.

(** Checking at a type and a vector. *)
Definition check (G : ctx) (g : vec) (a : atm) (A : ty) : bool :=
  match synth G a with
  | Some (B, u) =>
      if bin_dec A B then
        forallb (fun x => if sat_dec (g x) (u x) then true else false)
          (seq 0 (length G))
      else false
  | None => false
  end.

(** * Examples *)

Example check_lam : check [] vzero (alam TNum (avar 0)) (TArr TNum TNum) = true.
Proof. reflexivity. Qed.

(** [let y = x in ()] scales [x] by some [s > 0], so its sensitivity
    to [x] has the strict bound [gt q0]: it checks at sensitivity 1,
    not at 0. *)
Example check_let_strict :
  check [TNum] (fun _ => gone) (aletin TNum (avar 0) aunit) TUnit = true /\
  check [TNum] vzero (aletin TNum (avar 0) aunit) TUnit = false.
Proof. split; reflexivity. Qed.

End Checker.
