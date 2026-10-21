(** A bidirectional type checker for C1b under cofibration hypotheses:
    [check_ty] on types and [tc] on terms, by mutual recursion.

    Source: Written here, for the rules of [Typing.v], which follow
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version,
    §§2.4–2.13. One function [tc] infers a type ([mode] is [None]) or
    checks against one ([Some A]), by recursion on the term, mutually
    with [check_ty] on types. Variables, booleans, [if], path
    application and [com] carry their types and are inferred; a path
    abstraction infers its endpoints from its body; [abort] has every
    type under [0 = 1]; a system's type is checked, or inferred by
    gluing its sides' types (TypeSplit.v) under the test of
    SplitCheck.v. Equations are decided face by face (FaceDecision.v).
    A type with no rule of its own ([bool] for a path abstraction or
    application) is accepted only under [0 = 1], where every type
    equals every other.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.SplitCheck, CartesianInterval.Decision,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianPaths Require Export SplitCheck.
Import ListNotations.

(** * Variables *)

Fixpoint lookup (Gamma : list ty) (n : nat) : option ty :=
  match Gamma, n with
  | A :: _, 0 => Some (ty_ren S A)
  | _ :: Gamma, S m => option_map (ty_ren S) (lookup Gamma m)
  | [], _ => None
  end.

Lemma lookup_in_ctx Gamma n A : lookup Gamma n = Some A <-> in_ctx Gamma n A.
Proof.
  revert n A; induction Gamma as [| B Gamma IH]; intros [| n] A; simpl; split; intros H;
    try discriminate; try (inversion H; fail).
  - injection H as <-; constructor.
  - inversion H; subst; reflexivity.
  - destruct (lookup Gamma n) as [C |] eqn:E; [| discriminate].
    injection H as <-; constructor; now apply IH.
  - inversion H; subst; apply IH in H4; now rewrite H4.
Qed.

(** * The checker *)

Definition ok (o : option ty) : bool :=
  match o with
  | Some _ => true
  | None => false
  end.

(** A type [T] inferred for a term is the result, or checked equal to
    the expected type. *)
Definition finish (phi : list cof) (Gamma : list ty) (T : ty) (mode : option ty) : option ty :=
  match mode with
  | None => Some T
  | Some A => if conv_ty phi Gamma T A then Some A else None
  end.

Fixpoint check_ty (phi : list cof) (Gamma : list ty) (A : ty) {struct A} : bool :=
  match A with
  | TBool => true
  | TPath A a0 a1 =>
      check_ty (cshift_ctx phi) (dshift_ctx Gamma) A &&
      ok (tc phi Gamma a0 (Some (ty_dsubst1 d0 A))) &&
      ok (tc phi Gamma a1 (Some (ty_dsubst1 d1 A)))
  end
with tc (phi : list cof) (Gamma : list ty) (t : tm) (mode : option ty) {struct t}
  : option ty :=
  match t with
  | var n =>
      match lookup Gamma n with
      | Some T => finish phi Gamma T mode
      | None => None
      end
  | ttrue | tfalse => finish phi Gamma TBool mode
  | tif C u v1 v2 =>
      if check_ty phi (TBool :: Gamma) C && ok (tc phi Gamma u (Some TBool)) &&
         ok (tc phi Gamma v1 (Some (ty_subst1 ttrue C))) &&
         ok (tc phi Gamma v2 (Some (ty_subst1 tfalse C)))
      then finish phi Gamma (ty_subst1 u C) mode else None
  | plam t =>
      match mode with
      | Some (TPath A a0 a1) =>
          if ok (tc (cshift_ctx phi) (dshift_ctx Gamma) t (Some A)) &&
             conv_tm phi Gamma (ty_dsubst1 d0 A) (tm_dsubst1 d0 t) a0 &&
             conv_tm phi Gamma (ty_dsubst1 d1 A) (tm_dsubst1 d1 t) a1
          then mode else None
      | Some TBool =>
          if decide phi cbot && ok (tc (cshift_ctx phi) (dshift_ctx Gamma) t (Some TBool))
          then mode else None
      | None =>
          match tc (cshift_ctx phi) (dshift_ctx Gamma) t None with
          | Some A => Some (TPath A (tm_dsubst1 d0 t) (tm_dsubst1 d1 t))
          | None => None
          end
      end
  | papp t r =>
      match tc phi Gamma t None with
      | Some (TPath A _ _) => finish phi Gamma (ty_dsubst1 r A) mode
      | Some TBool => if decide phi cbot then finish phi Gamma TBool mode else None
      | None => None
      end
  | com A r r' a t b =>
      if check_ty (cshift_ctx phi) (dshift_ctx Gamma) A &&
         ok (tc (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (Some A)) &&
         ok (tc phi Gamma b (Some (ty_dsubst1 r A))) &&
         conv_tm (a :: phi) Gamma (ty_dsubst1 r A) (tm_dsubst1 r t) b
      then finish phi Gamma (ty_dsubst1 r' A) mode else None
  | abort =>
      if decide phi cbot then
        match mode with
        | Some _ => mode
        | None => Some TBool
        end
      else None
  | tsplit a t b u =>
      if decide phi (cor a b) then
        match mode with
        | Some A =>
            if ok (tc (a :: phi) Gamma t mode) && ok (tc (b :: phi) Gamma u mode) &&
               conv_tm (b :: a :: phi) Gamma A t u
            then mode else None
        | None =>
            match tc (a :: phi) Gamma t None, tc (b :: phi) Gamma u None with
            | Some T1, Some T2 =>
                if split_ok_b phi Gamma a T1 b T2 &&
                   conv_tm (b :: a :: phi) Gamma (ty_split phi a T1 b T2) t u
                then Some (ty_split phi a T1 b T2) else None
            | _, _ => None
            end
        end
      else None
  end.

Definition infer phi Gamma t : option ty := tc phi Gamma t None.

Definition check phi Gamma t A : bool := ok (tc phi Gamma t (Some A)).
