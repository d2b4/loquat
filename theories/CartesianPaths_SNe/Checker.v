(** A bidirectional type checker for C1b-SNe: [check_ty] on types and
    [tc] on terms, by mutual recursion on fuel bounded by the size of
    the input.

    Source: Written here, for the rules of [Typing.v], after
    CartesianPaths.Checker (C1b) without cofibrations. One function
    [tc] infers a type ([mode] is [None]) or checks against one
    ([Some A]). Variables, booleans, [if] and path application are
    inferred and their type compared with an expected one by
    normalization (Decision.v); a path abstraction infers its endpoints
    from its body. Departures from C1b's checker:
    - The motive of [if] is a type of the context written under a
      binder, [ty_ren S C]; the checker recovers [C] by substituting
      any term for the bound variable and asks that renaming it back
      gives the motive. [C] is not a subterm of the [if], so the two
      functions recurse on fuel, and the entry points give more fuel
      than the size [weight] of the input; renaming keeps the size.
    - With no cofibrations, no type is accepted for a path abstraction
      or application but a path type.

    System: CartesianPaths_SNe. Layer: algorithms.
    Dependencies: CartesianPaths_SNe.Decision, CartesianPaths.SyntaxDec,
    CartesianPaths.SubstLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianPaths Require Import SyntaxDec SubstLaws.
From Loquat.CartesianPaths_SNe Require Export Decision.
Import ListNotations.

(** * Comparison by normalization *)

Definition conv_ty (Gamma : list ty) (A B : ty) : bool :=
  if ty_dec (normty Gamma A) (normty Gamma B) then true else false.

Definition conv_tm (Gamma : list ty) (A : ty) (t u : tm) : bool :=
  if tm_dec (norm Gamma A t) (norm Gamma A u) then true else false.

Lemma conv_ty_spec Gamma A B :
  wf_ty Gamma A -> wf_ty Gamma B -> conv_ty Gamma A B = true <-> ty_eq Gamma A B.
Proof.
  intros HA HB; rewrite (ty_eq_normty _ _ _ HA HB); unfold conv_ty.
  destruct (ty_dec _ _); split; congruence.
Qed.

Lemma conv_tm_spec Gamma A t u :
  has_ty Gamma t A -> has_ty Gamma u A -> conv_tm Gamma A t u = true <-> tm_eq Gamma t u A.
Proof.
  intros Ht Hu; rewrite (tm_eq_norm _ _ _ _ Ht Hu); unfold conv_tm.
  destruct (tm_dec _ _); split; congruence.
Qed.

(** * The motive of [if] *)

(** The type that a motive is the renaming of, if it is one. *)
Definition unshift (C : ty) : option ty :=
  if ty_dec (ty_ren S (ty_subst1 ttrue C)) C then Some (ty_subst1 ttrue C) else None.

Lemma unshift_spec C' C : unshift C' = Some C <-> C' = ty_ren S C.
Proof.
  assert (Hid : forall C, ty_subst1 ttrue (ty_ren S C) = C)
    by (intros; unfold ty_subst1; rewrite ty_subst_ren; apply ty_subst_id).
  unfold unshift; split.
  - destruct (ty_dec _ _) as [E | E]; intros H; [injection H as <-; easy | discriminate].
  - intros ->; rewrite Hid; destruct (ty_dec _ _); congruence.
Qed.

(** * Size *)

Fixpoint ty_weight (A : ty) : nat :=
  match A with
  | TBool => 1
  | TPath A a0 a1 => S (ty_weight A + tm_weight a0 + tm_weight a1)
  end
with tm_weight (t : tm) : nat :=
  match t with
  | var _ | ttrue | tfalse | abort => 1
  | tif C u v1 v2 => S (ty_weight C + tm_weight u + tm_weight v1 + tm_weight v2)
  | plam t => S (tm_weight t)
  | papp t _ => S (tm_weight t)
  | com A _ _ _ t b => S (ty_weight A + tm_weight t + tm_weight b)
  | tsplit _ t _ u => S (tm_weight t + tm_weight u)
  end.

Lemma weight_ren_all xi :
  (forall A, ty_weight (ty_ren xi A) = ty_weight A) /\
  (forall t, tm_weight (tm_ren xi t) = tm_weight t).
Proof.
  enough (H : (forall A xi, ty_weight (ty_ren xi A) = ty_weight A) /\
    (forall t xi, tm_weight (tm_ren xi t) = tm_weight t)) by (split; intros; apply H).
  apply ty_tm_mut; intros; simpl; auto.
Qed.

(** * The checker *)

Definition ok (o : option ty) : bool :=
  match o with
  | Some _ => true
  | None => false
  end.

(** A type [T] inferred for a term is the result, or checked equal to
    the expected type. *)
Definition finish (Gamma : list ty) (T : ty) (mode : option ty) : option ty :=
  match mode with
  | None => Some T
  | Some A => if conv_ty Gamma T A then Some A else None
  end.

Fixpoint check_ty_k (k : nat) (Gamma : list ty) (A : ty) {struct k} : bool :=
  match k with
  | 0 => false
  | S k =>
      match A with
      | TBool => true
      | TPath A a0 a1 =>
          check_ty_k k (dshift_ctx Gamma) A &&
          ok (tc_k k Gamma a0 (Some (ty_dsubst1 d0 A))) &&
          ok (tc_k k Gamma a1 (Some (ty_dsubst1 d1 A)))
      end
  end
with tc_k (k : nat) (Gamma : list ty) (t : tm) (mode : option ty) {struct k}
  : option ty :=
  match k with
  | 0 => None
  | S k =>
      match t with
      | var n =>
          match lookup Gamma n with
          | Some T => finish Gamma T mode
          | None => None
          end
      | ttrue | tfalse => finish Gamma TBool mode
      | tif C' u v1 v2 =>
          match unshift C' with
          | Some C =>
              if check_ty_k k Gamma C && ok (tc_k k Gamma u (Some TBool)) &&
                 ok (tc_k k Gamma v1 (Some C)) && ok (tc_k k Gamma v2 (Some C))
              then finish Gamma C mode else None
          | None => None
          end
      | plam t =>
          match mode with
          | Some (TPath A a0 a1) =>
              if ok (tc_k k (dshift_ctx Gamma) t (Some A)) &&
                 conv_tm Gamma (ty_dsubst1 d0 A) (tm_dsubst1 d0 t) a0 &&
                 conv_tm Gamma (ty_dsubst1 d1 A) (tm_dsubst1 d1 t) a1
              then mode else None
          | Some TBool => None
          | None =>
              match tc_k k (dshift_ctx Gamma) t None with
              | Some A => Some (TPath A (tm_dsubst1 d0 t) (tm_dsubst1 d1 t))
              | None => None
              end
          end
      | papp t r =>
          match tc_k k Gamma t None with
          | Some (TPath A _ _) => finish Gamma (ty_dsubst1 r A) mode
          | _ => None
          end
      | com _ _ _ _ _ _ | abort | tsplit _ _ _ _ => None
      end
  end.

Definition check_ty Gamma A : bool := check_ty_k (S (ty_weight A)) Gamma A.

Definition infer Gamma t : option ty := tc_k (S (tm_weight t)) Gamma t None.

Definition check Gamma t A : bool := ok (tc_k (S (tm_weight t)) Gamma t (Some A)).

(** * Examples *)

(** [(Λx.true) 0] infers [bool]. *)
Example infer_papp_refl : infer [] (papp refl_true d0) = Some TBool.
Proof. vm_compute; reflexivity. Qed.

(** [p x] checks against [bool], for [p] a path from [true] to [false]. *)
Example check_papp_var : check ctx_p (papp (var 0) (dvar 0)) TBool = true.
Proof. vm_compute; reflexivity. Qed.

(** An [if] whose motive mentions its bound variable is rejected. *)
Example infer_if_bound : infer [TBool] (tif (TPath TBool (var 0) (var 0)) ttrue ttrue ttrue) = None.
Proof. vm_compute; reflexivity. Qed.
