(** A type checker for C4-SNe: [check_ty] on types and [infer] on
    terms, by mutual recursion on fuel bounded by the size of the
    input, with [check] comparing an inferred type with an expected
    one by normalization (Decision.v).

    Source: Written here, for the rules of [Typing.v], after
    CartesianPaths_SNe.Checker (C1b-SNe). Departures from C1b-SNe's
    checker:
    - Every term's type is inferred, a path abstraction's from its
      body, with the endpoints its body takes; checking compares the
      inferred type with the expected one. With [TEl], a type equal to
      a path type need not be one, so C1b-SNe's checking of a path
      abstraction against the type's parts does not carry over.
    - The type of the function of a path application is read through
      its normal form ([normty]), a path type when the function is
      typed, since a path type normalizes to one (NormLaws.v), and not
      through its head.
    - Types are also the universe [TU 0] and decodings, and terms the
      codes [cbool 0] and [cpath], as [Typing.v] has them.

    System: CartesianUniverses_SNe. Layer: algorithms.
    Dependencies: CartesianUniverses_SNe.Decision,
    CartesianUniverses.SyntaxDec, CartesianUniverses.SubstLaws,
    CartesianUniverses.SyntaxLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool PeanoNat.
From Loquat.CartesianUniverses Require Import SyntaxDec SubstLaws SyntaxLaws.
From Loquat.CartesianUniverses_SNe Require Export Decision.
Import ListNotations.

(** * Variables *)

(** The type of variable [n] in [Γ], as [in_ctx] gives it. *)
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

(** * Comparison by normalization *)

Definition conv_ty (Gamma : list ty) (A B : ty) : bool :=
  if ty_dec (normty Gamma A) (normty Gamma B) then true else false.

Lemma conv_ty_spec Gamma A B :
  wf_ty Gamma A -> wf_ty Gamma B -> conv_ty Gamma A B = true <-> ty_eq Gamma A B.
Proof.
  intros HA HB; rewrite (ty_eq_normty _ _ _ HA HB); unfold conv_ty.
  destruct (ty_dec _ _); split; congruence.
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
  | TPath A a0 a1 => S (ty_weight A + tm_weight a0 + tm_weight a1)
  | TEl a => S (tm_weight a)
  | _ => 1
  end
with tm_weight (t : tm) : nat :=
  match t with
  | tif C u v1 v2 => S (ty_weight C + tm_weight u + tm_weight v1 + tm_weight v2)
  | plam t => S (tm_weight t)
  | papp t _ => S (tm_weight t)
  | cpath a a0 a1 => S (tm_weight a + tm_weight a0 + tm_weight a1)
  | _ => 1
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

(** An inferred type [o], checked equal to [A]. *)
Definition against (Gamma : list ty) (o : option ty) (A : ty) : bool :=
  match o with
  | Some T => conv_ty Gamma T A
  | None => false
  end.

Fixpoint check_ty_k (k : nat) (Gamma : list ty) (A : ty) {struct k} : bool :=
  match k with
  | 0 => false
  | S k =>
      match A with
      | TBool => true
      | TPath A a0 a1 =>
          check_ty_k k (dshift_ctx Gamma) A &&
          against Gamma (infer_k k Gamma a0) (ty_dsubst1 d0 A) &&
          against Gamma (infer_k k Gamma a1) (ty_dsubst1 d1 A)
      | TU l => Nat.eqb l 0
      | TEl a => against Gamma (infer_k k Gamma a) (TU 0)
      | _ => false
      end
  end
with infer_k (k : nat) (Gamma : list ty) (t : tm) {struct k} : option ty :=
  match k with
  | 0 => None
  | S k =>
      match t with
      | var n => lookup Gamma n
      | ttrue | tfalse => Some TBool
      | tif C' u v1 v2 =>
          match unshift C' with
          | Some C =>
              if check_ty_k k Gamma C && against Gamma (infer_k k Gamma u) TBool &&
                 against Gamma (infer_k k Gamma v1) C && against Gamma (infer_k k Gamma v2) C
              then Some C else None
          | None => None
          end
      | plam t =>
          match infer_k k (dshift_ctx Gamma) t with
          | Some A => Some (TPath A (tm_dsubst1 d0 t) (tm_dsubst1 d1 t))
          | None => None
          end
      | papp t r =>
          match infer_k k Gamma t with
          | Some T =>
              match normty Gamma T with
              | TPath A _ _ => Some (ty_dsubst1 r A)
              | _ => None
              end
          | None => None
          end
      | cbool l => if Nat.eqb l 0 then Some (TU 0) else None
      | cpath a a0 a1 =>
          if against (dshift_ctx Gamma) (infer_k k (dshift_ctx Gamma) a) (TU 0) &&
             against Gamma (infer_k k Gamma a0) (TEl (tm_dsubst1 d0 a)) &&
             against Gamma (infer_k k Gamma a1) (TEl (tm_dsubst1 d1 a))
          then Some (TU 0) else None
      | _ => None
      end
  end.

Definition check_ty Gamma A : bool := check_ty_k (S (ty_weight A)) Gamma A.

Definition infer Gamma t : option ty := infer_k (S (tm_weight t)) Gamma t.

Definition check Gamma t A : bool := against Gamma (infer Gamma t) A.

(** * Examples *)

(** [p x] is a code: its type, the line of [p]'s type at [x], is the
    universe. *)
Example infer_papp_var :
  infer ctx_p (papp (var 0) (dvar 0)) = Some (TU 0).
Proof. vm_compute; reflexivity. Qed.

(** [Λx.true] checks against the decoding of the code of the type of
    paths from [true] to [true], to which its inferred type is equal. *)
Example check_refl_El :
  check ctx_p (plam ttrue) (TEl (cpath (cbool 0) ttrue ttrue)) = true.
Proof. vm_compute; reflexivity. Qed.

(** An [if] whose motive mentions its bound variable is rejected. *)
Example infer_if_bound :
  infer [TBool] (tif (TPath TBool (var 0) (var 0)) ttrue ttrue ttrue) = None.
Proof. vm_compute; reflexivity. Qed.
