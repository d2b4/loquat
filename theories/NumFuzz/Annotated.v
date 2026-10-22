(** Annotated terms of NumFuzz, which its checker reads. An injection
    carries the summand it does not inhabit, and each eliminator that
    binds variables carries their types, as an abstraction already
    does; erasing the annotations gives a term of NumFuzz.Syntax. The
    annotated typing is NumFuzz's typing with each annotation the type
    its rule binds or injects into, and it holds of an annotated term
    exactly when NumFuzz's typing holds of its erasure, for some
    annotation.

    Source: Written here, for the annotations of the owner decision of
    2026-10-21 (docs/process/backlog.md), which extend those of the
    algorithmic rules of Kellison and Hsu (Numerical Fuzz: A Type
    System for Rounding Error Analysis, arXiv 2405.04612v2, §6.1,
    Fig. 10, p. 26) to injections and to the variables that
    eliminators bind; the typing rules are those of NumFuzz.Typing.

    System: NumFuzz. Layer: algorithms.
    Dependencies: NumFuzz.Syntax, NumFuzz.Typing, Fuzz.Grade,
    LibGrades.Grades, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibGrades Require Grades.
From Loquat.Fuzz Require Import Grade.
From Loquat.NumFuzz Require Import Syntax Typing.
Import ListNotations.

(** * Annotated terms *)

Section Terms.

Context {R Ops : Type}.

(** [ainl B v] injects into [TSum A B] and [ainr A v] into [TSum A B].
    [aletpair A B v e] binds variables of types [A] and [B];
    [acase A B v e f] binds one of type [A] in [e] and one of type [B]
    in [f]; [aletbox A], [aletbind A] and [aletin A] bind one of type
    [A]. *)
Inductive atm : Type :=
| avar : nat -> atm
| aunit : atm
| aconst : R -> atm
| awpair : atm -> atm -> atm
| atpair : atm -> atm -> atm
| ainl : ty -> atm -> atm
| ainr : ty -> atm -> atm
| alam : ty -> atm -> atm
| abox : grade -> atm -> atm
| arnd : atm -> atm
| aret : atm -> atm
| aapp : atm -> atm -> atm
| afst : atm -> atm
| asnd : atm -> atm
| aletpair : ty -> ty -> atm -> atm -> atm
| acase : ty -> ty -> atm -> atm -> atm -> atm
| aletbox : ty -> atm -> atm -> atm
| aletbind : ty -> atm -> atm -> atm
| aletin : ty -> atm -> atm -> atm
| aop : Ops -> atm -> atm.

Fixpoint erase (a : atm) : tm R Ops :=
  match a with
  | avar x => var x
  | aunit => unit
  | aconst k => const k
  | awpair v w => wpair (erase v) (erase w)
  | atpair v w => tpair (erase v) (erase w)
  | ainl _ v => inl (erase v)
  | ainr _ v => inr (erase v)
  | alam A e => lam A (erase e)
  | abox s v => box s (erase v)
  | arnd v => rnd (erase v)
  | aret v => ret (erase v)
  | aapp v w => app (erase v) (erase w)
  | afst v => fst (erase v)
  | asnd v => snd (erase v)
  | aletpair _ _ v e => letpair (erase v) (erase e)
  | acase _ _ v e f => case (erase v) (erase e) (erase f)
  | aletbox _ v e => letbox (erase v) (erase e)
  | aletbind _ e f => letbind (erase e) (erase f)
  | aletin _ e f => letin (erase e) (erase f)
  | aop o v => op o (erase v)
  end.

End Terms.

Arguments atm : clear implicits.

(** * Annotated typing *)

Section Typing.

Context {R Ops : Type}.
Variable op_ty : Ops -> ty.
Variable eps : grade.

Local Notation atm := (atm R Ops).
Local Notation has_type := (@has_type R Ops op_ty eps).

(** The rules of [has_type], with each annotation fixed by its rule
    and the values those of the erasure. *)
Inductive atyped (G : ctx) : vec -> atm -> ty -> Prop :=
| A_var g x A :
    nth_error G x = Some A -> gle gone (g x) ->
    atyped G g (avar x) A
| A_unit g :
    atyped G g aunit TUnit
| A_const g k :
    atyped G g (aconst k) TNum
| A_lam g A B e :
    atyped (A :: G) (vcons gone g) e B ->
    atyped G g (alam A e) (TArr A B)
| A_app g d A B v w :
    value (erase v) -> value (erase w) ->
    atyped G g v (TArr A B) -> atyped G d w A ->
    atyped G (vadd g d) (aapp v w) B
| A_wpair g A B v w :
    value (erase v) -> value (erase w) ->
    atyped G g v A -> atyped G g w B ->
    atyped G g (awpair v w) (TWith A B)
| A_fst g A B v :
    value (erase v) -> atyped G g v (TWith A B) ->
    atyped G g (afst v) A
| A_snd g A B v :
    value (erase v) -> atyped G g v (TWith A B) ->
    atyped G g (asnd v) B
| A_tpair g d A B v w :
    value (erase v) -> value (erase w) ->
    atyped G g v A -> atyped G d w B ->
    atyped G (vadd g d) (atpair v w) (TTensor A B)
| A_letpair g d s A B C v e :
    value (erase v) -> atyped G g v (TTensor A B) ->
    atyped (B :: A :: G) (vcons s (vcons s d)) e C ->
    atyped G (vadd (vscale s g) d) (aletpair A B v e) C
| A_inl g A B v :
    value (erase v) -> atyped G g v A ->
    atyped G g (ainl B v) (TSum A B)
| A_inr g A B v :
    value (erase v) -> atyped G g v B ->
    atyped G g (ainr A v) (TSum A B)
| A_case g d s A B C v e f :
    value (erase v) -> s <> gzero -> atyped G g v (TSum A B) ->
    atyped (A :: G) (vcons s d) e C ->
    atyped (B :: G) (vcons s d) f C ->
    atyped G (vadd (vscale s g) d) (acase A B v e f) C
| A_box g s A v :
    value (erase v) -> atyped G g v A ->
    atyped G (vscale s g) (abox s v) (TBang s A)
| A_letbox g d s t A C v e :
    value (erase v) -> atyped G g v (TBang s A) ->
    atyped (A :: G) (vcons (gmul t s) d) e C ->
    atyped G (vadd (vscale t g) d) (aletbox A v e) C
| A_let g d s A C e f :
    s <> gzero -> atyped G g e A ->
    atyped (A :: G) (vcons s d) f C ->
    atyped G (vadd (vscale s g) d) (aletin A e f) C
| A_sub g q r A e :
    atyped G g e (TMon q A) -> gle q r ->
    atyped G g e (TMon r A)
| A_ret g A v :
    value (erase v) -> atyped G g v A ->
    atyped G g (aret v) (TMon gzero A)
| A_rnd g v :
    value (erase v) -> atyped G g v TNum ->
    atyped G g (arnd v) (TMon eps TNum)
| A_bind g d s r q A B e f :
    atyped G g e (TMon r A) ->
    atyped (A :: G) (vcons s d) f (TMon q B) ->
    atyped G (vadd (vscale s g) d) (aletbind A e f)
      (TMon (gadd (gmul s r) q) B)
| A_op g o v :
    value (erase v) -> atyped G g v (op_ty o) ->
    atyped G g (aop o v) TNum
| A_weak g g' A e :
    atyped G g e A -> vle g g' ->
    atyped G g' e A.

(** * Erasure *)

(** An annotated typing is a typing of the erasure. *)
Theorem atyped_erase G g a A : atyped G g a A -> has_type G g (erase a) A.
Proof.
  induction 1; cbn; econstructor; eassumption.
Qed.

(** Every typing is the erasure of an annotated one. *)
Theorem typed_annotate G g e A : has_type G g e A ->
  exists a, erase a = e /\ atyped G g a A.
Proof.
  induction 1;
    repeat match goal with
    | IH : exists a, erase a = _ /\ _ |- _ =>
        let a := fresh "a" in
        destruct IH as (a & <- & IH)
    end.
  - eexists (avar _). split; [reflexivity | econstructor; eassumption].
  - eexists (aunit). split; [reflexivity | econstructor; eassumption].
  - eexists (aconst _). split; [reflexivity | econstructor; eassumption].
  - eexists (alam _ _). split; [reflexivity | econstructor; eassumption].
  - eexists (aapp _ _). split; [reflexivity | econstructor; eassumption].
  - eexists (awpair _ _). split; [reflexivity | econstructor; eassumption].
  - eexists (afst _). split; [reflexivity | econstructor; eassumption].
  - eexists (asnd _). split; [reflexivity | econstructor; eassumption].
  - eexists (atpair _ _). split; [reflexivity | econstructor; eassumption].
  - eexists (aletpair _ _ _ _).
    split; [reflexivity | econstructor; eassumption].
  - eexists (ainl _ _). split; [reflexivity | econstructor; eassumption].
  - eexists (ainr _ _). split; [reflexivity | econstructor; eassumption].
  - eexists (acase _ _ _ _ _).
    split; [reflexivity | econstructor; eassumption].
  - eexists (abox _ _). split; [reflexivity | econstructor; eassumption].
  - eexists (aletbox _ _ _). split; [reflexivity | econstructor; eassumption].
  - eexists (aletin _ _ _). split; [reflexivity | econstructor; eassumption].
  - eexists. split; [reflexivity | econstructor; eassumption].
  - eexists (aret _). split; [reflexivity | econstructor; eassumption].
  - eexists (arnd _). split; [reflexivity | econstructor; eassumption].
  - eexists (aletbind _ _ _). split; [reflexivity | econstructor; eassumption].
  - eexists (aop _ _). split; [reflexivity | econstructor; eassumption].
  - eexists. split; [reflexivity | econstructor; eassumption].
Qed.

(** * Examples *)

(** An injection names the summand it does not inhabit, so its type
    is read off the term. *)
Example inl_typed :
  atyped [] vzero (ainl TNum aunit) (TSum TUnit TNum).
Proof. repeat constructor. Qed.

Example lam_typed :
  atyped [] vzero (alam TNum (avar 0)) (TArr TNum TNum).
Proof. constructor. constructor; [reflexivity | apply le_refl]. Qed.

End Typing.
