(** Typing with resource bounds and cost-labelled reduction for the
    first-order language of amortized resource analysis. [has_type G t
    A q] says that evaluating [t] costs at most [q] plus the potential
    of the values bound in [G]; constructing a list cell pays its
    potential, and taking it apart returns it.

    Source: Written here, following the type system with linear
    potential of Hofmann and Jost (Static Prediction of Heap Space Usage
    for First-Order Functional Programs, POPL 2003, cited from memory,
    without locator) as presented by Hoffmann, Aehlig and Hofmann
    (Multivariate Amortized Resource Analysis, POPL 2011, preprint of
    2010-11-08, §2, p. 2, and the type rules of §6): contexts split by
    sharing the potential of each variable, a resource bound per
    judgment, and a signature giving each function an annotated type.
    The bound is a single number, since the language has no rule that
    returns resources other than through potential.

    System: AARA. Layer: specification.
    Dependencies: AARA.Syntax, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.AARA Require Import Syntax.
Import ListNotations.

(** * Sharing and splitting *)

(** [share A A1 A2]: [A1] and [A2] have the shape of [A], and their
    potentials add up to that of [A]. *)
Inductive share : ty -> ty -> ty -> Prop :=
| sh_unit : share TUnit TUnit TUnit
| sh_bool : share TBool TBool TBool
| sh_pair A B A1 A2 B1 B2 :
    share A A1 A2 -> share B B1 B2 ->
    share (TPair A B) (TPair A1 B1) (TPair A2 B2)
| sh_list p p1 p2 A A1 A2 :
    p = p1 + p2 -> share A A1 A2 ->
    share (TList p A) (TList p1 A1) (TList p2 A2).

Definition ctx := list ty.

(** [split G G1 G2]: each variable of [G] is shared between [G1] and
    [G2]. *)
Inductive split : ctx -> ctx -> ctx -> Prop :=
| sp_nil : split [] [] []
| sp_cons A A1 A2 G G1 G2 :
    share A A1 A2 -> split G G1 G2 -> split (A :: G) (A1 :: G1) (A2 :: G2).

(** * Signatures *)

(** A function takes an [fdom], returns an [fcod] and costs at most
    [fcost] plus the potential of its argument; its body has the
    argument as index 0. *)
Record fdecl : Type := {
  fdom : ty;
  fcod : ty;
  fcost : nat;
  fbody : tm
}.

Section Typing.
Variable sig : nat -> fdecl.

(** * Typing *)

(** Variables are affine: a variable may go unused, and its potential
    is then lost. *)
Inductive has_type : ctx -> tm -> ty -> nat -> Prop :=
| T_var G x A :
    nth_error G x = Some A -> has_type G (var x) A 0
| T_unit G : has_type G unit TUnit 0
| T_tt G : has_type G tt TBool 0
| T_ff G : has_type G ff TBool 0
| T_pair G G1 G2 A B t u q1 q2 :
    split G G1 G2 -> has_type G1 t A q1 -> has_type G2 u B q2 ->
    has_type G (pair t u) (TPair A B) (q1 + q2)
| T_nil G p A : has_type G nil (TList p A) 0
| T_cons G G1 G2 p A t u q1 q2 :
    split G G1 G2 -> has_type G1 t A q1 -> has_type G2 u (TList p A) q2 ->
    has_type G (cons t u) (TList p A) (q1 + q2 + p)
| T_ite G G1 G2 B c t e q1 q2 :
    split G G1 G2 -> has_type G1 c TBool q1 ->
    has_type G2 t B q2 -> has_type G2 e B q2 ->
    has_type G (ite c t e) B (q1 + q2)
| T_matchp G G1 G2 A B C t u q1 q2 :
    split G G1 G2 -> has_type G1 t (TPair A B) q1 ->
    has_type (B :: A :: G2) u C q2 ->
    has_type G (matchp A B t u) C (q1 + q2)
| T_matchl G G1 G2 p A C t u v q1 q2 :
    split G G1 G2 -> has_type G1 t (TList p A) q1 ->
    has_type G2 u C q2 -> has_type (TList p A :: A :: G2) v C (q2 + p) ->
    has_type G (matchl p A t u v) C (q1 + q2)
| T_let G G1 G2 A B t u q1 q2 :
    split G G1 G2 -> has_type G1 t A q1 -> has_type (A :: G2) u B q2 ->
    has_type G (letin A t u) B (q1 + q2)
| T_call G f t q :
    has_type G t (fdom (sig f)) q ->
    has_type G (call f t) (fcod (sig f)) (q + fcost (sig f))
| T_tick G n : has_type G (tick n) TUnit n
| T_sub G t A q q' :
    has_type G t A q -> q <= q' -> has_type G t A q'.

(** Every body has its declared type. *)
Definition sig_ok : Prop :=
  forall f, has_type [fdom (sig f)] (fbody (sig f)) (fcod (sig f))
    (fcost (sig f)).

(** * Values and reduction *)

Inductive value : tm -> Prop :=
| v_unit : value unit
| v_tt : value tt
| v_ff : value ff
| v_pair v w : value v -> value w -> value (pair v w)
| v_nil : value nil
| v_cons v w : value v -> value w -> value (cons v w).

(** [step n t t']: one call-by-value step that costs [n]. Only [tick]
    costs anything. *)
Inductive step : nat -> tm -> tm -> Prop :=
| S_pair1 n t t' u : step n t t' -> step n (pair t u) (pair t' u)
| S_pair2 n v u u' : value v -> step n u u' -> step n (pair v u) (pair v u')
| S_cons1 n t t' u : step n t t' -> step n (cons t u) (cons t' u)
| S_cons2 n v u u' : value v -> step n u u' -> step n (cons v u) (cons v u')
| S_ite n c c' t e : step n c c' -> step n (ite c t e) (ite c' t e)
| S_ite_tt t e : step 0 (ite tt t e) t
| S_ite_ff t e : step 0 (ite ff t e) e
| S_matchp n A B t t' u :
    step n t t' -> step n (matchp A B t u) (matchp A B t' u)
| S_matchp_pair A B v w u :
    value v -> value w ->
    step 0 (matchp A B (pair v w) u) (subst1 v (subst1 w u))
| S_matchl n p A t t' u e :
    step n t t' -> step n (matchl p A t u e) (matchl p A t' u e)
| S_matchl_nil p A u e : step 0 (matchl p A nil u e) u
| S_matchl_cons p A v w u e :
    value v -> value w ->
    step 0 (matchl p A (cons v w) u e) (subst1 v (subst1 w e))
| S_let n A t t' u : step n t t' -> step n (letin A t u) (letin A t' u)
| S_let_val A v u : value v -> step 0 (letin A v u) (subst1 v u)
| S_call n f t t' : step n t t' -> step n (call f t) (call f t')
| S_call_val f v : value v -> step 0 (call f v) (subst1 v (fbody (sig f)))
| S_tick n : step n (tick n) unit.

(** [steps n t t']: some steps that cost [n] in all. *)
Inductive steps : nat -> tm -> tm -> Prop :=
| steps_refl t : steps 0 t t
| steps_step n m t t' t'' :
    step n t t' -> steps m t' t'' -> steps (n + m) t t''.

End Typing.

(** * Example *)

(** [walk] costs one for each element of its argument, so it takes
    lists with one unit of potential per element. *)
Definition walk_body : tm :=
  matchl 1 TUnit (var 0) unit (letin TUnit (tick 1) (call 0 (var 1))).

Definition walk_sig (f : nat) : fdecl :=
  {| fdom := TList 1 TUnit; fcod := TUnit; fcost := 0; fbody := walk_body |}.

Lemma share_zero_list : share (TList 1 TUnit) (TList 1 TUnit) (TList 0 TUnit).
Proof. constructor; [reflexivity | constructor]. Qed.

Example walk_sig_ok : sig_ok walk_sig.
Proof.
  intros f. simpl. unfold walk_body.
  apply (T_matchl _ _ [TList 1 TUnit] [TList 0 TUnit] 1 TUnit TUnit _ _ _ 0 0).
  - repeat constructor.
  - repeat constructor.
  - constructor.
  - apply (T_let _ _ [TList 0 TUnit; TUnit; TList 0 TUnit]
             [TList 1 TUnit; TUnit; TList 0 TUnit] TUnit TUnit _ _ 1 0).
    + apply sp_cons; [apply (sh_list 1 0 1); [reflexivity | constructor] |].
      repeat constructor.
    + constructor.
    + apply (T_call walk_sig _ 0 (var 1) 0). constructor. reflexivity.
Qed.

Definition two_units : tm := cons unit (cons unit nil).

Example walk_steps : steps walk_sig 2 (call 0 two_units) unit.
Proof.
  unfold two_units.
  eapply (steps_step _ 0 2); [apply S_call_val; repeat constructor | cbn].
  eapply (steps_step _ 0 2); [apply S_matchl_cons; repeat constructor | cbn].
  eapply (steps_step _ 1 1); [apply S_let, S_tick | cbn].
  eapply (steps_step _ 0 1); [apply S_let_val; constructor | cbn].
  eapply (steps_step _ 0 1); [apply S_call_val; repeat constructor | cbn].
  eapply (steps_step _ 0 1); [apply S_matchl_cons; repeat constructor | cbn].
  eapply (steps_step _ 1 0); [apply S_let, S_tick | cbn].
  eapply (steps_step _ 0 0); [apply S_let_val; constructor | cbn].
  eapply (steps_step _ 0 0); [apply S_call_val; repeat constructor | cbn].
  eapply (steps_step _ 0 0); [apply S_matchl_nil | constructor].
Qed.
