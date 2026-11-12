(** Typing and reduction for classical processes. A context gives each
    channel a session type when the process holds that endpoint and
    [None] otherwise; it is a total function, so renaming a process
    renames its context pointwise. A process uses every endpoint it
    holds. Reduction is top-level cut reduction: the principal
    reductions communicate on the channel of a cut, the commuting
    conversions bring an action on another channel out of a cut, and a
    symmetry rule lets either side of a cut act first.

    Source: Written here, following the typing and the cut reductions
    of Wadler (Propositions as Sessions, JFP 24(2-3), 2014, the version
    read; first at ICFP 2012): the rules of Fig. 1, p. 391, the
    symmetry of cut of Fig. 2, p. 392, the principal reductions of
    Fig. 3, p. 395, and the commuting conversions of Figs. 4 and 5,
    pp. 403-404, with one-sided sequents read as contexts of endpoints;
    the context splitting is that of `Linear/Typing.v`, pointwise on
    functions. Of Fig. 2's equivalences only (Swap) is stated, as a
    rule of reduction; (Assoc) and the closure of reduction under the
    equivalences (§3.7, p. 402) are not. The congruence rules for cuts
    (p. 403) are one rule, on the left, with (Swap) for the right. The
    principal reduction at [Tensor] nests its two cuts the other way
    from Fig. 3's (β⊗⅋), cutting the sent channel innermost; (Swap) and
    (Assoc) relate the two.

    System: Session. Layer: specification.

    License: MIT. *)

From Stdlib Require Import Arith Relations.
From Loquat.Session Require Import Syntax.

(** * Contexts *)

Definition ctx := nat -> option sty.

Definition cnil : ctx := fun _ => None.

Definition scons (a : option sty) (G : ctx) : ctx :=
  fun x => match x with 0 => a | S n => G n end.

(** [upd G x a] changes the entry of [x] to [a]. *)
Definition upd (G : ctx) (x : nat) (a : option sty) : ctx :=
  fun y => if y =? x then a else G y.

Definition empty (G : ctx) : Prop := forall x, G x = None.

(** [split G G1 G2]: each endpoint of [G] goes to exactly one of [G1]
    and [G2]. *)
Definition split (G G1 G2 : ctx) : Prop := forall x,
  (G1 x = G x /\ G2 x = None) \/ (G1 x = None /\ G2 x = G x).

(** * Typing *)

Inductive proc_ok : ctx -> proc -> Prop :=
| T_close G x :
    G x = Some One -> empty (upd G x None) ->
    proc_ok G (close x)
| T_wait G x P :
    G x = Some Bot -> proc_ok (upd G x None) P ->
    proc_ok G (wait x P)
| T_send G G1 G2 x A B P Q :
    G x = Some (Tensor A B) -> split (upd G x None) G1 G2 ->
    proc_ok (scons (Some A) G1) P -> proc_ok (upd G2 x (Some B)) Q ->
    proc_ok G (send x P Q)
| T_recv G x A B P :
    G x = Some (Par A B) ->
    proc_ok (scons (Some A) (upd G x (Some B))) P ->
    proc_ok G (recv x P)
| T_selL G x A B P :
    G x = Some (Plus A B) -> proc_ok (upd G x (Some A)) P ->
    proc_ok G (selL x P)
| T_selR G x A B P :
    G x = Some (Plus A B) -> proc_ok (upd G x (Some B)) P ->
    proc_ok G (selR x P)
| T_offer G x A B P Q :
    G x = Some (With A B) ->
    proc_ok (upd G x (Some A)) P -> proc_ok (upd G x (Some B)) Q ->
    proc_ok G (offer x P Q)
| T_cut G G1 G2 A P Q :
    split G G1 G2 ->
    proc_ok (scons (Some A) G1) P -> proc_ok (scons (Some (dual A)) G2) Q ->
    proc_ok G (cut A P Q).

(** * Reduction *)

(** The channel of a cut is index 0 on both sides. The side conditions
    of the two commuting conversions for [send] say which continuation
    holds that channel. *)
Inductive step : proc -> proc -> Prop :=
| S_close Q :
    step (cut One (close 0) (wait 0 Q)) (ren pred Q)
| S_send A B P Q R :
    step (cut (Tensor A B) (send 0 P Q) (recv 0 R)) (cut B Q (cut A P R))
| S_selL A B P Q R :
    step (cut (Plus A B) (selL 0 P) (offer 0 Q R)) (cut A P Q)
| S_selR A B P Q R :
    step (cut (Plus A B) (selR 0 P) (offer 0 Q R)) (cut B P R)
| C_wait A x P Q :
    step (cut A (wait (S x) P) Q) (wait x (cut A P Q))
| C_send_r A x P P' Q :
    occurs 1 P = false ->
    step (cut A (send (S x) P P') Q)
      (send x (ren (up_ren pred) P) (cut A P' Q))
| C_send_l A x P P' Q :
    occurs 0 P' = false ->
    step (cut A (send (S x) P P') Q)
      (send x (cut A (ren swap P) (ren (up_ren S) Q)) (ren pred P'))
| C_recv A x P Q :
    step (cut A (recv (S x) P) Q)
      (recv x (cut A (ren swap P) (ren (up_ren S) Q)))
| C_selL A x P Q :
    step (cut A (selL (S x) P) Q) (selL x (cut A P Q))
| C_selR A x P Q :
    step (cut A (selR (S x) P) Q) (selR x (cut A P Q))
| C_offer A x P P' Q :
    step (cut A (offer (S x) P P') Q) (offer x (cut A P Q) (cut A P' Q))
| S_cut A P P' Q :
    step P P' -> step (cut A P Q) (cut A P' Q)
| S_sym A P Q R :
    step (cut (dual A) Q P) R -> step (cut A P Q) R.

Definition steps : proc -> proc -> Prop := clos_refl_trans_1n proc step.

(** * Examples *)

(** With a free endpoint of type [One] at index 0, a channel is closed
    on one side of a cut and awaited on the other. *)
Definition ping : proc := cut One (close 0) (wait 0 (close 1)).

Example ping_typed : proc_ok (scons (Some One) cnil) ping.
Proof.
  apply (T_cut _ cnil (scons (Some One) cnil)).
  - intros [|x]; [right | left]; split; reflexivity.
  - apply T_close; [reflexivity |]. intros [|x]; reflexivity.
  - apply T_wait; [reflexivity |].
    apply T_close; [reflexivity |]. intros [|[|x]]; reflexivity.
Qed.

Example ping_steps : steps ping (close 0).
Proof. econstructor 2; [apply S_close | constructor]. Qed.

(** A channel of type [One] is sent and both ends are closed. *)
Definition pass : proc :=
  cut (Tensor One One) (send 0 (close 0) (close 0))
    (recv 0 (wait 0 (wait 1 (close 2)))).

Example pass_typed : proc_ok (scons (Some One) cnil) pass.
Proof.
  apply (T_cut _ cnil (scons (Some One) cnil)).
  - intros [|x]; [right | left]; split; reflexivity.
  - apply (T_send _ cnil cnil 0 One One).
    + reflexivity.
    + intros [|x]; left; split; reflexivity.
    + apply T_close; [reflexivity |]. intros [|x]; reflexivity.
    + apply T_close; [reflexivity |]. intros [|x]; reflexivity.
  - eapply T_recv; [reflexivity |].
    apply T_wait; [reflexivity |]. apply T_wait; [reflexivity |].
    apply T_close; [reflexivity |]. intros [|[|[|x]]]; reflexivity.
Qed.

(** An endpoint that is held must be used. *)
Example unused_untyped : ~ proc_ok (scons (Some One) cnil) (close 1).
Proof.
  intros H. inversion H; subst. discriminate.
Qed.
