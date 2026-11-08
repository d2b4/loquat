(** The views of the cofibration hypotheses that C4's checker reads
    the head of a type under: absurd ones, or pointed ones, which
    entail the equations of a face that unification solves, found by
    searching the faces of their disjunctive normal form
    ([find_point]); for [glue] and [unglue] at a cofibration, pointed
    ones only when they do not entail it ([glue_view]). No hypotheses
    are pointed, at the empty face. What holds under absurd hypotheses
    and under pointed ones holds under either ([by_head], [by_glue]).
    Part (e3e1) of C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, following C3's Checker.v (CartesianCircle),
    its [decisiveb], with hypotheses read through a face's unifier
    (CheckerPointed.v) rather than as prime.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Decision.
Import ListNotations.

(** * Views of the hypotheses *)

(** A face of the hypotheses that unification solves, whose equations
    they entail: the premises of the cases under pointed hypotheses. *)
Definition point (phi : list cof) : Type :=
  {F : list eqn & {theta : nat -> dim |
    In F (choices (map nf phi)) /\ solve dvar F = Some theta /\ forall e, In e F -> entails phi (eqc e)}}.

(** The first such face among a list of faces. *)
Fixpoint find_in (phi : list cof) (l : list (list eqn)) :
  option {F : list eqn & {theta : nat -> dim |
    In F l /\ solve dvar F = Some theta /\ forall e, In e F -> entails phi (eqc e)}}.
Proof.
  destruct l as [| F l]; [exact None |].
  pose (next := option_map (fun p : {F : list eqn & {theta : nat -> dim |
    In F l /\ solve dvar F = Some theta /\ forall e, In e F -> entails phi (eqc e)}} =>
      let (F', q) := p in let (theta, H) := q in
      existT _ F' (exist _ theta (conj (in_cons F F' l (proj1 H)) (proj2 H)))) (find_in phi l)).
  destruct (solve dvar F) as [theta |] eqn:Hs; [| exact next].
  destruct (forallb (fun e => decide phi (eqc e)) F) eqn:Hf; [| exact next].
  apply Some; exists F, theta; split; [exact (in_eq F l) | split; [exact Hs |]].
  intros e He; exact (decide_sound _ _ (proj1 (forallb_forall _ F) Hf e He)).
Defined. (* computes: a search, run by reduction *)

Definition find_point (phi : list cof) : option (point phi) := find_in phi (choices (map nf phi)).

(** Hypotheses under which a term that reads the head of a type is
    decided: absurd ones, or pointed ones. *)
Definition head_view (phi : list cof) : option (entails phi cbot + point phi) :=
  match entails_dec phi cbot with
  | left Hb => Some (inl Hb)
  | right _ => option_map inr (find_point phi)
  end.

(** Hypotheses under which [glue] and [unglue] at [a] are decided:
    absurd ones, or pointed ones that do not entail [a]. *)
Definition glue_view (phi : list cof) (a : cof) : option (entails phi cbot + (point phi * ~ entails phi a)) :=
  match head_view phi with
  | Some (inl Hb) => Some (inl Hb)
  | Some (inr p) => match entails_dec phi a with left _ => None | right Na => Some (inr (p, Na)) end
  | None => None
  end.

Definition headb phi : bool := if head_view phi then true else false.

Definition glueb phi a : bool := if glue_view phi a then true else false.

(** The value of an option known to hold one. *)
Definition of_some {A} (o : option A) : (if o then true else false) = true -> A :=
  match o with Some x => fun _ => x | None => fun H => False_rect _ (diff_false_true H) end.

(** What holds under absurd hypotheses and under pointed ones holds
    under hypotheses that are either. *)
Definition by_head (P : list cof -> Type) (Pa : forall phi, entails phi cbot -> P phi)
  (Pp : forall phi F theta, In F (choices (map nf phi)) -> solve dvar F = Some theta ->
    (forall e, In e F -> entails phi (eqc e)) -> P phi) phi (v : entails phi cbot + point phi) : P phi :=
  match v with
  | inl Hb => Pa phi Hb
  | inr (existT _ F (exist _ theta H)) => Pp phi F theta (proj1 H) (proj1 (proj2 H)) (proj2 (proj2 H))
  end.

Definition by_glue (a : cof) (P : list cof -> Type) (Pa : forall phi, entails phi cbot -> P phi)
  (Pp : forall phi F theta, In F (choices (map nf phi)) -> solve dvar F = Some theta ->
    (forall e, In e F -> entails phi (eqc e)) -> ~ entails phi a -> P phi) phi
  (v : entails phi cbot + (point phi * ~ entails phi a)) : P phi :=
  match v with
  | inl Hb => Pa phi Hb
  | inr (existT _ F (exist _ theta H), Na) => Pp phi F theta (proj1 H) (proj1 (proj2 H)) (proj2 (proj2 H)) Na
  end.

(** * Examples *)

(** No hypotheses are pointed, and so is a face; a disjunction of two
    faces is neither pointed nor absurd. *)
Example headb_nil : headb [] = true.
Proof. vm_compute; reflexivity. Qed.

Example headb_face : headb [ceq (dvar 0) d0] = true.
Proof. vm_compute; reflexivity. Qed.

Example headb_split : headb [cor (ceq (dvar 0) d0) (ceq (dvar 0) d1)] = false.
Proof. vm_compute; reflexivity. Qed.

(** A [glue] whose cofibration holds is not in the fragment. *)
Example glueb_holds : glueb [] (ceq d0 d0) = false.
Proof. vm_compute; reflexivity. Qed.
