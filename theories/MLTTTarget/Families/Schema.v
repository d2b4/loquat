(** The schema of inductive families of D5-Ind, generic over the terms:
    the three forms (a family's former Ind d ps is, its constructors
    Con d k ps xs and its eliminator Elim d ps P bs is t), declarations
    and signatures, and the types and terms that the rules compute from
    a declaration. A family is named by its position d in the
    signature. A declaration has a parameter telescope, an index
    telescope over it, and constructors, each a telescope of
    non-recursive arguments, then recursive arguments, whose domains
    and indices depend on the parameters and the non-recursive
    arguments only, and its return indices. The motive P is a term, a
    function of the indices and of an element of the family into a
    universe, so that substitution needs no arity from the signature;
    the types it gives are decoded by El, D5's universes being
    Tarski's.

    Source: Written here, following the scratch file Syntax.v of the
    experiment "Inductive families on a small system"
    (docs/experiments/inductive-families.md, as of its batch 6),
    variant (A), with the terms made a parameter, the motive's results
    decoded by El, and λ carrying its domain, as D5's does
    (docs/plans/d5-families.md, part (i1)).

    System: MLTTTarget (row D5-Ind). Layer: specification.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
Import ListNotations.

(** ** The three forms *)

(** [Ind d ps is]: the family [d] at parameters [ps] and indices [is]. *)
Class HasInd (term : Set) := hasInd : nat -> list term -> list term -> term.
(** [Con d k ps xs]: the constructor [k] of [d] at parameters [ps] and
    arguments [xs], the non-recursive ones first. *)
Class HasCon (term : Set) := hasCon : nat -> nat -> list term -> list term -> term.
(** [Elim d ps P bs is t]: [t], of the family [d] at [ps] and [is],
    eliminated into the motive [P], with one branch in [bs] for each
    constructor, a function of its arguments and of the induction
    hypotheses. *)
Class HasElim (term : Set) :=
  hasElim : nat -> list term -> term -> list term -> list term -> term -> term.

(** ** Declarations *)

(** A recursive argument, at indices [ix] and, if [dom] is [Some A],
    under a binder of type [A] (an infinitary argument, as W's). [A]
    lives under the parameters and the constructor's non-recursive
    arguments, [ix] under them and [A]'s binder when there is one. *)
Definition recarg (term : Set) : Set := option term * list term.

(** A constructor: its non-recursive arguments, a telescope under the
    parameters; its recursive arguments; and its return indices, under
    the parameters and the non-recursive arguments. *)
Record ctor (term : Set) : Set := {
  c_args : list term ;
  c_recs : list (recarg term) ;
  c_ret : list term }.

(** A declaration: its parameter types, each under the ones before;
    its index types, under the parameters and the indices before; and
    its constructors. *)
Record decl (term : Set) : Set := {
  d_pars : list term ;
  d_idx : list term ;
  d_ctors : list (ctor term) }.

(** A signature: declarations in order, the family [d] the [d]-th, each
    checked over the ones before it. *)
Definition fsig (term : Set) : Set := list (decl term).

Arguments c_args {term}. Arguments c_recs {term}. Arguments c_ret {term}.
Arguments d_pars {term}. Arguments d_idx {term}. Arguments d_ctors {term}.

(** [mapi f j l]: [f] applied to each element of [l] and its position,
    counted from [j]. *)
Fixpoint mapi {A B : Type} (f : nat -> A -> B) (j : nat) (l : list A) : list B :=
  match l with [] => [] | x :: l => f j x :: mapi f (S j) l end.

Section Schema.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
  `{Sort : HasSort term} `{El : HasEl term}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}.

(** ** Substitutions for telescopes *)

(** A default for [nth], never reached on well-formed data. *)
Definition fam_dflt : term := ids 0.

(** [lift_by n t]: [t] under [n] more binders. *)
Definition lift_by (n : nat) (t : term) : term := ren1 (fun i => n + i) t.

(** A substitution under one binder, and under [n]. *)
Definition up_subst (σ : nat -> term) : nat -> term :=
  scons (ids 0) (funcomp (ren1 shift) σ).

Fixpoint upn_subst (n : nat) (σ : nat -> term) : nat -> term :=
  match n with 0 => σ | S n => up_subst (upn_subst n σ) end.

(** [inst_from k ts]: the substitution that instantiates a telescope's
    variables by [ts], the last of [ts] for the variable 0, and maps
    the variables after them to those of the context, under [k] more
    binders. *)
Definition inst_from (k : nat) (ts : list term) : nat -> term :=
  fold_left (fun σ t => scons t σ) ts (fun i => ids (k + i)).

Definition inst (ts : list term) : nat -> term := inst_from 0 ts.

(** [inst_tele ps D]: the telescope [D], whose [j]-th entry lives under
    the parameters and the [j] entries before it, with the parameters
    instantiated by [ps]. *)
Definition inst_tele (ps : list term) (D : list term) : list term :=
  mapi (fun j A => subst1 (upn_subst j (inst ps)) A) 0 D.

(** ** Iterated forms *)

Definition Pis (D : list term) (B : term) : term := fold_right Prod B D.
Definition apps (t : term) (us : list term) : term := fold_left App us t.

(** [vars n]: the variables of a telescope of length [n], the first
    one outermost. *)
Definition vars (n : nat) : list term := map (fun i => ids (n - S i)) (seq 0 n).

(** ** The types and terms computed from a declaration *)

Section Decl.

Variables (d : nat) (D : decl term).

Let np := length (d_pars D).
Let ni := length (d_idx D).

(** The type of a recursive argument, under the parameters and the [n]
    non-recursive arguments. *)
Definition rec_ty (n : nat) (ra : recarg term) : term :=
  match ra with
  | (None, ix) => Ind d (map (lift_by n) (vars np)) ix
  | (Some A, ix) => Prod A (Ind d (map (lift_by (S n)) (vars np)) ix)
  end.

(** All of a constructor's arguments as a telescope under the
    parameters: the [r]-th recursive argument's type is lifted over
    the [r] before it. *)
Definition arg_tele (c : ctor term) : list term :=
  let n := length (c_args c) in
  c_args c ++ mapi (fun r ra => lift_by r (rec_ty n ra)) 0 (c_recs c).

(** The return indices at parameters [ps] and arguments [xs]. *)
Definition con_ret (c : ctor term) (ps xs : list term) : list term :=
  map (subst1 (inst (ps ++ firstn (length (c_args c)) xs))) (c_ret c).

(** The motive's type at parameters [ps] and level [l]: a function of
    the indices and of an element of the family at them, into the
    universe [U l]. *)
Definition motive_ty (ps : list term) (l : nat) : term :=
  Pis (inst_tele ps (d_idx D))
    (Prod (Ind d (map (lift_by ni) ps) (vars ni)) (Sort l)).

(** The type that the motive [P] gives at indices [is] and element
    [t]: the type of the eliminator. *)
Definition motive_at (P : term) (is : list term) (t : term) : term :=
  El (apps P (is ++ [t])).

(** The type of the induction hypothesis for the [r]-th recursive
    argument of a constructor with [n] non-recursive and [m] recursive
    arguments, under [Γ], the arguments and the [r] hypotheses before
    it, for the parameters [ps] and the motive [P] in [Γ]. The argument
    is the variable [m - 1] there, and [m] under an infinitary
    argument's binder. *)
Definition ih_ty (ps : list term) (P : term) (n m r : nat) (ra : recarg term) : term :=
  let w := m + r in
  match ra with
  | (None, ix) =>
      motive_at (lift_by (n + w) P)
        (map (fun t => lift_by w (subst1 (upn_subst n (inst ps)) t)) ix)
        (ids (m - 1))
  | (Some A, ix) =>
      Prod (lift_by w (subst1 (upn_subst n (inst ps)) A))
        (motive_at (lift_by (S (n + w)) P)
           (map (fun t => ren1 (up_ren (fun i => w + i))
                            (subst1 (upn_subst (S n) (inst ps)) t)) ix)
           (App (ids m) (ids 0)))
  end.

Definition ih_tele (ps : list term) (P : term) (c : ctor term) : list term :=
  mapi (ih_ty ps P (length (c_args c)) (length (c_recs c))) 0 (c_recs c).

(** The type of the branch for the constructor [k], [c]: a function of
    the constructor's arguments and of the induction hypotheses, into
    the motive at the constructor's return indices and the constructor
    applied to the arguments. *)
Definition branch_ty (ps : list term) (P : term) (k : nat) (c : ctor term) : term :=
  let n := length (c_args c) in
  let m := length (c_recs c) in
  Pis (inst_tele ps (arg_tele c))
    (Pis (ih_tele ps P c)
       (motive_at (lift_by (n + (m + m)) P)
          (map (fun t => lift_by (m + m) (subst1 (upn_subst n (inst ps)) t)) (c_ret c))
          (Con d k (map (lift_by (n + (m + m))) ps) (map (lift_by m) (vars (n + m)))))).

(** The induction hypotheses of the ι-rule, for the arguments [xs] of a
    constructor with [n] non-recursive arguments: the eliminator at
    each recursive argument, under the binder of an infinitary one. *)
Definition ih_val (ps : list term) (P : term) (bs : list term) (n : nat)
    (xs : list term) (r : nat) (ra : recarg term) : term :=
  let pre := ps ++ firstn n xs in
  let x := nth (n + r) xs fam_dflt in
  match ra with
  | (None, ix) => Elim d ps P bs (map (subst1 (inst pre)) ix) x
  | (Some A, ix) =>
      Lam (subst1 (inst pre) A)
        (Elim d (map (lift_by 1) ps) (lift_by 1 P) (map (lift_by 1) bs)
           (map (subst1 (up_subst (inst pre))) ix) (App (lift_by 1 x) (ids 0)))
  end.

Definition ih_vals (ps : list term) (P : term) (bs : list term) (c : ctor term)
    (xs : list term) : list term :=
  mapi (ih_val ps P bs (length (c_args c)) xs) 0 (c_recs c).

(** The right side of the ι-rule for the constructor [k], [c], at the
    arguments [xs]: its branch applied to them and to the induction
    hypotheses. *)
Definition iota_rhs (ps : list term) (P : term) (bs : list term) (k : nat)
    (c : ctor term) (xs : list term) : term :=
  apps (nth k bs fam_dflt) (xs ++ ih_vals ps P bs c xs).

End Decl.

(** ** Checks of the conventions *)

(** The variables of a telescope, the first outermost. *)
Example vars_two : vars 2 = [ids 1; ids 0].
Proof. reflexivity. Qed.

(** A telescope's instantiation: the last term for the variable 0,
    the context's variables after them. *)
Example inst_two (a b : term) :
  inst [a; b] 0 = b /\ inst [a; b] 1 = a /\ inst [a; b] 2 = ids 0.
Proof. repeat split. Qed.

(** The natural numbers as the family [0]: no parameters or indices,
    zero, and successor with one recursive argument. The successor's
    branch takes the predecessor, an element of the family, then the
    induction hypothesis, the motive at the predecessor (the variable
    0 under it), and returns the motive at the successor of the
    predecessor (the variable 1 under the hypothesis). *)
Example nat_succ_branch (P : term) :
  let succ := {| c_args := []; c_recs := [(None, [])]; c_ret := [] |} in
  let N := {| d_pars := []; d_idx := []; d_ctors := [] |} in
  branch_ty 0 N [] P 1 succ =
  Prod (subst1 (upn_subst 0 (inst [])) (lift_by 0 (Ind 0 [] [])))
    (Prod (El (apps (lift_by 1 P) [ids 0]))
       (El (apps (lift_by 2 P) [Con 0 1 [] [lift_by 1 (ids 0)]]))).
Proof. reflexivity. Qed.

End Schema.
