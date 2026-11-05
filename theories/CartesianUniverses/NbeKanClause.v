(** The Kan clause of C4's completeness model and the notions it
    reads, stated before the relations (NbePer.v), so that the relation
    at a universe can ask the clause of its computations (C4's Norm,
    part (n3d8g7c5b2b1), docs/plans/c4-norm.md): regular computations
    and environments ([creg], [cereg]), equal computations
    ([comp_eq]), similar computations ([csim]), a composition's tube
    at a stage ([ctube]), the Kan predicate over a family of derivations
    ([eper], [ckan_rel]), computations with the same meaning
    ([csame]), and the clause ([ukan]). The definitions are moved here
    unchanged from NbePer.v, NbeRegular.v, NbeSimClo.v, NbeComStage.v,
    NbeKanRel.v and NbeKanCode.v, whose lemmas about them stay there.
    Part (n3d8g7c5b2b2a) adds cofinal readings to [csame], so that the
    clause moves along computations each below the other ([ukan_cof]),
    as the relation at a universe does, and states the move along
    computations of the same meaning that its other laws, beside
    [unat]'s, use ([ukan_csame]).
    Part (n3d8h1b) states the clause stage by stage, at the decodings
    of the codes a computation reads ([ukel], by the decision of
    2026-11-05 on how gluing at a universe gets the clause), at every
    closure related to a code's by [clsame], so that its laws, proved
    beside [ukan]'s, need nothing of [E]; it moves here the notions it
    reads, unchanged: the codes a computation reads ([ccode],
    [ccode_env]) from NbePer.v, [ceenv] from NbeRegular.v, [ccof] and
    [cenv_cof] from NbeCofReadings.v, [cclo_sim] from NbeSimClo.v, and
    the environment of the abstraction ([abs_env]) from NbeComEl.v.

    Source: Written here, for C4's relations; [creg], [cereg],
    [comp_eq], [csim] and [ctube] follow C3's definitions of those
    names (CartesianCircle), and the rest has no counterpart in C3's
    universe-free model.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.StageLaws,
    CartesianUniverses.Computations, CartesianUniverses.Similarity,
    CartesianUniverses.Abstraction, CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianUniverses Require Import Abstraction.
From Loquat.CartesianUniverses Require Export StageLaws Computations Similarity.

(** * Regularity and equality of computations *)

(** A computation is regular when it is monotone in the fuel and at
    each fuel reads pointwise equal stages alike (StageLaws.v). *)
Definition creg (c : comp) : Prop := cmono c /\ forall m, vrel (c m) (c m).

Definition cereg (rho : cenv) : Prop := forall k, creg (rho k).

Definition comp_eq (c d : comp) : Prop := forall m sigma, req (c m sigma) (d m sigma).

Definition csim (c d : comp) : Prop := forall m, vsim (c m) (d m).

(** * The codes a computation reads *)

(** The environment of a reading that is a code, and [vbot] for any
    other reading. *)
Definition rd_cenv (a : rd) : nat -> val :=
  match a with RCode _ rho _ => rho | _ => fun _ => vbot end.

(** The environment of the codes that [c] reads at the stage [σ], fuel
    by fuel. *)
Definition ccode_env (c : comp) (sigma : stage) : cenv := fun k m => rd_cenv (c m sigma) k.

(** [c] reads at the stage [σ], at some fuel, a code whose decoding is
    [A] at the stage [δ]. *)
Definition ccode (c : comp) (sigma : stage) (A : ty) (delta : stage) : Prop :=
  exists m rho, c m sigma = RCode A rho delta.

(** * Relations of environments and closures *)

(** Pointwise equal environments. *)
Definition ceenv (rho rho' : cenv) : Prop := forall k, comp_eq (rho k) (rho' k).

(** Cofinally equivalent computations and environments. *)
Definition ccof (c d : comp) : Prop := cle c d /\ cle d c.
Definition cenv_cof (rho rho' : cenv) : Prop := cenv_le rho rho' /\ cenv_le rho' rho.

(** [cclo_sim A ρ δ A' ρ' δ']: at each fuel, [A] is [A'] renamed by
    some [ξ] and substituted by some [τ], [ρ] read through [ξ] is
    similar to [ρ'], and [δ ∘ τ] is [δ']. *)
Definition cclo_sim (A : ty) (rho : cenv) (delta : stage) (A' : ty) (rho' : cenv)
  (delta' : stage) : Prop :=
  forall m, exists xi tau, A = ty_ren xi (ty_dsubst tau A') /\ seq (dcomp delta tau) delta' /\
    env_sim xi (cat rho m) (cat rho' m).

(** * The abstraction of a decoding *)

(** The tube of a path read as a computation. *)
Definition cvtube (c : comp) : comp := fun m => vtube (c m).

(** The environment of a composition at the abstraction of a type: its
    base [b], its tube [T], and the paths along the line of the terms
    [P] that value the abstraction's slots, under [R]. *)
Definition abs_env (b T : comp) (P : list tm) (R : cenv) : cenv :=
  ccons b (ccons T (fun j => cvtube (ceval (nth j P abort) R dvar))).

(** * Relations on computations *)

Definition crel : Type := comp -> comp -> Prop.

(** The tube at the stage [σ] and the direction [x], as the premise of
    [T_com] reads it. *)
Definition ctube (t : tm) (rho : cenv) (delta sigma : stage) (x : dim) : comp :=
  ceval t (cenv_shift sigma rho) (dscons x (dcomp sigma delta)).

(** * The Kan predicate over a family of derivations *)

(** [eper E A ρ δ c c']: [c] and [c'] are related by the relation of a
    derivation of [E] from the closure [A ρ δ] to itself. *)
Definition eper (E : ty -> cenv -> stage -> ty -> cenv -> stage -> crel -> Prop)
  (A : ty) (rho : cenv) (delta : stage) (c c' : comp) : Prop :=
  exists R, E A rho delta A rho delta R /\ R c c'.

(** [ckan_rel E A A' ρ ρ' δ]: [ckan_at], with the lines' equality and
    the relations at their closures read from [E]. *)
Definition ckan_rel (E : ty -> cenv -> stage -> ty -> cenv -> stage -> crel -> Prop)
  (A A' : ty) (rho rho' : cenv) (delta : stage) : Prop :=
  forall r r1 r' r1' a a' t t' b b',
  dsubst delta r = dsubst delta r1 -> dsubst delta r' = dsubst delta r1' ->
  (forall sigma, Semantics.sat (dcomp sigma delta) a <-> Semantics.sat (dcomp sigma delta) a') ->
  (forall sigma x, exists R, E A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     A' (cenv_shift sigma rho') (dscons x (dcomp sigma delta)) R) ->
  eper E A rho (dscons (dsubst delta r) delta) (ceval b rho delta) (ceval b' rho' delta) ->
  (forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     eper E A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)) ->
  (forall sigma, Semantics.sat (dcomp sigma delta) a ->
     eper E A (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
       (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))) ->
  eper E A rho (dscons (dsubst delta r') delta)
    (ceval (com A r r' a t b) rho delta) (ceval (com A' r1 r1' a' t' b') rho' delta) /\
  (Semantics.sat delta a -> eper E A rho (dscons (dsubst delta r') delta)
     (ceval (com A r r' a t b) rho delta) (ceval t' rho' (dscons (dsubst delta r') delta))) /\
  (dsubst delta r = dsubst delta r' -> eper E A rho (dscons (dsubst delta r') delta)
     (ceval (com A r r' a t b) rho delta) (ceval b' rho' delta)).

(** * The clause *)

(** [csame c d]: [c] and [d] are related by the equivalence generated
    by equal computations, similarity and cofinal readings, each below
    the other at some fuel. *)
Inductive csame : comp -> comp -> Prop :=
| csame_eq c d : comp_eq c d -> csame c d
| csame_sim c d : csim c d -> csame c d
| csame_cof c d : cle c d -> cle d c -> csame c d
| csame_sym c d : csame c d -> csame d c
| csame_trans c d e : csame c d -> csame d e -> csame c e.

(** [ukan E c]: every line [TEl t] under [ρ] at [δ] whose generic
    point has the meaning of [c] renamed by [ξ] at the stage [s] is Kan
    against every right side, over the derivations [E]. *)
Definition ukan (E : ty -> cenv -> stage -> ty -> cenv -> stage -> crel -> Prop) (c : comp) : Prop :=
  forall xi s t rho delta, cereg rho ->
  csame (ceval t (cenv_shift dshift rho) (dup delta)) (cren xi (comp_shift s c)) ->
  forall A' rho', cereg rho' -> ckan_rel E (TEl t) A' rho rho' delta.

(** * The clause at the decodings *)

(** [clsame A ρ δ A' ρ' δ']: the closures are related by the
    equivalence generated by equal and cofinally equivalent regular
    environments at pointwise equal stages, and similar regular
    closures. *)
Inductive clsame : ty -> cenv -> stage -> ty -> cenv -> stage -> Prop :=
| clsame_eq A rho delta rho' delta' : cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
    clsame A rho delta A rho' delta'
| clsame_cof A rho delta rho' delta' : cereg rho -> cereg rho' -> cenv_cof rho rho' -> seq delta delta' ->
    clsame A rho delta A rho' delta'
| clsame_sim A rho delta A' rho' delta' : cereg rho -> cereg rho' -> cclo_sim A rho delta A' rho' delta' ->
    clsame A rho delta A' rho' delta'
| clsame_sym A rho delta A' rho' delta' : clsame A rho delta A' rho' delta' -> clsame A' rho' delta' A rho delta
| clsame_trans A rho delta A1 rho1 delta1 A' rho' delta' : clsame A rho delta A1 rho1 delta1 ->
    clsame A1 rho1 delta1 A' rho' delta' -> clsame A rho delta A' rho' delta'.

(** [ucl E c]: wherever [c] reads a code at the identity stage, the
    abstraction of the decoding of every closure related to the code's
    is Kan, with any base and tube in its first two slots, against
    every right side, over the derivations [E]: the predicate that
    NbeKanElLeft.v's [ckan_at_el_l] asks where a code line reads a
    code. *)
Definition ucl (E : ty -> cenv -> stage -> ty -> cenv -> stage -> crel -> Prop) (c : comp) : Prop :=
  forall A1 delta1, ccode c dvar A1 delta1 ->
  forall A rho delta, clsame A1 (ccode_env c dvar) delta1 A rho delta ->
  forall u v A' rho', creg u -> creg v -> cereg rho' ->
  ckan_rel E (ty_abs nil 2 (ty_dsubst delta A)) A'
    (abs_env u v (ty_parts nil (ty_dsubst delta A)) rho) rho' dvar.

(** [ukel E c]: the Kan clause stated stage by stage, at the decodings
    of the codes [c] reads: [ucl] at every renaming of [c] at every
    stage (the decision of 2026-11-05 on how gluing at a universe gets
    the Kan clause). *)
Definition ukel (E : ty -> cenv -> stage -> ty -> cenv -> stage -> crel -> Prop) (c : comp) : Prop :=
  forall xi s, ucl E (cren xi (comp_shift s c)).

(** * Laws of the clause *)

(** The clause moves along computations whose renamings at every later
    stage have the same meaning. *)
Lemma ukan_csame E c d :
  (forall xi s, csame (cren xi (comp_shift s c)) (cren xi (comp_shift s d))) -> ukan E c -> ukan E d.
Proof.
  intros Q K xi s t rho delta G H; apply (K xi s t rho delta G).
  exact (csame_trans _ _ _ H (csame_sym _ _ (Q xi s))).
Qed.

Lemma ukan_cof E c d : cle c d -> cle d c -> ukan E c -> ukan E d.
Proof.
  intros L L'; apply ukan_csame; intros xi s.
  apply csame_cof; apply cle_ren, cle_shift; assumption.
Qed.

(** * Examples *)

(** The clause at the decodings holds of a computation that reads a
    neutral code at every fuel and stage, which reads no code. *)
Example ucl_nf E e : ucl E (fun _ _ => RNf e).
Proof. intros A1 delta1 (m & rho & H); discriminate H. Qed.
