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

    Source: Written here, for C4's relations; [creg], [cereg],
    [comp_eq], [csim] and [ctube] follow C3's definitions of those
    names (CartesianCircle), and the rest has no counterpart in C3's
    universe-free model.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.StageLaws,
    CartesianUniverses.Computations, CartesianUniverses.Similarity,
    CartesianInterval.Semantics.

    License: MIT. *)

From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianUniverses Require Export StageLaws Computations Similarity.

(** * Regularity and equality of computations *)

(** A computation is regular when it is monotone in the fuel and at
    each fuel reads pointwise equal stages alike (StageLaws.v). *)
Definition creg (c : comp) : Prop := cmono c /\ forall m, vrel (c m) (c m).

Definition cereg (rho : cenv) : Prop := forall k, creg (rho k).

Definition comp_eq (c d : comp) : Prop := forall m sigma, req (c m sigma) (d m sigma).

Definition csim (c d : comp) : Prop := forall m, vsim (c m) (d m).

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
