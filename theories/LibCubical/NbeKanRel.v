(** The Kan predicate of the cubical rungs' completeness model stated
    over a family of derivations: [ckan_rel E] is NbeKan.v's [ckan_at l]
    with the derivations [E] in place of [cteq l], and their relations
    [eper E] in place of [cper], which ranges over every level. A
    rung's relation at a universe is defined from one level's
    derivations alone, so it can state [ckan_rel] but not [ckan_at], and
    the rung states its clause at the decodings of codes with it. So
    [eper] and [ckan_rel] are defined here over the operations they
    read, given as arguments, which a rung has before its relation, and
    not over the classes of NbeModel.v, whose instances need the
    relation. At the derivations of a level, [ckan_rel] is [ckan_at] at
    that level ([ckan_rel_iff]), given the derivations [teq] of the
    rung, of which [cper] and [cteq] are read, and three of their laws.

    Source: Written here, for the shared cubical library, from C4's and
    C5's NbeKanRel.v (CartesianUniverses, CartesianTarget), identical
    but for their imports, and the definitions of [eper] and [ckan_rel]
    in their NbeKanClause.v, with the rung's definitions and lemmas read
    as the classes' fields and the section's hypotheses (part (p6), item
    2 of docs/plans/cubical-reuse.md).

    System: LibCubical. Layer: algorithms.

    License: MIT. *)

From Loquat.LibCubical Require Import NbeModel NbeKan.

(** * The predicate over a family of derivations *)

Section Defs.
Context {dim cof ty tm rd : Type}
  (dsubst : (nat -> dim) -> dim -> dim)
  (dcomp : (nat -> dim) -> (nat -> dim) -> nat -> dim)
  (dscons : dim -> (nat -> dim) -> nat -> dim)
  (sat : (nat -> dim) -> cof -> Prop)
  (com : ty -> dim -> dim -> cof -> tm -> tm -> tm)
  (ceval : tm -> (nat -> comp dim rd) -> (nat -> dim) -> comp dim rd)
  (comp_shift : (nat -> dim) -> comp dim rd -> comp dim rd)
  (cenv_shift : (nat -> dim) -> (nat -> comp dim rd) -> nat -> comp dim rd)
  (ctube : tm -> (nat -> comp dim rd) -> (nat -> dim) -> (nat -> dim) -> dim -> comp dim rd).

Local Notation stage := (nat -> dim).
Local Notation cenv := (nat -> comp dim rd).
Local Notation crel := (comp dim rd -> comp dim rd -> Prop).

(** [eper E A ρ δ c c']: [c] and [c'] are related by the relation of a
    derivation of [E] from the closure [A ρ δ] to itself. *)
Definition eper (E : ty -> cenv -> stage -> ty -> cenv -> stage -> crel -> Prop)
  (A : ty) (rho : cenv) (delta : stage) (c c' : comp dim rd) : Prop :=
  exists R, E A rho delta A rho delta R /\ R c c'.

(** [ckan_rel E A A' ρ ρ' δ]: [ckan_at], with the lines' equality and
    the relations at their closures read from [E]. *)
Definition ckan_rel (E : ty -> cenv -> stage -> ty -> cenv -> stage -> crel -> Prop)
  (A A' : ty) (rho rho' : cenv) (delta : stage) : Prop :=
  forall r r1 r' r1' a a' t t' b b',
  dsubst delta r = dsubst delta r1 -> dsubst delta r' = dsubst delta r1' ->
  (forall sigma, sat (dcomp sigma delta) a <-> sat (dcomp sigma delta) a') ->
  (forall sigma x, exists R, E A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     A' (cenv_shift sigma rho') (dscons x (dcomp sigma delta)) R) ->
  eper E A rho (dscons (dsubst delta r) delta) (ceval b rho delta) (ceval b' rho' delta) ->
  (forall sigma x, sat (dcomp sigma delta) a ->
     eper E A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)) ->
  (forall sigma, sat (dcomp sigma delta) a ->
     eper E A (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
       (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))) ->
  eper E A rho (dscons (dsubst delta r') delta)
    (ceval (com A r r' a t b) rho delta) (ceval (com A' r1 r1' a' t' b') rho' delta) /\
  (sat delta a -> eper E A rho (dscons (dsubst delta r') delta)
     (ceval (com A r r' a t b) rho delta) (ceval t' rho' (dscons (dsubst delta r') delta))) /\
  (dsubst delta r = dsubst delta r' -> eper E A rho (dscons (dsubst delta r') delta)
     (ceval (com A r r' a t b) rho delta) (ceval b' rho' delta)).

End Defs.

(** * At the derivations of a level *)

Section Levels.
Context {dim cof ty tm rd : Type} {HI : NbeInterval dim cof}
  {HB : NbeBase dim cof ty tm rd}.

Local Notation stage := (nat -> dim).
Local Notation cenv := (nat -> comp dim rd).
Local Notation crel := (comp dim rd -> comp dim rd -> Prop).

(** The rung's derivations at a level, of which [cper] and [cteq] are
    read, and the identity stage [dvar], with the laws the proofs use. *)
Variable teq : nat -> ty -> cenv -> stage -> ty -> cenv -> stage -> crel -> Prop.
Variable dvar : stage.
Hypothesis cper_teq : forall A rho delta c c',
  cper A rho delta c c' <-> exists l R, teq l A rho delta A rho delta R /\ R c c'.
Hypothesis cteq_teq : forall l A rho delta A' rho' delta',
  cteq l A rho delta A' rho' delta' <-> exists R, teq l A rho delta A' rho' delta' R.
Hypothesis teq_refl_lvl : forall l A rho delta A' rho' delta' R, cereg rho -> cereg rho' ->
  teq l A rho delta A' rho' delta' R -> teq l A rho delta A rho delta R.
Hypothesis cper_iff : forall l A rho delta A' rho' delta' R c c', cereg rho -> cereg rho' ->
  teq l A rho delta A' rho' delta' R -> cper A rho delta c c' <-> R c c'.
Hypothesis cteq_line_dvar : forall l A A' rho rho' delta x, cereg rho -> cereg rho' ->
  cteq l A (cenv_shift dvar rho) (dscons x (dcomp dvar delta))
    A' (cenv_shift dvar rho') (dscons x (dcomp dvar delta)) ->
  cteq l A rho (dscons x delta) A' rho' (dscons x delta).

Local Notation eper := (@eper dim ty rd).
Local Notation ckan_rel :=
  (ckan_rel dsubst dcomp dscons sat com ceval comp_shift cenv_shift ctube).

Lemma eper_cper l A rho delta c c' : eper (teq l) A rho delta c c' -> cper A rho delta c c'.
Proof. intros (R & D & H); apply cper_teq; exists l, R; split; [exact D | exact H]. Qed.

(** Where the closure has a derivation at [l], [cper] at it is
    [eper (teq l)]. *)
Lemma cper_eper l A rho delta A' rho' delta' c c' : cereg rho -> cereg rho' ->
  cteq l A rho delta A' rho' delta' -> cper A rho delta c c' -> eper (teq l) A rho delta c c'.
Proof.
  intros G G' D0 H; destruct (proj1 (cteq_teq _ _ _ _ _ _ _) D0) as (R & D).
  exists R; split; [exact (teq_refl_lvl _ _ _ _ _ _ _ _ G G' D) |].
  exact (proj1 (cper_iff _ _ _ _ _ _ _ _ c c' G G' D) H).
Qed.

(** [ckan_at l] is [ckan_rel (teq l)]. *)
Theorem ckan_rel_iff l A A' rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at l A A' rho rho' delta <-> ckan_rel (teq l) A A' rho rho' delta.
Proof.
  intros G G'.
  assert (Gs : forall sigma, cereg (cenv_shift sigma rho)) by (intros; apply cereg_shift, G).
  assert (Gs' : forall sigma, cereg (cenv_shift sigma rho')) by (intros; apply cereg_shift, G').
  split; intros K r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb.
  - assert (HA1 : forall sigma x, cteq l A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
      A' (cenv_shift sigma rho') (dscons x (dcomp sigma delta)))
      by (intros sigma x; apply cteq_teq, HA).
    assert (HA0 : forall x, cteq l A rho (dscons x delta) A' rho' (dscons x delta))
      by (intros x; exact (cteq_line_dvar _ _ _ _ _ _ _ G G' (HA1 dvar x))).
    destruct (K r r1 r' r1' a a' t t' b b' Er Er' Ea HA1 (eper_cper _ _ _ _ _ _ Hb)
      (fun sigma x Ha => eper_cper _ _ _ _ _ _ (Ht sigma x Ha))
      (fun sigma Ha => eper_cper _ _ _ _ _ _ (Htb sigma Ha))) as (P & Q & S).
    split; [| split].
    + exact (cper_eper _ _ _ _ _ _ _ _ _ G G' (HA0 _) P).
    + intros Ha; exact (cper_eper _ _ _ _ _ _ _ _ _ G G' (HA0 _) (Q Ha)).
    + intros E; exact (cper_eper _ _ _ _ _ _ _ _ _ G G' (HA0 _) (S E)).
  - assert (HA0 : forall x, cteq l A rho (dscons x delta) A' rho' (dscons x delta))
      by (intros x; exact (cteq_line_dvar _ _ _ _ _ _ _ G G' (HA dvar x))).
    destruct (K r r1 r' r1' a a' t t' b b' Er Er' Ea
      (fun sigma x => proj1 (cteq_teq _ _ _ _ _ _ _) (HA sigma x))
      (cper_eper _ _ _ _ _ _ _ _ _ G G' (HA0 _) Hb)
      (fun sigma x Ha => cper_eper _ _ _ _ _ _ _ _ _ (Gs _) (Gs' _) (HA sigma x) (Ht sigma x Ha))
      (fun sigma Ha => cper_eper _ _ _ _ _ _ _ _ _ (Gs _) (Gs' _) (HA _ _) (Htb sigma Ha)))
      as (P & Q & S).
    split; [| split].
    + exact (eper_cper _ _ _ _ _ _ P).
    + intros Ha; exact (eper_cper _ _ _ _ _ _ (Q Ha)).
    + intros E; exact (eper_cper _ _ _ _ _ _ (S E)).
Qed.

End Levels.
