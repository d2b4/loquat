(** The interface of the cubical rungs' completeness model that their
    Kan predicate on computations reads (part (p6), item 2 of
    docs/plans/cubical-reuse.md): classes whose instances are C4's and
    C5's. [NbeInterval] is the interval at the stages of evaluation:
    substitution of dimensions, composition and extension of stages,
    satisfaction of a cofibration, and the decision of a cofibration in
    the empty context with its two laws along stages. [NbeBase] is the
    model's base: Kan composition, evaluation with fuel and its order,
    computations and their environments, their regularity and
    cofinality, and the relations [cper] and [cteq] with the laws the
    predicate's proofs use. [NbePi], [NbeSigma] and [NbePath] give a
    former's composition and its equation of evaluation, and [NbeGlue]
    also the reading of a Glue type on its cofibration. A computation
    is a sequence over fuel of values, each a function of a stage.

    Source: Written here, for the shared cubical library; the fields
    are the definitions and lemmas of C4's and C5's own files that their
    copies of [NbeKan.v] used (CartesianUniverses, CartesianTarget).

    System: LibCubical. Layer: algorithms.

    License: MIT. *)

(** * The interval at the stages *)

Class NbeInterval (dim cof : Type) := {
  dsubst : (nat -> dim) -> dim -> dim;
  dcomp : (nat -> dim) -> (nat -> dim) -> nat -> dim;
  dscons : dim -> (nat -> dim) -> nat -> dim;
  sat : (nat -> dim) -> cof -> Prop;
  csubst : (nat -> dim) -> cof -> cof;
  call : cof -> cof;
  (** The decision of a cofibration in the empty context. *)
  decide0 : cof -> bool;
  decide0_dcomp : forall a tau delta,
    decide0 (csubst delta a) = true -> decide0 (csubst (dcomp tau delta) a) = true;
  decide0_call_at : forall c delta sigma x,
    decide0 (csubst delta (call c)) = true ->
    decide0 (csubst (dscons x (dcomp sigma delta)) c) = true }.

(** * The model's base *)

(** A computation: a value at each fuel, a value a function of a stage. *)
Definition comp (dim rd : Type) : Type := nat -> (nat -> dim) -> rd.

Class NbeBase (dim cof ty tm rd : Type) `{NbeInterval dim cof} := {
  com : ty -> dim -> dim -> cof -> tm -> tm -> tm;
  eval : nat -> tm -> (nat -> (nat -> dim) -> rd) -> (nat -> dim) -> (nat -> dim) -> rd;
  rle : rd -> rd -> Prop;
  env_le : (nat -> (nat -> dim) -> rd) -> (nat -> (nat -> dim) -> rd) -> Prop;
  (** An environment of computations at one fuel. *)
  cat : (nat -> comp dim rd) -> nat -> nat -> (nat -> dim) -> rd;
  ceval : tm -> (nat -> comp dim rd) -> (nat -> dim) -> comp dim rd;
  ceval_at : forall t rho delta m, ceval t rho delta m = eval m t (cat rho m) delta;
  comp_shift : (nat -> dim) -> comp dim rd -> comp dim rd;
  cenv_shift : (nat -> dim) -> (nat -> comp dim rd) -> nat -> comp dim rd;
  ctube : tm -> (nat -> comp dim rd) -> (nat -> dim) -> (nat -> dim) -> dim -> comp dim rd;
  ccof : comp dim rd -> comp dim rd -> Prop;
  creg : comp dim rd -> Prop;
  cereg : (nat -> comp dim rd) -> Prop;
  cper : ty -> (nat -> comp dim rd) -> (nat -> dim) -> comp dim rd -> comp dim rd -> Prop;
  cteq : nat -> ty -> (nat -> comp dim rd) -> (nat -> dim) ->
    ty -> (nat -> comp dim rd) -> (nat -> dim) -> Prop;
  ccof_intro : forall c d,
    (forall m, exists m', forall sigma, rle (c m sigma) (d m' sigma)) ->
    (forall m, exists m', forall sigma, rle (d m sigma) (c m' sigma)) -> ccof c d;
  rle_eval_0 : forall t e delta sigma x, rle (eval 0 t e delta sigma) x;
  eval_le : forall n m t e e' delta sigma, n <= m -> env_le e e' ->
    rle (eval n t e delta sigma) (eval m t e' delta sigma);
  env_le_refl : forall e, env_le e e;
  cat_le : forall rho m m', cereg rho -> m <= m' -> env_le (cat rho m) (cat rho m');
  creg_eval : forall t rho delta, cereg rho -> creg (ceval t rho delta);
  cereg_shift : forall tau rho, cereg rho -> cereg (cenv_shift tau rho);
  ccof_sym : forall c d, ccof c d -> ccof d c;
  cper_r_ccof : forall X rho delta c d d',
    cereg rho -> creg d' -> ccof d d' -> cper X rho delta c d -> cper X rho delta c d';
  cteq_sym : forall l A rho delta A' rho' delta', cereg rho -> cereg rho' ->
    cteq l A rho delta A' rho' delta' -> cteq l A' rho' delta' A rho delta }.

(** * The formers *)

Class NbePi (dim cof ty tm rd : Type) `{NbeBase dim cof ty tm rd} := {
  TPi : ty -> ty -> ty;
  com_pi : ty -> ty -> dim -> dim -> cof -> tm -> tm -> tm;
  eval_com_pi : forall n A B r r' a t b e delta sigma,
    eval (S n) (com (TPi A B) r r' a t b) e delta sigma
    = eval n (com_pi A B r r' a t b) e delta sigma }.

Class NbeSigma (dim cof ty tm rd : Type) `{NbeBase dim cof ty tm rd} := {
  TSigma : ty -> ty -> ty;
  com_sigma : ty -> ty -> dim -> dim -> cof -> tm -> tm -> tm;
  eval_com_sigma : forall n A B r r' a t b e delta sigma,
    eval (S n) (com (TSigma A B) r r' a t b) e delta sigma
    = eval n (com_sigma A B r r' a t b) e delta sigma }.

Class NbePath (dim cof ty tm rd : Type) `{NbeBase dim cof ty tm rd} := {
  TPath : ty -> tm -> tm -> ty;
  com_path : ty -> tm -> tm -> dim -> dim -> cof -> tm -> tm -> tm;
  eval_com_path : forall n A a0 a1 r r' a t b e delta sigma,
    eval (S n) (com (TPath A a0 a1) r r' a t b) e delta sigma
    = eval n (com_path A a0 a1 r r' a t b) e delta sigma }.

(** A Glue type's composition evaluates as its [T]'s where its
    cofibration holds; a Glue type on its cofibration is equal to what
    its [T] is equal to. *)
Class NbeGlue (dim cof ty tm rd : Type) `{NbeBase dim cof ty tm rd} := {
  TGlue : cof -> ty -> tm -> ty -> ty;
  com_glue : cof -> ty -> tm -> ty -> dim -> dim -> cof -> tm -> tm -> tm;
  eval_com_glue : forall n c T f B r r' a t b e delta sigma,
    eval (S n) (com (TGlue c T f B) r r' a t b) e delta sigma
    = if decide0 (csubst (dcomp sigma delta) (call c))
      then eval n (com T r r' a t b) e delta sigma
      else eval n (com_glue c T f B r r' a t b) e delta sigma;
  cteq_glue_l_inv : forall l c T f B rho delta Y rho' delta',
    decide0 (csubst delta c) = true ->
    cteq l (TGlue c T f B) rho delta Y rho' delta' -> cteq l T rho delta Y rho' delta' }.
