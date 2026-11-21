(** The interface of the cubical rungs' completeness model that their
    Kan predicate on computations reads (part (p6), item 2 of
    docs/plans/cubical-reuse.md): classes whose instances are C4's and
    C5's. [NbeInterval] is the interval at the stages of evaluation:
    substitution of dimensions, composition and extension of stages,
    satisfaction of a cofibration, the decision of a cofibration in the
    empty context with its laws, and the cofibrations [r = r'] and
    [a ∨ b]. [NbeBase] is the
    model's base: Kan composition, evaluation with fuel and its order,
    computations and their environments, their regularity and
    cofinality, and the relations [cper] and [cteq] with the laws the
    predicate's proofs use, among them their moves to cofinally
    equivalent environments (NbeKanMove.v's [ckan_at_cof]). [NbePi], [NbeSigma] and [NbePath] give a
    former's composition and its equation of evaluation, and [NbeGlue]
    also the readings of a Glue type on its cofibration. [NbeBool] gives
    the rung's equality of computations, its readings of normal forms,
    its booleans and its relation there, with the laws that the
    predicate at [bool] reads (NbeKanBool.v). [NbeU] gives the rung's
    universes, the code that composition there evaluates as, and the
    split and the substitution of a dimension that its readings take
    (NbeKanU.v). [NbeBool] also gives the laws of stages and of equal
    environments, and the moves of [cper] and [cteq] to equal
    environments and stages, that the predicate's invariance under
    them reads (NbeKanExt.v). A computation
    is a sequence over fuel of values, each a function of a stage.

    Source: Written here, for the shared cubical library; the fields
    are the definitions and lemmas of C4's and C5's own files that their
    copies of [NbeKan.v], [NbeKanBool.v], [NbeKanU.v] and
    [NbeKanExt.v], of the
    case on the cofibration in [NbeKanGlueOn.v] and of the move to
    cofinally equivalent environments in [NbeKanCof.v], used
    (CartesianUniverses, CartesianTarget).

    System: LibCubical. Layer: algorithms.

    License: MIT. *)

(** * The interval at the stages *)

Class NbeInterval (dim cof : Type) := {
  dsubst : (nat -> dim) -> dim -> dim;
  dcomp : (nat -> dim) -> (nat -> dim) -> nat -> dim;
  dscons : dim -> (nat -> dim) -> nat -> dim;
  (** The stage that shifts every dimension, and a stage lifted past
    a dimension. *)
  dshift : nat -> dim;
  dup : (nat -> dim) -> nat -> dim;
  sat : (nat -> dim) -> cof -> Prop;
  csubst : (nat -> dim) -> cof -> cof;
  call : cof -> cof;
  (** The decision of a cofibration in the empty context. *)
  decide0 : cof -> bool;
  decide0_dcomp : forall a tau delta,
    decide0 (csubst delta a) = true -> decide0 (csubst (dcomp tau delta) a) = true;
  decide0_call_at : forall c delta sigma x,
    decide0 (csubst delta (call c)) = true ->
    decide0 (csubst (dscons x (dcomp sigma delta)) c) = true;
  decide0_call_point : forall c delta x,
    decide0 (csubst delta (call c)) = true -> decide0 (csubst (dscons x delta) c) = true;
  decide0_sat : forall delta c, sat delta c -> decide0 (csubst delta c) = true;
  (** The cofibrations [r = r'] and [a ∨ b]. *)
  ceq : dim -> dim -> cof;
  cor : cof -> cof -> cof;
  sat_ceq : forall delta r r', sat delta (ceq r r') <-> dsubst delta r = dsubst delta r';
  sat_cor : forall delta a b, sat delta (cor a b) <-> sat delta a \/ sat delta b }.

(** * The model's base *)

(** A computation: a value at each fuel, a value a function of a stage. *)
Definition comp (dim rd : Type) : Type := nat -> (nat -> dim) -> rd.

Class NbeBase (dim cof ty tm rd : Type) `{NbeInterval dim cof} := {
  com : ty -> dim -> dim -> cof -> tm -> tm -> tm;
  ty_dsubst : (nat -> dim) -> ty -> ty;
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
  cenv_cof : (nat -> comp dim rd) -> (nat -> comp dim rd) -> Prop;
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
  creg_shift : forall tau c, creg c -> creg (comp_shift tau c);
  ccof_shift : forall tau c d, ccof c d -> ccof (comp_shift tau c) (comp_shift tau d);
  cereg_shift : forall tau rho, cereg rho -> cereg (cenv_shift tau rho);
  ccof_refl : forall c, ccof c c;
  ccof_sym : forall c d, ccof c d -> ccof d c;
  ccof_trans : forall c d e, ccof c d -> ccof d e -> ccof c e;
  cenv_cof_sym : forall rho rho', cenv_cof rho rho' -> cenv_cof rho' rho;
  cenv_cof_shift : forall tau rho rho', cenv_cof rho rho' ->
    cenv_cof (cenv_shift tau rho) (cenv_shift tau rho');
  ccof_eval : forall t rho rho' delta, cereg rho -> cereg rho' -> cenv_cof rho rho' ->
    ccof (ceval t rho delta) (ceval t rho' delta);
  cper_l_ccof : forall X rho delta c c' d,
    cereg rho -> creg c' -> ccof c c' -> cper X rho delta c d -> cper X rho delta c' d;
  cper_r_ccof : forall X rho delta c d d',
    cereg rho -> creg d' -> ccof d d' -> cper X rho delta c d -> cper X rho delta c d';
  cper_cof : forall A rho rho1 delta c c' d d', cereg rho -> cereg rho1 -> cenv_cof rho rho1 ->
    creg d -> creg d' -> ccof c d -> ccof c' d' -> cper A rho delta c c' -> cper A rho1 delta d d';
  cper_sym : forall A rho delta c c', cereg rho -> cper A rho delta c c' -> cper A rho delta c' c;
  cper_trans : forall A rho delta c c' c'', cereg rho ->
    cper A rho delta c c' -> cper A rho delta c' c'' -> cper A rho delta c c'';
  cper_shift : forall A rho delta c c' sigma, cereg rho -> cper A rho delta c c' ->
    cper A (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma c) (comp_shift sigma c');
  cteq_sym : forall l A rho delta A' rho' delta', cereg rho -> cereg rho' ->
    cteq l A rho delta A' rho' delta' -> cteq l A' rho' delta' A rho delta;
  cteq_cof : forall l A rho delta A' rho' delta' rho1 rho1', cereg rho -> cereg rho' ->
    cereg rho1 -> cereg rho1' -> cenv_cof rho rho1 -> cenv_cof rho' rho1' ->
    cteq l A rho delta A' rho' delta' -> cteq l A rho1 delta A' rho1' delta' }.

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
    its [T] is equal to, and relates what its [T] relates. *)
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
    cteq l (TGlue c T f B) rho delta Y rho' delta' -> cteq l T rho delta Y rho' delta';
  cper_glue_on : forall c T f B rho delta d d', cereg rho ->
    decide0 (csubst delta c) = true ->
    cper (TGlue c T f B) rho delta d d' <-> cper T rho delta d d' }.

(** * The rung's readings and relation at [bool] *)

Local Notation seq sigma tau := (forall n : nat, sigma n = tau n).
Local Notation ceenv comp_eq rho rho' := (forall k : nat, comp_eq (rho k) (rho' k)).

(** The identity stage and the laws of stages the proofs use; the
    rung's equality of computations, its readings of normal forms, its
    type of booleans and relation there, and its readings of a
    composition at [bool], with their laws. Each field is one of the
    rung's own definitions or lemmas. *)
Class NbeBool (dim cof ty tm rd : Type) `{NbeBase dim cof ty tm rd} := {
  (** The identity stage, and the laws of stages the proofs use. *)
  dvar : nat -> dim;
  dcomp_id_l : forall sigma, seq (dcomp dvar sigma) sigma;
  dsubst_dvar : forall r, dsubst dvar r = r;
  dsubst_dcomp : forall sigma tau r,
    dsubst (dcomp sigma tau) r = dsubst sigma (dsubst tau r);
  dcomp_dscons : forall sigma x delta,
    seq (dscons (dsubst sigma x) (dcomp sigma delta)) (dcomp sigma (dscons x delta));
  dscons_seq : forall x sigma tau, seq sigma tau -> seq (dscons x sigma) (dscons x tau);
  dsubst_seq : forall sigma tau r, seq sigma tau -> dsubst sigma r = dsubst tau r;
  dcomp_seq : forall sigma sigma' tau tau', seq sigma sigma' -> seq tau tau' ->
    seq (dcomp sigma tau) (dcomp sigma' tau');
  dcomp_assoc : forall sigma tau delta,
    seq (dcomp (dcomp sigma tau) delta) (dcomp sigma (dcomp tau delta));
  sat_mono : forall delta sigma a, sat delta a -> sat (dcomp sigma delta) a;
  sat_ext : forall sigma tau a, seq sigma tau -> sat sigma a <-> sat tau a;
  sat_csubst : forall theta delta a, sat theta (csubst delta a) <-> sat (dcomp theta delta) a;
  stage_cases : forall r r' a (D : nat -> dim),
    dsubst D r = dsubst D r' \/
    (dsubst D r <> dsubst D r' /\ sat D a) \/
    (dsubst D r <> dsubst D r' /\ ~ sat D a);

  (** The rung's equality of computations, its environments' equality,
    and their laws. *)
  comp_eq : comp dim rd -> comp dim rd -> Prop;
  comp_eq_refl : forall c, comp_eq c c;
  comp_eq_sym : forall c d, comp_eq c d -> comp_eq d c;
  comp_eq_trans : forall c d e, comp_eq c d -> comp_eq d e -> comp_eq c e;
  comp_eq_eval : forall t rho rho' delta delta',
    ceenv comp_eq rho rho' -> seq delta delta' -> comp_eq (ceval t rho delta) (ceval t rho' delta');
  comp_eq_shift_eval : forall tau t rho delta, cereg rho ->
    comp_eq (comp_shift tau (ceval t rho delta)) (ceval t (cenv_shift tau rho) (dcomp tau delta));
  comp_eq_shift_dvar : forall c, creg c -> comp_eq (comp_shift dvar c) c;
  comp_eq_shift : forall tau c d, comp_eq c d -> comp_eq (comp_shift tau c) (comp_shift tau d);
  ceenv_shift_dvar : forall rho, cereg rho -> ceenv comp_eq (cenv_shift dvar rho) rho;
  ceenv_shift : forall tau rho rho', ceenv comp_eq rho rho' ->
    ceenv comp_eq (cenv_shift tau rho) (cenv_shift tau rho');
  ceenv_shift_comp : forall sigma tau rho, cereg rho ->
    ceenv comp_eq (cenv_shift sigma (cenv_shift tau rho)) (cenv_shift (dcomp sigma tau) rho);
  ccof_comp_eq : forall c d, comp_eq c d -> ccof c d;
  ctube_eval : forall t rho delta sigma x,
    ctube t rho delta sigma x = ceval t (cenv_shift sigma rho) (dscons x (dcomp sigma delta));
  (** The relations moved to equal environments and stages, and to
    equal computations. *)
  cper_eenv : forall A rho rho1 delta delta1 c c', cereg rho -> cereg rho1 ->
    ceenv comp_eq rho rho1 -> seq delta delta1 -> cper A rho delta c c' -> cper A rho1 delta1 c c';
  cper_ext : forall A rho delta c c' d d', cereg rho -> comp_eq c d -> comp_eq c' d' ->
    creg d -> creg d' -> cper A rho delta c c' -> cper A rho delta d d';
  cteq_eenv : forall l A rho delta A' rho' delta' rho1 delta1 rho1' delta1',
    cereg rho -> cereg rho' -> cereg rho1 -> cereg rho1' ->
    ceenv comp_eq rho rho1 -> seq delta delta1 -> ceenv comp_eq rho' rho1' -> seq delta' delta1' ->
    cteq l A rho delta A' rho' delta' -> cteq l A rho1 delta1 A' rho1' delta1';

  (** The rung's normal forms read off a computation at a stage, and
    their laws. *)
  cnf : comp dim rd -> (nat -> dim) -> tm -> Prop;
  rnfs : rd -> Prop;
  cnf_unique : forall c sigma t t', cnf c sigma t -> cnf c sigma t' -> t = t';
  cnf_ext : forall c d sigma t, comp_eq c d -> cnf c sigma t -> cnf d sigma t;
  cnf_seq : forall c sigma sigma' t, creg c -> seq sigma sigma' ->
    cnf c sigma t -> cnf c sigma' t;
  cnf_shift : forall c sigma tau t,
    cnf (comp_shift sigma c) tau t = cnf c (dcomp tau sigma) t;
  cnf_unshift : forall c sigma t, creg c -> cnf (comp_shift sigma c) dvar t -> cnf c sigma t;

  (** The rung's type of booleans and its relation there, and their laws. *)
  TBool : ty;
  bool_rel : comp dim rd -> comp dim rd -> Prop;
  bool_rel_per : (forall c c', bool_rel c c' -> bool_rel c' c) /\
    (forall c c' c'', bool_rel c c' -> bool_rel c' c'' -> bool_rel c c'');
  bool_rel_read : forall c c', bool_rel c c' ->
    forall sigma, exists t, cnf c sigma t /\ cnf c' sigma t;
  bool_rel_ext : forall c c' d d', bool_rel c c' -> comp_eq c d -> comp_eq c' d' ->
    creg d -> creg d' -> bool_rel d d';
  bool_rel_shift : forall tau c c', bool_rel c c' ->
    bool_rel (comp_shift tau c) (comp_shift tau c');
  bool_rel_move : forall c d c', creg d -> (forall m sigma, rnfs (d m sigma)) ->
    (forall sigma x, cnf c sigma x <-> cnf d sigma x) -> bool_rel c c' -> bool_rel d c';
  cper_bool_iff : forall rho delta c c', cereg rho ->
    cper TBool rho delta c c' <-> bool_rel c c';

  (** The rung's readings of a composition at [bool]. *)
  com_bool_cof : forall r r' r1 r1' a a' t b rho delta,
    dsubst delta r = dsubst delta r1 -> dsubst delta r' = dsubst delta r1' ->
    (forall theta, sat theta (csubst delta a) <-> sat theta (csubst delta a')) ->
    comp_eq (ceval (com TBool r r' a t b) rho delta) (ceval (com TBool r1 r1' a' t b) rho delta);
  com_rnfs : forall r r' a t b rho delta, cereg rho ->
    bool_rel (ceval b rho delta) (ceval b rho delta) ->
    (forall sigma x, sat (dcomp sigma delta) a ->
       bool_rel (ctube t rho delta sigma x) (ctube t rho delta sigma x)) ->
    forall m sigma, rnfs (ceval (com TBool r r' a t b) rho delta m sigma);
  com_read_refl : forall r r' a t b rho delta, cereg rho ->
    forall sigma x, dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r' ->
    cnf (ceval (com TBool r r' a t b) rho delta) sigma x <-> cnf (ceval b rho delta) sigma x;
  com_read_tube : forall r r' a t b rho delta, cereg rho ->
    forall sigma x, dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
    sat (dcomp sigma delta) a ->
    cnf (ceval (com TBool r r' a t b) rho delta) sigma x <->
    cnf (ctube t rho delta sigma (dsubst (dcomp sigma delta) r')) dvar x;
  cper_com_bool : forall r r' a t t' b b' rho rho' delta,
    cereg rho -> cereg rho' ->
    cper TBool rho delta (ceval b rho delta) (ceval b' rho' delta) ->
    (forall sigma x, sat (dcomp sigma delta) a ->
       cper TBool rho delta (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)) ->
    (forall sigma, sat (dcomp sigma delta) a ->
       cper TBool rho delta (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
         (comp_shift sigma (ceval b rho delta))) ->
    (forall sigma, sat (dcomp sigma delta) a ->
       cper TBool rho delta (ctube t' rho' delta sigma (dsubst (dcomp sigma delta) r))
         (comp_shift sigma (ceval b' rho' delta))) ->
    cper TBool rho delta (ceval (com TBool r r' a t b) rho delta)
      (ceval (com TBool r r' a t' b') rho' delta) }.

(** * The rung's universes *)

(** A universe, the code that composition there evaluates as (ComU.v),
    the split of two terms along a cofibration and the substitution of
    a dimension for a term's first, and the laws of these that the
    proofs use. Each field is one of the rung's own definitions or
    lemmas, or one of their consequences. *)
Class NbeU (dim cof ty tm rd : Type) `{NbeBool dim cof ty tm rd} := {
  TU : nat -> ty;
  tsplit : cof -> tm -> cof -> tm -> tm;
  tm_dsubst1 : dim -> tm -> tm;
  com_u : dim -> dim -> cof -> tm -> tm -> tm;
  eval_com_u : forall n j r r' a t b e delta sigma,
    eval (S n) (com (TU j) r r' a t b) e delta sigma = eval n (com_u r r' a t b) e delta sigma;
  (** [com_u] is a Glue type along [a ∨ r = r'], which evaluates as its
    part where its cofibration holds. *)
  ccof_com_u_on : forall r r' a t b rho delta sigma, cereg rho ->
    decide0 (csubst (dcomp sigma delta) (cor a (ceq r r'))) = true ->
    ccof (comp_shift sigma (ceval (com_u r r' a t b) rho delta))
      (comp_shift sigma (ceval (tsplit a (tm_dsubst1 r' t) (ceq r r') b) rho delta));
  (** The relation at a universe does not depend on the closure. *)
  cper_univ_move : forall j rho1 d1 rho2 d2 c c',
    cper (TU j) rho1 d1 c c' -> cper (TU j) rho2 d2 c c';
  ccof_split_l : forall a t b u rho delta, cereg rho -> sat delta a ->
    ccof (ceval (tsplit a t b u) rho delta) (ceval t rho delta);
  cper_split : forall A rho delta a t b u rho0 d, cereg rho -> cereg rho0 -> cper A rho delta d d ->
    (forall sigma, sat (dcomp sigma delta) a ->
       cper A (cenv_shift sigma rho) (dcomp sigma delta)
         (comp_shift sigma (ceval t rho0 delta)) (comp_shift sigma d)) ->
    (forall sigma, ~ sat (dcomp sigma delta) a ->
       cper A (cenv_shift sigma rho) (dcomp sigma delta)
         (comp_shift sigma (ceval u rho0 delta)) (comp_shift sigma d)) ->
    cper A rho delta (ceval (tsplit a t b u) rho0 delta) d;
  cper_r_tm_dsubst1 : forall X rho0 d0 c t rho delta r', cereg rho0 -> cereg rho ->
    cper X rho0 d0 c (ceval t rho (dscons (dsubst delta r') delta)) ->
    cper X rho0 d0 c (ceval (tm_dsubst1 r' t) rho delta) }.
