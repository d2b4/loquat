(** The relation [s1per] of C4's completeness model at the circle,
    inductive on the readings at one stage, which the relations of
    NbePer.v ask at every stage, with the readings it is stated by: a
    normal form from some fuel on ([crnf]), a stuck composition
    ([chcom]) with its tube and base ([chtube], [chbase]), and the
    coherence of each ([cs1stab], [s1coh], [s1stuck]).

    Source: Written here, following C3's NbePerS1.v (CartesianCircle),
    on C4's computations (Computations.v), whose readings at the circle
    are C3's. The relation follows Sterling and Angiuli's computability
    at the circle, Normalization for Cubical Type Theory, LICS 2021,
    arXiv 2101.11479v2, Fig. 10 (p. 21), as C3's does; C3's departures
    stay. Departure: C3's [cs1] is named [s1per] here, since [cs1] is
    C4's code of the circle (Syntax.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.Computations, CartesianInterval.Semantics.

    License: MIT. *)

From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianUniverses Require Export Computations.

(** [crnf c t]: [c] reads the normal form [t] at the stage [dvar] from
    some fuel on. *)
Definition crnf (c : comp) (t : tm) : Prop :=
  exists m0, forall m, m0 <= m -> c m dvar = RNf t.

(** [chcom c r r' a]: [c] reads, at the stage [dvar] from some fuel on,
    a stuck composition in the circle with the dimensions [r] and [r']
    and the cofibration [a]. *)
Definition chcom (c : comp) (r r' : dim) (a : cof) : Prop :=
  exists m0, forall m, m0 <= m -> exists t u, c m dvar = RHcom r r' a t u.

(** The tube and the base of the stuck compositions that [c] reads at
    the stage [dvar], fuel by fuel; [RBot] at a fuel where [c] reads
    none. The tube is read at the stages that extend [dvar]'s by the
    direction's variable [0]. *)
Definition chtube (c : comp) : comp :=
  fun m s => match c m dvar with RHcom _ _ _ t _ => t s | _ => RBot end.
Definition chbase (c : comp) : comp :=
  fun m s => match c m dvar with RHcom _ _ _ _ u => u s | _ => RBot end.

(** [loop] at a dimension as a normal form: [base] at an endpoint. *)
Definition s1nf (r : dim) : tm := match r with dvar j => tloop (dvar j) | _ => tbase end.

(** The normal forms of the circle that later stages do not change but
    by their dimension: [base] and [loop]. *)
Definition s1canon (t : tm) : Prop := t = tbase \/ exists r, t = tloop r.

(** Such a normal form at the later stage [s]. *)
Definition s1act (s : stage) (t : tm) : tm :=
  match t with tloop r => s1nf (dsubst s r) | _ => t end.

(** [c] reads [base] or [loop], if [t] is one, at every later stage. *)
Definition cs1stab (c : comp) (t : tm) : Prop :=
  s1canon t -> forall s, crnf (comp_shift s c) (s1act s t).

(** The pairs that the coherence of [c], a stuck composition at the
    stage [dvar] with the dimensions [r], [r'] and the cofibration [a],
    relates at a later stage [s]: [c] and its base along a trivial
    direction; [c] and its tube at the target where [a] holds; and
    elsewhere the tube and base of [c] at [s] and those of [c], at the
    stages after [s]. *)
Inductive s1coh (c : comp) (r r' : dim) (a : cof) : comp -> comp -> Prop :=
| s1coh_diag s : dsubst s r = dsubst s r' ->
    s1coh c r r' a (comp_shift s c) (comp_shift s (chbase c))
| s1coh_tube s : dsubst s r <> dsubst s r' -> Semantics.sat s a ->
    s1coh c r r' a (comp_shift s c) (comp_shift (dscons (dsubst s r') s) (chtube c))
| s1coh_htube s s' x : dsubst s r <> dsubst s r' -> ~ Semantics.sat s a ->
    Semantics.sat s' (csubst s a) ->
    s1coh c r r' a (comp_shift (dscons x s') (chtube (comp_shift s c)))
      (comp_shift (dscons x (dcomp s' s)) (chtube c))
| s1coh_hbase s s' : dsubst s r <> dsubst s r' -> ~ Semantics.sat s a ->
    s1coh c r r' a (comp_shift s' (chbase (comp_shift s c))) (comp_shift (dcomp s' s) (chbase c)).

(** Off a trivial direction and its cofibration at the later stage
    [s], [c] reads a stuck composition there, with a cofibration that
    holds where [a]'s instance does. *)
Definition s1stuck (c : comp) (r r' : dim) (a : cof) : Prop :=
  forall s, dsubst s r <> dsubst s r' -> ~ Semantics.sat s a ->
  exists a1, chcom (comp_shift s c) (dsubst s r) (dsubst s r') a1 /\
    forall sigma, Semantics.sat sigma a1 <-> Semantics.sat sigma (csubst s a).

(** [s1per c c']: at the stage [dvar], [c] and [c'] are equal elements of
    the circle. A tube is read at [dscons x σ], the stage [σ] extended
    by the direction at [x]. Each side is coherent at the later stages:
    a reading of [base] or [loop] stays one ([cs1stab]), and a stuck
    composition is related to what it is at each later stage
    ([s1coh], [s1stuck]), so that [s1ind] at a later stage is a case
    of the induction on [s1per]. *)
Inductive s1per : comp -> comp -> Prop :=
| s1per_nf c c' t : crnf c t -> crnf c' t -> cs1stab c t -> cs1stab c' t -> s1per c c'
| s1per_hcom c c' r r' a a' :
    chcom c r r' a -> chcom c' r r' a' ->
    (forall sigma, Semantics.sat sigma a <-> Semantics.sat sigma a') ->
    (forall sigma x, Semantics.sat sigma a ->
       s1per (comp_shift (dscons x sigma) (chtube c)) (comp_shift (dscons x sigma) (chtube c'))) ->
    (forall sigma, s1per (comp_shift sigma (chbase c)) (comp_shift sigma (chbase c'))) ->
    (forall sigma, Semantics.sat sigma a ->
       s1per (comp_shift (dscons (dsubst sigma r) sigma) (chtube c)) (comp_shift sigma (chbase c))) ->
    (forall sigma, Semantics.sat sigma a' ->
       s1per (comp_shift (dscons (dsubst sigma r) sigma) (chtube c')) (comp_shift sigma (chbase c'))) ->
    (forall d d', s1coh c r r' a d d' -> s1per d d') -> s1stuck c r r' a ->
    (forall d d', s1coh c' r r' a' d d' -> s1per d d') -> s1stuck c' r r' a' ->
    s1per c c'.

(** * Example *)

(** [base] at every fuel is related to itself at the circle. *)
Example s1per_base : s1per (fun _ => vbase) (fun _ => vbase).
Proof.
  assert (H : crnf (fun _ => vbase) tbase) by (exists 0; reflexivity).
  assert (S : cs1stab (fun _ => vbase) tbase) by (intros _ s; exists 0; reflexivity).
  exact (s1per_nf _ _ _ H H S S).
Qed.
