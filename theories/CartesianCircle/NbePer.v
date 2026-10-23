(** The relations of C3's completeness model on computations, by
    recursion on types: [cper], a relation on the computations of one
    type closure (a type, an environment of computations and a stage),
    and [cteq], an equality of type closures, defined together; at the
    circle, [cs1], inductive on the readings at one stage; and the head
    of a type at a stage, which strips the Glue types whose cofibration
    holds there. Their laws are in NbePerLaws.v.

    Source: Written here, following C2's NbePer.v (CartesianGlue), with
    the clause of the circle, and through it C1c's NbePer.v
    (CartesianPiSigma), with the clauses of Glue types, after Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.4 (p. 46): the dependent function space [Π A F] of a PER
    [A] and a family [F] that respects it, the equality of [Fun A F] and
    [Fun A' F'], and the PER laws proved simultaneously with the
    definition. Departures:
    - C1c has no universes, so types are syntax and both relations are
      defined by recursion on the type, not inductive-recursively; a
      type closure stands for a semantic type, and [cper] at a closure
      is the PER only when [cteq] relates the closure to some closure.
    - Relations are on the computations of Computations.v, not on
      values: the fuel an application needs may differ from stage to
      stage. At [bool], two computations relate when, at each stage,
      both eventually read the same normal form, each reads only normal
      forms, and each reads [true] or [false] at a stage only if it
      reads it at every later stage, so that [if] selects a branch
      from the stage its scrutinee is canonical on.
    - Π is Kripke over renamings of term variables and stages, the
      binders that readback passes; a path relates at every stage and
      dimension, and at [0] and [1] to its type's endpoints. Σ relates
      the projections, and asks of a neutral reading of either side
      that its family be equal to [B]'s, so that reflection can glue
      second projections whose first projections are read at later
      stages (decided 2026-10-21; backlog). The equality of Σ closures
      is then Kripke too, so that this clause moves between equal
      closures (NbePerLaws.v). A function's family is read at the left argument, as
      Abel's [Π A F] reads [F(a)].
    - Related computations are regular, reading pointwise equal stages
      alike, since stages compose only up to pointwise equality, and
      monotone in the fuel, since a neutral path's endpoint is read
      with one fuel less than the path (NbeCofinal.v).
    Departures for Glue types, after Sterling and Angiuli, Normalization
    for Cubical Type Theory, LICS 2021, arXiv 2101.11479v2, Fig. 7
    (p. 9), whose normal forms of Glue types are partial, defined on the
    cofibration:
    - A Glue type whose cofibration holds at the stage is its [T], as
      the rule [TE_glue_face] says; [cteq] compares a closure with the
      head of the other ([ty_head]), so that the recursion stays on the
      left type.
    - Off its cofibration, two computations relate at a Glue type when
      their [unglue]s relate at [B], and they relate at [T] from every
      later stage where the cofibration holds, where readback reads
      them (the decision of 2026-10-22 in the backlog, option (a)).
    - Two Glue closures off their cofibrations are equal when the
      cofibrations hold at the same later stages, [B] and [B'] are
      equal, and so are [T] and [T'] where the cofibrations hold; when
      the functions of their equivalences send related arguments to
      related results; and when their [unglue]s interchange on related
      computations. The last is a gluing of [B]'s relation stage by
      stage, which C1c proves only after these laws (NbeReify.v), so it
      is asked here, at the closure and at every later stage off the
      cofibration, as the conjuncts of [Σ] are; with the [unglue]s of
      the right closure related at the left one, since the recursion
      is on the left type. The equality of [T] and [T'] is asked at the
      stages twice shifted too, where the premises of the shifted
      interchange read [T], since NbePerLaws.v has no extensionality
      in the closure to move between the two.
    Departures for the circle, after Sterling and Angiuli's
    computability at the circle (arXiv 2101.11479v2, Fig. 10, p. 21), as
    C3's [s1v] (OpenComputability.v) restates it:
    - At each stage, two computations relate at the circle by [cs1]:
      both read the same normal form from some fuel on ([base], [loop]
      at a dimension or a neutral), or both read stuck compositions with
      the same dimensions and cofibrations that hold at the same stages,
      whose tubes relate at every stage where the cofibration holds,
      whose bases relate at every stage, and whose tube at the source
      relates to its own base where the cofibration holds, as the
      premises of composition ([ckan_at], NbeKan.v) ask. [cs1] is
      inductive, as [s1v] is, so that [s1ind] can be related by
      induction on it; [cper] at the circle asks it at every stage.
    - The tube is related only where the cofibration holds, since it is
      typed only there; this answers the question that C3's Dec plan
      left open after similarity (Similarity.v), which relates tubes at
      every stage.
    - Coherence and stability (the decision of 2026-10-23): a normal
      form [base] or [loop] at a dimension is read as its action at
      every stage ([cs1stab]), and a stuck composition carries, at every
      stage, its relation to its base along a trivial direction, to its
      tube where its cofibration holds, and between its tube and base and
      those of its own shifts ([s1coh]), with its stuckness at every
      stage off the cofibration ([s1stuck]), so that [s1ind] on it can
      be related to [s1ind_com] by induction on [cs1].

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.Computations, CartesianCircle.StageLaws,
    CartesianInterval.Decision, CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianCircle Require Export StageLaws Computations.
Import ListNotations.

(** * Normal forms at [bool] *)

(** [g] reads the normal form [x] from some fuel on. *)
Definition evnf (g : nat -> rd) (x : tm) : Prop :=
  exists m, forall m', m <= m' -> rnfo (g m') = Some x.

Lemma evnf_sandwich f g x : (forall n, rle (f n) (g n)) -> (forall n, rle (g n) (f (S n))) ->
  evnf f x <-> evnf g x.
Proof.
  intros H1 H2; split; intros (m & H).
  - exists m; intros m' Hm; apply (rnfo_le _ _ _ (H1 m')), H, Hm.
  - exists (S m); intros [| m'] Hm; [lia |]; apply (rnfo_le _ _ _ (H2 m')), H; lia.
Qed.

Lemma evnf_succ g x : evnf g x <-> evnf (fun n => g (S n)) x.
Proof.
  split; intros (m & H); [exists m; intros m' Hm; apply H; lia |].
  exists (S m); intros [| m'] Hm; [lia |]; apply H; lia.
Qed.

Lemma evnf_ext f g x : (forall n, rnfo (f n) = rnfo (g n)) -> evnf f x -> evnf g x.
Proof. intros E (m & H); exists m; intros m' Hm; rewrite <- E; apply H, Hm. Qed.

Lemma evnf_unique g x y : evnf g x -> evnf g y -> x = y.
Proof.
  intros (m & H) (m' & H').
  pose proof (H _ (Nat.le_max_l m m')) as E; rewrite (H' _ (Nat.le_max_r m m')) in E.
  congruence.
Qed.

(** [c] reads [t] at the stage [σ] with every fuel from some fuel on. *)
Definition cnf (c : comp) (sigma : stage) (t : tm) : Prop := evnf (fun m => c m sigma) t.

Lemma cnf_unique c sigma t t' : cnf c sigma t -> cnf c sigma t' -> t = t'.
Proof. apply evnf_unique. Qed.

Lemma cnf_mono c sigma m t : cmono c -> rnfo (c m sigma) = Some t -> cnf c sigma t.
Proof. intros Hc H. exists m; intros m' Hm. eapply rnfo_le; [apply Hc, Hm | exact H]. Qed.

(** * The head of a type *)

(** At the stage [δ], a Glue type whose cofibration holds is its [T]. *)
Fixpoint ty_head (A : ty) (delta : stage) : ty :=
  match A with
  | TGlue a T _ _ => if decide [] (csubst delta a) then ty_head T delta else A
  | _ => A
  end.

(** * The circle at one stage *)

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

(** [cs1 c c']: at the stage [dvar], [c] and [c'] are equal elements of
    the circle. A tube is read at [dscons x σ], the stage [σ] extended
    by the direction at [x]. Each side is coherent at the later stages:
    a reading of [base] or [loop] stays one ([cs1stab]), and a stuck
    composition is related to what it is at each later stage
    ([s1coh], [s1stuck]), so that [s1ind] at a later stage is a case
    of the induction on [cs1]. *)
Inductive cs1 : comp -> comp -> Prop :=
| cs1_nf c c' t : crnf c t -> crnf c' t -> cs1stab c t -> cs1stab c' t -> cs1 c c'
| cs1_hcom c c' r r' a a' :
    chcom c r r' a -> chcom c' r r' a' ->
    (forall sigma, Semantics.sat sigma a <-> Semantics.sat sigma a') ->
    (forall sigma x, Semantics.sat sigma a ->
       cs1 (comp_shift (dscons x sigma) (chtube c)) (comp_shift (dscons x sigma) (chtube c'))) ->
    (forall sigma, cs1 (comp_shift sigma (chbase c)) (comp_shift sigma (chbase c'))) ->
    (forall sigma, Semantics.sat sigma a ->
       cs1 (comp_shift (dscons (dsubst sigma r) sigma) (chtube c)) (comp_shift sigma (chbase c))) ->
    (forall sigma, Semantics.sat sigma a' ->
       cs1 (comp_shift (dscons (dsubst sigma r) sigma) (chtube c')) (comp_shift sigma (chbase c'))) ->
    (forall d d', s1coh c r r' a d d' -> cs1 d d') -> s1stuck c r r' a ->
    (forall d d', s1coh c' r r' a' d d' -> cs1 d d') -> s1stuck c' r r' a' ->
    cs1 c c'.

(** * The relations *)

(** A computation is regular when it is monotone in the fuel and at
    each fuel reads pointwise equal stages alike (StageLaws.v), as
    evaluation's values do. *)
Definition creg (c : comp) : Prop := cmono c /\ forall m, vrel (c m) (c m).

(** A computation is stable at [bool] when it reads [true] or [false]
    at a stage only if it reads it at every later stage: a scrutinee
    that selects a branch at a stage selects it from that stage on. *)
Definition cstable (c : comp) : Prop :=
  forall sigma s t, t = ttrue \/ t = tfalse -> cnf c sigma t -> cnf c (dcomp s sigma) t.

(** A reading at [bool] is a normal form, or undefined. *)
Definition rnfs (a : rd) : Prop := a = RBot \/ exists t, a = RNf t.

(** A computation behaves as a boolean when it reads only normal forms
    and is stable: [if] reads a closure, a pair or a path as [abort],
    but the normal form [abort] as a neutral. *)
Definition cbool (c : comp) : Prop := (forall m sigma, rnfs (c m sigma)) /\ cstable c.

(** The environment of a reading that is a reflected neutral, and
    [vbot] for any other reading. *)
Definition rd_env (a : rd) : nat -> val :=
  match a with RNe _ rho _ _ => rho | _ => fun _ => vbot end.

(** The environment of the neutral readings of [c] at the stage [σ],
    fuel by fuel. *)
Definition cne_env (c : comp) (sigma : stage) : cenv := fun k m => rd_env (c m sigma) k.

(** [cper A ρ δ c c']: [c] and [c'] are equal at [A]'s instance under
    [ρ] and [δ]; both are regular. [cteq A ρ δ A' ρ' δ']: the closures
    are equal types; a family is asked to respect [cper] at the left
    closure, as Abel's [F ∈ A → Per]. At [Σ A B], a neutral reading of
    either side, at every renaming and stage, reflects at a family
    equal to [B]'s instance at related first projections: [csnd] reads
    a neutral's family at first projections read at later stages, and
    reflection needs that family to be [B]'s. *)
Fixpoint cper (A : ty) (rho : cenv) (delta : stage) (c c' : comp) {struct A} : Prop :=
  creg c /\ creg c' /\
  match A with
  | TBool => cbool c /\ cbool c' /\ forall sigma, exists t, cnf c sigma t /\ cnf c' sigma t
  | TS1 => forall sigma, cs1 (comp_shift sigma c) (comp_shift sigma c')
  | TPi A B =>
      forall xi sigma a a',
        cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a' ->
        cper B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
          (capp (cren xi (comp_shift sigma c)) a) (capp (cren xi (comp_shift sigma c')) a')
  | TSigma A B =>
      cper A rho delta (cfst c) (cfst c') /\
      cper B (ccons (cfst c) rho) delta (csnd c) (csnd c') /\
      forall d xi sigma m A1 B1 rho1 delta1 e, d = c \/ d = c' ->
        d m sigma = RNe (TSigma A1 B1) rho1 delta1 e ->
        forall a a', cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a' ->
        cteq B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
          B1 (ccons a' (cenv_ren xi (cne_env d sigma))) delta1
  | TPath A a0 a1 =>
      (forall sigma r,
         cper A (cenv_shift sigma rho) (dscons r (dcomp sigma delta))
           (cpapp (comp_shift sigma c) r) (cpapp (comp_shift sigma c') r)) /\
      cper A rho (dscons d0 delta) (cpapp c d0) (ceval a0 rho delta) /\
      cper A rho (dscons d0 delta) (cpapp c' d0) (ceval a0 rho delta) /\
      cper A rho (dscons d1 delta) (cpapp c d1) (ceval a1 rho delta) /\
      cper A rho (dscons d1 delta) (cpapp c' d1) (ceval a1 rho delta)
  | TGlue a T f B =>
      if decide [] (csubst delta a) then cper T rho delta c c'
      else
        cper B rho delta (cunglue a rho delta (ceval f rho delta) c)
          (cunglue a rho delta (ceval f rho delta) c') /\
        forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
          cper T (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma c)
            (comp_shift sigma c')
  end
with cteq (A : ty) (rho : cenv) (delta : stage) (A' : ty) (rho' : cenv)
  (delta' : stage) {struct A} : Prop :=
  match A, ty_head A' delta' with
  | TBool, TBool => True
  | TS1, TS1 => True
  | TPi A B, TPi A' B' =>
      (forall xi sigma,
         cteq A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
           A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta')) /\
      (forall xi sigma a a',
         cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a' ->
         cteq B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
           B' (ccons a' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta'))
  | TSigma A B, TSigma A' B' =>
      cteq A rho delta A' rho' delta' /\
      (forall a a', cper A rho delta a a' ->
         cteq B (ccons a rho) delta B' (ccons a' rho') delta') /\
      (forall xi sigma,
         cteq A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
           A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta')) /\
      (forall xi sigma a a',
         cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a' ->
         cteq B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
           B' (ccons a' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta'))
  | TPath A a0 a1, TPath A' a0' a1' =>
      (forall sigma r,
         cteq A (cenv_shift sigma rho) (dscons r (dcomp sigma delta))
           A' (cenv_shift sigma rho') (dscons r (dcomp sigma delta'))) /\
      cteq A rho (dscons d0 delta) A' rho' (dscons d0 delta') /\
      cteq A rho (dscons d1 delta) A' rho' (dscons d1 delta') /\
      cper A rho (dscons d0 delta) (ceval a0 rho delta) (ceval a0' rho' delta') /\
      cper A rho (dscons d1 delta) (ceval a1 rho delta) (ceval a1' rho' delta')
  | TGlue a T f B, TGlue a' T' f' B' =>
      if decide [] (csubst delta a) then cteq T rho delta A' rho' delta'
      else
        (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                       = decide [] (csubst (dcomp sigma delta') a')) /\
        cteq B rho delta B' rho' delta' /\
        (forall sigma,
           cteq B (cenv_shift sigma rho) (dcomp sigma delta)
             B' (cenv_shift sigma rho') (dcomp sigma delta')) /\
        (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
           cteq T (cenv_shift sigma rho) (dcomp sigma delta)
             T' (cenv_shift sigma rho') (dcomp sigma delta')) /\
        (forall sigma s, decide [] (csubst (dcomp s (dcomp sigma delta)) a) = true ->
           cteq T (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta))
             T' (cenv_shift s (cenv_shift sigma rho')) (dcomp s (dcomp sigma delta'))) /\
        (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true -> forall x x',
           cper T (cenv_shift sigma rho) (dcomp sigma delta) x x' ->
           cper B (cenv_shift sigma rho) (dcomp sigma delta)
             (capp (cfst (ceval f (cenv_shift sigma rho) (dcomp sigma delta))) x)
             (capp (cfst (ceval f' (cenv_shift sigma rho') (dcomp sigma delta'))) x')) /\
        (forall c c', creg c -> creg c' ->
           cper B rho delta (cunglue a rho delta (ceval f rho delta) c)
             (cunglue a rho delta (ceval f rho delta) c') ->
           (forall s, decide [] (csubst (dcomp s delta) a) = true ->
              cper T (cenv_shift s rho) (dcomp s delta) (comp_shift s c) (comp_shift s c')) ->
           cper B rho delta (cunglue a rho delta (ceval f rho delta) c)
             (cunglue a' rho' delta' (ceval f' rho' delta') c')) /\
        (forall c c', creg c -> creg c' ->
           cper B rho delta (cunglue a' rho' delta' (ceval f' rho' delta') c)
             (cunglue a' rho' delta' (ceval f' rho' delta') c') ->
           (forall s, decide [] (csubst (dcomp s delta) a) = true ->
              cper T (cenv_shift s rho) (dcomp s delta) (comp_shift s c) (comp_shift s c')) ->
           cper B rho delta (cunglue a rho delta (ceval f rho delta) c)
             (cunglue a' rho' delta' (ceval f' rho' delta') c')) /\
        (forall sigma c c', decide [] (csubst (dcomp sigma delta) a) = false ->
           creg c -> creg c' ->
           cper B (cenv_shift sigma rho) (dcomp sigma delta)
             (cunglue a (cenv_shift sigma rho) (dcomp sigma delta)
                (ceval f (cenv_shift sigma rho) (dcomp sigma delta)) c)
             (cunglue a (cenv_shift sigma rho) (dcomp sigma delta)
                (ceval f (cenv_shift sigma rho) (dcomp sigma delta)) c') ->
           (forall s, decide [] (csubst (dcomp s (dcomp sigma delta)) a) = true ->
              cper T (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta))
                (comp_shift s c) (comp_shift s c')) ->
           cper B (cenv_shift sigma rho) (dcomp sigma delta)
             (cunglue a (cenv_shift sigma rho) (dcomp sigma delta)
                (ceval f (cenv_shift sigma rho) (dcomp sigma delta)) c)
             (cunglue a' (cenv_shift sigma rho') (dcomp sigma delta')
                (ceval f' (cenv_shift sigma rho') (dcomp sigma delta')) c')) /\
        (forall sigma c c', decide [] (csubst (dcomp sigma delta) a) = false ->
           creg c -> creg c' ->
           cper B (cenv_shift sigma rho) (dcomp sigma delta)
             (cunglue a' (cenv_shift sigma rho') (dcomp sigma delta')
                (ceval f' (cenv_shift sigma rho') (dcomp sigma delta')) c)
             (cunglue a' (cenv_shift sigma rho') (dcomp sigma delta')
                (ceval f' (cenv_shift sigma rho') (dcomp sigma delta')) c') ->
           (forall s, decide [] (csubst (dcomp s (dcomp sigma delta)) a) = true ->
              cper T (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta))
                (comp_shift s c) (comp_shift s c')) ->
           cper B (cenv_shift sigma rho) (dcomp sigma delta)
             (cunglue a (cenv_shift sigma rho) (dcomp sigma delta)
                (ceval f (cenv_shift sigma rho) (dcomp sigma delta)) c)
             (cunglue a' (cenv_shift sigma rho') (dcomp sigma delta')
                (ceval f' (cenv_shift sigma rho') (dcomp sigma delta')) c'))
  | TGlue a T _ _, _ =>
      if decide [] (csubst delta a) then cteq T rho delta A' rho' delta' else False
  | _, _ => False
  end.

(** * The head of a closure *)

Lemma ty_head_idem A delta : ty_head (ty_head A delta) delta = ty_head A delta.
Proof.
  induction A; simpl; try reflexivity.
  destruct (decide _ _) eqn:E; [exact IHA1 | simpl; rewrite E; reflexivity].
Qed.

(** A head that is a Glue type is off its cofibration. *)
Lemma ty_head_off A delta a T f B :
  ty_head A delta = TGlue a T f B -> decide [] (csubst delta a) = false.
Proof.
  induction A; simpl; try discriminate.
  destruct (decide [] (csubst delta c)) eqn:E; [exact IHA1 |].
  intros H; injection H as -> _ _ _; exact E.
Qed.

Lemma cper_reg A rho delta c c' : cper A rho delta c c' -> creg c /\ creg c'.
Proof. destruct A; intros (H1 & H2 & _); split; assumption. Qed.

(** A closure relates as its head. *)
Lemma cper_head A rho delta c c' : cper A rho delta c c' <-> cper (ty_head A delta) rho delta c c'.
Proof.
  induction A; simpl; try reflexivity.
  destruct (decide _ _) eqn:E; [| simpl; rewrite E; reflexivity].
  rewrite <- IHA1; split; [intros (_ & _ & H); exact H |].
  intros H; destruct (cper_reg _ _ _ _ _ H) as (R & R'); exact (conj R (conj R' H)).
Qed.

Lemma cteq_head_l A rho delta A' rho' delta' :
  cteq A rho delta A' rho' delta' <-> cteq (ty_head A delta) rho delta A' rho' delta'.
Proof.
  induction A; simpl; try reflexivity.
  destruct (decide _ _) eqn:E; [| simpl; rewrite E; reflexivity].
  rewrite <- IHA1; destruct (ty_head A' delta'); reflexivity.
Qed.

Lemma cteq_head_r A : forall rho delta A' rho' delta',
  cteq A rho delta A' rho' delta' <-> cteq A rho delta (ty_head A' delta') rho' delta'.
Proof.
  induction A; intros rho delta A' rho' delta'; simpl; rewrite ?ty_head_idem; try reflexivity.
  destruct (decide [] (csubst delta c)); [| reflexivity].
  pose proof (IHA1 rho delta A' rho' delta') as I.
  destruct (ty_head A' delta') eqn:E; rewrite <- E in I |- *; exact I.
Qed.

(** * Examples *)

(** The constant [true] relates to itself at [bool], at every closure. *)
Example cper_true rho delta : cper TBool rho delta (fun _ => vtrue) (fun _ => vtrue).
Proof.
  assert (R : creg (fun _ => vtrue))
    by (split; [intros m m' _ sigma; apply rle_refl | intros m; apply (vrel_nf ttrue)]).
  assert (S : cbool (fun _ => vtrue))
    by (split; [intros m sigma; right; exists ttrue; reflexivity
               | intros sigma s t _ (m & H); exists m; exact H]).
  split; [exact R | split; [exact R |]]. split; [exact S | split; [exact S |]].
  intros sigma; exists ttrue; split; exists 0; reflexivity.
Qed.

(** [base] relates to itself at the circle, at every closure. *)
Example cper_base rho delta : cper TS1 rho delta (fun _ => vbase) (fun _ => vbase).
Proof.
  assert (R : creg (fun _ => vbase))
    by (split; [intros m m' _ sigma; apply rle_refl | intros m; apply (vrel_nf tbase)]).
  split; [exact R | split; [exact R |]].
  intros sigma; apply (cs1_nf _ _ tbase); try (exists 0; intros m _; reflexivity);
    intros _ s; exists 0; intros m _; reflexivity.
Qed.

(** The closure of [bool → bool] is equal to itself. *)
Example cteq_pi_bool rho delta : cteq (TPi TBool TBool) rho delta (TPi TBool TBool) rho delta.
Proof. split; intros; exact I. Qed.

(** The closure of [bool × bool] is equal to itself, at every renaming
    and stage. *)
Example cteq_sigma_bool rho delta :
  cteq (TSigma TBool TBool) rho delta (TSigma TBool TBool) rho delta.
Proof. repeat split; intros; exact I. Qed.

(** A Glue type along [0 = 0] relates as its [T]. *)
Example cper_glue_face rho delta f :
  cper (TGlue (ceq d0 d0) TBool f TBool) rho delta (fun _ => vtrue) (fun _ => vtrue).
Proof. apply cper_head; exact (cper_true rho delta). Qed.
