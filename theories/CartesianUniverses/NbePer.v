(** The relations of C4's completeness model on computations: [teq_],
    the equality of type closures (a type, an environment of
    computations and a stage), an inductive relation that carries the
    relation of the closures' computations as an index, with the
    relation at a universe [TU j] as a parameter, asked below the
    level; [uels], the relations at the universes, by recursion on the
    level; and [teq], the equality at a level. Their laws come in the
    later parts of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's NbePer.v (CartesianCircle),
    whose [cper] and [cteq] are fixpoints on the type, and McTT,
    theories/Core/Semantic/PER/Definitions.v at commit 2643df3 (MIT),
    whose [per_univ_elem_core] carries its element relation as an
    index, given up to equivalence ([<~>]), with the relations of a
    type's parts as further indices, and whose [per_univ_elem] relates
    the universe at a lower level by recursion on the level (the
    decision of 2026-10-31 on C4's relations). C3's departures stay.
    Departures:
    - Each clause of C3's [cteq] is a constructor, and C3's [cper] at
      the type is the constructor's relation ([releq]), in which C3's
      [cper] at a part is the index of the part's derivation; the
      relation at a family is indexed by both arguments, as McTT's
      [out_rel]. C3's [ty_head] on the right becomes constructors that
      unfold, on the right, a Glue type whose cofibration holds and a
      [TEl t] whose [t] reads a code, only against a left closure at
      its head ([lhead]), so that a pair of closures has one shape of
      derivation.
    - At [TEl t], a code read at the identity stage is unfolded to its
      decoding ([teq_el_l], [teq_el_r]), as readback and reflection do
      (Evaluation.v), at every code that [t] reads at some fuel, which
      monotonicity in the fuel makes one code up to pointwise equal
      stages. A computation reads each stage on its own, so a code
      read at the identity stage need not be read, shifted, at a later
      one; the clauses ask that [t] read at every stage a code, equal
      to the shift of the code it reads at the identity stage, or a
      neutral code ([ccodes]), with [TEl t] there related to the shift
      of the decoding at the identity stage, so that they hold under
      stages (the decisions of 2026-10-31 on the clauses at [TEl] and
      of 2026-11-04 on the clauses at [TEl] for codes that turn
      neutral); two neutral codes ask the same of each term from every
      stage where it reads a code. Both clauses, and [teq_ne], ask
      that every code their terms read be at its head ([cheads]; the
      decision of 2026-11-05 on the route of part (n3d8h2b)).
      Two neutral codes with the same normal form,
      lifts aside, relate ([teq_ne]), and their computations relate at
      each stage by their normal forms where the codes are neutral and
      by the decodings' relation where a later stage makes them codes.
    - At a universe [TU j], two computations relate when at every
      stage they read the same neutral code, or codes whose decodings
      are equal at the level [j] under every renaming of their
      environments ([univ_rel]), so that it holds of renamings of
      related computations (the decision of 2026-10-31 on the law
      under renamings), and that read back alike at [j] at every stage
      and renaming ([urb_rel]), since codes with equal decodings need
      not read back alike (the decision of 2026-10-31 on the split of
      (n3d7b)), and each of whose codes persist to later stages as
      codes or neutral codes, equal there under every renaming to the
      shifts of their decodings, where a neutral code by [TEl]
      ([unat]), as [teq_el_l] and [teq_ne] ask of the codes
      a decoded term reads (the decision of 2026-11-01 on the split of
      (n3d8e)), and at their heads ([cheads]: decoding neither to a
      decoding nor to a Glue type whose cofibration holds; the decision
      of 2026-11-05 on the route of (n3d8h2b)), and the Kan clause of each side at the decodings of the
      codes it reads, stage by stage ([ukel], NbeKanClause.v), which
      reflection and gluing at a universe give with no condition (the
      decisions of 2026-11-05 on how gluing at a universe gets the
      clause and on the order of parts (n3d8h1c) and (n3d8h1d2));
      [teq_ l] relates [TU j]
      only for [j] below [l], so that [uels] is a fixpoint on the
      level, where McTT's is by well-founded recursion.
    - At [Σ A B], C3's clause on neutral readings, a type equality
      inside the relation, would occur not strictly positively; it is
      stated through the indices instead (the decision of 2026-10-31
      on the clause at Σ): the reflection of a neutral term at the
      neutral's family is related by the family's relation to its
      reflection at [B]'s instance. Moving that clause to the swapped
      closures, in symmetry, needs the reflections at [B]'s and [B']'s
      instances related, which [teq_sigma] asks (the decision of
      2026-10-31 on symmetry at Σ), as reflection is to give (part
      (n3d7)).
    - At [Σ A B], the relation also asks of each side, under every
      renaming and stage, its second projection at any first projection
      related to its own ([csnd_at]) to be related to its second
      projection: C3's gluing at Σ reads a neutral pair's family
      through its clause, and this conjunct stands in for it (the
      decision of 2026-11-01 on what [cagree] asks).
    - At a Glue type, C3's clause relates the two equivalences only by
      their functions; composition at a Glue type reads their
      contractions too, so [teq_glue] also asks, at every later stage
      where the cofibration holds, a derivation from [equiv T B] to
      [equiv T' B'] (Equivalences.v) whose relation relates [f] and
      [f'] (the decision of 2026-11-05 revising the content of
      (n3d8g7c4b2)).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbePerS1, CartesianUniverses.Computations,
    CartesianUniverses.StageLaws, CartesianUniverses.NbeKanClause,
    CartesianUniverses.Equivalences, CartesianInterval.Decision,
    CartesianInterval.Stages, CartesianInterval.StageDecisions, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianInterval Require Stages StageDecisions.
From Loquat.CartesianUniverses Require Export StageLaws Computations NbePerS1 NbeKanClause.
From Loquat.CartesianUniverses Require Import Equivalences.
Import ListNotations.

(** * Normal forms at [bool] *)

(** [g] reads the normal form [x] from some fuel on. *)
Definition evnf (g : nat -> rd) (x : tm) : Prop :=
  exists m, forall m', m <= m' -> rnfo (g m') = Some x.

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

(** * Computations and their readings *)

(** A computation is stable at [bool] when it reads [true] or [false]
    at a stage only if it reads it at every later stage. *)
Definition cstable (c : comp) : Prop :=
  forall sigma s t, t = ttrue \/ t = tfalse -> cnf c sigma t -> cnf c (dcomp s sigma) t.

(** A reading at [bool] is a normal form, or undefined. *)
Definition rnfs (a : rd) : Prop := a = RBot \/ exists t, a = RNf t.

(** A computation behaves as a boolean when it reads only normal forms
    and is stable. C3's [cbool]; [cbool] is C4's code of [bool]. *)
Definition cboolean (c : comp) : Prop := (forall m sigma, rnfs (c m sigma)) /\ cstable c.

(** The environment of a reading that is a reflected neutral, and
    [vbot] for any other reading. *)
Definition rd_env (a : rd) : nat -> val :=
  match a with RNe _ rho _ _ => rho | _ => fun _ => vbot end.

(** The environment of the neutral readings of [c] at the stage [σ],
    fuel by fuel. *)
Definition cne_env (c : comp) (sigma : stage) : cenv := fun k m => rd_env (c m sigma) k.

(** [c] reads at the stage [σ], at some fuel, the neutral code [e]. *)
Definition ccne (c : comp) (sigma : stage) (e : tm) : Prop := exists m, c m sigma = RNf e.

(** [c] reads at the stage [σ] a code or a neutral code. *)
Definition cread (c : comp) (sigma : stage) : Prop :=
  (exists A1 delta1, ccode c sigma A1 delta1) \/ (exists e, ccne c sigma e).

(** [c] reads a code at the identity stage, and a code or a neutral
    code at every stage. *)
Definition ccodes (c : comp) : Prop :=
  (exists A1 delta1, ccode c dvar A1 delta1) /\ forall sigma, cread c sigma.

(** A computation that reads a code at every stage meets [ccodes]. *)
Lemma ccodes_all c : (forall sigma, exists A1 delta1, ccode c sigma A1 delta1) -> ccodes c.
Proof. intros H; split; [apply H | intros sigma; left; apply H]. Qed.

(** [chead A δ]: the decoding [A] of a code read at [δ] is at its head,
    as every code that evaluation reads is (Evaluation.v): neither a
    decoding nor a Glue type whose cofibration holds. *)
Definition chead (A : ty) (delta : stage) : Prop :=
  match A with
  | TEl _ => False
  | TGlue a _ _ _ => decide [] (csubst delta a) = false
  | _ => True
  end.

(** [cheads c]: every code [c] reads, at every stage, is at its head. *)
Definition cheads (c : comp) : Prop :=
  forall sigma A1 delta1, ccode c sigma A1 delta1 -> chead A1 delta1.

(** At pointwise equal stages. *)
Lemma chead_seq A d d' : seq d d' -> chead A d -> chead A d'.
Proof. intros S; destruct A; cbn [chead]; try tauto; rewrite (Stages.csubst_seq _ _ _ S); tauto. Qed.

(** Renamed and substituted, at a stage composed with the
    substitution. *)
Lemma chead_sim xi tau A d d' : seq (dcomp d tau) d' ->
  chead (ty_ren xi (ty_dsubst tau A)) d <-> chead A d'.
Proof.
  intros S; destruct A; cbn [ty_dsubst ty_ren chead]; try tauto.
  rewrite (StageDecisions.decide_sim _ _ _ _ S); tauto.
Qed.

(** Lifted. *)
Lemma chead_lift A d : chead (ty_lift A) d <-> chead A d.
Proof. destruct A; cbn [ty_lift chead]; tauto. Qed.

(** Shifted. *)
Lemma cheads_shift tau c : cheads c -> cheads (comp_shift tau c).
Proof. intros H sigma A1 d1 Hc; exact (H (dcomp sigma tau) A1 d1 Hc). Qed.

(** Reflection of the neutral [e] at a type closure, fuel by fuel. *)
Definition creflect (A : ty) (rho : cenv) (delta : stage) (e : tm) : comp :=
  fun m => vreflect m A (cat rho m) delta e.

(** A neutral term that reflection does not read as a canonical form of
    [bool] or the circle. *)
Definition nterm (e : tm) : Prop := ~ (e = ttrue \/ e = tfalse) /\ ~ s1canon e.

(** * Relations on computations *)

(** Relations with the same pairs. *)
Definition releq (R R' : crel) : Prop := forall c c', R c c' <-> R' c c'.

(** The relation at [bool]. *)
Definition bool_rel : crel := fun c c' =>
  creg c /\ creg c' /\ cboolean c /\ cboolean c' /\
  forall sigma, exists t, cnf c sigma t /\ cnf c' sigma t.

(** The relation at the circle. *)
Definition s1_rel : crel := fun c c' =>
  creg c /\ creg c' /\ forall sigma, s1per (comp_shift sigma c) (comp_shift sigma c').

(** The relation at a universe, given the equality [E] of the types its
    codes decode to: at every stage, both sides read the same neutral
    code, or codes whose decodings are equal under every renaming of
    their environments. *)
Definition univ_rel (E : ty -> cenv -> stage -> ty -> cenv -> stage -> crel -> Prop) : crel :=
  fun c c' => creg c /\ creg c' /\ forall xi sigma,
    (exists e, ccne c sigma e /\ ccne c' sigma e) \/
    (exists A delta1 A' delta1' R, ccode c sigma A delta1 /\ ccode c' sigma A' delta1' /\
       E A (cenv_ren xi (ccode_env c sigma)) delta1 A' (cenv_ren xi (ccode_env c' sigma)) delta1' R).

(** [c] reads back at the universe [TU j] to [t], at some fuel. *)
Definition urb (j : nat) (c : comp) (t : tm) : Prop :=
  exists m, readback m (TU j) (fun _ => vbot) dvar (c m) = Some t.

(** Two computations read back alike at the universe [TU j], at every
    stage and under every renaming. *)
Definition urb_rel (j : nat) : crel := fun c c' => forall xi sigma, exists t,
  urb j (cren xi (comp_shift sigma c)) t /\ urb j (cren xi (comp_shift sigma c')) t.

(** The codes [c] reads persist: after a stage [σ] where [c] reads a
    code, it reads a code or a neutral code at every later stage
    [s ∘ σ]; where a code, its decoding there is equal, under every
    renaming, to the shift by [s] of the decoding at [σ]; where a
    neutral code, [TEl (var 0)] under the environment holding only
    [c], renamed and shifted to [s ∘ σ], is equal to that shift; and
    every code [c] reads is at its head ([cheads]; the decision of
    2026-11-05 on the route of C4's Norm part (n3d8h2b)). *)
Definition unat (E : ty -> cenv -> stage -> ty -> cenv -> stage -> crel -> Prop) (c : comp) : Prop :=
  (forall sigma A1 delta1, ccode c sigma A1 delta1 -> forall s, cread c (dcomp s sigma)) /\
  (forall xi sigma s A1 delta1 A2 delta2, ccode c sigma A1 delta1 ->
     ccode c (dcomp s sigma) A2 delta2 ->
     exists R, E A2 (cenv_ren xi (ccode_env c (dcomp s sigma))) delta2
       A1 (cenv_ren xi (cenv_shift s (ccode_env c sigma))) (dcomp s delta1) R) /\
  (forall xi sigma s A1 delta1 e, ccode c sigma A1 delta1 -> ccne c (dcomp s sigma) e ->
     exists R, E (TEl (var 0)) (fun _ => cren xi (comp_shift (dcomp s sigma) c)) dvar
       A1 (cenv_ren xi (cenv_shift s (ccode_env c sigma))) (dcomp s delta1) R) /\
  cheads c.

(** The relation at the universe [TU j]: codes related by [univ_rel]
    that read back alike at [j], each of whose codes persist and are
    natural, and each with the Kan clause at the decodings of the codes
    it reads ([ukel], NbeKanClause.v). A code of a Glue type whose cofibration holds has the
    decoding of its part's code and reads back as it
    ([readback_code], [E_cglue_face]), but is read as a code at every
    stage, where its part may read a neutral code. *)
Definition urel (j : nat) (E : ty -> cenv -> stage -> ty -> cenv -> stage -> crel -> Prop) : crel :=
  fun c c' => univ_rel E c c' /\ urb_rel j c c' /\ unat E c /\ unat E c' /\
    ukel E c /\ ukel E c'.

(** A type closure at its head: neither a Glue type whose cofibration
    holds, nor [TEl t] where [t] reads a code at the identity stage. *)
Definition lhead (A : ty) (rho : cenv) (delta : stage) : Prop :=
  match A with
  | TGlue a _ _ _ => decide [] (csubst delta a) = false
  | TEl t => forall A1 delta1, ~ ccode (ceval t rho delta) dvar A1 delta1
  | _ => True
  end.

(** * The equality of type closures *)

(** [teq_ l U A ρ δ A' ρ' δ' R]: the type closures are equal, at the
    level [l], with [R] the relation of their computations; [U j] is
    the relation at the universe [TU j], asked only below [l]. Each
    clause of C3's [cteq] is a constructor whose relation is C3's
    [cper] at the type, with the relations at the type's parts as
    indices; C3's [ty_head] on the right becomes the constructors that
    unfold a Glue type whose cofibration holds, and a [TEl t] whose [t]
    reads a code, on either side, the right only against a left
    closure at its head. *)
Inductive teq_ (l : nat) (U : nat -> crel)
  : ty -> cenv -> stage -> ty -> cenv -> stage -> crel -> Prop :=
| teq_bool rho delta rho' delta' R :
    releq R bool_rel -> teq_ l U TBool rho delta TBool rho' delta' R
| teq_s1 rho delta rho' delta' R :
    releq R s1_rel -> teq_ l U TS1 rho delta TS1 rho' delta' R
| teq_univ j rho delta rho' delta' R :
    j < l -> releq R (U j) -> teq_ l U (TU j) rho delta (TU j) rho' delta' R
| teq_pi A B rho delta A' B' rho' delta' (RA : (nat -> nat) -> stage -> crel)
    (RB : (nat -> nat) -> stage -> comp -> comp -> crel) R :
    (forall xi sigma,
       teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
         A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma)) ->
    (forall xi sigma a a', RA xi sigma a a' ->
       teq_ l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
         B' (ccons a' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta')
         (RB xi sigma a a')) ->
    releq R (fun c c' => creg c /\ creg c' /\
      forall xi sigma a a', RA xi sigma a a' ->
        RB xi sigma a a' (capp (cren xi (comp_shift sigma c)) a)
          (capp (cren xi (comp_shift sigma c')) a')) ->
    teq_ l U (TPi A B) rho delta (TPi A' B') rho' delta' R
| teq_sigma A B rho delta A' B' rho' delta' (RA0 : crel) (RB0 : comp -> comp -> crel)
    (RA : (nat -> nat) -> stage -> crel) (RB : (nat -> nat) -> stage -> comp -> comp -> crel) R :
    teq_ l U A rho delta A' rho' delta' RA0 ->
    (forall a a', RA0 a a' ->
       teq_ l U B (ccons a rho) delta B' (ccons a' rho') delta' (RB0 a a')) ->
    (forall xi sigma,
       teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
         A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma)) ->
    (forall xi sigma a a', RA xi sigma a a' ->
       teq_ l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
         B' (ccons a' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta')
         (RB xi sigma a a')) ->
    (forall xi sigma a a', RA xi sigma a a' -> forall e', nterm e' ->
       RB xi sigma a a'
         (creflect B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) e')
         (creflect B' (ccons a' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta') e')) ->
    releq R (fun c c' => creg c /\ creg c' /\ RA0 (cfst c) (cfst c') /\
      RB0 (cfst c) (cfst c') (csnd c) (csnd c') /\
      (forall d xi sigma m A1 B1 rho1 delta1 e, d = c \/ d = c' ->
        d m sigma = RNe (TSigma A1 B1) rho1 delta1 e ->
        forall a a', RA xi sigma a a' -> forall e', nterm e' ->
        RB xi sigma a a'
          (creflect B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) e')
          (creflect B1 (ccons a' (cenv_ren xi (cne_env d sigma))) delta1 e')) /\
      forall d xi sigma a, d = c \/ d = c' ->
        RA xi sigma a (cfst (cren xi (comp_shift sigma d))) ->
        RB xi sigma a (cfst (cren xi (comp_shift sigma d)))
          (csnd_at (cren xi (comp_shift sigma d)) a) (csnd (cren xi (comp_shift sigma d)))) ->
    teq_ l U (TSigma A B) rho delta (TSigma A' B') rho' delta' R
| teq_path A a0 a1 rho delta A' a0' a1' rho' delta' (RA : stage -> dim -> crel)
    (RA0 RA1 : crel) R :
    (forall sigma r,
       teq_ l U A (cenv_shift sigma rho) (dscons r (dcomp sigma delta))
         A' (cenv_shift sigma rho') (dscons r (dcomp sigma delta')) (RA sigma r)) ->
    teq_ l U A rho (dscons d0 delta) A' rho' (dscons d0 delta') RA0 ->
    teq_ l U A rho (dscons d1 delta) A' rho' (dscons d1 delta') RA1 ->
    RA0 (ceval a0 rho delta) (ceval a0' rho' delta') ->
    RA1 (ceval a1 rho delta) (ceval a1' rho' delta') ->
    releq R (fun c c' => creg c /\ creg c' /\
      (forall sigma r, RA sigma r (cpapp (comp_shift sigma c) r) (cpapp (comp_shift sigma c') r)) /\
      RA0 (cpapp c d0) (ceval a0 rho delta) /\ RA0 (cpapp c' d0) (ceval a0 rho delta) /\
      RA1 (cpapp c d1) (ceval a1 rho delta) /\ RA1 (cpapp c' d1) (ceval a1 rho delta)) ->
    teq_ l U (TPath A a0 a1) rho delta (TPath A' a0' a1') rho' delta' R
| teq_glue a T f B rho delta a' T' f' B' rho' delta' (RB0 : crel) (RB : stage -> crel)
    (RT : stage -> crel) (RT2 : stage -> stage -> crel) R (RE : stage -> crel) :
    decide [] (csubst delta a) = false -> decide [] (csubst delta' a') = false ->
    (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                   = decide [] (csubst (dcomp sigma delta') a')) ->
    teq_ l U B rho delta B' rho' delta' RB0 ->
    (forall sigma,
       teq_ l U B (cenv_shift sigma rho) (dcomp sigma delta)
         B' (cenv_shift sigma rho') (dcomp sigma delta') (RB sigma)) ->
    (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
       teq_ l U T (cenv_shift sigma rho) (dcomp sigma delta)
         T' (cenv_shift sigma rho') (dcomp sigma delta') (RT sigma)) ->
    (forall sigma s, decide [] (csubst (dcomp s (dcomp sigma delta)) a) = true ->
       teq_ l U T (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta))
         T' (cenv_shift s (cenv_shift sigma rho')) (dcomp s (dcomp sigma delta')) (RT2 sigma s)) ->
    (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true -> forall x x',
       RT sigma x x' ->
       RB sigma (capp (cfst (ceval f (cenv_shift sigma rho) (dcomp sigma delta))) x)
         (capp (cfst (ceval f' (cenv_shift sigma rho') (dcomp sigma delta'))) x')) ->
    (forall c c', creg c -> creg c' ->
       RB0 (cunglue a rho delta (ceval f rho delta) c) (cunglue a rho delta (ceval f rho delta) c') ->
       (forall s, decide [] (csubst (dcomp s delta) a) = true ->
          RT s (comp_shift s c) (comp_shift s c')) ->
       RB0 (cunglue a rho delta (ceval f rho delta) c)
         (cunglue a' rho' delta' (ceval f' rho' delta') c')) ->
    (forall c c', creg c -> creg c' ->
       RB0 (cunglue a' rho' delta' (ceval f' rho' delta') c)
         (cunglue a' rho' delta' (ceval f' rho' delta') c') ->
       (forall s, decide [] (csubst (dcomp s delta) a) = true ->
          RT s (comp_shift s c) (comp_shift s c')) ->
       RB0 (cunglue a rho delta (ceval f rho delta) c)
         (cunglue a' rho' delta' (ceval f' rho' delta') c')) ->
    (forall sigma c c', decide [] (csubst (dcomp sigma delta) a) = false ->
       creg c -> creg c' ->
       RB sigma (cunglue a (cenv_shift sigma rho) (dcomp sigma delta)
                   (ceval f (cenv_shift sigma rho) (dcomp sigma delta)) c)
         (cunglue a (cenv_shift sigma rho) (dcomp sigma delta)
            (ceval f (cenv_shift sigma rho) (dcomp sigma delta)) c') ->
       (forall s, decide [] (csubst (dcomp s (dcomp sigma delta)) a) = true ->
          RT2 sigma s (comp_shift s c) (comp_shift s c')) ->
       RB sigma (cunglue a (cenv_shift sigma rho) (dcomp sigma delta)
                   (ceval f (cenv_shift sigma rho) (dcomp sigma delta)) c)
         (cunglue a' (cenv_shift sigma rho') (dcomp sigma delta')
            (ceval f' (cenv_shift sigma rho') (dcomp sigma delta')) c')) ->
    (forall sigma c c', decide [] (csubst (dcomp sigma delta) a) = false ->
       creg c -> creg c' ->
       RB sigma (cunglue a' (cenv_shift sigma rho') (dcomp sigma delta')
                   (ceval f' (cenv_shift sigma rho') (dcomp sigma delta')) c)
         (cunglue a' (cenv_shift sigma rho') (dcomp sigma delta')
            (ceval f' (cenv_shift sigma rho') (dcomp sigma delta')) c') ->
       (forall s, decide [] (csubst (dcomp s (dcomp sigma delta)) a) = true ->
          RT2 sigma s (comp_shift s c) (comp_shift s c')) ->
       RB sigma (cunglue a (cenv_shift sigma rho) (dcomp sigma delta)
                   (ceval f (cenv_shift sigma rho) (dcomp sigma delta)) c)
         (cunglue a' (cenv_shift sigma rho') (dcomp sigma delta')
            (ceval f' (cenv_shift sigma rho') (dcomp sigma delta')) c')) ->
    releq R (fun c c' => creg c /\ creg c' /\
      RB0 (cunglue a rho delta (ceval f rho delta) c) (cunglue a rho delta (ceval f rho delta) c') /\
      forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
        RT sigma (comp_shift sigma c) (comp_shift sigma c')) ->
    (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
       teq_ l U (equiv T B) (cenv_shift sigma rho) (dcomp sigma delta)
         (equiv T' B') (cenv_shift sigma rho') (dcomp sigma delta') (RE sigma)) ->
    (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
       RE sigma (ceval f (cenv_shift sigma rho) (dcomp sigma delta))
         (ceval f' (cenv_shift sigma rho') (dcomp sigma delta'))) ->
    teq_ l U (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' R
| teq_glue_l a T f B rho delta A' rho' delta' R :
    decide [] (csubst delta a) = true -> teq_ l U T rho delta A' rho' delta' R ->
    teq_ l U (TGlue a T f B) rho delta A' rho' delta' R
| teq_glue_r A rho delta a' T' f' B' rho' delta' R :
    lhead A rho delta -> decide [] (csubst delta' a') = true ->
    teq_ l U A rho delta T' rho' delta' R ->
    teq_ l U A rho delta (TGlue a' T' f' B') rho' delta' R
| teq_el_l t rho delta A' rho' delta' (Rn : stage -> crel) R :
    ccodes (ceval t rho delta) ->
    (forall A1 delta1, ccode (ceval t rho delta) dvar A1 delta1 ->
       teq_ l U A1 (ccode_env (ceval t rho delta) dvar) delta1 A' rho' delta' R) ->
    (forall sigma A1 delta1 A2 delta2, ccode (ceval t rho delta) dvar A1 delta1 ->
       ccode (ceval t rho delta) sigma A2 delta2 ->
       teq_ l U A2 (ccode_env (ceval t rho delta) sigma) delta2
         A1 (cenv_shift sigma (ccode_env (ceval t rho delta) dvar)) (dcomp sigma delta1) (Rn sigma)) ->
    (forall sigma A1 delta1 e, ccode (ceval t rho delta) dvar A1 delta1 -> ccne (ceval t rho delta) sigma e ->
       teq_ l U (TEl t) (cenv_shift sigma rho) (dcomp sigma delta)
         A1 (cenv_shift sigma (ccode_env (ceval t rho delta) dvar)) (dcomp sigma delta1) (Rn sigma)) ->
    cheads (ceval t rho delta) ->
    teq_ l U (TEl t) rho delta A' rho' delta' R
| teq_el_r A rho delta t' rho' delta' (Rn : stage -> crel) R :
    lhead A rho delta ->
    ccodes (ceval t' rho' delta') ->
    (forall A1 delta1, ccode (ceval t' rho' delta') dvar A1 delta1 ->
       teq_ l U A rho delta A1 (ccode_env (ceval t' rho' delta') dvar) delta1 R) ->
    (forall sigma A1 delta1 A2 delta2, ccode (ceval t' rho' delta') dvar A1 delta1 ->
       ccode (ceval t' rho' delta') sigma A2 delta2 ->
       teq_ l U A2 (ccode_env (ceval t' rho' delta') sigma) delta2
         A1 (cenv_shift sigma (ccode_env (ceval t' rho' delta') dvar)) (dcomp sigma delta1) (Rn sigma)) ->
    (forall sigma A1 delta1 e, ccode (ceval t' rho' delta') dvar A1 delta1 -> ccne (ceval t' rho' delta') sigma e ->
       teq_ l U (TEl t') (cenv_shift sigma rho') (dcomp sigma delta')
         A1 (cenv_shift sigma (ccode_env (ceval t' rho' delta') dvar)) (dcomp sigma delta1) (Rn sigma)) ->
    cheads (ceval t' rho' delta') ->
    teq_ l U A rho delta (TEl t') rho' delta' R
| teq_ne t rho delta t' rho' delta' (Rs : stage -> crel) R (Rq Rq' : stage -> stage -> crel) :
    (exists e e', ccne (ceval t rho delta) dvar e /\ ccne (ceval t' rho' delta') dvar e' /\
                  unlift e = unlift e') ->
    (forall sigma,
       (exists e e', ccne (ceval t rho delta) sigma e /\ ccne (ceval t' rho' delta') sigma e' /\
                     unlift e = unlift e') \/
       (exists A1 delta1 A1' delta1', ccode (ceval t rho delta) sigma A1 delta1 /\
                                      ccode (ceval t' rho' delta') sigma A1' delta1')) ->
    (forall sigma A1 delta1 A1' delta1', ccode (ceval t rho delta) sigma A1 delta1 ->
       ccode (ceval t' rho' delta') sigma A1' delta1' ->
       teq_ l U A1 (ccode_env (ceval t rho delta) sigma) delta1
         A1' (ccode_env (ceval t' rho' delta') sigma) delta1' (Rs sigma)) ->
    releq R (fun c c' => creg c /\ creg c' /\ forall sigma,
      ((exists e, ccne (ceval t rho delta) sigma e) -> exists x, cnf c sigma x /\ cnf c' sigma x) /\
      ((exists A1 delta1, ccode (ceval t rho delta) sigma A1 delta1) ->
         Rs sigma (comp_shift sigma c) (comp_shift sigma c'))) ->
    (forall sigma A1 delta1, ccode (ceval t rho delta) sigma A1 delta1 -> forall s,
       cread (ceval t rho delta) (dcomp s sigma)) ->
    (forall sigma s A1 delta1 A2 delta2, ccode (ceval t rho delta) sigma A1 delta1 ->
       ccode (ceval t rho delta) (dcomp s sigma) A2 delta2 ->
       teq_ l U A2 (ccode_env (ceval t rho delta) (dcomp s sigma)) delta2
         A1 (cenv_shift s (ccode_env (ceval t rho delta) sigma)) (dcomp s delta1) (Rq sigma s)) ->
    (forall sigma A1 delta1, ccode (ceval t' rho' delta') sigma A1 delta1 -> forall s,
       cread (ceval t' rho' delta') (dcomp s sigma)) ->
    (forall sigma s A1 delta1 A2 delta2, ccode (ceval t' rho' delta') sigma A1 delta1 ->
       ccode (ceval t' rho' delta') (dcomp s sigma) A2 delta2 ->
       teq_ l U A2 (ccode_env (ceval t' rho' delta') (dcomp s sigma)) delta2
         A1 (cenv_shift s (ccode_env (ceval t' rho' delta') sigma)) (dcomp s delta1) (Rq' sigma s)) ->
    (forall sigma s A1 delta1 e, ccode (ceval t rho delta) sigma A1 delta1 -> ccne (ceval t rho delta) (dcomp s sigma) e ->
       teq_ l U (TEl t) (cenv_shift (dcomp s sigma) rho) (dcomp (dcomp s sigma) delta)
         A1 (cenv_shift s (ccode_env (ceval t rho delta) sigma)) (dcomp s delta1) (Rq sigma s)) ->
    (forall sigma s A1 delta1 e, ccode (ceval t' rho' delta') sigma A1 delta1 -> ccne (ceval t' rho' delta') (dcomp s sigma) e ->
       teq_ l U (TEl t') (cenv_shift (dcomp s sigma) rho') (dcomp (dcomp s sigma) delta')
         A1 (cenv_shift s (ccode_env (ceval t' rho' delta') sigma)) (dcomp s delta1) (Rq' sigma s)) ->
    cheads (ceval t rho delta) -> cheads (ceval t' rho' delta') ->
    teq_ l U (TEl t) rho delta (TEl t') rho' delta' R.

(** * The universes *)

(** [uels l j]: the relation at the universe [TU j], for [j] below
    [l]: codes whose decodings are equal at the level [j], and that
    read back alike at [j]. *)
Fixpoint uels (l : nat) : nat -> crel :=
  match l with
  | 0 => fun _ _ _ => False
  | S l' => fun j => if Nat.eqb j l' then urel l' (teq_ l' (uels l')) else uels l' j
  end.

(** The equality of type closures at the level [l]. *)
Definition teq (l : nat) : ty -> cenv -> stage -> ty -> cenv -> stage -> crel -> Prop :=
  teq_ l (uels l).

(** * Examples *)

Lemma releq_refl R : releq R R.
Proof. intros c c'; reflexivity. Qed.

(** [bool] is a type at every level. *)
Example teq_bool_any l rho delta rho' delta' : teq l TBool rho delta TBool rho' delta' bool_rel.
Proof. apply teq_bool, releq_refl. Qed.

(** Functions from [bool] to [bool] relate when they send related
    arguments, at every renaming and later stage, to related results. *)
Example teq_pi_bool l rho delta rho' delta' :
  teq l (TPi TBool TBool) rho delta (TPi TBool TBool) rho' delta'
    (fun c c' => creg c /\ creg c' /\ forall xi sigma a a', bool_rel a a' ->
       bool_rel (capp (cren xi (comp_shift sigma c)) a) (capp (cren xi (comp_shift sigma c')) a')).
Proof.
  apply (teq_pi _ _ _ _ _ _ _ _ _ _ (fun _ _ => bool_rel) (fun _ _ _ _ => bool_rel));
    [intros; apply teq_bool_any | intros; apply teq_bool_any | apply releq_refl].
Qed.

(** The universe [TU 0] is a type at the level [1], whose elements are
    the codes of the types of the level [0]. *)
Example teq_univ_0 rho delta rho' delta' :
  teq 1 (TU 0) rho delta (TU 0) rho' delta' (urel 0 (teq 0)).
Proof. apply teq_univ; [lia | apply releq_refl]. Qed.

(** No universe is a type at its own level. *)
Example teq_univ_level l rho delta rho' delta' R : ~ teq l (TU l) rho delta (TU l) rho' delta' R.
Proof. intros H; inversion H; lia. Qed.

(** The decoding of the code of [bool] is [bool], on either side. *)
Example teq_el_bool rho delta rho' delta' :
  teq 0 (TEl (cbool 0)) rho delta (TEl (cbool 0)) rho' delta' bool_rel.
Proof.
  assert (C : forall rho delta sigma A1 delta1, ccode (ceval (cbool 0) rho delta) sigma A1 delta1 ->
            A1 = TBool)
    by (intros ? ? ? ? ? (n & rho1 & E); destruct n; cbn in E; [discriminate | injection E as <- _];
        reflexivity).
  assert (X : forall rho delta sigma, exists A1 delta1, ccode (ceval (cbool 0) rho delta) sigma A1 delta1)
    by (intros rho0 delta0 sigma; exists TBool, (dcomp sigma delta0), 1; eexists; reflexivity).
  assert (N : forall rho delta sigma e, ~ ccne (ceval (cbool 0) rho delta) sigma e)
    by (intros ? ? ? ? (n & E); destruct n; discriminate).
  assert (Hh : forall rho delta, cheads (ceval (cbool 0) rho delta))
    by (intros ? ? sigma A1 d1 Hc; rewrite (C _ _ _ _ _ Hc); exact I).
  assert (Rt : forall rho delta rho' delta', teq 0 TBool rho delta (TEl (cbool 0)) rho' delta' bool_rel).
  { intros; apply (teq_el_r _ _ _ _ _ _ _ _ (fun _ => bool_rel)); [exact I | apply ccodes_all, X | | | | apply Hh].
    - intros * Hc; rewrite (C _ _ _ _ _ Hc); apply teq_bool_any.
    - intros * Hc Hc2; rewrite (C _ _ _ _ _ Hc), (C _ _ _ _ _ Hc2); apply teq_bool_any.
    - intros * _ He; destruct (N _ _ _ _ He). }
  apply (teq_el_l _ _ _ _ _ _ _ _ (fun _ => bool_rel)); [apply ccodes_all, X | | | | apply Hh].
  - intros * Hc; rewrite (C _ _ _ _ _ Hc); apply Rt.
  - intros * Hc Hc2; rewrite (C _ _ _ _ _ Hc), (C _ _ _ _ _ Hc2); apply teq_bool_any.
  - intros * _ He; destruct (N _ _ _ _ He).
Qed.
