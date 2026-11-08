(** The relations of C5's completeness model on computations: [teq_],
    the equality of type closures (a type, an environment of
    computations and a stage), an inductive relation that carries the
    relation of the closures' computations as an index, with the
    relation at a universe [TU j] as a parameter, asked below the
    level; [uels], the relations at the universes, by recursion on the
    level; and [teq], the equality at a level. Their laws come in the
    later parts of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbePer.v (CartesianUniverses),
    whose constructors and relations this file keeps; that file's
    header gives the departures and sources of each. Departures for C5:
    - [TNat] and [TEmpty] read normal forms, as [TBool] does, so their
      relations ask the same normal form at every stage. At [TNat] a
      normal form that starts with [tzero] or [tsucc] keeps that shape
      at every later stage, under every predecessor ([nsame]), since
      [natrec] reads it stage by stage. [TUnit] reads [tstar] at every
      stage ([unit_rel]).
    - At [TSum A B] and [TId A a0 a1], where evaluation shows the head
      of a value (an injection, a pair) or reflects a neutral composition,
      the relations ask at every stage and renaming that both sides read
      the same head with related parts, or the same neutral ([sum_at],
      [id_at]); a head persists at later stages ([cstab]). Their elements
      need no normal form at those types beyond the parts.
    - A pair of [TId] carries a cofibration whose path is constant where
      it holds ([T_idpair]). The relation asks both sides' cofibrations
      equal and, where one holds at a later stage, the path constant at
      [a0] there.
    - The neutral readings of a sum and an identity type hold their own
      closures, which [vsumrec] and [vidJ] read to read back the motive,
      so the relations ask those closures related to the type's own, as
      [teq_sigma] asks of a neutral pair's family. As [teq_sigma] does,
      [teq_sum] and [teq_id] also take the reflections of a neutral at
      the two sides related, and [teq_id] the two ends, as [teq_path]
      does: symmetry (NbePerSym.v) moves a clause from the left closure
      to the right through them, the relation's own clauses reading
      only the left.
    - [nterm] also excludes the normal forms [tzero], [tsucc _] and
      [tstar], which reflection would otherwise read as canonical.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval_Conj Require Import Semantics.
From Loquat.CartesianTarget Require Export StageLaws Computations NbePerS1 NbeKanClause.
From Loquat.CartesianTarget Require Import Equivalences.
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
Definition creadc (c : comp) (sigma : stage) : Prop :=
  (exists A1 delta1, ccode c sigma A1 delta1) \/ (exists e, ccne c sigma e).

(** [c] reads a code at the identity stage, and a code or a neutral
    code at every stage. *)
Definition ccodes (c : comp) : Prop :=
  (exists A1 delta1, ccode c dvar A1 delta1) /\ forall sigma, creadc c sigma.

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
Proof. intros S; destruct A; cbn [chead]; try tauto; rewrite (csubst_ext _ _ _ S); tauto. Qed.

(** Renamed and substituted, at a stage composed with the
    substitution. *)
Lemma chead_sim xi tau A d d' : seq (dcomp d tau) d' ->
  chead (ty_ren xi (ty_dsubst tau A)) d <-> chead A d'.
Proof.
  intros S; destruct A; cbn [ty_dsubst ty_ren chead]; try tauto.
  rewrite csubst_comp, (csubst_ext _ _ _ S); tauto.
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
    [bool], the circle, the natural numbers or the unit type. *)
Definition nterm (e : tm) : Prop :=
  ~ (e = ttrue \/ e = tfalse \/ e = tzero \/ e = tstar \/ exists u, e = tsucc u) /\ ~ s1canon e.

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

(** [nsame t t']: where [t] starts with a numeral's constructor, so
    does [t'], and so on under the predecessors. *)
Fixpoint nsame (t t' : tm) {struct t} : Prop :=
  match t with
  | tzero => t' = tzero
  | tsucc u => exists u', t' = tsucc u' /\ nsame u u'
  | _ => True
  end.

(** A computation that behaves as a natural number: it reads only
    normal forms, and at each later stage one of the same shape. *)
Definition cnumeric (c : comp) : Prop :=
  (forall m sigma, rnfs (c m sigma)) /\
  forall sigma s t, cnf c sigma t -> exists t', cnf c (dcomp s sigma) t' /\ nsame t t'.

(** The relation at [nat]. *)
Definition nat_rel : crel := fun c c' =>
  creg c /\ creg c' /\ cnumeric c /\ cnumeric c' /\
  forall sigma, exists t, cnf c sigma t /\ cnf c' sigma t.

(** The relation at the empty type. *)
Definition empty_rel : crel := fun c c' =>
  creg c /\ creg c' /\ (forall m sigma, rnfs (c m sigma)) /\ (forall m sigma, rnfs (c' m sigma)) /\
  forall sigma, exists t, cnf c sigma t /\ cnf c' sigma t.

(** The relation at the unit type. *)
Definition unit_rel : crel := fun c c' =>
  creg c /\ creg c' /\ forall sigma, cnf c sigma tstar /\ cnf c' sigma tstar.

(** * Sums and identity types, read at the identity stage *)

(** [c] reads, at the identity stage and some fuel, the given head. *)
Definition cinl (c : comp) : Prop := exists m, is_rinl (c m dvar) = true.
Definition cinr (c : comp) : Prop := exists m, is_rinr (c m dvar) = true.
Definition cidp (c : comp) (cf : cof) : Prop := exists m p, c m dvar = RIdPair cf p.

(** [c] reads, at the identity stage and some fuel, the neutral [e]. *)
Definition cneu (c : comp) (e : tm) : Prop := exists m A rho delta, c m dvar = RNe A rho delta e.

(** The payload of an injection, and the path of an element of an
    identity type, as computations. *)
Definition cout (c : comp) : comp := fun m => vout (c m).
Definition cidpath (c : comp) : comp := fun m => vidpath (c m).

(** A head read at the identity stage is read at every later stage. *)
Definition cstab (c : comp) : Prop :=
  forall s, (cinl c -> cinl (comp_shift s c)) /\ (cinr c -> cinr (comp_shift s c)) /\
            forall cf, cidp c cf -> exists cf', cidp (comp_shift s c) cf' /\
              forall sigma, sat sigma cf' <-> sat sigma (csubst s cf).

(** At the identity stage, [c] and [c'] are the same injection with
    related payloads, or the same neutral. *)
Definition sum_at (RA RB : crel) (c c' : comp) : Prop :=
  cstab c /\ cstab c' /\
  ((cinl c /\ cinl c' /\ RA (cout c) (cout c')) \/
   (cinr c /\ cinr c' /\ RB (cout c) (cout c')) \/
   (exists e, cneu c e /\ cneu c' e)).

(** At the identity stage, [c] and [c'] are elements of an identity type
    with equal cofibrations and related paths, or the same neutral. *)
Definition id_at (RP : crel) (c c' : comp) : Prop :=
  cstab c /\ cstab c' /\
  ((exists cf cf', cidp c cf /\ cidp c' cf' /\ (forall sigma, sat sigma cf <-> sat sigma cf') /\
     RP (cidpath c) (cidpath c')) \/
   (exists e, cneu c e /\ cneu c' e)).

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
  (forall sigma A1 delta1, ccode c sigma A1 delta1 -> forall s, creadc c (dcomp s sigma)) /\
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
| teq_nat rho delta rho' delta' R :
    releq R nat_rel -> teq_ l U TNat rho delta TNat rho' delta' R
| teq_empty rho delta rho' delta' R :
    releq R empty_rel -> teq_ l U TEmpty rho delta TEmpty rho' delta' R
| teq_unit rho delta rho' delta' R :
    releq R unit_rel -> teq_ l U TUnit rho delta TUnit rho' delta' R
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
| teq_sum A B rho delta A' B' rho' delta' (RA RB : (nat -> nat) -> stage -> crel) R :
    (forall xi sigma,
       teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
         A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma)) ->
    (forall xi sigma,
       teq_ l U B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
         B' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RB xi sigma)) ->
    releq R (fun c c' => creg c /\ creg c' /\
      (forall xi sigma, sum_at (RA xi sigma) (RB xi sigma)
         (cren xi (comp_shift sigma c)) (cren xi (comp_shift sigma c'))) /\
      forall d xi sigma m A1 B1 rho1 delta1 e, d = c \/ d = c' ->
        d m sigma = RNe (TSum A1 B1) rho1 delta1 e -> forall e', nterm e' ->
        RA xi sigma (creflect A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) e')
          (creflect A1 (cenv_ren xi (cne_env d sigma)) delta1 e') /\
        RB xi sigma (creflect B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) e')
          (creflect B1 (cenv_ren xi (cne_env d sigma)) delta1 e')) ->
    (forall xi sigma e', nterm e' ->
       RA xi sigma (creflect A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) e')
         (creflect A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') e')) ->
    (forall xi sigma e', nterm e' ->
       RB xi sigma (creflect B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) e')
         (creflect B' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') e')) ->
    teq_ l U (TSum A B) rho delta (TSum A' B') rho' delta' R
| teq_id A a0 a1 rho delta A' a0' a1' rho' delta' (RA RP : (nat -> nat) -> stage -> crel) R :
    (forall xi sigma,
       teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
         A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma)) ->
    (forall xi sigma,
       teq_ l U (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
         (TPath (ty_dshift A') a0' a1') (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta')
         (RP xi sigma)) ->
    releq R (fun c c' => creg c /\ creg c' /\
      (forall xi sigma, id_at (RP xi sigma)
         (cren xi (comp_shift sigma c)) (cren xi (comp_shift sigma c'))) /\
      (forall d xi sigma cf, d = c \/ d = c' -> cidp (comp_shift sigma d) cf ->
        forall s r, sat s cf ->
        RA xi (dcomp s sigma) (cpapp (cidpath (cren xi (comp_shift (dcomp s sigma) d))) r)
          (ceval a0 (cenv_ren xi (cenv_shift (dcomp s sigma) rho)) (dcomp (dcomp s sigma) delta))) /\
      forall d xi sigma m A1 a01 a11 rho1 delta1 e, d = c \/ d = c' ->
        d m sigma = RNe (TId A1 a01 a11) rho1 delta1 e ->
        RA xi sigma (ceval a01 (cenv_ren xi (cne_env d sigma)) delta1)
          (ceval a0 (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) /\
        RA xi sigma (ceval a11 (cenv_ren xi (cne_env d sigma)) delta1)
          (ceval a1 (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) /\
        forall e', nterm e' ->
        RA xi sigma (creflect A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) e')
          (creflect A1 (cenv_ren xi (cne_env d sigma)) delta1 e')) ->
    (forall xi sigma,
       RA xi sigma (ceval a0 (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
         (ceval a0' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta'))) ->
    (forall xi sigma,
       RA xi sigma (ceval a1 (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
         (ceval a1' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta'))) ->
    (forall xi sigma e', nterm e' ->
       RA xi sigma (creflect A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) e')
         (creflect A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') e')) ->
    teq_ l U (TId A a0 a1) rho delta (TId A' a0' a1') rho' delta' R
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
       creadc (ceval t rho delta) (dcomp s sigma)) ->
    (forall sigma s A1 delta1 A2 delta2, ccode (ceval t rho delta) sigma A1 delta1 ->
       ccode (ceval t rho delta) (dcomp s sigma) A2 delta2 ->
       teq_ l U A2 (ccode_env (ceval t rho delta) (dcomp s sigma)) delta2
         A1 (cenv_shift s (ccode_env (ceval t rho delta) sigma)) (dcomp s delta1) (Rq sigma s)) ->
    (forall sigma A1 delta1, ccode (ceval t' rho' delta') sigma A1 delta1 -> forall s,
       creadc (ceval t' rho' delta') (dcomp s sigma)) ->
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

(** The natural numbers and the unit type are types at every level. *)
Example teq_nat_any l rho delta rho' delta' : teq l TNat rho delta TNat rho' delta' nat_rel.
Proof. apply teq_nat, releq_refl. Qed.

Example teq_unit_any l rho delta rho' delta' : teq l TUnit rho delta TUnit rho' delta' unit_rel.
Proof. apply teq_unit, releq_refl. Qed.

(** One and one have the same numeral shape; zero and one do not. *)
Example nsame_one : nsame (tsucc tzero) (tsucc tzero).
Proof. exists tzero; split; reflexivity. Qed.

Example nsame_zero_one : ~ nsame tzero (tsucc tzero).
Proof. discriminate. Qed.

(** The sum of two copies of [bool] is a type at every level, given
    that neutrals reflect at [bool] to related computations, a fact the
    fundamental lemma's part on reflection supplies. *)
Example teq_sum_bool l rho delta rho' delta' :
  (forall rho1 delta1 rho1' delta1' e, nterm e ->
     bool_rel (creflect TBool rho1 delta1 e) (creflect TBool rho1' delta1' e)) ->
  exists R, teq l (TSum TBool TBool) rho delta (TSum TBool TBool) rho' delta' R.
Proof.
  intros Hr; eexists; eapply (teq_sum _ _ _ _ _ _ _ _ _ _ (fun _ _ => bool_rel) (fun _ _ => bool_rel));
    [intros; apply teq_bool_any | intros; apply teq_bool_any | apply releq_refl
    | intros; apply Hr; assumption | intros; apply Hr; assumption].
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
