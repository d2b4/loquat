(** The relations of C5's completeness model at the values of its
    types, which the clauses of [teq_] (NbePer.v) take as their
    relations: normal forms at [bool], computations and their readings,
    and the relations on computations.

    Source: Written here, following NbePer.v, of which this was the
    first part; that file's header gives the sources and departures.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.CartesianTarget Require Export StageLaws Computations NbePerS1 NbeKanClause NbeNwf.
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
    normal forms, at each later stage one of the same shape, and its
    predecessors are well-founded. *)
Definition cnumeric (c : comp) : Prop :=
  (forall m sigma, rnfs (c m sigma)) /\
  (forall sigma s t, cnf c sigma t -> exists t', cnf c (dcomp s sigma) t' /\ nsame t t') /\
  nwf (cnf c).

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
Definition cneut (c : comp) (e : tm) : Prop := exists m A rho delta, c m dvar = RNe A rho delta e.

(** [c] reads, at the identity stage and some fuel, the neutral [e] at
    a sum, the form [vsumrec] eliminates. *)
Definition cneut_sum (c : comp) (e : tm) : Prop :=
  exists m A B rho delta, c m dvar = RNe (TSum A B) rho delta e.

Lemma cneut_sum_cneut c e : cneut_sum c e -> cneut c e.
Proof. intros (m & A & B & rho & delta & E); exists m, (TSum A B), rho, delta; exact E. Qed.

(** [c] reads, at the identity stage and some fuel, the neutral [e] at
    an identity type, the form [vidJ] eliminates. *)
Definition cneut_id (c : comp) (e : tm) : Prop :=
  exists m A a0 a1 rho delta, c m dvar = RNe (TId A a0 a1) rho delta e.

Lemma cneut_id_cneut c e : cneut_id c e -> cneut c e.
Proof. intros (m & A & a0 & a1 & rho & delta & E); exists m, (TId A a0 a1), rho, delta; exact E. Qed.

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
    related payloads, or the same neutral at a sum. *)
Definition sum_at (RA RB : crel) (c c' : comp) : Prop :=
  cstab c /\ cstab c' /\
  ((cinl c /\ cinl c' /\ RA (cout c) (cout c')) \/
   (cinr c /\ cinr c' /\ RB (cout c) (cout c')) \/
   (exists e, cneut_sum c e /\ cneut_sum c' e)).

(** At the identity stage, [c] and [c'] are elements of an identity type
    with equal cofibrations and related paths, or the same neutral at
    an identity type. *)
Definition id_at (RP : crel) (c c' : comp) : Prop :=
  cstab c /\ cstab c' /\
  ((exists cf cf', cidp c cf /\ cidp c' cf' /\ (forall sigma, sat sigma cf <-> sat sigma cf') /\
     RP (cidpath c) (cidpath c')) \/
   (exists e, cneut_id c e /\ cneut_id c' e)).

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
