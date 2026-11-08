(** The relations of C4's completeness model at the values of its
    types, which the clauses of [teq_] (NbePer.v) take as their
    relations: normal forms at [bool], computations and their readings,
    and the relations on computations.

    Source: Written here, following NbePer.v, of which this was the
    first part; that file's header gives the sources and departures.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianInterval Require Stages StageDecisions.
From Loquat.CartesianUniverses Require Export StageLaws Computations NbePerS1 NbeKanClause.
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
