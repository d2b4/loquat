(** The head of a closure read as a universe, for C4's checker. A
    closure related to a type equal to a universe unfolds at some fuel
    to that universe ([crel_univ_ty]), and at every fuel at which it
    unfolds to a universe, to the type's ([crel_univ_at]), since a
    closure equal to a universe at its head is that universe
    (NbeReflectU.v's [teq_univ_head]). A type whose normal type is a
    universe is equal to it, and a type equal to a universe has that
    universe for its normal type ([nbety_univ_inv], [nbety_univ_head]).
    The head of a closure is read as a universe under no hypotheses
    ([read_univ]), by CheckerReadHead.v's [read_head] at universes,
    whose part is a level; the types related to it are equal to the
    universe at the closure's level. Without its fuel, it is a reading
    at its hypotheses ([univ_reading]), over which CheckerUniv.v and
    CheckerCodes.v state their cases. Under hypotheses that entail the
    equations of a stage that makes them hold, the closure is read at
    its instance at the stage under none ([read_univ_unifier]): at the
    unifier of a face the hypotheses entail ([read_univ_pointed_at]),
    and past a fresh dimension at the unifier lifted along the shift
    (CheckerCodePath.v). Parts (e3d3d1) and (e3d3d2b) of C4's Dec
    (docs/plans/c4-dec.md).

    Source: Written here, for C4's model, after CheckerPathHead.v's
    reading of path types and HeadInversion.v's inversion of them.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import CtxConv GluingEnvModel NbeReflectU NfOfNbe HeadInversion CheckerCtx
  CheckerHead CheckerParts CheckerConvFaces CheckerCtxCof CheckerCases CheckerPointed CheckerReadHead CheckerShift.
Import ListNotations.

(** * Closures equal to a universe *)

(** A closure equal to a universe unfolds, at some fuel, to it. *)
Theorem cwhd_univ l j rho0 delta0 R C rho delta : cereg rho -> teq l (TU j) rho0 delta0 C rho delta R ->
  exists m rho' delta', cwhd m C rho delta = (TU j, rho', delta').
Proof.
  intros Gr D; destruct (cwhd_lhead _ (TU j) _ _ _ _ _ _ Gr I D) as (m & Hl).
  pose proof (cwhd_teq _ (TU j) _ _ _ m _ _ _ Gr I D) as Dm.
  destruct (cwhd m C rho delta) as [[A1 r1] d1] eqn:E.
  destruct (teq_univ_head l (uels l) _ _ _ _ _ _ _ Dm Hl) as (-> & _).
  exists m, r1, d1; exact E.
Qed.

(** A closure related to a type equal to a universe unfolds to a
    universe at some fuel. *)
Lemma crel_univ_ty Gamma T p A rho delta : crel_ty Gamma T (A, rho, delta) -> ty_eq [] Gamma (TU p) T ->
  exists m q rho' delta', cwhd m A rho delta = (TU q, rho', delta').
Proof.
  intros HC E; destruct (crel_ty_id _ _ _ _ _ (crel_ty_conv _ _ _ _ HC E)) as (Gr & l0 & R0 & D0).
  destruct (cwhd_univ _ _ _ _ _ _ _ _ Gr D0) as (m & rho' & delta' & Ew); exists m, p, rho', delta'; exact Ew.
Qed.

(** At every fuel at which it unfolds to a universe, to the type's. *)
Theorem crel_univ_at Gamma T p A rho delta m j rho' delta' : crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TU p) T -> cwhd m A rho delta = (TU j, rho', delta') -> p = j.
Proof.
  intros HC E Ew; pose proof (crel_cwhd _ _ _ _ _ _ m HC E (fun _ _ => I)) as H; rewrite Ew in H.
  destruct (crel_ty_id _ _ _ _ _ H) as (_ & l & R & D).
  destruct (teq_univ_head l (uels l) _ _ _ _ _ _ _ D I) as (Ej & _); injection Ej as ->; reflexivity.
Qed.

(** * The universe as a head *)

(** The universe as a head whose part is its level, and the hypotheses
    of CheckerReadHead.v's section [Head] at it. *)
Definition univ_ty_of (T : ty) : option nat := match T with TU j => Some j | _ => None end.

Lemma univ_ty_of_iff T p : univ_ty_of T = Some p <-> T = TU p.
Proof. destruct T; cbn; split; intros E; try discriminate; try injection E as ->; now try injection E. Qed.

Lemma nbety_univ Gamma j : nbety Gamma (TU j) (TU j).
Proof. exists 1; reflexivity. Qed.

Lemma nbety_univ_inv Gamma T q : wf_ty [] Gamma T -> nbety Gamma T (TU q) -> exists p, ty_eq [] Gamma T (TU p).
Proof. intros W R; destruct (nbety_root _ _ _ W R) as (C0 & (-> & _) & E); exists q; exact (TE_sym _ _ _ _ E). Qed.

Lemma nbety_univ_head Gamma T p N : ty_eq [] Gamma T (TU p) -> nbety Gamma T N -> exists q, N = TU q.
Proof. intros E R; exists p; exact (nbety_unique _ _ _ _ _ E R (nbety_univ _ _)). Qed.

(** * Reading the head *)

(** Under no hypotheses, a closure related to a type at a context
    related to closures unfolds at some fuel to a universe, to which
    every type related to it is equal; or no type related to it is equal
    to a universe. *)
Definition read_univ D A rho delta :
  (exists Gamma T, ctx_of [] D Gamma /\ ty_of [] Gamma (A, rho, delta) T) ->
  {p : nat * cenv * stage | let '(j, rho', delta') := p in
    (exists m, cwhd m A rho delta = (TU j, rho', delta')) /\
    forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T -> ty_eq [] Gamma T (TU j)}
  + {forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T -> forall j, ~ ty_eq [] Gamma (TU j) T}.
Proof.
  intros Ex; destruct (read_head _ _ _ univ_ty_of_iff nbety_univ_inv nbety_univ_head crel_univ_ty _ _ _ _ Ex)
    as [[[[j rho'] delta'] [Ew Hs]] | Hn]; [left; exists (j, rho', delta'); split; [exact Ew |] | right; exact Hn].
  intros Gamma T HG HT; destruct (Hs _ _ HG HT) as (p & E), Ew as (m & Ew).
  rewrite (crel_univ_at _ _ _ _ _ _ _ _ _ _ (crel_ty_of_cof_nil _ _ _ (proj2 HT)) (TE_sym _ _ _ _ E) Ew) in E; exact E.
Defined. (* computes: a decider, run by reduction *)

(** * A reading at hypotheses *)

(** A closure read as a universe at hypotheses: a level whose universe
    every type related to the closure is equal to under them, or no
    type related to it equal under them to a universe. *)
Definition univ_reading phi D A rho delta : Type :=
  {j : nat | forall Gamma T, ctx_of phi D Gamma -> ty_of phi Gamma (A, rho, delta) T -> ty_eq phi Gamma T (TU j)}
  + {forall Gamma T, ctx_of phi D Gamma -> ty_of phi Gamma (A, rho, delta) T -> forall j, ~ ty_eq phi Gamma (TU j) T}.

(** The reading under no hypotheses as a reading at them, without the
    fuel. *)
Definition read_univ_at D A rho delta :
  (exists Gamma T, ctx_of [] D Gamma /\ ty_of [] Gamma (A, rho, delta) T) -> univ_reading [] D A rho delta.
Proof.
  intros Ex; destruct (read_univ D A rho delta Ex) as [[[[j rho'] delta'] [_ Hu]] | Hn]; [left; exists j; exact Hu | right; exact Hn].
Defined. (* computes: a decider, run by reduction *)

(** Under hypotheses that entail the equations of a stage that makes
    them hold, a closure related to a type is read at its instance at
    the stage under no hypotheses: every type related to the closure is
    equal under the hypotheses to the universe the instance unfolds to,
    or none is equal under them to a universe. *)
Definition read_univ_unifier phi sigma D A rho delta :
  entails_unifier phi sigma -> Instances.sat sigma phi ->
  (exists Gamma T, ctx_of phi D Gamma /\ ty_of phi Gamma (A, rho, delta) T) -> univ_reading phi D A rho delta.
Proof.
  intros Hun Hsat Ex.
  assert (HG0 : forall Gamma, ctx_of phi D Gamma -> ctx_of [] (map (clo_at sigma) D) (dctx sigma Gamma)).
  { intros Gamma (HG & HD); split.
    - exact (proj1 judg_cof_le _ _ (proj1 judg_dsubst _ _ HG sigma) _ (Instances.sat_le _ _ Hsat)).
    - exact (crel_ctx_cof_nil _ _ (crel_ctx_cof_sat _ _ _ _ HG HD Hsat)). }
  assert (HT0 : forall Gamma T, ty_of phi Gamma (A, rho, delta) T ->
    ty_of [] (dctx sigma Gamma) (clo_at sigma (A, rho, delta)) (ty_dsubst sigma T)).
  { intros Gamma T (W & H); split; [exact (wf_ty_inst _ _ _ _ W Hsat) |].
    exact (crel_ty_cof_nil _ _ _ (crel_ty_cof_sat _ _ _ _ _ W H Hsat)). }
  assert (Ex0 : exists Gamma0 T0, ctx_of [] (map (clo_at sigma) D) Gamma0 /\
    ty_of [] Gamma0 (clo_at sigma (A, rho, delta)) T0)
    by (destruct Ex as (Gamma & T & HG & HT); exact (ex_intro _ _ (ex_intro _ _ (conj (HG0 _ HG) (HT0 _ _ HT))))).
  destruct (read_univ _ _ _ _ Ex0) as [[[[j rho'] delta'] [_ Hu]] | Hn]; [left; exists j | right].
  - intros Gamma T HG HT.
    exact (TE_trans _ _ _ _ _ (ty_eq_dsubst_conv _ _ _ _ (proj1 HT) Hun)
      (ty_eq_unifier _ _ _ _ _ Hun (proj1 HG) (Hu _ _ (HG0 _ HG) (HT0 _ _ HT)))).
  - intros Gamma T HG HT j E; exact (Hn _ _ (HG0 _ HG) (HT0 _ _ HT) j (ty_eq_inst _ _ _ _ _ E Hsat)).
Defined. (* computes: a decider, run by reduction *)

(** Its instance at the unifier of a solved face whose equations the
    hypotheses entail. *)
Definition read_univ_pointed_at phi F theta D A rho delta
  (HF : In F (choices (map nf phi))) (Hs : solve dvar F = Some theta) (He : forall e, In e F -> entails phi (eqc e)) :
  (exists Gamma T, ctx_of phi D Gamma /\ ty_of phi Gamma (A, rho, delta) T) -> univ_reading phi D A rho delta :=
  read_univ_unifier phi theta D A rho delta (pointed_unifier phi F theta HF Hs He) (pointed_sat phi F theta HF Hs).

(** * Examples *)

(** The universe's closure unfolds to itself at once. *)
Example cwhd_univ_now j rho delta : cwhd 0 (TU j) rho delta = (TU j, rho, delta).
Proof. reflexivity. Qed.
