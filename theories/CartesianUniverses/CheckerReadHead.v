(** The head of a closure read under no cofibration hypotheses, for
    C4's checker, once for every type former, whatever its parts. A
    closure related to a type reads back, at some fuel, to the type's
    normal type (CheckerConv.v). When the normal type has the former at
    its head, every type related to the closure is equal to one with
    the former at its head (HeadInversion.v), and a search over fuels
    finds one at which the closure unfolds to such a closure; otherwise
    no type related to the closure is equal to one ([read_head]). Under
    hypotheses that entail the equations of a face that unification
    solves, the closure's instance at the face's unifier is read so,
    and when it is not the former, no type related to the closure is
    equal under the hypotheses to one with the former at its head
    (CheckerPointed.v, [read_head_pointed]); more generally, to one
    whose instance at the unifier has it ([read_head_at]), for formers
    whose instances at a stage need not keep it at their head, as
    Glue types whose cofibration does not hold. Their instances are
    CheckerFormer.v's [read_former] and [read_former_pointed], at
    formers with a domain and a family, CheckerPathHead.v's
    [read_path] and [read_path_pointed], at path types, and
    CheckerGlueHead.v's [read_glue] and [read_glue_pointed].

    Source: Written here, for C4's model, from CheckerFormer.v's
    [read_former] and [read_former_pointed], stated there for formers
    with a domain and a family and here over any type of parts, which
    CheckerPathHead.v's [read_path] and [read_path_pointed] repeated at
    path types (review 9e43a4fd).

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import GluingEnvModel CheckerCtx CheckerHead CheckerConv CheckerCtxCof
  CheckerConvFaces CheckerCases CheckerPointed.
Import ListNotations.

(** * A head *)

Section Head.

(** A type former with parts [P], recognized at the head of a type,
    whose types are read back to types with it at their head, and to
    whose types a closure equal to one unfolds. *)
Variable P : Type.
Variable K : P -> ty.
Variable K_of : ty -> option P.
Hypothesis HKof : forall T p, K_of T = Some p <-> T = K p.
Hypothesis Hinv : forall Gamma T q, wf_ty [] Gamma T -> nbety Gamma T (K q) -> exists p, ty_eq [] Gamma T (K p).
Hypothesis Hhead : forall Gamma T p N, ty_eq [] Gamma T (K p) -> nbety Gamma T N -> exists q, N = K q.
Hypothesis Hcrel : forall Gamma T p A rho delta, crel_ty Gamma T (A, rho, delta) -> ty_eq [] Gamma (K p) T ->
  exists m q rho' delta', cwhd m A rho delta = (K q, rho', delta').

(** A type whose normal type does not have the former at its head is
    equal to no type that has it. *)
Lemma nbety_not_head Gamma T N : nbety Gamma T N -> (forall q, N <> K q) -> forall p, ~ ty_eq [] Gamma (K p) T.
Proof. intros R HN p E; destruct (Hhead _ _ _ _ (TE_sym _ _ _ _ E) R) as (q & ->); exact (HN _ eq_refl). Qed.

(** The parts of a closure with the former at its head. *)
Definition head_of (C : clo) : option (P * cenv * stage) :=
  let '(A, rho, delta) := C in match K_of A with Some p => Some (p, rho, delta) | None => None end.

Lemma head_of_some C p rho delta : head_of C = Some (p, rho, delta) -> C = (K p, rho, delta).
Proof.
  destruct C as [[A0 r] d]; cbn; destruct (K_of A0) as [p0 |] eqn:E; [| discriminate].
  intros Ee; injection Ee as -> -> ->; rewrite (proj1 (HKof _ _) E); reflexivity.
Qed.

(** Under no hypotheses, a closure related to a type at a context
    related to closures unfolds at some fuel to a closure with the
    former at its head, and every type related to it is equal to one
    with the former at its head; or no type related to it is. *)
Definition read_head D A rho delta :
  (exists Gamma T, ctx_of [] D Gamma /\ ty_of [] Gamma (A, rho, delta) T) ->
  {p : P * cenv * stage | let '(q, rho', delta') := p in
    (exists m, cwhd m A rho delta = (K q, rho', delta')) /\
    forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T -> exists p, ty_eq [] Gamma T (K p)}
  + {forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T -> forall p, ~ ty_eq [] Gamma (K p) T}.
Proof.
  intros Ex.
  assert (Hr : exists m N, clo_read m (A, rho, delta) = Some N)
    by (destruct Ex as (Gamma & T & _ & _ & HT); exact (proj2 (crel_ty_reads _ _ _ (crel_ty_of_cof_nil _ _ _ HT)))).
  destruct (fuel_search _ Hr) as [N HN].
  destruct (K_of N) as [q |] eqn:EN;
    [| right; intros Gamma T _ (_ & HT); apply (nbety_not_head _ _ _ (crel_nbety _ _ _ _ (crel_ty_of_cof_nil _ _ _ HT) HN));
       intros q ->; rewrite (proj2 (HKof _ _) eq_refl) in EN; discriminate].
  rewrite (proj1 (HKof _ _) EN) in HN.
  assert (Hs : forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T -> exists p, ty_eq [] Gamma T (K p)).
  { intros Gamma T _ (WT & HT); exact (Hinv _ _ _ WT (crel_nbety _ _ _ _ (crel_ty_of_cof_nil _ _ _ HT) HN)). }
  assert (Exh : exists m v, head_of (cwhd m A rho delta) = Some v).
  { destruct Ex as (Gamma & T & HG & HT); destruct (Hs _ _ HG HT) as (p & E).
    destruct (Hcrel _ _ _ _ _ _ (crel_ty_of_cof_nil _ _ _ (proj2 HT)) (TE_sym _ _ _ _ E))
      as (m & q' & rho' & delta' & Ew).
    exists m, (q', rho', delta'); rewrite Ew; cbn; rewrite (proj2 (HKof _ _) eq_refl); reflexivity. }
  destruct (fuel_search _ Exh) as [[[q' rho'] delta'] Hh]; left; exists (q', rho', delta'); split; [| exact Hs].
  destruct Hh as (m & Hm); exists m; exact (head_of_some _ _ _ _ Hm).
Defined. (* computes: a decider, run by reduction *)

(** Under hypotheses that entail a solved face's equations, a closure
    related to a type is read at the face's unifier: its instance there
    unfolds at a fuel to a closure with the former at its head, and
    every type related to the instance is equal to one with the former
    at its head; or no type related to the closure is equal under the
    hypotheses to one whose instance at the unifier has it. *)
Definition read_head_at phi F theta D A rho delta :
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  (exists Gamma T, ctx_of phi D Gamma /\ ty_of phi Gamma (A, rho, delta) T) ->
  {p : P * cenv * stage | let '(q, rho', delta') := p in
    (exists m, cwhd m A (cenv_shift theta rho) (dcomp theta delta) = (K q, rho', delta')) /\
    forall Gamma0 T0, ctx_of [] (map (clo_at theta) D) Gamma0 ->
      ty_of [] Gamma0 (A, cenv_shift theta rho, dcomp theta delta) T0 -> exists p, ty_eq [] Gamma0 T0 (K p)}
  + {forall Gamma T, ctx_of phi D Gamma -> ty_of phi Gamma (A, rho, delta) T ->
      forall X q, ty_dsubst theta X = K q -> ~ ty_eq phi Gamma X T}.
Proof.
  intros HF Hs He Ex.
  assert (Ex0 : exists Gamma0 T0, ctx_of [] (map (clo_at theta) D) Gamma0 /\
    ty_of [] Gamma0 (A, cenv_shift theta rho, dcomp theta delta) T0).
  { destruct Ex as (Gamma & T & HG & HT); exists (dctx theta Gamma), (ty_dsubst theta T).
    exact (conj (ctx_of_pointed _ _ _ HF Hs He _ _ HG) (ty_of_pointed _ _ _ HF Hs _ _ _ HT)). }
  destruct (read_head _ _ _ _ Ex0) as [p | Hn]; [left; exact p | right].
  intros Gamma T HG HT X q Eq E; pose proof (ty_eq_inst _ _ _ _ _ E (pointed_sat _ _ _ HF Hs)) as E0.
  rewrite Eq in E0.
  exact (Hn _ _ (ctx_of_pointed _ _ _ HF Hs He _ _ HG) (ty_of_pointed _ _ _ HF Hs _ _ _ HT) _ E0).
Defined. (* computes: a decider, run by reduction *)

(** A former whose instances at a stage are instances of the former. *)
Hypothesis HKd : forall s p, exists q, ty_dsubst s (K p) = K q.

(** So no type related to the closure is equal under the hypotheses to
    one with the former at its head ([read_head_at]). *)
Definition read_head_pointed phi F theta D A rho delta :
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  (exists Gamma T, ctx_of phi D Gamma /\ ty_of phi Gamma (A, rho, delta) T) ->
  {p : P * cenv * stage | let '(q, rho', delta') := p in
    (exists m, cwhd m A (cenv_shift theta rho) (dcomp theta delta) = (K q, rho', delta')) /\
    forall Gamma0 T0, ctx_of [] (map (clo_at theta) D) Gamma0 ->
      ty_of [] Gamma0 (A, cenv_shift theta rho, dcomp theta delta) T0 -> exists p, ty_eq [] Gamma0 T0 (K p)}
  + {forall Gamma T, ctx_of phi D Gamma -> ty_of phi Gamma (A, rho, delta) T -> forall p, ~ ty_eq phi Gamma (K p) T}.
Proof.
  intros HF Hs He Ex; destruct (read_head_at _ _ _ _ _ _ _ HF Hs He Ex) as [p | Hn]; [left; exact p | right].
  intros Gamma T HG HT p; destruct (HKd theta p) as (q & Eq); exact (Hn _ _ HG HT _ _ Eq).
Defined. (* computes: a decider, run by reduction *)

End Head.
