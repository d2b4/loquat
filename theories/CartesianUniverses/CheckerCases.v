(** The cases of C4's checker that read no type's head: variables, and
    an inferred closure checked against an expected one. The checker
    reads types as closures of the completeness model (decisions.md,
    2026-11-07, part (e3c)) and decides by recursion on the syntax, as
    C3's does (decisions.md, 2026-11-07, part (e3d)), over a context of
    closures related under the hypotheses [φ] to contexts of types
    (CheckerCtxCof.v). A decision answers for every context and type
    related to its closures: a term infers a closure related to a
    principal type of it in each such context, or has no type in any; a
    term has, in each such context, every type related to a given
    closure, or none. A variable infers its closure in the context, and
    an inferred closure is compared with an expected one by their
    readings at the faces' unifiers (CheckerConvFaces.v). Part (e3d3a)
    of C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, following C3's CheckerCases.v
    (CartesianCircle), its [principal], [inferred], [checked],
    [check_inferred] and [infer_var], for closures.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import NfOfUnique Presupposition SysLaws CheckerCtx
  CheckerConv CheckerConvFaces CheckerCtxCof.
Import ListNotations.

(** * Decisions *)

(** [T] is a principal type of [t]: [t] has it, and every type of [t]
    equals it. *)
Definition principal (phi : list cof) (Gamma : list ty) (t : tm) (T : ty) : Prop :=
  has_ty phi Gamma t T /\ forall X, has_ty phi Gamma t X -> ty_eq phi Gamma T X.

(** A context of types related to the closures [D] under [φ]. *)
Definition ctx_of phi D Gamma : Prop := wf_ctx phi Gamma /\ crel_ctx_cof phi Gamma D.

(** A type related to the closure [C] at the context [Γ] under [φ]. *)
Definition ty_of phi Gamma C A : Prop := wf_ty phi Gamma A /\ crel_ty_cof phi Gamma A C.

(** The inference of [t] at the closures [D]: a closure related in every
    related context to a principal type of [t], or no type of [t] in
    any. *)
Definition inferred (phi : list cof) (D : list clo) (t : tm) : Type :=
  {C | forall Gamma, ctx_of phi D Gamma -> exists T, principal phi Gamma t T /\ crel_ty_cof phi Gamma T C}
  + {forall Gamma, ctx_of phi D Gamma -> forall X, ~ has_ty phi Gamma t X}.

(** The checking of [t] against the closure [C] at the closures [D]: in
    every related context [t] has every type related to [C], or in none
    any. *)
Definition checked (phi : list cof) (D : list clo) (t : tm) (C : clo) : Type :=
  {forall Gamma A, ctx_of phi D Gamma -> ty_of phi Gamma C A -> has_ty phi Gamma t A}
  + {forall Gamma A, ctx_of phi D Gamma -> ty_of phi Gamma C A -> ~ has_ty phi Gamma t A}.

(** * The cases *)

(** A variable infers its closure in the context. *)
Definition infer_var phi D n : inferred phi D (var n).
Proof.
  destruct (clo_lookup D n) as [C |] eqn:E; [left; exists C | right].
  - intros Gamma (HG & HD).
    pose proof (clo_lookup_some _ _ _ E) as Hl; rewrite (proj1 HD) in Hl.
    destruct (in_ctx_lt _ _ Hl) as (T & HT).
    destruct (crel_lookup_cof _ _ _ _ _ HD HT) as (C' & E' & HC'); rewrite E in E'; injection E' as <-.
    exists T; split; [split; [exact (T_var _ _ _ _ HG HT) |] | exact HC'].
    intros X (Y & HY & HYX)%var_inv; rewrite (in_ctx_fun _ _ _ _ HT HY); exact HYX.
  - intros Gamma (HG & HD) X (Y & HY & _)%var_inv.
    destruct (crel_lookup_cof _ _ _ _ _ HD HY) as (C & E' & _); congruence.
Defined. (* computes: a decider, run by reduction *)

(** A term checked against a closure by inferring one and comparing
    the two by their readings on each solved face. *)
Definition check_inferred phi D t C : (exists Gamma A, ctx_of phi D Gamma /\ ty_of phi Gamma C A) ->
  inferred phi D t -> checked phi D t C.
Proof.
  intros Ex [[C0 H0] | N]; [| right; intros Gamma A HG _ Ht; exact (N Gamma HG A Ht)].
  assert (Dec : forall F, In F (choices (map nf phi)) ->
    {clo_read_face C0 C F} + {~ clo_read_face C0 C F}).
  { intros F HF; unfold clo_read_face.
    destruct (solve dvar F) as [theta |] eqn:Es; [| now left].
    assert (R : exists Gamma A T, crel_ty (dctx theta Gamma) (ty_dsubst theta T) (clo_at theta C0) /\
      crel_ty (dctx theta Gamma) (ty_dsubst theta A) (clo_at theta C)).
    { destruct Ex as (Gamma & A & HG & _ & HA); destruct (H0 Gamma HG) as (T & _ & HT).
      exists Gamma, A, T; unfold crel_ty_cof in HT, HA; rewrite Forall_forall in HT, HA.
      specialize (HT F HF); specialize (HA F HF); unfold crel_face in HT, HA; rewrite Es in HT, HA.
      exact (conj HT HA). }
    apply clo_read_dec.
    - destruct R as (Gamma & A & T & H1 & _); destruct (clo_at theta C0) as [[? ?] ?]; exact (proj1 H1).
    - destruct R as (Gamma & A & T & _ & H2); destruct (clo_at theta C) as [[? ?] ?]; exact (proj1 H2).
    - destruct R as (Gamma & A & T & H1 & _); destruct (clo_at theta C0) as [[? ?] ?] eqn:EC.
      destruct (crel_read _ _ _ _ _ H1) as (N & (m & Em) & _); exists m, N; exact Em.
    - destruct R as (Gamma & A & T & _ & H2); destruct (clo_at theta C) as [[? ?] ?] eqn:EC.
      destruct (crel_read _ _ _ _ _ H2) as (N & (m & Em) & _); exists m, N; exact Em. }
  destruct (Forall_in_dec _ _ Dec) as [E | NE]; [left | right]; intros Gamma A HG (WA & HA).
  - destruct (H0 Gamma HG) as (T & (HT & _) & HTC).
    apply (T_conv _ _ _ _ _ HT).
    exact (proj2 (crel_ty_eq_cof _ _ _ _ _ _ (has_ty_wf_ty _ _ _ _ HT) WA HTC HA) E).
  - intros Ht; destruct (H0 Gamma HG) as (T & (HT & Hp) & HTC); apply NE.
    exact (proj1 (crel_ty_eq_cof _ _ _ _ _ _ (has_ty_wf_ty _ _ _ _ HT) WA HTC HA) (Hp _ Ht)).
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** The variable of a context of one boolean infers a closure; a
    variable of the empty context has no type. *)
Example infer_var_bool : if infer_var [] (ctx_clo [TBool]) 0 then True else False.
Proof. vm_compute; exact I. Qed.

Example infer_var_empty : if infer_var [] [] 0 then False else True.
Proof. vm_compute; exact I. Qed.
