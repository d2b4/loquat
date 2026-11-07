(** Closures compared by reading them back, for C4's checker, which
    reads types as closures of the completeness model (decisions.md,
    2026-11-07, part (e3c)). A closure related to a type at every
    renaming ([crel_ty], CheckerCtx.v) reads back, at some fuel, to that
    type's normal type, so two closures related to valid types read
    alike exactly when the types are equal, and searching the fuels
    decides the equality by computing on the closures alone. Part
    (e3d2a) of C4's Dec (docs/plans/c4-dec.md), under no cofibration
    hypotheses.

    Source: Written here, following C4's Decision.v, whose [ty_eq_dec]
    compares the normal types of two syntactic types, with
    GluingPiParts.v's [nbety_of_cteq] for the reading of a closure
    related to a type.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Import SyntaxDec NfOfNbe Soundness GluingPiParts NbeSemComplete
  CheckerCtx.
Import ListNotations.

(** * Reading a closure *)

(** A closure read back at fuel [m]. *)
Definition clo_read (m : nat) (C : clo) : option ty :=
  let '(A, rho, delta) := C in readback_ty m A (cat rho m) delta.

(** A closure related to a type reads back to that type's normal
    type. *)
Theorem crel_read Gamma T A rho delta : crel_ty Gamma T (A, rho, delta) ->
  exists N, (exists m, clo_read m (A, rho, delta) = Some N) /\ nbety Gamma T N.
Proof.
  intros (Gr & l & HP); pose proof (cereg_cenv_ctx Gamma (fun k => k)) as G0.
  pose proof (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G0 (cereg_ren _ _ Gr) G0 Gr (fun k => comp_eq_refl _)
    (seq_refl _) (ceenv_ren_id _) (seq_refl _) (HP (fun k => k))) as D.
  destruct (cteq_crbty _ _ _ _ _ _ _ G0 Gr D) as (N & _ & HN).
  exists N; split; [exact HN | exact (nbety_of_cteq _ _ _ _ _ _ _ Gr D HN)].
Qed.

(** The reading of a closure related to a type, found by search. *)
Definition clo_read_found Gamma T C : crel_ty Gamma T C -> {N | exists m, clo_read m C = Some N}.
Proof.
  intros H; apply fuel_search; destruct C as [[A rho] delta].
  destruct (crel_read _ _ _ _ _ H) as (N & (m & E) & _); now exists m, N.
Defined. (* computes: a search, run by reduction *)

(** * Equality by readings *)

(** Two closures related to valid types read alike exactly when the
    types are equal. *)
Theorem crel_ty_eq Gamma T1 T2 C1 C2 N1 N2 : wf_ty [] Gamma T1 -> wf_ty [] Gamma T2 ->
  crel_ty Gamma T1 C1 -> crel_ty Gamma T2 C2 ->
  (exists m, clo_read m C1 = Some N1) -> (exists m, clo_read m C2 = Some N2) ->
  ty_eq [] Gamma T1 T2 <-> N1 = N2.
Proof.
  destruct C1 as [[A1 rho1] delta1], C2 as [[A2 rho2] delta2].
  intros W1 W2 H1 H2 E1 E2.
  destruct (crel_read _ _ _ _ _ H1) as (M1 & F1 & B1), (crel_read _ _ _ _ _ H2) as (M2 & F2 & B2).
  rewrite (crbty_unique _ _ _ _ _ (proj1 H1) E1 F1), (crbty_unique _ _ _ _ _ (proj1 H2) E2 F2).
  split.
  - intros E; exact (nbety_unique _ _ _ _ _ E B1 B2).
  - intros <-; apply (ty_eq_normty _ _ _ W1 W2); exists M1; exact (conj B1 B2).
Qed.

(** The same, as one reading shared by the two closures. *)
Theorem crel_ty_eq_read Gamma T1 T2 C1 C2 : wf_ty [] Gamma T1 -> wf_ty [] Gamma T2 ->
  crel_ty Gamma T1 C1 -> crel_ty Gamma T2 C2 ->
  ty_eq [] Gamma T1 T2 <-> exists N, (exists m, clo_read m C1 = Some N) /\ (exists m, clo_read m C2 = Some N).
Proof.
  intros W1 W2 H1 H2; destruct C1 as [[A1 rho1] delta1], C2 as [[A2 rho2] delta2].
  destruct (crel_read _ _ _ _ _ H1) as (N1 & E1 & _), (crel_read _ _ _ _ _ H2) as (N2 & E2 & _).
  split.
  - intros E; exists N1; split; [exact E1 |].
    rewrite (proj1 (crel_ty_eq _ _ _ _ _ _ _ W1 W2 H1 H2 E1 E2) E); exact E2.
  - intros (N & F1 & F2); exact (proj2 (crel_ty_eq _ _ _ _ _ _ _ W1 W2 H1 H2 F1 F2) eq_refl).
Qed.

(** The equality of the types of two related closures, decided by
    comparing their readings: the search and the comparison compute on
    the closures, and the types only justify that the search ends. *)
Definition clo_eq_dec Gamma T1 T2 C1 C2 : wf_ty [] Gamma T1 -> wf_ty [] Gamma T2 ->
  crel_ty Gamma T1 C1 -> crel_ty Gamma T2 C2 ->
  {ty_eq [] Gamma T1 T2} + {~ ty_eq [] Gamma T1 T2}.
Proof.
  intros W1 W2 H1 H2.
  destruct (clo_read_found _ _ _ H1) as [N1 E1], (clo_read_found _ _ _ H2) as [N2 E2].
  destruct (ty_dec N1 N2) as [E | E]; [left | right];
    rewrite (crel_ty_eq _ _ _ _ _ _ _ W1 W2 H1 H2 E1 E2); exact E.
Defined. (* computes: a decider, run by reduction *)

(** Whether two closures with regular environments, each of which reads
    back at some fuel, share a reading, decided by comparing the readings
    the searches find. *)
Definition clo_read_dec C1 C2 : (let '(_, r, _) := C1 in cereg r) -> (let '(_, r, _) := C2 in cereg r) ->
  (exists m N, clo_read m C1 = Some N) -> (exists m N, clo_read m C2 = Some N) ->
  {exists N, (exists m, clo_read m C1 = Some N) /\ (exists m, clo_read m C2 = Some N)}
  + {~ exists N, (exists m, clo_read m C1 = Some N) /\ (exists m, clo_read m C2 = Some N)}.
Proof.
  intros G1 G2 X1 X2.
  destruct (fuel_search _ X1) as [N1 E1], (fuel_search _ X2) as [N2 E2].
  destruct (ty_dec N1 N2) as [<- | NE]; [left; exists N1; exact (conj E1 E2) | right].
  intros (N & F1 & F2); apply NE; destruct C1 as [[A1 r1] d1], C2 as [[A2 r2] d2].
  rewrite (crbty_unique _ _ _ _ _ G1 E1 F1), (crbty_unique _ _ _ _ _ G2 E2 F2); reflexivity.
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** The booleans and the circle, read at the closures of the empty
    context, read differently, so they are not equal types. *)
Example clo_bool_s1_neq : ~ ty_eq [] [] TBool TS1.
Proof.
  rewrite (crel_ty_eq [] TBool TS1 (TBool, senv [] (fun k => k), dvar) (TS1, senv [] (fun k => k), dvar)
    TBool TS1); try discriminate.
  - apply W_bool, C_nil.
  - apply W_s1, C_nil.
  - exact (crel_ty_wf _ _ _ (W_bool _ _ (C_nil _)) (crel_ctx_clo _ (C_nil _))).
  - exact (crel_ty_wf _ _ _ (W_s1 _ _ (C_nil _)) (crel_ctx_clo _ (C_nil _))).
  - exists 1; reflexivity.
  - exists 1; reflexivity.
Qed.
