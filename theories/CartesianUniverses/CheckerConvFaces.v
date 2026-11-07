(** Closures compared under cofibration hypotheses, face by face, for
    C4's checker, which reads types as closures of the completeness
    model (decisions.md, 2026-11-07, part (e3c)). A closure moves to a
    later stage by shifting its environment and composing its stage
    ([clo_at]); it is related to a type under [φ] when its environment
    is regular, which moving it needs, and, on each face of
    [φ] that C1a's unification solves, its instance at the face's
    unifier is related ([crel_ty], CheckerCtx.v) to the type's instance
    there. Two closures so related to valid types read alike on every
    solved face exactly when the types are equal under [φ], so
    CheckerConv.v's comparison of readings, face by face, decides the
    equality, computing on the closures alone. Part (e3d2b) of C4's Dec
    (docs/plans/c4-dec.md).

    Source: Written here, following C4's FaceDecision.v, whose
    [ty_eq_on_faces] reduces an equality under [φ] to its instances at
    the unifiers of the solved faces.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Unifiers.
From Loquat.CartesianUniverses Require Import FaceDecision GluingEnvModel CheckerCtx CheckerConv.
Import ListNotations.

(** * Closures at a stage *)

(** A closure at the later stage [s]. *)
Definition clo_at (s : stage) (C : clo) : clo :=
  let '(A, rho, delta) := C in (A, cenv_shift s rho, dcomp s delta).

(** On the face [F], if unification solves it, the closure's instance
    at its unifier is related to the type's. *)
Definition crel_face Gamma T C (F : list eqn) : Prop :=
  match solve dvar F with
  | Some theta => crel_ty (dctx theta Gamma) (ty_dsubst theta T) (clo_at theta C)
  | None => True
  end.

(** [C] related to [T] under [φ]: its environment regular, and face by
    face. *)
Definition crel_ty_cof phi Gamma T C : Prop :=
  clo_reg C /\ Forall (crel_face Gamma T C) (choices (map nf phi)).

(** On the face [F], if unification solves it, the two closures'
    instances at its unifier read alike. *)
Definition clo_read_face C1 C2 (F : list eqn) : Prop :=
  match solve dvar F with
  | Some theta => exists N, (exists m, clo_read m (clo_at theta C1) = Some N) /\
      (exists m, clo_read m (clo_at theta C2) = Some N)
  | None => True
  end.

(** Whether two closures read alike on the face [F], decided when, if
    unification solves it, each closure's instance at its unifier is
    related to some type. *)
Definition clo_read_face_dec C1 C2 F :
  match solve dvar F with
  | Some theta => (exists Gamma T, crel_ty Gamma T (clo_at theta C1)) /\
      (exists Gamma T, crel_ty Gamma T (clo_at theta C2))
  | None => True
  end -> {clo_read_face C1 C2 F} + {~ clo_read_face C1 C2 F}.
Proof.
  unfold clo_read_face; destruct (solve dvar F) as [theta |]; [| now left]; intros H; apply clo_read_dec.
  - destruct H as ((? & ? & H) & _); exact (proj1 (crel_ty_reads _ _ _ H)).
  - destruct H as (_ & (? & ? & H)); exact (proj1 (crel_ty_reads _ _ _ H)).
  - destruct H as ((? & ? & H) & _); exact (proj2 (crel_ty_reads _ _ _ H)).
  - destruct H as (_ & (? & ? & H)); exact (proj2 (crel_ty_reads _ _ _ H)).
Defined. (* computes: a decider, run by reduction *)

(** * Equality by readings, face by face *)

(** Two closures related under [φ] to valid types read alike on every
    solved face exactly when the types are equal under [φ]. *)
Theorem crel_ty_eq_cof phi Gamma T1 T2 C1 C2 : wf_ty phi Gamma T1 -> wf_ty phi Gamma T2 ->
  crel_ty_cof phi Gamma T1 C1 -> crel_ty_cof phi Gamma T2 C2 ->
  ty_eq phi Gamma T1 T2 <-> Forall (clo_read_face C1 C2) (choices (map nf phi)).
Proof.
  intros W1 W2 (_ & H1) (_ & H2); rewrite (ty_eq_on_faces _ _ _ _ W1 W2).
  rewrite Forall_forall in H1, H2; rewrite !Forall_forall.
  split; intros H F HF; specialize (H F HF); specialize (H1 F HF); specialize (H2 F HF);
    pose proof (face_solve phi F HF) as Hf; unfold face_ty, crel_face, clo_read_face in *;
    destruct (solve dvar F) as [theta |]; try exact I;
    pose proof (wf_ty_inst _ _ _ _ W1 (proj1 Hf)) as V1; pose proof (wf_ty_inst _ _ _ _ W2 (proj1 Hf)) as V2.
  - exact (proj1 (crel_ty_eq_read _ _ _ _ _ V1 V2 H1 H2) H).
  - exact (proj2 (crel_ty_eq_read _ _ _ _ _ V1 V2 H1 H2) H).
Qed.

(** The equality under [φ] of the types of two closures related to
    them, decided face by face by comparing the closures' readings at
    each unifier. *)
Definition clo_eq_dec_cof phi Gamma T1 T2 C1 C2 : wf_ty phi Gamma T1 -> wf_ty phi Gamma T2 ->
  crel_ty_cof phi Gamma T1 C1 -> crel_ty_cof phi Gamma T2 C2 ->
  {ty_eq phi Gamma T1 T2} + {~ ty_eq phi Gamma T1 T2}.
Proof.
  intros W1 W2 H1 H2.
  assert (D : forall F, In F (choices (map nf phi)) -> {clo_read_face C1 C2 F} + {~ clo_read_face C1 C2 F}).
  { intros F HF; apply clo_read_face_dec.
    pose proof (proj1 (Forall_forall _ _) (proj2 H1) F HF) as G1; pose proof (proj1 (Forall_forall _ _) (proj2 H2) F HF) as G2.
    unfold crel_face in G1, G2; destruct (solve dvar F) as [theta |]; [| exact I].
    split; eexists _, _; eassumption. }
  destruct (Forall_in_dec _ _ D) as [E | E]; [left | right];
    rewrite (crel_ty_eq_cof _ _ _ _ _ _ W1 W2 H1 H2); exact E.
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** Under the false cofibration no face is solved, so every closure is
    related to every type, and the booleans equal the circle. *)
Example clo_absurd_eq : ty_eq [cbot] [] TBool TS1.
Proof.
  set (C := (TBool, senv [] (fun k => k), dvar)).
  assert (H : forall T, crel_ty_cof [cbot] [] T C).
  { intros T; split; [exact (cereg_senv_reg [] (Forall_nil _) _) |]; apply Forall_forall; intros F HF; vm_compute in HF; destruct HF as [<- | []].
    unfold crel_face; vm_compute; exact I. }
  apply (crel_ty_eq_cof _ _ _ _ C C (W_bool _ _ (C_nil _)) (W_s1 _ _ (C_nil _)) (H _) (H _)).
  apply Forall_forall; intros F HF; vm_compute in HF; destruct HF as [<- | []].
  unfold clo_read_face; vm_compute; exact I.
Qed.
