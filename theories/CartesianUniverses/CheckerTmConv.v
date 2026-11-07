(** Terms compared by reading them back at closures, for C4's checker,
    which reads types as closures of the completeness model
    (decisions.md, 2026-11-07, part (e3c)). A term typed in a context
    related to closures ([crel_ctx], CheckerCtx.v) is related in the
    model to its evaluation at the closures' environment, so that value
    reads back, at a closure related to its type and at some fuel, to
    the term's normalization; two typed terms read alike exactly when
    they are equal, and searching the fuels decides the equality by
    computing on the closures and the terms alone. Under cofibration
    hypotheses the readings are compared face by face, at the instances
    of the closures and terms at each solved face's unifier. The
    comparison answers for every context and type related to the
    closures at once, as the checker's decisions do (CheckerCases.v).
    Part (e3d3c1) of C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, following C4's CheckerConv.v and
    CheckerConvFaces.v, which compare types so, and Decision.v's
    [tm_eq_dec] and FaceDecision.v's [tm_eq_dec_cof], which compare
    terms by their normalizations at contexts of types.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Unifiers.
From Loquat.CartesianUniverses Require Import SyntaxDec Soundness NbeSemComplete
  FaceDecision GluingEnvModel CheckerCtx CheckerConv CheckerConvFaces CheckerCtxCof CheckerCases CheckerShift.
Import ListNotations.

(** * Reading a term at closures *)

(** The term [t], evaluated at the environment of the closures [D],
    read back at the closure [C] at fuel [m]. *)
Definition tm_read (m : nat) (D : list clo) (C : clo) (t : tm) : option tm :=
  let '(A, rho, delta) := C in readback m A (cat rho m) delta (ceval t (senv D (fun k => k)) dvar m).

(** A typed term reads back, at a closure related to its type, to its
    normalization. *)
Theorem crel_tm_read Gamma D T C t : has_ty [] Gamma t T -> crel_ctx Gamma D -> crel_ty Gamma T C ->
  exists v, (exists m, tm_read m D C t = Some v) /\ exists n, norm n Gamma T t = Some v.
Proof.
  destruct C as [[A rho] delta]; intros Ht HD HC; destruct (crel_ty_id _ _ _ _ _ HC) as (Gr & l & E).
  destruct (cper_crb _ _ _ _ _ _ _ _ _ (cereg_cenv_ctx _ _) Gr E (crel_has _ _ _ _ Ht HD (fun k => k)))
    as (v & (n & Hn) & H).
  exists v; split; [exact H | exists n; exact Hn].
Qed.

(** A term reads back to one normal form at a closure of a regular
    environment, over closures with regular environments. *)
Lemma tm_read_unique m m' D A rho delta t v v' : cereg rho -> Forall clo_reg D ->
  tm_read m D (A, rho, delta) t = Some v -> tm_read m' D (A, rho, delta) t = Some v' -> v = v'.
Proof.
  intros Gr GD H H'; apply (crb_unique A rho delta (ceval t (senv D (fun k => k)) dvar));
    [exact (cereg_mono _ Gr) | exact (proj1 (creg_eval _ _ _ (cereg_senv_reg _ GD _))) | exists m; exact H
    | exists m'; exact H'].
Qed.

(** Whether two terms read alike at a closure, decided by comparing the
    readings the searches find, when each reads at some fuel. *)
Definition tm_read_dec D C t u : clo_reg C -> Forall clo_reg D ->
  (exists m v, tm_read m D C t = Some v) -> (exists m v, tm_read m D C u = Some v) ->
  {exists v, (exists m, tm_read m D C t = Some v) /\ (exists m, tm_read m D C u = Some v)}
  + {~ exists v, (exists m, tm_read m D C t = Some v) /\ (exists m, tm_read m D C u = Some v)}.
Proof.
  intros GC GD X1 X2.
  destruct (fuel_search _ X1) as [v1 E1], (fuel_search _ X2) as [v2 E2].
  destruct (tm_dec v1 v2) as [<- | NE]; [left; exists v1; exact (conj E1 E2) | right].
  intros (v & (m1 & F1) & (m2 & F2)); apply NE; destruct C as [[A rho] delta], E1 as (n1 & E1), E2 as (n2 & E2).
  rewrite (tm_read_unique _ _ _ _ _ _ _ _ _ GC GD E1 F1), (tm_read_unique _ _ _ _ _ _ _ _ _ GC GD E2 F2).
  reflexivity.
Defined. (* computes: a decider, run by reduction *)

(** * Equality by readings *)

(** Two terms typed at a type related to a closure are equal exactly
    when they read alike at it. *)
Theorem crel_tm_eq_read Gamma D T C t u : has_ty [] Gamma t T -> has_ty [] Gamma u T ->
  crel_ctx Gamma D -> crel_ty Gamma T C ->
  tm_eq [] Gamma t u T <-> exists v, (exists m, tm_read m D C t = Some v) /\ (exists m, tm_read m D C u = Some v).
Proof.
  intros Ht Hu HD HC; rewrite (tm_eq_norm _ _ _ _ Ht Hu).
  destruct (crel_tm_read _ _ _ _ _ Ht HD HC) as (v1 & R1 & (n1 & N1)).
  destruct (crel_tm_read _ _ _ _ _ Hu HD HC) as (v2 & R2 & (n2 & N2)).
  assert (G : clo_reg C /\ Forall clo_reg D) by exact (conj (proj1 (crel_ty_reads _ _ _ HC)) (crel_ctx_reg _ _ HD)).
  destruct C as [[A rho] delta], G as (GC & GD); split.
  - intros (v & (n & Hn) & (n' & Hn')).
    rewrite (norm_fuel_irrel _ _ _ _ _ _ _ N1 Hn) in R1; rewrite (norm_fuel_irrel _ _ _ _ _ _ _ N2 Hn') in R2.
    exists v; exact (conj R1 R2).
  - intros (v & (m & Hm) & (m' & Hm')); destruct R1 as (k1 & R1), R2 as (k2 & R2).
    rewrite (tm_read_unique _ _ _ _ _ _ _ _ _ GC GD R1 Hm) in N1.
    rewrite (tm_read_unique _ _ _ _ _ _ _ _ _ GC GD R2 Hm') in N2.
    exists v; split; [exists n1; exact N1 | exists n2; exact N2].
Qed.

(** * Equality by readings, face by face *)

(** On the face [F], if unification solves it, the instances of the two
    terms at its unifier read alike at the instances of the closures. *)
Definition tm_read_face D C t u (F : list eqn) : Prop :=
  match solve dvar F with
  | Some theta => exists v, (exists m, tm_read m (map (clo_at theta) D) (clo_at theta C) (tm_dsubst theta t) = Some v) /\
      (exists m, tm_read m (map (clo_at theta) D) (clo_at theta C) (tm_dsubst theta u) = Some v)
  | None => True
  end.

(** Two terms typed under [φ] at a type related to a closure are equal
    under [φ] exactly when they read alike on every solved face. *)
Theorem crel_tm_eq_cof phi Gamma D T C t u : has_ty phi Gamma t T -> has_ty phi Gamma u T ->
  crel_ctx_cof phi Gamma D -> crel_ty_cof phi Gamma T C ->
  tm_eq phi Gamma t u T <-> Forall (tm_read_face D C t u) (choices (map nf phi)).
Proof.
  intros Ht Hu (_ & _ & HD) (_ & HC); rewrite (tm_eq_on_faces _ _ _ _ _ Ht Hu).
  rewrite Forall_forall in HD, HC; rewrite !Forall_forall.
  split; intros H F HF; specialize (H F HF); specialize (HD F HF); specialize (HC F HF);
    pose proof (face_solve phi F HF) as Hf; unfold face_tm, crel_ctx_face, crel_face, tm_read_face in *;
    destruct (solve dvar F) as [theta |]; try exact I;
    pose proof (has_ty_inst _ _ _ _ _ Ht (proj1 Hf)) as V1; pose proof (has_ty_inst _ _ _ _ _ Hu (proj1 Hf)) as V2.
  - exact (proj1 (crel_tm_eq_read _ _ _ _ _ _ V1 V2 HD HC) H).
  - exact (proj2 (crel_tm_eq_read _ _ _ _ _ _ V1 V2 HD HC) H).
Qed.

(** Whether two terms read alike on the face [F], decided when, if
    unification solves it, each term's instance is typed at a type
    related to the closure's, in a context related to the closures'. *)
Definition tm_read_face_dec D C t u F :
  match solve dvar F with
  | Some theta => exists Gamma T, crel_ctx Gamma (map (clo_at theta) D) /\ crel_ty Gamma T (clo_at theta C) /\
      has_ty [] Gamma (tm_dsubst theta t) T /\ has_ty [] Gamma (tm_dsubst theta u) T
  | None => True
  end -> {tm_read_face D C t u F} + {~ tm_read_face D C t u F}.
Proof.
  unfold tm_read_face; destruct (solve dvar F) as [theta |]; [| now left]; intros H.
  assert (G : clo_reg (clo_at theta C) /\ Forall clo_reg (map (clo_at theta) D)).
  { destruct H as (Gamma & T & HD & HC & _); exact (conj (proj1 (crel_ty_reads _ _ _ HC)) (crel_ctx_reg _ _ HD)). }
  apply (tm_read_dec _ _ _ _ (proj1 G) (proj2 G)).
  - destruct H as (Gamma & T & HD & HC & Ht & _); destruct (crel_tm_read _ _ _ _ _ Ht HD HC) as (v & (m & E) & _).
    exists m, v; exact E.
  - destruct H as (Gamma & T & HD & HC & _ & Hu); destruct (crel_tm_read _ _ _ _ _ Hu HD HC) as (v & (m & E) & _).
    exists m, v; exact E.
Defined. (* computes: a decider, run by reduction *)

(** * The decision at closures *)

(** Two types related to one closure are equal, since the closure reads
    alike as itself on every solved face. *)
Lemma ty_of_eq phi Gamma C A B : ty_of phi Gamma C A -> ty_of phi Gamma C B -> ty_eq phi Gamma A B.
Proof.
  intros (WA & HA) (WB & HB); apply (proj2 (crel_ty_eq_cof _ _ _ _ _ _ WA WB HA HB)).
  refine (Forall_impl _ _ (proj2 HA)); intros F; unfold crel_face, clo_read_face; destruct (solve dvar F) as [theta |];
    [| intros _; exact I].
  intros H; destruct (crel_ty_reads _ _ _ H) as (_ & m & N & E); exists N; split; exists m; exact E.
Qed.

(** Whether two terms that have, in every context and type related to
    the closures under [φ], each such type under hypotheses [ψ] that
    entail [φ], are equal under [ψ] in all of them or in none: the
    contexts and types are related under [ψ] too (CheckerShift.v), the
    readings compared on each solved face of [ψ] compute on the closures
    and the terms alone, and one related context justifies the
    searches. *)
Definition tm_eq_closed psi phi D C t u : cof_le psi phi ->
  (exists Gamma A, ctx_of phi D Gamma /\ ty_of phi Gamma C A) ->
  (forall Gamma A, ctx_of phi D Gamma -> ty_of phi Gamma C A -> has_ty psi Gamma t A /\ has_ty psi Gamma u A) ->
  {forall Gamma A, ctx_of phi D Gamma -> ty_of phi Gamma C A -> tm_eq psi Gamma t u A}
  + {forall Gamma A, ctx_of phi D Gamma -> ty_of phi Gamma C A -> ~ tm_eq psi Gamma t u A}.
Proof.
  intros Hle Ex Hh.
  assert (Dec : forall F, In F (choices (map nf psi)) -> {tm_read_face D C t u F} + {~ tm_read_face D C t u F}).
  { intros F HF; apply tm_read_face_dec.
    destruct Ex as (Gamma & A & HG & HA); destruct (Hh _ _ HG HA) as (Ht & Hu).
    destruct (ctx_of_le _ _ _ _ Hle HG) as (_ & _ & _ & HD), (ty_of_le _ _ _ _ _ Hle HA) as (_ & _ & HA').
    rewrite Forall_forall in HD, HA'; specialize (HD F HF); specialize (HA' F HF).
    pose proof (face_solve psi F HF) as Hf; unfold crel_ctx_face, crel_face in HD, HA'.
    destruct (solve dvar F) as [theta |]; [| exact I].
    exists (dctx theta Gamma), (ty_dsubst theta A); split; [exact HD | split; [exact HA' | split]];
      apply has_ty_inst with (phi := psi); [exact Ht | exact (proj1 Hf) | exact Hu | exact (proj1 Hf)]. }
  destruct (Forall_in_dec _ _ Dec) as [E | NE]; [left | right]; intros Gamma A HG HA;
    destruct (Hh _ _ HG HA) as (Ht & Hu);
    destruct (ctx_of_le _ _ _ _ Hle HG) as (_ & HD), (ty_of_le _ _ _ _ _ Hle HA) as (_ & HA');
    rewrite (crel_tm_eq_cof _ _ _ _ _ _ _ Ht Hu HD HA'); [exact E | exact NE].
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** [true] and [false] read differently at the booleans' closure in the
    empty context, so they are not equal. *)
Example tm_true_false_neq : ~ tm_eq [] [] ttrue tfalse TBool.
Proof.
  set (C := (TBool, senv [] (fun k => k), dvar)).
  rewrite (crel_tm_eq_read [] [] TBool C ttrue tfalse (T_true _ _ (C_nil _)) (T_false _ _ (C_nil _)) I
    (crel_ty_wf [] [] _ (W_bool _ _ (C_nil _)) I)).
  assert (G : cereg (senv [] (fun k => k))) by exact (cereg_senv_reg [] (Forall_nil _) _).
  intros (v & (m & E) & (m' & E')).
  pose proof (tm_read_unique _ 1 _ _ _ _ _ _ _ G (Forall_nil _) E eq_refl) as ->.
  pose proof (tm_read_unique _ 1 _ _ _ _ _ _ _ G (Forall_nil _) E' eq_refl); discriminate.
Qed.
