(** Computability predicates for the soundness of C4-SNe's
    normalization function. [comp n T v Γ A u] says that the term [u]
    of type [A], with value [v] at the type reading [T], is computable
    to level [n]; [compty n T Γ A], that the type [A] with reading [T]
    is. At each stage, after a substitution of dimensions, they match on
    the normal type read back from [T]: a term of [bool], of the
    universe or of a neutral type equals the readback of its value, and
    a term of the universe decodes to a computable type; a term of a
    path type is computable when its application to a fresh dimension
    is, at the normal line. A type equals its normal type, and at a path
    type its normal line and normal endpoints are computable, and a
    type's reading keeps its head at later stages unless it is neutral.
    Level [0] holds of everything, and the fundamental lemma is to prove
    every level. Here: the predicates, their extensionality in the
    readings, and their closure under substitution of dimensions;
    ComputabilityLaws.v has the rest of their laws.

    Source: Written here, for the soundness of the normalization
    function of Evaluation.v, part (u4c) of the experiment "Injectivity
    under a cubical universe" (docs/system-map.md, "Experiments"),
    following CartesianPaths_SNe.Computability (C1b-SNe). Departures
    from C1b-SNe's predicates:
    - C1b-SNe recurs on the size of the syntactic type, which a type
      [TEl a] does not have: its shape is that of [a]'s reading, which
      varies with the stage. Here the predicates recur on a level, with
      a type's reading as an index, and each stage asks only for one
      step of the reading of its type.
    - Each equation is stated at the normal type, the readback of the
      reading, and lines are taken at their normal type, so that the
      predicates depend on a syntactic type only through the type's
      reading: closure under equal types needs no inversion of type
      equality.
    - A path type's clause takes the fresh dimension in the context
      weakened by a dimension, as readback does, and gets the other
      dimensions from the substitution at the next level, so that each
      level reads only depths that the fuel of readback bounds.
    - The stability of a type's head ([stable]) is asked for, since the
      model of Model.v is stage by stage: without it, a path type at
      one stage could read as another type at a later one.

    System: CartesianUniverses_SNe. Layer: semantic metatheory.
    Dependencies: CartesianUniverses_SNe.Fuel, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses_SNe Require Export Fuel.
Import ListNotations.

(** * The predicates *)

(** The normal type of a type reading. *)
Definition nty (T : tval) : ty := readback_ty (tfuel T) T.

(** The head of a type reading, [0] for a neutral type. *)
Definition rhd (A : rty) : nat :=
  match A with RTNe _ => 0 | RTBool => 1 | RTPath _ _ _ => 2 | RTU => 3 end.

(** A type reading keeps its head at every later stage unless it is
    neutral: evaluation gives no such guarantee stage by stage, so the
    predicates ask for it. *)
Definition stable (T : tval) : Prop :=
  forall sigma, rhd (T dvar) = 0 \/ rhd (T sigma) = rhd (T dvar).

(** One stage of the predicates, given those of the next level. *)
Definition comp1 (P : tval -> val -> list ty -> ty -> tm -> Prop)
    (PT : tval -> list ty -> ty -> Prop) (T : tval) (v : val) (Gamma : list ty)
    (A : ty) (u : tm) : Prop :=
  has_ty Gamma u A /\
  match nty T with
  | TPath B _ _ =>
      P (tline T) (vline v) (dshift_ctx Gamma) B (papp (tm_dshift u) (dvar 0))
  | TU _ => tm_eq Gamma u (readback (fuel T v) T v) A /\ PT (vdecode v) Gamma (TEl u)
  | _ => tm_eq Gamma u (readback (fuel T v) T v) A
  end.

Definition compty1 (P : tval -> val -> list ty -> ty -> tm -> Prop)
    (PT : tval -> list ty -> ty -> Prop) (T : tval) (Gamma : list ty) (A : ty) : Prop :=
  ty_eq Gamma A (nty T) /\ stable T /\
  match nty T with
  | TPath B b0 b1 =>
      PT (tline T) (dshift_ctx Gamma) B /\
      P (tend d0 T) (vend0 T) Gamma (ty_dsubst1 d0 B) b0 /\
      P (tend d1 T) (vend1 T) Gamma (ty_dsubst1 d1 B) b1
  | _ => True
  end.

Fixpoint comp (n : nat) (T : tval) (v : val) (Gamma : list ty) (A : ty) (u : tm)
    {struct n} : Prop :=
  match n with
  | 0 => True
  | S n =>
      forall rho,
        comp1 (comp n) (compty n) (tshift rho T) (vshift rho v) (dctx rho Gamma)
          (ty_dsubst rho A) (tm_dsubst rho u)
  end
with compty (n : nat) (T : tval) (Gamma : list ty) (A : ty) {struct n} : Prop :=
  match n with
  | 0 => True
  | S n =>
      forall rho,
        compty1 (comp n) (compty n) (tshift rho T) (dctx rho Gamma) (ty_dsubst rho A)
  end.

(** The only universe a normal type can be is [TU 0]. *)
Lemma nty_U T l : nty T = TU l -> l = 0.
Proof. unfold nty, tfuel; cbn [readback_ty]; destruct (T dvar); congruence. Qed.

(** * Readings that agree at every stage *)

Definition tsim (T T' : tval) : Prop := forall sigma, rteq (T sigma) (T' sigma).
Definition vsim (v v' : val) : Prop := forall sigma, req (v sigma) (v' sigma).

Lemma nty_ext T T' : tsim T T' -> nty T = nty T'.
Proof.
  intros H; unfold nty, tfuel; rewrite (rdepth_rteq _ _ (H dvar)).
  apply readback_ty_ext, H.
Qed.

Lemma readback_fuel_ext T T' v v' :
  tsim T T' -> vsim v v' -> readback (fuel T v) T v = readback (fuel T' v') T' v'.
Proof.
  intros HT Hv; unfold fuel; rewrite (rdepth_rteq _ _ (HT dvar)), (vdepth_req _ _ (Hv dvar)).
  now apply readback_ext.
Qed.

Lemma rhd_rteq A B : rteq A B -> rhd A = rhd B.
Proof. destruct A, B; cbn; tauto. Qed.

Lemma stable_ext T T' : tsim T T' -> stable T -> stable T'.
Proof.
  intros HT H sigma; rewrite <- (rhd_rteq _ _ (HT dvar)), <- (rhd_rteq _ _ (HT sigma)).
  apply H.
Qed.

Lemma comp1_ext (P : tval -> val -> list ty -> ty -> tm -> Prop)
    (PT : tval -> list ty -> ty -> Prop) T T' v v' Gamma A u :
  (forall T T' v v' Gamma A u, tsim T T' -> vsim v v' -> P T v Gamma A u -> P T' v' Gamma A u) ->
  (forall T T' Gamma A, tsim T T' -> PT T Gamma A -> PT T' Gamma A) ->
  tsim T T' -> vsim v v' -> comp1 P PT T v Gamma A u -> comp1 P PT T' v' Gamma A u.
Proof.
  intros HP HPT HT Hv [Hu H]; split; [exact Hu |].
  rewrite <- (nty_ext _ _ HT), <- (readback_fuel_ext _ _ _ _ HT Hv).
  destruct (nty T); try exact H.
  - revert H; apply HP; intros s; [apply rline_rteq, HT | apply rapp_req, Hv].
  - destruct H as [H1 H2]; split; [exact H1 |].
    revert H2; apply HPT; intros s; apply decode_req, Hv.
Qed.

Lemma compty1_ext (P : tval -> val -> list ty -> ty -> tm -> Prop)
    (PT : tval -> list ty -> ty -> Prop) T T' Gamma A :
  (forall T T' v v' Gamma A u, tsim T T' -> vsim v v' -> P T v Gamma A u -> P T' v' Gamma A u) ->
  (forall T T' Gamma A, tsim T T' -> PT T Gamma A -> PT T' Gamma A) ->
  tsim T T' -> compty1 P PT T Gamma A -> compty1 P PT T' Gamma A.
Proof.
  intros HP HPT HT (HA & Hs & H); rewrite (nty_ext _ _ HT) in HA, H.
  split; [exact HA | split; [exact (stable_ext _ _ HT Hs) |]].
  destruct (nty T'); try exact H.
  destruct H as (HL & H0 & H1); repeat split.
  - revert HL; apply HPT; intros s; apply rline_rteq, HT.
  - revert H0; apply HP; intros s; [apply rline_rteq, HT | apply rend0_rteq, HT].
  - revert H1; apply HP; intros s; [apply rline_rteq, HT | apply rend1_rteq, HT].
Qed.

Lemma comp_ext_all n :
  (forall T T' v v' Gamma A u,
     tsim T T' -> vsim v v' -> comp n T v Gamma A u -> comp n T' v' Gamma A u) /\
  (forall T T' Gamma A, tsim T T' -> compty n T Gamma A -> compty n T' Gamma A).
Proof.
  induction n as [| n [IH IHT]]; split; cbn [comp compty]; auto.
  - intros T T' v v' Gamma A u HT Hv H rho.
    apply comp1_ext with (tshift rho T) (vshift rho v); auto; intros s; [apply HT | apply Hv].
  - intros T T' Gamma A HT H rho.
    apply compty1_ext with (tshift rho T); auto; intros s; apply HT.
Qed.

Lemma comp_ext n T T' v v' Gamma A u :
  tsim T T' -> vsim v v' -> comp n T v Gamma A u -> comp n T' v' Gamma A u.
Proof. apply comp_ext_all. Qed.

Lemma compty_ext n T T' Gamma A : tsim T T' -> compty n T Gamma A -> compty n T' Gamma A.
Proof. apply comp_ext_all. Qed.

(** * Substitution of dimensions *)

Lemma tsim_shift_comp T rho sigma :
  trel T T -> tsim (tshift (dcomp rho sigma) T) (tshift rho (tshift sigma T)).
Proof. intros H s; apply H; apply seq_sym, dcomp_assoc. Qed.

Lemma vsim_shift_comp v rho sigma :
  vrel v v -> vsim (vshift (dcomp rho sigma) v) (vshift rho (vshift sigma v)).
Proof. intros H s; apply H; apply seq_sym, dcomp_assoc. Qed.

Theorem comp_dsubst n sigma T v Gamma A u :
  trel T T -> vrel v v -> comp n T v Gamma A u ->
  comp n (tshift sigma T) (vshift sigma v) (dctx sigma Gamma) (ty_dsubst sigma A)
    (tm_dsubst sigma u).
Proof.
  destruct n as [| n]; [trivial |]; cbn [comp]; intros HT Hv H rho.
  rewrite dctx_comp, ty_dsubst_comp, tm_dsubst_comp.
  apply comp1_ext with (tshift (dcomp rho sigma) T) (vshift (dcomp rho sigma) v);
    [apply comp_ext_all | apply comp_ext_all | apply tsim_shift_comp, HT
    | apply vsim_shift_comp, Hv | apply H].
Qed.

Theorem compty_dsubst n sigma T Gamma A :
  trel T T -> compty n T Gamma A ->
  compty n (tshift sigma T) (dctx sigma Gamma) (ty_dsubst sigma A).
Proof.
  destruct n as [| n]; [trivial |]; cbn [compty]; intros HT H rho.
  rewrite dctx_comp, ty_dsubst_comp.
  apply compty1_ext with (tshift (dcomp rho sigma) T);
    [apply comp_ext_all | apply comp_ext_all | apply tsim_shift_comp, HT | apply H].
Qed.
