(** Inversion of the judgmental equality of path types under any
    cofibrations, over the judgments of any cubical rung with path
    types: two path types equal under [φ], each well formed there, have
    lines equal under [φ] weakened by the path's dimension, and equal
    endpoints. The equality is read at each stage that satisfies [φ],
    where the rung's inversion without hypotheses applies, and the
    instances are joined again over the faces of [φ]. A module type
    [PathInversionJudgments] holds C1a's dimensions and cofibrations,
    the row's syntax and judgments, the satisfaction of cofibrations by
    a stage and the equality of path data, each with its definition as
    a law, and the laws and lemmas the proof uses; a functor [Make] over
    it proves the theorem. A rung's `RowPathInversion.v` gives the
    fields, and its `PathInversion.v` includes [Make] at that row.

    Source: Written here, for the shared cubical library; the statement
    and proof are those of C2's and C3's [PathInversion.v]
    (CartesianGlue, CartesianCircle). Their joining of instances follows
    Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2,
    Remark 4.18 (p. 23): a judgment under [φ] follows from its instances
    at the stages that satisfy [φ], which the row's restriction lemmas
    state; each instance is inverted by the rung's [path_eq_inv]. The
    module type and functor follow the reuse pilot
    (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** C1a's dimensions and cofibrations, the row's syntax and judgments,
    and the definitions, laws and lemmas the proof of [Make] uses. *)
Module Type PathInversionJudgments.
  (** C1a's dimension terms and cofibrations, their substitutions and
      entailment, and the satisfaction of cofibrations by a stage. *)
  Parameter Inline dim cof : Type.
  Parameter Inline d0 d1 : dim.
  Parameter Inline dvar : nat -> dim.
  Parameter Inline dsubst : (nat -> dim) -> dim -> dim.
  Parameter Inline dshift : nat -> dim.
  Parameter Inline dscons : dim -> (nat -> dim) -> nat -> dim.
  Parameter Inline dup : (nat -> dim) -> nat -> dim.
  Parameter Inline csubst : (nat -> dim) -> cof -> cof.
  Parameter Inline cshift : cof -> cof.
  Parameter Inline cshift_ctx : list cof -> list cof.
  Parameter Inline entails : list cof -> cof -> Prop.
  Parameter Inline sat : (nat -> dim) -> list cof -> Prop.

  (** The row's syntax and judgments, and the equality of path data. *)
  Parameter Inline ty tm : Type.
  Parameter Inline TPath : ty -> tm -> tm -> ty.
  Parameter Inline ty_dsubst : (nat -> dim) -> ty -> ty.
  Parameter Inline tm_dsubst : (nat -> dim) -> tm -> tm.
  Parameter Inline ty_dsubst1 : dim -> ty -> ty.
  Parameter Inline dshift_ctx : list ty -> list ty.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline ty_eq : list cof -> list ty -> ty -> ty -> Prop.
  Parameter Inline tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop.
  Parameter Inline path_eq :
    list cof -> list ty -> ty -> tm -> tm -> ty -> tm -> tm -> Prop.

  (** ** Definitions *)
  Parameter Inline sat_def : forall theta phi,
    sat theta phi = (forall c, In c phi -> entails [] (csubst theta c)).
  Parameter Inline path_eq_def : forall psi Gamma A a0 a1 B b0 b1,
    path_eq psi Gamma A a0 a1 B b0 b1
    = (ty_eq (cshift_ctx psi) (dshift_ctx Gamma) A B /\
       tm_eq psi Gamma a0 b0 (ty_dsubst1 d0 A) /\
       tm_eq psi Gamma a1 b1 (ty_dsubst1 d1 A)).

  (** ** Laws of the substitutions *)
  Parameter Inline dscons_0 : forall r rho, dscons r rho 0 = r.
  Parameter Inline dscons_S : forall r rho n, dscons r rho (S n) = rho n.
  Parameter Inline dshift_def : forall n, dshift n = dvar (S n).
  Parameter Inline dsubst_dvar : forall sigma n, dsubst sigma (dvar n) = sigma n.
  Parameter Inline dsubst_d0 : forall sigma, dsubst sigma d0 = d0.
  Parameter Inline dsubst_d1 : forall sigma, dsubst sigma d1 = d1.
  Parameter Inline dsubst_id : forall r, dsubst dvar r = r.
  Parameter Inline dup_dscons : forall rho rho' r n,
    dsubst (dscons r rho') (dup rho n) = dscons r (fun m => dsubst rho' (rho m)) n.
  Parameter Inline cshift_def : forall a, cshift a = csubst dshift a.
  Parameter Inline cshift_ctx_def : forall phi, cshift_ctx phi = map cshift phi.
  Parameter Inline csubst_ext : forall sigma tau a,
    (forall n, sigma n = tau n) -> csubst sigma a = csubst tau a.
  Parameter Inline csubst_comp : forall sigma tau a,
    csubst sigma (csubst tau a) = csubst (fun n => dsubst sigma (tau n)) a.
  Parameter Inline ty_dsubst1_def : forall r A, ty_dsubst1 r A = ty_dsubst (dscons r dvar) A.
  Parameter Inline ty_dsubst_ext : forall A sigma tau,
    (forall n, sigma n = tau n) -> ty_dsubst sigma A = ty_dsubst tau A.
  Parameter Inline ty_dsubst_comp : forall A sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A.
  Parameter Inline ty_dsubst_path : forall sigma A a0 a1,
    ty_dsubst sigma (TPath A a0 a1)
    = TPath (ty_dsubst (dup sigma) A) (tm_dsubst sigma a0) (tm_dsubst sigma a1).
  Parameter Inline dctx_comp : forall sigma tau Gamma,
    map (ty_dsubst tau) (map (ty_dsubst sigma) Gamma)
    = map (ty_dsubst (fun n => dsubst tau (sigma n))) Gamma.
  Parameter Inline dctx_dshift : forall Gamma,
    map (ty_dsubst dshift) Gamma = dshift_ctx Gamma.

  (** ** Rules and lemmas of the judgments *)
  Parameter Inline T_conv : forall phi Gamma t A B,
    has_ty phi Gamma t A -> ty_eq phi Gamma A B -> has_ty phi Gamma t B.
  Parameter Inline TE_sym : forall phi Gamma A B, ty_eq phi Gamma A B -> ty_eq phi Gamma B A.
  Parameter Inline wf_path_inv : forall phi Gamma A a0 a1, wf_ty phi Gamma (TPath A a0 a1) ->
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
    has_ty phi Gamma a0 (ty_dsubst1 d0 A) /\ has_ty phi Gamma a1 (ty_dsubst1 d1 A).
  Parameter Inline path_eq_inv : forall Gamma A a0 a1 B b0 b1,
    ty_eq [] Gamma (TPath A a0 a1) (TPath B b0 b1) -> path_eq [] Gamma A a0 a1 B b0 b1.
  Parameter Inline wf_ty_dsubst1 : forall phi Gamma A r,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A -> wf_ty phi Gamma (ty_dsubst1 r A).
  Parameter Inline ty_eq_dsubst1 : forall phi Gamma A B r,
    ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A B ->
    ty_eq phi Gamma (ty_dsubst1 r A) (ty_dsubst1 r B).

  (** ** Restriction to the stages that satisfy the cofibrations *)
  Parameter Inline ty_eq_inst : forall phi Gamma A B rho,
    ty_eq phi Gamma A B -> sat rho phi ->
    ty_eq [] (map (ty_dsubst rho) Gamma) (ty_dsubst rho A) (ty_dsubst rho B).
  Parameter Inline ty_eq_of_instances : forall phi Gamma A B,
    wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    (forall theta, sat theta phi ->
       ty_eq [] (map (ty_dsubst theta) Gamma) (ty_dsubst theta A) (ty_dsubst theta B)) ->
    ty_eq phi Gamma A B.
  Parameter Inline tm_eq_of_instances : forall phi Gamma t u A,
    wf_ty phi Gamma A -> has_ty phi Gamma t A -> has_ty phi Gamma u A ->
    (forall theta, sat theta phi ->
       tm_eq [] (map (ty_dsubst theta) Gamma) (tm_dsubst theta t) (tm_dsubst theta u)
         (ty_dsubst theta A)) ->
    tm_eq phi Gamma t u A.
End PathInversionJudgments.

Module Make (Import R : PathInversionJudgments).

(** A substitution under a binder, then of the bound dimension. *)
Local Lemma dsubst1_dup r rho B :
  ty_dsubst1 r (ty_dsubst (dup rho) B) = ty_dsubst (dscons r rho) B.
Proof.
  rewrite ty_dsubst1_def, ty_dsubst_comp; apply ty_dsubst_ext; intros n.
  rewrite dup_dscons; destruct n; rewrite ?dscons_0, ?dscons_S, ?dsubst_id; reflexivity.
Qed.

(** Two path types equal under any hypotheses, each well formed, have
    equal lines and endpoints. *)
Theorem path_eq_inv_any phi Gamma A a0 a1 B b0 b1 :
  wf_ty phi Gamma (TPath A a0 a1) -> wf_ty phi Gamma (TPath B b0 b1) ->
  ty_eq phi Gamma (TPath A a0 a1) (TPath B b0 b1) -> path_eq phi Gamma A a0 a1 B b0 b1.
Proof.
  intros HP HQ E.
  destruct (wf_path_inv _ _ _ _ _ HP) as (HA & Ha0 & Ha1).
  destruct (wf_path_inv _ _ _ _ _ HQ) as (HB & Hb0 & Hb1).
  (* At a stage, the inversion without hypotheses. *)
  assert (Hat : forall theta, sat theta phi ->
    path_eq [] (map (ty_dsubst theta) Gamma) (ty_dsubst (dup theta) A) (tm_dsubst theta a0)
      (tm_dsubst theta a1) (ty_dsubst (dup theta) B) (tm_dsubst theta b0) (tm_dsubst theta b1)).
  { intros theta Hs; apply path_eq_inv; rewrite <- !ty_dsubst_path.
    exact (ty_eq_inst _ _ _ _ _ E Hs). }
  assert (EL : ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A B).
  { apply ty_eq_of_instances; [exact HA | exact HB |].
    intros theta Hs; set (theta' := fun n => theta (S n)).
    assert (Hs' : sat theta' phi).
    { rewrite sat_def in Hs |- *; intros c Hc.
      rewrite cshift_ctx_def in Hs; specialize (Hs (cshift c) (in_map _ _ _ Hc)).
      rewrite cshift_def, csubst_comp in Hs.
      rewrite (csubst_ext theta' (fun n => dsubst theta (dshift n))); [exact Hs |].
      intros n; rewrite dshift_def, dsubst_dvar; reflexivity. }
    pose proof (Hat theta' Hs') as Ht; rewrite path_eq_def in Ht.
    destruct Ht as (EA & _ & _).
    pose proof (ty_eq_dsubst1 [] _ _ _ (theta 0) EA) as E0.
    rewrite !dsubst1_dup in E0.
    assert (Hth : forall C, ty_dsubst (dscons (theta 0) theta') C = ty_dsubst theta C)
      by (intros C; apply ty_dsubst_ext; intros [|n]; [apply dscons_0 | rewrite dscons_S; reflexivity]).
    rewrite !Hth in E0.
    replace (map (ty_dsubst theta) (dshift_ctx Gamma)) with (map (ty_dsubst theta') Gamma);
      [exact E0 |].
    rewrite <- dctx_dshift, dctx_comp; apply map_ext; intros C; apply ty_dsubst_ext.
    intros n; rewrite dshift_def, dsubst_dvar; reflexivity. }
  (* The instance of an endpoint's type at a stage. *)
  assert (Hend : forall theta r, ty_dsubst theta (ty_dsubst1 r A)
                                 = ty_dsubst1 (dsubst theta r) (ty_dsubst (dup theta) A)).
  { intros theta r; rewrite dsubst1_dup, ty_dsubst1_def, ty_dsubst_comp.
    apply ty_dsubst_ext; intros [|n]; rewrite ?dscons_0, ?dscons_S, ?dsubst_dvar; reflexivity. }
  pose proof (ty_eq_dsubst1 _ _ _ _ d0 EL) as E0.
  pose proof (ty_eq_dsubst1 _ _ _ _ d1 EL) as E1.
  rewrite path_eq_def; split; [exact EL | split].
  - apply tm_eq_of_instances;
      [exact (wf_ty_dsubst1 _ _ _ d0 HA) | exact Ha0 | exact (T_conv _ _ _ _ _ Hb0 (TE_sym _ _ _ _ E0)) |].
    intros theta Hs; rewrite Hend, dsubst_d0.
    pose proof (Hat theta Hs) as Ht; rewrite path_eq_def in Ht; exact (proj1 (proj2 Ht)).
  - apply tm_eq_of_instances;
      [exact (wf_ty_dsubst1 _ _ _ d1 HA) | exact Ha1 | exact (T_conv _ _ _ _ _ Hb1 (TE_sym _ _ _ _ E1)) |].
    intros theta Hs; rewrite Hend, dsubst_d1.
    pose proof (Hat theta Hs) as Ht; rewrite path_eq_def in Ht; exact (proj2 (proj2 Ht)).
Qed.

End Make.
