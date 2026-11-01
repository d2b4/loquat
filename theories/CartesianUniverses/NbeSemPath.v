(** The semantic rules of paths in C4's completeness model that need
    no path abstraction (C4's Norm, part (n3d8d3a),
    docs/plans/c4-norm.md): formation of path types and its
    congruence, congruence of application at a dimension, and the
    endpoint equations (NbeSemJudg.v states the judgments, NbeSemDsubst.v
    the laws under substitutions of dimensions).

    Source: Written here, following C3's NbeSemPath.v
    (CartesianCircle), its rules named above. C3's file follows Abel,
    Normalization by Evaluation: Dependent Types and Impredicativity,
    habilitation thesis, LMU München, end of §4.4 (p. 47), through
    C2's and C1c's. Departures: C3's relation at a path type is a
    clause of [cper]; C4's is the relation of a derivation by
    [teq_path] (NbePer.v), so the clause is read from any derivation
    at the path type ([cper_path_iff]), and the endpoints of a path
    type's two sides are related by its derivation ([cteq_path_end]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Instances,
    CartesianInterval.Entailment, CartesianInterval.InstanceLaws,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbePathEnds,
    CartesianUniverses.NbeNePath, CartesianUniverses.NbeNeApp,
    CartesianUniverses.NbeBeta, CartesianUniverses.SubstLaws,
    CartesianUniverses.NbePerLeft, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianInterval Require Import Entailment InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeSemDsubst.
From Loquat.CartesianUniverses Require Import NbePathEnds NbeNePath NbeNeApp NbeBeta SubstLaws
  NbePerLeft.
Import ListNotations.

(** * The relation at a path type *)

(** The relation at a path type, read from any derivation from it to
    itself, is the clause of C3's [cper] at path types. *)
Lemma cper_path_iff l A a0 a1 rho delta R c c' : cereg rho ->
  teq l (TPath A a0 a1) rho delta (TPath A a0 a1) rho delta R ->
  cper (TPath A a0 a1) rho delta c c' <-> creg c /\ creg c' /\
    (forall sigma r, cper A (cenv_shift sigma rho) (dscons r (dcomp sigma delta))
       (cpapp (comp_shift sigma c) r) (cpapp (comp_shift sigma c') r)) /\
    cper A rho (dscons d0 delta) (cpapp c d0) (ceval a0 rho delta) /\
    cper A rho (dscons d0 delta) (cpapp c' d0) (ceval a0 rho delta) /\
    cper A rho (dscons d1 delta) (cpapp c d1) (ceval a1 rho delta) /\
    cper A rho (dscons d1 delta) (cpapp c' d1) (ceval a1 rho delta).
Proof.
  intros G D; rewrite (cper_iff _ _ _ _ _ _ _ _ c c' G G D).
  inversion D as [| | | | | ? ? ? ? ? ? ? ? ? ? RA RA0 RA1 ? HA HA0 HA1 _ _ HR | | | | | | ]; subst.
  rewrite (HR c c').
  assert (IA : forall sigma r x y,
    cper A (cenv_shift sigma rho) (dscons r (dcomp sigma delta)) x y <-> RA sigma r x y)
    by (intros sigma r x y; apply (cper_iff _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G)
          (HA sigma r))).
  assert (I0 : forall x y, cper A rho (dscons d0 delta) x y <-> RA0 x y)
    by (intros x y; apply (cper_iff _ _ _ _ _ _ _ _ _ _ G G HA0)).
  assert (I1 : forall x y, cper A rho (dscons d1 delta) x y <-> RA1 x y)
    by (intros x y; apply (cper_iff _ _ _ _ _ _ _ _ _ _ G G HA1)).
  setoid_rewrite IA; rewrite !I0, !I1; reflexivity.
Qed.

(** The relation at a path type relates the lines of related
    computations at every stage and dimension, and their endpoints with
    the type's. *)
Lemma cper_path_line A a0 a1 rho delta c c' sigma r : cereg rho ->
  cper (TPath A a0 a1) rho delta c c' ->
  cper A (cenv_shift sigma rho) (dscons r (dcomp sigma delta))
    (cpapp (comp_shift sigma c) r) (cpapp (comp_shift sigma c') r).
Proof.
  intros G P; pose proof P as (l & R & D & _).
  apply (cper_path_iff _ _ _ _ _ _ _ _ _ G D) in P; apply P.
Qed.

Lemma cper_path_end b A a0 a1 rho delta c c' : cereg rho ->
  cper (TPath A a0 a1) rho delta c c' ->
  cper A rho (dscons (dend b) delta) (cpapp c (dend b)) (ceval (tend b a0 a1) rho delta).
Proof.
  intros G P; pose proof P as (l & R & D & _).
  apply (cper_path_iff _ _ _ _ _ _ _ _ _ G D) in P; destruct b; apply P.
Qed.

(** Equal path types relate their endpoints. *)
Lemma cteq_path_end b l A a0 a1 rho delta A' b0 b1 rho' delta' : cereg rho -> cereg rho' ->
  cteq l (TPath A a0 a1) rho delta (TPath A' b0 b1) rho' delta' ->
  cper A rho (dscons (dend b) delta) (ceval (tend b a0 a1) rho delta) (ceval (tend b b0 b1) rho' delta').
Proof.
  intros G G' (R & D).
  destruct (teq_path_end _ _ b _ _ _ _ _ _ _ _ _ _ _ D) as (RB & DB & HB & _).
  exact (proj2 (cper_iff _ _ _ _ _ _ _ _ _ _ G G' DB) HB).
Qed.

(** Equal path types have equal lines at every stage and dimension. *)
Lemma cteq_path_line l A a0 a1 rho delta A' b0 b1 rho' delta' s : cereg rho -> cereg rho' ->
  cteq l (TPath A a0 a1) rho delta (TPath A' b0 b1) rho' delta' ->
  cteq l A rho (dscons s delta) A' rho' (dscons s delta').
Proof.
  intros G G' (R & D).
  destruct (teq_path_line _ _ _ _ _ _ _ _ _ _ _ _ _ D) as (RA & HA).
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') G G'
    (ceenv_shift_dvar _ G) _ (ceenv_shift_dvar _ G') _ (ex_intro _ _ (HA dvar s)));
    intros [|n]; [reflexivity | apply (dcomp_id_l delta n) | reflexivity | apply (dcomp_id_l delta' n)].
Qed.

(** * Formation *)

Lemma csem_ty_lvl_path phi Gamma A A' a0 a0' a1 a1' lA :
  csem_ty_lvl (cshift_ctx phi) (dshift_ctx Gamma) lA A A' ->
  csem_tm_eq phi Gamma a0 a0' (ty_dsubst1 d0 A) ->
  csem_tm_eq phi Gamma a1 a1' (ty_dsubst1 d1 A) ->
  csem_ty_lvl phi Gamma lA (TPath A a0 a1) (TPath A' a0' a1').
Proof.
  intros HA Ha0 Ha1; pose proof (proj1 (proj1 Ha0)) as HG.
  intros delta tau rho tau' rho' Hs G G' E; cbn [ty_subst].
  eexists; eapply teq_path with
    (RA := fun sigma r => cper (ty_subst (dlift tau) A) (cenv_shift sigma rho) (dscons r (dcomp sigma delta)))
    (RA0 := cper (ty_subst (dlift tau) A) rho (dscons d0 delta))
    (RA1 := cper (ty_subst (dlift tau) A) rho (dscons d1 delta)).
  - intros sigma r.
    pose proof (cereg_shift sigma _ G) as G1; pose proof (cereg_shift sigma _ G') as G1'.
    apply (cteq_cper _ _ _ _ _ _ _ G1 G1'), HA;
      [apply Instances.sat_shift, Instances.sat_comp, Hs | exact G1 | exact G1' |].
    apply csub_per_dlift; [exact G1 | exact G1' | exact (csem_shift _ _ _ _ _ _ _ _ HG Hs G G' E)].
  - apply (cteq_cper _ _ _ _ _ _ _ G G'), HA;
      [apply Instances.sat_shift, Hs | exact G | exact G' | apply csub_per_dlift; assumption].
  - apply (cteq_cper _ _ _ _ _ _ _ G G'), HA;
      [apply Instances.sat_shift, Hs | exact G | exact G' | apply csub_per_dlift; assumption].
  - exact (cper_dsubst1_line _ _ _ _ _ _ _ _ _ _ _ Ha0 Hs G G' E).
  - exact (cper_dsubst1_line _ _ _ _ _ _ _ _ _ _ _ Ha1 Hs G G' E).
  - apply releq_refl.
Qed.

Theorem csem_ty_path phi Gamma A A' a0 a0' a1 a1' :
  csem_ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  csem_tm_eq phi Gamma a0 a0' (ty_dsubst1 d0 A) ->
  csem_tm_eq phi Gamma a1 a1' (ty_dsubst1 d1 A) ->
  csem_ty_eq phi Gamma (TPath A a0 a1) (TPath A' a0' a1').
Proof.
  intros (_ & lA & HA) Ha0 Ha1; split; [exact (proj1 (proj1 Ha0)) |].
  exists lA; exact (csem_ty_lvl_path _ _ _ _ _ _ _ _ _ HA Ha0 Ha1).
Qed.

Corollary csem_wf_path phi Gamma A a0 a1 :
  csem_wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  csem_has_ty phi Gamma a0 (ty_dsubst1 d0 A) ->
  csem_has_ty phi Gamma a1 (ty_dsubst1 d1 A) ->
  csem_wf_ty phi Gamma (TPath A a0 a1).
Proof. apply csem_ty_path. Qed.

(** * Application at a dimension *)

Lemma ccof_eval_papp t r rho delta : cereg rho ->
  ccof (ceval (papp t r) rho delta) (cpapp (ceval t rho delta) (dsubst delta r)).
Proof.
  intros G; split; intros m.
  - exists m; intros sigma; destruct m as [| k]; [exact I |].
    apply vpapp_le; [lia | apply eval_le; [lia | apply env_le_refl]].
  - exists (S m); intros sigma; apply vpapp_le; [lia | apply eval_le; [lia | apply cat_le; [exact G | lia]]].
Qed.

(** The instance of a valid line of types at a dimension is valid. *)
Lemma csem_wf_dsubst1 phi Gamma A a0 a1 r :
  csem_wf_ty phi Gamma (TPath A a0 a1) -> csem_wf_ty phi Gamma (ty_dsubst1 r A).
Proof.
  intros (HG & l & HP); split; [exact HG |]; exists l; intros delta tau rho tau' rho' Hs G G' E.
  pose proof (HP _ _ _ _ _ Hs G G' E) as P; cbn [ty_subst] in P.
  rewrite !ty_subst_dsubst1; unfold ty_dsubst1; apply (proj2 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ G G')).
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G G' G G' (ceenv_refl _) _ (ceenv_refl _) _
    (cteq_path_line _ _ _ _ _ _ _ _ _ _ _ (dsubst delta r) G G' P));
    apply seq_dsubst1.
Qed.

Theorem csem_papp phi Gamma A a0 a1 t t' r r' :
  csem_tm_eq phi Gamma t t' (TPath A a0 a1) -> entails phi (ceq r r') ->
  csem_tm_eq phi Gamma (papp t r) (papp t' r') (ty_dsubst1 r A).
Proof.
  intros (HP & Ht) Hr; split; [exact (csem_wf_dsubst1 _ _ _ _ _ r HP) |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (Ht _ _ _ _ _ Hs G G' E) as P; cbn [ty_subst] in P.
  destruct (cper_reg _ _ _ _ _ P) as (Rc & Rc').
  pose proof (cper_path_line _ _ _ _ _ _ _ dvar (dsubst delta r) G P) as L.
  apply (proj1 (cper_line_dsubst1 _ _ _ _ _ _ _ G)).
  assert (L1 : cper (ty_subst (dlift tau) A) rho (dscons (dsubst delta r) delta)
    (cpapp (ceval (tm_subst tau t) rho delta) (dsubst delta r))
    (cpapp (ceval (tm_subst tau' t') rho' delta) (dsubst delta r'))).
  { rewrite <- (sat_entails_eq _ _ _ _ Hs Hr).
    refine (cper_ext _ _ _ _ _ _ _ G (comp_eq_papp _ _ _ (comp_eq_shift_dvar _ Rc))
      (comp_eq_papp _ _ _ (comp_eq_shift_dvar _ Rc')) (creg_papp _ _ Rc) (creg_papp _ _ Rc') _).
    refine (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_dvar _ G) _ L).
    intros [|n]; [reflexivity | apply (dcomp_id_l delta n)]. }
  cbn [tm_subst].
  exact (cper_ccof _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G')
    (ccof_sym _ _ (ccof_eval_papp _ _ _ _ G)) (ccof_sym _ _ (ccof_eval_papp _ _ _ _ G')) L1).
Qed.

(** * The endpoints *)

Theorem csem_papp_end b phi Gamma A a0 a1 t :
  csem_has_ty phi Gamma t (TPath A a0 a1) ->
  csem_tm_eq phi Gamma (papp t (dend b)) (tend b a0 a1) (ty_dsubst1 (dend b) A).
Proof.
  intros (HP & Ht); split; [exact (csem_wf_dsubst1 _ _ _ _ _ _ HP) |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ (proj1 HP) Hs) G G' E) as El.
  pose proof (Ht _ _ _ _ _ Hs G G El) as Pt; cbn [ty_subst] in Pt.
  destruct HP as (_ & l & HP); pose proof (HP _ _ _ _ _ Hs G G' E) as PT; cbn [ty_subst] in PT.
  pose proof (cper_trans _ _ _ _ _ _ G (cper_path_end b _ _ _ _ _ _ _ G Pt)
    (cteq_path_end b _ _ _ _ _ _ _ _ _ _ _ G G' PT)) as P.
  apply (proj1 (cper_line_dsubst1 _ _ _ _ _ _ _ G)).
  replace (dsubst delta (dend b)) with (dend b) by (destruct b; reflexivity).
  change (tm_subst tau (papp t (dend b))) with (papp (tm_subst tau t) (dend b)).
  replace (ceval (tm_subst tau' (tend b a0 a1)) rho' delta)
    with (ceval (tend b (tm_subst tau' a0) (tm_subst tau' a1)) rho' delta) by (destruct b; reflexivity).
  refine (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) _ P).
  destruct b; exact (ccof_sym _ _ (ccof_eval_papp _ _ _ _ G)).
Qed.

(** * Examples *)

(** The type of paths from [true] to itself is a type. *)
Example csem_wf_path_true : csem_wf_ty nil nil (TPath TBool ttrue ttrue).
Proof.
  apply csem_wf_path; [apply csem_bool | apply csem_true | apply csem_true]; apply csem_ctx_nil.
Qed.
