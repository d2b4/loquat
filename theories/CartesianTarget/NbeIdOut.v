(** The path of a composition at an identity type glued to the
    composition at the path type, in C5's completeness model. Where the
    base of a composition at [TId A a0 a1] reads a pair, keeping its
    head, and its tube does at every stage on the cofibration, the path
    of the composition is related at the path type to the composition
    at the path type at its own stage ([cper_id_out]), by NbeCperStat.v's
    [cper_glue], one stage at a time ([id_out_stage]). At a later stage
    off the cofibration and along a direction not trivial there, the
    composition at an identity type reads the pair whose path is the
    composition at the path type at that stage (NbeComId.v's
    [rcof_com_id_pair]), related to the shift of the first
    (NbeIdPartLater.v); along a trivial direction it reads its base, and
    on the cofibration its tube at the target, whose paths are related
    to the composition at the path type there by hypotheses, as the Kan
    predicate at the path type gives them. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSumOut.v, the payload of a
    composition at a sum glued to the composition at a part, with a
    pair's path in place of an injection's payload.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Import NbeComId NbeIdGluePath NbeCperStat NbeStageCases NbeComStage NbeSumHead.
From Loquat.CartesianTarget Require Export NbeIdPartLater.

(** * The path glued to the composition at the path type *)

Section Out.

Variables (A : ty) (a0 a1 : tm) (r r' : dim) (a : cof) (t b : tm) (rho : cenv) (delta : stage)
  (cb : cof).

Let Y := TPath (ty_dshift A) a0 a1.
Let L := com (TId A a0 a1) r r' a t b.
Let D1 := dscons (dsubst delta r') delta.

(** The composition at the path type at a stage [d0], at the
    composition's own stage and at a later one, and the target of a
    later stage. *)
Let T d0 := com (id_line d0 A a0 a1) (dsubst d0 r) (dsubst d0 r') (csubst d0 a)
  (papp (var 1) (dvar 0)) (var 0).
Let C0 := ceval (T delta) (id_env b t rho delta) dvar.
Let Cs sigma := ceval (T (dcomp sigma delta)) (id_env b t (cenv_shift sigma rho) (dcomp sigma delta)) dvar.
Let Ds sigma := dscons (dsubst (dcomp sigma delta) r') (dcomp sigma delta).

(** The base and the tube read pairs, and the composition at the path
    type is related to itself, and at every later stage to the paths of
    the tube on the cofibration and of the base along a trivial
    direction. *)
Hypotheses (G : cereg rho)
  (Sb : cstab (ceval b rho delta))
  (Hw : cidp (ceval b rho delta) cb)
  (Hf : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     exists cf, cidp (ctube t rho delta sigma x) cf)
  (K0 : cper Y rho D1 C0 C0)
  (KT : forall sigma, Semantics.sat (dcomp sigma delta) a ->
     cper Y (cenv_shift sigma rho) (Ds sigma) (Cs sigma)
       (cidpath (ceval t (cenv_shift sigma rho) (Ds sigma))))
  (KB : forall sigma, dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r' ->
     cper Y (cenv_shift sigma rho) (Ds sigma) (Cs sigma)
       (cidpath (ceval b (cenv_shift sigma rho) (dcomp sigma delta)))).

Lemma id_out_move sigma x y : cper Y (cenv_shift sigma rho) (Ds sigma) x y ->
  cper Y (cenv_shift sigma rho) (dcomp sigma D1) x y.
Proof.
  apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G) (ceenv_refl _)
    (seq_sym _ _ (seq_shift_cons _ _ _))).
Qed.

(** The composition at the path type at a later stage is related to
    the shift of the first. *)
Lemma id_out_later sigma : cper Y (cenv_shift sigma rho) (dcomp sigma D1) (Cs sigma) (comp_shift sigma C0).
Proof.
  apply (cper_id_later_l A a0 a1 r r' a b t rho delta sigma G _ _ _ _ (cereg_shift _ _ G)).
  exact (cper_shift _ _ _ _ _ _ G K0).
Qed.

(** At every stage, the path of the composition reads a computation
    related to the shift of the composition at the path type, as
    [cper_glue] asks. *)
Lemma id_out_stage l sigma : exists x,
  cper Y (cenv_shift sigma rho) (dcomp sigma D1) x (comp_shift sigma C0) /\
  cagree l (uels l) Y (cenv_shift sigma rho) (dcomp sigma D1) (cidpath (ceval L rho delta)) sigma x.
Proof.
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  pose proof (id_out_later sigma) as HL.
  destruct (dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')) eqn:Hr.
  - (* the base *)
    exists (cidpath (ceval b (cenv_shift sigma rho) (dcomp sigma delta))); split.
    + refine (cper_trans _ _ _ _ _ _ Gs _ HL).
      exact (id_out_move _ _ _ (cper_sym _ _ _ _ _ Gs (KB sigma (proj1 (dim_eqb_spec _ _) Hr)))).
    + left; refine (rcof_trans _ _ _
        (rcof_idpath _ _ (rcof_com_id_base A a0 a1 r r' a t b rho delta sigma G Hr)) _).
      apply rcof_req; intros m.
      exact (comp_eq_idpath _ _ (comp_eq_shift_eval sigma b rho delta G) m dvar).
  - set (y := dsubst (dcomp sigma delta) r').
    destruct (decide nil (csubst (dcomp sigma delta) a)) eqn:Ha.
    + (* the tube at the target *)
      exists (cidpath (ceval t (cenv_shift sigma rho) (Ds sigma))); split.
      * refine (cper_trans _ _ _ _ _ _ Gs _ HL).
        exact (id_out_move _ _ _ (cper_sym _ _ _ _ _ Gs (KT sigma (proj1 (decide_csat _ _) Ha)))).
      * left; set (E := cenv_shift dshift (cenv_shift sigma rho)).
        assert (GE : cereg E) by (apply cereg_shift, Gs).
        assert (Q : comp_eq (comp_shift (dscons y dvar) (ceval t E (dup (dcomp sigma delta))))
                      (ceval t (cenv_shift sigma rho) (Ds sigma))).
        { apply (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ GE)), comp_eq_eval.
          - exact (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ Gs)
              (ceenv_shift_seq _ _ _ Gs (dshift_seq y dvar))).
          - exact (seq_sim_cons y _ _ _ (dcomp_id_l _)). }
        apply (rcof_idpath (fun m => ceval L rho delta m sigma)
          (fun m => ceval t (cenv_shift sigma rho) (Ds sigma) m dvar)).
        refine (rcof_trans _ _ _ (rcof_com_id_tube A a0 a1 r r' a t b rho delta sigma G Hr Ha) _).
        refine (rcof_trans _
          (fun m => ceval t E (dup (dcomp sigma delta)) m (dcomp dvar (dscons y dvar))) _ _ _).
        -- pose proof (creg_eval t E (dup (dcomp sigma delta)) GE) as (_ & Rt).
           split; intros m; exists m;
             [exact (proj1 (rrel_req _ _ (Rt m _ _ (seq_sym _ _ (dcomp_id_l _)))))
             | exact (proj1 (rrel_req _ _ (Rt m _ _ (dcomp_id_l _))))].
        -- apply rcof_req; intros m; exact (Q m dvar).
    + (* the pair whose path is the composition at the path type *)
      exists (Cs sigma); split; [exact HL | left].
      destruct (Sb sigma) as (_ & _ & Sp); destruct (Sp cb Hw) as (cb' & Hw' & _).
      assert (HT : forall C, In C (stuck_clauses (csubst (dcomp sigma delta) a)) -> clause_ok C = true ->
        exists m, is_ridpair (ceval t (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta)) m
                                 (dcomp dvar (face_mgu C))) = true).
      { intros C HC Ok; destruct (Hf _ (face_mgu C 0) (face_stage_sat a delta sigma C HC Ok)) as (cf & Hc).
        exact (tube_clause_ridpair t rho delta sigma C cf G Hc). }
      destruct (com_id_pair_fuel a t b rho delta sigma G cb' Hw' HT) as (M & p & HM & HTM).
      pose proof (rcof_idpath _ _ (rcof_com_id_pair A a0 a1 r r' a t b rho delta sigma G M cb' p Hr Ha HM HTM))
        as H.
      refine (rcof_trans _ _ _ H _); apply rcof_req; intros m.
      assert (E : comp_eq (ceval (T (dcomp sigma delta)) (ccons (cidpath (comp_shift sigma (ceval b rho delta)))
           (ccons (cvtube (cidpath (ceval t (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta)))))
              (cenv_shift sigma rho))) dvar) (Cs sigma)).
      { apply comp_eq_eval; [| apply seq_refl].
        apply ceenv_ccons; [apply comp_eq_idpath, comp_eq_shift_eval, G | apply ceenv_refl]. }
      exact (E m dvar).
Qed.

(** So the path of the composition is related to the composition at
    the path type. *)
Theorem cper_id_out : cper Y rho D1 (cidpath (ceval L rho delta)) C0.
Proof.
  pose proof K0 as (l0 & R & D & _).
  exact (cper_glue l0 Y rho D1 _ _ G (ex_intro _ R D) (creg_idpath _ (creg_eval _ _ _ G)) K0
    (id_out_stage l0)).
Qed.

End Out.
