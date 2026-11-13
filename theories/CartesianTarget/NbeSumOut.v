(** The payload of a composition at a sum glued to the composition at a
    part, in C5's completeness model. Where the base of a composition at
    [TSum A B] reads an injection into the part [bp], keeping its head,
    and its tube does at every stage on the cofibration, the payload of
    the composition is related at the part to the composition at the
    part at its own stage ([cper_sum_out]), by NbeCperStat.v's
    [cper_glue], one stage at a time ([sum_out_stage]). At a later stage
    off the cofibration and along a direction not trivial there, the
    composition at a sum reads the injection of the composition at the
    part at that stage (NbeComSum.v's [rcof_com_sum_part]), related to
    the shift of the first (NbeSumPartLater.v); along a trivial
    direction it reads its base, and on the cofibration its tube at the
    target, whose payloads are related to the composition at the part
    there by hypotheses, as the Kan predicate at the part gives them. A
    part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeKanElLeft.v, its composition
    at a decoding related to the right side's one stage at a time.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Import NbeComSum NbeSumGlue NbeCperStat NbeStageCases NbeComStage.
From Loquat.CartesianTarget Require Export NbeSumPartLater.

(** * The payload glued to the composition at the part *)

Section Out.

Variables (bp : bool) (A B : ty) (r r' : dim) (a : cof) (t b : tm) (rho : cenv) (delta : stage).

Let Y := spart bp A B.
Let L := com (TSum A B) r r' a t b.
Let D1 := dscons (dsubst delta r') delta.

(** The composition at the part at a stage [d0], at the composition's
    own stage and at a later one, and the target of a later stage. *)
Let T d0 := com (part_ty d0 Y) (dsubst d0 r) (dsubst d0 r') (csubst d0 a) (papp (var 1) (dvar 0)) (var 0).
Let C0 := ceval (T delta) (part_env b t rho delta) dvar.
Let Cs sigma := ceval (T (dcomp sigma delta)) (part_env b t (cenv_shift sigma rho) (dcomp sigma delta)) dvar.
Let Ds sigma := dscons (dsubst (dcomp sigma delta) r') (dcomp sigma delta).

(** The base and the tube read injections into the part, and the
    composition at the part is related to itself, and at every later
    stage to the payloads of the tube on the cofibration and of the
    base along a trivial direction. *)
Hypotheses (G : cereg rho)
  (Sb : cstab (ceval b rho delta))
  (Hw : cpart bp (ceval b rho delta))
  (Hf : forall sigma x, Semantics.sat (dcomp sigma delta) a -> cpart bp (ctube t rho delta sigma x))
  (K0 : cper Y rho D1 C0 C0)
  (KT : forall sigma, Semantics.sat (dcomp sigma delta) a ->
     cper Y (cenv_shift sigma rho) (Ds sigma) (Cs sigma)
       (cout (ceval t (cenv_shift sigma rho) (Ds sigma))))
  (KB : forall sigma, dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r' ->
     cper Y (cenv_shift sigma rho) (Ds sigma) (Cs sigma)
       (cout (ceval b (cenv_shift sigma rho) (dcomp sigma delta)))).

Lemma sum_out_move sigma x y : cper Y (cenv_shift sigma rho) (Ds sigma) x y ->
  cper Y (cenv_shift sigma rho) (dcomp sigma D1) x y.
Proof.
  apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G) (ceenv_refl _)
    (seq_sym _ _ (seq_shift_cons _ _ _))).
Qed.

(** The composition at the part at a later stage is related to the
    shift of the first. *)
Lemma sum_out_later sigma : cper Y (cenv_shift sigma rho) (dcomp sigma D1) (Cs sigma) (comp_shift sigma C0).
Proof.
  apply (cper_part_later_l Y r r' a b t rho delta sigma G _ _ _ _ (cereg_shift _ _ G)).
  exact (cper_shift _ _ _ _ _ _ G K0).
Qed.

(** At every stage, the payload of the composition reads a computation
    related to the shift of the composition at the part, as [cper_glue]
    asks. *)
Lemma sum_out_stage l sigma : exists x,
  cper Y (cenv_shift sigma rho) (dcomp sigma D1) x (comp_shift sigma C0) /\
  cagree l (uels l) Y (cenv_shift sigma rho) (dcomp sigma D1) (cout (ceval L rho delta)) sigma x.
Proof.
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  pose proof (sum_out_later sigma) as HL.
  destruct (dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')) eqn:Hr.
  - (* the base *)
    exists (cout (ceval b (cenv_shift sigma rho) (dcomp sigma delta))); split.
    + refine (cper_trans _ _ _ _ _ _ Gs _ HL).
      exact (sum_out_move _ _ _ (cper_sym _ _ _ _ _ Gs (KB sigma (proj1 (dim_eqb_spec _ _) Hr)))).
    + left; refine (rcof_trans _ _ _ (rcof_out _ _ (rcof_com_sum_base A B r r' a t b rho delta sigma G Hr)) _).
      apply rcof_req; intros m.
      exact (comp_eq_out _ _ (comp_eq_shift_eval sigma b rho delta G) m dvar).
  - set (y := dsubst (dcomp sigma delta) r').
    destruct (decide nil (csubst (dcomp sigma delta) a)) eqn:Ha.
    + (* the tube at the target *)
      exists (cout (ceval t (cenv_shift sigma rho) (Ds sigma))); split.
      * refine (cper_trans _ _ _ _ _ _ Gs _ HL).
        exact (sum_out_move _ _ _ (cper_sym _ _ _ _ _ Gs (KT sigma (proj1 (decide_csat _ _) Ha)))).
      * left; set (E := cenv_shift dshift (cenv_shift sigma rho)).
        assert (GE : cereg E) by (apply cereg_shift, Gs).
        assert (Q : comp_eq (comp_shift (dscons y dvar) (ceval t E (dup (dcomp sigma delta))))
                      (ceval t (cenv_shift sigma rho) (Ds sigma))).
        { apply (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ GE)), comp_eq_eval.
          - exact (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ Gs)
              (ceenv_shift_seq _ _ _ Gs (dshift_seq y dvar))).
          - exact (seq_sim_cons y _ _ _ (dcomp_id_l _)). }
        apply (rcof_out (fun m => ceval L rho delta m sigma)
          (fun m => ceval t (cenv_shift sigma rho) (Ds sigma) m dvar)).
        refine (rcof_trans _ _ _ (rcof_com_sum_tube A B r r' a t b rho delta sigma G Hr Ha) _).
        refine (rcof_trans _
          (fun m => ceval t E (dup (dcomp sigma delta)) m (dcomp dvar (dscons y dvar))) _ _ _).
        -- pose proof (creg_eval t E (dup (dcomp sigma delta)) GE) as (_ & Rt).
           split; intros m; exists m;
             [exact (proj1 (rrel_req _ _ (Rt m _ _ (seq_sym _ _ (dcomp_id_l _)))))
             | exact (proj1 (rrel_req _ _ (Rt m _ _ (dcomp_id_l _))))].
        -- apply rcof_req; intros m; exact (Q m dvar).
    + (* the injection of the composition at the part *)
      exists (Cs sigma); split; [exact HL | left].
      assert (Hw' : cpart bp (comp_shift sigma (ceval b rho delta)))
        by (destruct (Sb sigma) as (Sl & Sr & _); destruct bp; [apply Sl, Hw | apply Sr, Hw]).
      assert (HT : forall C, In C (stuck_clauses (csubst (dcomp sigma delta) a)) -> clause_ok C = true ->
        exists m, is_rpart bp (ceval t (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta)) m
                                 (dcomp dvar (face_mgu C))) = true)
        by (intros C HC Ok; exact (tube_clause_rpart bp t rho delta sigma C G
              (Hf _ _ (face_stage_sat a delta sigma C HC Ok)))).
      pose proof (rcof_out _ _ (rcof_com_sum_part A B r r' a t b rho delta sigma G bp Hr Ha Hw' HT)) as H.
      refine (rcof_trans _ _ _ H _); apply rcof_req; intros m.
      assert (E : comp_eq (ceval (T (dcomp sigma delta)) (ccons (cout (comp_shift sigma (ceval b rho delta)))
           (ccons (cvtube (cout (ceval t (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta)))))
              (cenv_shift sigma rho))) dvar) (Cs sigma)).
      { apply comp_eq_eval; [| apply seq_refl].
        apply ceenv_ccons; [apply comp_eq_out, comp_eq_shift_eval, G | apply ceenv_refl]. }
      pose proof (E m dvar) as Em; destruct bp; exact Em.
Qed.

(** So the payload of the composition is related to the composition at
    the part. *)
Theorem cper_sum_out : cper Y rho D1 (cout (ceval L rho delta)) C0.
Proof.
  pose proof K0 as (l0 & R & D & _).
  exact (cper_glue l0 Y rho D1 _ _ G (ex_intro _ R D) (creg_out _ (creg_eval _ _ _ G)) K0
    (sum_out_stage l0)).
Qed.

End Out.
