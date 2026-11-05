(** [com_u]'s equivalence along a trivial direction where its
    cofibration holds, in C4's completeness model (C4's Norm, part
    (n3d8h2c2d3a), docs/plans/c4-norm.md): under NbeKanUHyps.v's
    bundle, where the cofibration [α] of a composition in a universe
    holds and [r = r'], the pair of [coe_fun t r' r] and
    [coe_is_equiv t r r'] is related to the identity equivalence
    [id_equiv (TEl b)] of the base at the type of equivalences from the
    part [P] to the base ([cper_coe_equiv_id]). Its function is related
    to [id_fun] ([cper_coe_fun_id]), since along a trivial direction
    the split's function, applied, is related to its argument
    (NbeKanUFun.v's [cper_com_u_fun_id], moved by the bundle,
    [cuhyps_fun_id]); its proof to [id_is_equiv (TEl b)] at the family
    at every function related to [coe_fun t r' r]
    ([cper_coe_is_equiv_id]), by the clause at a trivial direction of
    the Kan predicate along the line of [is_equiv] types
    (NbeKanCoeIsEquiv.v's [cper_coe_is_equiv_line_refl]), which relates
    it to the other side's identity equivalence, as NbeSemIdEquiv.v's
    [cper_id_is_equiv] relates [id_is_equiv (TEl b)]. Along a trivial
    direction [com_u]'s split equivalence reads this pair at the later
    stages where [α] holds, so NbeSplit.v's [cper_split] asks it.

    Source: Written here, following NbeKanCoeEquivPair.v's
    [cper_coe_equiv_pair]. C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanCoeEquivPair,
    CartesianInterval.InstanceLaws, CartesianUniverses.NbeSemIdEquiv,
    CartesianUniverses.NbeSplit, CartesianUniverses.NbeKanExt,
    CartesianUniverses.NbeIsEquivEq, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeKanCoeEquivPair.
From Loquat.CartesianUniverses Require Import NbeSemIdEquiv NbeSplit NbeKanExt NbeIsEquivEq.
Import ListNotations.

(** * The function *)

(** Along a trivial direction, the bundle gives the split's function,
    applied to an argument related at the part, related to the
    argument at the base's decoding. *)
Lemma cuhyps_fun_id j r r1 r' r1' a a' t t' b b' rho rho' delta x x' : cereg rho -> cereg rho' ->
  cuhyps j r r1 r' r1' a a' t t' b b' rho rho' delta -> dsubst delta r = dsubst delta r' ->
  cper (TEl (tsplit a (tm_dsubst1 r' t) (ceq r r') b)) rho delta x x' ->
  cper (TEl b) rho delta
    (capp (cfst (ceval (tsplit a (pair (coe_fun t r' r) (coe_is_equiv t r r')) (ceq r r') (id_equiv (TEl b)))
                   rho delta)) x) x'.
Proof.
  intros G G' (Er & Er' & Ea & Hb & Ht & Htb & K) Ed Hx.
  refine (proj1 (cper_com_u_fun_id j r r1 r' r1' a a' t t' b b' rho rho' delta G G' Er Er' Ea Hb Ht Htb _
                   x x' Ed Hx)).
  intros sigma y y' Ry Ry' Hs.
  assert (GK : forall rho0 y0, cereg rho0 -> creg y0 -> cereg (ccons y0 (cenv_shift sigma rho0)))
    by (intros rho0 y0 G0 R0; exact (cereg_ccons _ _ R0 (cereg_shift _ _ G0))).
  assert (GK1 : forall rho0 y0, cereg rho0 -> creg y0 ->
                  cereg (ccons y0 (cenv_ren (fun n => n) (cenv_shift sigma rho0))))
    by (intros rho0 y0 G0 R0; exact (cereg_ccons _ _ R0 (cereg_ren _ _ (cereg_shift _ _ G0)))).
  refine (ckan_at_ext _ _ _ _ _ _ _ _ _ (GK1 _ _ G Ry) (GK1 _ _ G' Ry') (GK _ _ G Ry) (GK _ _ G' Ry')
            (ceenv_ccons _ _ _ _ (comp_eq_refl _) (ceenv_ren_id _))
            (ceenv_ccons _ _ _ _ (comp_eq_refl _) (ceenv_ren_id _)) (seq_refl _) _).
  exact (K _ _ _ _ Ry Ry' Hs).
Qed.

Section Refl.

Variables (j : nat) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho').
Hypothesis H : cuhyps j r r1 r' r1' a a' t t' b b' rho rho' delta.
Hypothesis Ha : Semantics.sat delta a.
Hypothesis Ed : dsubst delta r = dsubst delta r'.

Local Notation P := (tsplit a (tm_dsubst1 r' t) (ceq r r') b).
Local Notation P' := (tsplit a' (tm_dsubst1 r1' t') (ceq r1 r1') b').

(** Along a trivial direction, the part is related to the other side's
    base, and so to the base, at [TU j]. *)
Lemma cper_univ_part_base' : cper (TU j) rho delta (ceval P rho delta) (ceval b' rho' delta).
Proof.
  destruct H as (_ & _ & _ & Hb & _ & Htb & _).
  pose proof (cper_com_u_refl j r r' a t b b' rho rho' delta G G' Hb Htb Ed) as H1.
  apply (cper_univ_move _ _ _ rho delta) in H1.
  exact (cper_ccof _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G')
           (ccof_com_u_part j r r' a t b rho delta G (or_intror Ed)) (ccof_refl _) H1).
Qed.

Lemma cper_univ_part_base : cper (TU j) rho delta (ceval P rho delta) (ceval b rho delta).
Proof.
  exact (cper_trans _ _ _ _ _ _ G cper_univ_part_base'
           (cper_sym _ _ _ _ _ G (cper_univ_bases _ _ _ _ _ _ _ _ _ _ _ _ _ _ H))).
Qed.

(** The coercion's function is related to the identity at the type of
    functions from the part to the base. *)
Theorem cper_coe_fun_id :
  cper (TPi (TEl P) (ty_ren S (TEl b))) rho delta (ceval (coe_fun t r' r) rho delta) (ceval id_fun rho delta).
Proof.
  pose proof (cper_refl _ _ _ _ _ G (cper_univ_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H Ha)) as UP.
  pose proof (cper_refl _ _ _ _ _ G (cper_univ_bases _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as UB.
  destruct (cteq_fun_reached _ _ _ _ _ _ _ _ G G (kreach_cteq_el _ _ _ _ _ _ G G UP)
              (kreach_cteq_el _ _ _ _ _ _ G G UB)) as (R & D).
  apply (proj2 (cper_pi_iff _ _ _ _ _ _ _ _ G D)).
  split; [apply creg_eval, G | split; [apply creg_eval, G |]].
  intros xi sigma x x' Hx.
  assert (GE : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G).
  assert (GE' : cereg (cenv_ren xi (cenv_shift sigma rho'))) by (apply cereg_ren, cereg_shift, G').
  destruct (cper_reg _ _ _ _ _ Hx) as (Rx & Rx').
  pose proof (cereg_ccons _ _ Rx GE) as Gc.
  pose proof (sat_later sigma _ _ Ha) as Hs.
  assert (Eds : dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r') by (rewrite !dsubst_dcomp, Ed; reflexivity).
  pose proof (cuhyps_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' xi sigma H) as Hm.
  pose proof (cuhyps_fun_id _ _ _ _ _ _ _ _ _ _ _ _ _ _ x x' GE GE' Hm Eds Hx) as C.
  unfold id_fun; apply (cper_r_app_lam _ _ _ _ _ _ _ _ _ _ Gc G Rx').
  apply (cper_r_ccof _ _ _ _ x'); [exact Gc | apply creg_eval, cereg_ccons; [exact Rx' | exact GE] |
    apply ccof_sym, ccof_var, cereg_ccons; [exact Rx' | exact GE] |].
  apply (proj2 (cper_ty_ren _ _ _ _ _ _ Gc)).
  refine (cper_l_ccof _ _ _ _ _ _ GE (creg_app _ _ (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G))) Rx) _ C).
  apply ccof_app; [apply creg_fst, creg_eval; exact GE | apply creg_ren, creg_shift, creg_eval; exact G
    | exact Rx | exact Rx | | apply ccof_refl].
  exact (ccof_trans _ _ _ (ccof_fst_split _ _ _ _ _ _ _ GE Hs)
           (ccof_comp_eq _ _ (comp_eq_sym _ _ (comp_eq_eval_kripke _ _ _ _ _ G)))).
Qed.

(** The coercion of the identity equivalence is related to the
    identity equivalence of the base at the family of the type of
    equivalences, at every function related to [coe_fun t r' r]. *)
Theorem cper_coe_is_equiv_id f0 :
  cper (TPi (TEl P) (ty_ren S (TEl b))) rho delta f0 (ceval (coe_fun t r' r) rho delta) ->
  cper (is_equiv (ty_ren S (TEl P)) (ty_ren S (TEl b)) (var 0)) (ccons f0 rho) delta
    (ceval (coe_is_equiv t r r') rho delta) (ceval (id_is_equiv (TEl b)) rho delta).
Proof.
  intros Hf0; destruct (cper_reg _ _ _ _ _ Hf0) as (Rf & _).
  pose proof (cereg_ccons _ _ Rf G) as Gc.
  destruct H as (Er & Er' & Ea & Hb & Ht & Htb & K).
  (* the coercion related to the other side's identity equivalence *)
  assert (S1 : cper (is_equiv (TEl (tm_dsubst1 r' t)) (TEl (tm_dsubst1 r t)) (coe_fun t r' r)) rho delta
                 (ceval (coe_is_equiv t r r') rho delta) (ceval (id_is_equiv (TEl (tm_dsubst1 r1' t'))) rho' delta)).
  { rewrite <- is_equiv_line_at.
    apply (proj2 (cper_ty_dsubst_seq _ (dscons r dvar) rho delta (dscons (dsubst delta r) delta) _ _ G
      ltac:(intros [| n]; reflexivity))).
    exact (cper_coe_is_equiv_line_refl j r r1 r' r1' a t t' rho rho' delta G G' Er Er' Ht Ha (eq_sym Ed)). }
  pose proof (cper_is_equiv_fam j r r' r1' a t t' b rho rho' delta G G' Er' Ht Htb Ha f0 _ _ Hf0 S1) as S1'.
  (* the base's identity equivalence related to the same *)
  assert (Hbt : cper (TU j) rho delta (ceval b rho delta) (ceval (tm_dsubst1 r1' t') rho' delta)).
  { pose proof (cper_univ_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H Ha) as UP.
    refine (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G')
      (ccof_split_l _ _ _ _ _ _ G' (sat_entails_nil _ _ (cuhyps_sat_r _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Ha))) _).
    exact (cper_trans _ _ _ _ _ _ G (cper_sym _ _ _ _ _ G cper_univ_part_base) UP). }
  pose proof (cper_id_is_equiv j b (tm_dsubst1 r1' t') rho rho' delta G G' Hbt) as S2.
  (* moved to the family *)
  pose proof (cper_univ_part_base) as PB.
  assert (UB : cper (TU j) rho delta (ceval b rho delta) (ceval b rho delta))
    by exact (cper_refl _ _ _ _ _ G (cper_sym _ _ _ _ _ G PB)).
  pose proof (cper_r_sim _ _ _ _ _ _ G (creg_eval _ _ _ Gc) (csim_ren_cons P f0 rho delta)
                (cper_sym _ _ _ _ _ G PB)) as U1.
  pose proof (cper_r_sim _ _ _ _ _ _ G (creg_eval _ _ _ Gc) (csim_ren_cons b f0 rho delta) UB) as U2.
  assert (Hf : cper (TPi (TEl b) (ty_ren S (TEl b))) rho delta (ceval id_fun rho delta) (ceval (var 0) (ccons f0 rho) delta)).
  { apply (cper_r_ccof _ _ _ _ f0); [exact G | exact (creg_eval _ _ _ Gc) | exact (ccof_sym _ _ (ccof_var 0 _ _ Gc)) |].
    pose proof (cteq_fun_reached j (TEl P) (TEl b) (TEl b) (TEl b) rho rho delta G G
      (kreach_cteq_el _ _ _ _ _ _ G G PB) (kreach_cteq_el _ _ _ _ _ _ G G UB)) as T.
    apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G G T)).
    exact (cper_sym _ _ _ _ _ G (cper_trans _ _ _ _ _ _ G Hf0 cper_coe_fun_id)). }
  pose proof (cteq_is_equiv j (TEl b) (TEl b) id_fun (TEl (tm_ren S P)) (TEl (tm_ren S b)) (var 0)
    rho (ccons f0 rho) delta G Gc (kreach_cteq_el _ _ _ _ _ _ G Gc U1) (kreach_cteq_el _ _ _ _ _ _ G Gc U2) Hf) as T.
  pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G Gc T) S2) as S2'.
  exact (cper_trans _ _ _ _ _ _ Gc S1' (cper_sym _ _ _ _ _ Gc S2')).
Qed.

(** So the pair of the coercion's function and proof is related to the
    identity equivalence of the base at the type of equivalences from
    the part to the base. *)
Theorem cper_coe_equiv_id :
  cper (equiv (TEl P) (TEl b)) rho delta (ceval (pair (coe_fun t r' r) (coe_is_equiv t r r')) rho delta)
    (ceval (id_equiv (TEl b)) rho delta).
Proof.
  set (c := ceval (pair (coe_fun t r' r) (coe_is_equiv t r r')) rho delta).
  set (c' := ceval (id_equiv (TEl b)) rho delta).
  assert (Rc : creg c) by apply creg_eval, G.
  assert (Rc' : creg c') by apply creg_eval, G.
  pose proof (cper_coe_equiv_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H Ha) as Pc.
  (* the identity equivalence related to itself at the type *)
  assert (Pi : cper (equiv (TEl P) (TEl b)) rho delta c' c').
  { pose proof (cper_univ_part_base) as PB.
    pose proof (cteq_equiv_el j b P b b rho rho delta G G (cper_sym _ _ _ _ _ G PB)
      (cper_refl _ _ _ _ _ G (cper_sym _ _ _ _ _ G PB))) as T.
    apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G G T)).
    exact (cper_id_equiv j b b rho rho delta G G (cper_refl _ _ _ _ _ G (cper_sym _ _ _ _ _ G PB))). }
  destruct (cteq_equiv_parts_bases _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H Ha) as (R0 & D0).
  pose proof (cper_sym _ _ _ _ _ G Pc) as Pc'.
  unfold equiv in *; apply (cper_sigma_intro j); [exact G | exact (tself_l _ _ _ _ _ _ _ _ G G' D0) | exact Rc
    | exact Rc' | exact (csig_ne_r _ _ _ _ _ _ G Pc') | exact (csig_ne_r _ _ _ _ _ _ G Pi)
    | exact (csig_snd_r _ _ _ _ _ _ G Pc') | exact (csig_snd_r _ _ _ _ _ _ G Pi) | |].
  - exact (cper_ccof _ _ _ _ _ _ _ G (creg_fst _ Rc) (creg_fst _ Rc')
             (ccof_sym _ _ (ccof_fst_pair _ _ _ _ G)) (ccof_sym _ _ (ccof_fst_pair _ _ _ _ G)) cper_coe_fun_id).
  - assert (Hf : cper (TPi (TEl P) (ty_ren S (TEl b))) rho delta (cfst c) (ceval (coe_fun t r' r) rho delta))
      by exact (cper_ccof _ _ _ _ _ _ _ G (creg_fst _ Rc) (creg_eval _ _ _ G)
                  (ccof_sym _ _ (ccof_fst_pair _ _ _ _ G)) (ccof_refl _)
                  (cper_refl _ _ _ _ _ G (cper_coe_fun_pi _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H Ha))).
    exact (cper_ccof _ _ _ _ _ _ _ (cereg_ccons _ _ (creg_fst _ Rc) G) (creg_snd _ Rc) (creg_snd _ Rc')
             (ccof_sym _ _ (ccof_snd_pair _ _ _ _ G)) (ccof_sym _ _ (ccof_snd_pair _ _ _ _ G))
             (cper_coe_is_equiv_id _ Hf)).
Qed.

End Refl.
