(** The stuck composition at a sum in the relation of C5's gluing family
    (Gluing.v). Off a trivial direction and off its cofibration, where
    the base and the tube at every consistent clause do not read
    injections into one part, a composition at [TSum A B] is glued as the
    reflection of the neutral composition of the readbacks of the parts
    at the line, of its tube at the clauses of its cofibration and of its
    base ([gcom_sum_ne]): NbeComSumNe.v's [rcof_com_sum_reflect] gives the
    reading, reification its normal forms, and [no_com_sum], at the sum
    of the types whose normal forms the parts read, the neutral. A part
    of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingKanEl.v ([gcom_el_ne], the
    stuck composition at a decoding of a neutral code).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Export GluingKanOff.
From Loquat.CartesianTarget Require Import KanTyping GluingReflect NbeComSumNe NbeRbSum NfOfInv NfOfLift
  GluingKanTieValid.
Import ListNotations.

(** * A stuck composition at a sum *)

Section SumNe.
Variables (l : nat) (A B : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T Bm : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TSum A B) rho delta Delta A' r r' a t b T Bm).

Local Notation D' := (dscons (dsubst delta r') delta).
Local Notation c := (ceval (com (TSum A B) r r' a T Bm) rho delta).
Local Notation E0 := (cenv_shift dshift (cenv_shift dvar rho)).
Local Notation d := (dcomp dvar delta).

(** Off the direction and the cofibration, where the base and the tube at
    every consistent clause do not read injections into one part, the
    reflection of the neutral composition. *)
Theorem gcom_sum_ne : dsubst delta r <> dsubst delta r' -> ~ Semantics.sat delta a ->
  (forall bp, cpart bp (comp_shift dvar (ceval Bm rho delta)) ->
     ~ (forall C, In C (stuck_clauses (csubst d a)) -> clause_ok C = true ->
          exists m, is_rpart bp (ceval T E0 (dup d) m (dcomp dvar (face_mgu C))) = true)) ->
  gl_one l (TSum A B) rho D' Delta (ty_dsubst1 (dsubst delta r') A')
    (com A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b) c.
Proof.
  intros Er Sa Hp.
  assert (Q : seq d delta) by exact (dcomp_id_l delta).
  assert (GE : cereg E0) by (apply cereg_shift, cereg_shift, G).
  pose proof (cereg_shift dvar _ G) as Gs.
  assert (Er0 : dsubst d r = dsubst delta r) by (apply dsubst_seq, Q).
  assert (Er1 : dsubst d r' = dsubst delta r') by (apply dsubst_seq, Q).
  assert (Ea0 : csubst d a = csubst delta a) by (apply csubst_ext, Q).
  assert (Hr : dim_eqb (dsubst d r) (dsubst d r') = false).
  { rewrite Er0, Er1; destruct (dim_eqb _ _) eqn:E; [| reflexivity].
    apply dim_eqb_spec in E; contradiction. }
  assert (Ea : decide [] (csubst delta a) = false).
  { destruct (decide _ _) eqn:E; [| reflexivity].
    exfalso; apply Sa, (proj1 (NbeStageCases.decide_csat _ _) E). }
  assert (Ha : decide [] (csubst d a) = false) by (rewrite Ea0; exact Ea).
  pose proof (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as PM.
  destruct (rcof_com_sum_reflect A B r r' a T Bm rho delta dvar G l A B rho r r' a T Bm G PM Hr Ha Hp)
    as (xb & f & Ts & TA & TB & Hb & Hf & HA & HB & Hs & Hrc).
  rewrite Er1 in Hrc; rewrite Er0, Ea0 in Hrc.
  rewrite Ea0 in Hf, Hs; rewrite Er0 in Hb.
  (* The base. *)
  assert (Nb : nf_of Delta (ty_dsubst1 (dsubst delta r) A') b xb).
  { assert (Qb : seq (dscons (dsubst delta r) delta) (dscons (dsubst delta r) d))
      by (intros [| i]; [reflexivity | symmetry; exact (Q i)]).
    pose proof (creg_eval Bm _ delta G) as RB.
    pose proof (comp_eq_sym _ _ (comp_eq_shift_dvar _ RB)) as Eb.
    pose proof (creg_shift dvar _ RB) as Rb.
    pose proof (ceenv_sym _ _ (ceenv_shift_dvar _ G)) as Erho.
    refine (gl_reify _ _ _ _ _ _ _ _ _ Gs (gl_ext _ _ _ _ _ _ _ _ _ _ _ G Gs Erho Qb Rb Eb (gp_base _ _ _ _ _ _ _ _ _ _ _ _ _ H))
      (gtie_ext _ _ _ _ _ Rb Eb (gp_base_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H)) _ Hb).
    exact (cper_move _ _ _ _ _ _ _ _ _ G Gs Erho Qb Eb Eb Rb Rb (proj1 (proj2 (proj2 (proj2 (proj2 PM)))))). }
  (* The tube at the faces. *)
  assert (Nf : forall C n, In C (stuck_clauses (csubst delta a)) -> clause_ok C = true ->
    Some (f C) = Some n ->
    nf_of (dctx (face_mgu C) (dshift_ctx Delta)) (ty_dsubst (face_mgu C) A')
      (tm_dsubst (face_mgu C) t) n).
  { intros C n HC Hok En; injection En as <-.
    pose proof (decide_face_shift _ C HC Hok) as Dk; rewrite <- Ea0 in Dk.
    pose proof (proj1 (NbeStageCases.decide_csat _ _) Dk) as Sk.
    destruct (gcom_line l (TSum A B) rho delta Delta A' r r' a t b T Bm G H _ Sk) as (_ & Tie & Per).
    exact (gl_reify _ _ _ _ _ _ _ _ _ (cereg_shift _ _ GE)
      (gcom_line_gl l (TSum A B) rho delta Delta A' r r' a t b T Bm G H _ Sk) Tie Per (Hf C HC Hok)). }
  pose proof (rsys_nfsys _ _ _ _ _ _ Nf Hs) as Nsys.
  (* The line, and the parts whose normal forms it reads. *)
  assert (Nl : nfty_of (dshift_ctx Delta) A' (TSum TA TB)).
  { destruct (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H dshift (dvar 0)) as (P0 & E00 & D0 & Hp0).
    rewrite ty_dsubst_dscons_shift in Hp0.
    pose proof (glu_tyof _ _ _ _ _ _ _ D0 (cereg_shift _ _ G) _ _ Hp0) as Ty.
    assert (Eq : seq (dscons (dvar 0) (dcomp dshift delta)) (dup d)).
    { intros [| i]; [reflexivity |]; unfold dcomp, dup; cbn [dscons]; unfold dshift_dim.
      rewrite dsubst_id; reflexivity. }
    assert (Ee : ceenv (cenv_shift dshift rho) E0)
      by exact (ceenv_shift dshift _ _ (ceenv_sym _ _ (ceenv_shift_dvar _ G))).
    destruct (tyof_ext _ _ _ _ _ _ _ Ee Eq Ty) as (N & Rd & Hn & _).
    rewrite (crbty_unique _ _ _ _ _ GE Rd (crbty_sum_of _ _ _ _ _ _ (cereg_mono _ GE) HA HB)) in Hn; exact Hn. }
  destruct (nfty_of_inv _ _ _ Nl) as (C0 & (A1 & B1 & -> & NA & NB) & EA).
  (* The neutral, at the sum of the parts, then at the line. *)
  pose proof (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HK.
  pose proof (kan_ok_conv _ _ _ _ _ _ _ _ HK (TE_sym _ _ _ _ EA)) as HK1.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK1) as Hc1.
  assert (Nsys1 : nfsys_of (dshift_ctx Delta) (TSum A1 B1) t (CartesianInterval_Conj.Normal.nf (cshift (ccanon (csubst delta a)))) Ts).
  { refine (nfsys_of_conv _ _ _ _ _ _ _ Nsys); intros C _ _.
    exact (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ (TE_sym _ _ _ _ EA) (face_mgu C)). }
  assert (Nb1 : nf_of Delta (ty_dsubst1 (dsubst delta r) (TSum A1 B1)) b xb).
  { exact (nf_conv _ _ _ _ _ _ Nb (Typing.E_refl _ _ _ _ (nf_of_typed _ _ _ _ Nb))
      (ty_eq_dsubst1 [] Delta _ _ _ (TE_sym _ _ _ _ EA))). }
  assert (Ne : ne_of Delta (com A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b)
      (com (TSum TA TB) (dsubst delta r) (dsubst delta r') (ccanon (csubst delta a)) Ts xb)
      (ty_dsubst1 (dsubst delta r') A')).
  { destruct (ccanon_entails _ Ea) as (C1 & C2).
    refine (no_conv _ _ _ _ _ _ (no_com_sum _ _ _ _ _ _ _ _ _ _ _ _ _ Hc1 NA NB C1 C2 Nsys1 Nb1)
      (kan_ok_com_eq _ _ _ _ _ _ _ _ HK1 EA) _).
    exact (ty_eq_dsubst1 [] Delta _ _ _ EA). }
  (* The reflection. *)
  destruct (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H dvar (dsubst delta r')) as (P & E & D & Hp1).
  rewrite dctx_id in Hp1.
  assert (Qd : seq (dscons (dsubst delta r') d) D') by (intros [| i]; [reflexivity | exact (Q i)]).
  pose proof (ceenv_shift_dvar _ G) as Erho.
  pose proof (creg_eval (com (TSum A B) r r' a T Bm) _ delta G) as Rc.
  pose proof (cper_move _ _ _ _ _ _ _ _ _ G Gs (ceenv_sym _ _ Erho) (seq_sym _ _ Qd) (comp_eq_refl _) (comp_eq_refl _) Rc Rc
    (gcom_self _ _ _ _ _ _ _ _ _ _ _ _ _ G H)) as Per.
  pose proof (rcof_trans _ _ _ Hrc (rcof_sym _ _ (rcof_reflect_sum _ _ _ _ _ (cereg_mono _ Gs)))) as Hrc'.
  pose proof (glu_reflect _ _ _ _ _ _ _ _ _ _ _ D Gs Hp1 Ne Per Hrc') as Hg.
  exists P, E; split; [exact (glu_ext _ _ _ _ _ _ _ _ Gs G Erho Qd D) | exact Hg].
Qed.
End SumNe.
