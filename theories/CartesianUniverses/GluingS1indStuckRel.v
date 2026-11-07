(** Under a glued substitution extended by a scrutinee that reads a stuck composition, the
    evaluation of [s1ind_comt] (NbeHcomS1ind.v) that the [s1ind] of the variable reads is
    related to that [s1ind] at the motive there ([s1stuck_rel]): GluingS1indStuckIh.v's
    relation [HP]. It is NbeS1indSideTerm.v's [s1ind_side_term] at the context extended by
    the circle, under the identity substitution and the extended environment, at the motive
    and branches weakened, which GluingS1indBase.v's [s1base_typed] types and the model's
    fundamental lemma reads; its evaluation of [s1ind_comt] reads the scrutinee through its
    variable, cofinal with the scrutinee ([ccof_var]), and the weakened motive and branches
    under the extended environment, similar to [HP]'s past the four entries of [cs1env]
    ([csim_eval]). Part (n4d7b3d3b3) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here; no upstream source.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export NbeS1indSideTerm GluingS1indBase.
From Loquat.CartesianUniverses Require Import NbeCofS1 NbeSimClo CircleTyping SubstOrder.

Section Rel.

Variables (phi : list cof) (Gamma : list ty) (C : ty) (b0 l0 : tm) (tau : nat -> tm) (delta : stage)
  (Delta : list ty) (u : tm) (X : comp) (rho : cenv) (r r' : dim) (a : cof).
Hypotheses (HC : wf_ty phi (TS1 :: Gamma) C) (Tb : has_ty phi Gamma b0 (ty_subst1 tbase C))
  (Tl : has_ty (cshift_ctx phi) (dshift_ctx Gamma) l0 (ty_subst1 (tloop (dvar 0)) (ty_dshift C)))
  (Tl0 : tm_eq phi Gamma (tm_dsubst1 d0 l0) b0 (ty_subst1 tbase C))
  (Tl1 : tm_eq phi Gamma (tm_dsubst1 d1 l0) b0 (ty_subst1 tbase C))
  (Hx : genv phi (TS1 :: Gamma) Delta (scons u tau) (ccons X rho) delta) (Hc : chcom X r r' a).

Local Notation d := (dcomp dvar delta).
Local Notation wb := (comp_shift dvar (ceval b0 rho delta)).
Local Notation wl := (comp_shift dvar (ceval (plam l0) rho delta)).
Local Notation env := (cs1env X wb wl (cenv_shift dvar rho)).
Local Notation Bv := (s1ind (ty_ren (up_ren S) C) (tm_ren S b0) (tm_ren S l0) (var 0)).

Theorem s1stuck_rel : cper C (ccons X rho) delta (ceval (s1ind_comt (ty_dsubst d C) r r' a) env dvar)
  (ceval Bv (ccons X rho) delta).
Proof.
  pose proof (proj1 Hx) as Hs.
  pose proof (proj1 (proj2 (proj2 (proj2 Hx)))) as GX.
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 Hx))))) as EX.
  assert (G : cereg rho) by (intros k; exact (GX (S k))).
  pose proof (GX 0) as RX.
  (* The weakened rule, read in the model. *)
  destruct (s1ind_inv _ _ _ _ _ _ _ (s1base_typed _ _ _ _ _ HC Tb Tl Tl0 Tl1)) as (HC1 & Tb1 & Tl' & E0 & E1 & Tx).
  pose proof (s1ind_loop_path _ _ _ _ _ HC1 Tl' E0 E1) as Tp.
  pose proof (proj1 (proj1 (proj2 cfundamental) _ _ _ HC1)) as K1.
  (* The scrutinee read through its variable. *)
  set (Y := comp_shift dvar (ceval (var 0) (ccons X rho) delta)).
  assert (RY : creg Y) by apply creg_shift, creg_eval, GX.
  assert (QY : ccof Y X) by exact (ccof_trans _ _ _ (ccof_shift dvar _ _ (ccof_var 0 _ delta GX))
    (ccof_comp_eq _ _ (comp_eq_shift_dvar _ RX))).
  assert (HY : chcom Y r r' a).
  { apply (chcom_cle X Y _ _ _ (cmono_c0mono _ (proj1 RY))); [| exact Hc].
    intros m; destruct (proj2 QY m) as (m' & V); exists m'; exact (V dvar). }
  pose proof (s1ind_side_term phi (TS1 :: Gamma) (ty_ren (up_ren S) C) (tm_ren S b0) (tm_ren S l0) (var 0)
    (ckv_csv _ _ _ _ K1) (ckanv_of_ckv _ _ _ _ K1) (csem_tm_eq_of _ _ _ _ _ (Typing.E_refl _ _ _ _ Tb1))
    (csem_tm_eq_of _ _ _ _ _ (Typing.E_refl _ _ _ _ Tp)) (csem_tm_eq_of _ _ _ _ _ (Typing.E_refl _ _ _ _ Tx))
    delta var (ccons X rho) dvar r r' a Hs GX EX HY) as P.
  assert (EC : ty_subst1 (var 0) (ty_ren (up_ren S) C) = C)
    by (unfold ty_subst1; rewrite ty_subst_ren, (ty_subst_ext _ _ var), ty_subst_id by (intros [| n]; reflexivity);
        reflexivity).
  rewrite ty_subst_id, EC, ty_subst_up_var, !tm_subst_id in P.
  (* Moved to the environment and the stage themselves. *)
  pose proof (creg_eval Bv _ delta GX) as RB.
  pose proof (creg_shift dvar _ (creg_eval b0 _ delta G)) as Rb.
  pose proof (creg_shift dvar _ (creg_eval (plam l0) _ delta G)) as Rl.
  pose proof (creg_shift dvar _ (creg_eval (tm_ren S b0) _ delta GX)) as Rb1.
  pose proof (creg_shift dvar _ (creg_eval (plam (tm_ren S l0)) _ delta GX)) as Rl1.
  pose proof (cereg_shift dvar _ GX) as GR1.
  pose proof (cereg_shift dvar _ G) as GR.
  destruct (cper_reg _ _ _ _ _ P) as (_ & RW).
  apply (cper_move _ _ _ (ccons X rho) delta _ _ (ceval Bv (ccons X rho) delta) _ GR1 GX (ceenv_shift_dvar _ GX)
    (dcomp_id_l _) (comp_eq_shift_dvar _ RB) (comp_eq_refl _) RB RW) in P.
  apply (cper_sym _ _ _ _ _ GX) in P.
  (* The evaluation moved to the scrutinee itself, then past the four entries. *)
  apply (cper_l_ccof _ _ _ _ _ _ GX (creg_eval _ _ _ (cereg_cs1env _ _ _ _ RX Rb1 Rl1 GR1))
    (ccof_cs1env_y _ _ _ _ _ _ RY RX Rb1 Rl1 GR1 QY)) in P.
  assert (Wk : forall t,
    csim (comp_shift dvar (ceval (tm_ren S t) (ccons X rho) delta)) (comp_shift dvar (ceval t rho delta))).
  { intros t; apply csim_shift, csim_eval; intros m; exists S, dvar; rewrite tm_dsubst_id.
    split; [reflexivity | split; [intros n; reflexivity | intros k; apply vsim_refl]]. }
  refine (cper_csim_r _ _ _ _ _ _ _ GX (creg_eval _ _ _ (cereg_cs1env _ _ _ _ RX Rb Rl GR)) RB _ (csim_refl _) P).
  apply csim_eval; intros m; exists (up_ren (up_ren (up_ren (up_ren S)))), dvar; rewrite tm_dsubst_id.
  split; [| split; [apply dcomp_id_l |]].
  - unfold s1ind_comt; rewrite tm_ren_s1ind_com; cbn [tm_ren]; f_equal.
    rewrite ty_dsubst_ren, !ty_ren_comp; apply ty_ren_ext; intros [| k]; reflexivity.
  - intros [| [| [| [| k]]]]; [apply vsim_refl | apply vsim_refl | exact (Wk b0 m) | exact (Wk (plam l0) m)
      | apply vsim_refl].
Qed.

End Rel.
