(** The rule of C5's [sumrec] in the semantic judgments (GluingSemantic.v):
    [gsem_T_sumrec]. Under a glued substitution, the glued substitution
    extended by the scrutinee's glued computation has a head that reads
    an injection or a neutral (GluingSumrecHead.v's [gsum_head]); in
    either case the [sumrec] of the variable is glued at the motive at
    the extended environment (GluingSumrecInj.v's [sumrec_ih_inj],
    GluingSumrecNeVar.v's [sumrec_ih_ne]). That is related in the model
    to the evaluated [sumrec] at the scrutinee ([cper_sumrec_var0], by
    NbE's semantic judgment of the [sumrec] of the variable under the
    scrutinee's substitution), and GluingEquivFun.v's [glu_along] moves
    it to the instance's closure. Part (n5d5e3b4) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingNatrecRule.v
    ([gsem_T_natrec], [cper_natrec_var0]), whose header gives the
    sources. C4 has no sums.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import GluingSumrecInj GluingSumrecNeVar GluingSumrecHead
  GluingSumRules GluingWeaken Presupposition.

(** * The [sumrec] of the variable in the model *)

Lemma cper_sumrec_var0 phi Gamma A B C l r s Delta tau rho delta :
  wf_ty phi (TSum A B :: Gamma) C -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  has_ty phi (A :: Gamma) l (sumrec_inl_ty C) -> has_ty phi (B :: Gamma) r (sumrec_inr_ty C) ->
  has_ty phi Gamma s (TSum A B) -> genv phi Gamma Delta tau rho delta ->
  cper (ty_subst1 s C) rho delta
    (ceval (sumrec (ty_ren (up_ren S) C) (tm_ren (up_ren S) l) (tm_ren (up_ren S) r) (var 0))
       (ccons (ceval s rho delta) rho) delta)
    (ceval (sumrec C l r s) rho delta).
Proof.
  intros HC WA WB Tl Tr Ts Hg.
  pose proof Hg as (Hd & HG & _ & Gr & Er & _).
  pose proof (creg_eval s _ delta Gr) as RX.
  pose proof (cereg_ccons _ _ RX Gr) as GX.
  pose proof (csem_tm_eq_of _ _ _ _ _
    (Typing.E_refl _ _ _ _ (sumrec_var0_ty _ _ _ _ _ _ _ HC WA WB Tl Tr))) as HN.
  (* The scrutinee's substitution against the environment extended by its computation. *)
  assert (E1 : csub_per (TSum A B :: Gamma) delta (scons s var) rho var (ccons (ceval s rho delta) rho)).
  { split.
    - exact (csub_per_sym _ _ (csem_ctx_csctx _ _ _ (csem_ctx_of _ _ HG) Hd) _ _ _ _ GX Gr
        (csub_per_wk_l _ _ _ _ _ _ _ Gr Gr RX Er)).
    - cbn -[ceval].
      refine (cper_r_ccof _ _ _ _ _ _ Gr (creg_eval _ _ _ GX) (ccof_sym _ _ (ccof_var 0 _ delta GX)) _).
      cbn [stl scons]; rewrite !ty_subst_id.
      exact (genv_tm_cper _ _ _ _ _ _ _ _ Ts Hg). }
  pose proof (proj2 HN _ _ _ _ _ Hd Gr GX E1) as A0; rewrite tm_subst_id in A0.
  assert (Q : tm_subst (scons s var)
    (sumrec (ty_ren (up_ren S) C) (tm_ren (up_ren S) l) (tm_ren (up_ren S) r) (var 0)) = sumrec C l r s).
  { cbn [tm_subst]; f_equal.
    - rewrite ty_subst_ren; rewrite <- (ty_subst_id C) at 2; apply ty_subst_ext; intros [| n]; reflexivity.
    - rewrite tm_subst_ren; rewrite <- (tm_subst_id l) at 2; apply tm_subst_ext; intros [| n]; reflexivity.
    - rewrite tm_subst_ren; rewrite <- (tm_subst_id r) at 2; apply tm_subst_ext; intros [| n]; reflexivity. }
  rewrite Q in A0; exact (cper_sym _ _ _ _ _ Gr A0).
Qed.

(** * The rule *)

Theorem gsem_T_sumrec phi Gamma A B C l r s :
  wf_ty phi (TSum A B :: Gamma) C -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  has_ty phi (A :: Gamma) l (sumrec_inl_ty C) -> has_ty phi (B :: Gamma) r (sumrec_inr_ty C) ->
  has_ty phi Gamma s (TSum A B) ->
  gsem_ty phi (TSum A B :: Gamma) C -> gsem_ty phi Gamma A -> gsem_ty phi Gamma B ->
  gsem_tm phi (A :: Gamma) l (sumrec_inl_ty C) -> gsem_tm phi (B :: Gamma) r (sumrec_inr_ty C) ->
  gsem_tm phi Gamma s (TSum A B) ->
  gsem_tm phi Gamma (sumrec C l r s) (ty_subst1 s C).
Proof.
  intros HC WA WB Tl Tr Ts IC IA IB Il Ir Is.
  pose proof (W_sum _ _ _ _ WA WB) as WS.
  pose proof (gsem_W_sum _ _ _ _ WS IA IB) as ISum.
  destruct (gsem_ty_subst1 _ _ _ _ _ WS HC Ts ISum IC Is) as (L & HL).
  apply (gsem_tm_intro _ _ _ _ L); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & _ & Gr & _).
  destruct (gty_at _ _ _ _ _ _ Gr (HL _ _ _ _ Hg)) as (P' & E' & D' & _).
  exists P', E'; split; [exact D' |].
  pose proof (creg_eval s _ delta Gr) as RX.
  pose proof (cereg_ccons _ _ RX Gr) as GX.
  (* The glued substitution extended by the scrutinee's glued computation. *)
  destruct (gsem_tm_inst _ _ _ _ ISum Is _ _ _ _ Hg) as (lu & Gu).
  pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Ts Hg) as Px.
  pose proof (genv_cons _ _ _ _ _ _ _ _ _ _ Hg WS Px (genv_tm_tie _ _ _ _ _ _ _ _ Ts Hg) Gu) as Hg1.
  (* The [sumrec] glued at the motive there, by the cases of the head. *)
  pose proof IC as (lC & ICl).
  destruct (gty_at _ _ _ _ _ _ GX (ICl _ _ _ _ Hg1)) as (P & E & D & _).
  assert (R : E Delta
    (ty_subst1 (tm_subst tau (tm_dsubst delta s)) (ty_subst (up tau) (ty_dsubst delta C)))
    (sumrec (ty_subst (up tau) (ty_dsubst delta C)) (tm_subst (up tau) (tm_dsubst delta l))
      (tm_subst (up tau) (tm_dsubst delta r)) (tm_subst tau (tm_dsubst delta s)))
    (ceval (sumrec (ty_ren (up_ren S) C) (tm_ren (up_ren S) l) (tm_ren (up_ren S) r) (var 0))
      (ccons (ceval s rho delta) rho) delta)).
  { destruct (gsum_head _ _ _ _ _ _ _ _ _ _ IA IB Hg1) as [(bp & v & k & Hq & Eu & Gv) | (e & Ne & Hne)].
    - exact (sumrec_ih_inj _ _ _ _ _ _ _ HC WA WB Tl Tr IC Il Ir _ _ _ _ _ _ _ _ _ Hg1 Hq Eu Gv _ _ _ D).
    - exact (sumrec_ih_ne _ _ _ _ _ _ _ HC WA WB Tl Tr IA IB IC Il Ir _ _ _ _ _ _ _ Hg1 Ne Hne _ _ _ D). }
  (* Moved along the model to the instance's closure. *)
  destruct (genv_family_at _ _ _ _ _ _ _ _ _ HC Ts Hg) as (k & K).
  pose proof (cper_sumrec_var0 _ _ _ _ _ _ _ _ _ _ _ _ HC WA WB Tl Tr Ts Hg) as P2.
  rewrite ty_inst_subst1; cbn [tm_dsubst tm_subst].
  exact (glu_along _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ GX Gr K P2 D D' R).
Qed.

(** * Examples *)

(** The codiagonal of a glued term of [A + A], both branches the
    variable, is glued at [A]. *)
Example gsem_codiag phi Gamma A s : wf_ty phi Gamma A -> gsem_ty phi Gamma A ->
  has_ty phi Gamma s (TSum A A) -> gsem_tm phi Gamma s (TSum A A) ->
  gsem_tm phi Gamma (sumrec (ty_ren S A) (var 0) (var 0) s) A.
Proof.
  intros WA IA Ts Is.
  pose proof (has_ty_wf_ctx _ _ _ _ Ts) as HG.
  pose proof (W_sum _ _ _ _ WA WA) as WS.
  assert (HGA : wf_ctx phi (A :: Gamma)) by (constructor; [exact HG | exact WA]).
  assert (Q : sumrec_inl_ty (ty_ren S A) = ty_ren S A /\ sumrec_inr_ty (ty_ren S A) = ty_ren S A).
  { unfold sumrec_inl_ty, sumrec_inr_ty; rewrite !ty_subst_ren; split; cbn.
    all: rewrite <- (ty_subst_id (ty_ren S A)), ty_subst_ren; reflexivity. }
  destruct Q as (Ql & Qr).
  assert (HC : wf_ty phi (TSum A A :: Gamma) (ty_ren S A)).
  { apply (wf_ty_ren _ _ _ _ _ (ren_ok_shift _ (TSum A A))); [constructor; [exact HG | exact WS] | exact WA]. }
  assert (Tv : has_ty phi (A :: Gamma) (var 0) (ty_ren S A)) by exact (T_var _ _ _ _ HGA (in_here _ _)).
  assert (Iv : gsem_tm phi (A :: Gamma) (var 0) (ty_ren S A)) by exact (gsem_var _ _ _ _ (in_here _ _)).
  pose proof (gsem_T_sumrec _ _ _ _ _ (var 0) (var 0) s HC WA WA) as R.
  rewrite Ql, Qr, ty_subst1_shift in R.
  exact (R Tv Tv Ts (gsem_ty_wk _ _ _ _ WA IA) IA IA Iv Iv Is).
Qed.
