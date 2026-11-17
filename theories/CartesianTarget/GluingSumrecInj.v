(** The [sumrec] of the variable under a glued substitution whose head,
    at a sum, reads an injection with its payload glued at the part
    (GluingSumrecHead.v's [gsum_head], its first case): it is glued at
    the motive, as the branch at the payload ([sumrec_ih_inj]). The
    branch is glued under the substitution extended by the payload
    ([genv_payload]). In the model, the motive at the injection of the
    variable is the motive at the head, and the branch there is related
    to the evaluated [sumrec] ([sumrec_inj_model]): by NbE's semantic
    judgments of the [sumrec] of the variable under that injection and
    of the computation rule at an injection, chained at one closure, the
    injection being related to the head by [cper_sum_eta].
    [gl_model] moves the glued branch there, and [gl_conv] along the
    computation rule ([E_sumrec_inl], [E_sumrec_inr]) at the injection,
    which the head equals. Part (n5d5e3b2) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingNatrecSucc.v
    ([natrec_succ_model], [natrec_ih_succ]), whose header gives the
    sources. C4 has no sums.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingSumrecHead GluingWeaken GluingReflectPath
  Presupposition NbeRbSum NbeSumPart NbeSemSum NbeSemSumrecBranch.
Import ListNotations.

Section Inj.

Variables (phi : list cof) (Gamma : list ty) (A B C : ty) (l r : tm).
Hypotheses (HC : wf_ty phi (TSum A B :: Gamma) C) (WA : wf_ty phi Gamma A) (WB : wf_ty phi Gamma B)
  (Tl : has_ty phi (A :: Gamma) l (sumrec_inl_ty C)) (Tr : has_ty phi (B :: Gamma) r (sumrec_inr_ty C))
  (IC : gsem_ty phi (TSum A B :: Gamma) C)
  (Il : gsem_tm phi (A :: Gamma) l (sumrec_inl_ty C)) (Ir : gsem_tm phi (B :: Gamma) r (sumrec_inr_ty C)).

Local Notation C1 := (ty_ren (up_ren S) C).
Local Notation l1 := (tm_ren (up_ren S) l).
Local Notation r1 := (tm_ren (up_ren S) r).
Local Notation N := (sumrec C1 l1 r1 (var 0)).

(** The parts of [sumrec]'s rule, weakened past one more type. *)
Lemma sumrec_wk_parts P : wf_ty phi Gamma P ->
  wf_ty phi (TSum (ty_ren S A) (ty_ren S B) :: P :: Gamma) C1 /\
  wf_ty phi (P :: Gamma) (ty_ren S A) /\ wf_ty phi (P :: Gamma) (ty_ren S B) /\
  has_ty phi (ty_ren S A :: P :: Gamma) l1 (sumrec_inl_ty C1) /\
  has_ty phi (ty_ren S B :: P :: Gamma) r1 (sumrec_inr_ty C1).
Proof.
  intros WP.
  pose proof (has_ty_wf_ctx _ _ _ _ Tl) as HGA; inversion HGA as [| ? ? ? HG _]; subst.
  assert (HG1 : wf_ctx phi (P :: Gamma)) by (constructor; [exact HG | exact WP]).
  pose proof (wf_ty_ren _ _ _ _ _ (ren_ok_shift _ P) HG1 WA) as WA1.
  pose proof (wf_ty_ren _ _ _ _ _ (ren_ok_shift _ P) HG1 WB) as WB1.
  assert (HG2 : wf_ctx phi (TSum (ty_ren S A) (ty_ren S B) :: P :: Gamma))
    by (constructor; [exact HG1 | apply W_sum; assumption]).
  assert (HGa : wf_ctx phi (ty_ren S A :: P :: Gamma)) by (constructor; [exact HG1 | exact WA1]).
  assert (HGb : wf_ctx phi (ty_ren S B :: P :: Gamma)) by (constructor; [exact HG1 | exact WB1]).
  split; [exact (wf_ty_ren _ _ _ _ _ (ren_ok_up _ _ _ (TSum A B) (ren_ok_shift _ P)) HG2 HC) |].
  split; [exact WA1 | split; [exact WB1 |]].
  split.
  - pose proof (has_ty_ren _ _ _ _ _ _ (ren_ok_up _ _ _ A (ren_ok_shift _ P)) HGa Tl) as H.
    rewrite ty_ren_sumrec_inl in H; exact H.
  - pose proof (has_ty_ren _ _ _ _ _ _ (ren_ok_up _ _ _ B (ren_ok_shift _ P)) HGb Tr) as H.
    rewrite ty_ren_sumrec_inr in H; exact H.
Qed.

Lemma sumrec_var0_ty : has_ty phi (TSum A B :: Gamma) N C.
Proof.
  pose proof (has_ty_wf_ctx _ _ _ _ Tl) as HGA; inversion HGA as [| ? ? ? HG _]; subst.
  assert (HG1 : wf_ctx phi (TSum A B :: Gamma)) by (constructor; [exact HG | apply W_sum; assumption]).
  destruct (sumrec_wk_parts (TSum A B) (W_sum _ _ _ _ WA WB)) as (HC1 & WA1 & WB1 & Tl1 & Tr1).
  pose proof (T_sumrec _ _ _ _ _ _ _ _ HC1 WA1 WB1 Tl1 Tr1 (T_var _ _ _ _ HG1 (in_here _ _) : has_ty _ _ (var 0) (TSum (ty_ren S A) (ty_ren S B)))) as T.
  rewrite ty_subst1_var0_shift in T; exact T.
Qed.

Section Model.

Variables (Delta : list ty) (u : tm) (X : comp) (tau : nat -> tm) (rho : cenv) (delta : stage)
  (bp : bool) (v : tm).
Hypotheses (Hg : genv phi (TSum A B :: Gamma) Delta (scons u tau) (ccons X rho) delta) (Hq : cpart bp X)
  (Hp : genv phi (spart bp A B :: Gamma) Delta (scons v tau) (ccons (cout X) rho) delta).

Local Notation Ep := (ccons (cout X) rho).
Local Notation sg := (scons (sinj bp (var 0)) (fun k => var (S k))).

(** The head reads the injection at every later stage. *)
Lemma sumrec_part_all : forall s, cpart bp (comp_shift s X).
Proof.
  pose proof (genv_tail _ _ _ _ _ _ _ Hg) as (_ & _ & _ & Gr & _).
  pose proof Hg as (_ & _ & _ & Gx & _).
  pose proof (proj1 (cper_ty_ren _ _ _ _ _ _ Gx) (genv_cper _ _ _ _ _ _ _ _ (in_here _ _) Hg)) as Px.
  pose proof (proj1 (cper_reg _ _ _ _ _ Px)) as RX.
  pose proof Px as (k & R & D & _).
  destruct (proj1 (cper_sum_iff _ _ _ _ _ _ _ _ Gr D) Px) as (_ & _ & Sx & _).
  destruct (Sx (fun n => n) dvar) as (St & _ & _).
  intros s.
  pose proof (cpart_ext _ _ _ (comp_eq_sym _ _ (comp_eq_ren_id_dvar _ RX)) Hq) as P0.
  assert (P1 : cpart bp (comp_shift s (cren (fun n => n) (comp_shift dvar X))))
    by (destruct bp; [exact (proj1 (St s) P0) | exact (proj1 (proj2 (St s)) P0)]).
  refine (cpart_ext _ _ _ _ P1); intros m s'; apply (comp_eq_ren_id_dvar _ RX).
Qed.

Lemma sumrec_inj_model : exists k,
  cteq k (spart bp (sumrec_inl_ty C) (sumrec_inr_ty C)) Ep delta C (ccons X rho) delta /\
  cper C (ccons X rho) delta (ceval (spart bp l r) Ep delta) (ceval N (ccons X rho) delta).
Proof.
  pose proof Hg as (Hd & HG1 & _ & Gx & _).
  pose proof Hp as (_ & _ & _ & Gp & Epp & _).
  pose proof (genv_tail _ _ _ _ _ _ _ Hg) as (_ & _ & _ & Gr & Er & _).
  change (cereg rho) in Gr; change (csub_per Gamma delta var rho var rho) in Er.
  pose proof (proj1 (cper_ty_ren _ _ _ _ _ _ Gx) (genv_cper _ _ _ _ _ _ _ _ (in_here _ _) Hg)) as Px.
  pose proof (proj1 (cper_reg _ _ _ _ _ Px)) as RX.
  pose proof Px as (kx & R & D & _).
  (* The injection of the payload is related to the head. *)
  assert (Hs0 : cper (TSum A B) rho delta (ceval (sinj bp (var 0)) Ep delta) X).
  { refine (cper_l_ccof _ _ _ _ _ _ Gr (creg_eval _ _ _ Gp) _
      (cper_sum_eta bp _ _ _ _ _ _ _ _ Gr D Px sumrec_part_all)).
    apply ccof_sym; destruct bp; cbn [sinj spart].
    - eapply ccof_trans; [exact (ccof_eval_inl _ _ _ Gp) | exact (ccof_inj true _ _ (ccof_var 0 _ delta Gp))].
    - eapply ccof_trans; [exact (ccof_eval_inr _ _ _ Gp) | exact (ccof_inj false _ _ (ccof_var 0 _ delta Gp))]. }
  assert (E1 : csub_per (TSum A B :: Gamma) delta sg Ep var (ccons X rho)).
  { split; [exact (csub_per_wk _ _ _ _ _ _ _ _ Gr Gr (creg_out _ RX) RX Er) |].
    refine (cper_r_ccof _ _ _ _ _ _ Gp (creg_eval _ _ _ Gx) (ccof_sym _ _ (ccof_var 0 _ delta Gx)) _).
    change (stl sg) with (fun k => var (S k)); rewrite (ty_subst_var_ren S).
    exact (proj2 (cper_ty_ren (TSum A B) S _ _ _ _ Gp) Hs0). }
  (* The [sumrec] of the variable, at the injection of the payload. *)
  pose proof (csem_tm_eq_of _ _ _ _ _ (Typing.E_refl _ _ _ _ sumrec_var0_ty)) as HN.
  destruct (proj2 (csem_ty_eq_of _ _ _ _ (TE_refl _ _ _ HC))) as (lC & HCl).
  pose proof (proj2 HN _ _ _ _ _ Hd Gp Gx E1) as A1; rewrite tm_subst_id in A1.
  pose proof (HCl _ _ _ _ _ Hd Gp Gx E1) as T1; rewrite ty_subst_id in T1.
  (* The computation rule at the injection of the variable. *)
  assert (WP : wf_ty phi Gamma (spart bp A B)) by (destruct bp; assumption).
  pose proof (has_ty_wf_ctx _ _ _ _ Tl) as HGA; inversion HGA as [| ? ? ? HG _]; subst.
  assert (HGP : wf_ctx phi (spart bp A B :: Gamma)) by (constructor; assumption).
  destruct (sumrec_wk_parts (spart bp A B) WP) as (HC1 & WA1 & WB1 & Tl1 & Tr1).
  assert (HE : csem_tm_eq phi (spart bp A B :: Gamma) (sumrec C1 l1 r1 (sinj bp (var 0)))
      (tm_subst1 (var 0) (spart bp l1 r1)) (ty_subst1 (sinj bp (var 0)) C1)).
  { destruct bp; apply csem_tm_eq_of.
    - exact (E_sumrec_inl _ _ _ _ _ _ _ _ HC1 WA1 WB1 Tl1 Tr1 (T_var _ _ _ _ HGP (in_here _ _))).
    - exact (E_sumrec_inr _ _ _ _ _ _ _ _ HC1 WA1 WB1 Tl1 Tr1 (T_var _ _ _ _ HGP (in_here _ _))). }
  pose proof (proj2 HE _ _ _ _ _ Hd Gp Gp Epp) as A2; rewrite !tm_subst_id, ty_subst_id in A2.
  assert (Qa : tm_subst sg N = sumrec C1 l1 r1 (sinj bp (var 0))).
  { cbn [tm_subst]; f_equal.
    - rewrite ty_subst_ren, <- (ty_subst_id (ty_ren _ C)), ty_subst_ren; apply ty_subst_ext; intros [| n]; reflexivity.
    - rewrite tm_subst_ren, <- (tm_subst_id (tm_ren _ l)), tm_subst_ren; apply tm_subst_ext; intros [| n]; reflexivity.
    - rewrite tm_subst_ren, <- (tm_subst_id (tm_ren _ r)), tm_subst_ren; apply tm_subst_ext; intros [| n]; reflexivity. }
  assert (Qb : tm_subst1 (var 0) (spart bp l1 r1) = spart bp l r).
  { destruct bp; cbn [spart]; unfold tm_subst1; rewrite tm_subst_ren; [rewrite <- (tm_subst_id l) at 2 |
      rewrite <- (tm_subst_id r) at 2]; apply tm_subst_ext; intros [| n]; reflexivity. }
  assert (Qc : ty_subst1 (sinj bp (var 0)) C1 = ty_subst sg C)
    by (unfold ty_subst1; rewrite ty_subst_ren; apply ty_subst_ext; intros [| n]; reflexivity).
  assert (Qd : ty_subst sg C = spart bp (sumrec_inl_ty C) (sumrec_inr_ty C)) by (destruct bp; reflexivity).
  rewrite Qa in A1; rewrite Qb, Qc in A2.
  exists lC; split; [rewrite <- Qd; exact T1 |].
  refine (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gp Gx T1) _).
  exact (cper_trans _ _ _ _ _ _ Gp (cper_sym _ _ _ _ _ Gp A2) A1).
Qed.

End Model.

(** Under a glued substitution whose head reads an injection with its
    payload glued at the part, the [sumrec] of the variable is glued at
    the motive, as the branch at the payload. *)
Theorem sumrec_ih_inj Delta u X tau rho delta bp v k :
  genv phi (TSum A B :: Gamma) Delta (scons u tau) (ccons X rho) delta -> cpart bp X ->
  tm_eq [] Delta u (sinj bp v) (TSum (ty_subst tau (ty_dsubst delta A)) (ty_subst tau (ty_dsubst delta B))) ->
  gl k (spart bp A B) rho delta Delta
    (spart bp (ty_subst tau (ty_dsubst delta A)) (ty_subst tau (ty_dsubst delta B))) v (cout X) ->
  forall L P E, glu L C (ccons X rho) delta P E ->
  E Delta (ty_subst1 u (ty_subst (up tau) (ty_dsubst delta C)))
    (sumrec (ty_subst (up tau) (ty_dsubst delta C)) (tm_subst (up tau) (tm_dsubst delta l))
      (tm_subst (up tau) (tm_dsubst delta r)) u)
    (ceval N (ccons X rho) delta).
Proof.
  intros Hg Hq Eu Gv L P E D.
  pose proof (genv_payload _ _ _ _ _ _ _ _ _ _ Hg bp v k Hq Eu Gv) as Hp.
  pose proof Hp as (_ & _ & HD & GE & _).
  pose proof Hg as (Hs & _ & _ & Gx & _).
  (* The branch, glued at the payload, moved in the model to the motive
     and the evaluated [sumrec]. *)
  destruct (sumrec_inj_model Delta u X tau rho delta bp v Hg Hq Hp) as (k1 & TS & PS).
  assert (Ib : gsem_tm phi (spart bp A B :: Gamma) (spart bp l r)
      (spart bp (sumrec_inl_ty C) (sumrec_inr_ty C))) by (destruct bp; assumption).
  destruct (Ib _ _ _ _ Hp) as (l2 & T2 & Gs).
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ GE Gx TS PS Gs) as G1.
  destruct IC as (lC & ICl).
  pose proof (gl_at_type _ _ _ _ _ _ _ _ _ _ Gx (ICl _ _ _ _ Hg) G1) as G2.
  (* Syntactically, along the computation rule at the injection, which the
     head equals. *)
  pose proof (genv_tail _ _ _ _ _ _ _ Hg) as Hg1; cbn [stl] in Hg1.
  set (A' := ty_subst tau (ty_dsubst delta A)) in *; set (B' := ty_subst tau (ty_dsubst delta B)) in *.
  pose proof (genv_wf_ty _ _ _ _ _ _ Hg1 _ WA) as WA'; pose proof (genv_wf_ty _ _ _ _ _ _ Hg1 _ WB) as WB'.
  pose proof (genv_ok _ _ _ _ _ _ Hg1) as Ok; change (stl (scons u tau)) with tau in Ok.
  assert (HDs : wf_ctx [] (TSum A' B' :: Delta)) by (constructor; [exact HD | apply W_sum; assumption]).
  assert (HDa : wf_ctx [] (A' :: Delta)) by (constructor; assumption).
  assert (HDb : wf_ctx [] (B' :: Delta)) by (constructor; assumption).
  pose proof (wf_ty_subst _ _ _ _ _ (wf_ty_inst _ _ _ _ HC Hs) (subst_ok_up_sum _ _ _ _ _ _ Ok HDs) HDs) as WC0.
  pose proof (has_ty_subst _ _ _ _ _ _ (has_ty_inst _ _ _ _ _ Tl Hs) (subst_ok_up _ _ _ _ _ Ok HDa) HDa) as Tl'.
  pose proof (has_ty_subst _ _ _ _ _ _ (has_ty_inst _ _ _ _ _ Tr Hs) (subst_ok_up _ _ _ _ _ Ok HDb) HDb) as Tr'.
  rewrite ty_dsubst_sumrec_inl, ty_subst_sumrec_inl in Tl'.
  rewrite ty_dsubst_sumrec_inr, ty_subst_sumrec_inr in Tr'.
  set (C0 := ty_subst (up tau) (ty_dsubst delta C)) in *.
  set (l' := tm_subst (up tau) (tm_dsubst delta l)) in *; set (r' := tm_subst (up tau) (tm_dsubst delta r)) in *.
  pose proof (proj1 (tm_eq_has_ty _ _ _ _ _ Eu)) as Tu.
  pose proof (gl_typed _ _ _ _ _ _ _ _ Gv) as Tv.
  assert (Ec : tm_eq [] Delta (sumrec C0 l' r' u) (sumrec C0 l' r' (sinj bp v)) (ty_subst1 u C0))
    by exact (E_sumrec _ _ _ _ _ _ _ _ _ _ _ _ (TE_refl _ _ _ WC0) WA' WB' (Typing.E_refl _ _ _ _ Tl')
      (Typing.E_refl _ _ _ _ Tr') Eu).
  assert (Ered : tm_eq [] Delta (sumrec C0 l' r' (sinj bp v)) (tm_subst1 v (spart bp l' r'))
      (ty_subst1 (sinj bp v) C0))
    by (destruct bp; [exact (E_sumrec_inl _ _ _ _ _ _ _ _ WC0 WA' WB' Tl' Tr' Tv) |
      exact (E_sumrec_inr _ _ _ _ _ _ _ _ WC0 WA' WB' Tl' Tr' Tv)]).
  assert (Qs : tm_subst1 v (spart bp l' r') = tm_subst (scons v tau) (tm_dsubst delta (spart bp l r)))
    by (destruct bp; apply tm_subst1_up).
  pose proof (ty_eq_subst1_arg _ _ _ _ _ _ HD WC0 Tu Eu) as Ty.
  pose proof (E_trans _ _ _ _ _ _ Ec (E_conv _ _ _ _ _ _ Ered (TE_sym _ _ _ _ Ty))) as Er.
  rewrite Qs in Er; unfold C0 in Er |- *; rewrite ty_subst1_up in Er |- *.
  exact (gl_self _ _ _ _ _ _ _ _ _ _ _ Gx (creg_eval _ _ _ Gx) D
    (gl_conv _ _ _ _ _ _ _ _ _ _ Gx G2 (TE_refl _ _ _ (genv_wf_ty _ _ _ _ _ _ Hg _ HC)) (E_sym _ _ _ _ _ Er))).
Qed.

End Inj.

(** * Examples *)

(** The [sumrec] of the variable over [bool + bool], both branches the
    payload, is typed at the constant motive. *)
Example sumrec_var0_bool :
  has_ty [] [TSum TBool TBool]
    (sumrec (ty_ren (up_ren S) TBool) (tm_ren (up_ren S) (var 0)) (tm_ren (up_ren S) (var 0)) (var 0)) TBool.
Proof.
  pose proof (C_nil []) as Hc; pose proof (W_bool [] [] Hc) as HB.
  assert (HS : wf_ctx [] [TSum TBool TBool]) by (constructor; [exact Hc | apply W_sum; exact HB]).
  assert (HB1 : wf_ty [] [TSum TBool TBool] TBool) by (apply W_bool, HS).
  assert (HBB : wf_ctx [] [TBool]) by (constructor; [exact Hc | exact HB]).
  assert (Tv : has_ty [] [TBool] (var 0) TBool) by exact (T_var _ _ _ _ HBB (in_here _ _)).
  exact (sumrec_var0_ty [] [] TBool TBool TBool (var 0) (var 0) HB1 HB HB Tv Tv).
Qed.
