(** Computability of the eliminator of the circle for open terms of C3:
    [ind] is computable at a computable point of the circle, by
    induction on the circle's computability at one stage ([s1v]). At a
    stage where the point is [base] or [loop], [ind] is its branch; where
    it is neutral, [ind] is neutral, with its motive and branches
    normalized; where it is a normal [fhcom], [ind] is the composition of
    Sterling and Angiuli's equation, computable by the Kan operation at
    every type, whose tube and cap are [ind] on the [fhcom]'s, which the
    induction makes computable.

    Source: Written here, following Sterling and Angiuli, Normalization
    for Cubical Type Theory, LICS 2021, arXiv 2101.11479v2, Fig. 10
    (p. 21), whose [ind] on the circle's normal forms is defined by
    induction on its quotient-inductive [[S1]], and Fig. 11 (p. 21),
    for the equation of [ind] on [hcom]; and C2's OpenIf.v
    (CartesianGlue), whose proof for [if] this follows at [base], [loop]
    and neutral forms. The premises of [ind] are computable at every
    stage ([s1ind_ok]), the motive both with its variable reflected and
    at every computable point, as the induction instantiates it at the
    filling of an [fhcom].

    System: CartesianCircle. Layer: semantic metatheory.
    Dependencies: CartesianCircle.OpenKanGlue, CartesianCircle.CircleTyping,
    CartesianCircle.Presupposition, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export OpenKanGlue.
From Loquat.CartesianCircle Require Import Presupposition CircleTyping.
Import ListNotations.

(** * The premises of [ind] *)

(** [s1ind_ok Δ C b l]: the motive [C] is computable at every stage,
    with its variable and at every computable point, and the branches
    [b] and [l] are computable and agree at the ends of [l]. *)
Definition s1ind_ok (Delta : list ty) (C : ty) (b l : tm) : Prop :=
  wf_ctx [] Delta /\ wf_ty [] (TS1 :: Delta) C /\
  (forall delta, ocompty (TS1 :: dctx delta Delta) (ty_dsubst delta C)) /\
  (forall delta x, ocomp (dctx delta Delta) TS1 x ->
     ocompty (dctx delta Delta) (ty_subst1 x (ty_dsubst delta C))) /\
  ocomp Delta (ty_subst1 tbase C) b /\
  ocomp (dshift_ctx Delta) (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) l /\
  tm_eq [] Delta (tm_dsubst1 d0 l) b (ty_subst1 tbase C) /\
  tm_eq [] Delta (tm_dsubst1 d1 l) b (ty_subst1 tbase C).

Lemma s1ind_ok_dsubst sigma Delta C b l :
  s1ind_ok Delta C b l ->
  s1ind_ok (dctx sigma Delta) (ty_dsubst sigma C) (tm_dsubst sigma b)
    (tm_dsubst (dup sigma) l).
Proof.
  intros (HD & HC & HCv & HCs & Hb & Hl & H0 & H1).
  split; [exact (wf_ctx_dsubst sigma _ HD) |].
  split; [exact (wf_ty_dsubst sigma _ _ HC) |].
  split; [intros delta; rewrite dctx_comp, ty_dsubst_comp; apply HCv |].
  split; [intros delta x Hx; rewrite dctx_comp in Hx; rewrite dctx_comp, ty_dsubst_comp;
          exact (HCs _ x Hx) |].
  split; [pose proof (ocomp_dsubst sigma _ _ _ Hb) as H; rewrite ty_dsubst_subst1 in H;
          exact H |].
  split.
  - pose proof (ocomp_dsubst (dup sigma) _ _ _ Hl) as H.
    rewrite ty_dsubst_subst1, ty_dsubst_up_shift in H.
    unfold dshift_ctx; rewrite <- dshift_ctx_dsubst in H; exact H.
  - pose proof (tm_eq_dsubst sigma _ _ _ _ H0) as E0.
    pose proof (tm_eq_dsubst sigma _ _ _ _ H1) as E1.
    rewrite tm_dsubst_dsubst1, ty_dsubst_subst1 in E0, E1; split; [exact E0 | exact E1].
Qed.

Lemma ocomp_base_at Gamma : wf_ctx [] Gamma -> ocomp Gamma TS1 tbase.
Proof.
  intros HG; apply ocomp_s1; split; [now apply T_base |].
  intros rho; apply s1v_base, E_refl, T_base, wf_ctx_dsubst, HG.
Qed.

(** The motive at a computable point. *)
Lemma s1ind_motive Delta C b l x :
  s1ind_ok Delta C b l -> ocomp Delta TS1 x -> ocompty Delta (ty_subst1 x C).
Proof.
  intros (_ & _ & _ & HCs & _) Hx; specialize (HCs dvar x).
  rewrite dctx_id, ty_dsubst_id in HCs; exact (HCs Hx).
Qed.

Lemma has_ty_s1ind_ok Delta C b l x :
  s1ind_ok Delta C b l -> has_ty [] Delta x TS1 ->
  has_ty [] Delta (s1ind C b l x) (ty_subst1 x C).
Proof.
  intros (_ & HC & _ & _ & Hb & Hl & H0 & H1) Hx.
  apply T_s1ind; [exact HC | exact (ocomp_typed _ _ _ Hb) | exact (ocomp_typed _ _ _ Hl)
    | exact H0 | exact H1 | exact Hx].
Qed.

(** * [ind] at one stage *)

(** [ind] on [x] at the stage [Δ], for every motive and branches: it is
    computable or equal to a neutral form. *)
Definition s1ind_at (Delta : list ty) (x : tm) : Prop :=
  ocomp Delta TS1 x ->
  forall C b l, s1ind_ok Delta C b l ->
  ocomp Delta (ty_subst1 x C) (s1ind C b l x) \/
  neutral_at Delta (ty_subst1 x C) (s1ind C b l x).

(** [ind] on a computable point that it is computable or neutral on at
    every stage is computable. *)
Lemma s1ind_reflect Delta x C b l :
  ocomp Delta TS1 x -> (forall rho, s1ind_at (dctx rho Delta) (tm_dsubst rho x)) ->
  s1ind_ok Delta C b l -> ocomp Delta (ty_subst1 x C) (s1ind C b l x).
Proof.
  intros Hx IH Hok.
  apply reflect; [exact (s1ind_motive _ _ _ _ _ Hok Hx)
    | exact (has_ty_s1ind_ok _ _ _ _ _ Hok (ocomp_typed _ _ _ Hx)) |].
  intros rho; cbn [tm_dsubst]; rewrite ty_dsubst_subst1.
  exact (IH rho (ocomp_dsubst rho _ _ _ Hx) _ _ _ (s1ind_ok_dsubst rho _ _ _ _ Hok)).
Qed.

(** A term computable at the instances of a type equal to its own. *)
Lemma ocomp_to Delta A A' u u' :
  wf_ctx [] Delta -> ocompty Delta A' -> ty_eq [] Delta A A' -> ocomp Delta A u ->
  tm_eq [] Delta u u' A' -> has_ty [] Delta u' A' -> ocomp Delta A' u'.
Proof.
  intros HD HA' E Hu Huu' Hu'.
  exact (ocomp_tm_eq _ _ _ _ HA' (ocomp_conv _ _ _ _ HD E Hu) Huu' Hu').
Qed.

Theorem s1ind_stage Delta x : s1v Delta x -> s1ind_at Delta x.
Proof.
  induction 1 as [Delta x H | Delta x i H | Delta x e He H
    | Delta x r r' a T c Hr Ha HT Hc Hk H HTs IHT Hcs IHc];
    intros Hx C b l Hok; pose proof Hok as (HD & HC & HCv & HCs & Hb & Hl & H0 & H1);
    pose proof (ocomp_typed _ _ _ Hx) as Hx';
    pose proof (has_ty_s1ind_ok _ _ _ _ _ Hok Hx') as Hs;
    pose proof (s1ind_motive _ _ _ _ _ Hok Hx) as HCx;
    pose proof (proj2 (tm_eq_has_ty _ _ _ _ _ H)) as Hy;
    pose proof (ty_eq_subst1_arg _ _ _ _ _ _ HD HC Hx' H) as Exy;
    assert (Econg : tm_eq [] Delta (s1ind C b l x) (s1ind C b l _) (ty_subst1 x C))
      by (apply E_s1ind; [exact Hs | exact (TE_refl _ _ _ HC)
        | exact (E_refl _ _ _ _ (ocomp_typed _ _ _ Hb))
        | exact (E_refl _ _ _ _ (ocomp_typed _ _ _ Hl)) | exact H]).
  - (* [base]: [ind] is its branch [b]. *)
    left; apply (ocomp_to _ _ _ b _ HD HCx (TE_sym _ _ _ _ Exy) Hb); [| exact Hs].
    apply E_sym, (E_trans _ _ _ _ _ _ Econg), E_conv with (ty_subst1 tbase C);
      [| exact (TE_sym _ _ _ _ Exy)].
    apply E_s1ind_base, has_ty_s1ind_ok; [exact Hok | exact Hy].
  - (* [loop] at a variable: [ind] is its branch [l] there. *)
    left.
    pose proof (ocomp_dsubst (dscons (dvar i) dvar) _ _ _ Hl) as Hli.
    rewrite dctx_dscons_dshift, dctx_id in Hli; change (ty_dsubst (dscons (dvar i) dvar))
      with (ty_dsubst1 (dvar i)) in Hli; rewrite ty_dsubst1_motive in Hli.
    apply (ocomp_to _ _ _ _ _ HD HCx (TE_sym _ _ _ _ Exy) Hli); [| exact Hs].
    apply E_sym, (E_trans _ _ _ _ _ _ Econg), E_conv with (ty_subst1 (tloop (dvar i)) C);
      [| exact (TE_sym _ _ _ _ Exy)].
    apply E_s1ind_loop, has_ty_s1ind_ok; [exact Hok | exact Hy].
  - (* A neutral form: [ind] is neutral, its motive and branches
       normalized. *)
    right.
    pose proof (HCv dvar) as HC0; rewrite dctx_id, ty_dsubst_id in HC0.
    destruct (reify_ty _ _ HC0) as (N & HN & HsN & HCN).
    destruct (reify _ _ _ (s1ind_motive _ _ _ _ _ Hok (ocomp_base_at _ HD)) Hb)
      as (nb & Hnb & Hbnb).
    assert (HCl : ocompty (dshift_ctx Delta) (ty_subst1 (tloop (dvar 0)) (ty_dshift C)))
      by exact (HCs dshift _ (ocomp_loop_at _ _ (wf_ctx_dsubst dshift _ HD))).
    destruct (reify _ _ _ HCl Hl) as (nl & Hnl & Hlnl).
    rewrite shape_of_subst1 in Hnb, Hnl.
    exists (s1ind N nb nl e); split.
    + constructor; [exact HN | exact (nf_shape_le _ _ _ HsN Hnb) | | exact He].
      unfold ty_dshift in *; rewrite shape_of_dsubst in Hnl |- *.
      exact (nf_shape_le _ _ _ (shape_le_dsubst _ _ _ HsN) Hnl).
    + now apply E_s1ind.
  - (* A normal [fhcom]: [ind] is the composition of Sterling and
       Angiuli's equation, with [ind] on the tube and on the cap. *)
    left.
    pose proof (has_ty_s1ind_ok _ _ _ _ _ Hok Hy) as Hsy.
    pose proof (has_ty_s1ind_com _ _ _ _ _ _ _ _ _ _ _ Hsy) as Hcom.
    pose proof (com_inv _ _ _ _ _ _ _ _ _ Hcom) as Kc.
    pose proof Hk as (_ & HTt & Hct & _); cbn [cshift_ctx map] in HTt.
    pose proof (wf_ctx_dshift _ _ HD) as HDs; cbn [cshift_ctx map] in HDs.
    pose proof (has_ty_fill _ _ _ _ _ _ _ _ Hk) as HF; cbn [cshift_ctx map] in HF.
    set (F := fill TS1 r a T c) in *.
    (* The tube and the cap are computable at the circle. *)
    assert (Tcomp : forall rho, entails [] (csubst rho (cshift a)) ->
              ocomp (dctx rho (dshift_ctx Delta)) TS1 (tm_dsubst rho T)).
    { intros rho Hrho; apply ocomp_s1; split.
      - apply (has_ty_inst _ _ _ _ rho HTt); intros c' [<- | []]; exact Hrho.
      - intros rho'; rewrite dctx_comp, tm_dsubst_comp; apply HTs.
        rewrite <- csubst_comp; exact (entails_subst _ _ Hrho rho'). }
    assert (Ccomp : ocomp Delta TS1 c) by (apply ocomp_s1; split; [exact Hct | exact Hcs]).
    (* The filling is computable, so the line of the composition is. *)
    assert (Hfill : ocomp (dshift_ctx Delta) TS1 F).
    { pose proof HF as HF'; unfold F, fill in HF'.
      pose proof (com_inv _ _ _ _ _ _ _ _ _ HF') as Kf.
      unfold F, fill; apply (ocomp_com _ _ _ _ _ _ _ HDs Kf).
      - apply ocompty_s1; split; [| split; [| exact I]];
          [exact (wf_ctx_dshift _ _ HDs) | apply W_s1, (wf_ctx_dshift _ _ HDs)].
      - intros rho Hrho; rewrite tm_dsubst_comp.
        change (dshift_ctx (dshift_ctx Delta)) with (dshift_ctx (dctx dshift Delta)).
        rewrite dshift_ctx_dsubst, dctx_comp; apply Tcomp.
        rewrite <- csubst_comp, csubst_up_shift; exact Hrho.
      - exact (ocomp_dsubst dshift _ _ _ Ccomp). }
    assert (HA : ocompty (dshift_ctx Delta) (ty_subst1 F (ty_dshift C)))
      by exact (HCs dshift F Hfill).
    assert (Hon : ocomp_on (cshift a) (dshift_ctx Delta) (ty_subst1 F (ty_dshift C))
                    (s1ind (ty_dshift C) (tm_dshift b) (tm_dsubst (dup dshift) l) T)).
    { intros rho Hrho.
      assert (IHr : forall rho', s1ind_at (dctx rho' (dctx rho (dshift_ctx Delta)))
                                   (tm_dsubst rho' (tm_dsubst rho T))).
      { intros rho'; rewrite dctx_comp, tm_dsubst_comp; apply IHT.
        rewrite <- csubst_comp; exact (entails_subst _ _ Hrho rho'). }
      pose proof (s1ind_reflect _ _ _ _ _ (Tcomp rho Hrho) IHr
                    (s1ind_ok_dsubst rho _ _ _ _ (s1ind_ok_dsubst dshift _ _ _ _ Hok))) as Ht.
      pose proof (wf_ctx_dsubst rho _ HDs) as HDr.
      pose proof (wf_ty_dsubst rho _ _ (wf_ty_dsubst dshift _ _ HC)) as HCr.
      assert (EFT : tm_eq [] (dctx rho (dshift_ctx Delta)) (tm_dsubst rho F) (tm_dsubst rho T) TS1)
        by (apply (tm_eq_inst _ _ _ _ _ rho (fill_tube _ _ _ _ _ _ _ _ Hk));
            intros c' [<- | []]; exact Hrho).
      cbn [tm_dsubst]; rewrite ty_dsubst_subst1.
      apply (ocomp_conv _ _ _ _ HDr (TE_sym _ _ _ _ (ty_eq_subst1_arg _ _ _ _ _ _ HDr HCr
               (has_ty_dsubst rho _ _ _ HF) EFT)) Ht). }
    assert (Hcap : ocomp Delta (ty_dsubst1 r (ty_subst1 F (ty_dshift C))) (s1ind C b l c)).
    { rewrite ty_dsubst1_motive.
      pose proof (fill_base _ _ _ _ _ _ _ _ Hk) as EFc.
      apply (ocomp_conv _ _ _ _ HD (TE_sym _ _ _ _ (ty_eq_subst1_arg _ _ _ _ _ _ HD HC
               (proj1 (tm_eq_has_ty _ _ _ _ _ EFc)) EFc))).
      exact (s1ind_reflect _ _ _ _ _ Ccomp IHc Hok). }
    pose proof (ocomp_com _ _ _ _ _ _ _ HD Kc HA Hon Hcap) as Hcomp.
    rewrite ty_dsubst1_motive in Hcomp; unfold F in Hcomp; rewrite fill_dsubst1 in Hcomp.
    apply (ocomp_to _ _ _ _ _ HD HCx (TE_sym _ _ _ _ Exy) Hcomp); [| exact Hs].
    apply E_sym, (E_trans _ _ _ _ _ _ Econg), E_conv with (ty_subst1 (com TS1 r r' a T c) C);
      [| exact (TE_sym _ _ _ _ Exy)].
    exact (E_s1ind_com _ _ _ _ _ _ _ _ _ _ Hsy).
Qed.

(** * [ind] *)

Theorem ocomp_s1ind Delta C b l u :
  s1ind_ok Delta C b l -> ocomp Delta TS1 u ->
  ocomp Delta (ty_subst1 u C) (s1ind C b l u).
Proof.
  intros Hok Hu; apply (s1ind_reflect _ _ _ _ _ Hu); [| exact Hok].
  intros rho; apply s1ind_stage, ocomp_s1_v, (ocomp_dsubst rho _ _ _ Hu).
Qed.

(** * Examples *)

(** The identity on the circle by [ind], at [base]. *)
Example ocomp_s1ind_base :
  ocomp [] TS1 (s1ind TS1 tbase (tloop (dvar 0)) tbase).
Proof.
  assert (HG : wf_ctx [] []) by constructor.
  assert (Hs : forall delta, ocompty (dctx delta []) TS1)
    by (intros delta; apply ocompty_s1; split; [constructor | split; [repeat constructor | exact I]]).
  change TS1 with (ty_subst1 tbase TS1) at 1; apply ocomp_s1ind; [| exact (ocomp_base_at _ HG)].
  split; [exact HG | split; [repeat constructor | split; [| split; [| split; [| split; [| split]]]]]].
  - intros delta; apply ocompty_s1; split; [repeat constructor | split; [repeat constructor | exact I]].
  - intros delta x _; exact (Hs delta).
  - exact (ocomp_base_at _ HG).
  - exact (ocomp_loop_at _ _ HG).
  - apply E_loop_end; [exact HG | apply Entailment.E_or_l, Entailment.E_refl].
  - apply E_loop_end; [exact HG | apply Entailment.E_or_r, Entailment.E_refl].
Qed.
