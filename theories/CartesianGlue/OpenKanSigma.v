(** Computability of C2's Kan operation at Σ types, for open terms,
    given it at smaller types, or at the types no larger than either
    component: [com] is [com_sigma], a pair whose first
    component is a [com] in the line of the first components and whose
    second is a [com] in the line of the second, over the filling of the
    first; filling is computable when [com] is at the weakened line.

    Source: Written here, following C1c's OpenKanSigma.v
    (CartesianPiSigma), with C2's [ocomp_conv], which asks both types
    well formed (OpenConversion.v), for the equation of [com] in Σ types
    of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.8
    (p. 445), after Huber, Canonicity for Cubical Type Theory,
    arXiv 1607.04156v2, Theorem 4.19 (1), filling (p. 23) and case Si-C
    (pp. 25–26).

    System: CartesianGlue. Layer: semantic metatheory.
    Dependencies: CartesianGlue.OpenKan,
    CartesianGlue.ComPiSigmaSteps, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianGlue Require Export OpenKan ComPiSigmaSteps.
Import ListNotations.

(** * Filling *)

(** Filling is the [com] to a fresh dimension in the weakened line, so
    it is computable when [com] is there. *)
Lemma ocomp_fill Gamma A r r' a t b :
  kan_comp (ty_dsubst (dup dshift) A) ->
  wf_ctx [] Gamma -> kan_ok [] Gamma A r r' a t b -> ocompty (dshift_ctx Gamma) A ->
  ocomp_on (cshift a) (dshift_ctx Gamma) A t -> ocomp Gamma (ty_dsubst1 r A) b ->
  ocomp (dshift_ctx Gamma) A (fill A r a t b).
Proof.
  intros IH HG HK HtyA Hton Hb.
  pose proof (kan_ok_fill _ _ _ _ _ _ _ _ HK) as HKf; cbn [cshift_ctx map] in HKf.
  pose proof (IH _ _ _ _ _ _ (wf_ctx_dshift _ _ HG) HKf) as H.
  rewrite ty_dsubst1_fill in H; apply H;
    change (dshift_ctx (dshift_ctx Gamma)) with (dshift_ctx (dctx dshift Gamma));
    rewrite ?dshift_ctx_dsubst.
  - apply ocompty_dsubst, HtyA.
  - change (cshift (cshift a)) with (cshift (csubst dshift a)); rewrite <- csubst_up_shift.
    apply ocomp_on_dsubst, Hton.
  - pose proof (ocomp_dsubst dshift _ _ _ Hb) as Hs.
    replace (ty_dsubst1 (dshift_dim r) (ty_dsubst (dup dshift) A))
      with (ty_dsubst dshift (ty_dsubst1 r A)); [exact Hs |].
    unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [|n]; reflexivity.
Qed.

(** * The components of [com_sigma], at one stage *)

Lemma com_sigma_ocomp Gamma A B r r' a t b :
  (forall C, ty_size C <= ty_size A -> kan_comp C) ->
  (forall C, ty_size C <= ty_size B -> kan_comp C) ->
  wf_ctx [] Gamma -> kan_ok [] Gamma (TSigma A B) r r' a t b ->
  ocompty (dshift_ctx Gamma) (TSigma A B) ->
  ocomp_on (cshift a) (dshift_ctx Gamma) (TSigma A B) t ->
  ocomp Gamma (ty_dsubst1 r (TSigma A B)) b ->
  ocomp Gamma (ty_dsubst1 r' A) (fst (com_sigma A B r r' a t b)) /\
  ocomp Gamma (ty_subst1 (fst (com_sigma A B r r' a t b)) (ty_dsubst1 r' B))
    (snd (com_sigma A B r r' a t b)).
Proof.
  intros IHA IHB HG HK HtyA Hton Hb.
  pose proof (wf_ctx_dshift _ _ HG) as HG1.
  pose proof HtyA as Hfam; rewrite ocompty_sigma in Hfam; destruct Hfam as (_ & _ & Hfam).
  pose proof (ocompfam_stage _ _ _ dvar Hfam) as Hid; rewrite dctx_id, !ty_dsubst_id in Hid.
  destruct (Hid HG1) as (HA & HBf & _).
  pose proof (ocompfam_stage _ _ _ (dscons r' dvar) Hfam) as Hr';
    rewrite dctx_dscons_dshift, dctx_id in Hr'.
  destruct (Hr' HG) as (HAr & HBr & HBreq);
    fold (ty_dsubst1 r' A) (ty_dsubst1 r' B) in HAr, HBr, HBreq.
  pose proof (kan_ok_sigma_fst _ _ _ _ _ _ _ _ _ HK) as HK1.
  assert (Hon1 : ocomp_on (cshift a) (dshift_ctx Gamma) A (fst t)).
  { intros theta Hth; specialize (Hton theta Hth); cbn [ty_dsubst tm_dsubst] in Hton |- *.
    exact (proj1 (ocomp_proj _ _ _ _ Hton)). }
  unfold ty_dsubst1 in Hb; cbn [ty_dsubst] in Hb; apply ocomp_proj in Hb as [Hb1 Hb2].
  fold (ty_dsubst1 r A) (ty_dsubst1 r B) in Hb1, Hb2.
  pose proof (has_ty_com_sigma _ _ _ _ _ _ _ _ _ HG HK) as Hcs.
  unfold ty_dsubst1 in Hcs; cbn [ty_dsubst] in Hcs; fold (ty_dsubst1 r' A) (ty_dsubst1 r' B) in Hcs.
  (* The first component: a [com] in the line [A]. *)
  pose proof (IHA A (le_n _) Gamma r r' a (fst t) (fst b) HG HK1 HA Hon1 Hb1) as Hc1.
  pose proof (com_sigma_fst _ _ _ _ _ _ _ _ _ HG HK) as Hf.
  assert (Hfst : ocomp Gamma (ty_dsubst1 r' A) (fst (com_sigma A B r r' a t b)))
    by exact (ocomp_tm_eq _ _ _ _ HAr Hc1 (E_sym _ _ _ _ _ Hf) (T_fst _ _ _ _ _ Hcs)).
  split; [exact Hfst |].
  (* The second: a [com] in the line [B] over the filling [F] of the
     first. *)
  pose proof (ocomp_fill Gamma A r r' a (fst t) (fst b)
    (IHA (ty_dsubst (dup dshift) A) ltac:(rewrite ty_size_dsubst; lia)) HG HK1 HA Hon1 Hb1)
    as HF.
  set (F := fill A r a (fst t) (fst b)) in *.
  assert (Hon2 : ocomp_on (cshift a) (dshift_ctx Gamma) (ty_subst1 F B) (snd t)).
  { (* On [α], [F] is the tube's first component. *)
    intros theta Hth; specialize (Hton theta Hth); cbn [ty_dsubst tm_dsubst] in Hton |- *.
    apply ocomp_proj in Hton as [H1 H2].
    pose proof (wf_ctx_dsubst theta _ HG1) as HGt; cbn [map cshift_ctx] in HGt.
    rewrite ty_dsubst_subst1.
    destruct (ocompfam_stage _ _ _ theta Hfam HGt) as (_ & HBt & Heq).
    apply ocomp_conv with (ty_subst1 (fst (tm_dsubst theta t)) (ty_dsubst theta B));
      [exact HGt | exact (proj2 (ocompty_wf _ _ (HBt _ H1))) |
       exact (proj2 (ocompty_wf _ _ (HBt _ (ocomp_dsubst theta _ _ _ HF)))) | | exact H2].
    apply Heq; [exact H1 | exact (ocomp_dsubst theta _ _ _ HF) |].
    pose proof (fill_tube _ _ _ _ _ _ _ _ HK1) as Ht; cbn [cshift_ctx map] in Ht.
    pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ Ht theta) as Ht'.
    apply E_sym, (tm_eq_cof_le _ _ _ _ _ _ Ht'); intros c [<- | []]; exact Hth. }
  assert (Hb2' : ocomp Gamma (ty_dsubst1 r (ty_subst1 F B)) (snd b)).
  { (* At [r], [F] is the [com] from [r] to [r], the base's first
       component. *)
    unfold F; rewrite ty_dsubst1_subst1, fill_dsubst1.
    assert (HK1r : kan_ok [] Gamma A r r a (fst t) (fst b)) by exact HK1.
    pose proof (ocompfam_stage _ _ _ (dscons r dvar) Hfam) as Hr0;
      rewrite dctx_dscons_dshift, dctx_id in Hr0.
    destruct (Hr0 HG) as (_ & HBr0 & Heq); fold (ty_dsubst1 r A) (ty_dsubst1 r B) in HBr0, Heq.
    pose proof (E_com_refl _ _ _ _ _ _ _ _ (has_ty_kan _ _ _ _ _ _ _ _ HK1r)
      (Entailment.E_refl _ r)) as Hrefl.
    pose proof (IHA A (le_n _) Gamma r r a (fst t) (fst b) HG HK1r HA Hon1 Hb1) as Hc.
    apply ocomp_conv with (ty_subst1 (fst b) (ty_dsubst1 r B));
      [exact HG | exact (proj2 (ocompty_wf _ _ (HBr0 _ Hb1))) |
       exact (proj2 (ocompty_wf _ _ (HBr0 _ Hc))) | | exact Hb2].
    apply Heq; [exact Hb1 | exact Hc | apply E_sym, Hrefl]. }
  pose proof (IHB (ty_subst1 F B) ltac:(rewrite ty_size_subst1; lia) Gamma r r' a
    (snd t) (snd b) HG (kan_ok_sigma_snd _ _ _ _ _ _ _ _ _ HG HK) (HBf _ HF) Hon2 Hb2') as Hsnd.
  unfold F in Hsnd; rewrite ty_dsubst1_subst1, fill_dsubst1 in Hsnd.
  pose proof (HBreq _ _ Hfst Hc1 Hf) as HBe.
  apply ocomp_tm_eq with (com (ty_subst1 F B) r r' a (snd t) (snd b)).
  - exact (HBr _ Hfst).
  - exact (ocomp_conv _ _ _ _ HG (proj2 (ocompty_wf _ _ (HBr _ Hc1)))
      (proj2 (ocompty_wf _ _ (HBr _ Hfst))) (TE_sym _ _ _ _ HBe) Hsnd).
  - apply E_conv with (ty_subst1 (com A r r' a (fst t) (fst b)) (ty_dsubst1 r' B));
      [| exact (TE_sym _ _ _ _ HBe)].
    apply E_sym, com_sigma_snd; assumption.
  - exact (T_snd _ _ _ _ _ Hcs).
Qed.

(** * [com] at a Σ type *)

(** From [com] at the types no larger than either component, as the
    fiber of an equivalence needs (OpenFiber.v), whose path component
    is no smaller than the Glue type that composes in it. *)
Theorem kan_comp_sigma_parts A B :
  (forall C, ty_size C <= ty_size A -> kan_comp C) ->
  (forall C, ty_size C <= ty_size B -> kan_comp C) -> kan_comp (TSigma A B).
Proof.
  intros IHA IHB Gamma r r' a t b HG HK HtyA Hton Hb.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  (* A Σ type: [com] is [com_sigma], whose components the lemma above
     makes computable at every stage. *)
  pose proof (ocompty_dsubst (dscons r' dvar) _ _ HtyA) as HtyR.
  rewrite dctx_dscons_dshift, dctx_id in HtyR.
  apply ocomp_tm_eq with (com_sigma A B r r' a t b);
    [exact HtyR | | apply E_sym, E_com_sigma, Hcom | exact Hcom].
  pose proof (has_ty_com_sigma _ _ _ _ _ _ _ _ _ HG HK) as Hcs.
  unfold ty_dsubst1 in Hcs |- *; cbn [ty_dsubst] in Hcs |- *.
  apply ocomp_sigma; split; [exact Hcs |]; intros rho.
  rewrite tm_dsubst_com_sigma.
  pose proof (kan_ok_dsubst rho _ _ _ _ _ _ _ _ HK) as Kr; cbn [map ty_dsubst] in Kr.
  pose proof (ocomp_on_dsubst _ _ _ _ (dup rho) Hton) as Hr.
  rewrite csubst_up_shift, <- dshift_ctx_dsubst in Hr.
  pose proof (ocompty_dsubst (dup rho) _ _ HtyA) as Hty; rewrite <- dshift_ctx_dsubst in Hty.
  pose proof (ocomp_dsubst rho _ _ _ Hb) as Hbr.
  cbn [ty_dsubst] in Hr, Hty.
  assert (Hc : forall s C, ty_dsubst rho (ty_dsubst (dscons s dvar) C)
                         = ty_dsubst1 (dsubst rho s) (ty_dsubst (dup rho) C))
    by (intros s C; rewrite ty_dsubst1_dup, ty_dsubst_comp; apply ty_dsubst_ext;
        intros [|n]; reflexivity).
  unfold ty_dsubst1 at 1 in Hbr; rewrite Hc in Hbr; rewrite !Hc.
  apply com_sigma_ocomp; [| | apply wf_ctx_dsubst, HG | exact Kr | exact Hty | exact Hr | exact Hbr].
  - intros C HC; apply IHA; rewrite ty_size_dsubst in HC; exact HC.
  - intros C HC; apply IHB; rewrite ty_size_dsubst in HC; exact HC.
Qed.

Corollary kan_comp_sigma A B :
  (forall C, ty_size C < ty_size (TSigma A B) -> kan_comp C) -> kan_comp (TSigma A B).
Proof.
  intros IH; apply kan_comp_sigma_parts; intros C HC; apply IH; cbn [ty_size]; lia.
Qed.
