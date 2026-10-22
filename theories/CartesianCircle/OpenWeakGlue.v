(** Computability of weak glue and of the incoherent composition of
    C3's Glue types: [wglue (α ↦ h) (b) (β ↦ g)] is computable when [h]
    is computable in the fiber where [α] holds, [b] is computable, and
    [g] is computable in the Glue type where [β] holds; and the
    incoherent composition [icom_glue] of a computable tube and base is
    computable, given [com] at the types smaller than the Glue type.

    Source: Written here, following C2's OpenWeakGlue.v
    (CartesianGlue), whose statements and proofs hold unchanged over
    C3's judgments, for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.11 ([wglue] and [icom],
    pp. 448–449), with the computability predicates of Huber,
    Canonicity for Cubical Type Theory, arXiv 1607.04156v2, §3.

    System: CartesianCircle. Layer: semantic metatheory.
    Dependencies: CartesianCircle.OpenFiber, CartesianCircle.ComGlueTyping,
    CartesianCircle.ComGlueLaws, CartesianInterval.Stability,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Stability Decision.
From Loquat.CartesianCircle Require Export OpenFiber ComGlueTyping.
From Loquat.CartesianCircle Require Import ComGlueLaws.
Import ListNotations.

(** * Two systems of a weakened line *)

(** [unglue] of a term computable where [c] holds. *)
Lemma ocomp_on_unglue c Gamma a T f B g :
  ocompty Gamma (TGlue a T f B) -> ocomp_on c Gamma (TGlue a T f B) g ->
  ocomp_on c Gamma B (unglue a f g).
Proof.
  intros HA Hg rho Hr; destruct (ocompty_wf _ _ HA) as [_ Hw].
  destruct (wf_glue_inv _ _ _ _ _ _ Hw) as (_ & _ & Hf).
  pose proof (ocompty_dsubst rho _ _ HA) as HAr; cbn [ty_dsubst] in HAr.
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Hf rho) as Hfr.
  cbn [map] in Hfr; rewrite ty_dsubst_equiv in Hfr.
  specialize (Hg rho Hr); cbn [ty_dsubst] in Hg; cbn [tm_dsubst].
  exact (ocomp_unglue_any _ _ _ _ _ _ HAr Hg Hfr).
Qed.

(** A path computable where [a] holds, applied to the fresh dimension
    of the weakened line. *)
Lemma ocomp_on_papp_shift a Gamma A p :
  (forall rho, entails [] (csubst rho a) -> exists x y,
     ocomp (dctx rho Gamma) (TPath (ty_dshift (ty_dsubst rho A)) x y) (tm_dsubst rho p)) ->
  ocomp_on (cshift a) (dshift_ctx Gamma) (ty_dshift A) (papp (tm_dshift p) (dvar 0)).
Proof.
  intros H theta Hth; set (nu := fun n => dsubst theta (dshift n)).
  unfold cshift in Hth; rewrite csubst_comp in Hth; fold nu in Hth.
  destruct (H nu Hth) as (x & y & Hp).
  apply ocomp_path in Hp as [_ Hp]; specialize (Hp dvar (dsubst theta (dvar 0))).
  rewrite dctx_id, tm_dsubst_id, ty_dsubst_dscons_dshift, ty_dsubst_id in Hp.
  rewrite <- dctx_dshift, dctx_comp; unfold ty_dshift; rewrite ty_dsubst_comp; fold nu.
  cbn [tm_dsubst]; unfold tm_dshift; rewrite tm_dsubst_comp; fold nu; exact Hp.
Qed.

(** * Weak glue *)

Theorem ocomp_wglue Gamma a T f B h b c g :
  kan_comp (ty_dshift B) -> ocompty Gamma (TGlue a T f B) ->
  has_ty [a] Gamma h (hfiber T B (equiv_fun f) b) -> has_ty [] Gamma b B ->
  has_ty [c] Gamma g (TGlue a T f B) -> tm_eq [c] Gamma (unglue a f g) b B ->
  tm_eq [c; a] Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) b) ->
  ocomp_on a Gamma (hfiber T B (equiv_fun f) b) h -> ocomp Gamma B b ->
  ocomp_on c Gamma (TGlue a T f B) g ->
  ocomp Gamma (TGlue a T f B) (wglue a f B h b c g).
Proof.
  intros HK HA Hh Hb Hg Ev Eh Hhc Hbc Hgc.
  destruct (proj1 (ocompty_glue _ _ _ _ _) HA) as (HG & Hw & HBc & _).
  pose proof (kan_ok_wglue _ _ _ _ _ _ _ _ _ _ Hw Hh Hb Hg Ev Eh) as Hk.
  pose proof (HBc dvar) as HB0; rewrite dctx_id, ty_dsubst_id in HB0.
  unfold wglue; apply ocomp_glue_intro;
    [exact HA | exact (T_fst _ _ _ _ _ Hh) | exact (wglue_fun_eq _ _ _ _ _ _ _ _ _ _ Hw Hh Hb Hg Ev Eh)
      | |].
  - (* Where [α] holds, the fiber's first component. *)
    intros rho Ha; specialize (Hhc rho Ha); rewrite ty_dsubst_hfiber in Hhc.
    unfold hfiber in Hhc; cbn [tm_dsubst]; exact (proj1 (ocomp_proj _ _ _ _ Hhc)).
  - (* The [com] in [B]: on [α] the fiber's path, on [β] the [unglue]. *)
    unfold hcom; pose proof (HK Gamma d1 d0 _ _ _ HG Hk) as H.
    rewrite !ty_dsubst1_shift in H; apply H; clear H; [exact (ocompty_dsubst dshift _ _ HB0) | |
      exact Hbc].
    change (cshift (cor a c)) with (cor (cshift a) (cshift c)).
    apply ocomp_on_split; [exact (ocompty_dsubst dshift _ _ HB0) | exact (proj1 (proj2 Hk)) | |].
    + apply ocomp_on_papp_shift; intros rho Ha; specialize (Hhc rho Ha).
      rewrite ty_dsubst_hfiber in Hhc; unfold hfiber in Hhc.
      apply ocomp_proj in Hhc as [_ Hs]; rewrite hfiber_path_ty in Hs.
      cbn [tm_dsubst]; eexists; eexists; exact Hs.
    + exact (ocomp_on_dsubst _ _ _ _ dshift (ocomp_on_unglue _ _ _ _ _ _ _ HA Hgc)).
Qed.

(** * The incoherent composition *)

(** By [ocomp_wglue]: the [com] [b'] of the [unglue]s is a [com] in
    [B]; the tube [g] is the tube at [r'] or the base; where [α] holds
    at [r'], [g]'s fiber is computable, and so is its extension by the
    contraction that the equivalence at [r'] gives, by [com] in the
    fiber. *)
Theorem ocomp_icom_glue Gamma a T f B r r' c t b :
  (forall C, ty_size C < ty_size (TGlue a T f B) -> kan_comp C) ->
  wf_ctx [] Gamma -> kan_ok [] Gamma (TGlue a T f B) r r' c t b ->
  ocompty (dshift_ctx Gamma) (TGlue a T f B) ->
  ocomp_on (cshift c) (dshift_ctx Gamma) (TGlue a T f B) t ->
  ocomp Gamma (ty_dsubst1 r (TGlue a T f B)) b ->
  ocomp Gamma (ty_dsubst1 r' (TGlue a T f B)) (icom_glue a T f B r r' c t b).
Proof.
  intros IH HG Hk HA Ht Hb.
  destruct (icom_glue_parts _ _ _ _ _ _ _ _ _ _ _ Hk) as (HkB & Hg & Eu & Hx).
  assert (Hst : forall s, ocompty Gamma (ty_dsubst1 s (TGlue a T f B))).
  { intros s; pose proof (ocompty_dsubst (dscons s dvar) _ _ HA) as H.
    now rewrite dctx_dscons_dshift, dctx_id in H. }
  pose proof (Hst r') as HA'; pose proof (Hst r) as HAr; clear Hst.
  assert (Edim : forall rho X, dsubst rho r = dsubst rho r' ->
    ty_dsubst rho (ty_dsubst1 r X) = ty_dsubst rho (ty_dsubst1 r' X)).
  { intros rho X Hr; unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext.
    intros [|n]; cbn; [exact Hr | reflexivity]. }
  pose proof (proj2 (ocompty_wf _ _ HAr)) as Hwr.
  change (ty_dsubst1 r (TGlue a T f B)) with
    (TGlue (csubst1 r a) (ty_dsubst1 r T) (tm_dsubst1 r f) (ty_dsubst1 r B)) in HAr, Hwr.
  change (ty_dsubst1 r' (TGlue a T f B)) with
    (TGlue (csubst1 r' a) (ty_dsubst1 r' T) (tm_dsubst1 r' f) (ty_dsubst1 r' B)) in HA' |- *.
  unfold icom_glue; cbv zeta.
  set (a' := csubst1 r' a) in *; set (f' := tm_dsubst1 r' f) in *;
    set (B' := ty_dsubst1 r' B) in *; set (T' := ty_dsubst1 r' T) in *.
  set (b' := com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)) in *.
  set (d := cor c (ceq r r')) in *; set (g := tsplit c (tm_dsubst1 r' t) (ceq r r') b) in *.
  set (A := hfiber T' B' (equiv_fun f') b') in *.
  destruct (proj1 (ocompty_glue _ _ _ _ _) HA) as (_ & _ & HBc & _).
  destruct (proj1 (ocompty_glue _ _ _ _ _) HA') as (_ & Hw' & HBc' & HTc').
  destruct (wf_glue_inv _ _ _ _ _ _ Hw') as (HB' & HT' & Hf').
  destruct (wf_glue_inv _ _ _ _ _ _ Hwr) as (_ & _ & Hfr).
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HkB) as Hb'.
  (* the composition [b'] of the [unglue]s, in [B] *)
  assert (Hb'c : ocomp Gamma B' b').
  { pose proof (HBc dvar) as HB0; rewrite dctx_id, ty_dsubst_id in HB0.
    apply (IH B ltac:(cbn [ty_size]; lia) _ _ _ _ _ _ HG HkB HB0).
    - exact (ocomp_on_unglue _ _ _ _ _ _ _ HA Ht).
    - exact (ocomp_unglue_any _ _ _ _ _ _ HAr Hb Hfr). }
  (* the tube [g], in the Glue type at [r'] *)
  assert (Hgc : ocomp_on d Gamma (TGlue a' T' f' B') g).
  { apply ocomp_on_split; [exact HA' | exact Hg | |].
    - pose proof (ocomp_on_dsubst _ _ _ _ (dscons r' dvar) Ht) as H.
      fold (csubst1 r' (cshift c)) in H; rewrite csubst1_shift, dctx_dscons_dshift, dctx_id in H.
      exact H.
    - intros rho Hr; cbn [csubst] in Hr; apply entails_nil_eq in Hr.
      change (TGlue a' T' f' B') with (ty_dsubst1 r' (TGlue a T f B)).
      rewrite <- (Edim rho _ Hr); exact (ocomp_dsubst rho _ _ _ Hb). }
  (* the fiber of [g], where [a'] and [d] hold *)
  assert (Hxs : forall sigma, entails [] (csubst sigma a') -> entails [] (csubst sigma d) ->
    ocomp (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma (glue_to_fiber a' f' g))).
  { intros sigma Ha Hd; unfold A; rewrite ty_dsubst_hfiber, tm_dsubst_glue_to_fiber.
    pose proof (ocompty_dsubst sigma _ _ HA') as HAs; cbn [ty_dsubst] in HAs.
    apply (ocomp_glue_to_fiber _ _ _ _ _ _ _ HAs Ha (Hgc sigma Hd) (ocomp_dsubst sigma _ _ _ Hb'c)).
    exact (tm_eq_inst _ _ _ _ _ sigma Eu (sat_cons _ _ _ (sat_nil _) Hd)). }
  (* its extension, where [a'] holds *)
  assert (HwA : wf_ty [a'] Gamma A)
    by (apply hfiber_wf; [exact HT' | eapply wf_ty_incl; [exact HB' | inc] |
        exact (T_fst _ _ _ _ _ Hf') | eapply has_ty_incl; [exact Hb' | inc]]).
  destruct (has_ty_contr_extend _ _ _ _ _ _ HwA
    (has_ty_equiv_contr _ _ _ _ _ _ Hf' (has_ty_incl [] [a'] _ _ _ Hb' ltac:(inc))) Hx)
    as [Hh Eh].
  apply ocomp_wglue; [| exact HA' | exact Hh | exact Hb' | exact Hg | exact Eu | exact Eh | |
    exact Hb'c | exact Hgc].
  - apply IH; unfold ty_dshift, B', ty_dsubst1; rewrite !ty_size_dsubst; cbn [ty_size]; lia.
  - intros rho Ha; rewrite tm_dsubst_contr_extend.
    destruct (HTc' rho Ha) as [HTr Hfr'].
    apply ocomp_contr_extend.
    + unfold A; rewrite ty_dsubst_hfiber; apply kan_comp_hfiber; intros C HC; apply IH.
      unfold T', B', ty_dsubst1 in HC; rewrite !ty_size_dsubst in HC; cbn [ty_size]; lia.
    + unfold A; rewrite ty_dsubst_hfiber.
      apply ocompty_hfiber; [exact HTr | exact (HBc' rho) | |
        exact (ocomp_dsubst rho _ _ _ Hb'c)].
      unfold equiv in Hfr'; exact (proj1 (ocomp_proj _ _ _ _ Hfr')).
    + unfold A; rewrite ty_dsubst_hfiber; cbn [tm_dsubst].
      exact (ocomp_equiv_contr _ _ _ _ _ (wf_ctx_dsubst rho _ HG) Hfr'
        (ocomp_dsubst rho _ _ _ Hb'c)).
    + pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Hx rho) as Hxr; cbn [map] in Hxr.
      apply (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hxr).
      intros e [<- | [<- | []]]; [apply E_hyp; now left |].
      apply (entails_weaken _ _ Ha); intros ? [].
    + intros theta Hth; rewrite dctx_comp, ty_dsubst_comp, tm_dsubst_comp.
      rewrite csubst_comp in Hth; apply Hxs; [| exact Hth].
      pose proof (entails_subst _ _ Ha theta) as H; cbn [map] in H; now rewrite csubst_comp in H.
Qed.
