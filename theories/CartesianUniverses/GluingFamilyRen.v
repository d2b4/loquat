(** C4's gluing family (Gluing.v) is closed under renaming of term
    variables into a well-formed context: a derivation at an environment
    gives one at its renaming, whose relations hold of the renamed types
    and terms. Part (n4b) of C4's Norm (docs/plans/c4-norm.md).

    The parts of a Π or Σ type are renamed in their own quantifier, by
    composing (GluingPairRen.v). Those of a path or Glue type have none,
    and the family's derivations hold relations as indices, so the renamed
    parts are given as total relations (GluingTotal.v).

    Source: Written here, following C3's GluingRenaming.v and
    GluingTypesRen.v (CartesianCircle); the total relations stand in for
    a choice of derivations, which C3's relation has no need of.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingPairRen,
    CartesianUniverses.GluingLevels, CartesianUniverses.GluingFamilyMove,
    CartesianUniverses.NbeRenLaws, CartesianUniverses.NbeExtReadings,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.NbeRegular,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.NbeCtx,
    CartesianUniverses.ComGlueLaws, CartesianUniverses.Renaming,
    CartesianUniverses.ContextLaws, CartesianUniverses.SyntaxLaws,
    CartesianUniverses.DimStability, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingPairRen GluingLevels.
From Loquat.CartesianUniverses Require Import GluingFamilyMove NbeRenLaws NbeExtReadings
  NbeShiftLaws NbeRegular NbeSubstWk NbeCtx ComGlueLaws Renaming ContextLaws SyntaxLaws DimStability.
Import ListNotations.

Section Family.
  Variables (l : nat) (G : nat -> ty -> cenv -> stage -> gtype).
  Hypothesis Gext : forall j, j < l -> forall A rho rho' delta delta' Gamma T,
    cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
    G j A rho delta Gamma T -> G j A rho' delta' Gamma T.
  Hypothesis Gren : forall j, j < l -> forall A rho delta Gamma Delta T xi,
    cereg rho -> ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
    G j A rho delta Gamma T -> G j A (cenv_ren xi rho) delta Delta (ty_ren xi T).

  Theorem glu_ren A rho delta P E : glu_ l G A rho delta P E -> cereg rho -> forall xi,
    exists P' E', glu_ l G A (cenv_ren xi rho) delta P' E' /\ glu_renames xi P E P' E'.
  Proof.
    induction 1 as
      [ rho delta P E HP HE | rho delta P E HP HE | j rho delta P E Hj HP HE
      | A B rho delta PA EA PB EB P E HA IHA HB IHB HP HE
      | A B rho delta PA EA PB EB P E HA IHA HB IHB HP HE
      | A a0 a1 rho delta PA EA P E HA IHA HP HE
      | a T f B rho delta PB EB PT ET PF EF P E Hoff HB IHB HT IHT HF IHF HP HE
      | a T f B rho delta P E Hon HT IHT | t rho delta A1 delta1 P E Hc HD IHD
      | t rho delta e P E Hn HP HE ];
      intros Gr xi; assert (Gx := cereg_ren xi _ Gr).
    (* bool *)
    - do 2 eexists; split; [apply glu_bool; [apply gty_same_refl | apply gtm_same_refl] |].
      intros Gamma Delta Hxi HD; split.
      + intros T H; apply HP in H; exact (tyof_ren _ _ _ _ _ _ _ Hxi HD H).
      + intros T u c H; apply HE in H; destruct H as [Hb Hn].
        exact (conj (gbase_ren _ _ _ _ _ _ _ _ _ Hxi HD Hb) (gnf_ren _ _ _ _ _ _ Hxi HD Hn)).
    (* the circle *)
    - do 2 eexists; split; [apply glu_s1; [apply gty_same_refl | apply gtm_same_refl] |].
      intros Gamma Delta Hxi HD; split.
      + intros T H; apply HP in H; exact (tyof_ren _ _ _ _ _ _ _ Hxi HD H).
      + intros T u c H; apply HE in H; destruct H as [Hb Hn].
        exact (conj (gbase_ren _ _ _ _ _ _ _ _ _ Hxi HD Hb) (gs1_ren _ _ _ Hn _ _ Hxi HD)).
    (* universes *)
    - do 2 eexists; split; [apply glu_univ; [exact Hj | apply gty_same_refl | apply gtm_same_refl] |].
      intros Gamma Delta Hxi HD; split.
      + intros T H; apply HP in H; exact (tyof_ren _ _ _ _ _ _ _ Hxi HD H).
      + intros T u c H; apply HE in H.
        exact (guniv_ren l G Gext Gren _ _ _ _ _ _ _ _ _ Hj Hxi HD H).
    (* Π *)
    - exact (glu_pi_ren l G Gext xi _ _ _ _ _ _ _ _ _ _ Gr HA HB HP HE).
    (* Σ *)
    - exact (glu_sigma_ren l G Gext xi _ _ _ _ _ _ _ _ _ _ Gr HA HB (IHA _ dvar (cereg_ren _ _ (cereg_shift _ _ Gr)) xi) HP HE).
    (* paths *)
    - assert (Gs := fun s => cereg_shift s _ Gr).
      assert (Gsx := fun s => cereg_shift s _ Gx).
      set (PA2 s r := gtot l G A (cenv_shift s (cenv_ren xi rho)) (dscons r (dcomp s delta))).
      set (EA2 s r := etot l G A (cenv_shift s (cenv_ren xi rho)) (dscons r (dcomp s delta))).
      assert (FA : forall s r, glu_ l G A (cenv_shift s (cenv_ren xi rho)) (dscons r (dcomp s delta)) (PA2 s r) (EA2 s r)).
      { intros s r; destruct (IHA s r (Gs s) xi) as (P1 & E1 & D1 & _); exact (glu_total l G Gext _ _ _ _ _ D1 (Gsx s)). }
      assert (LA : forall s r, glu_renames xi (PA s r) (EA s r) (PA2 s r) (EA2 s r)).
      { intros s r; destruct (IHA s r (Gs s) xi) as (P1 & E1 & D1 & L1); exact (glu_renames_tot l G _ _ _ _ _ _ _ _ D1 L1). }
      assert (Mv : forall Gamma Delta T1 t0 t1, ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
        gpath_parts a0 a1 rho delta PA EA Gamma T1 t0 t1 ->
        gpath_parts a0 a1 (cenv_ren xi rho) delta PA2 EA2 Delta (ty_ren xi T1) (tm_ren xi t0) (tm_ren xi t1)).
      { intros Gamma Delta T1 t0 t1 Hxi HD (H1 & H2 & H3); split; [| split].
        - intros s r; rewrite ty_dsubst_ren.
          exact (proj1 (LA s r _ _ (ren_ok_dsubst _ _ _ _ Hxi) (wf_ctx_dsubst _ _ HD)) _ (H1 s r)).
        - unfold ty_dsubst1 in *; rewrite ty_dsubst_ren.
          exact (glu_tm_eq l G Gext _ _ _ _ _ _ _ _ _ _ (FA dvar d0) (Gsx dvar) (creg_eval _ _ _ Gx)
            (comp_eq_ren_eval _ _ _ _) (proj2 (LA dvar d0 _ _ Hxi HD) _ _ _ H2)).
        - unfold ty_dsubst1 in *; rewrite ty_dsubst_ren.
          exact (glu_tm_eq l G Gext _ _ _ _ _ _ _ _ _ _ (FA dvar d1) (Gsx dvar) (creg_eval _ _ _ Gx)
            (comp_eq_ren_eval _ _ _ _) (proj2 (LA dvar d1 _ _ Hxi HD) _ _ _ H3)). }
      exists (gpath_ty A a0 a1 (cenv_ren xi rho) delta PA2 EA2).
      exists (gpath_tm A a0 a1 (cenv_ren xi rho) delta PA2 EA2).
      split; [exact (glu_path _ _ _ _ _ _ _ _ _ _ _ FA (gty_same_refl _) (gtm_same_refl _)) |].
      intros Gamma Delta Hxi HD; split.
      + intros T H; apply HP in H; destruct H as (Ht & T1 & t0 & t1 & E1 & Hp).
        split; [exact (tyof_ren _ _ _ _ _ _ _ Hxi HD Ht) |].
        exists (ty_ren xi T1), (tm_ren xi t0), (tm_ren xi t1); split;
          [exact (ty_eq_ren _ _ _ _ _ _ Hxi HD E1) | exact (Mv _ _ _ _ _ Hxi HD Hp)].
      + intros T u c H; apply HE in H; destruct H as (Hb & T1 & t0 & t1 & E1 & Hp & H).
        pose proof (proj1 Hb) as Rc.
        split; [exact (gbase_ren _ _ _ _ _ _ _ _ _ Hxi HD Hb) |].
        exists (ty_ren xi T1), (tm_ren xi t0), (tm_ren xi t1); split; [exact (ty_eq_ren _ _ _ _ _ _ Hxi HD E1) |].
        split; [exact (Mv _ _ _ _ _ Hxi HD Hp) |].
        intros r; unfold ty_dsubst1 in *; rewrite ty_dsubst_ren.
        exact (glu_tm_eq l G Gext _ _ _ _ _ _ _ _ _ _ (FA dvar r) (Gsx dvar) (creg_papp _ _ (creg_ren _ _ Rc))
          (comp_eq_ren_papp _ _ _) (proj2 (LA dvar r _ _ Hxi HD) _ _ _ (H r))).
    (* a Glue type off its cofibration *)
    - assert (Gs := fun s => cereg_shift s _ Gr).
      assert (Gsx := fun s => cereg_shift s _ Gx).
      set (PB2 s := gtot l G B (cenv_shift s (cenv_ren xi rho)) (dcomp s delta)).
      set (EB2 s := etot l G B (cenv_shift s (cenv_ren xi rho)) (dcomp s delta)).
      assert (DB : forall s, glu_ l G B (cenv_shift s (cenv_ren xi rho)) (dcomp s delta) (PB2 s) (EB2 s)).
      { intros s; destruct (IHB s (Gs s) xi) as (P1 & E1 & D1 & _); exact (glu_total l G Gext _ _ _ _ _ D1 (Gsx s)). }
      assert (LB : forall s, glu_renames xi (PB s) (EB s) (PB2 s) (EB2 s)).
      { intros s; destruct (IHB s (Gs s) xi) as (P1 & E1 & D1 & L1); exact (glu_renames_tot l G _ _ _ _ _ _ _ _ D1 L1). }
      set (PT2 s := gtot l G T (cenv_shift s (cenv_ren xi rho)) (dcomp s delta)).
      set (ET2 s := etot l G T (cenv_shift s (cenv_ren xi rho)) (dcomp s delta)).
      set (PF2 s := gtot l G (equiv T B) (cenv_shift s (cenv_ren xi rho)) (dcomp s delta)).
      set (EF2 s := etot l G (equiv T B) (cenv_shift s (cenv_ren xi rho)) (dcomp s delta)).
      assert (FT : forall s, decide [] (csubst (dcomp s delta) a) = true ->
        glu_ l G T (cenv_shift s (cenv_ren xi rho)) (dcomp s delta) (PT2 s) (ET2 s)).
      { intros s Hs; destruct (IHT s Hs (Gs s) xi) as (P1 & E1 & D1 & _); exact (glu_total l G Gext _ _ _ _ _ D1 (Gsx s)). }
      assert (FF : forall s, decide [] (csubst (dcomp s delta) a) = true ->
        glu_ l G (equiv T B) (cenv_shift s (cenv_ren xi rho)) (dcomp s delta) (PF2 s) (EF2 s)).
      { intros s Hs; destruct (IHF s Hs (Gs s) xi) as (P1 & E1 & D1 & _); exact (glu_total l G Gext _ _ _ _ _ D1 (Gsx s)). }
      assert (LT : forall s, decide [] (csubst (dcomp s delta) a) = true ->
        glu_renames xi (PT s) (ET s) (PT2 s) (ET2 s)).
      { intros s Hs; destruct (IHT s Hs (Gs s) xi) as (P1 & E1 & D1 & L1); exact (glu_renames_tot l G _ _ _ _ _ _ _ _ D1 L1). }
      assert (LF : forall s, decide [] (csubst (dcomp s delta) a) = true ->
        glu_renames xi (PF s) (EF s) (PF2 s) (EF2 s)).
      { intros s Hs; destruct (IHF s Hs (Gs s) xi) as (P1 & E1 & D1 & L1); exact (glu_renames_tot l G _ _ _ _ _ _ _ _ D1 L1). }
      assert (Mv : forall Gamma Delta a' T' f' B', ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
        gglue_parts a T f B rho delta PB PT EF Gamma a' T' f' B' ->
        gglue_parts a T f B (cenv_ren xi rho) delta PB2 PT2 EF2 Delta a' (ty_ren xi T') (tm_ren xi f') (ty_ren xi B')).
      { intros Gamma Delta a' T' f' B' Hxi HD (Ha1 & Ha2 & H1 & H2); split; [exact Ha1 | split; [exact Ha2 | split]].
        { intros s; rewrite ty_dsubst_ren.
          exact (proj1 (LB s _ _ (ren_ok_dsubst _ _ _ _ Hxi) (wf_ctx_dsubst _ _ HD)) _ (H1 s)). }
        intros s Hs; destruct (H2 s Hs) as (H3 & H4 & H5 & H6).
        assert (Hx := ren_ok_dsubst s _ _ _ Hxi); assert (HDs := wf_ctx_dsubst s _ HD).
        rewrite <- ty_ren_fun, <- ty_ren_equiv; change (fst (tm_ren xi f')) with (tm_ren xi (fst f'));
          rewrite !ty_dsubst_ren, !tm_dsubst_ren; split; [| split; [| split]].
        - exact (proj1 (LT s Hs _ _ Hx HDs) _ H3).
        - exact (glu_tm_eq l G Gext _ _ _ _ _ _ _ _ _ _ (FF s Hs) (Gsx s) (creg_eval _ _ _ (Gsx s))
            (comp_eq_ren_eval _ _ _ _) (proj2 (LF s Hs _ _ Hx HDs) _ _ _ H4)).
        - exact (gfun_tie_ren _ _ _ _ _ _ _ _ _ _ (Gs s) Hx H5).
        - exact (gequiv_nf_ren _ _ _ _ _ _ _ _ _ _ Hx HDs H6). }
      exists (gglue_ty a T f B (cenv_ren xi rho) delta PB2 PT2 EF2).
      exists (gglue_tm a T f B (cenv_ren xi rho) delta PB2 EB2 PT2 EF2).
      split; [exact (glu_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hoff DB FT FF (gty_same_refl _) (gtm_same_refl _)) |].
      intros Gamma Delta Hxi HD; split.
      + intros X H; apply HP in H; destruct H as (Ht & a' & T' & f' & B' & E1 & Hp).
        split; [exact (tyof_ren _ _ _ _ _ _ _ Hxi HD Ht) |].
        exists a', (ty_ren xi T'), (tm_ren xi f'), (ty_ren xi B'); split;
          [exact (ty_eq_ren _ _ _ _ _ _ Hxi HD E1) | exact (Mv _ _ _ _ _ _ Hxi HD Hp)].
      + intros X u c H; apply HE in H; destruct H as (Hb & a' & T' & f' & B' & E1 & Hp & H).
        pose proof (proj1 Hb) as Rc.
        split; [exact (gbase_ren _ _ _ _ _ _ _ _ _ Hxi HD Hb) |].
        exists a', (ty_ren xi T'), (tm_ren xi f'), (ty_ren xi B'); split; [exact (ty_eq_ren _ _ _ _ _ _ Hxi HD E1) |].
        split; [exact (Mv _ _ _ _ _ _ Hxi HD Hp) |].
        exact (glu_tm_eq l G Gext _ _ _ _ _ _ _ _ _ _ (DB dvar) (Gsx dvar) (creg_unglue _ _ _ _ _ (creg_eval _ _ _ Gx) (creg_ren _ _ Rc))
          (comp_eq_ren_unglue _ _ _ _ _ _) (proj2 (LB dvar _ _ Hxi HD) _ _ _ H)).
    (* a Glue type on its cofibration *)
    - destruct (IHT Gr xi) as (P1 & E1 & D1 & L1).
      exists P1, E1; split; [apply glu_glue_on; [exact Hon | exact D1] | exact L1].
    (* a code *)
    - assert (Rt := creg_eval t _ delta Gr).
      assert (Ee := comp_eq_ren_eval xi t rho delta).
      destruct (ccode_ext _ _ _ _ _ Ee (proj2 (ccode_ren _ _ _ _ _) Hc)) as (delta2 & Hc2 & S).
      destruct (IHD (cereg_code _ _ Rt) xi) as (P1 & E1 & D1 & L1).
      exists P1, E1; split; [| exact L1].
      apply (glu_el _ _ _ _ _ A1 delta2 _ _ Hc2).
      refine (glu_move l G Gext _ _ _ _ _ D1 (cereg_ren _ _ (cereg_code _ _ Rt)) _ _
        (cereg_code _ _ (creg_eval _ _ _ Gx)) _ S).
      exact (ceenv_trans _ _ _ (ceenv_sym _ _ (ceenv_code_ren _ _ _)) (ceenv_code _ _ _ Ee)).
    (* a neutral code *)
    - do 2 eexists; split.
      + apply (glu_ne _ _ _ _ _ (tm_ren xi e));
          [exact (ccne_ext _ _ _ _ (comp_eq_ren_eval _ _ _ _) (ccne_ren _ _ _ _ Hn))
          | apply gty_same_refl | apply gtm_same_refl].
      + intros Gamma Delta Hxi HD; split.
        * intros T H; apply HP in H; exact (tyof_ren _ _ _ _ _ _ _ Hxi HD H).
        * intros T u c H; apply HE in H; destruct H as [Hb Hn'].
          exact (conj (gbase_ren _ _ _ _ _ _ _ _ _ Hxi HD Hb) (gnf_ren _ _ _ _ _ _ Hxi HD Hn')).
  Qed.
End Family.

(** * The levels *)

Lemma gels_ren l : forall j A rho delta Gamma Delta T xi,
  cereg rho -> ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  gels l j A rho delta Gamma T -> gels l j A (cenv_ren xi rho) delta Delta (ty_ren xi T).
Proof.
  induction l as [| l IH]; intros j A rho delta Gamma Delta T xi Gr Hxi HD; cbn; [intros [] |].
  destruct (Nat.eqb j l); [| apply IH; assumption].
  intros (P & E & D & H).
  destruct (glu_ren l (gels l) (fun k _ => gels_ext l k) (fun k _ => IH k) _ _ _ _ _ D Gr xi)
    as (P' & E' & D' & L).
  exists P', E'; exact (conj D' (proj1 (L _ _ Hxi HD) _ H)).
Qed.

Theorem glu_ren_lvl l xi A rho delta P E : glu l A rho delta P E -> cereg rho ->
  exists P' E', glu l A (cenv_ren xi rho) delta P' E' /\ glu_renames xi P E P' E'.
Proof.
  intros D Gr.
  exact (glu_ren l (gels l) (fun k _ => gels_ext l k) (fun k _ => gels_ren l k) _ _ _ _ _ D Gr xi).
Qed.

(** * [gl] and [gty] under a renaming *)

Theorem gl_ren l xi A rho delta Gamma Delta T u c : cereg rho ->
  ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  gl l A rho delta Gamma T u c ->
  gl l A (cenv_ren xi rho) delta Delta (ty_ren xi T) (tm_ren xi u) (cren xi c).
Proof.
  intros Gr Hxi HD H sigma; destruct (H sigma) as (P & E & D & He).
  destruct (glu_ren_lvl l xi _ _ _ _ _ D (cereg_shift _ _ Gr)) as (P' & E' & D' & L).
  exists P', E'; split; [exact D' |].
  rewrite ty_dsubst_ren, tm_dsubst_ren.
  exact (proj2 (L _ _ (ren_ok_dsubst _ _ _ _ Hxi) (wf_ctx_dsubst _ _ HD)) _ _ _ He).
Qed.

Theorem gty_ren l xi A rho delta Gamma Delta T : cereg rho ->
  ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  gty l A rho delta Gamma T -> gty l A (cenv_ren xi rho) delta Delta (ty_ren xi T).
Proof.
  intros Gr Hxi HD H sigma; destruct (H sigma) as (P & E & D & He).
  destruct (glu_ren_lvl l xi _ _ _ _ _ D (cereg_shift _ _ Gr)) as (P' & E' & D' & L).
  exists P', E'; split; [exact D' |].
  rewrite ty_dsubst_ren.
  exact (proj1 (L _ _ (ren_ok_dsubst _ _ _ _ Hxi) (wf_ctx_dsubst _ _ HD)) _ He).
Qed.

(** * Examples *)

(** [true], glued at [bool], stays glued under a weakening. *)
Example gl_true_ren l :
  gl l TBool (cenv_ren S (fun _ _ _ => RBot)) dvar [TBool] TBool ttrue (cren S (fun _ _ => RNf ttrue)).
Proof.
  apply (gl_ren l S _ _ _ [] [TBool] TBool ttrue).
  - intros k; split; [intros m m' _ s; apply rle_refl | intros m s s' _; reflexivity].
  - intros n T Hn; inversion Hn.
  - apply C_cons; [apply C_nil | apply W_bool, C_nil].
  - apply gl_true.
Qed.
