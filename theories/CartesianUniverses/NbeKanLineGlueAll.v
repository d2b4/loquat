(** The Kan predicate of C4's completeness model at a Glue line valid
    at every substitution of dimensions ([ckv], NbeKanValid.v), given
    the predicate at the valid lines of its [T] and [B] there: the case
    at Glue types of the induction on the line that C3's
    NbeKanLineAll.v makes (C4's Norm, part (n3d8g7c3),
    docs/plans/c4-norm.md). On its cofibration the line is its [T]
    (NbeKanLineGlue.v); off it, against a Glue type,
    [ckan_at_glue_glue_valid] (NbeKanLineGlueOff.v) leaves the premises
    of the incoherent composition, which [ic_kan_widened]
    (NbeKanIcomKan.v) gives from the predicates at [B], at the constant
    lines at [B⟨r'/z⟩] and [T⟨r'/z⟩] (NbeKanLineConst.v), and the types
    at [r'] equal at every pair of environments reached.

    Source: Written here, following C3's NbeKanLineGlueAll.v
    (CartesianCircle), with C4's levels: the two Glue types' parts equal
    at the predicate's level ([csem_ty_lvl]) are a hypothesis, since
    [ckv] asks them at a level of its own, and so is the predicate off
    the cofibration against a decoding, which C4's [ckv] admits; the
    stage moves by [cteq_eenv] (NbeSemDsubst.v), as C4 has no
    [cteq_ext_iff]. C3's file follows C2's, unchanged; C2's is written
    here, following C1c's NbeKanLineAll.v (CartesianPiSigma), for the
    Glue types of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.11 (pp. 448–449), read in the completeness model of
    NbePer.v at judgment level (NbeSemJudg.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanLineConst, CartesianUniverses.NbeKanIcomKan,
    CartesianUniverses.NbeKanLineGlue, CartesianUniverses.NbeReach, CartesianUniverses.NbeSemDsubst,
    CartesianUniverses.NbeLineStage, CartesianUniverses.ContextLaws, CartesianUniverses.NbeKanValidDsubst,
    CartesianInterval.Decision, CartesianInterval.Entailment, CartesianInterval.InstanceLaws,
    CartesianInterval.Instances, CartesianInterval.Stability, CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Stages Entailment Stability.
From Loquat.CartesianInterval Require Instances InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeKanLineConst NbeKanIcomKan NbeKanLineGlue.
From Loquat.CartesianUniverses Require Import NbeReach NbeSemDsubst NbeLineStage ContextLaws NbeKanValidDsubst.
Import ListNotations.

(** * Instances of the dimensions *)

(** A line valid at every substitution of dimensions is valid, and so
    are its instances under two of them. *)
Lemma ckan_line_dvar psi Gamma l X X' :
  (forall zeta, ckan_line (map (csubst zeta) psi) (dctx zeta Gamma) l (ty_dsubst zeta X) (ty_dsubst zeta X')) ->
  ckan_line psi Gamma l X X'.
Proof.
  intros K; specialize (K dvar); rewrite map_csubst_id, dctx_id, !SyntaxLaws.ty_dsubst_id in K; exact K.
Qed.

Lemma ckan_line_comp psi Gamma l X X' :
  (forall zeta, ckan_line (map (csubst zeta) psi) (dctx zeta Gamma) l (ty_dsubst zeta X) (ty_dsubst zeta X')) ->
  forall zeta1 zeta2, ckan_line (map (csubst zeta2) (map (csubst zeta1) psi))
    (map (ty_dsubst zeta2) (dctx zeta1 Gamma)) l (ty_dsubst zeta2 (ty_dsubst zeta1 X))
    (ty_dsubst zeta2 (ty_dsubst zeta1 X')).
Proof.
  intros K zeta1 zeta2; rewrite !map_map, !SyntaxLaws.ty_dsubst_comp.
  rewrite (map_ext (fun a => csubst zeta2 (csubst zeta1 a)) (csubst (fun n => dsubst zeta2 (zeta1 n))))
    by (intros; apply csubst_comp).
  rewrite (map_ext (fun A => ty_dsubst zeta2 (ty_dsubst zeta1 A)) (ty_dsubst (fun n => dsubst zeta2 (zeta1 n))))
    by (intros; apply SyntaxLaws.ty_dsubst_comp).
  apply K.
Qed.

(** Dimensions equal at a stage are equal at the stages reached. *)
Lemma kreach_dim E E' D E1 E1' D1 r r1 : kreach E E' D E1 E1' D1 -> dsubst D r = dsubst D r1 ->
  dsubst D1 r = dsubst D1 r1.
Proof.
  intros K Er; induction K; [exact Er | |]; unfold dcomp; rewrite <- !dsubst_comp, IHK; reflexivity.
Qed.

(** * The types at a point *)

(** Types semantically equal are equal closures at their points [r]
    and [r1], equal at the stage. *)
Lemma cteq_point psi Gamma l A A' r r1 tau tau' E1 E1' D1 : cereg E1 -> cereg E1' ->
  dsubst D1 r = dsubst D1 r1 -> csem_ty_lvl psi Gamma l A A' ->
  Instances.sat (dscons (dsubst D1 r) D1) psi ->
  csub_per Gamma (dscons (dsubst D1 r) D1) tau E1 tau' E1' ->
  cteq l (ty_dsubst1 r (ty_subst tau A)) E1 D1 (ty_dsubst1 r1 (ty_subst tau' A')) E1' D1.
Proof.
  intros G1 G1' E HA Hs Ht; unfold ty_dsubst1; apply (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ G1 G1').
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 G1' G1 G1' (ceenv_refl _) _ (ceenv_refl _) _
    (HA _ _ _ _ _ Hs G1 G1' Ht)).
  - intros [| n]; reflexivity.
  - intros [| n]; [exact E | reflexivity].
Qed.

(** * The environments reached from a line *)

Section Reach.

Variables (phi : list cof) (Gamma : list ty) (delta : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (Hs : forall sigma x, Instances.sat (dscons x (dcomp sigma delta)) phi)
  (Ht : forall sigma x, csub_per Gamma (dscons x (dcomp sigma delta)) tau (cenv_shift sigma rho)
     tau' (cenv_shift sigma rho'))
  (HC : csem_ctx phi Gamma).

(** A line's hypotheses hold at the environments reached. *)
Lemma line_reach E1 E1' D1 : kreach rho rho' delta E1 E1' D1 ->
  (forall sigma x, Instances.sat (dscons x (dcomp sigma D1)) phi) /\
  (forall sigma x, csub_per Gamma (dscons x (dcomp sigma D1)) tau (cenv_shift sigma E1)
     tau' (cenv_shift sigma E1')).
Proof.
  intros K; induction K as [| xi s E1 E1' D1 K (Hs1 & Ht1) | s E1 E1' D1 K (Hs1 & Ht1)];
    [split; assumption | |]; destruct (kreach_reg _ _ _ _ _ _ G G' K) as (G1 & G1'); split.
  1, 3: intros sigma x;
    exact (InstanceLaws.sat_seq _ _ _ (dscons_seq _ _ _ (dcomp_assoc sigma s D1)) (Hs1 (dcomp sigma s) x)).
  - exact (csub_per_line_kripke _ _ _ _ _ _ xi s G1 G1'
      (fun s1 x => csem_ctx_csctx _ _ _ HC (Hs1 s1 x)) Ht1).
  - exact (csub_per_line_later _ _ _ _ _ _ G1 G1' Ht1 s).
Qed.

Lemma line_reach_point E1 E1' D1 x : kreach rho rho' delta E1 E1' D1 ->
  Instances.sat (dscons x D1) phi /\ csub_per Gamma (dscons x D1) tau E1 tau' E1'.
Proof.
  intros K; destruct (line_reach _ _ _ K) as (Hs1 & Ht1).
  destruct (kreach_reg _ _ _ _ _ _ G G' K) as (G1 & G1'); split.
  - exact (InstanceLaws.sat_seq _ _ _ (dscons_seq _ _ _ (dcomp_id_l D1)) (Hs1 dvar x)).
  - refine (csub_per_ext _ _ _ _ _ _ _ _ _ _ _ _ _ (ceenv_shift_dvar _ G1) (ceenv_shift_dvar _ G1')
      (dscons_seq _ _ _ (dcomp_id_l D1)) (Ht1 dvar x)); try assumption; apply cereg_shift; assumption.
Qed.

Lemma line_shift s :
  (forall sigma x, Instances.sat (dscons x (dcomp sigma (dcomp s delta))) phi) /\
  (forall sigma x, csub_per Gamma (dscons x (dcomp sigma (dcomp s delta))) tau
     (cenv_shift sigma (cenv_shift s rho)) tau' (cenv_shift sigma (cenv_shift s rho'))).
Proof. apply line_reach, kreach_shift, kreach_refl. Qed.

(** * The incoherent composition along a valid line *)

(** The premises of the incoherent composition for the widened tube
    hold along a line whose [T] and [B] are equal and Kan at every
    substitution of dimensions. *)
Theorem ic_kan_line l a T f B a' T' f' B' :
  csem_ty_lvl (a :: phi) Gamma l T T' -> csem_ty_lvl phi Gamma l B B' ->
  (forall zeta, ckan_line (map (csubst zeta) (a :: phi)) (dctx zeta Gamma) l (ty_dsubst zeta T)
     (ty_dsubst zeta T')) ->
  (forall zeta, ckan_line (map (csubst zeta) phi) (dctx zeta Gamma) l (ty_dsubst zeta B)
     (ty_dsubst zeta B')) ->
  forall r r1 r' r1' c c' t t' b b',
  ic_hyps l a (ty_subst tau T) (tm_subst tau f) (ty_subst tau B)
    a' (ty_subst tau' T') (tm_subst tau' f') (ty_subst tau' B') rho rho' delta
    r r1 r' r1' c c' t t' b b' ->
  ic_kan l a (ty_subst tau T) (tm_subst tau f) (ty_subst tau B)
    a' (ty_subst tau' T') (tm_subst tau' f') (ty_subst tau' B') rho rho' delta
    r r1 r' r1' (cor c (call a)) (cor c' (call a'))
    (tsplit (cshift c) t (cshift (call a)) (fill (ty_subst tau T) r c t b))
    (tsplit (cshift c') t' (cshift (call a')) (fill (ty_subst tau' T') r1 c' t' b')) b b'.
Proof.
  intros HT HB KT KB r r1 r' r1' c c' t t' b b' H.
  assert (Er : dsubst delta r' = dsubst delta r1') by exact (proj1 (proj2 (proj1 H))).
  assert (Es : forall s, dsubst (dcomp s delta) r' = dsubst (dcomp s delta) r1')
    by (intros s; unfold dcomp; rewrite <- !dsubst_comp, Er; reflexivity).
  assert (Ga : forall s, Semantics.sat (dcomp s delta) (csubst1 r' a) -> forall sigma,
    Instances.sat (dscons (dsubst (dcomp sigma (dcomp s delta)) r') (dcomp sigma (dcomp s delta))) (a :: phi)).
  { intros s Ha sigma; apply Instances.sat_cons; [exact (proj1 (line_shift s) sigma _) |].
    apply InstanceLaws.sat_entails_nil, Semantics.sat_csubst1, sat_later, Ha. }
  pose proof (fun s => cereg_shift s _ G) as Gs; pose proof (fun s => cereg_shift s _ G') as Gs'.
  apply (ic_kan_widened _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H).
  - exact (ckan_line_later_dup _ _ _ _ _ _ _ G G' Hs Ht _ _ _ _ (KT (dup dshift))).
  - intros s; exact (ckan_line_dvar _ _ _ _ _ KB _ _ _ _ _ (Gs s) (Gs' s) (proj1 (line_shift s))
      (proj2 (line_shift s))).
  - intros s; exact (ckan_const _ _ _ _ _ _ _ _ (Gs s) (Gs' s) (fun sigma => proj1 (line_shift s) sigma _)
      (fun sigma => proj2 (line_shift s) sigma _) _ _ _ _ (Es s) (KB (dconst r'))).
  - intros s; exact (ckan_const_dup _ _ _ _ _ _ _ _ (Gs s) (Gs' s) (fun sigma => proj1 (line_shift s) sigma _)
      (fun sigma => proj2 (line_shift s) sigma _) _ _ _ _ (Es s) (ckan_line_comp _ _ _ _ _ KB _ _)).
  - intros s Ha; exact (ckan_const _ _ _ _ _ _ _ _ (Gs s) (Gs' s) (Ga s Ha)
      (fun sigma => proj2 (line_shift s) sigma _) _ _ _ _ (Es s) (KT (dconst r'))).
  - intros s Ha; exact (ckan_const_dup _ _ _ _ _ _ _ _ (Gs s) (Gs' s) (Ga s Ha)
      (fun sigma => proj2 (line_shift s) sigma _) _ _ _ _ (Es s) (ckan_line_comp _ _ _ _ _ KT _ _)).
  - intros E1 E1' D1 K Ha; destruct (kreach_reg _ _ _ _ _ _ G G' K) as (G1 & G1').
    destruct (line_reach_point _ _ _ (dsubst D1 r') K) as (Hs1 & Ht1).
    apply (cteq_point (a :: phi) Gamma _ _ _ _ _ _ _ _ _ _ G1 G1' (kreach_dim _ _ _ _ _ _ _ _ K Er)
      HT); [| exact Ht1].
    exact (Instances.sat_cons _ _ _ Hs1 (InstanceLaws.sat_entails_nil _ _ (proj1 (Semantics.sat_csubst1 _ _ _) Ha))).
  - intros E1 E1' D1 K _; destruct (kreach_reg _ _ _ _ _ _ G G' K) as (G1 & G1').
    destruct (line_reach_point _ _ _ (dsubst D1 r') K) as (Hs1 & Ht1).
    exact (cteq_point phi Gamma _ _ _ _ _ _ _ _ _ _ G1 G1' (kreach_dim _ _ _ _ _ _ _ _ K Er)
      HB Hs1 Ht1).
Qed.

End Reach.

(** * The case at Glue types *)

(** On its cofibration under [a :: φ], a Glue line's [T] is valid with
    the decoding that is the head of the right side under [φ]. *)
Lemma ckv_glue_el phi Gamma a T f B A' t' :
  ckv phi Gamma (TGlue a T f B) A' -> ty_head_at phi A' = TEl t' -> cuniv_tm phi Gamma t' ->
  ckv (a :: phi) Gamma T T -> ckv (a :: phi) Gamma T (TEl t').
Proof.
  intros (HS & _) Hh Ht KT; apply (ckv_el_r _ _ _ _ t' KT); [| reflexivity | exact (cuniv_tm_le _ _ _ _ (cof_le_tl phi a) Ht)].
  pose proof (cof_le_tl phi a) as L.
  apply (csv_trans _ _ _ (TGlue a T f B)).
  - apply csv_sym, csv_glue_face; [| apply entails_head].
    exact (csv_le _ _ _ _ _ L (csv_wf_l _ _ _ _ HS)).
  - apply (csv_trans _ _ _ A'); [exact (csv_le _ _ _ _ _ L HS) |].
    rewrite <- Hh; exact (csv_le _ _ _ _ _ L (csv_head _ _ _ (csv_wf_r _ _ _ _ HS))).
Qed.

(** A valid Glue line is Kan where the valid lines of its [T] and [B]
    are at every substitution of dimensions, given its parts equal at
    the level and the predicate off its cofibration at a decoding. *)
Theorem ckan_line_glue phi Gamma l a T f B A' :
  ckv phi Gamma (TGlue a T f B) A' ->
  (forall zeta psi Delta X', ckv psi Delta (ty_dsubst zeta T) X' ->
     ckan_line psi Delta l (ty_dsubst zeta T) X') ->
  (forall zeta psi Delta X', ckv psi Delta (ty_dsubst zeta B) X' ->
     ckan_line psi Delta l (ty_dsubst zeta B) X') ->
  (forall a' T' f' B', decide phi a = false -> ty_head_at phi A' = TGlue a' T' f' B' ->
     csem_ty_lvl (a :: phi) Gamma l T T' /\ csem_ty_lvl phi Gamma l B B') ->
  (forall t', decide phi a = false -> ty_head_at phi A' = TEl t' ->
     forall delta tau rho tau' rho', cereg rho -> cereg rho' ->
     (forall sigma x, Instances.sat (dscons x (dcomp sigma delta)) phi) ->
     (forall sigma x, csub_per Gamma (dscons x (dcomp sigma delta)) tau (cenv_shift sigma rho)
        tau' (cenv_shift sigma rho')) ->
     decide nil (csubst delta (call a)) = false ->
     ckan_at l (ty_subst tau (TGlue a T f B)) (ty_subst tau' (TEl t')) rho rho' delta) ->
  ckan_line phi Gamma l (TGlue a T f B) A'.
Proof.
  intros HK IT IB HL HE.
  assert (IT0 : forall psi Delta X', ckv psi Delta T X' -> ckan_line psi Delta l T X').
  { intros psi Delta X' H; rewrite <- (SyntaxLaws.ty_dsubst_id T) in H |- *; exact (IT _ _ _ _ H). }
  apply (ckan_line_glue_cases _ _ _ _ _ _ _ _ HK); [| | | | exact HE].
  - intros Ha; apply IT0; destruct HK as (_ & K); cbn [ckv] in K; rewrite Ha in K; exact K.
  - intros a' T' f' B' Ha Hh; destruct HK as (_ & K); cbn [ckv] in K; rewrite Ha, Hh in K.
    exact (IT0 _ _ _ (proj1 (proj2 (proj2 K)))).
  - intros t' Ha Hh; pose proof HK as (_ & K); cbn [ckv] in K; rewrite Ha, Hh in K.
    apply IT0, (ckv_glue_el _ _ _ _ _ _ _ _ HK Hh (proj2 (proj2 (proj2 K))) (proj1 K)).
  - intros a' T' f' B' Ha Hh delta tau rho tau' rho' G G' Hs Ht _ _.
    destruct (HL _ _ _ _ Ha Hh) as (LT & LB); pose proof (proj1 (ckv_eq _ _ _ _ HK)) as HC.
    destruct HK as (_ & K); cbn [ckv] in K; rewrite Ha, Hh in K; destruct K as (E1 & E2 & HT & HB & Hf).
    pose proof (fun zeta => IT zeta _ _ _ (ckv_dsubst _ zeta _ _ _ HT)) as KT.
    pose proof (fun zeta => IB zeta _ _ _ (ckv_dsubst _ zeta _ _ _ HB)) as KB.
    apply (ckan_at_glue_glue_valid phi Gamma _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' Hs Ht E1 E2 LB).
    + specialize (Hf dvar); rewrite map_csubst_id, dctx_id, !SyntaxLaws.tm_dsubst_id,
        SyntaxLaws.ty_dsubst_id in Hf; exact Hf.
    + exact (ckan_line_dvar _ _ _ _ _ KT).
    + exact (KT (dup dshift)).
    + exact (ic_kan_line _ _ _ _ _ _ _ G G' Hs Ht HC _ _ _ _ _ _ _ _ _ LT LB KT KB).
    + intros s _; destruct (line_shift _ _ _ _ _ _ _ G G' Hs Ht HC s) as (Hs1 & Ht1).
      exact (ic_kan_line _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') Hs1 Ht1 HC
        _ _ _ _ _ _ _ _ _ LT LB KT KB).
Qed.
