(** The premises of the fiber's extension that the tubes give, for the
    incoherent composition at two Glue lines in C4's completeness
    model (C4's Norm, part (n3d8g5e2), docs/plans/c4-norm.md): where
    [α⟨r'/z⟩] and [β ∨ r = r'] hold, the paper's [glue_to_fiber] of
    the two tubes is related at the fiber of [f⟨r'/z⟩] over the
    composition [b'], at every later stage; and where an element of
    that fiber is related to the other tube's [glue_to_fiber], its path
    is the tube's [unglue].

    Source: Written here, following C3's NbeKanIcomX.v
    (CartesianCircle), with the fiber type equal to itself asked where
    [glue_to_fiber] is related, as C4's [cper_glue_to_fiber]
    (NbeKanIcomFib.v) asks, and C4's PER laws, which ask no equal
    types. C3's file follows C2's NbeKanIcomX.v (CartesianGlue) and
    C2's OpenWeakGlue.v ([ocomp_icom_glue]), for the definitions of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.11
    ([icom], p. 449).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanIcomW,
    CartesianUniverses.NbeKanWglue, CartesianUniverses.NbeSemUnglue,
    CartesianUniverses.NbeKanSigmaLaws, CartesianUniverses.NbeSimClo,
    CartesianUniverses.NbeSubst, CartesianUniverses.NbeSemDsubst,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.NbeKanFill,
    CartesianUniverses.NbeLineInstance, CartesianUniverses.SyntaxLaws,
    CartesianUniverses.ComGlue, CartesianUniverses.NbePlam,
    CartesianInterval.InstanceLaws, CartesianInterval.StageDecisions,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Decision InstanceLaws StageDecisions.
From Loquat.CartesianUniverses Require Export NbeKanIcomW.
From Loquat.CartesianUniverses Require Import NbeKanWglue NbeSemUnglue NbeKanSigmaLaws NbeSimClo NbeSubst
  NbeSemDsubst NbeSubstWk NbeKanFill NbeLineInstance SyntaxLaws ComGlue NbePlam.
Import ListNotations.

(** * Moving between a later stage of a later stage and a stage *)

Lemma ceenv_later sigma s rho : cereg rho ->
  ceenv (cenv_shift (dcomp sigma s) rho) (cenv_shift sigma (cenv_shift s rho)).
Proof. intros G; apply ceenv_sym, ceenv_shift_comp, G. Qed.

Lemma seq_later sigma s delta : seq (dcomp (dcomp sigma s) delta) (dcomp sigma (dcomp s delta)).
Proof. intros n; apply dcomp_assoc. Qed.

Lemma cper_eval_later X t t' rho rho' delta sigma s : cereg rho -> cereg rho' ->
  cper X (cenv_shift (dcomp sigma s) rho) (dcomp (dcomp sigma s) delta)
    (ceval t (cenv_shift (dcomp sigma s) rho) (dcomp (dcomp sigma s) delta))
    (ceval t' (cenv_shift (dcomp sigma s) rho') (dcomp (dcomp sigma s) delta)) ->
  cper X (cenv_shift sigma (cenv_shift s rho)) (dcomp sigma (dcomp s delta))
    (ceval t (cenv_shift sigma (cenv_shift s rho)) (dcomp sigma (dcomp s delta)))
    (ceval t' (cenv_shift sigma (cenv_shift s rho')) (dcomp sigma (dcomp s delta))).
Proof.
  intros G G' P.
  assert (GS : forall E, cereg E -> cereg (cenv_shift sigma (cenv_shift s E)))
    by (intros; do 2 apply cereg_shift; assumption).
  refine (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G) (GS _ G) (ceenv_later _ _ _ G)
    (seq_later _ _ _) _).
  refine (cper_ext _ _ _ _ _ _ _ (cereg_shift _ _ G) _ _ (creg_eval _ _ _ (GS _ G))
    (creg_eval _ _ _ (GS _ G')) P);
    apply comp_eq_eval; first [apply ceenv_later; assumption | apply seq_later].
Qed.

Lemma cteq_later l X rho delta sigma s : cereg rho ->
  cteq l X (cenv_shift sigma (cenv_shift s rho)) (dcomp sigma (dcomp s delta))
    X (cenv_shift sigma (cenv_shift s rho)) (dcomp sigma (dcomp s delta)) ->
  cteq l X (cenv_shift (dcomp sigma s) rho) (dcomp (dcomp sigma s) delta)
    X (cenv_shift (dcomp sigma s) rho) (dcomp (dcomp sigma s) delta).
Proof.
  intros G P.
  assert (GS : cereg (cenv_shift sigma (cenv_shift s rho))) by (do 2 apply cereg_shift; exact G).
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GS GS (cereg_shift _ _ G) (cereg_shift _ _ G)
    (ceenv_sym _ _ (ceenv_later _ _ _ G)) (seq_sym _ _ (seq_later _ _ _))
    (ceenv_sym _ _ (ceenv_later _ _ _ G)) (seq_sym _ _ (seq_later _ _ _)) P).
Qed.

(** * The function of an equivalence at an instance *)

Lemma cper_l_efun1 X E0 D0 f r r1 rho delta d : cereg E0 -> cereg rho -> creg d ->
  dsubst delta r = dsubst delta r1 ->
  cper X E0 D0 (cfst (ceval f rho (dscons (dsubst delta r) delta))) d ->
  cper X E0 D0 (ceval (equiv_fun (tm_dsubst1 r1 f)) rho delta) d.
Proof.
  intros G0 G Rd Er P.
  refine (cper_l_ccof _ _ _ _ _ _ G0 (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_eval_fst _ _ _ G)) _).
  refine (cper_l_sim _ _ _ (cfst (ceval f rho (dcomp delta (dscons r1 dvar)))) _ _ G0
    (creg_fst _ (creg_eval _ _ _ G))
    (csim_fst _ _ (fun m => eval_dsubst_sim m f _ (cat rho m) delta)) _).
  refine (cper_l_eq _ _ _ _ _ _ G0 (creg_fst _ (creg_eval _ _ _ G)) _ P).
  apply comp_eq_fst, comp_eq_eval; [apply ceenv_refl |].
  rewrite Er; apply seq_dsubst1.
Qed.

Lemma cper_r_efun1 X E0 D0 f r r1 rho delta c : cereg E0 -> cereg rho -> creg c ->
  dsubst delta r = dsubst delta r1 ->
  cper X E0 D0 c (cfst (ceval f rho (dscons (dsubst delta r) delta))) ->
  cper X E0 D0 c (ceval (equiv_fun (tm_dsubst1 r1 f)) rho delta).
Proof.
  intros G0 G Rc Er P.
  refine (cper_r_ccof _ _ _ _ _ _ G0 (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_eval_fst _ _ _ G)) _).
  refine (cper_r_sim _ _ _ _ (cfst (ceval f rho (dcomp delta (dscons r1 dvar)))) _ G0
    (creg_fst _ (creg_eval _ _ _ G))
    (csim_fst _ _ (fun m => eval_dsubst_sim m f _ (cat rho m) delta)) _).
  refine (cper_r_eq _ _ _ _ _ _ G0 (creg_fst _ (creg_eval _ _ _ G)) _ P).
  apply comp_eq_fst, comp_eq_eval; [apply ceenv_refl |].
  rewrite Er; apply seq_dsubst1.
Qed.

(** * The path of a pair with a path abstraction *)

Lemma cper_r_fpath0 Y E0 D0 c g u E D r : cereg E0 -> cereg E -> creg c ->
  cper Y E0 D0 c (ceval u E D) ->
  cper Y E0 D0 c (cpapp (csnd (ceval (pair g (plam (tm_dshift u))) E D)) r).
Proof.
  intros G0 G Rc P.
  refine (cper_r_ccof _ _ _ _ _ _ G0 (creg_papp _ _ (creg_snd _ (creg_eval _ _ _ G)))
    (ccof_papp _ _ _ (creg_eval _ _ _ G) (creg_snd _ (creg_eval _ _ _ G))
      (ccof_sym _ _ (ccof_snd_pair _ _ _ _ G))) _).
  refine (cper_r_ccof _ _ _ _ _ _ G0 (creg_papp _ _ (creg_eval _ _ _ G))
    (ccof_sym _ _ (ccof_papp_plam _ _ _ _ G)) _).
  exact (proj2 (cper_r_dsubst _ _ _ _ u dshift E (dscons r D) D G0 G Rc (fun n => eq_refl)) P).
Qed.

(** * [glue_to_fiber] of the tubes at one stage *)

Section X.

Variables (l : nat) (a a' c c' : cof) (T T' B B' : ty) (f f' t t' b b' : tm)
  (r r1 r' r1' : dim) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (H : ic_hyps l a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b').

Let g := tsplit c (tm_dsubst1 r' t) (ceq r r') b.
Let g' := tsplit c' (tm_dsubst1 r1' t') (ceq r1 r1') b'.
Let v := com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b).

(** Where [α⟨r'/z⟩] holds, the equivalences' functions at [r'] are
    related. *)
Lemma icx_fun : decide [] (csubst delta (csubst1 r' a)) = true ->
  cper (TPi (ty_dsubst1 r' T) (ty_ren S (ty_dsubst1 r' B))) rho delta
    (ceval (equiv_fun (tm_dsubst1 r' f)) rho delta) (ceval (equiv_fun (tm_dsubst1 r1' f')) rho' delta).
Proof.
  intros Ha; pose proof H as ((_ & Er' & _) & _ & _ & HE).
  rewrite decide_csubst1 in Ha.
  pose proof (cper_line_dvar _ _ _ _ _ _ _ G G'
    (HE dvar _ ltac:(rewrite csubst_line_dvar; exact Ha))) as HE0.
  pose proof (cper_sigma_fst _ _ _ _ _ _ _ _ G (creg_fst _ (creg_eval _ _ _ G))
    (creg_fst _ (creg_eval _ _ _ G')) (ccof_refl _) (ccof_refl _) HE0) as PF.
  rewrite ty_ren_dsubst1.
  change (TPi (ty_dsubst1 r' T) (ty_dsubst1 r' (ty_ren S B)))
    with (ty_dsubst1 r' (TPi T (ty_ren S B))).
  apply (cper_ty1 _ _ _ _ _ _ G).
  apply (cper_l_efun1 _ _ _ _ r' _ _ _ _ G G); [apply creg_eval, G' | reflexivity |].
  exact (cper_r_efun1 _ _ _ _ r' _ _ _ _ G G' (creg_fst _ (creg_eval _ _ _ G)) Er' PF).
Qed.

(** Where [α⟨r'/z⟩] and [β ∨ r = r'] hold, the tubes are related at
    [T⟨r'/z⟩]. *)
Lemma icx_tube : decide [] (csubst delta (csubst1 r' a)) = true ->
  Semantics.sat delta (cor c (ceq r r')) ->
  cper (ty_dsubst1 r' T) rho delta (ceval g rho delta) (ceval g' rho' delta).
Proof.
  intros Ha Hd.
  pose proof (ict_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H Hd) as P.
  exact (proj1 (cper_glue_on _ _ _ _ _ _ _ _ G Ha) P).
Qed.

(** With [B] Kan and the fiber type equal to itself, where [α⟨r'/z⟩]
    and [β ∨ r = r'] hold, the paper's [glue_to_fiber] of the tubes is
    related at the fiber over [b']. *)
Theorem icx_gtf : ckan_at l B B' rho rho' delta ->
  cteq l (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f)) v) rho delta
    (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f)) v) rho delta ->
  decide [] (csubst delta (csubst1 r' a)) = true -> Semantics.sat delta (cor c (ceq r r')) ->
  cper (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f)) v) rho delta
    (ceval (glue_to_fiber (csubst1 r' a) (tm_dsubst1 r' f) g) rho delta)
    (ceval (glue_to_fiber (csubst1 r1' a') (tm_dsubst1 r1' f') g') rho' delta).
Proof.
  intros KB HS Ha Hd.
  pose proof (ict_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H Hd) as Hu.
  pose proof (ict_unglue_com _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H KB Hd) as Hv.
  apply (cper_glue_to_fiber l); [exact G | exact G' | exact Ha |
    rewrite <- (icw_dec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H); exact Ha |
    exact HS | exact (icx_fun Ha) | exact (icx_tube Ha Hd) | | exact Hv |].
  - (* the [unglue]s at every later stage *)
    intros sigma.
    exact (ict_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
      (ic_hyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' H)
      (Semantics.sat_mono _ _ _ Hd)).
  - exact (cper_trans _ _ _ _ _ _ G (cper_sym _ _ _ _ _ G Hu) Hv).
Qed.

(** Where an element [h] of the fiber is related to the other tube's
    [glue_to_fiber], its path is the tube's [unglue]. *)
Lemma icx_path Hc y : Semantics.sat delta (cor c (ceq r r')) ->
  cper (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f)) v) rho delta Hc
    (ceval (glue_to_fiber (csubst1 r1' a') (tm_dsubst1 r1' f') g') rho' delta) ->
  cper (ty_dsubst1 r' B) rho delta (cpapp (csnd Hc) y)
    (ceval (unglue (csubst1 r' a) (tm_dsubst1 r' f) g) rho delta).
Proof.
  intros Hd P.
  pose proof (ict_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H Hd) as Hu.
  pose proof (proj1 (proj2 (cper_hfiber_parts _ _ _ _ _ _ _ _ G P)) y) as Py.
  pose proof (cper_r_fpath0 _ _ _ _ g' _ _ _ y G G' (creg_eval _ _ _ G) Hu) as Q.
  exact (cper_trans _ _ _ _ _ _ G Py (cper_sym _ _ _ _ _ G Q)).
Qed.

End X.

(** * [glue_to_fiber] of the tubes at every later stage *)

(** With [B] Kan at every later stage, and the fiber type equal to
    itself at every stage after one where [α⟨r'/z⟩] holds,
    [glue_to_fiber] of the tubes is related at the fiber over [b'] at
    each such stage where [β ∨ r = r'] holds, as the extension of a
    partial element of the fiber asks ([cper_contr_extend]). *)
Theorem icx_gtf_later l a a' c c' T T' B B' f f' t t' b b' r r1 r' r1' rho rho' delta :
  cereg rho -> cereg rho' ->
  ic_hyps l a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b' ->
  (forall s, ckan_at l B B' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta)) ->
  let g := tsplit c (tm_dsubst1 r' t) (ceq r r') b in
  let g' := tsplit c' (tm_dsubst1 r1' t') (ceq r1 r1') b' in
  let v := com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b) in
  let A := hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f)) v in
  forall s, Semantics.sat (dcomp s delta) (csubst1 r' a) ->
  (forall sigma, cteq l A (cenv_shift sigma (cenv_shift s rho)) (dcomp sigma (dcomp s delta))
     A (cenv_shift sigma (cenv_shift s rho)) (dcomp sigma (dcomp s delta))) -> forall sigma,
  Semantics.sat (dcomp sigma (dcomp s delta)) (cor c (ceq r r')) ->
  cper A (cenv_shift sigma (cenv_shift s rho)) (dcomp sigma (dcomp s delta))
    (ceval (glue_to_fiber (csubst1 r' a) (tm_dsubst1 r' f) g) (cenv_shift sigma (cenv_shift s rho))
       (dcomp sigma (dcomp s delta)))
    (ceval (glue_to_fiber (csubst1 r1' a') (tm_dsubst1 r1' f') g')
       (cenv_shift sigma (cenv_shift s rho')) (dcomp sigma (dcomp s delta))).
Proof.
  intros G G' H K g g' v A s Ha HS sigma Hd.
  apply cper_eval_later; [exact G | exact G' |].
  apply sat_later_iff in Hd.
  apply (icx_gtf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
    (ic_hyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H) (K _));
    [exact (cteq_later _ _ _ _ _ _ G (HS sigma)) | | exact Hd].
  apply InstanceLaws.decide_csubst; apply sat_later_iff, Semantics.sat_mono, Ha.
Qed.
