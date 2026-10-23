(** The premises of weak glue that the incoherent composition reads
    from the premises of composition at two Glue lines in C2's
    completeness model, all but those of the fiber's extension: at the
    instances at [r'], the lines of [B] equal, those of [T] where the
    cofibration holds, the cofibrations and [β ∨ r = r'] agreeing, the
    equivalences' functions related and the compositions [b'] related;
    and, with [B] Kan, the tube's [unglue]s related and equal to [b'],
    at every later stage.

    Source: Written here, following C2's OpenWeakGlue.v
    ([ocomp_icom_glue]), for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.11 ([icom], p. 449).

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.NbeKanIcomFib, CartesianGlue.NbeSemPath,
    CartesianGlue.NbeSimClo, CartesianGlue.NbeKanSigmaLaws,
    CartesianGlue.NbeGlueGlue, CartesianGlue.NbeSubst,
    CartesianInterval.InstanceLaws, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianGlue Require Export NbeKanIcomFib.
From Loquat.CartesianGlue Require Import NbeSemPath NbeSimClo NbeKanSigmaLaws NbeGlueGlue NbeSubst.
Import ListNotations.

(** * Instances at [r] *)

Lemma sat_csubst1 D r e : Semantics.sat D (csubst1 r e) <-> Semantics.sat (dscons (dsubst D r) D) e.
Proof. unfold csubst1; rewrite Semantics.sat_csubst; apply Semantics.sat_ext; intros [| n]; reflexivity. Qed.

Lemma decide_csubst1 D r e :
  decide [] (csubst D (csubst1 r e)) = decide [] (csubst (dscons (dsubst D r) D) e).
Proof. apply Bool.eq_true_iff_eq; rewrite !decide_csubst; apply sat_csubst1. Qed.

(** Two lines equal at the stage that reads [r] have equal instances at
    [r] and at a dimension equal to it there. *)
Lemma cteq_ty1_2 X X' r r1 E E' D : cereg E -> cereg E' -> dsubst D r = dsubst D r1 ->
  cteq X E (dscons (dsubst D r) D) X' E' (dscons (dsubst D r) D) ->
  cteq (ty_dsubst1 r X) E D (ty_dsubst1 r1 X') E' D.
Proof.
  intros G G' Er P; apply (cteq_ty_dsubst _ _ _ _ _ _ _ _ G G').
  refine (proj1 (cteq_ext_iff _ _ _ _ _ _ _ _ _ _ G G G' G' (ceenv_refl _) (seq_dsubst1 D r)
    (ceenv_refl _) _) P).
  rewrite Er; apply seq_dsubst1.
Qed.

(** The function of an equivalence at the instance of a line at [r] is
    the line's at the stage that reads [r], at an equal dimension. *)
Lemma cper_l_fun1 X E0 D0 f r r1 x rho delta d : cereg E0 -> cereg rho -> creg x -> creg d ->
  dsubst delta r = dsubst delta r1 ->
  cper X E0 D0 (capp (cfst (ceval f rho (dscons (dsubst delta r) delta))) x) d ->
  cper X E0 D0 (capp (cfst (ceval (tm_dsubst1 r1 f) rho delta)) x) d.
Proof.
  intros G0 G Rx Rd Er P.
  refine (cper_l_sim _ _ _ (capp (cfst (ceval f rho (dcomp delta (dscons r1 dvar)))) x) _ _ G0
    (creg_app _ _ (creg_fst _ (creg_eval _ _ _ G)) Rx)
    (csim_capp _ _ _ _ (csim_fst _ _ (fun m => eval_dsubst_sim m f _ (cat rho m) delta)) (csim_refl x))
    _).
  refine (cper_l_eq _ _ _ _ _ _ G0 (creg_app _ _ (creg_fst _ (creg_eval _ _ _ G)) Rx) _ P).
  apply comp_eq_app; [apply comp_eq_fst, comp_eq_eval; [apply ceenv_refl |] | apply comp_eq_refl].
  rewrite Er; apply seq_dsubst1.
Qed.

Lemma cper_r_fun1 X E0 D0 f r r1 x rho delta c : cereg E0 -> cereg rho -> creg x -> creg c ->
  dsubst delta r = dsubst delta r1 ->
  cper X E0 D0 c (capp (cfst (ceval f rho (dscons (dsubst delta r) delta))) x) ->
  cper X E0 D0 c (capp (cfst (ceval (tm_dsubst1 r1 f) rho delta)) x).
Proof.
  intros G0 G Rx Rc Er P.
  refine (cper_r_sim _ _ _ _ (capp (cfst (ceval f rho (dcomp delta (dscons r1 dvar)))) x) _ G0
    (creg_app _ _ (creg_fst _ (creg_eval _ _ _ G)) Rx)
    (csim_capp _ _ _ _ (csim_fst _ _ (fun m => eval_dsubst_sim m f _ (cat rho m) delta)) (csim_refl x))
    _).
  refine (cper_r_eq _ _ _ _ _ _ G0 (creg_app _ _ (creg_fst _ (creg_eval _ _ _ G)) Rx) _ P).
  apply comp_eq_app; [apply comp_eq_fst, comp_eq_eval; [apply ceenv_refl |] | apply comp_eq_refl].
  rewrite Er; apply seq_dsubst1.
Qed.

(** * The premises at one stage *)

Section W.

Variables (a a' c c' : cof) (T T' B B' : ty) (f f' t t' b b' : tm) (r r1 r' r1' : dim)
  (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (H : ic_hyps a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b').

Lemma icw_dec : decide [] (csubst delta (csubst1 r' a)) = decide [] (csubst delta (csubst1 r1' a')).
Proof.
  pose proof H as ((_ & Er' & _) & _ & Da & _).
  rewrite !decide_csubst1, <- Er', <- !(csubst_line_dvar _ (dsubst delta r') delta); apply Da.
Qed.

Lemma icw_cof : Semantics.sat delta (csubst1 r' a) <-> Semantics.sat delta (csubst1 r1' a').
Proof. rewrite <- !decide_csubst, icw_dec; reflexivity. Qed.

Lemma icw_tcof : Semantics.sat delta (cor c (ceq r r')) <-> Semantics.sat delta (cor c' (ceq r1 r1')).
Proof.
  pose proof H as ((Er & Er' & Ec & _) & _); cbn [Semantics.sat]; rewrite <- Er, <- Er'.
  rewrite <- (Semantics.sat_ext _ _ c (dcomp_id_l delta)), <- (Semantics.sat_ext _ _ c' (dcomp_id_l delta)),
    (Ec dvar); reflexivity.
Qed.

Lemma icw_B : cteq (ty_dsubst1 r' B) rho delta (ty_dsubst1 r1' B') rho' delta.
Proof.
  pose proof H as ((_ & Er' & _) & HB & _).
  apply cteq_ty1_2; [exact G | exact G' | exact Er' |].
  exact (cteq_line_dvar _ _ _ _ _ _ G G' (HB dvar _)).
Qed.

Lemma icw_T : decide [] (csubst delta (csubst1 r' a)) = true ->
  cteq (ty_dsubst1 r' T) rho delta (ty_dsubst1 r1' T') rho' delta.
Proof.
  intros Ha; pose proof H as ((_ & Er' & _ & HA & _) & _).
  assert (Ha' : decide [] (csubst delta (csubst1 r1' a')) = true) by (rewrite <- icw_dec; exact Ha).
  rewrite decide_csubst1 in Ha, Ha'; rewrite <- Er' in Ha'.
  apply cteq_ty1_2; [exact G | exact G' | exact Er' |].
  pose proof (cteq_glue_on _ _ _ _ _ _ _ _ _ Ha
    (cteq_line_dvar _ _ _ _ _ _ G G' (HA dvar (dsubst delta r')))) as X.
  apply (cteq_head_r T); apply (cteq_head_r T) in X; cbn [ty_head] in X; rewrite Ha' in X; exact X.
Qed.

Lemma icw_F : decide [] (csubst delta (csubst1 r' a)) = true -> forall x x',
  cper (ty_dsubst1 r' T) rho delta x x' ->
  cper (ty_dsubst1 r' B) rho delta (capp (cfst (ceval (tm_dsubst1 r' f) rho delta)) x)
    (capp (cfst (ceval (tm_dsubst1 r1' f') rho' delta)) x').
Proof.
  intros Ha x x' P; pose proof H as ((_ & Er' & _) & _ & _ & HE).
  rewrite decide_csubst1 in Ha; destruct (cper_reg _ _ _ _ _ P) as (Rx & Rx').
  apply (cper_ty1 _ _ _ _ _ _ G) in P; apply (cper_ty1 _ _ _ _ _ _ G).
  pose proof (cper_line_dvar _ _ _ _ _ _ _ G G'
    (HE dvar _ ltac:(rewrite csubst_line_dvar; exact Ha))) as HE0.
  pose proof (cper_sigma_fst _ _ _ _ _ _ _ _ G (creg_fst _ (creg_eval _ _ _ G))
    (creg_fst _ (creg_eval _ _ _ G')) (ccof_refl _) (ccof_refl _) HE0) as PF.
  pose proof (cper_fun_app _ _ _ _ _ _ _ _ G PF P) as Q.
  apply (cper_l_fun1 _ _ _ _ r' _ _ _ _ _ G G Rx); [apply creg_app; [apply creg_fst, creg_eval, G' | exact Rx'] |
    reflexivity |].
  exact (cper_r_fun1 _ _ _ _ r' _ _ _ _ _ G G' Rx' (creg_app _ _ (creg_fst _ (creg_eval _ _ _ G)) Rx) Er' Q).
Qed.

End W.

(** The compositions [b'] in [B], at the instance at [r']. *)
Corollary icw_b a a' c c' T T' B B' f f' t t' b b' r r1 r' r1' rho rho' delta :
  cereg rho -> cereg rho' ->
  ic_hyps a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b' ->
  ckan_at B B' rho rho' delta ->
  cper (ty_dsubst1 r' B) rho delta
    (ceval (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)) rho delta)
    (ceval (com B' r1 r1' c' (unglue a' f' t') (unglue (csubst1 r1 a') (tm_dsubst1 r1 f') b'))
       rho' delta).
Proof.
  intros G G' H KB; apply (cper_ty1 _ _ _ _ _ _ G).
  exact (proj1 (icb_com _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H KB)).
Qed.

(** * The premises at every later stage *)

(** The premises of [cper_wglue] for the incoherent composition, all
    but those of the fiber's extension, at every later stage, with [B]
    Kan at each. *)
Theorem icw_later a a' c c' T T' B B' f f' t t' b b' r r1 r' r1' rho rho' delta :
  cereg rho -> cereg rho' ->
  ic_hyps a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b' ->
  (forall s, ckan_at B B' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta)) ->
  let g := tsplit c (tm_dsubst1 r' t) (ceq r r') b in
  let g' := tsplit c' (tm_dsubst1 r1' t') (ceq r1 r1') b' in
  (forall s, cteq (ty_dsubst1 r' B) (cenv_shift s rho) (dcomp s delta)
     (ty_dsubst1 r1' B') (cenv_shift s rho') (dcomp s delta)) /\
  (forall s, Semantics.sat (dcomp s delta) (csubst1 r' a) <->
     Semantics.sat (dcomp s delta) (csubst1 r1' a')) /\
  (forall s, Semantics.sat (dcomp s delta) (cor c (ceq r r')) <->
     Semantics.sat (dcomp s delta) (cor c' (ceq r1 r1'))) /\
  (forall s, decide [] (csubst (dcomp s delta) (csubst1 r' a)) = true ->
     cteq (ty_dsubst1 r' T) (cenv_shift s rho) (dcomp s delta)
       (ty_dsubst1 r1' T') (cenv_shift s rho') (dcomp s delta)) /\
  (forall s, decide [] (csubst (dcomp s delta) (csubst1 r' a)) = true -> forall x x',
     cper (ty_dsubst1 r' T) (cenv_shift s rho) (dcomp s delta) x x' ->
     cper (ty_dsubst1 r' B) (cenv_shift s rho) (dcomp s delta)
       (capp (cfst (ceval (tm_dsubst1 r' f) (cenv_shift s rho) (dcomp s delta))) x)
       (capp (cfst (ceval (tm_dsubst1 r1' f') (cenv_shift s rho') (dcomp s delta))) x')) /\
  (forall s, Semantics.sat (dcomp s delta) (cor c (ceq r r')) ->
     cper (ty_dsubst1 r' B) (cenv_shift s rho) (dcomp s delta)
       (ceval (unglue (csubst1 r' a) (tm_dsubst1 r' f) g) (cenv_shift s rho) (dcomp s delta))
       (ceval (unglue (csubst1 r1' a') (tm_dsubst1 r1' f') g') (cenv_shift s rho') (dcomp s delta))) /\
  (forall s, Semantics.sat (dcomp s delta) (cor c (ceq r r')) ->
     cper (ty_dsubst1 r' B) (cenv_shift s rho) (dcomp s delta)
       (ceval (unglue (csubst1 r' a) (tm_dsubst1 r' f) g) (cenv_shift s rho) (dcomp s delta))
       (ceval (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b))
          (cenv_shift s rho) (dcomp s delta))).
Proof.
  intros G G' H K g g'.
  pose proof (fun s => ic_hyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G' H) as Hs.
  pose proof (fun s => cereg_shift s _ G) as GS; pose proof (fun s => cereg_shift s _ G') as GS'.
  split; [intros s; exact (icw_B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS' s) (Hs s)) |].
  split; [intros s; exact (icw_cof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Hs s)) |].
  split; [intros s; exact (icw_tcof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Hs s)) |].
  split; [intros s; exact (icw_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS' s) (Hs s)) |].
  split; [intros s; exact (icw_F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS' s) (Hs s)) |].
  split; [intros s; exact (ict_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS' s) (Hs s)) |].
  intros s; exact (ict_unglue_com _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS' s) (Hs s) (K s)).
Qed.
