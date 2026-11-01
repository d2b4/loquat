(** The premises of weak glue that the incoherent composition reads
    from the premises of composition at two Glue lines in C4's
    completeness model (C4's Norm, part (n3d8g5e1),
    docs/plans/c4-norm.md), all but those of the fiber's extension: at
    the instances at [r'], the lines of [B] equal, the Glue type equal
    to itself, the cofibrations and [β ∨ r = r'] agreeing, the
    equivalence's function related at related arguments and the
    compositions [b'] related; and, with [B] Kan, the tube's [unglue]s
    related and equal to [b'], at every later stage.

    Source: Written here, following C3's NbeKanIcomW.v
    (CartesianCircle), with the premises of C4's [cper_wglue]
    (NbeKanWeak.v): the Glue type at [r'] equal to itself where C3
    asks the lines of [T] equal where the cofibration holds, and the
    function of the left equivalence on both sides, related by
    NbeUnglueCross.v's [cper_equiv_app], where C3 relates the two
    functions. C3's file follows C2's NbeKanIcomW.v (CartesianGlue)
    and C2's OpenWeakGlue.v ([ocomp_icom_glue]), for the definitions of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.11
    ([icom], p. 449).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanIcomFib,
    CartesianUniverses.NbeUnglueCross, CartesianUniverses.NbeSemDsubst,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.NbeSimClo,
    CartesianUniverses.EvalSimilar, CartesianInterval.InstanceLaws,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeKanIcomFib.
From Loquat.CartesianUniverses Require Import NbeUnglueCross NbeSemDsubst NbeSubstWk NbeSimClo EvalSimilar.
Import ListNotations.

(** * Instances at [r] *)

Lemma decide_csubst1 D r e :
  decide [] (csubst D (csubst1 r e)) = decide [] (csubst (dscons (dsubst D r) D) e).
Proof. apply Bool.eq_true_iff_eq; rewrite !decide_csubst; apply Semantics.sat_csubst1. Qed.

(** Two lines equal at the stage that reads [r] have equal instances at
    [r] and at a dimension equal to it there. *)
Lemma cteq_ty1_2 l X X' r r1 E E' D : cereg E -> cereg E' -> dsubst D r = dsubst D r1 ->
  cteq l X E (dscons (dsubst D r) D) X' E' (dscons (dsubst D r) D) ->
  cteq l (ty_dsubst1 r X) E D (ty_dsubst1 r1 X') E' D.
Proof.
  intros G G' Er P; apply (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ G G').
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G G' G G' (ceenv_refl _) (seq_dsubst1 D r)
    (ceenv_refl _) _ P).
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

Variables (l : nat) (a a' c c' : cof) (T T' B B' : ty) (f f' t t' b b' : tm)
  (r r1 r' r1' : dim) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (H : ic_hyps l a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b').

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

Lemma icw_B : cteq l (ty_dsubst1 r' B) rho delta (ty_dsubst1 r1' B') rho' delta.
Proof.
  pose proof H as ((_ & Er' & _) & HB & _).
  apply cteq_ty1_2; [exact G | exact G' | exact Er' |].
  exact (cteq_line_dvar _ _ _ _ _ _ _ G G' (HB dvar _)).
Qed.

(** The Glue type at [r'] is equal to itself. *)
Lemma icw_G : cteq l (TGlue (csubst1 r' a) (ty_dsubst1 r' T) (tm_dsubst1 r' f) (ty_dsubst1 r' B)) rho delta
  (TGlue (csubst1 r' a) (ty_dsubst1 r' T) (tm_dsubst1 r' f) (ty_dsubst1 r' B)) rho delta.
Proof.
  pose proof H as ((_ & _ & _ & HA & _) & _).
  pose proof (cteq_line_dvar _ _ _ _ _ _ _ G G' (HA dvar (dsubst delta r'))) as X.
  exact (cteq_ty1 _ _ _ r' _ _ _ G G (cteq_refl _ _ _ _ _ _ _ G G' X)).
Qed.

(** Where the cofibration holds, the equivalence's function at [r']
    takes related arguments to related values. *)
Lemma icw_F : decide [] (csubst delta (csubst1 r' a)) = true -> forall x x',
  cper (ty_dsubst1 r' T) rho delta x x' ->
  cper (ty_dsubst1 r' B) rho delta (capp (cfst (ceval (tm_dsubst1 r' f) rho delta)) x)
    (capp (cfst (ceval (tm_dsubst1 r' f) rho delta)) x').
Proof.
  intros Ha x x' P; pose proof H as (_ & _ & _ & HE).
  rewrite decide_csubst1 in Ha; destruct (cper_reg _ _ _ _ _ P) as (Rx & Rx').
  apply (cper_ty1 _ _ _ _ _ _ G) in P; apply (cper_ty1 _ _ _ _ _ _ G).
  pose proof (cper_line_dvar _ _ _ _ _ _ _ G G'
    (HE dvar _ ltac:(rewrite csubst_line_dvar; exact Ha))) as HE0.
  pose proof (cper_equiv_app _ _ _ _ _ _ _ _ G (cper_refl _ _ _ _ _ G HE0) P) as Q.
  apply (cper_l_fun1 _ _ _ _ r' _ _ _ _ _ G G Rx); [apply creg_app; [apply creg_fst, creg_eval, G | exact Rx'] |
    reflexivity |].
  exact (cper_r_fun1 _ _ _ _ r' _ _ _ _ _ G G Rx' (creg_app _ _ (creg_fst _ (creg_eval _ _ _ G)) Rx) eq_refl Q).
Qed.

End W.

(** The compositions [b'] in [B], at the instance at [r']. *)
Corollary icw_b l a a' c c' T T' B B' f f' t t' b b' r r1 r' r1' rho rho' delta :
  cereg rho -> cereg rho' ->
  ic_hyps l a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b' ->
  ckan_at l B B' rho rho' delta ->
  cper (ty_dsubst1 r' B) rho delta
    (ceval (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)) rho delta)
    (ceval (com B' r1 r1' c' (unglue a' f' t') (unglue (csubst1 r1 a') (tm_dsubst1 r1 f') b'))
       rho' delta).
Proof.
  intros G G' H KB; apply (cper_ty1 _ _ _ _ _ _ G).
  exact (proj1 (icb_com _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H KB)).
Qed.

(** * The premises at every later stage *)

(** The premises of [cper_wglue] for the incoherent composition, all
    but those of the fiber's extension, at every later stage, with [B]
    Kan at each. *)
Theorem icw_later l a a' c c' T T' B B' f f' t t' b b' r r1 r' r1' rho rho' delta :
  cereg rho -> cereg rho' ->
  ic_hyps l a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b' ->
  (forall s, ckan_at l B B' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta)) ->
  let g := tsplit c (tm_dsubst1 r' t) (ceq r r') b in
  let g' := tsplit c' (tm_dsubst1 r1' t') (ceq r1 r1') b' in
  (forall s, cteq l (ty_dsubst1 r' B) (cenv_shift s rho) (dcomp s delta)
     (ty_dsubst1 r1' B') (cenv_shift s rho') (dcomp s delta)) /\
  (forall s, Semantics.sat (dcomp s delta) (csubst1 r' a) <->
     Semantics.sat (dcomp s delta) (csubst1 r1' a')) /\
  (forall s, Semantics.sat (dcomp s delta) (cor c (ceq r r')) <->
     Semantics.sat (dcomp s delta) (cor c' (ceq r1 r1'))) /\
  (forall s, cteq l (TGlue (csubst1 r' a) (ty_dsubst1 r' T) (tm_dsubst1 r' f) (ty_dsubst1 r' B))
     (cenv_shift s rho) (dcomp s delta)
     (TGlue (csubst1 r' a) (ty_dsubst1 r' T) (tm_dsubst1 r' f) (ty_dsubst1 r' B))
     (cenv_shift s rho) (dcomp s delta)) /\
  (forall s, decide [] (csubst (dcomp s delta) (csubst1 r' a)) = true -> forall x x',
     cper (ty_dsubst1 r' T) (cenv_shift s rho) (dcomp s delta) x x' ->
     cper (ty_dsubst1 r' B) (cenv_shift s rho) (dcomp s delta)
       (capp (cfst (ceval (tm_dsubst1 r' f) (cenv_shift s rho) (dcomp s delta))) x)
       (capp (cfst (ceval (tm_dsubst1 r' f) (cenv_shift s rho) (dcomp s delta))) x')) /\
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
  pose proof (fun s => ic_hyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G' H) as Hs.
  pose proof (fun s => cereg_shift s _ G) as GS; pose proof (fun s => cereg_shift s _ G') as GS'.
  split; [intros s; exact (icw_B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS' s) (Hs s)) |].
  split; [intros s; exact (icw_cof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Hs s)) |].
  split; [intros s; exact (icw_tcof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Hs s)) |].
  split; [intros s; exact (icw_G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS' s) (Hs s)) |].
  split; [intros s; exact (icw_F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS' s) (Hs s)) |].
  split; [intros s; exact (ict_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS' s) (Hs s)) |].
  intros s; exact (ict_unglue_com _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS' s) (Hs s) (K s)).
Qed.
