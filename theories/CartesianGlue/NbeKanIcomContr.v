(** The fibers over two compositions in the base of a Glue line, in
    C2's completeness model: where the cofibration holds at the line's
    end [r'], the fibers of the two equivalences there over the two
    compositions in [B] are equal, and the contractions of the
    equivalences at the compositions are related at the left fiber's
    contractible closure. These are the last two clauses of
    NbeKanAlign.v's [ic_kan]; part (d3f5c) of C2's Dec gets them for the
    widened tube of [ckan_at_glue_glue] (NbeKanGlue.v). The types at
    [r'] are asked to be equal at every pair of environments reached by
    renamings and later stages, since C2 has no [cteq] closed under
    renamings (NbeContrEq.v's [kreach]).

    Source: Written here, for the composition at Glue types of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.11 (p. 449), whose
    contractibility step reads the fibers of §2.7 ([HFiber] and
    equivalences, p. 443), read in the completeness model of NbePer.v.

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.NbeEquivContr, CartesianGlue.NbeKanIcomB,
    CartesianGlue.NbeKanIcomW, CartesianGlue.NbeKanExt,
    CartesianGlue.NbeLineStage, CartesianGlue.ComGlueLaws,
    CartesianGlue.Equivalences, CartesianInterval.Stages,
    CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stages InstanceLaws.
From Loquat.CartesianGlue Require Export NbeEquivContr NbeKanIcomB.
From Loquat.CartesianGlue Require Import NbeKanIcomW NbeKanExt NbeLineStage ComGlueLaws Equivalences.
Import ListNotations.

(** * Along the environments reached *)

Lemma kreach_sat E E' D E1 E1' D1 e : Semantics.sat D e -> kreach E E' D E1 E1' D1 ->
  Semantics.sat D1 e.
Proof. intros H K; induction K; [exact H | apply sat_later; assumption | apply sat_later; assumption]. Qed.

(** The environments reached from a pair are reached from it with any
    other right environment. *)
Lemma kreach_swap E E0 D E1 E2 D1 E' : kreach E E0 D E1 E2 D1 ->
  exists E1', kreach E E' D E1 E1' D1.
Proof.
  intros K; induction K as [| xi sigma E1 E2 D1 K (E1' & IH) | s E1 E2 D1 K (E1' & IH)].
  - exists E'; apply kreach_refl.
  - exists (cenv_ren xi (cenv_shift sigma E1')); apply kreach_ren, IH.
  - exists (cenv_shift s E1'); apply kreach_shift, IH.
Qed.

(** Two fibers whose types are equal at every pair reached, and whose
    functions and points are related, are equal closures. *)
Lemma cteq_hfiber_reached T B F v T' B' F' v' E E' D : cereg E -> cereg E' ->
  (forall E1 E1' D1, kreach E E' D E1 E1' D1 -> cteq T E1 D1 T' E1' D1) ->
  (forall E1 E1' D1, kreach E E' D E1 E1' D1 -> cteq B E1 D1 B' E1' D1) ->
  cper (TPi T (ty_ren S B)) E D (ceval F E D) (ceval F' E' D) ->
  cper B E D (ceval v E D) (ceval v' E' D) ->
  cteq (hfiber T B F v) E D (hfiber T' B' F' v') E' D.
Proof.
  intros G G' HT HB HF Hv.
  assert (HR : forall E1 E1' D1, kreach E E' D E1 E1' D1 -> fiber_rel T B F v T' B' F' v' E1 E1' D1).
  { intros E1 E1' D1 K; split; [exact (HT _ _ _ K) | split; [exact (HB _ _ _ K) | split]].
    - intros s; exact (HB _ _ _ (kreach_shift _ _ _ s _ _ _ K)).
    - split; [exact (kreach_cper_eval _ _ _ _ _ _ _ _ _ G G' HF K) |
        exact (kreach_cper_eval _ _ _ _ _ _ _ _ _ G G' Hv K)]. }
  apply (cteq_hfiber _ _ _ _ _ _ _ _ _ _ _ G G' (HR _ _ _ (kreach_refl _ _ _))).
  intros xi sigma; exact (HR _ _ _ (kreach_ren1 _ _ _ _ _)).
Qed.

(** * The fibers over the compositions in [B] *)

Section IcContr.

Variables (a a' c c' : cof) (T T' B B' : ty) (f f' t t' b b' : tm) (r r1 r' r1' : dim)
  (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (H : ic_hyps a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b')
  (KB : forall s, ckan_at B B' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta))
  (HTr : forall E1 E1' D1, kreach rho rho' delta E1 E1' D1 -> Semantics.sat D1 (csubst1 r' a) ->
     cteq (ty_dsubst1 r' T) E1 D1 (ty_dsubst1 r1' T') E1' D1)
  (HBr : forall E1 E1' D1, kreach rho rho' delta E1 E1' D1 ->
     cteq (ty_dsubst1 r' B) E1 D1 (ty_dsubst1 r1' B') E1' D1).

Let v := com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b).
Let v' := com B' r1 r1' c' (unglue a' f' t') (unglue (csubst1 r1 a') (tm_dsubst1 r1 f') b').

Let GS s sigma E : cereg E -> cereg (cenv_shift sigma (cenv_shift s E)).
Proof. intros; apply cereg_shift, cereg_shift; assumption. Qed.

Let KS s sigma : kreach rho rho' delta (cenv_shift sigma (cenv_shift s rho))
  (cenv_shift sigma (cenv_shift s rho')) (dcomp sigma (dcomp s delta)).
Proof. apply kreach_shift, kreach_shift, kreach_refl. Qed.

Lemma icc_hyps s sigma :
  ic_hyps a T f B a' T' f' B' (cenv_shift sigma (cenv_shift s rho)) (cenv_shift sigma (cenv_shift s rho'))
    (dcomp sigma (dcomp s delta)) r r1 r' r1' c c' t t' b b'.
Proof.
  apply ic_hyps_shift; [apply cereg_shift, G | apply cereg_shift, G' |].
  apply ic_hyps_shift; [exact G | exact G' | exact H].
Qed.

(** The two equivalences at [r'], where the cofibration holds there. *)
Lemma icc_equiv s sigma : Semantics.sat (dcomp s delta) (csubst1 r' a) ->
  cper (equiv (ty_dsubst1 r' T) (ty_dsubst1 r' B)) (cenv_shift sigma (cenv_shift s rho))
    (dcomp sigma (dcomp s delta))
    (ceval (tm_dsubst1 r' f) (cenv_shift sigma (cenv_shift s rho)) (dcomp sigma (dcomp s delta)))
    (ceval (tm_dsubst1 r1' f') (cenv_shift sigma (cenv_shift s rho')) (dcomp sigma (dcomp s delta))).
Proof.
  intros Ha; pose proof (icc_hyps s sigma) as ((_ & Er' & _) & _ & _ & HE).
  pose proof (GS s sigma _ G) as GE; pose proof (GS s sigma _ G') as GE'.
  set (E := cenv_shift sigma (cenv_shift s rho)) in *; set (E' := cenv_shift sigma (cenv_shift s rho')) in *.
  set (D := dcomp sigma (dcomp s delta)) in *.
  assert (Ha1 : Semantics.sat (dscons (dsubst D r') D) a) by (apply sat_csubst1, sat_later, Ha).
  pose proof (cper_line_dvar _ _ _ _ _ _ _ GE GE'
    (HE dvar _ ltac:(rewrite csubst_line_dvar; apply decide_csubst, Ha1))) as P.
  unfold ty_dsubst1; rewrite <- ty_dsubst_equiv; fold (ty_dsubst1 r' (equiv T B)).
  apply (cper_ty1 _ _ _ _ _ _ GE).
  apply (cper_l_tm1 _ _ _ _ _ _ _ _ GE GE (creg_eval _ _ _ GE')).
  apply (cper_r_tm1 _ _ _ _ _ _ _ _ GE GE' (creg_eval _ _ _ GE)).
  rewrite <- Er'; exact P.
Qed.

(** The two compositions in [B]. *)
Lemma icc_com s sigma :
  cper (ty_dsubst1 r' B) (cenv_shift sigma (cenv_shift s rho)) (dcomp sigma (dcomp s delta))
    (ceval v (cenv_shift sigma (cenv_shift s rho)) (dcomp sigma (dcomp s delta)))
    (ceval v' (cenv_shift sigma (cenv_shift s rho')) (dcomp sigma (dcomp s delta))).
Proof.
  pose proof (GS s sigma _ G) as GE; pose proof (GS s sigma _ G') as GE'.
  assert (K2 : ckan_at B B' (cenv_shift sigma (cenv_shift s rho)) (cenv_shift sigma (cenv_shift s rho'))
    (dcomp sigma (dcomp s delta))).
  { refine (ckan_at_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') GE GE'
      (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G'))
      (dcomp_assoc _ _ _) (KB (dcomp sigma s))). }
  pose proof (icb_com _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ GE GE' (icc_hyps s sigma) K2) as (P & _).
  apply (cper_ty1 _ _ _ _ _ _ GE); exact P.
Qed.

(** The fibers over the two compositions are equal. *)
Theorem icc_fiber_eq s : Semantics.sat (dcomp s delta) (csubst1 r' a) -> forall sigma,
  cteq (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f)) v)
    (cenv_shift sigma (cenv_shift s rho)) (dcomp sigma (dcomp s delta))
    (hfiber (ty_dsubst1 r1' T') (ty_dsubst1 r1' B') (equiv_fun (tm_dsubst1 r1' f')) v')
    (cenv_shift sigma (cenv_shift s rho')) (dcomp sigma (dcomp s delta)).
Proof.
  intros Ha sigma; pose proof (GS s sigma _ G) as GE; pose proof (GS s sigma _ G') as GE'.
  pose proof (icc_equiv s sigma Ha) as P; unfold equiv in P; destruct P as (Rf & Rf' & PF & _).
  change (cper (TPi (ty_dsubst1 r' T) (ty_ren S (ty_dsubst1 r' B))) (cenv_shift sigma (cenv_shift s rho))
    (dcomp sigma (dcomp s delta))
    (cfst (ceval (tm_dsubst1 r' f) (cenv_shift sigma (cenv_shift s rho)) (dcomp sigma (dcomp s delta))))
    (cfst (ceval (tm_dsubst1 r1' f') (cenv_shift sigma (cenv_shift s rho')) (dcomp sigma (dcomp s delta)))))
    in PF.
  apply (cteq_hfiber_reached _ _ _ _ _ _ _ _ _ _ _ GE GE').
  - intros E1 E1' D1 K; apply HTr; [exact (kreach_trans _ _ _ _ _ _ _ _ _ (KS s sigma) K) |].
    exact (kreach_sat _ _ _ _ _ _ _ (sat_later _ _ _ Ha) K).
  - intros E1 E1' D1 K; exact (HBr _ _ _ (kreach_trans _ _ _ _ _ _ _ _ _ (KS s sigma) K)).
  - unfold equiv_fun.
    refine (cper_l_ccof _ _ _ _ _ _ GE (creg_eval _ _ _ GE) (ccof_sym _ _ (ccof_eval_fst _ _ _ GE)) _).
    exact (cper_r_ccof _ _ _ _ _ _ GE (creg_eval _ _ _ GE') (ccof_sym _ _ (ccof_eval_fst _ _ _ GE')) PF).
  - exact (icc_com s sigma).
Qed.

(** The contractions of the two equivalences at the two compositions are
    related at the contractible closure of the left fiber. *)
Theorem icc_contr s : Semantics.sat (dcomp s delta) (csubst1 r' a) -> forall sigma,
  cper (contractible (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f)) v))
    (cenv_shift sigma (cenv_shift s rho)) (dcomp sigma (dcomp s delta))
    (ceval (app (snd (tm_dsubst1 r' f)) v) (cenv_shift sigma (cenv_shift s rho)) (dcomp sigma (dcomp s delta)))
    (ceval (app (snd (tm_dsubst1 r1' f')) v') (cenv_shift sigma (cenv_shift s rho'))
       (dcomp sigma (dcomp s delta))).
Proof.
  intros Ha sigma; pose proof (GS s sigma _ G) as GE; pose proof (GS s sigma _ G') as GE'.
  apply (cper_equiv_contr _ _ _ _ _ _ _ _ _ GE GE'); [| | exact (icc_equiv s sigma Ha) | exact (icc_com s sigma)].
  - intros E1 D1 K; destruct (kreach_swap _ _ _ _ _ _ (cenv_shift sigma (cenv_shift s rho')) K) as (E1' & K').
    apply (cteq_refl _ _ _ (ty_dsubst1 r1' T') E1' D1).
    apply HTr; [exact (kreach_trans _ _ _ _ _ _ _ _ _ (KS s sigma) K') |].
    exact (kreach_sat _ _ _ _ _ _ _ (sat_later _ _ _ Ha) K').
  - intros E1 D1 K; destruct (kreach_swap _ _ _ _ _ _ (cenv_shift sigma (cenv_shift s rho')) K) as (E1' & K').
    apply (cteq_refl _ _ _ (ty_dsubst1 r1' B') E1' D1).
    exact (HBr _ _ _ (kreach_trans _ _ _ _ _ _ _ _ _ (KS s sigma) K')).
Qed.

End IcContr.
