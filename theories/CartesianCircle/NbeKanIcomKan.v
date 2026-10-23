(** The premises of the incoherent composition from the fibers and the
    line of [B], for the aligned composition's widened tube, in C3's
    completeness model: NbeKanAlign.v's [ic_kan] of the widened tube of
    [ckan_at_glue_glue] (NbeKanGlue.v), from the Kan predicates of [B],
    of the constant lines at [B⟨r'/z⟩] and [T⟨r'/z⟩], also with a
    dimension inserted, and the types at [r'] equal at every pair of
    environments reached. The fiber over the composition in [B] is Kan
    by [ckan_at_hfiber] (NbeKanFiber.v), its parts read at the stage
    with the line's dimension dropped; the last two clauses are
    NbeKanIcomContr.v's.

    Source: Written here, following C2's NbeKanIcomKan.v (CartesianGlue),
    unchanged; C2's file was written for the composition at Glue types of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, Mathematical Structures
    in Computer Science 31, 2021, published version, §2.11 (p. 449), whose
    contractibility step reads the fibers of §2.7 ([HFiber] and
    equivalences, p. 443), read in the completeness model of NbePer.v.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeKanIcomContr, CartesianCircle.NbeKanAlign,
    CartesianCircle.NbeKanFiber, CartesianCircle.NbeKanExt,
    CartesianCircle.NbeLineStage, CartesianCircle.ComGlueLaws,
    CartesianCircle.Equivalences, CartesianInterval.Stages,
    CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stages InstanceLaws.
From Loquat.CartesianCircle Require Export NbeKanIcomContr NbeKanAlign.
From Loquat.CartesianCircle Require Import NbeKanFiber NbeKanExt NbeLineStage ComGlueLaws Equivalences.
Import ListNotations.

(** * Parts read with a dimension inserted *)

Lemma csim_eval_dshift t E D x : csim (ceval (tm_dshift t) E (dscons x D)) (ceval t E D).
Proof.
  apply csim_eval; intros m; exists (fun n => n), dshift; rewrite tm_ren_id.
  split; [reflexivity | split; [intros i; reflexivity | intros k s; apply rsim_refl]].
Qed.

Lemma ty_dshift_pi_fun T B : TPi (ty_dshift T) (ty_ren S (ty_dshift B)) = ty_dshift (TPi T (ty_ren S B)).
Proof. unfold ty_dshift; cbn [ty_dsubst]; rewrite ty_dsubst_ren; reflexivity. Qed.

Lemma ty_dswap_dshift2 X : ty_dsubst dswap (ty_dshift (ty_dshift X)) = ty_dshift (ty_dshift X).
Proof. unfold ty_dshift; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros n; reflexivity. Qed.

(** The parts of a fiber whose line is constant are valid at every
    point of the line where they are valid at every later stage. *)
Lemma fiber_ok_dshift T B F v E D : cereg E ->
  (forall sigma, cteq B (cenv_shift sigma E) (dcomp sigma D) B (cenv_shift sigma E) (dcomp sigma D)) ->
  (forall sigma, cper (TPi T (ty_ren S B)) (cenv_shift sigma E) (dcomp sigma D)
     (ceval F (cenv_shift sigma E) (dcomp sigma D)) (ceval F (cenv_shift sigma E) (dcomp sigma D))) ->
  (forall sigma, cper B (cenv_shift sigma E) (dcomp sigma D)
     (ceval v (cenv_shift sigma E) (dcomp sigma D)) (ceval v (cenv_shift sigma E) (dcomp sigma D))) ->
  fiber_ok (ty_dshift T) (ty_dshift B) (tm_dshift F) (tm_dshift v) E D.
Proof.
  intros G HB HF Hv sigma x; cbv zeta.
  assert (GE : cereg (cenv_shift sigma E)) by apply cereg_shift, G.
  assert (L : forall X w, cper X (cenv_shift sigma E) (dcomp sigma D)
      (ceval w (cenv_shift sigma E) (dcomp sigma D)) (ceval w (cenv_shift sigma E) (dcomp sigma D)) ->
    cper (ty_dshift X) (cenv_shift sigma E) (dscons x (dcomp sigma D))
      (ceval (tm_dshift w) (cenv_shift sigma E) (dscons x (dcomp sigma D)))
      (ceval (tm_dshift w) (cenv_shift sigma E) (dscons x (dcomp sigma D)))).
  { intros X w P; apply (cper_dshift _ _ _ _ _ _ GE).
    pose proof (creg_eval (tm_dshift w) _ (dscons x (dcomp sigma D)) GE) as R.
    apply (cper_l_sim _ _ _ _ _ _ GE R (csim_eval_dshift _ _ _ _)).
    exact (cper_r_sim _ _ _ _ _ _ GE R (csim_eval_dshift _ _ _ _) P). }
  split; [| split; [rewrite ty_dshift_pi_fun |]]; [| apply L, HF | apply L, Hv].
  exact (proj2 (proj2 (cper_cteq_sim B) _ _ _ _ _ _ _ _ _ _ _ GE GE GE GE
    (cclo_sim_dshift _ _ _ x) (cclo_sim_dshift _ _ _ x)) (HB sigma)).
Qed.

(** Two function types whose types are equal at every pair reached are
    equal. *)
Lemma cteq_fun_reached T B T' B' E E' D : cereg E -> cereg E' ->
  (forall E1 E1' D1, kreach E E' D E1 E1' D1 -> cteq T E1 D1 T' E1' D1) ->
  (forall E1 E1' D1, kreach E E' D E1 E1' D1 -> cteq B E1 D1 B' E1' D1) ->
  cteq (TPi T (ty_ren S B)) E D (TPi T' (ty_ren S B')) E' D.
Proof.
  intros G G' HT HB; cbn [cteq ty_head]; split; [intros xi sigma; exact (HT _ _ _ (kreach_ren1 _ _ _ _ _)) |].
  intros xi sigma u u' Hu; destruct (cper_reg _ _ _ _ _ Hu) as (Ru & Ru').
  assert (G2 : cereg (cenv_ren xi (cenv_shift sigma E))) by (apply cereg_ren, cereg_shift, G).
  assert (G2' : cereg (cenv_ren xi (cenv_shift sigma E'))) by (apply cereg_ren, cereg_shift, G').
  apply (proj2 (proj2 (cper_cteq_sim B) _ _ _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ru G2) G2
    (cereg_ccons _ _ Ru' G2') G2' (cclo_sim_ren_cons B _ _ _) (cclo_sim_ren_cons B' _ _ _))).
  exact (HB _ _ _ (kreach_ren1 _ _ _ _ _)).
Qed.

(** * The premises of the widened tube *)

Section IcKan.

Variables (a a' c c' : cof) (T T' B B' : ty) (f f' t t' b b' : tm) (r r1 r' r1' : dim)
  (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (H : ic_hyps a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b')
  (KT : forall s, Semantics.sat (dcomp s delta) (call a) ->
     forall sigma y, ckan_at (ty_dsubst (dup dshift) T) (ty_dsubst (dup dshift) T')
       (cenv_shift sigma (cenv_shift s rho)) (cenv_shift sigma (cenv_shift s rho'))
       (dscons y (dcomp sigma (dcomp s delta))))
  (KB : forall s, ckan_at B B' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta))
  (KB0 : forall s, ckan_at (ty_dshift (ty_dsubst1 r' B)) (ty_dshift (ty_dsubst1 r1' B'))
     (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta))
  (KB1 : forall s sigma y, ckan_at (ty_dshift (ty_dshift (ty_dsubst1 r' B)))
     (ty_dshift (ty_dshift (ty_dsubst1 r1' B')))
     (cenv_shift sigma (cenv_shift s rho)) (cenv_shift sigma (cenv_shift s rho'))
     (dscons y (dcomp sigma (dcomp s delta))))
  (KT0 : forall s, Semantics.sat (dcomp s delta) (csubst1 r' a) ->
     ckan_at (ty_dshift (ty_dsubst1 r' T)) (ty_dshift (ty_dsubst1 r1' T'))
       (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta))
  (KT1 : forall s, Semantics.sat (dcomp s delta) (csubst1 r' a) -> forall sigma y,
     ckan_at (ty_dshift (ty_dshift (ty_dsubst1 r' T))) (ty_dshift (ty_dshift (ty_dsubst1 r1' T')))
       (cenv_shift sigma (cenv_shift s rho)) (cenv_shift sigma (cenv_shift s rho'))
       (dscons y (dcomp sigma (dcomp s delta))))
  (HTr : forall E1 E1' D1, kreach rho rho' delta E1 E1' D1 -> Semantics.sat D1 (csubst1 r' a) ->
     cteq (ty_dsubst1 r' T) E1 D1 (ty_dsubst1 r1' T') E1' D1)
  (HBr : forall E1 E1' D1, kreach rho rho' delta E1 E1' D1 ->
     cteq (ty_dsubst1 r' B) E1 D1 (ty_dsubst1 r1' B') E1' D1).

Let W := tsplit (cshift c) t (cshift (call a)) (fill T r c t b).
Let W' := tsplit (cshift c') t' (cshift (call a')) (fill T' r1 c' t' b').
Let v := com B r r' (cor c (call a)) (unglue a f W) (unglue (csubst1 r a) (tm_dsubst1 r f) b).
Let v' := com B' r1 r1' (cor c' (call a')) (unglue a' f' W') (unglue (csubst1 r1 a') (tm_dsubst1 r1 f') b').

Let HW : ic_hyps a T f B a' T' f' B' rho rho' delta r r1 r' r1' (cor c (call a)) (cor c' (call a'))
  W W' b b'.
Proof. exact (ica_hyps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H KT). Qed.

Let GS s sigma E : cereg E -> cereg (cenv_shift sigma (cenv_shift s E)).
Proof. intros; apply cereg_shift, cereg_shift; assumption. Qed.

Let KS s sigma : kreach rho rho' delta (cenv_shift sigma (cenv_shift s rho))
  (cenv_shift sigma (cenv_shift s rho')) (dcomp sigma (dcomp s delta)).
Proof. apply kreach_shift, kreach_shift, kreach_refl. Qed.

(** The functions of the two equivalences at [r'], related at the left
    function type, which equals the right one. *)
Lemma ick_fun s sigma : Semantics.sat (dcomp s delta) (csubst1 r' a) ->
  let E := cenv_shift sigma (cenv_shift s rho) in let E' := cenv_shift sigma (cenv_shift s rho') in
  let D := dcomp sigma (dcomp s delta) in
  cteq (TPi (ty_dsubst1 r' T) (ty_ren S (ty_dsubst1 r' B))) E D
    (TPi (ty_dsubst1 r1' T') (ty_ren S (ty_dsubst1 r1' B'))) E' D /\
  cper (TPi (ty_dsubst1 r' T) (ty_ren S (ty_dsubst1 r' B))) E D
    (ceval (equiv_fun (tm_dsubst1 r' f)) E D) (ceval (equiv_fun (tm_dsubst1 r1' f')) E' D).
Proof.
  intros Ha E E' D; pose proof (GS s sigma _ G) as GE; pose proof (GS s sigma _ G') as GE'.
  split.
  - apply (cteq_fun_reached _ _ _ _ _ _ _ GE GE').
    + intros E1 E1' D1 K; apply HTr; [exact (kreach_trans _ _ _ _ _ _ _ _ _ (KS s sigma) K) |].
      exact (kreach_sat _ _ _ _ _ _ _ (sat_later _ _ _ Ha) K).
    + intros E1 E1' D1 K; exact (HBr _ _ _ (kreach_trans _ _ _ _ _ _ _ _ _ (KS s sigma) K)).
  - pose proof (icc_equiv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' HW s sigma Ha) as P.
    unfold equiv in P; destruct P as (Rf & Rf' & PF & _).
    change (cper (TPi (ty_dsubst1 r' T) (ty_ren S (ty_dsubst1 r' B))) E D
      (cfst (ceval (tm_dsubst1 r' f) E D)) (cfst (ceval (tm_dsubst1 r1' f') E' D))) in PF.
    unfold equiv_fun.
    refine (cper_l_ccof _ _ _ _ _ _ GE (creg_eval _ _ _ GE) (ccof_sym _ _ (ccof_eval_fst _ _ _ GE)) _).
    exact (cper_r_ccof _ _ _ _ _ _ GE (creg_eval _ _ _ GE') (ccof_sym _ _ (ccof_eval_fst _ _ _ GE')) PF).
Qed.

(** The fiber over the composition in [B] is Kan where the cofibration
    holds at [r']. *)
Lemma ick_fiber s : Semantics.sat (dcomp s delta) (csubst1 r' a) ->
  ckan_at (ty_dshift (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f)) v))
    (ty_dshift (hfiber (ty_dsubst1 r1' T') (ty_dsubst1 r1' B') (equiv_fun (tm_dsubst1 r1' f')) v'))
    (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta).
Proof.
  intros Ha; unfold ty_dshift at 1 2; rewrite !ty_dsubst_hfiber; fold ty_dshift tm_dshift.
  assert (Gs : cereg (cenv_shift s rho)) by apply cereg_shift, G.
  assert (Gs' : cereg (cenv_shift s rho')) by apply cereg_shift, G'.
  pose proof (fun sigma => icc_com _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' HW KB s sigma) as Pv.
  apply (ckan_at_hfiber _ _ _ _ _ _ _ _ _ _ _ Gs Gs' (KT0 s Ha)).
  - intros sigma y; rewrite !ty_dsubst_up_shift; exact (KT1 s Ha sigma y).
  - intros sigma y; rewrite !ty_dswap_dshift2; exact (KB1 s sigma y).
  - apply (fiber_ok_dshift _ _ _ _ _ _ Gs); intros sigma.
    + exact (cteq_refl _ _ _ _ _ _ (HBr _ _ _ (KS s sigma))).
    + destruct (ick_fun s sigma Ha) as (CP & P); exact (cper_refl _ _ _ _ _ _ _ _ CP P).
    + exact (cper_refl _ _ _ _ _ _ _ _ (HBr _ _ _ (KS s sigma)) (Pv sigma)).
  - apply (fiber_ok_dshift _ _ _ _ _ _ Gs'); intros sigma.
    + exact (cteq_refl _ _ _ _ _ _ (cteq_sym _ _ _ _ _ _ (HBr _ _ _ (KS s sigma)))).
    + destruct (ick_fun s sigma Ha) as (CP & P).
      exact (cper_refl_r _ _ _ _ _ _ _ _ (cteq_sym _ _ _ _ _ _ CP) (proj1 (cper_teq _ _ _ _ _ _ _ _ CP) P)).
    + pose proof (HBr _ _ _ (KS s sigma)) as CB.
      exact (cper_refl_r _ _ _ _ _ _ _ _ (cteq_sym _ _ _ _ _ _ CB) (proj1 (cper_teq _ _ _ _ _ _ _ _ CB) (Pv sigma))).
Qed.

(** The premises of the incoherent composition hold of the widened
    tube. *)
Theorem ic_kan_widened :
  ic_kan a T f B a' T' f' B' rho rho' delta r r1 r' r1' (cor c (call a)) (cor c' (call a')) W W' b b'.
Proof.
  split; [exact KB |]; split.
  { exact (ckan_at_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') G G'
      (ceenv_shift_id _ G) (ceenv_shift_id _ G') (dcomp_id_l _) (KB0 dvar)). }
  split; [exact KB0 |]; split; [exact ick_fiber |]; split.
  - exact (icc_fiber_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' HW KB HTr HBr).
  - exact (icc_contr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' HW KB HTr HBr).
Qed.

End IcKan.
