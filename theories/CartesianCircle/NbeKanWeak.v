(** Weak glue in C3's completeness model: [wglue (α ↦ h) (b) (β ↦ g)]
    is related at a Glue closure to another weak glue, given related
    fibers where [α] holds, related bases, related [unglue]s equal to
    the base where [β] holds, the fiber's path equal to the [unglue]
    where both hold, the equivalences' functions related where [α]
    holds, and the Kan predicate at [B] at every later stage; its
    [hcom] in [B] is related, where [β] holds, to the [unglue].

    Source: Written here, following C2's NbeKanWeak.v (CartesianGlue),
    unchanged; C2's file follows C2's OpenWeakGlue.v
    ([ocomp_wglue]), for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.11 ([wglue], p. 448).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeKanWhcom, CartesianCircle.NbeLineStage,
    CartesianCircle.NbeSplit, CartesianCircle.NbeSemSigma,
    CartesianCircle.NbeSubst, CartesianCircle.NbePerShiftGlue,
    CartesianCircle.ComGlue,
    CartesianInterval.InstanceLaws, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianCircle Require Export NbeKanWhcom.
From Loquat.CartesianCircle Require Import NbeLineStage NbeSplit NbeSemSigma NbeSubst
  NbePerShiftGlue ComGlue.
Import ListNotations.

(** * The [hcom] *)

(** Weak glue's [hcom] in [B] is related to another, and where [α]
    holds it is related to what the other fiber's path at [0] is. *)
Lemma wglue_hcom a a' c c' T B B' f f' h h' b b' g g' E E' D : cereg E -> cereg E' ->
  wt_hyps B B' T a a' c f f' h h' g g' b E E' D ->
  (forall s, Semantics.sat (dcomp s D) c <-> Semantics.sat (dcomp s D) c') ->
  cper B E D (ceval b E D) (ceval b' E' D) ->
  ckan_at (ty_dshift B) (ty_dshift B') E E' D ->
  cper B E D (ceval (hcom B d1 d0 (cor a c) (wglue_tube a f h c g) b) E D)
    (ceval (hcom B' d1 d0 (cor a' c') (wglue_tube a' f' h' c' g') b') E' D) /\
  (Semantics.sat D a -> forall Z, cper B E D (cpapp (csnd (ceval h' E' D)) d0) Z ->
   cper B E D (ceval (hcom B d1 d0 (cor a c) (wglue_tube a f h c g) b) E D) Z).
Proof.
  intros GE GE' HW Ec Hb KE.
  destruct (wglue_tube_prem B B' T a a' c c' f f' h h' g g' b E E' D GE GE' HW) as (Ht & Htb).
  destruct HW as (HB & Ea & _).
  pose proof (cteq_ext _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ GE) GE (cereg_shift _ _ GE') GE'
    (ceenv_shift_id _ GE) (dcomp_id_l _) (ceenv_shift_id _ GE') (dcomp_id_l _) (HB dvar)) as HB0.
  assert (HA : forall sigma x, cteq (ty_dshift B) (cenv_shift sigma E) (dscons x (dcomp sigma D))
                 (ty_dshift B') (cenv_shift sigma E') (dscons x (dcomp sigma D)))
    by (intros sigma x; exact (proj2 (proj2 (cper_cteq_sim B) _ _ _ _ _ _ _ _ _ _ _
          (cereg_shift _ _ GE) (cereg_shift _ _ GE) (cereg_shift _ _ GE') (cereg_shift _ _ GE')
          (cclo_sim_dshift _ _ _ x) (cclo_sim_dshift _ _ _ x)) (HB sigma))).
  assert (Eac : forall sigma, Semantics.sat (dcomp sigma D) (cor a c) <->
                  Semantics.sat (dcomp sigma D) (cor a' c'))
    by (intros sigma; cbn [Semantics.sat]; rewrite (Ea sigma), (Ec sigma); reflexivity).
  assert (Hb2 : cper (ty_dshift B) E (dscons (dsubst D d1) D) (ceval b E D) (ceval b' E' D))
    by (apply (cper_dshift _ _ _ _ _ _ GE), Hb).
  destruct (KE d1 d1 d0 d0 (cor a c) (cor a' c') (wglue_tube a f h c g) (wglue_tube a' f' h' c' g')
    b b' eq_refl eq_refl Eac HA Hb2 Ht Htb) as (P & Q & _).
  cbn [dsubst] in P, Q; split; [exact (proj1 (cper_dshift _ _ _ _ _ _ GE) P) |].
  (* where [α] holds, the [hcom] is the other tube at [0], the other fiber's path *)
  intros Ha Z PZ.
  assert (Ha' : Semantics.sat D a').
  { apply (Semantics.sat_ext _ _ _ (dcomp_id_l D)), Ea,
      (Semantics.sat_ext _ _ _ (dcomp_id_l D)), Ha. }
  specialize (Q (or_introl Ha)); apply (proj1 (cper_dshift _ _ _ _ _ _ GE)) in Q.
  assert (He : entails [] (csubst (dscons d0 D) (cshift a')))
    by (apply sat_entails_nil, Semantics.sat_cshift, Ha').
  apply (cper_r_ccof _ _ _ _ _ _ GE (creg_eval _ _ _ GE') (ccof_split_l _ _ _ _ _ _ GE' He)) in Q.
  exact (cper_trans _ _ _ _ _ _ _ _ _ HB0 Q (cper_l_wpath0 _ _ _ _ _ _ _ _ GE GE' PZ)).
Qed.

(** Where [β] holds, weak glue's [hcom] in [B] is related to the
    [unglue], by the tube's [β]-face at [0]. *)
Lemma wglue_hcom_ung a a' c c' T B B' f f' h h' b b' g g' E E' D : cereg E -> cereg E' ->
  wt_hyps B B' T a a' c f f' h h' g g' b E E' D ->
  (forall s, Semantics.sat (dcomp s D) c <-> Semantics.sat (dcomp s D) c') ->
  cper B E D (ceval b E D) (ceval b' E' D) ->
  ckan_at (ty_dshift B) (ty_dshift B') E E' D -> Semantics.sat D c ->
  cper B E D (ceval (hcom B d1 d0 (cor a c) (wglue_tube a f h c g) b) E D)
    (ceval (unglue a f g) E D).
Proof.
  intros GE GE' HW Ec Hb KE Hc.
  destruct (wglue_tube_prem B B' T a a' c c' f f' h h' g g' b E E' D GE GE' HW) as (Ht & Htb).
  pose proof HW as (HB & Ea & Hh & Hu & Hpu & _).
  pose proof (cteq_ext _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ GE) GE (cereg_shift _ _ GE') GE'
    (ceenv_shift_id _ GE) (dcomp_id_l _) (ceenv_shift_id _ GE') (dcomp_id_l _) (HB dvar)) as HB0.
  assert (HA : forall sigma x, cteq (ty_dshift B) (cenv_shift sigma E) (dscons x (dcomp sigma D))
                 (ty_dshift B') (cenv_shift sigma E') (dscons x (dcomp sigma D)))
    by (intros sigma x; exact (proj2 (proj2 (cper_cteq_sim B) _ _ _ _ _ _ _ _ _ _ _
          (cereg_shift _ _ GE) (cereg_shift _ _ GE) (cereg_shift _ _ GE') (cereg_shift _ _ GE')
          (cclo_sim_dshift _ _ _ x) (cclo_sim_dshift _ _ _ x)) (HB sigma))).
  assert (Eac : forall sigma, Semantics.sat (dcomp sigma D) (cor a c) <->
                  Semantics.sat (dcomp sigma D) (cor a' c'))
    by (intros sigma; cbn [Semantics.sat]; rewrite (Ea sigma), (Ec sigma); reflexivity).
  assert (Hb2 : cper (ty_dshift B) E (dscons (dsubst D d1) D) (ceval b E D) (ceval b' E' D))
    by (apply (cper_dshift _ _ _ _ _ _ GE), Hb).
  destruct (KE d1 d1 d0 d0 (cor a c) (cor a' c') (wglue_tube a f h c g) (wglue_tube a' f' h' c' g')
    b b' eq_refl eq_refl Eac HA Hb2 Ht Htb) as (_ & Q & _).
  cbn [dsubst] in Q; specialize (Q (or_intror Hc)); apply (proj1 (cper_dshift _ _ _ _ _ _ GE)) in Q.
  (* the other tube at [0] is the [unglue], shifted past the line *)
  pose proof (fun s y Ha => proj1 (proj2 (cper_hfiber_parts _ _ _ _ _ _ _ _
    (cereg_shift s _ GE) (Hh s Ha))) y) as Hp.
  pose proof (wglue_tube_ung_r B B' a a' c c' f f' h h' g g' E E' D GE GE' HB Ea Hp Hu Hpu d0 Hc)
    as R; apply (proj1 (cper_dshift _ _ _ _ _ _ GE)) in R.
  set (U := ceval (unglue a f g) E D).
  assert (UU : cper B E D U U).
  { refine (cper_refl _ _ _ _ _ _ _ _ HB0 (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ GE) GE
      (ceenv_shift_id _ GE) (dcomp_id_l _) _ _ (creg_eval _ _ _ GE) (creg_eval _ _ _ GE')
      (Hu dvar (sat_later dvar _ _ Hc))));
      apply comp_eq_eval; first [apply ceenv_shift_id; assumption | apply dcomp_id_l]. }
  assert (UL : cper B E D U (ceval (tm_dshift (unglue a f g)) E (dscons d0 D))).
  { apply (cper_r_eq _ _ _ _ _ _ GE (creg_eval _ _ _ GE) (comp_eq_shift_id _ (creg_eval _ _ _ GE))).
    apply (cper_r_wung _ _ _ _ _ _ _ _ _ GE GE).
    apply (cper_r_eq _ _ _ _ (comp_shift dvar U)); [exact GE | apply creg_eval, cereg_shift, GE |
      apply comp_eq_eval_shift, GE |].
    exact (cper_r_eq _ _ _ _ _ _ GE (creg_shift _ _ (creg_eval _ _ _ GE))
      (comp_eq_sym _ _ (comp_eq_shift_id _ (creg_eval _ _ _ GE))) UU). }
  exact (cper_trans _ _ _ _ _ _ _ _ _ HB0 Q (cper_trans _ _ _ _ _ _ _ _ _ HB0 R
    (cper_sym _ _ _ _ _ _ _ _ HB0 UL))).
Qed.

(** * Weak glue *)

Section Weak.

Variables (a a' c c' : cof) (T T' B B' : ty) (f f' h h' b b' g g' : tm) (rho rho' : cenv)
  (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (W : wt_hyps B B' T a a' c f f' h h' g g' b rho rho' delta)
  (Ec : forall s, Semantics.sat (dcomp s delta) c <-> Semantics.sat (dcomp s delta) c')
  (HT : forall s, decide [] (csubst (dcomp s delta) a) = true ->
     cteq T (cenv_shift s rho) (dcomp s delta) T' (cenv_shift s rho') (dcomp s delta))
  (HF : forall s, decide [] (csubst (dcomp s delta) a) = true -> forall x x',
     cper T (cenv_shift s rho) (dcomp s delta) x x' ->
     cper B (cenv_shift s rho) (dcomp s delta)
       (capp (cfst (ceval f (cenv_shift s rho) (dcomp s delta))) x)
       (capp (cfst (ceval f' (cenv_shift s rho') (dcomp s delta))) x'))
  (Hb : cper B rho delta (ceval b rho delta) (ceval b' rho' delta))
  (K0 : ckan_at (ty_dshift B) (ty_dshift B') rho rho' delta)
  (K : forall s, ckan_at (ty_dshift B) (ty_dshift B') (cenv_shift s rho) (cenv_shift s rho')
     (dcomp s delta)).

(** Where [α] holds, the [hcom] is the function at the first
    component, by the [hcom] at the later stage. *)
Lemma wglue_fus s : decide [] (csubst (dcomp s delta) a) = true ->
  cper B (cenv_shift s rho) (dcomp s delta)
    (capp (cfst (ceval f (cenv_shift s rho) (dcomp s delta))) (comp_shift s (ceval (fst h) rho delta)))
    (comp_shift s (ceval (hcom B d1 d0 (cor a c) (wglue_tube a f h c g) b) rho delta)).
Proof.
  intros Hs; pose proof W as (HB & _ & Hh & _).
  assert (GS : forall s, cereg (cenv_shift s rho)) by (intros; apply cereg_shift, G).
  assert (GS' : forall s, cereg (cenv_shift s rho')) by (intros; apply cereg_shift, G').
  assert (Hs' : Semantics.sat (dcomp s delta) a) by (apply InstanceLaws.decide_csubst, Hs).
  pose proof (cper_hfiber_parts _ _ _ _ _ _ _ _ (GS s) (Hh s Hs')) as Parts.
  assert (Ecs : forall s0, Semantics.sat (dcomp s0 (dcomp s delta)) c <->
                  Semantics.sat (dcomp s0 (dcomp s delta)) c').
  { intros s0; rewrite !(Semantics.sat_ext _ _ _ (fun n => eq_sym (dcomp_assoc s0 s delta n))).
    apply Ec. }
  assert (Hbs : cper B (cenv_shift s rho) (dcomp s delta)
                  (ceval b (cenv_shift s rho) (dcomp s delta))
                  (ceval b' (cenv_shift s rho') (dcomp s delta))).
  { pose proof (cper_shift _ _ _ _ _ s G Hb) as P.
    apply (cper_l_eq _ _ _ _ _ _ (GS s) (creg_eval _ _ _ (GS s)) (comp_eq_eval_shift _ _ _ _ G))
      in P.
    exact (cper_r_eq _ _ _ _ _ _ (GS s) (creg_eval _ _ _ (GS' s))
      (comp_eq_eval_shift _ _ _ _ G') P). }
  destruct (wglue_hcom a a' c c' T B B' f f' h h' b b' g g' _ _ _ (GS s) (GS' s)
    (wt_hyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G' W) Ecs Hbs (K s)) as (_ & Q).
  apply (cper_r_eq _ _ _ _ (ceval (hcom B d1 d0 (cor a c) (wglue_tube a f h c g) b)
    (cenv_shift s rho) (dcomp s delta)));
    [apply GS | apply creg_shift, creg_eval, G | apply comp_eq_sym, comp_eq_eval_shift, G |].
  apply (cper_sym _ _ _ _ _ _ _ _ (HB s)), (Q Hs').
  apply (cper_r_eq _ _ _ _ (capp (cfst (ceval f (cenv_shift s rho) (dcomp s delta)))
    (ceval (fst h) (cenv_shift s rho) (dcomp s delta))));
    [apply GS | apply creg_app; [apply creg_fst, creg_eval, GS | apply creg_shift, creg_eval, G] |
     apply comp_eq_app; [apply comp_eq_refl | apply comp_eq_sym, comp_eq_eval_shift, G] |].
  apply (cper_r_ccof _ _ _ _ (capp (ceval (equiv_fun f) (cenv_shift s rho) (dcomp s delta))
    (cfst (ceval h (cenv_shift s rho) (dcomp s delta)))));
    [apply GS | apply creg_app; [apply creg_fst, creg_eval, GS | apply creg_eval, GS] | |
     exact (proj1 (proj2 (proj2 (proj2 Parts))))].
  apply ccof_app; [apply creg_eval, GS | apply creg_fst, creg_eval, GS |
    apply creg_fst, creg_eval, GS | apply creg_eval, GS | apply ccof_eval_fst, GS |
    apply ccof_sym, ccof_eval_fst, GS].
Qed.

(** Weak glue is a [glue] of the fiber's first component and the
    [hcom], which, where [α] holds, is the equivalence's function at
    the first component, as the fiber's path at [0] is. *)
Theorem cper_wglue :
  cper (TGlue a T f B) rho delta (ceval (wglue a f B h b c g) rho delta)
    (ceval (wglue a' f' B' h' b' c' g') rho' delta).
Proof.
  rewrite !wglue_unfold; pose proof W as (HB & Ea & Hh & _).
  assert (GS : forall s, cereg (cenv_shift s rho)) by (intros; apply cereg_shift, G).
  assert (GS' : forall s, cereg (cenv_shift s rho')) by (intros; apply cereg_shift, G').
  assert (Da : forall s, decide [] (csubst (dcomp s delta) a) = true ->
                 Semantics.sat (dcomp s delta) a)
    by (intros s; apply InstanceLaws.decide_csubst).
  pose proof (fun s Hs => cper_hfiber_parts _ _ _ _ _ _ _ _ (GS s) (Hh s (Da s Hs))) as Parts.
  pose proof (cteq_ext _ _ _ _ _ _ _ _ _ _ (GS _) G (GS' _) G'
    (ceenv_shift_id _ G) (dcomp_id_l _) (ceenv_shift_id _ G') (dcomp_id_l _) (HB dvar)) as HB0.
  apply cper_glue_at; [exact G | exact G' | exact (cteq_refl _ _ _ _ _ _ HB0) | | | | | |].
  - intros s; apply Bool.eq_true_iff_eq; rewrite !InstanceLaws.decide_csubst; apply Ea.
  - intros s Hs; exact (cteq_refl _ _ _ _ _ _ (HT s Hs)).
  - (* the first components, from the fibers *)
    intros s Hs.
    apply (cper_l_eq _ _ _ (ceval (fst h) (cenv_shift s rho) (dcomp s delta)));
      [apply GS | apply creg_shift, creg_eval, G | apply comp_eq_sym, comp_eq_eval_shift, G |].
    apply (cper_r_eq _ _ _ _ (ceval (fst h') (cenv_shift s rho') (dcomp s delta)));
      [apply GS | apply creg_shift, creg_eval, G' | apply comp_eq_sym, comp_eq_eval_shift, G' |].
    apply (cper_l_ccof _ _ _ _ _ _ (GS s) (creg_eval _ _ _ (GS s))
      (ccof_sym _ _ (ccof_eval_fst _ _ _ (GS s)))).
    apply (cper_r_ccof _ _ _ _ _ _ (GS s) (creg_eval _ _ _ (GS' s))
      (ccof_sym _ _ (ccof_eval_fst _ _ _ (GS' s)))).
    exact (proj1 (Parts s Hs)).
  - exact (proj1 (wglue_hcom a a' c c' T B B' f f' h h' b b' g g' rho rho' delta G G' W Ec Hb K0)).
  - intros s Hs x x' P.
    exact (cper_trans _ _ _ _ _ _ _ _ _ (HB s) (HF s Hs x x' P) (cper_sym _ _ _ _ _ _ _ _ (HB s)
      (HF s Hs x' x' (cper_refl_r _ _ _ _ _ _ _ _ (HT s Hs) P)))).
  - exact wglue_fus.
Qed.

End Weak.
