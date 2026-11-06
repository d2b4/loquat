(** The tube of weak glue in C4's completeness model (C4's Norm, part
    (n3d8g5c), docs/plans/c4-norm.md): the tube of the [hcom] in [B]
    that weak glue takes, the fiber's path where [α] holds and the
    [unglue] where [β] holds, is related to another such tube at every
    stage and direction where [α ∨ β] holds, each to the [unglue] where
    [β] holds, and at the source [1] to the base.

    Source: Written here, following C3's NbeKanWtube.v
    (CartesianCircle), with C4's relations, whose symmetry and
    transitivity ask no equality of types, so the tube is related with
    no equality of the lines of [B] (C3's [HB] and [wt_line]), and C4's
    NbeSplit.v's [cper_split] asks none either; C3's [cper_unshift] is
    C4's [cper_shift_dvar] (NbeKanWglue.v). C3's file follows C2's
    NbeKanWtube.v (CartesianGlue) and C2's OpenWeakGlue.v
    ([ocomp_wglue], whose tube is computable by [ocomp_on_split]), for
    the definitions of Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.11 ([wglue], p. 448).

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeLineStage.
From Loquat.CartesianUniverses Require Import NbeSplit NbeSemS1indNe NbeShiftLaws ComGlue.
Import ListNotations.

(** * The tube *)

(** The tube of weak glue's [hcom] in [B]: where [α] holds, the
    fiber's path; where [β] holds, the [unglue]. *)
Definition wglue_tube (a : cof) (f h : tm) (c : cof) (g : tm) : tm :=
  tsplit (cshift a) (papp (tm_dshift (snd h)) (dvar 0)) (cshift c) (tm_dshift (unglue a f g)).

Lemma wglue_unfold a f B h b c g :
  wglue a f B h b c g = glue a (fst h) (hcom B d1 d0 (cor a c) (wglue_tube a f h c g) b).
Proof. reflexivity. Qed.

(** * The tube at one environment and stage *)

Section Tube.

Variables (B B' : ty) (a a' c c' : cof) (f f' h h' g g' b : tm) (E E' : cenv) (D : stage).
Hypotheses (G : cereg E) (G' : cereg E')
  (Ea : forall s, Semantics.sat (dcomp s D) a <-> Semantics.sat (dcomp s D) a')
  (Hp : forall s y, Semantics.sat (dcomp s D) a ->
     cper B (cenv_shift s E) (dcomp s D) (cpapp (csnd (ceval h (cenv_shift s E) (dcomp s D))) y)
       (cpapp (csnd (ceval h' (cenv_shift s E') (dcomp s D))) y))
  (Hu : forall s, Semantics.sat (dcomp s D) c ->
     cper B (cenv_shift s E) (dcomp s D) (ceval (unglue a f g) (cenv_shift s E) (dcomp s D))
       (ceval (unglue a' f' g') (cenv_shift s E') (dcomp s D)))
  (Hpu : forall s y, Semantics.sat (dcomp s D) a -> Semantics.sat (dcomp s D) c ->
     cper B (cenv_shift s E) (dcomp s D) (cpapp (csnd (ceval h (cenv_shift s E) (dcomp s D))) y)
       (ceval (unglue a f g) (cenv_shift s E) (dcomp s D))).

(** The branches at each later stage: the fiber's paths, the
    [unglue]s, and, where both cofibrations hold, the one against the
    other. *)
Lemma wt_pp_refl s x : Semantics.sat (dcomp s D) a ->
  cper (ty_dshift B) (cenv_shift s E) (dcomp s (dscons x D))
    (comp_shift s (ceval (papp (tm_dshift (snd h)) (dvar 0)) E (dscons x D)))
    (comp_shift s (ceval (papp (tm_dshift (snd h)) (dvar 0)) E (dscons x D))).
Proof.
  intros Ha; apply cper_dshift_later; [exact G |].
  apply cper_l_wpath; [apply cereg_shift, G | exact G |].
  apply cper_r_wpath; [apply cereg_shift, G | exact G |].
  exact (cper_refl _ _ _ _ _ (cereg_shift s _ G) (Hp s _ Ha)).
Qed.

Lemma wt_qp s x : Semantics.sat (dcomp s D) a ->
  cper (ty_dshift B) (cenv_shift s E) (dcomp s (dscons x D))
    (comp_shift s (ceval (papp (tm_dshift (snd h')) (dvar 0)) E' (dscons x D)))
    (comp_shift s (ceval (papp (tm_dshift (snd h)) (dvar 0)) E (dscons x D))).
Proof.
  intros Ha; apply cper_dshift_later; [exact G |].
  apply cper_l_wpath; [apply cereg_shift, G | exact G' |].
  apply cper_r_wpath; [apply cereg_shift, G | exact G |].
  exact (cper_sym _ _ _ _ _ (cereg_shift s _ G) (Hp s _ Ha)).
Qed.

Lemma wt_uu_refl s x : Semantics.sat (dcomp s D) c ->
  cper (ty_dshift B) (cenv_shift s E) (dcomp s (dscons x D))
    (comp_shift s (ceval (tm_dshift (unglue a f g)) E (dscons x D)))
    (comp_shift s (ceval (tm_dshift (unglue a f g)) E (dscons x D))).
Proof.
  intros Hc; apply cper_dshift_later; [exact G |].
  apply cper_l_wung; [apply cereg_shift, G | exact G |].
  apply cper_r_wung; [apply cereg_shift, G | exact G |].
  exact (cper_refl _ _ _ _ _ (cereg_shift s _ G) (Hu s Hc)).
Qed.

Lemma wt_vu s x : Semantics.sat (dcomp s D) c ->
  cper (ty_dshift B) (cenv_shift s E) (dcomp s (dscons x D))
    (comp_shift s (ceval (tm_dshift (unglue a' f' g')) E' (dscons x D)))
    (comp_shift s (ceval (tm_dshift (unglue a f g)) E (dscons x D))).
Proof.
  intros Hc; apply cper_dshift_later; [exact G |].
  apply cper_l_wung; [apply cereg_shift, G | exact G' |].
  apply cper_r_wung; [apply cereg_shift, G | exact G |].
  exact (cper_sym _ _ _ _ _ (cereg_shift s _ G) (Hu s Hc)).
Qed.

Lemma wt_pu s x : Semantics.sat (dcomp s D) a -> Semantics.sat (dcomp s D) c ->
  cper (ty_dshift B) (cenv_shift s E) (dcomp s (dscons x D))
    (comp_shift s (ceval (papp (tm_dshift (snd h)) (dvar 0)) E (dscons x D)))
    (comp_shift s (ceval (tm_dshift (unglue a f g)) E (dscons x D))).
Proof.
  intros Ha Hc; apply cper_dshift_later; [exact G |].
  apply cper_l_wpath; [apply cereg_shift, G | exact G |].
  apply cper_r_wung; [apply cereg_shift, G | exact G |].
  exact (Hpu s _ Ha Hc).
Qed.

Lemma wt_qu s x : Semantics.sat (dcomp s D) a -> Semantics.sat (dcomp s D) c ->
  cper (ty_dshift B) (cenv_shift s E) (dcomp s (dscons x D))
    (comp_shift s (ceval (papp (tm_dshift (snd h')) (dvar 0)) E' (dscons x D)))
    (comp_shift s (ceval (tm_dshift (unglue a f g)) E (dscons x D))).
Proof.
  intros Ha Hc; apply cper_dshift_later; [exact G |].
  apply cper_l_wpath; [apply cereg_shift, G | exact G' |].
  apply cper_r_wung; [apply cereg_shift, G | exact G |].
  exact (cper_trans _ _ _ _ _ _ (cereg_shift s _ G) (cper_sym _ _ _ _ _ (cereg_shift s _ G) (Hp s _ Ha))
    (Hpu s _ Ha Hc)).
Qed.

(** Where [α] holds, the tube is related to the fiber's path. *)
Lemma wglue_tube_path_l x : Semantics.sat D a ->
  cper (ty_dshift B) E (dscons x D) (ceval (wglue_tube a f h c g) E (dscons x D))
    (ceval (papp (tm_dshift (snd h)) (dvar 0)) E (dscons x D)).
Proof.
  intros Ha.
  assert (PP : cper (ty_dshift B) E (dscons x D) (ceval (papp (tm_dshift (snd h)) (dvar 0)) E (dscons x D))
                 (ceval (papp (tm_dshift (snd h)) (dvar 0)) E (dscons x D))).
  { apply cper_shift_dvar; [exact G | apply creg_eval, G | apply creg_eval, G |].
    exact (wt_pp_refl dvar x (sat_later dvar _ _ Ha)). }
  unfold wglue_tube; apply cper_split; [exact G | exact G | exact PP | |].
  - intros s Hs; exact (wt_pp_refl s x (proj1 (entails_shift_stage s x D a) Hs)).
  - intros s Hs; exfalso; exact (Hs (proj2 (entails_shift_stage s x D a) (sat_later s _ _ Ha))).
Qed.

(** Where [β] holds, each tube is related to the [unglue]. *)
Lemma wglue_tube_ung_l x : Semantics.sat D c ->
  cper (ty_dshift B) E (dscons x D) (ceval (wglue_tube a f h c g) E (dscons x D))
    (ceval (tm_dshift (unglue a f g)) E (dscons x D)).
Proof.
  intros Hc.
  assert (UU : cper (ty_dshift B) E (dscons x D) (ceval (tm_dshift (unglue a f g)) E (dscons x D))
                 (ceval (tm_dshift (unglue a f g)) E (dscons x D))).
  { apply cper_shift_dvar; [exact G | apply creg_eval, G | apply creg_eval, G |].
    exact (wt_uu_refl dvar x (sat_later dvar _ _ Hc)). }
  pose proof (fun s => sat_later s _ _ Hc) as Hcs.
  unfold wglue_tube; apply cper_split; [exact G | exact G | exact UU | |].
  - intros s Hs; exact (wt_pu s x (proj1 (entails_shift_stage s x D a) Hs) (Hcs s)).
  - intros s _; exact (wt_uu_refl s x (Hcs s)).
Qed.

Lemma wglue_tube_ung_r x : Semantics.sat D c ->
  cper (ty_dshift B) E (dscons x D) (ceval (wglue_tube a' f' h' c' g') E' (dscons x D))
    (ceval (tm_dshift (unglue a f g)) E (dscons x D)).
Proof.
  intros Hc.
  assert (UU : cper (ty_dshift B) E (dscons x D) (ceval (tm_dshift (unglue a f g)) E (dscons x D))
                 (ceval (tm_dshift (unglue a f g)) E (dscons x D))).
  { apply cper_shift_dvar; [exact G | apply creg_eval, G | apply creg_eval, G |].
    exact (wt_uu_refl dvar x (sat_later dvar _ _ Hc)). }
  pose proof (fun s => sat_later s _ _ Hc) as Hcs.
  unfold wglue_tube; apply cper_split; [exact G | exact G' | exact UU | |].
  - intros s Hs; exact (wt_qu s x (proj2 (Ea s) (proj1 (entails_shift_stage s x D a') Hs)) (Hcs s)).
  - intros s _; exact (wt_vu s x (Hcs s)).
Qed.

(** Where [α ∨ β] holds, the two tubes are related: both are related
    to the fiber's path where [α] holds, and to the [unglue] where [β]
    does. *)
Lemma wglue_tube_rel x : Semantics.sat D a \/ Semantics.sat D c ->
  cper (ty_dshift B) E (dscons x D) (ceval (wglue_tube a f h c g) E (dscons x D))
    (ceval (wglue_tube a' f' h' c' g') E' (dscons x D)).
Proof.
  intros H.
  assert (Two : forall d,
    cper (ty_dshift B) E (dscons x D) (ceval (wglue_tube a f h c g) E (dscons x D)) d ->
    cper (ty_dshift B) E (dscons x D) (ceval (wglue_tube a' f' h' c' g') E' (dscons x D)) d ->
    cper (ty_dshift B) E (dscons x D) (ceval (wglue_tube a f h c g) E (dscons x D))
      (ceval (wglue_tube a' f' h' c' g') E' (dscons x D)))
    by (intros d L R; exact (cper_trans _ _ _ _ _ _ G L (cper_sym _ _ _ _ _ G R))).
  destruct H as [Ha | Hc].
  - (* both are related to the fiber's path *)
    set (P := ceval (papp (tm_dshift (snd h)) (dvar 0)) E (dscons x D)).
    assert (PP : cper (ty_dshift B) E (dscons x D) P P).
    { apply cper_shift_dvar; [exact G | apply creg_eval, G | apply creg_eval, G |].
      exact (wt_pp_refl dvar x (sat_later dvar _ _ Ha)). }
    apply (Two P); [exact (wglue_tube_path_l x Ha) | unfold wglue_tube;
      apply cper_split; [exact G | exact G' | exact PP | |]].
    + intros s Hs; exact (wt_qp s x (proj2 (Ea s) (proj1 (entails_shift_stage s x D a') Hs))).
    + intros s Hs; exfalso.
      exact (Hs (proj2 (entails_shift_stage s x D a') (proj1 (Ea s) (sat_later s _ _ Ha)))).
  - (* both are related to the [unglue] *)
    exact (Two _ (wglue_tube_ung_l x Hc) (wglue_tube_ung_r x Hc)).
Qed.

(** At the source [1], the fiber's path ends at the base, and the
    [unglue] is the base. *)
Hypotheses
  (Hp1 : forall s, Semantics.sat (dcomp s D) a ->
     cper B (cenv_shift s E) (dcomp s D) (cpapp (csnd (ceval h (cenv_shift s E) (dcomp s D))) d1)
       (ceval b (cenv_shift s E) (dcomp s D)))
  (Hu1 : forall s, Semantics.sat (dcomp s D) c ->
     cper B (cenv_shift s E) (dcomp s D) (ceval (unglue a f g) (cenv_shift s E) (dcomp s D))
       (ceval b (cenv_shift s E) (dcomp s D))).

Lemma wglue_tube_src : Semantics.sat D a \/ Semantics.sat D c ->
  cper (ty_dshift B) E (dscons d1 D) (ceval (wglue_tube a f h c g) E (dscons d1 D)) (ceval b E D).
Proof.
  intros H.
  assert (Bb : cper (ty_dshift B) E (dscons d1 D) (ceval b E D) (ceval b E D)).
  { apply (cper_dshift _ _ _ _ _ _ G), (cper_eval_dvar _ _ _ _ _ _ G G).
    destruct H as [Ha | Hc];
      [exact (cper_refl_r _ _ _ _ _ (cereg_shift dvar _ G) (Hp1 dvar (sat_later dvar _ _ Ha))) |
       exact (cper_refl_r _ _ _ _ _ (cereg_shift dvar _ G) (Hu1 dvar (sat_later dvar _ _ Hc)))]. }
  unfold wglue_tube; apply cper_split; [exact G | exact G | exact Bb | |];
    intros s Hs; apply cper_dshift_later; try exact G;
    (apply (cper_r_eq _ _ _ _ (ceval b (cenv_shift s E) (dcomp s D)));
      [apply cereg_shift, G | apply creg_shift, creg_eval, G |
       apply comp_eq_sym, comp_eq_shift_eval, G |]).
  - apply cper_l_wpath; [apply cereg_shift, G | exact G |].
    exact (Hp1 s (proj1 (entails_shift_stage s d1 D a) Hs)).
  - apply cper_l_wung; [apply cereg_shift, G | exact G |].
    destruct H as [Ha | Hc];
      [exfalso; exact (Hs (proj2 (entails_shift_stage s d1 D a) (sat_later s _ _ Ha))) |].
    exact (Hu1 s (sat_later s _ _ Hc)).
Qed.

End Tube.
