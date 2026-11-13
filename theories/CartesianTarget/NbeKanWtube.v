(** The tube of weak glue in C5's completeness model: the tube of the
    [hcom] in [B] that weak glue takes, the fiber's path where [α] holds
    and the [unglue] where [β] holds, is related to another such tube at
    every stage and direction where [α ∨ β] holds, each to the [unglue]
    where [β] holds, and at the source [1] to the base. A part of C5's
    Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeKanWtube.v
    (CartesianUniverses), whose header gives the sources. Departure:
    [entails_shift_stage], C1a's (StageDecisions.v), is stated here for
    C1a-Conj's cofibrations, whose satisfaction the file names in full.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require NbeSat NbeStageCases.
From Loquat.CartesianTarget Require Export NbeLineStage.
From Loquat.CartesianTarget Require Import NbeSplit NbeSemS1indNe ComGlue.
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

(** A cofibration shifted past a point holds, without hypotheses, at a
    later stage of the point exactly where it holds at that stage of
    its line. *)
Lemma entails_shift_stage s x D c :
  entails [] (csubst (dcomp s (dscons x D)) (cshift c)) <-> CartesianInterval_Conj.Semantics.sat (dcomp s D) c.
Proof.
  split; intros H.
  - apply NbeSat.entails_nil_sat, NbeStageCases.sat_cshift in H; exact H.
  - apply NbeSat.sat_entails_nil, NbeStageCases.sat_cshift; exact H.
Qed.

Section Tube.

Variables (B B' : ty) (a a' c c' : cof) (f f' h h' g g' b : tm) (E E' : cenv) (D : stage).
Hypotheses (G : cereg E) (G' : cereg E')
  (Ea : forall s, CartesianInterval_Conj.Semantics.sat (dcomp s D) a <-> CartesianInterval_Conj.Semantics.sat (dcomp s D) a')
  (Hp : forall s y, CartesianInterval_Conj.Semantics.sat (dcomp s D) a ->
     cper B (cenv_shift s E) (dcomp s D) (cpapp (csnd (ceval h (cenv_shift s E) (dcomp s D))) y)
       (cpapp (csnd (ceval h' (cenv_shift s E') (dcomp s D))) y))
  (Hu : forall s, CartesianInterval_Conj.Semantics.sat (dcomp s D) c ->
     cper B (cenv_shift s E) (dcomp s D) (ceval (unglue a f g) (cenv_shift s E) (dcomp s D))
       (ceval (unglue a' f' g') (cenv_shift s E') (dcomp s D)))
  (Hpu : forall s y, CartesianInterval_Conj.Semantics.sat (dcomp s D) a -> CartesianInterval_Conj.Semantics.sat (dcomp s D) c ->
     cper B (cenv_shift s E) (dcomp s D) (cpapp (csnd (ceval h (cenv_shift s E) (dcomp s D))) y)
       (ceval (unglue a f g) (cenv_shift s E) (dcomp s D))).

(** The branches at each later stage: the fiber's paths, the
    [unglue]s, and, where both cofibrations hold, the one against the
    other. *)
Lemma wt_pp_refl s x : CartesianInterval_Conj.Semantics.sat (dcomp s D) a ->
  cper (ty_dshift B) (cenv_shift s E) (dcomp s (dscons x D))
    (comp_shift s (ceval (papp (tm_dshift (snd h)) (dvar 0)) E (dscons x D)))
    (comp_shift s (ceval (papp (tm_dshift (snd h)) (dvar 0)) E (dscons x D))).
Proof.
  intros Ha; apply cper_dshift_later; [exact G |].
  apply cper_l_wpath; [apply cereg_shift, G | exact G |].
  apply cper_r_wpath; [apply cereg_shift, G | exact G |].
  exact (cper_refl _ _ _ _ _ (cereg_shift s _ G) (Hp s _ Ha)).
Qed.

Lemma wt_qp s x : CartesianInterval_Conj.Semantics.sat (dcomp s D) a ->
  cper (ty_dshift B) (cenv_shift s E) (dcomp s (dscons x D))
    (comp_shift s (ceval (papp (tm_dshift (snd h')) (dvar 0)) E' (dscons x D)))
    (comp_shift s (ceval (papp (tm_dshift (snd h)) (dvar 0)) E (dscons x D))).
Proof.
  intros Ha; apply cper_dshift_later; [exact G |].
  apply cper_l_wpath; [apply cereg_shift, G | exact G' |].
  apply cper_r_wpath; [apply cereg_shift, G | exact G |].
  exact (cper_sym _ _ _ _ _ (cereg_shift s _ G) (Hp s _ Ha)).
Qed.

Lemma wt_uu_refl s x : CartesianInterval_Conj.Semantics.sat (dcomp s D) c ->
  cper (ty_dshift B) (cenv_shift s E) (dcomp s (dscons x D))
    (comp_shift s (ceval (tm_dshift (unglue a f g)) E (dscons x D)))
    (comp_shift s (ceval (tm_dshift (unglue a f g)) E (dscons x D))).
Proof.
  intros Hc; apply cper_dshift_later; [exact G |].
  apply cper_l_wung; [apply cereg_shift, G | exact G |].
  apply cper_r_wung; [apply cereg_shift, G | exact G |].
  exact (cper_refl _ _ _ _ _ (cereg_shift s _ G) (Hu s Hc)).
Qed.

Lemma wt_vu s x : CartesianInterval_Conj.Semantics.sat (dcomp s D) c ->
  cper (ty_dshift B) (cenv_shift s E) (dcomp s (dscons x D))
    (comp_shift s (ceval (tm_dshift (unglue a' f' g')) E' (dscons x D)))
    (comp_shift s (ceval (tm_dshift (unglue a f g)) E (dscons x D))).
Proof.
  intros Hc; apply cper_dshift_later; [exact G |].
  apply cper_l_wung; [apply cereg_shift, G | exact G' |].
  apply cper_r_wung; [apply cereg_shift, G | exact G |].
  exact (cper_sym _ _ _ _ _ (cereg_shift s _ G) (Hu s Hc)).
Qed.

Lemma wt_pu s x : CartesianInterval_Conj.Semantics.sat (dcomp s D) a -> CartesianInterval_Conj.Semantics.sat (dcomp s D) c ->
  cper (ty_dshift B) (cenv_shift s E) (dcomp s (dscons x D))
    (comp_shift s (ceval (papp (tm_dshift (snd h)) (dvar 0)) E (dscons x D)))
    (comp_shift s (ceval (tm_dshift (unglue a f g)) E (dscons x D))).
Proof.
  intros Ha Hc; apply cper_dshift_later; [exact G |].
  apply cper_l_wpath; [apply cereg_shift, G | exact G |].
  apply cper_r_wung; [apply cereg_shift, G | exact G |].
  exact (Hpu s _ Ha Hc).
Qed.

Lemma wt_qu s x : CartesianInterval_Conj.Semantics.sat (dcomp s D) a -> CartesianInterval_Conj.Semantics.sat (dcomp s D) c ->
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
Lemma wglue_tube_path_l x : CartesianInterval_Conj.Semantics.sat D a ->
  cper (ty_dshift B) E (dscons x D) (ceval (wglue_tube a f h c g) E (dscons x D))
    (ceval (papp (tm_dshift (snd h)) (dvar 0)) E (dscons x D)).
Proof.
  intros Ha.
  assert (PP : cper (ty_dshift B) E (dscons x D) (ceval (papp (tm_dshift (snd h)) (dvar 0)) E (dscons x D))
                 (ceval (papp (tm_dshift (snd h)) (dvar 0)) E (dscons x D))).
  { apply cper_shift_dvar; [exact G | apply creg_eval, G | apply creg_eval, G |].
    exact (wt_pp_refl dvar x (NbeStageCases.sat_later dvar _ _ Ha)). }
  unfold wglue_tube; apply cper_split; [exact G | exact G | exact PP | |].
  - intros s Hs; exact (wt_pp_refl s x (proj1 (entails_shift_stage s x D a) Hs)).
  - intros s Hs; exfalso; exact (Hs (proj2 (entails_shift_stage s x D a) (NbeStageCases.sat_later s _ _ Ha))).
Qed.

(** Where [β] holds, each tube is related to the [unglue]. *)
Lemma wglue_tube_ung_l x : CartesianInterval_Conj.Semantics.sat D c ->
  cper (ty_dshift B) E (dscons x D) (ceval (wglue_tube a f h c g) E (dscons x D))
    (ceval (tm_dshift (unglue a f g)) E (dscons x D)).
Proof.
  intros Hc.
  assert (UU : cper (ty_dshift B) E (dscons x D) (ceval (tm_dshift (unglue a f g)) E (dscons x D))
                 (ceval (tm_dshift (unglue a f g)) E (dscons x D))).
  { apply cper_shift_dvar; [exact G | apply creg_eval, G | apply creg_eval, G |].
    exact (wt_uu_refl dvar x (NbeStageCases.sat_later dvar _ _ Hc)). }
  pose proof (fun s => NbeStageCases.sat_later s _ _ Hc) as Hcs.
  unfold wglue_tube; apply cper_split; [exact G | exact G | exact UU | |].
  - intros s Hs; exact (wt_pu s x (proj1 (entails_shift_stage s x D a) Hs) (Hcs s)).
  - intros s _; exact (wt_uu_refl s x (Hcs s)).
Qed.

Lemma wglue_tube_ung_r x : CartesianInterval_Conj.Semantics.sat D c ->
  cper (ty_dshift B) E (dscons x D) (ceval (wglue_tube a' f' h' c' g') E' (dscons x D))
    (ceval (tm_dshift (unglue a f g)) E (dscons x D)).
Proof.
  intros Hc.
  assert (UU : cper (ty_dshift B) E (dscons x D) (ceval (tm_dshift (unglue a f g)) E (dscons x D))
                 (ceval (tm_dshift (unglue a f g)) E (dscons x D))).
  { apply cper_shift_dvar; [exact G | apply creg_eval, G | apply creg_eval, G |].
    exact (wt_uu_refl dvar x (NbeStageCases.sat_later dvar _ _ Hc)). }
  pose proof (fun s => NbeStageCases.sat_later s _ _ Hc) as Hcs.
  unfold wglue_tube; apply cper_split; [exact G | exact G' | exact UU | |].
  - intros s Hs; exact (wt_qu s x (proj2 (Ea s) (proj1 (entails_shift_stage s x D a') Hs)) (Hcs s)).
  - intros s _; exact (wt_vu s x (Hcs s)).
Qed.

(** Where [α ∨ β] holds, the two tubes are related: both are related
    to the fiber's path where [α] holds, and to the [unglue] where [β]
    does. *)
Lemma wglue_tube_rel x : CartesianInterval_Conj.Semantics.sat D a \/ CartesianInterval_Conj.Semantics.sat D c ->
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
      exact (wt_pp_refl dvar x (NbeStageCases.sat_later dvar _ _ Ha)). }
    apply (Two P); [exact (wglue_tube_path_l x Ha) | unfold wglue_tube;
      apply cper_split; [exact G | exact G' | exact PP | |]].
    + intros s Hs; exact (wt_qp s x (proj2 (Ea s) (proj1 (entails_shift_stage s x D a') Hs))).
    + intros s Hs; exfalso.
      exact (Hs (proj2 (entails_shift_stage s x D a') (proj1 (Ea s) (NbeStageCases.sat_later s _ _ Ha)))).
  - (* both are related to the [unglue] *)
    exact (Two _ (wglue_tube_ung_l x Hc) (wglue_tube_ung_r x Hc)).
Qed.

(** At the source [1], the fiber's path ends at the base, and the
    [unglue] is the base. *)
Hypotheses
  (Hp1 : forall s, CartesianInterval_Conj.Semantics.sat (dcomp s D) a ->
     cper B (cenv_shift s E) (dcomp s D) (cpapp (csnd (ceval h (cenv_shift s E) (dcomp s D))) d1)
       (ceval b (cenv_shift s E) (dcomp s D)))
  (Hu1 : forall s, CartesianInterval_Conj.Semantics.sat (dcomp s D) c ->
     cper B (cenv_shift s E) (dcomp s D) (ceval (unglue a f g) (cenv_shift s E) (dcomp s D))
       (ceval b (cenv_shift s E) (dcomp s D))).

Lemma wglue_tube_src : CartesianInterval_Conj.Semantics.sat D a \/ CartesianInterval_Conj.Semantics.sat D c ->
  cper (ty_dshift B) E (dscons d1 D) (ceval (wglue_tube a f h c g) E (dscons d1 D)) (ceval b E D).
Proof.
  intros H.
  assert (Bb : cper (ty_dshift B) E (dscons d1 D) (ceval b E D) (ceval b E D)).
  { apply (cper_dshift _ _ _ _ _ _ G), (cper_eval_dvar _ _ _ _ _ _ G G).
    destruct H as [Ha | Hc];
      [exact (cper_refl_r _ _ _ _ _ (cereg_shift dvar _ G) (Hp1 dvar (NbeStageCases.sat_later dvar _ _ Ha))) |
       exact (cper_refl_r _ _ _ _ _ (cereg_shift dvar _ G) (Hu1 dvar (NbeStageCases.sat_later dvar _ _ Hc)))]. }
  unfold wglue_tube; apply cper_split; [exact G | exact G | exact Bb | |];
    intros s Hs; apply cper_dshift_later; try exact G;
    (apply (cper_r_eq _ _ _ _ (ceval b (cenv_shift s E) (dcomp s D)));
      [apply cereg_shift, G | apply creg_shift, creg_eval, G |
       apply comp_eq_sym, comp_eq_shift_eval, G |]).
  - apply cper_l_wpath; [apply cereg_shift, G | exact G |].
    exact (Hp1 s (proj1 (entails_shift_stage s d1 D a) Hs)).
  - apply cper_l_wung; [apply cereg_shift, G | exact G |].
    destruct H as [Ha | Hc];
      [exfalso; exact (Hs (proj2 (entails_shift_stage s d1 D a) (NbeStageCases.sat_later s _ _ Ha))) |].
    exact (Hu1 s (NbeStageCases.sat_later s _ _ Hc)).
Qed.

End Tube.
