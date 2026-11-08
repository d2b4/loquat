(** Pointwise equality and regularity of C5's computations: [comp_eq],
    the pointwise equality [req] of ReadingLaws.v at each fuel and
    stage, for computations and their environments, and regularity
    ([creg] of NbeKanClause.v) of environments, [cereg]; both preserved by shifting by
    a stage, renaming, application, the projections, path application,
    ungluing and evaluation; shifting twice is shifting by the
    composite, for a regular computation. The environments of readings
    are in C4's NbeRegularRead.v, to come. A part of C5's Norm
    (docs/plans/c5-norm.md). [comp_eq],
    [cereg], [ceenv] and [ccode_env] are defined in NbeKanClause.v,
    before the relations.

    Source: Written here, following C4's NbeRegular.v
    (CartesianUniverses), whose header gives the source and departures.
    C5's proofs read further into [fuel_mono] and [eval_vrel], which
    have clauses at the new eliminators.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import Fuel ReadingLaws EvalStageExt.
From Loquat.CartesianTarget Require Export NbePer.

(** * Pointwise equality *)

Lemma comp_eq_refl c : comp_eq c c.
Proof. intros m sigma; apply req_refl. Qed.

Lemma comp_eq_sym c d : comp_eq c d -> comp_eq d c.
Proof. intros H m sigma; apply req_sym, H. Qed.

Lemma comp_eq_trans c d e : comp_eq c d -> comp_eq d e -> comp_eq c e.
Proof. intros H1 H2 m sigma; eapply req_trans; [apply H1 | apply H2]. Qed.

Lemma ceenv_refl rho : ceenv rho rho.
Proof. intros k; apply comp_eq_refl. Qed.

Lemma ceenv_sym rho rho' : ceenv rho rho' -> ceenv rho' rho.
Proof. intros H k; apply comp_eq_sym, H. Qed.

Lemma comp_eq_shift tau c d : comp_eq c d -> comp_eq (comp_shift tau c) (comp_shift tau d).
Proof. intros H m sigma; apply H. Qed.

(** A regular computation shifted by two equal stages. *)
Lemma comp_eq_shift_seq tau tau' c : creg c -> seq tau tau' ->
  comp_eq (comp_shift tau c) (comp_shift tau' c).
Proof. intros (_ & H) Q m s; apply rrel_req, H, dcomp_seq; [apply seq_refl | exact Q]. Qed.

(** An environment shifted along equal stages. *)
Lemma ceenv_shift_seq tau tau' rho : cereg rho -> seq tau tau' ->
  ceenv (cenv_shift tau rho) (cenv_shift tau' rho).
Proof. intros G H k; apply comp_eq_shift_seq; [apply G | exact H]. Qed.

Lemma comp_eq_ren xi c d : comp_eq c d -> comp_eq (cren xi c) (cren xi d).
Proof. intros H m sigma; apply req_ren, H. Qed.

Lemma ceenv_shift tau rho rho' : ceenv rho rho' -> ceenv (cenv_shift tau rho) (cenv_shift tau rho').
Proof. intros H k; apply comp_eq_shift, H. Qed.

Lemma ceenv_ren xi rho rho' : ceenv rho rho' -> ceenv (cenv_ren xi rho) (cenv_ren xi rho').
Proof. intros H k; apply comp_eq_ren, H. Qed.

Lemma ceenv_ccons x x' rho rho' :
  comp_eq x x' -> ceenv rho rho' -> ceenv (ccons x rho) (ccons x' rho').
Proof. intros Hx H [| k]; [exact Hx | apply H]. Qed.

Lemma comp_eq_app f f' x x' : comp_eq f f' -> comp_eq x x' -> comp_eq (capp f x) (capp f' x').
Proof.
  intros Hf Hx m sigma; destruct (fuel_mono m m (le_n m)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hap & _).
  split; apply Hap; try apply Hf; intros s; apply Hx.
Qed.

Lemma comp_eq_fst c d : comp_eq c d -> comp_eq (cfst c) (cfst d).
Proof. intros H m sigma; apply req_fst, H. Qed.

Lemma comp_eq_snd c d : comp_eq c d -> comp_eq (csnd c) (csnd d).
Proof. intros H m sigma; apply req_snd; [apply H | intros s; apply req_fst, H]. Qed.

Lemma comp_eq_snd_at c d a b : comp_eq c d -> comp_eq a b -> comp_eq (csnd_at c a) (csnd_at d b).
Proof. intros H Ha m sigma; apply req_snd; [apply H | intros s; apply Ha]. Qed.

Lemma comp_eq_papp c d r : comp_eq c d -> comp_eq (cpapp c r) (cpapp d r).
Proof.
  intros H m sigma; destruct (fuel_mono m m (le_n m)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hpa & _).
  split; apply Hpa, H.
Qed.

Lemma comp_eq_unglue a rho rho' delta delta' wf wf' c c' : seq delta delta' ->
  comp_eq wf wf' -> comp_eq c c' -> comp_eq (cunglue a rho delta wf c) (cunglue a rho' delta' wf' c').
Proof.
  intros Hd Hw Hc m sigma; unfold cunglue; rewrite (vunglue_at_env m a (cat rho' m) (cat rho m)).
  destruct (fuel_mono m m (le_n m)) as (_ & _ & _ & _ & _ & _ & _ & _ & Hug & _).
  split; apply Hug; first [intros k; apply vle_refl | exact Hd | apply seq_sym, Hd |
                           intros s; apply Hw | intros s; apply Hc].
Qed.

Lemma comp_eq_eval t rho rho' delta delta' :
  ceenv rho rho' -> seq delta delta' -> comp_eq (ceval t rho delta) (ceval t rho' delta').
Proof. intros H Hd m; apply eval_ext; [intros k; exact (H k m) | exact Hd]. Qed.

(** * Regularity *)

Lemma comp_eq_shift_dvar c : creg c -> comp_eq (comp_shift dvar c) c.
Proof. intros (_ & H) m s; apply rrel_req, H, dcomp_id_r. Qed.

Lemma ceenv_shift_dvar rho : cereg rho -> ceenv (cenv_shift dvar rho) rho.
Proof. intros G k; apply comp_eq_shift_dvar, G. Qed.

Lemma creg_shift tau c : creg c -> creg (comp_shift tau c).
Proof.
  intros (M & H); split; [apply cmono_shift, M |].
  intros m; apply vrel_shift; [apply H | apply seq_refl].
Qed.

Lemma creg_ren xi c : creg c -> creg (cren xi c).
Proof.
  intros (M & H); split; [apply cmono_ren, M |].
  intros m sigma sigma' Hs; apply rrel_ren, H, Hs.
Qed.

Lemma cereg_shift tau rho : cereg rho -> cereg (cenv_shift tau rho).
Proof. intros H k; apply creg_shift, H. Qed.

Lemma cereg_ren xi rho : cereg rho -> cereg (cenv_ren xi rho).
Proof. intros H k; apply creg_ren, H. Qed.

Lemma cereg_ccons x rho : creg x -> cereg rho -> cereg (ccons x rho).
Proof. intros Hx H [| k]; [exact Hx | apply H]. Qed.

Lemma cereg_mono rho : cereg rho -> cenv_mono rho.
Proof. intros H k; apply H. Qed.

(** The environment read at a fuel is below itself read at a larger
    one. *)
Lemma cat_le rho m m' : cereg rho -> m <= m' -> env_le (cat rho m) (cat rho m').
Proof. intros G Hl k; exact (cereg_mono _ G k m m' Hl). Qed.

Lemma creg_app f x : creg f -> creg x -> creg (capp f x).
Proof.
  intros (Mf & Hf) (Mx & Hx); split; [apply cmono_app; assumption |].
  intros m sigma sigma' Hs; destruct (eval_vrel m) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hap & _).
  apply Hap; [apply Hf, Hs | apply vrel_shift; [apply Hx | exact Hs]].
Qed.

Lemma creg_fst c : creg c -> creg (cfst c).
Proof.
  intros (M & H); split; [apply cmono_fst, M |].
  intros m sigma sigma' Hs; destruct (eval_vrel m) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hf & _).
  apply Hf, H, Hs.
Qed.

Lemma creg_snd c : creg c -> creg (csnd c).
Proof.
  intros (M & H); split; [apply cmono_snd, M |].
  intros m sigma sigma' Hs; destruct (eval_vrel m) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hf & Hn & _).
  apply Hn; [apply H, Hs |].
  apply vrel_shift; [intros s s' Hs'; apply Hf, H, Hs' | exact Hs].
Qed.

Lemma creg_papp c r : creg c -> creg (cpapp c r).
Proof.
  intros (M & H); split; [apply cmono_papp, M |].
  intros m sigma sigma' Hs; unfold cpapp; rewrite (dsubst_seq _ _ r Hs).
  destruct (eval_vrel m) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hpa & _); apply Hpa, H, Hs.
Qed.

Lemma creg_unglue a rho delta wf c : creg wf -> creg c -> creg (cunglue a rho delta wf c).
Proof.
  intros (Mw & Hw) (Mc & Hc); split; [apply cmono_unglue; assumption |].
  intros m; unfold cunglue; rewrite (vunglue_at_env m a (cat rho m) (fun _ => vbot)).
  apply (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (eval_vrel m))))))))));
    [intros k s s' _; reflexivity | apply seq_refl | apply Hw | apply Hc].
Qed.

Lemma creg_eval t rho delta : cereg rho -> creg (ceval t rho delta).
Proof.
  intros H; split; [apply cmono_eval; intros k; apply H |].
  intros m; apply (proj1 (eval_vrel m)); [intros k; apply H | apply seq_refl].
Qed.

(** * Composition of shifts *)

Lemma comp_eq_shift_comp sigma tau c :
  creg c -> comp_eq (comp_shift sigma (comp_shift tau c)) (comp_shift (dcomp sigma tau) c).
Proof. intros (_ & H) m s; apply rrel_req, H, dcomp_assoc. Qed.

Lemma creg_snd_at c a : creg c -> creg a -> creg (csnd_at c a).
Proof.
  intros (M & H) (Ma & Ha); split; [apply cmono_snd_at; assumption |].
  intros m sigma sigma' Hs; destruct (eval_vrel m) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hn & _).
  apply Hn; [apply H, Hs |].
  apply vrel_shift; [intros s s' Hs'; apply Ha, Hs' | exact Hs].
Qed.

(** The second projection reads its first projection from the shifted
    stage on. *)
Lemma comp_eq_shift_snd tau c :
  creg c -> comp_eq (comp_shift tau (csnd c)) (csnd (comp_shift tau c)).
Proof.
  intros (_ & H) m s; destruct (eval_vrel m) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hf & Hn & _).
  apply rrel_req, Hn; [apply H, seq_refl |].
  intros s1 s2 Hs; apply Hf, H, seq_dcomp_assoc; [exact Hs | apply seq_refl].
Qed.

Lemma comp_eq_shift_snd_at tau c a :
  creg c -> creg a -> comp_eq (comp_shift tau (csnd_at c a)) (csnd_at (comp_shift tau c) (comp_shift tau a)).
Proof.
  intros (_ & H) (_ & Ha) m s; destruct (eval_vrel m) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hn & _).
  apply rrel_req, Hn; [apply H, seq_refl |].
  intros s1 s2 Hs; apply Ha, seq_dcomp_assoc; [exact Hs | apply seq_refl].
Qed.

Lemma ceenv_shift_comp sigma tau rho :
  cereg rho -> ceenv (cenv_shift sigma (cenv_shift tau rho)) (cenv_shift (dcomp sigma tau) rho).
Proof. intros H k; apply comp_eq_shift_comp, H. Qed.
