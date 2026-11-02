(** Pointwise equality and regularity of C3's computations: [comp_eq], the
    pointwise equality [req] of ReadingLaws.v at each fuel and stage, for
    computations and their environments, and regularity ([creg] of
    NbePer.v) of environments and of computations related by [cper];
    both preserved by shifting by a stage, renaming, application, the
    projections, path application, [unglue] and evaluation; shifting twice is
    shifting by the composite, for a regular computation; the
    environment of the neutral readings of a computation ([cne_env] of
    NbePer.v) is regular when the computation is, and respects
    [comp_eq] and renaming; readback from some fuel on ([crbe] of
    NbePer.v) respects [comp_eq]. NbeBoolLaws.v has the laws at [bool].

    Source: Written here, following C2's NbeRegular.v (CartesianGlue),
    unchanged but for the circle's stuck composition among the readings,
    and through it C1c's NbeRegular.v (CartesianPiSigma), with the laws
    of [unglue] (Computations.v's [cunglue]), which reads
    no term variable of its environment ([vunglue_at_env]), so that
    regularity needs none of it. C1c's file follows its Fuel.v, whose
    monotonicity at one fuel gives [comp_eq], and EvalStageExt.v, whose
    [eval_vrel] gives regularity with Computations.v's monotonicity. Why both:
    the relations of NbePer.v ask their computations to be regular, and
    are compared along [comp_eq], which renaming respects only up to [req].

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbePer, CartesianCircle.EvalStageExt,
    CartesianCircle.Fuel, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith.
From Loquat.CartesianCircle Require Import Fuel EvalStageExt.
From Loquat.CartesianCircle Require Export NbePer.

(** * Pointwise equality *)

Definition comp_eq (c d : comp) : Prop := forall m sigma, req (c m sigma) (d m sigma).
Definition ceenv (rho rho' : cenv) : Prop := forall k, comp_eq (rho k) (rho' k).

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
  intros Hf Hx m sigma; destruct (fuel_mono m m (le_n m)) as (_ & _ & Hap & _).
  split; apply Hap; try apply Hf; intros s; apply Hx.
Qed.

Lemma comp_eq_fst c d : comp_eq c d -> comp_eq (cfst c) (cfst d).
Proof. intros H m sigma; apply req_fst, H. Qed.

Lemma comp_eq_snd c d : comp_eq c d -> comp_eq (csnd c) (csnd d).
Proof. intros H m sigma; apply req_snd; [apply H | intros s; apply req_fst, H]. Qed.

Lemma comp_eq_papp c d r : comp_eq c d -> comp_eq (cpapp c r) (cpapp d r).
Proof.
  intros H m sigma; destruct (fuel_mono m m (le_n m)) as (_ & _ & _ & Hpa & _).
  split; apply Hpa, H.
Qed.

Lemma comp_eq_unglue a rho rho' delta delta' wf wf' c c' : seq delta delta' ->
  comp_eq wf wf' -> comp_eq c c' -> comp_eq (cunglue a rho delta wf c) (cunglue a rho' delta' wf' c').
Proof.
  intros Hd Hw Hc m sigma; unfold cunglue; rewrite (vunglue_at_env m a (cat rho' m) (cat rho m)).
  destruct (fuel_mono m m (le_n m)) as (_ & Hug & _).
  split; apply Hug; first [intros k; apply vle_refl | exact Hd | apply seq_sym, Hd | intros s; apply Hw | intros s; apply Hc].
Qed.

Lemma comp_eq_eval t rho rho' delta delta' :
  ceenv rho rho' -> seq delta delta' -> comp_eq (ceval t rho delta) (ceval t rho' delta').
Proof. intros H Hd m; apply eval_ext; [intros k; exact (H k m) | exact Hd]. Qed.

(** Readback from some fuel on is invariant under pointwise equality. *)
Lemma crbe_ext A rho rho' delta delta' c c' t :
  ceenv rho rho' -> seq delta delta' -> comp_eq c c' -> crbe A rho delta c t -> crbe A rho' delta' c' t.
Proof.
  intros H Hd Hc (m & E); exists m; intros m' Le; rewrite <- (E m' Le); symmetry.
  apply readback_ext; [intros k; exact (H k m') | exact Hd | exact (Hc m')].
Qed.

(** * Regularity *)

Definition cereg (rho : cenv) : Prop := forall k, creg (rho k).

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

Lemma creg_app f x : creg f -> creg x -> creg (capp f x).
Proof.
  intros (Mf & Hf) (Mx & Hx); split; [apply cmono_app; assumption |].
  intros m sigma sigma' Hs; apply (proj1 (proj2 (proj2 (eval_vrel m)))).
  - apply Hf, Hs.
  - apply vrel_shift; [apply Hx | exact Hs].
Qed.

Lemma creg_fst c : creg c -> creg (cfst c).
Proof.
  intros (M & H); split; [apply cmono_fst, M |].
  intros m sigma sigma' Hs; apply rrel_fst, H, Hs.
Qed.

Lemma creg_snd c : creg c -> creg (csnd c).
Proof.
  intros (M & H); split; [apply cmono_snd, M |].
  intros m sigma sigma' Hs; apply rrel_snd; [apply H, Hs |].
  apply vrel_shift; [intros s s' Hs'; apply rrel_fst, H, Hs' | exact Hs].
Qed.

Lemma creg_papp c r : creg c -> creg (cpapp c r).
Proof.
  intros (M & H); split; [apply cmono_papp, M |].
  intros m sigma sigma' Hs; unfold cpapp; rewrite (dsubst_seq _ _ r Hs).
  apply (proj1 (proj2 (proj2 (proj2 (eval_vrel m))))), H, Hs.
Qed.

Lemma creg_unglue a rho delta wf c : creg wf -> creg c -> creg (cunglue a rho delta wf c).
Proof.
  intros (Mw & Hw) (Mc & Hc); split; [apply cmono_unglue; assumption |].
  intros m; unfold cunglue; rewrite (vunglue_at_env m a (cat rho m) (fun _ => vbot)).
  apply (proj1 (proj2 (eval_vrel m))); [intros k s s' _; reflexivity | apply seq_refl | apply Hw | apply Hc].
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

(** The second projection reads its first projection from the shifted
    stage on. *)
Lemma comp_eq_shift_snd tau c :
  creg c -> comp_eq (comp_shift tau (csnd c)) (csnd (comp_shift tau c)).
Proof.
  intros (_ & H) m s; apply rrel_req, rrel_snd; [apply H, seq_refl |].
  intros s1 s2 Hs; apply rrel_fst, H, seq_dcomp_assoc; [exact Hs | apply seq_refl].
Qed.

Lemma ceenv_shift_comp sigma tau rho :
  cereg rho -> ceenv (cenv_shift sigma (cenv_shift tau rho)) (cenv_shift (dcomp sigma tau) rho).
Proof. intros H k; apply comp_eq_shift_comp, H. Qed.

(** * The environment of neutral readings *)

Lemma rd_env_rle a b k x : rle a b -> rle (rd_env a k x) (rd_env b k x).
Proof.
  intros H; destruct a, b; simpl in *; try contradiction; try discriminate; try exact I.
  destruct H as (_ & _ & _ & H); apply H.
Qed.

Lemma rd_env_req a b k x : req a b -> req (rd_env a k x) (rd_env b k x).
Proof. intros (H1 & H2); split; apply rd_env_rle; assumption. Qed.

Lemma rd_env_rrel a b k x x' : rrel a b -> seq x x' -> rrel (rd_env a k x) (rd_env b k x').
Proof.
  intros H Hs; destruct a, b; simpl in *; try contradiction; try discriminate; try reflexivity.
  destruct H as (_ & _ & _ & H); apply H, Hs.
Qed.

(** A neutral reading is below only a neutral reading of the same type
    and term, at a pointwise equal stage. *)
Lemma rle_ne_inv A rho delta e b : rle (RNe A rho delta e) b ->
  exists rho' delta', b = RNe A rho' delta' e /\ seq delta delta'.
Proof.
  destruct b as [| A' rho' delta' e' | | | | | |]; simpl; try contradiction.
  intros (-> & Hd & -> & _). exists rho', delta'; split; [reflexivity | exact Hd].
Qed.

Lemma cereg_cne c sigma : creg c -> cereg (cne_env c sigma).
Proof.
  intros (Hm & Hr) k; split.
  - intros m m' Hl s; apply rd_env_rle, Hm, Hl.
  - intros m s s' Hs; apply rd_env_rrel; [apply Hr, seq_refl | exact Hs].
Qed.

Lemma ceenv_cne c d sigma : comp_eq c d -> ceenv (cne_env c sigma) (cne_env d sigma).
Proof. intros H k m s; apply rd_env_req, H. Qed.

Lemma ceenv_cne_ren xi c sigma :
  ceenv (cne_env (cren xi c) sigma) (cenv_ren xi (cne_env c sigma)).
Proof. intros k m s; cbv [cne_env cenv_ren cren vren]; destruct (c m sigma); apply req_refl. Qed.
