(** Similarity in a direction, toward C4's completeness model under
    similarity (NbePerSim.v): [dsim b c d] is [csim c d] when [b] is
    [true] and [csim d c] when it is [false], and so [dclo] of closures
    (NbeSimClo.v), so that one induction on [teq_] proves both
    directions of the law. The laws of NbeSimClo.v, NbeSimNe.v and
    NbeSimS1.v in a direction, with the similarity of reflections and
    of an environment extended by similar computations. C4's Norm,
    part (n3d6b2) (docs/plans/c4-norm.md).

    Source: Written here. C3's NbeSim.v (CartesianCircle) states its
    theorem as an equivalence, proved by induction on the type, in
    which each direction is a separate argument at each case;
    C4's law is by induction on [teq_], and the direction as an index
    lets one induction serve both, since similarity is not symmetric.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSimS1, CartesianUniverses.ContextLaws,
    CartesianUniverses.SyntaxLaws, CartesianUniverses.Equivalences,
    CartesianUniverses.ComGlueLaws, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export NbeSimS1.
From Loquat.CartesianUniverses Require Import SyntaxLaws ContextLaws Equivalences ComGlueLaws.
Import ListNotations.

(** * Similarity in a direction *)

Definition dsim (b : bool) (c d : comp) : Prop := if b then csim c d else csim d c.

Definition dclo (b : bool) (A : ty) (rho : cenv) (delta : stage) (A' : ty) (rho' : cenv)
  (delta' : stage) : Prop :=
  if b then cclo_sim A rho delta A' rho' delta' else cclo_sim A' rho' delta' A rho delta.

Lemma dsim_refl b c : dsim b c c.
Proof. destruct b; apply csim_refl. Qed.

Lemma dsim_flip b c d : dsim b c d -> dsim (negb b) d c.
Proof. destruct b; exact (fun H => H). Qed.

Lemma dsim_shift b sigma c d : dsim b c d -> dsim b (comp_shift sigma c) (comp_shift sigma d).
Proof. destruct b; apply csim_shift. Qed.

Lemma dsim_ren b xi c d : dsim b c d -> dsim b (cren xi c) (cren xi d).
Proof. destruct b; apply csim_ren. Qed.

Lemma dsim_capp b f f' x x' : dsim b f f' -> dsim b x x' -> dsim b (capp f x) (capp f' x').
Proof. destruct b; apply csim_capp. Qed.

(** Application of a function moved by a Kripke step, at one argument. *)
Lemma dsim_app b xi sigma c d a : dsim b c d ->
  dsim b (capp (cren xi (comp_shift sigma c)) a) (capp (cren xi (comp_shift sigma d)) a).
Proof. intros H; apply dsim_capp; [apply dsim_ren, dsim_shift, H | apply dsim_refl]. Qed.

Lemma dsim_fst b c d : dsim b c d -> dsim b (cfst c) (cfst d).
Proof. destruct b; apply csim_fst. Qed.

Lemma dsim_snd b c d : dsim b c d -> dsim b (csnd c) (csnd d).
Proof. destruct b; apply csim_snd. Qed.

Lemma dsim_snd_at b c d a a' : dsim b c d -> dsim b a a' -> dsim b (csnd_at c a) (csnd_at d a').
Proof. destruct b; apply csim_snd_at. Qed.

Lemma dsim_papp b c d r : dsim b c d -> dsim b (cpapp c r) (cpapp d r).
Proof. destruct b; apply csim_papp. Qed.

(** * Closures in a direction *)

Lemma dclo_kripke b A rho delta A' rho' delta' xi sigma :
  dclo b A rho delta A' rho' delta' ->
  dclo b A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta').
Proof. destruct b; apply cclo_sim_kripke. Qed.

Lemma dclo_shift b A rho delta A' rho' delta' sigma :
  dclo b A rho delta A' rho' delta' ->
  dclo b A (cenv_shift sigma rho) (dcomp sigma delta) A' (cenv_shift sigma rho') (dcomp sigma delta').
Proof. destruct b; apply cclo_sim_shift. Qed.

Lemma dclo_ren b A rho delta A' rho' delta' xi :
  dclo b A rho delta A' rho' delta' ->
  dclo b A (cenv_ren xi rho) delta A' (cenv_ren xi rho') delta'.
Proof. destruct b; apply cclo_sim_ren. Qed.

Lemma ty_same_head_sym A A' : ty_same_head A A' -> ty_same_head A' A.
Proof. destruct A, A'; simpl; auto. Qed.

Lemma dclo_head b A rho delta A' rho' delta' :
  dclo b A rho delta A' rho' delta' -> ty_same_head A A'.
Proof.
  destruct b; intros H; [exact (cclo_sim_head _ _ _ _ _ _ H) |].
  exact (ty_same_head_sym _ _ (cclo_sim_head _ _ _ _ _ _ H)).
Qed.

Lemma dclo_pi_dom b A B rho delta A' B' rho' delta' :
  dclo b (TPi A B) rho delta (TPi A' B') rho' delta' -> dclo b A rho delta A' rho' delta'.
Proof. destruct b; apply cclo_sim_pi_dom. Qed.

Lemma dclo_pi_cod b A B rho delta A' B' rho' delta' a a' :
  dclo b (TPi A B) rho delta (TPi A' B') rho' delta' -> dsim b a a' ->
  dclo b B (ccons a rho) delta B' (ccons a' rho') delta'.
Proof. destruct b; apply cclo_sim_pi_cod. Qed.

Lemma dclo_sigma_fst b A B rho delta A' B' rho' delta' :
  dclo b (TSigma A B) rho delta (TSigma A' B') rho' delta' -> dclo b A rho delta A' rho' delta'.
Proof. destruct b; apply cclo_sim_sigma_fst. Qed.

Lemma dclo_sigma_snd b A B rho delta A' B' rho' delta' a a' :
  dclo b (TSigma A B) rho delta (TSigma A' B') rho' delta' -> dsim b a a' ->
  dclo b B (ccons a rho) delta B' (ccons a' rho') delta'.
Proof. destruct b; apply cclo_sim_sigma_snd. Qed.

Lemma dclo_path_line b A a0 a1 rho delta A' a0' a1' rho' delta' r :
  dclo b (TPath A a0 a1) rho delta (TPath A' a0' a1') rho' delta' ->
  dclo b A rho (dscons r delta) A' rho' (dscons r delta').
Proof. destruct b; apply cclo_sim_path_line. Qed.

Lemma dclo_path_ends b A a0 a1 rho delta A' a0' a1' rho' delta' :
  dclo b (TPath A a0 a1) rho delta (TPath A' a0' a1') rho' delta' ->
  dsim b (ceval a0 rho delta) (ceval a0' rho' delta') /\
  dsim b (ceval a1 rho delta) (ceval a1' rho' delta').
Proof. destruct b; apply cclo_sim_path_ends. Qed.

Lemma dclo_glue_T b a T f B rho delta a' T' f' B' rho' delta' :
  dclo b (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' -> dclo b T rho delta T' rho' delta'.
Proof. destruct b; apply cclo_sim_glue_T. Qed.

Lemma dclo_glue_B b a T f B rho delta a' T' f' B' rho' delta' :
  dclo b (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' -> dclo b B rho delta B' rho' delta'.
Proof. destruct b; apply cclo_sim_glue_B. Qed.

Lemma dclo_glue_dec b a T f B rho delta a' T' f' B' rho' delta' :
  dclo b (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' ->
  decide [] (csubst delta a) = decide [] (csubst delta' a') /\
  forall sigma, decide [] (csubst (dcomp sigma delta) a) = decide [] (csubst (dcomp sigma delta') a').
Proof.
  destruct b; intros H; [exact (cclo_sim_glue_dec _ _ _ _ _ _ _ _ _ _ _ _ H) |].
  destruct (cclo_sim_glue_dec _ _ _ _ _ _ _ _ _ _ _ _ H) as (E & F).
  split; [symmetry; exact E | intros sigma; symmetry; apply F].
Qed.

Lemma dclo_unglue b a T f B rho delta a' T' f' B' rho' delta' c c' :
  dclo b (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' -> dsim b c c' ->
  dsim b (cunglue a rho delta (ceval f rho delta) c) (cunglue a' rho' delta' (ceval f' rho' delta') c').
Proof. destruct b; apply cclo_sim_unglue. Qed.

Lemma dclo_glue_f b a T f B rho delta a' T' f' B' rho' delta' :
  dclo b (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' ->
  dsim b (ceval f rho delta) (ceval f' rho' delta').
Proof. destruct b; apply cclo_sim_glue_f. Qed.

Lemma dclo_glue_equiv b a T f B rho delta a' T' f' B' rho' delta' :
  dclo b (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' ->
  dclo b (equiv T B) rho delta (equiv T' B') rho' delta'.
Proof.
  destruct b; intros H m; destruct (H m) as (z & tau & E & S & R); injection E as _ ET _ EB;
    exists z, tau; rewrite ty_dsubst_equiv, ty_ren_equiv, <- ET, <- EB; auto.
Qed.

Lemma dclo_el b t rho delta t' rho' delta' :
  dclo b (TEl t) rho delta (TEl t') rho' delta' -> dsim b (ceval t rho delta) (ceval t' rho' delta').
Proof. destruct b; apply cclo_sim_el. Qed.

(** A closure in a direction with itself. *)
Lemma dclo_refl b A rho delta : dclo b A rho delta A rho delta.
Proof.
  assert (K : cclo_sim A rho delta A rho delta).
  { intros m; exists (fun k => k), dvar; split; [rewrite ty_dsubst_id, ty_ren_id; reflexivity |].
    split; [intros i; reflexivity | intros k; apply vsim_refl]. }
  destruct b; exact K.
Qed.

(** Reflections at similar closures are similar. *)
Lemma csim_reflect A rho delta A' rho' delta' e :
  cclo_sim A rho delta A' rho' delta' -> csim (creflect A rho delta e) (creflect A' rho' delta' e).
Proof.
  intros H m; destruct (H m) as (xi & tau & -> & S & R); apply vsim_reflect; assumption.
Qed.

Lemma dclo_reflect b A rho delta A' rho' delta' e :
  dclo b A rho delta A' rho' delta' -> dsim b (creflect A rho delta e) (creflect A' rho' delta' e).
Proof. destruct b; apply csim_reflect. Qed.

(** A type in an environment extended by similar computations. *)
Lemma dclo_ccons b A x y rho delta : dsim b x y ->
  dclo b A (ccons x rho) delta A (ccons y rho) delta.
Proof.
  assert (K : forall x y, csim x y -> cclo_sim A (ccons x rho) delta A (ccons y rho) delta).
  { intros x0 y0 H m; exists (fun k => k), dvar.
    split; [rewrite ty_dsubst_id, ty_ren_id; reflexivity |].
    split; [intros i; reflexivity | intros [| k]; [apply H | apply vsim_refl]]. }
  destruct b; apply K.
Qed.

(** * Readings in a direction *)

Lemma dccne b c d sigma e : dsim b c d -> ccne c sigma e <-> ccne d sigma e.
Proof. destruct b; intros H; [| symmetry]; apply ccne_sim, H. Qed.

(** A code read on one side has a code read on the other. *)
Lemma dcode b c d sigma A delta : dsim b c d -> ccode d sigma A delta ->
  exists A' delta', ccode c sigma A' delta'.
Proof.
  destruct b; intros H Hc;
    [destruct (ccode_sim_r _ _ _ _ _ H Hc) as (A' & d' & _ & _ & Hc' & _)
    | destruct (ccode_sim _ _ _ _ _ H Hc) as (A' & d' & _ & _ & Hc' & _)];
    exists A', d'; exact Hc'.
Qed.

Lemma dclo_code b c d sigma A delta A' delta' :
  creg c -> creg d -> dsim b c d -> ccode c sigma A delta -> ccode d sigma A' delta' ->
  dclo b A (ccode_env c sigma) delta A' (ccode_env d sigma) delta'.
Proof. destruct b; intros; [apply cclo_sim_code | apply (cclo_sim_code d c)]; assumption. Qed.

Lemma cheads_dsim b c d : dsim b c d -> cheads d -> cheads c.
Proof. destruct b; [apply cheads_sim | apply cheads_sim_r]. Qed.

(** The neutral reading of the other side, with similar closures. *)
Lemma dclo_cne b c d sigma m A rho delta e :
  creg c -> creg d -> dsim b c d -> c m sigma = RNe A rho delta e ->
  exists A' rho' delta', d m sigma = RNe A' rho' delta' e /\
    dclo b A (cne_env c sigma) delta A' (cne_env d sigma) delta'.
Proof.
  intros Cc Cd H Hc; destruct b; pose proof (H m sigma) as T; rewrite Hc in T.
  - destruct (rsim_ne_inv _ _ _ _ _ T) as (A' & r' & d' & _ & _ & Hd & _).
    exists A', r', d'; split; [exact Hd | exact (cclo_sim_cne _ _ _ _ _ _ _ _ _ _ _ _ Cc Cd H Hc Hd)].
  - destruct (rsim_ne_inv_r _ _ _ _ _ T) as (A' & r' & d' & _ & _ & Hd & _).
    exists A', r', d'; split; [exact Hd | exact (cclo_sim_cne _ _ _ _ _ _ _ _ _ _ _ _ Cd Cc H Hd Hc)].
Qed.

Lemma dlhead b A rho delta A' rho' delta' :
  dclo b A rho delta A' rho' delta' -> lhead A rho delta <-> lhead A' rho' delta'.
Proof. destruct b; intros H; [| symmetry]; apply lhead_sim, H. Qed.

(** * The relations at [bool] and the circle in a direction *)

Lemma bool_rel_dsim b c c' d d' : bool_rel c c' -> dsim b d c -> dsim b d' c' ->
  creg d -> creg d' -> bool_rel d d'.
Proof.
  intros K H H' Rd Rd'; pose proof K as (Rc & Rc' & _); destruct b;
    [apply (bool_rel_sim d d' c c') | apply (bool_rel_sim c c' d d')]; assumption.
Qed.

Lemma s1_rel_dsim b c c' d d' : s1_rel c c' -> dsim b d c -> dsim b d' c' ->
  creg d -> creg d' -> s1_rel d d'.
Proof.
  intros K H H' Rd Rd'; pose proof K as (Rc & Rc' & _); destruct b;
    [apply (s1_rel_sim d d' c c') | apply (s1_rel_sim c c' d d')]; assumption.
Qed.

(** * Examples *)

(** Similarity in either direction of a computation with itself. *)
Example dsim_both c : dsim true c c /\ dsim false c c.
Proof. split; apply dsim_refl. Qed.
