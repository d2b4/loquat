(** Computations and closures of C4's completeness model related up to
    a substitution of terms: [csb c d] asks of regular computations
    that each fuel of [c] be below some fuel of [d] by [rsub], and each
    fuel of [d] below some fuel of [c] by [rsup], at the grade of the
    fuel on the left; [cclo_sb] asks the same of the environments of two
    closures, one of whose types is the other's substituted. So a
    substituted type and the type under the environment of the
    substitution's values are related, in the two directions that
    [eval_sub] and [eval_sup] give. The laws here are those the clauses
    of [teq_] read, as NbeSimClo.v's are of similarity. C4's Norm, part
    (n3d8h3c4a) (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbeSimClo.v and NbeSimDir.v,
    with a fuel chosen on each side, since [eval_sub] and [eval_sup]
    relate one fuel to another, and regularity inside the relation,
    since the applications at those fuels are moved up by monotonicity.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.EvalSubstSup, CartesianUniverses.NbeSimClo,
    CartesianUniverses.NbePerExt, CartesianUniverses.Fuel,
    CartesianUniverses.ComGlueLaws, CartesianUniverses.SubstLaws,
    CartesianUniverses.SyntaxLaws, CartesianInterval.StageDecisions,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision StageDecisions.
From Loquat.CartesianUniverses Require Export EvalSubstSup NbeSimClo.
From Loquat.CartesianUniverses Require Import Fuel ComGlueLaws SubstLaws SyntaxLaws NbePerExt.
Import ListNotations.

(** * The relations *)

(** [csb c d]: [c] is the side of the substitution, [d] that of the
    environment. *)
Definition csb (c d : comp) : Prop :=
  creg c /\ creg d /\
  (forall m, exists m', vsub m (c m) (d m')) /\
  (forall m, exists m', vsup m (d m) (c m')).

(** [cclo_sb A ρ δ A' ρ' δ']: at each fuel on either side, [A] is [A']
    substituted of dimensions by [τ] and of terms by some [sg], [δ ∘ τ]
    is [δ'], and [ρ'] is related to the values of [sg] under [ρ]. *)
Definition cclo_sb (A : ty) (rho : cenv) (delta : stage) (A' : ty) (rho' : cenv)
  (delta' : stage) : Prop :=
  cereg rho /\ cereg rho' /\
  (forall m, exists sg tau m', A = ty_subst sg (ty_dsubst tau A') /\ seq (dcomp delta tau) delta' /\
     env_sub m sg (cat rho m) delta (cat rho' m')) /\
  (forall m, exists sg tau m', A = ty_subst sg (ty_dsubst tau A') /\ seq (dcomp delta tau) delta' /\
     env_sup m sg (cat rho m') delta (cat rho' m)).

(** * Fuel *)

(** Both sides at every large enough fuel. *)
Lemma csb_sub c d m : csb c d -> exists m0, forall m', m0 <= m' -> vsub m (c m) (d m').
Proof.
  intros (_ & (Md & _) & H & _); destruct (H m) as (m0 & K); exists m0; intros m' L sigma.
  apply (rsub_le_r _ _ _ _ (K sigma)), (Md _ _ L).
Qed.

Lemma csb_sup c d m : csb c d -> exists m0, forall m', m0 <= m' -> vsup m (d m) (c m').
Proof.
  intros ((Mc & _) & _ & _ & H); destruct (H m) as (m0 & K); exists m0; intros m' L sigma.
  apply (rsup_le_r _ _ _ _ (K sigma)), (Mc _ _ L).
Qed.

Lemma erel_cat rho m : cereg rho -> erel (cat rho m) (cat rho m).
Proof. intros G k; exact (proj2 (G k) m). Qed.

Lemma env_le_cat rho m m' : cereg rho -> m <= m' -> env_le (cat rho m) (cat rho m').
Proof. intros G L k; exact (proj1 (G k) _ _ L). Qed.

(** An environment above the substitution's values at one fuel is above
    them at a larger fuel of its own, and an environment below them is
    below them at a larger fuel of theirs. *)
Lemma env_sub_up_fuel g sg rho delta rho1 rho2 :
  env_le rho1 rho2 -> env_sub g sg rho delta rho1 -> env_sub g sg rho delta rho2.
Proof. intros L H k j sigma Hj; apply (rsub_le_r _ _ _ _ (H k j sigma Hj)), L. Qed.

Lemma env_sup_up_fuel g sg rho1 rho2 delta rho' :
  env_le rho1 rho2 -> env_sup g sg rho1 delta rho' -> env_sup g sg rho2 delta rho'.
Proof.
  intros L H k sigma; apply (rsup_le_r _ _ _ _ (H k sigma)).
  apply eval_le; [lia | exact L].
Qed.

(** * Computations *)

Lemma csb_refl c : creg c -> csb c c.
Proof.
  intros C; split; [exact C | split; [exact C | split]]; intros m; exists m;
    [apply vsub_refl | apply vsup_refl].
Qed.

Lemma csb_shift tau c d : csb c d -> csb (comp_shift tau c) (comp_shift tau d).
Proof.
  intros (Cc & Cd & H & H'); split; [apply creg_shift, Cc | split; [apply creg_shift, Cd | split]];
    intros m; [destruct (H m) as (m' & K) | destruct (H' m) as (m' & K)]; exists m'; intros sigma; apply K.
Qed.

Lemma csb_ren xi c d : csb c d -> csb (cren xi c) (cren xi d).
Proof.
  intros (Cc & Cd & H & H'); split; [apply creg_ren, Cc | split; [apply creg_ren, Cd | split]];
    intros m; [destruct (H m) as (m' & K) | destruct (H' m) as (m' & K)]; exists m'; intros sigma;
    [apply rsub_ren, K | apply rsup_ren, K].
Qed.

Lemma csb_capp f f' x x' : csb f f' -> csb x x' -> csb (capp f x) (capp f' x').
Proof.
  intros Hf Hx; pose proof Hf as (Cf & Cf' & _); pose proof Hx as (Cx & Cx' & _).
  split; [apply creg_app; assumption | split; [apply creg_app; assumption | split]]; intros m.
  - destruct (csb_sub _ _ m Hf) as (m1 & H1), (csb_sub _ _ m Hx) as (m2 & H2).
    exists (m + m1 + m2); intros sigma; set (M := m + m1 + m2).
    destruct (eval_sub m m (le_n _)) as (_ & _ & _ & Hap & _).
    apply (rsub_le_r _ _ _ (vapp m (f' M sigma) (vshift sigma (x' M)))).
    + apply Hap; [apply vrel_at, Cf | apply H1; lia | apply vrel_shift; [apply Cx | apply seq_refl]
                 | intros s; apply H2; lia].
    + apply vapp_le; [lia | apply rle_refl | apply vle_refl].
  - destruct (csb_sup _ _ m Hf) as (m1 & H1), (csb_sup _ _ m Hx) as (m2 & H2).
    exists (m + S m + m1 + m2); intros sigma; set (M := m + S m + m1 + m2).
    destruct (eval_sup m m) as (_ & _ & _ & Hap & _).
    apply (rsup_le_r _ _ (vapp (m + S m) (f M sigma) (vshift sigma (x M)))).
    + apply Hap; [apply vrel_at, Cf | apply H1; lia | apply vrel_shift; [apply Cx | apply seq_refl]
                 | intros s; apply H2; lia].
    + apply vapp_le; [lia | apply rle_refl | apply vle_refl].
Qed.

(** Application of a function moved by a Kripke step, at one argument. *)
Lemma csb_app xi sigma c d a : creg a -> csb c d ->
  csb (capp (cren xi (comp_shift sigma c)) a) (capp (cren xi (comp_shift sigma d)) a).
Proof. intros Ca H; apply csb_capp; [apply csb_ren, csb_shift, H | apply csb_refl, Ca]. Qed.

Lemma csb_fst c d : csb c d -> csb (cfst c) (cfst d).
Proof.
  intros Hc; pose proof Hc as (Cc & Cd & _).
  split; [apply creg_fst, Cc | split; [apply creg_fst, Cd | split]]; intros m.
  - destruct (csb_sub _ _ m Hc) as (m1 & H1).
    exists (m + m1); intros sigma; set (M := m + m1); unfold cfst.
    destruct (eval_sub m m (le_n _)) as (_ & _ & _ & _ & _ & _ & _ & _ & Hfs & _).
    apply (rsub_le_r _ _ _ (vfst m (d M sigma))).
    + apply Hfs; [apply vrel_at, Cc | apply H1; lia].
    + apply vfst_le; [lia | apply rle_refl].
  - destruct (csb_sup _ _ m Hc) as (m1 & H1).
    exists (m + S m + m1); intros sigma; set (M := m + S m + m1); unfold cfst.
    destruct (eval_sup m m) as (_ & _ & _ & _ & _ & _ & _ & _ & Hfs & _).
    apply (rsup_le_r _ _ (vfst (m + S m) (c M sigma))).
    + apply Hfs; [apply vrel_at, Cc | apply H1; lia].
    + apply vfst_le; [lia | apply rle_refl].
Qed.

Lemma csb_snd_at c d a b : csb c d -> csb a b -> csb (csnd_at c a) (csnd_at d b).
Proof.
  intros Hc Ha; pose proof Hc as (Cc & Cd & _); pose proof Ha as (Ca & Cb & _).
  split; [apply creg_snd_at; assumption | split; [apply creg_snd_at; assumption | split]]; intros m.
  - destruct (csb_sub _ _ m Hc) as (m1 & H1), (csb_sub _ _ m Ha) as (m2 & H2).
    exists (m + m1 + m2); intros sigma; set (M := m + m1 + m2); unfold csnd_at.
    destruct (eval_sub m m (le_n _)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hsn & _).
    apply (rsub_le_r _ _ _ (vsnd m (d M sigma) (vshift sigma (b M)))).
    + apply Hsn; [apply vrel_at, Cc | apply H1; lia | apply vrel_shift; [apply Ca | apply seq_refl]
                 | intros s; apply H2; lia].
    + apply vsnd_le; [lia | apply rle_refl | apply vle_refl].
  - destruct (csb_sup _ _ m Hc) as (m1 & H1), (csb_sup _ _ m Ha) as (m2 & H2).
    exists (m + S m + m1 + m2); intros sigma; set (M := m + S m + m1 + m2); unfold csnd_at.
    destruct (eval_sup m m) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hsn & _).
    apply (rsup_le_r _ _ (vsnd (m + S m) (c M sigma) (vshift sigma (a M)))).
    + apply Hsn; [apply vrel_at, Cc | apply H1; lia | apply vrel_shift; [apply Ca | apply seq_refl]
                 | intros s; apply H2; lia].
    + apply vsnd_le; [lia | apply rle_refl | apply vle_refl].
Qed.

Lemma csb_snd c d : csb c d -> csb (csnd c) (csnd d).
Proof. intros H; exact (csb_snd_at _ _ _ _ H (csb_fst _ _ H)). Qed.

Lemma csb_papp c d r : csb c d -> csb (cpapp c r) (cpapp d r).
Proof.
  intros Hc; pose proof Hc as (Cc & Cd & _).
  split; [apply creg_papp, Cc | split; [apply creg_papp, Cd | split]]; intros m.
  - destruct (csb_sub _ _ m Hc) as (m1 & H1).
    exists (m + m1); intros sigma; set (M := m + m1); unfold cpapp.
    destruct (eval_sub m m (le_n _)) as (_ & _ & _ & _ & Hpa & _).
    apply (rsub_le_r _ _ _ (vpapp m (d M sigma) (dsubst sigma r))).
    + apply Hpa; [apply vrel_at, Cc | apply H1; lia].
    + apply vpapp_le; [lia | apply rle_refl].
  - destruct (csb_sup _ _ m Hc) as (m1 & H1).
    exists (m + S m + m1); intros sigma; set (M := m + S m + m1); unfold cpapp.
    destruct (eval_sup m m) as (_ & _ & _ & _ & Hpa & _).
    apply (rsup_le_r _ _ (vpapp (m + S m) (c M sigma) (dsubst sigma r))).
    + apply Hpa; [apply vrel_at, Cc | apply H1; lia].
    + apply vpapp_le; [lia | apply rle_refl].
Qed.

(** A term is related to its substituted form, at environments that
    carry the substitution at each fuel. *)
Lemma csb_eval t rho delta t' rho' delta' : cereg rho -> cereg rho' ->
  (forall m, exists sg tau m', t = tm_subst sg (tm_dsubst tau t') /\ seq (dcomp delta tau) delta' /\
     env_sub m sg (cat rho m) delta (cat rho' m')) ->
  (forall m, exists sg tau m', t = tm_subst sg (tm_dsubst tau t') /\ seq (dcomp delta tau) delta' /\
     env_sup m sg (cat rho m') delta (cat rho' m)) ->
  csb (ceval t rho delta) (ceval t' rho' delta').
Proof.
  intros G G' H H'; split; [apply creg_eval, G | split; [apply creg_eval, G' | split]]; intros m.
  - destruct (H m) as (sg & tau & m1 & -> & Sd & K).
    exists (m + m1); intros sigma; unfold ceval.
    apply (rsub_le_r _ _ _ (eval m t' (cat rho' m1) delta' sigma)).
    + exact (proj1 (eval_sub m m (le_n _)) t' sg tau _ _ _ _ (erel_cat _ _ G) K Sd sigma).
    + apply eval_le; [lia | apply env_le_cat; [exact G' | lia]].
  - destruct (H' m) as (sg & tau & m1 & -> & Sd & K).
    exists (m + S m + m1); intros sigma; unfold ceval; set (M := m + S m + m1).
    apply (rsup_le_r _ _ (eval (m + S m) (tm_subst sg (tm_dsubst tau t')) (cat rho m1) delta sigma)).
    + exact (proj1 (eval_sup m m) t' sg tau _ _ _ _ (erel_cat _ _ G) K Sd sigma).
    + apply eval_le; [lia | apply env_le_cat; [exact G | lia]].
Qed.

(** * Closures *)

(** A part of a closure's type, at the same environments. *)
Lemma cclo_sb_map A A' B B' rho delta rho' delta' :
  (forall sg tau, A = ty_subst sg (ty_dsubst tau A') -> B = ty_subst sg (ty_dsubst tau B')) ->
  cclo_sb A rho delta A' rho' delta' -> cclo_sb B rho delta B' rho' delta'.
Proof.
  intros E (G & G' & H & H'); split; [exact G | split; [exact G' | split]]; intros m;
    [destruct (H m) as (sg & tau & m' & EA & Sd & K) | destruct (H' m) as (sg & tau & m' & EA & Sd & K)];
    exists sg, tau, m'; split; auto.
Qed.

Lemma cclo_sb_shift A rho delta A' rho' delta' sigma :
  cclo_sb A rho delta A' rho' delta' ->
  cclo_sb A (cenv_shift sigma rho) (dcomp sigma delta) A' (cenv_shift sigma rho') (dcomp sigma delta').
Proof.
  intros (G & G' & H & H'); split; [apply cereg_shift, G | split; [apply cereg_shift, G' | split]]; intros m;
    [destruct (H m) as (sg & tau & m' & EA & Sd & K) | destruct (H' m) as (sg & tau & m' & EA & Sd & K)];
    exists sg, tau, m'; (split; [exact EA | split; [apply seq_sim_comp, Sd |]]).
  - exact (env_sub_venv _ _ _ _ _ _ (erel_cat _ _ G) K).
  - exact (env_sup_venv _ _ _ _ _ _ (erel_cat _ _ G) K).
Qed.

Lemma cclo_sb_ren A rho delta A' rho' delta' xi :
  cclo_sb A rho delta A' rho' delta' ->
  cclo_sb A (cenv_ren xi rho) delta A' (cenv_ren xi rho') delta'.
Proof.
  intros (G & G' & H & H'); split; [apply cereg_ren, G | split; [apply cereg_ren, G' | split]]; intros m;
    [destruct (H m) as (sg & tau & m' & EA & Sd & K) | destruct (H' m) as (sg & tau & m' & EA & Sd & K)];
    exists sg, tau, m'; (split; [exact EA | split; [exact Sd |]]).
  - exact (env_sub_renv _ _ _ _ _ _ K).
  - exact (env_sup_renv _ _ _ _ _ _ K).
Qed.

Lemma cclo_sb_kripke A rho delta A' rho' delta' xi sigma :
  cclo_sb A rho delta A' rho' delta' ->
  cclo_sb A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta').
Proof. intros H; apply cclo_sb_ren, cclo_sb_shift, H. Qed.

Lemma cclo_sb_reg A rho delta A' rho' delta' :
  cclo_sb A rho delta A' rho' delta' -> cereg rho /\ cereg rho'.
Proof. intros (G & G' & _); split; assumption. Qed.

Lemma cclo_sb_head A rho delta A' rho' delta' :
  cclo_sb A rho delta A' rho' delta' -> ty_same_head A A'.
Proof.
  intros (_ & _ & H & _); destruct (H 0) as (sg & tau & m' & -> & _).
  destruct A'; cbn; auto.
Qed.

(** An environment extended on each side, below a binder of a term. *)
Lemma env_req_cat_ccons (x : comp) rho m : env_req (cat (ccons x rho) m) (econs (x m) (cat rho m)).
Proof. intros [| i] s; split; apply rle_refl. Qed.

Lemma env_sub_ccons m m1 sg rho delta rho' (x x' : comp) :
  env_sub m sg (cat rho m) delta (cat rho' m1) -> vsub m (x m) (x' m1) ->
  env_sub m (up sg) (cat (ccons x rho) m) delta (cat (ccons x' rho') m1).
Proof.
  intros H Hx k j sigma Hj.
  apply (rsub_le_l _ _ _ (eval j (up sg k) (econs (x m) (cat rho m)) delta sigma)).
  - exact (proj1 (eval_ext j (up sg k) _ _ delta delta (env_req_cat_ccons _ _ _) (seq_refl _) sigma)).
  - destruct k; exact (env_sub_up _ _ _ _ _ _ _ H Hx _ j sigma Hj).
Qed.

Lemma env_sup_ccons m m1 sg rho delta rho' (x x' : comp) :
  env_sup m sg (cat rho m1) delta (cat rho' m) -> vsup m (x' m) (x m1) ->
  env_sup m (up sg) (cat (ccons x rho) m1) delta (cat (ccons x' rho') m).
Proof.
  intros H Hx k sigma.
  apply (rsup_le_r _ _ (eval (S m) (up sg k) (econs (x m1) (cat rho m1)) delta sigma)).
  - destruct k; exact (env_sup_up _ _ _ _ _ _ _ H Hx _ sigma).
  - exact (proj2 (eval_ext (S m) (up sg k) _ _ delta delta (env_req_cat_ccons _ _ _) (seq_refl _) sigma)).
Qed.

(** A type under a binder of a term, in environments extended by
    related computations. *)
Lemma cclo_sb_cons A' A B B' rho delta rho' delta' a a' :
  (forall sg tau, A = ty_subst sg (ty_dsubst tau A') -> B = ty_subst (up sg) (ty_dsubst tau B')) ->
  cclo_sb A rho delta A' rho' delta' -> csb a a' ->
  cclo_sb B (ccons a rho) delta B' (ccons a' rho') delta'.
Proof.
  intros E (G & G' & H & H') Ha; pose proof Ha as (Ca & Ca' & _).
  split; [apply cereg_ccons; assumption | split; [apply cereg_ccons; assumption | split]]; intros m.
  - destruct (H m) as (sg & tau & m1 & EA & Sd & K), (csb_sub _ _ m Ha) as (m2 & H2).
    exists (up sg), tau, (m1 + m2); split; [apply E, EA | split; [exact Sd |]].
    apply env_sub_ccons.
    + apply (env_sub_up_fuel _ _ _ _ (cat rho' m1)); [apply env_le_cat; [exact G' | lia] | exact K].
    + apply H2; lia.
  - destruct (H' m) as (sg & tau & m1 & EA & Sd & K), (csb_sup _ _ m Ha) as (m2 & H2).
    exists (up sg), tau, (m1 + m2); split; [apply E, EA | split; [exact Sd |]].
    apply env_sup_ccons.
    + apply (env_sup_up_fuel _ _ (cat rho m1)); [apply env_le_cat; [exact G | lia] | exact K].
    + apply H2; lia.
Qed.

Lemma cclo_sb_pi_dom A B rho delta A' B' rho' delta' :
  cclo_sb (TPi A B) rho delta (TPi A' B') rho' delta' -> cclo_sb A rho delta A' rho' delta'.
Proof. apply cclo_sb_map; intros sg tau E; injection E as EA _; exact EA. Qed.

Lemma cclo_sb_pi_cod A B rho delta A' B' rho' delta' a a' :
  cclo_sb (TPi A B) rho delta (TPi A' B') rho' delta' -> csb a a' ->
  cclo_sb B (ccons a rho) delta B' (ccons a' rho') delta'.
Proof. apply cclo_sb_cons; intros sg tau E; injection E as _ EB; exact EB. Qed.

Lemma cclo_sb_sigma_fst A B rho delta A' B' rho' delta' :
  cclo_sb (TSigma A B) rho delta (TSigma A' B') rho' delta' -> cclo_sb A rho delta A' rho' delta'.
Proof. apply cclo_sb_map; intros sg tau E; injection E as EA _; exact EA. Qed.

Lemma cclo_sb_sigma_snd A B rho delta A' B' rho' delta' a a' :
  cclo_sb (TSigma A B) rho delta (TSigma A' B') rho' delta' -> csb a a' ->
  cclo_sb B (ccons a rho) delta B' (ccons a' rho') delta'.
Proof. apply cclo_sb_cons; intros sg tau E; injection E as _ EB; exact EB. Qed.

Lemma cclo_sb_path_line A a0 a1 rho delta A' a0' a1' rho' delta' r :
  cclo_sb (TPath A a0 a1) rho delta (TPath A' a0' a1') rho' delta' ->
  cclo_sb A rho (dscons r delta) A' rho' (dscons r delta').
Proof.
  intros (G & G' & H & H'); split; [exact G | split; [exact G' | split]]; intros m;
    [destruct (H m) as (sg & tau & m' & EA & Sd & K) | destruct (H' m) as (sg & tau & m' & EA & Sd & K)];
    injection EA as EA _ _; exists (dlift sg), (dup tau), m';
    (split; [exact EA | split; [apply seq_sim_cons, Sd |]]).
  - exact (env_sub_dlift _ _ _ _ _ _ K (fun i => eq_refl)).
  - exact (env_sup_dlift _ _ _ _ _ _ K (fun i => eq_refl)).
Qed.

Lemma cclo_sb_path_ends A a0 a1 rho delta A' a0' a1' rho' delta' :
  cclo_sb (TPath A a0 a1) rho delta (TPath A' a0' a1') rho' delta' ->
  csb (ceval a0 rho delta) (ceval a0' rho' delta') /\
  csb (ceval a1 rho delta) (ceval a1' rho' delta').
Proof.
  intros (G & G' & H & H'); split; (apply csb_eval; [exact G | exact G' | |]); intros m;
    [destruct (H m) as (sg & tau & m' & EA & Sd & K) | destruct (H' m) as (sg & tau & m' & EA & Sd & K)
    |destruct (H m) as (sg & tau & m' & EA & Sd & K) | destruct (H' m) as (sg & tau & m' & EA & Sd & K)];
    injection EA as _ E0 E1; exists sg, tau, m'; auto.
Qed.

Lemma cclo_sb_glue_T a T f B rho delta a' T' f' B' rho' delta' :
  cclo_sb (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' -> cclo_sb T rho delta T' rho' delta'.
Proof. apply cclo_sb_map; intros sg tau E; injection E as _ ET _ _; exact ET. Qed.

Lemma cclo_sb_glue_B a T f B rho delta a' T' f' B' rho' delta' :
  cclo_sb (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' -> cclo_sb B rho delta B' rho' delta'.
Proof. apply cclo_sb_map; intros sg tau E; injection E as _ _ _ EB; exact EB. Qed.

Lemma cclo_sb_glue_equiv a T f B rho delta a' T' f' B' rho' delta' :
  cclo_sb (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' ->
  cclo_sb (equiv T B) rho delta (equiv T' B') rho' delta'.
Proof.
  apply cclo_sb_map; intros sg tau E; injection E as _ ET _ EB.
  rewrite ty_dsubst_equiv, ty_subst_equiv, <- ET, <- EB; reflexivity.
Qed.

Lemma cclo_sb_glue_dec a T f B rho delta a' T' f' B' rho' delta' :
  cclo_sb (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' ->
  decide [] (csubst delta a) = decide [] (csubst delta' a') /\
  forall sigma, decide [] (csubst (dcomp sigma delta) a) = decide [] (csubst (dcomp sigma delta') a').
Proof.
  intros (_ & _ & H & _); destruct (H 0) as (sg & tau & m' & E & Sd & _); injection E as -> _ _ _.
  split; [| intros sigma]; apply decide_sim; [exact Sd | apply seq_sim_comp, Sd].
Qed.

Lemma cclo_sb_glue_f a T f B rho delta a' T' f' B' rho' delta' :
  cclo_sb (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' ->
  csb (ceval f rho delta) (ceval f' rho' delta').
Proof.
  intros (G & G' & H & H'); apply csb_eval; [exact G | exact G' | |]; intros m;
    [destruct (H m) as (sg & tau & m' & EA & Sd & K) | destruct (H' m) as (sg & tau & m' & EA & Sd & K)];
    injection EA as _ _ Ef _; exists sg, tau, m'; auto.
Qed.

Lemma cclo_sb_el t rho delta t' rho' delta' :
  cclo_sb (TEl t) rho delta (TEl t') rho' delta' -> csb (ceval t rho delta) (ceval t' rho' delta').
Proof.
  intros (G & G' & H & H'); apply csb_eval; [exact G | exact G' | |]; intros m;
    [destruct (H m) as (sg & tau & m' & EA & Sd & K) | destruct (H' m) as (sg & tau & m' & EA & Sd & K)];
    injection EA as Et; exists sg, tau, m'; auto.
Qed.

(** Ungluing related computations at related Glue closures. *)
Lemma cclo_sb_unglue a T f B rho delta a' T' f' B' rho' delta' c c' :
  cclo_sb (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' -> csb c c' ->
  csb (cunglue a rho delta (ceval f rho delta) c) (cunglue a' rho' delta' (ceval f' rho' delta') c').
Proof.
  intros HX Hc; pose proof (cclo_sb_glue_f _ _ _ _ _ _ _ _ _ _ _ _ HX) as Hf.
  pose proof Hc as (Cc & Cc' & _); pose proof Hf as (Cf & Cf' & _).
  destruct HX as (G & G' & H & H').
  split; [apply creg_unglue; assumption | split; [apply creg_unglue; assumption | split]]; intros m.
  - destruct (H m) as (sg & tau & m1 & EA & Sd & K); injection EA as -> _ _ _.
    destruct (csb_sub _ _ m Hf) as (m2 & H2), (csb_sub _ _ m Hc) as (m3 & H3).
    exists (m + m1 + m2 + m3); intros sigma; set (M := m + m1 + m2 + m3); unfold cunglue.
    destruct (eval_sub m m (le_n _)) as (_ & _ & Hun & _).
    apply (rsub_le_r _ _ _ (vunglue_at m a' (cat rho' m1) delta' (ceval f' rho' delta' M) (c' M) sigma)).
    + apply (Hun sg tau); [apply erel_cat, G | exact K | exact Sd | apply Cf | apply H2; lia
                          | apply Cc | apply H3; lia].
    + apply vunglue_at_le; [lia | apply env_le_cat; [exact G' | lia] | apply seq_refl
                           | apply vle_refl | apply vle_refl].
  - destruct (H' m) as (sg & tau & m1 & EA & Sd & K); injection EA as -> _ _ _.
    destruct (csb_sup _ _ m Hf) as (m2 & H2), (csb_sup _ _ m Hc) as (m3 & H3).
    exists (m + S m + m1 + m2 + m3); intros sigma; set (M := m + S m + m1 + m2 + m3); unfold cunglue.
    destruct (eval_sup m m) as (_ & _ & Hun & _).
    apply (rsup_le_r _ _ (vunglue_at (m + S m) (csubst tau a') (cat rho m1) delta
                              (ceval f rho delta M) (c M) sigma)).
    + apply (Hun sg tau); [apply erel_cat, G | exact K | exact Sd | apply Cf | apply H2; lia
                          | apply Cc | apply H3; lia].
    + apply vunglue_at_le; [lia | apply env_le_cat; [exact G | lia] | apply seq_refl
                           | apply vle_refl | apply vle_refl].
Qed.

(** Reflections at related closures. *)
Lemma cclo_sb_reflect A rho delta A' rho' delta' e :
  cclo_sb A rho delta A' rho' delta' -> csb (creflect A rho delta e) (creflect A' rho' delta' e).
Proof.
  intros (G & G' & H & H').
  split; [apply creg_reflect, G | split; [apply creg_reflect, G' | split]]; intros m.
  - destruct (H m) as (sg & tau & m1 & -> & Sd & K).
    exists (m + m1); intros sigma; unfold creflect, vreflect.
    apply (rsub_le_r _ _ _ (reflect m A' (venv sigma (cat rho' m1)) (dcomp sigma delta') (tm_dsubst sigma e))).
    + destruct (eval_sub m m (le_n _)) as (_ & _ & _ & _ & _ & _ & _ & Hre & _).
      apply Hre; [apply erel_venv; [apply erel_cat, G | apply seq_refl]
                 | apply env_sub_venv; [apply erel_cat, G | exact K] | apply seq_sim_comp, Sd].
    + apply reflect_le; [lia | apply env_le_venv, env_le_cat; [exact G' | lia] | apply seq_refl].
  - destruct (H' m) as (sg & tau & m1 & -> & Sd & K).
    exists (m + S m + m1); intros sigma; unfold creflect, vreflect; set (M := m + S m + m1).
    apply (rsup_le_r _ _ (reflect (m + S m) (ty_subst sg (ty_dsubst tau A')) (venv sigma (cat rho m1))
                              (dcomp sigma delta) (tm_dsubst sigma e))).
    + destruct (eval_sup m m) as (_ & _ & _ & _ & _ & _ & _ & Hre & _).
      apply Hre; [apply erel_venv; [apply erel_cat, G | apply seq_refl]
                 | apply env_sup_venv; [apply erel_cat, G | exact K] | apply seq_sim_comp, Sd].
    + apply reflect_le; [lia | apply env_le_venv, env_le_cat; [exact G | lia] | apply seq_refl].
Qed.

(** A closure with itself. *)
Lemma cclo_sb_refl A rho delta : cereg rho -> cclo_sb A rho delta A rho delta.
Proof.
  intros G; split; [exact G | split; [exact G | split]]; intros m; exists var, dvar, m;
    (split; [symmetry; apply ty_subst_id_dvar | split; [apply dcomp_id_r |]]).
  - apply env_sub_id.
  - intros k sigma; exact (rsup_refl _ _).
Qed.

(** * Examples *)

(** A closed term under any two regular environments is related to
    itself. *)
Example csb_ceval_ttrue rho delta : cereg rho -> csb (ceval ttrue rho delta) (ceval ttrue rho delta).
Proof. intros G; apply csb_refl, creg_eval, G. Qed.
