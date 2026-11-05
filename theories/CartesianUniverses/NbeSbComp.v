(** Computations and closures of C4's completeness model related up to
    a substitution of terms: [csb c d] asks of regular computations
    that each fuel of [c] be below some fuel of [d] by [rsub], and each
    fuel of [d] below some fuel of [c] by [rsup], at the grade of the
    fuel on the left; [cclo_sb] asks the same of the environments of two
    closures, one of whose types is the other's substituted. So a
    substituted type and the type under the environment of the
    substitution's values are related, in the two directions that
    [eval_sub] and [eval_sup] give. This file has the laws of [csb] at
    the operations on computations, as NbeSimClo.v's are of similarity;
    NbeSbClo.v has those of [cclo_sb]. C4's Norm, part (n3d8h3c4a)
    (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbeSimClo.v and NbeSimDir.v,
    with a fuel chosen on each side, since [eval_sub] and [eval_sup]
    relate one fuel to another, and regularity inside the relation,
    since the applications at those fuels are moved up by monotonicity.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.EvalSubstSup, CartesianUniverses.NbeSimClo,
    CartesianUniverses.NbePerExt, CartesianUniverses.Fuel, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Export EvalSubstSup NbeSimClo.
From Loquat.CartesianUniverses Require Import Fuel.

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

(** * Examples *)

(** A closed term under any two regular environments is related to
    itself. *)
Example csb_ceval_ttrue rho delta : cereg rho -> csb (ceval ttrue rho delta) (ceval ttrue rho delta).
Proof. intros G; apply csb_refl, creg_eval, G. Qed.
