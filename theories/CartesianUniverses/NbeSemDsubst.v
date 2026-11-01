(** The laws of C4's completeness model under substitutions of
    dimensions (C4's Norm, part (n3d8d3a), docs/plans/c4-norm.md),
    which the rules of paths use (NbeSemPath.v): the relation at
    closures moved to equal environments and stages, the relations at a
    type substituted in its dimensions, and related substitutions along
    a substitution of dimensions, under a dimension binder and at a
    shifted stage.

    Source: Written here, following the first sections of C3's
    NbeSemPath.v (CartesianCircle), its lemmas named above.
    Departures: C3's laws of [cper] at equal environments and stages
    are stated here ([cper_eenv], [cteq_eenv]), from [teq_ext_lvl];
    the laws at a type substituted in its dimensions come from
    similarity of closures ([teq_sim_lvl]), as NbeSubstWk.v's at a
    renamed type; and related substitutions reach a shifted stage
    through the Kripke law at the identity renaming ([csem_shift]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Instances,
    CartesianUniverses.NbeSemForm, CartesianUniverses.NbeShiftLaws,
    CartesianUniverses.NbePerLaws, CartesianUniverses.NbeSimLevels,
    CartesianUniverses.EvalSimilar, CartesianUniverses.SubstLaws,
    CartesianUniverses.ContextLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianUniverses Require Export NbeSemForm.
From Loquat.CartesianUniverses Require Import NbeShiftLaws NbePerLaws NbeSimLevels EvalSimilar
  SubstLaws ContextLaws.
Import ListNotations.

(** * The relation at equal environments and stages *)

Lemma cper_eenv A rho rho1 delta delta1 c c' : cereg rho -> cereg rho1 ->
  ceenv rho rho1 -> seq delta delta1 -> cper A rho delta c c' -> cper A rho1 delta1 c c'.
Proof.
  intros G G1 E Q (l & R & D & H); exists l, R; split; [| exact H].
  exact (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D G G) _ _ _ _ G1 G1 E Q E Q).
Qed.

Lemma cteq_eenv l A rho delta A' rho' delta' rho1 delta1 rho1' delta1' :
  cereg rho -> cereg rho' -> cereg rho1 -> cereg rho1' ->
  ceenv rho rho1 -> seq delta delta1 -> ceenv rho' rho1' -> seq delta' delta1' ->
  cteq l A rho delta A' rho' delta' -> cteq l A rho1 delta1 A' rho1' delta1'.
Proof.
  intros G G' G1 G1' E Q E' Q' (R & D); exists R.
  exact (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D G G') _ _ _ _ G1 G1' E Q E' Q').
Qed.

(** * The relations at a type substituted in its dimensions *)

Lemma cclo_sim_dsubst_r A zeta rho delta :
  cclo_sim (ty_dsubst zeta A) rho delta A rho (dcomp delta zeta).
Proof.
  intros m; exists (fun n => n), zeta; rewrite ty_ren_id.
  split; [reflexivity | split; [intros i; reflexivity | intros k; apply vsim_refl]].
Qed.

Lemma cper_ty_dsubst A zeta rho delta c c' : cereg rho ->
  cper (ty_dsubst zeta A) rho delta c c' <-> cper A rho (dcomp delta zeta) c c'.
Proof.
  intros G; pose proof (cclo_sim_dsubst_r A zeta rho delta) as K.
  split; intros (l & R & D & H); exists l, R; split; [| exact H | | exact H].
  - exact (proj1 (teq_sim_lvl _ _ _ _ _ _ _ _ D G G) false _ _ _ _ _ _ G G K K).
  - exact (proj1 (teq_sim_lvl _ _ _ _ _ _ _ _ D G G) true _ _ _ _ _ _ G G K K).
Qed.

Lemma cteq_ty_dsubst l A B zeta zeta' rho delta rho' delta' : cereg rho -> cereg rho' ->
  cteq l (ty_dsubst zeta A) rho delta (ty_dsubst zeta' B) rho' delta' <->
  cteq l A rho (dcomp delta zeta) B rho' (dcomp delta' zeta').
Proof.
  intros G G'; pose proof (cclo_sim_dsubst_r A zeta rho delta) as K.
  pose proof (cclo_sim_dsubst_r B zeta' rho' delta') as K'.
  split; intros (R & D); exists R.
  - exact (proj1 (teq_sim_lvl _ _ _ _ _ _ _ _ D G G') false _ _ _ _ _ _ G G' K K').
  - exact (proj1 (teq_sim_lvl _ _ _ _ _ _ _ _ D G G') true _ _ _ _ _ _ G G' K K').
Qed.

(** A computation related at a line at the stage that reads a
    direction is related at the line's instance there. *)
Lemma cper_line_dsubst1 r A delta tau rho c c' : cereg rho ->
  cper (ty_subst (dlift tau) A) rho (dscons (dsubst delta r) delta) c c' <->
  cper (ty_subst tau (ty_dsubst1 r A)) rho delta c c'.
Proof.
  intros G; rewrite ty_subst_dsubst1; unfold ty_dsubst1; rewrite (cper_ty_dsubst _ _ _ _ _ _ G).
  split; apply (cper_eenv _ _ _ _ _ _ _ G G (ceenv_refl _));
    [apply seq_dsubst1 | apply seq_sym, seq_dsubst1].
Qed.

(** * Related substitutions along a substitution of dimensions *)

Lemma csub_per_ext Gamma delta delta2 tau rho rho2 tau' rho' rho2' :
  cereg rho -> cereg rho2 -> cereg rho' -> cereg rho2' -> ceenv rho rho2 -> ceenv rho' rho2' ->
  seq delta delta2 -> csub_per Gamma delta tau rho tau' rho' -> csub_per Gamma delta2 tau rho2 tau' rho2'.
Proof.
  intros G G2 G' G2' E E' Q; revert tau tau'; induction Gamma as [| A Gamma IH]; intros tau tau' H;
    [exact I |].
  destruct H as (H1 & H2); split; [apply IH, H1 |].
  exact (cper_ext _ _ _ _ _ _ _ G2 (comp_eq_eval _ _ _ _ _ E Q) (comp_eq_eval _ _ _ _ _ E' Q)
    (creg_eval _ _ _ G2) (creg_eval _ _ _ G2') (cper_eenv _ _ _ _ _ _ _ G G2 E Q H2)).
Qed.

(** Related substitutions at a stage [E] are related at the context
    substituted by [ζ], substituted by [ζ] themselves, at any stage
    that reads [E] after [ζ]. *)
Lemma csub_per_dsubst Gamma E delta zeta tau rho tau' rho' : cereg rho -> cereg rho' ->
  seq E (dcomp delta zeta) -> csub_per Gamma E tau rho tau' rho' ->
  csub_per (map (ty_dsubst zeta) Gamma) delta (fun n => tm_dsubst zeta (tau n)) rho
    (fun n => tm_dsubst zeta (tau' n)) rho'.
Proof.
  intros G G' Q; revert tau tau'; induction Gamma as [| A Gamma IH]; intros tau tau' H; [exact I |].
  destruct H as (H1 & H2); split; [apply IH, H1 |].
  change (stl (fun n => tm_dsubst zeta (tau n))) with (fun n => tm_dsubst zeta (stl tau n)).
  rewrite <- ty_dsubst_subst; apply (cper_ty_dsubst _ _ _ _ _ _ G).
  refine (cper_csim _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G') _ _ _).
  - intros m; apply eval_dsubst_sim.
  - intros m; apply eval_dsubst_sim.
  - exact (cper_ext _ _ _ _ _ _ _ G (comp_eq_eval _ _ _ _ _ (ceenv_refl _) Q)
      (comp_eq_eval _ _ _ _ _ (ceenv_refl _) Q) (creg_eval _ _ _ G) (creg_eval _ _ _ G')
      (cper_eenv _ _ _ _ _ _ _ G G (ceenv_refl _) Q H2)).
Qed.

(** Under a dimension binder. *)
Corollary csub_per_dlift Gamma delta tau rho tau' rho' r : cereg rho -> cereg rho' ->
  csub_per Gamma delta tau rho tau' rho' ->
  csub_per (dshift_ctx Gamma) (dscons r delta) (dlift tau) rho (dlift tau') rho'.
Proof.
  intros G G'; exact (csub_per_dsubst _ _ _ _ _ _ _ _ G G' (seq_sym _ _ (dshift_seq r delta))).
Qed.

(** The premises of a judgment hold again at a shifted stage. *)
Lemma csem_shift phi Gamma delta tau rho tau' rho' sigma : csem_ctx phi Gamma ->
  Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  csub_per Gamma (dcomp sigma delta) tau (cenv_shift sigma rho) tau' (cenv_shift sigma rho').
Proof.
  intros HG Hs G G' E.
  destruct (csem_kripke _ _ _ _ _ _ _ (fun n => n) sigma HG Hs G G' E) as (_ & G1 & G1' & E1).
  exact (csub_per_ext _ _ _ _ _ _ _ _ _ G1 (cereg_shift _ _ G) G1' (cereg_shift _ _ G')
    (ceenv_ren_id _) (ceenv_ren_id _) (seq_refl _) E1).
Qed.

(** A judgment at an instance of a line of types relates at the line,
    at the stage that reads the instance's dimension. *)
Lemma cper_dsubst1_line r phi Gamma A a a' delta tau rho tau' rho' :
  csem_tm_eq phi Gamma a a' (ty_dsubst1 r A) ->
  Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  cper (ty_subst (dlift tau) A) rho (dscons (dsubst delta r) delta)
    (ceval (tm_subst tau a) rho delta) (ceval (tm_subst tau' a') rho' delta).
Proof.
  intros Ha Hs G G' E.
  exact (proj2 (cper_line_dsubst1 r A delta tau rho _ _ G) (proj2 Ha _ _ _ _ _ Hs G G' E)).
Qed.

(** * Examples *)

(** The closure of [bool] substituted in its dimensions relates what
    [bool] relates. *)
Example cper_bool_dsubst zeta rho delta c c' : cereg rho ->
  cper (ty_dsubst zeta TBool) rho delta c c' <-> cper TBool rho (dcomp delta zeta) c c'.
Proof. apply cper_ty_dsubst. Qed.
