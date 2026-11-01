(** Weakening, the lifted substitution and renamings as substitutions
    for C4's completeness model (C4's Norm, part (n3d8b2),
    docs/plans/c4-norm.md): [cper] at a renamed type, read through the
    renaming; [cper] along similar and cofinal computations; a
    variable's evaluation cofinal with its computation; related
    substitutions weakened and lifted; a renaming as a substitution
    relating environments that NbeCtx.v relates; and validity for
    related substitutions giving the validity of NbeCtx.v.

    Source: Written here, following C3's NbeSubst.v (CartesianCircle),
    the part after its Kripke law, and its laws of [cper] at renamed
    types and along similar, cofinal and equal computations.
    Departures: C3 takes these laws of [cper] from its laws of [cteq];
    C4 takes them from those of a derivation at a level, by similarity
    of closures ([teq_sim_lvl]) and by cofinality ([teq_cof_lvl]),
    keeping the derivation's relation. C3's laws at equal environments
    and stages are not restated.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSubst, CartesianUniverses.NbeSimLevels,
    CartesianUniverses.NbeCofLevels, CartesianUniverses.NbeSimDir,
    CartesianUniverses.EvalSimilar, CartesianUniverses.SubstLaws,
    CartesianUniverses.ContextLaws, CartesianUniverses.SyntaxLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Import NbeSimLevels NbeCofLevels NbeSimDir EvalSimilar
  SubstLaws ContextLaws SyntaxLaws.
From Loquat.CartesianUniverses Require Export NbeSubst.
Import ListNotations.

(** * The relation at a renamed type *)

(** A renamed type is similar to the type under the environment read
    through the renaming. *)
Lemma cclo_sim_ren_r A xi rho delta :
  cclo_sim (ty_ren xi A) rho delta A (fun k => rho (xi k)) delta.
Proof.
  intros m; exists xi, dvar; rewrite ty_dsubst_id.
  split; [reflexivity | split; [intros i; reflexivity | intros k; apply vsim_refl]].
Qed.

Lemma cper_ty_ren A xi rho delta c c' : cereg rho ->
  cper (ty_ren xi A) rho delta c c' <-> cper A (fun k => rho (xi k)) delta c c'.
Proof.
  intros G; assert (Gx : cereg (fun k => rho (xi k))) by (intros k; apply G).
  pose proof (cclo_sim_ren_r A xi rho delta) as K.
  split; intros (l & R & D & H); exists l, R; split; [| exact H | | exact H].
  - exact (proj1 (teq_sim_lvl _ _ _ _ _ _ _ _ D G G) false _ _ _ _ _ _ Gx Gx K K).
  - exact (proj1 (teq_sim_lvl _ _ _ _ _ _ _ _ D Gx Gx) true _ _ _ _ _ _ G G K K).
Qed.

(** * Similar and cofinal computations *)

(** [cper] relates computations similar to related ones. *)
Lemma cper_csim A rho delta c c' d d' : cereg rho -> creg c -> creg c' ->
  csim c d -> csim c' d' -> cper A rho delta d d' -> cper A rho delta c c'.
Proof.
  intros G Rc Rc' Hc Hc' (l & R & D & H); exists l, R; split; [exact D |].
  exact (proj2 (teq_sim_lvl _ _ _ _ _ _ _ _ D G G) true _ _ _ _ H Hc Hc' Rc Rc').
Qed.

(** The converse of [cper_csim]. *)
Lemma cper_csim_r A rho delta c c' d d' : cereg rho -> creg d -> creg d' ->
  csim c d -> csim c' d' -> cper A rho delta c c' -> cper A rho delta d d'.
Proof.
  intros G Rd Rd' Hc Hc' (l & R & D & H); exists l, R; split; [exact D |].
  exact (proj2 (teq_sim_lvl _ _ _ _ _ _ _ _ D G G) false _ _ _ _ H Hc Hc' Rd Rd').
Qed.

(** [cper] relates computations cofinal with related ones. *)
Lemma cper_ccof A rho delta c c' d d' : cereg rho -> creg d -> creg d' ->
  ccof c d -> ccof c' d' -> cper A rho delta c c' -> cper A rho delta d d'.
Proof.
  intros G Rd Rd' Hc Hc' (l & R & D & H); exists l, R; split; [exact D |].
  exact (proj2 (teq_cof_lvl _ _ _ _ _ _ _ _ D G G) _ _ _ _ H Hc Hc' Rd Rd').
Qed.

(** Computations related at a closure are regular. *)
Lemma cper_reg A rho delta c c' : cper A rho delta c c' -> creg c /\ creg c'.
Proof.
  intros (l & R & D & H); exact (teq_creg l (uels l) (fun j _ => uels_creg l j) _ _ _ _ _ _ _ D _ _ H).
Qed.

(** Moving one side of a relation along cofinal, similar and equal
    computations. *)

Lemma cper_r_ccof X rho0 delta0 c d d' : cereg rho0 -> creg d' -> ccof d d' ->
  cper X rho0 delta0 c d -> cper X rho0 delta0 c d'.
Proof.
  intros G0 R' H P; destruct (cper_reg _ _ _ _ _ P) as (Rc & _).
  exact (cper_ccof _ _ _ _ _ _ _ G0 Rc R' (ccof_refl c) H P).
Qed.

Lemma cper_r_sim X rho0 delta0 c d d' : cereg rho0 -> creg d' -> csim d' d ->
  cper X rho0 delta0 c d -> cper X rho0 delta0 c d'.
Proof.
  intros G0 R' H P; destruct (cper_reg _ _ _ _ _ P) as (Rc & _).
  exact (cper_csim _ _ _ _ _ _ _ G0 Rc R' (csim_refl c) H P).
Qed.

Lemma cper_r_eq X rho0 delta0 c d d' : cereg rho0 -> creg d' -> comp_eq d d' ->
  cper X rho0 delta0 c d -> cper X rho0 delta0 c d'.
Proof.
  intros G0 R' H P; destruct (cper_reg _ _ _ _ _ P) as (Rc & _).
  exact (cper_ext _ _ _ _ _ _ _ G0 (comp_eq_refl c) H Rc R' P).
Qed.

Lemma cper_l_ccof X rho0 delta0 c c2 d : cereg rho0 -> creg c2 -> ccof c c2 ->
  cper X rho0 delta0 c d -> cper X rho0 delta0 c2 d.
Proof.
  intros G0 R2 H P; destruct (cper_reg _ _ _ _ _ P) as (_ & Rd).
  exact (cper_ccof _ _ _ _ _ _ _ G0 R2 Rd H (ccof_refl d) P).
Qed.

Lemma cper_l_sim X rho0 delta0 c c2 d : cereg rho0 -> creg c2 -> csim c2 c ->
  cper X rho0 delta0 c d -> cper X rho0 delta0 c2 d.
Proof.
  intros G0 R2 H P; destruct (cper_reg _ _ _ _ _ P) as (_ & Rd).
  exact (cper_csim _ _ _ _ _ _ _ G0 R2 Rd H (csim_refl d) P).
Qed.

Lemma cper_l_eq X rho0 delta0 c c2 d : cereg rho0 -> creg c2 -> comp_eq c c2 ->
  cper X rho0 delta0 c d -> cper X rho0 delta0 c2 d.
Proof.
  intros G0 R2 H P; destruct (cper_reg _ _ _ _ _ P) as (_ & Rd).
  exact (cper_ext _ _ _ _ _ _ _ G0 H (comp_eq_refl d) R2 Rd P).
Qed.

(** Evaluation of a variable reads the environment, from fuel [1] on. *)
Lemma ccof_var n rho delta : cereg rho -> ccof (ceval (var n) rho delta) (rho n).
Proof.
  intros G; split; intros m.
  - exists m; destruct m as [| m]; intros s; [exact I | apply rle_refl].
  - exists (S m); apply (proj1 (G n)); auto.
Qed.

(** * Weakening and the lifted substitution *)

(** Weakening: the renamed substitutions under the environments
    extended by any computations. *)
Lemma csub_per_wk Gamma delta tau rho tau' rho' a a' : cereg rho -> cereg rho' ->
  creg a -> creg a' -> csub_per Gamma delta tau rho tau' rho' ->
  csub_per Gamma delta (fun k => tm_ren S (tau k)) (ccons a rho)
    (fun k => tm_ren S (tau' k)) (ccons a' rho').
Proof.
  intros G G' Ra Ra'; revert tau tau'; induction Gamma as [| A Gamma IH];
    intros tau tau' H; [exact I |].
  destruct H as (H1 & H2); split; [apply IH, H1 |].
  assert (G1 : cereg (ccons a rho)) by (apply cereg_ccons; assumption).
  assert (G1' : cereg (ccons a' rho')) by (apply cereg_ccons; assumption).
  change (ty_subst (stl (fun k => tm_ren S (tau k))) A)
    with (ty_subst (fun k => tm_ren S (stl tau k)) A).
  rewrite <- ty_ren_subst; apply cper_ty_ren; [exact G1 |].
  refine (cper_csim _ _ _ _ _ _ _ G (creg_eval _ _ _ G1) (creg_eval _ _ _ G1') _ _ H2);
    intros m; apply eval_ren_sim.
Qed.

(** The lifted substitutions under the environments extended by
    computations related at the substituted type. *)
Lemma csub_per_up Gamma delta tau rho tau' rho' A a a' : cereg rho -> cereg rho' ->
  csub_per Gamma delta tau rho tau' rho' -> cper (ty_subst tau A) rho delta a a' ->
  csub_per (A :: Gamma) delta (up tau) (ccons a rho) (up tau') (ccons a' rho').
Proof.
  intros G G' H Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
  assert (G1 : cereg (ccons a rho)) by (apply cereg_ccons; assumption).
  assert (G1' : cereg (ccons a' rho')) by (apply cereg_ccons; assumption).
  split; [exact (csub_per_wk _ _ _ _ _ _ _ _ G G' Ra Ra' H) |].
  change (stl (up tau)) with (fun k => tm_ren S (tau k)).
  rewrite <- ty_ren_subst; apply cper_ty_ren; [exact G1 |].
  apply (cper_ccof _ rho delta a a'); auto using creg_eval.
  - apply ccof_sym, (ccof_var 0 _ _ G1).
  - apply ccof_sym, (ccof_var 0 _ _ G1').
Qed.

(** * Renamings as substitutions *)

(** A renaming, as a substitution, relates environments that NbeCtx.v
    relates when read through it. *)
Lemma csub_per_cenv Gamma delta rho rho' : cereg rho -> cereg rho' ->
  forall xi, cenv_per Gamma delta (fun k => rho (xi k)) (fun k => rho' (xi k)) ->
  csub_per Gamma delta (fun k => var (xi k)) rho (fun k => var (xi k)) rho'.
Proof.
  intros G G'; induction Gamma as [| A Gamma IH]; intros xi H; [exact I |].
  destruct H as (H1 & H2); split; [exact (IH (fun k => xi (S k)) H1) |].
  change (stl (fun k => var (xi k))) with (fun k => var (xi (S k))).
  rewrite ty_subst_var_ren; apply cper_ty_ren; [exact G |].
  refine (cper_ccof _ (ctl (fun k => rho (xi k))) delta (rho (xi 0)) (rho' (xi 0)) _ _ _
    (creg_eval _ _ _ G) (creg_eval _ _ _ G') _ _ H2); [intros k; apply G | |];
    apply ccof_sym, ccof_var; assumption.
Qed.

(** Validity for related substitutions gives validity of NbeCtx.v. *)
Lemma csctx_cctx Gamma delta : csctx Gamma delta -> cctx Gamma delta.
Proof.
  induction Gamma as [| A Gamma IH]; intros HG; [exact I |].
  destruct HG as (HG & l & HA); split; [exact (IH HG) |].
  exists l; intros rho rho' G G' H.
  pose proof (HA _ _ _ _ G G' (csub_per_cenv _ _ _ _ G G' (fun k => k) H)) as T.
  change (fun k => var k) with var in T; rewrite ty_subst_id in T; exact T.
Qed.

(** * Examples *)

(** The identity substitution relates environments related at the
    context. *)
Example csub_per_var Gamma delta rho rho' : cereg rho -> cereg rho' ->
  cenv_per Gamma delta rho rho' -> csub_per Gamma delta var rho var rho'.
Proof. intros G G' H; exact (csub_per_cenv _ _ _ _ G G' (fun k => k) H). Qed.
