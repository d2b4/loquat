(** A composition at a Glue line on its cofibration in C4's gluing family (Gluing.v):
    where [∀z.α] holds at the composition's stage, the Glue line is its [T] at every
    stage of the line, so the composition's premises hold along [T]
    ([gcom_prem_glue_on]), and the composition is glued as [T]'s ([gkan_glue_on]). Part
    (n4e5a) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbeKanGlueOn.v, whose [ckan_at_glue_on_l] is this
    in the completeness model, and C3's GluingGluePartAt.v (CartesianCircle), whose
    [glued_ty_glue_cof] reads a Glue line from its shape. Departure: a line's instance is
    glued to its closure, so on the cofibration it need not be a Glue type, and the case
    is separate from the case off it.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingKanBound.
From Loquat.CartesianUniverses Require Import GluingUnglue NbeSemComplete.
Import ListNotations.

(** * One stage on the cofibration *)

Lemma gty_one_glue_on l a T f B rho delta Gamma X : decide [] (csubst delta a) = true ->
  gty_one l (TGlue a T f B) rho delta Gamma X -> gty_one l T rho delta Gamma X.
Proof.
  intros Ha (P & E & D & Hp); exists P, E; split; [| exact Hp].
  destruct (glu_glue_inv _ _ _ _ _ _ _ _ _ _ D) as [[_ D2] | [Hoff _]]; [exact D2 | congruence].
Qed.

Lemma gl_one_glue_on l a T f B rho delta Gamma X u c : decide [] (csubst delta a) = true ->
  gl_one l (TGlue a T f B) rho delta Gamma X u c -> gl_one l T rho delta Gamma X u c.
Proof.
  intros Ha (P & E & D & He); exists P, E; split; [| exact He].
  destruct (glu_glue_inv _ _ _ _ _ _ _ _ _ _ D) as [[_ D2] | [Hoff _]]; [exact D2 | congruence].
Qed.

Section On.
Variables (l : nat) (c0 : cof) (T0 : ty) (f0 : tm) (B0 : ty) (rho : cenv) (delta : stage).
Hypotheses (G : cereg rho) (Hc : decide [] (csubst delta (call c0)) = true).

Let GS s : cereg (cenv_shift s rho) := cereg_shift s _ G.

(** * The premises *)

Theorem gcom_prem_glue_on Delta A' r r' a t b T B :
  gcom_prem l (TGlue c0 T0 f0 B0) rho delta Delta A' r r' a t b T B ->
  gcom_prem l T0 rho delta Delta A' r r' a t b T B.
Proof.
  intros H.
  pose proof (decide_call_point _ _ (dsubst delta r') Hc) as Hr'.
  pose proof (ccof_com_glue_on c0 T0 f0 B0 r r' a T B rho delta G Hc) as Hcof.
  pose proof (creg_eval (com T0 r r' a T B) rho delta G) as Rc.
  destruct (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (M1 & M2 & M3 & M4 & M5 & M6 & M7).
  constructor.
  - intros s x; exact (gty_one_glue_on _ _ _ _ _ _ _ _ _ (decide_call_at _ _ s x Hc) (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H s x)).
  - exact (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H).
  - intros s x Hs; exact (gl_one_glue_on _ _ _ _ _ _ _ _ _ _ _ (decide_call_at _ _ s x Hc) (gp_tube _ _ _ _ _ _ _ _ _ _ _ _ _ H s x Hs)).
  - exact (gp_tube_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H).
  - exact (gl_glue_on _ _ _ _ _ _ _ _ _ _ _ (decide_call_point _ _ _ Hc) (gp_base _ _ _ _ _ _ _ _ _ _ _ _ _ H)).
  - exact (gp_base_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H).
  - refine (conj M1 (conj M2 (conj M3 (conj _ (conj _ (conj _ _)))))).
    + intros s x; exact (cteq_glue_on _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS s) (decide_call_at _ _ s x Hc) (decide_call_at _ _ s x Hc) (M4 s x)).
    + exact (proj1 (cper_glue_on _ _ _ _ _ _ _ _ G (decide_call_point _ _ _ Hc)) M5).
    + intros s x Hs; exact (proj1 (cper_glue_on _ _ _ _ _ _ _ _ (GS s) (decide_call_at _ _ s x Hc)) (M6 s x Hs)).
    + intros s Hs; exact (proj1 (cper_glue_on _ _ _ _ _ _ _ _ (GS s) (decide_call_at _ _ s _ Hc)) (M7 s Hs)).
  - pose proof (proj1 (cper_glue_on _ _ _ _ _ _ _ _ G Hr') (gp_com _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as P.
    exact (cper_r_ccof _ _ _ _ _ _ G Rc Hcof (cper_l_ccof _ _ _ _ _ _ G Rc Hcof P)).
  - intros Hs; pose proof (proj1 (cper_glue_on _ _ _ _ _ _ _ _ G Hr') (gp_com_tube _ _ _ _ _ _ _ _ _ _ _ _ _ H Hs)) as P.
    exact (cper_l_ccof _ _ _ _ _ _ G Rc Hcof P).
  - intros E; pose proof (proj1 (cper_glue_on _ _ _ _ _ _ _ _ G Hr') (gp_com_base _ _ _ _ _ _ _ _ _ _ _ _ _ H E)) as P.
    exact (cper_l_ccof _ _ _ _ _ _ G Rc Hcof P).
  - intros tau xi Del Hx HD.
    destruct (gp_rel _ _ _ _ _ _ _ _ _ _ _ _ _ H tau xi Del Hx HD) as (k & C).
    exists k.
    refine (cteq_glue_on_r _ _ _ _ _ _ _ _ _ _ (cereg_cenv_ctx Del (fun i => i))
      (cereg_ren xi _ (cereg_shift tau _ (GS dshift))) _ C).
    rewrite <- (decide_call_at c0 delta (dcomp tau dshift) (tau 0) Hc); f_equal; apply csubst_ext.
    intros [| i]; [reflexivity |]; unfold dcomp, dup; cbn [dscons].
    rewrite !dsubst_comp; apply dsubst_ext; intros j; reflexivity.
Qed.

(** * The case *)

(** A composition glued at [T], read at the Glue line, whose composition evaluates as
    [T]'s. *)
Theorem gkan_glue_on : gkan l T0 rho delta -> gkan l (TGlue c0 T0 f0 B0) rho delta.
Proof.
  intros K Delta A' r r' a t b T B H.
  pose proof (decide_call_point _ _ (dsubst delta r') Hc) as Hr'.
  pose proof (gcom_prem_glue_on _ _ _ _ _ _ _ _ _ H) as H0.
  destruct (K _ _ _ _ _ _ _ _ _ H0) as (P & E & D & He).
  exists P, E; split; [exact (glu_glue_on _ _ _ _ _ _ _ _ _ _ Hr' D) |].
  refine (gl_one_along _ _ _ _ _ _ _ _ _ _ _ _ G (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G)
    (ccof_sym _ _ (ccof_com_glue_on c0 T0 f0 B0 r r' a T B rho delta G Hc))
    (gp_com _ _ _ _ _ _ _ _ _ _ _ _ _ H0)) D (ex_intro _ P (ex_intro _ E (conj D He)))).
Qed.

End On.

(** * Examples *)

(** A composition at a line of booleans on its cofibration, whose [T] is the booleans. *)
Example gkan_glue_on_bool l c0 f0 B0 rho delta : cereg rho -> decide [] (csubst delta (call c0)) = true ->
  gkan l (TGlue c0 TBool f0 B0) rho delta.
Proof. intros G Hc; apply gkan_glue_on; [exact G | exact Hc | apply gkan_bool, G]. Qed.
