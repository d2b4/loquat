(** Reflection and reification for C5's gluing family (Gluing.v), by
    induction on a derivation: each clause's case is the lemma at its
    type former, given the laws at its parts (GluingReflectBase.v,
    GluingReflectSum.v, GluingReflectId.v). There is no induction on the
    level, since the universes' clause reads a code's decoding only as
    its clause states it. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingReflect.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Export GluingReflectGlue GluingReflectPi GluingReflectSigma
  GluingReflectId.
From Loquat.CartesianTarget Require Import NbeRegularRead.

(** * The induction *)

Theorem glu_grr l A rho delta P E : glu l A rho delta P E -> cereg rho -> grr A rho delta P E.
Proof.
  unfold glu; intros D; induction D; intros Gr.
  - exact (grr_same _ _ _ _ _ _ _ H H0 (grr_bool rho delta)).
  - exact (grr_same _ _ _ _ _ _ _ H H0 (grr_s1 rho delta)).
  - exact (grr_same _ _ _ _ _ _ _ H H0 (grr_nat rho delta)).
  - exact (grr_same _ _ _ _ _ _ _ H H0 (grr_empty rho delta)).
  - exact (grr_same _ _ _ _ _ _ _ H H0 (grr_unit rho delta)).
  - exact (grr_same _ _ _ _ _ _ _ H0 H1 (grr_univ _ j rho delta)).
  - assert (Gx := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr)).
    exact (grr_same _ _ _ _ _ _ _ H3 H4 (grr_pi l _ _ _ _ _ _ _ _ Gr H H1 (fun xi s => H0 xi s (Gx xi s))
      (fun xi s x Hx => H2 xi s x Hx (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ Hx)) (Gx xi s))))).
  - assert (Gx := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr)).
    exact (grr_same _ _ _ _ _ _ _ H3 H4 (grr_sigma l _ _ _ _ _ _ _ _ Gr H H1 (fun xi s => H0 xi s (Gx xi s))
      (fun xi s x Hx => H2 xi s x Hx (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ Hx)) (Gx xi s))))).
  - exact (grr_same _ _ _ _ _ _ _ H1 H2 (grr_path l _ _ _ _ _ _ _ Gr H (fun s r => H0 s r (cereg_shift s _ Gr)))).
  - assert (Gx := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr)).
    exact (grr_same _ _ _ _ _ _ _ H3 H4 (grr_sum l _ _ _ _ _ _ _ _ Gr H H1 (fun xi s => H0 xi s (Gx xi s))
      (fun xi s => H2 xi s (Gx xi s)))).
  - assert (Gx := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr)).
    exact (grr_same _ _ _ _ _ _ _ H3 H4 (grr_id l _ _ _ _ _ _ _ _ _ Gr H H1 (fun xi s => H0 xi s (Gx xi s))
      (fun xi s => H2 xi s (Gx xi s)))).
  - assert (Gs := fun s => cereg_shift s _ Gr).
    exact (grr_same _ _ _ _ _ _ _ H6 H7 (grr_glue l _ _ _ _ _ _ _ _ _ _ _ _ Gr H H0 H2 H4
      (fun s => H1 s (Gs s)) (fun s Hs => H3 s Hs (Gs s)))).
  - exact (grr_glue_on _ _ _ _ _ _ _ _ Gr H (IHD Gr)).
  - exact (grr_el _ _ _ _ _ _ _ Gr H (IHD (cereg_code _ _ (creg_eval _ _ _ Gr)))).
  - exact (grr_same _ _ _ _ _ _ _ H0 H1 (grr_ne _ _ _ _ Gr H)).
Qed.

(** Reflection: a term related to a neutral is glued, at a type a derivation
    glues, to a computation in the model cofinal with the reflection. *)
Corollary glu_reflect l A rho delta P E Gamma T u e c : glu l A rho delta P E -> cereg rho ->
  P Gamma T -> ne_of Gamma u e T -> cper A rho delta c c ->
  rcof (fun m => c m dvar) (fun m => reflect m A (cat rho m) delta e) -> E Gamma T u c.
Proof. intros D Gr; exact (proj1 (glu_grr _ _ _ _ _ _ D Gr) _ _ _ _ _). Qed.

(** Reification: a term glued at every stage, and related to its computation in
    the completeness model, is related to the readback of its computation. *)
Corollary gl_reify l A rho delta Gamma T u c t : cereg rho -> gl l A rho delta Gamma T u c ->
  gtie Gamma T u c -> cper A rho delta c c -> crb A rho delta c t -> nf_of Gamma T u t.
Proof.
  intros Gr Gc Hy Hc Hd; destruct (Gc dvar) as (P & E & D & _).
  pose proof (glu_ext _ _ _ _ _ _ _ _ (cereg_shift dvar _ Gr) Gr (ceenv_shift_dvar _ Gr) (dcomp_id_l _) D) as D0.
  exact (proj2 (glu_grr _ _ _ _ _ _ D0 Gr) l _ _ _ _ _
    (gl_self _ _ _ _ _ _ _ _ _ _ _ Gr (proj1 (cper_reg _ _ _ _ _ Hc)) D0 Gc) Gc Hy Hc Hd).
Qed.

(** * Examples *)

(** A neutral of [nat] is glued as a normal form, by the clause at [nat]. *)
Example glu_reflect_nat rho delta Gamma T u e c : cereg rho -> tyof TNat rho delta Gamma T ->
  ne_of Gamma u e T -> cper TNat rho delta c c ->
  rcof (fun m => c m dvar) (fun m => reflect m TNat (cat rho m) delta e) -> gnf Gamma TNat u c.
Proof.
  intros Hp He Hc Hq Gr.
  exact (proj2 (glu_reflect 0 TNat rho delta _ _ Gamma T u e c
    (glu_nat _ _ _ _ _ _ (gty_same_refl _) (gtm_same_refl _)) Hp He Hc Hq Gr)).
Qed.
