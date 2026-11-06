(** Reflection and reification for C4's gluing family (Gluing.v), by induction
    on a derivation: each clause's case is the lemma at its type former, given
    the laws at its parts (GluingReflectBase.v). There is no induction on the
    level, since the universes' clause reads a code's decoding only as its
    clause states it. Part (n4c5) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingReflection.v (CartesianCircle),
    whose [glued_reflect_reify] proves the two together by induction on a
    shape. Departure: the induction is on the family's derivation, which
    holds its relations as indices.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingReflectGlue,
    CartesianUniverses.GluingReflectPi, CartesianUniverses.GluingReflectSigma,
    CartesianUniverses.NbeAgree, CartesianUniverses.NbeSubstWk.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export GluingReflectGlue GluingReflectPi GluingReflectSigma.
From Loquat.CartesianUniverses Require Import NbeAgree NbeSubstWk.

(** * The induction *)

Theorem glu_grr l A rho delta P E : glu l A rho delta P E -> cereg rho -> grr A rho delta P E.
Proof.
  unfold glu; intros D; induction D; intros Gr.
  - exact (grr_same _ _ _ _ _ _ _ H H0 (grr_bool rho delta)).
  - exact (grr_same _ _ _ _ _ _ _ H H0 (grr_s1 rho delta)).
  - exact (grr_same _ _ _ _ _ _ _ H0 H1 (grr_univ _ j rho delta)).
  - assert (Gx := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr)).
    exact (grr_same _ _ _ _ _ _ _ H3 H4 (grr_pi l _ _ _ _ _ _ _ _ Gr H H1 (fun xi s => H0 xi s (Gx xi s))
      (fun xi s x Hx => H2 xi s x Hx (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ Hx)) (Gx xi s))))).
  - assert (Gx := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr)).
    exact (grr_same _ _ _ _ _ _ _ H3 H4 (grr_sigma l _ _ _ _ _ _ _ _ Gr H H1 (fun xi s => H0 xi s (Gx xi s))
      (fun xi s x Hx => H2 xi s x Hx (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ Hx)) (Gx xi s))))).
  - exact (grr_same _ _ _ _ _ _ _ H1 H2 (grr_path l _ _ _ _ _ _ _ Gr H (fun s r => H0 s r (cereg_shift s _ Gr)))).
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

(** A neutral of [bool] is glued as a normal form, by the clause at [bool]. *)
Example glu_reflect_bool rho delta Gamma T u e c : cereg rho -> tyof TBool rho delta Gamma T ->
  ne_of Gamma u e T -> cper TBool rho delta c c ->
  rcof (fun m => c m dvar) (fun m => reflect m TBool (cat rho m) delta e) -> gnf Gamma TBool u c.
Proof.
  intros Gr Hp He Hc Hq.
  exact (proj2 (glu_reflect 0 TBool rho delta _ _ Gamma T u e c
    (glu_bool _ _ _ _ _ _ (gty_same_refl _) (gtm_same_refl _)) Gr Hp He Hc Hq)).
Qed.
