(** Reflection and gluing in C3's completeness model at a Glue type,
    from the same at its [T] and its base (NbeGlue.v states them at one
    type; NbeGlueGlue.v has readback and definedness there). Where the
    cofibration holds, both are the laws at [T]. Off it, the part at
    [T], at the later stages where the cofibration holds, is the law at
    [T] there; the [unglue]s relate by the law at the base, since at
    each stage they read the neutral [unglue] (NbeNeUnglue.v), or are
    related there, by the equivalence's function where the cofibration
    holds and by the relation at the Glue type elsewhere.

    Source: Written here, following C2's NbeGlueGlueRefl.v
    (CartesianGlue), with the circle among the readings and types. C2's
    file is written here, for C2, after C1c's NbeGlueSigma.v
    (CartesianPiSigma), whose laws at [Σ] go through the projections as
    these go through [unglue] and the part at [T]; and after Sterling and
    Angiuli, Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Fig. 7 (p. 9), whose reflection at a Glue type reflects
    the neutral at its part under the cofibration and its [unglue] at the
    base.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeNeUnglue, CartesianInterval.Stages,
    CartesianInterval.Decision, CartesianInterval.FacesCanon,
    CartesianInterval.InstanceLaws, CartesianInterval.StageDecisions,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stages Decision FacesCanon InstanceLaws StageDecisions.
From Loquat.CartesianCircle Require Export NbeNeUnglue.
Import ListNotations.

(** * Reflection at a Glue type *)

Lemma crefl_glue a T f B : crefl_at T -> crefl_at B -> crefl_at (TGlue a T f B).
Proof.
  intros RT RB rho delta c c' Gr Te Rc Rc' H.
  assert (Gs : forall sigma, cereg (cenv_shift sigma rho)) by (intros; apply cereg_shift, Gr).
  destruct (decide [] (csubst delta a)) eqn:E.
  - (* The cofibration holds: reflection at [T]. *)
    simpl; rewrite E; split; [exact Rc | split; [exact Rc' |]].
    apply RT; [exact Gr | exact (cteq_refl _ _ _ _ _ _ (cteq_glue_on _ _ _ _ _ _ _ _ _ E Te))
              | exact Rc | exact Rc' |].
    intros sigma; pose proof (decide_dcomp _ sigma _ E) as Es.
    destruct (H sigma) as [(e & Ne & Nc & N & N') | P].
    + left; exists e; split; [exact Ne | split; [exact Nc | split; eapply cneu_glue_on; eassumption]].
    + right; simpl in P; rewrite Es in P; exact (proj2 (proj2 P)).
  - pose proof (proj1 (cteq_glue_off _ _ _ _ _ _ _ _ _ _ _ _ E E) Te)
      as (_ & TB & _ & Ts & _ & F & _).
    (* The part at [T], at the later stages where the cofibration
       holds. *)
    assert (Pt : ctper a T rho delta c c').
    { intros s Es.
      apply RT; [apply Gs | exact (Ts s Es) | apply creg_shift, Rc | apply creg_shift, Rc' |].
      intros tau; pose proof (decide_comp_on _ _ _ _ (decide_dcomp a tau _ Es)) as Et.
      destruct (H (dcomp tau s)) as [(e & Ne & Nc & N & N') | P].
      - left; exists e; split; [exact Ne |]; split; [exact Nc |].
        split; apply cneu_shift_comp; try exact Gr; eapply cneu_glue_on; eassumption.
      - right; simpl in P; rewrite Et in P.
        refine (cper_shift_comp _ _ _ _ _ _ _ _ _ Gr _ _ _ _ (proj2 (proj2 P)));
          first [apply comp_eq_sym, comp_eq_shift_comp; assumption
                | apply creg_shift, creg_shift; assumption]. }
    apply (proj2 (cper_glue_off _ _ _ _ _ _ _ _ E)).
    split; [exact Rc | split; [exact Rc' | split; [| exact Pt]]].
    pose proof (creg_eval f rho delta Gr) as Rf.
    apply RB; [exact Gr | exact TB | apply creg_unglue; assumption
              | apply creg_unglue; assumption |].
    intros sigma; destruct (decide [] (csubst (dcomp sigma delta) a)) eqn:Es.
    + right; exact (cper_cung_shift_on _ _ _ _ _ _ _ _ _ Gr Rc Rc' Es (F sigma Es) (Pt sigma Es)).
    + destruct (H sigma) as [(e & Ne & _ & N & N') | P].
      * left; exists (unglue (ccanon (csubst (dcomp sigma delta) a)) abort e).
        split; [intros [He | He]; discriminate |]; split; [intros [He | (? & He)]; discriminate |].
        split; [exact (cneu_unglue _ _ _ _ _ _ _ _ _ _ _ Es N
                         (rcof_cunglue_off _ _ _ _ _ _ (proj1 Rc) Es))
               | exact (cneu_unglue _ _ _ _ _ _ _ _ _ _ _ Es N'
                         (rcof_cunglue_off _ _ _ _ _ _ (proj1 Rc') Es))].
      * right; destruct (proj1 (cper_glue_off _ _ _ _ _ _ _ _ Es) P) as (_ & _ & PB & _).
        refine (cper_ext _ _ _ _ _ _ _ _ _ (Gs sigma) (Gs sigma) (ceenv_refl _) (seq_refl _)
          (comp_eq_sym _ _ (comp_eq_unglue_shift _ _ _ _ _ _ Gr Rc))
          (comp_eq_sym _ _ (comp_eq_unglue_shift _ _ _ _ _ _ Gr Rc')) _ _ PB);
          apply creg_shift, creg_unglue; assumption.
Qed.

(** * Gluing at a Glue type *)

Lemma cglue_glue a T f B : cglue_at T -> cglue_at B -> cglue_at (TGlue a T f B).
Proof.
  intros GT GB rho delta c d Gr Te Rc Hd H.
  assert (Gs : forall sigma, cereg (cenv_shift sigma rho)) by (intros; apply cereg_shift, Gr).
  destruct (cper_reg _ _ _ _ _ Hd) as (Rd & _).
  destruct (decide [] (csubst delta a)) eqn:E.
  - (* The cofibration holds: gluing at [T]. *)
    simpl in Hd |- *; rewrite E in Hd |- *; split; [exact Rc | split; [exact Rd |]].
    apply GT; [exact Gr | exact (cteq_refl _ _ _ _ _ _ (cteq_glue_on _ _ _ _ _ _ _ _ _ E Te))
              | exact Rc | exact (proj2 (proj2 Hd)) |].
    intros sigma; pose proof (decide_dcomp _ sigma _ E) as Es.
    destruct (H sigma) as (x & Px & Ax); exists x; split.
    + simpl in Px; rewrite Es in Px; exact (proj2 (proj2 Px)).
    + exact (cagree_glue_on _ _ _ _ _ _ _ _ _ Es Ax).
  - pose proof (proj1 (cteq_glue_off _ _ _ _ _ _ _ _ _ _ _ _ E E) Te)
      as (_ & TB & _ & Ts & _ & F & _).
    destruct (proj1 (cper_glue_off _ _ _ _ _ _ _ _ E) Hd) as (_ & _ & HdB & HdT).
    (* The part at [T], at the later stages where the cofibration
       holds. *)
    assert (Pt : ctper a T rho delta c d).
    { intros s Es.
      apply GT; [apply Gs | exact (Ts s Es) | apply creg_shift, Rc | exact (HdT s Es) |].
      intros tau; pose proof (decide_comp_on _ _ _ _ (decide_dcomp a tau _ Es)) as Et.
      destruct (H (dcomp tau s)) as (x & Px & Ax); destruct (cper_reg _ _ _ _ _ Px) as (Rx & _).
      exists x; split.
      - simpl in Px; rewrite Et in Px.
        refine (cper_shift_comp _ _ _ _ _ _ _ _ _ Gr (comp_eq_refl _) _ Rx _ (proj2 (proj2 Px)));
          [apply comp_eq_sym, comp_eq_shift_comp, Rd | apply creg_shift, creg_shift, Rd].
      - exact (cagree_shift_comp _ _ _ _ _ _ _ Gr (cagree_glue_on _ _ _ _ _ _ _ _ _ Et Ax)). }
    apply (proj2 (cper_glue_off _ _ _ _ _ _ _ _ E)).
    split; [exact Rc | split; [exact Rd | split; [| exact Pt]]].
    pose proof (creg_eval f rho delta Gr) as Rf.
    apply GB; [exact Gr | exact TB | apply creg_unglue; assumption | exact HdB |].
    intros sigma; destruct (decide [] (csubst (dcomp sigma delta) a)) eqn:Es.
    + (* Where the cofibration holds, the [unglue] itself. *)
      exists (comp_shift sigma (cung a f rho delta c)); split.
      * exact (cper_cung_shift_on _ _ _ _ _ _ _ _ _ Gr Rc Rd Es (F sigma Es) (Pt sigma Es)).
      * left; apply rcof_shift_id, creg_unglue; assumption.
    + destruct (H sigma) as (x & Px & Ax).
      destruct (proj1 (cper_glue_off _ _ _ _ _ _ _ _ Es) Px) as (Rx & _ & PB & _).
      assert (Es' : decide [] (csubst (dcomp dvar (dcomp sigma delta)) a) = false)
        by (rewrite (csubst_seq _ _ a (dcomp_id_l _)); exact Es).
      exists (cung a f (cenv_shift sigma rho) (dcomp sigma delta) x); split.
      * refine (cper_ext _ _ _ _ _ _ _ _ _ (Gs sigma) (Gs sigma) (ceenv_refl _) (seq_refl _)
          (comp_eq_refl _) (comp_eq_sym _ _ (comp_eq_unglue_shift _ _ _ _ _ _ Gr Rd)) _ _ PB);
          [apply creg_unglue; [apply creg_eval, Gs | exact Rx]
          | apply creg_shift, creg_unglue; assumption].
      * destruct Ax as [Ax | (e & N & Nx)].
        -- left; refine (rcof_trans _ _ _ (rcof_cunglue_off _ _ _ _ _ _ (proj1 Rc) Es) _).
           refine (rcof_trans _ _ _ (rcof_unglue _ _ Ax) _).
           exact (rcof_sym _ _ (rcof_cunglue_off _ _ _ _ _ _ (proj1 Rx) Es')).
        -- right; exists (unglue (ccanon (csubst (dcomp sigma delta) a)) abort e); split.
           ++ exact (cneu_unglue _ _ _ _ _ _ _ _ _ _ _ Es N
                       (rcof_cunglue_off _ _ _ _ _ _ (proj1 Rc) Es)).
           ++ exact (cneu_unglue _ _ _ _ _ _ _ _ _ _ _ Es Nx
                       (rcof_cunglue_off _ _ _ _ _ _ (proj1 Rx) Es')).
Qed.
