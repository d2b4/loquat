(** The outputs of C4-SNe's normalization function are normal: the
    normal form of a well-typed term is a normal form, and the normal
    type of a well-formed type a normal type, in the sense of
    NormalForms.v. With Soundness.v and Completeness.v, every term and
    type is equal to a normal form, which equal ones share.

    Source: Written here, following CartesianPaths_SNe.Normalization
    (C1b-SNe), whose [normalization] and [normalization_ty] give a
    normal form equal to a term and to a type, and Sterling and
    Angiuli, Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Theorem 41 (the normalization function, p. 12),
    whose function sends a type to a normal type and a term to a normal
    form; the corollaries with Soundness.v and Completeness.v are its
    Theorem 42 (correctness of normalization, p. 12).
    Departure: normality comes from the model of Model.v, whose
    well-typed readings are normal, through ReadbackNormal.v, rather
    than from computability predicates.

    System: CartesianUniverses_SNe. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianUniverses_SNe Require Export Soundness.

Theorem norm_nf Gamma t A : has_ty Gamma t A -> nf (norm Gamma A t).
Proof.
  intros H; pose proof (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ H) as HG.
  pose proof (env_good _ HG (fun n => n)) as Hg; unfold norm.
  apply readback_nf; auto using evalty_rren, eval_rren, env_rren.
  - exact (wf_ty_wf _ _ _ _ (has_ty_wf _ _ _ H) Hg).
  - exact (has_ty_typed _ _ _ _ _ H Hg).
Qed.

Theorem normty_nf Gamma A : wf_ty Gamma A -> nfty (normty Gamma A).
Proof.
  intros H; pose proof (proj1 (proj2 judg_wf_ctx) _ _ H) as HG.
  pose proof (env_good _ HG (fun n => n)) as Hg; unfold normty.
  apply readback_ty_nfty; auto using evalty_rren, env_rren.
  exact (wf_ty_wf _ _ _ _ H Hg).
Qed.

(** Normalization, as C1b-SNe states it: every well-typed term is equal
    to a normal form, and every well-formed type to a normal type. *)
Corollary normalization Gamma t A : has_ty Gamma t A -> exists v, nf v /\ tm_eq Gamma t v A.
Proof. intros H; exists (norm Gamma A t); split; [apply norm_nf, H | apply norm_sound, H]. Qed.

Corollary normalization_ty Gamma A : wf_ty Gamma A -> exists B, nfty B /\ ty_eq Gamma A B.
Proof. intros H; exists (normty Gamma A); split; [apply normty_nf, H | apply normty_sound, H]. Qed.
