(** Judgments of C4 at an instance by a unifier: under cofibrations
    that entail [x = θ(x)] for every dimension variable [x], a judgment
    made without hypotheses in the context's image under [θ] holds in
    the context itself, and an equality made under hypotheses that
    those cofibrations entail likewise ([ty_eq_unifier_le]).

    Source: Written here, following C3's CtxConv.v (CartesianCircle),
    and through it C1c's CtxConv.v (CartesianPiSigma), whose
    statements and proofs hold unchanged over C4's judgments; and
    through it Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory, MSCS 31,
    2021, published version, §2.5 (equality reflection for dimensions,
    pp. 440–441), from which DimConv.v derives that a type equals its
    image under [θ]. The proof substitutes each variable for itself,
    typed through that equality (Substitution.v).
    The proofs are LibCubical.UnifierInst's, taken at this row's
    judgments.

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianUniverses Require Export DimConv Substitution CofStability.
From Loquat.LibCubical Require UnifierInst.
Import ListNotations.

(** * Contexts *)

Lemma in_ctx_wf phi Gamma n A : wf_ctx phi Gamma -> in_ctx Gamma n A -> wf_ty phi Gamma A.
Proof.
  intros HG Hn; induction Hn as [Gamma A | Gamma A B n Hn IH];
    inversion HG; subst; apply wf_ty_weaken; auto.
Qed.

(** * Judgments

    They are LibCubical.UnifierInst's, taken at C1a's and this row's
    operations, judgments and rules: [gen x] applies the library's [x]
    to them. *)

Local Notation gen x := (x dim cof cof_le entails_unifier ty tm var ty_subst
  tm_subst ty_dsubst in_ctx wf_ctx wf_ty has_ty ty_eq tm_eq subst_ok
  cof_le_nil (fun _ _ _ _ => eq_refl) ty_subst_id tm_subst_id
  in_ctx_dsubst_inv in_ctx_wf T_var T_conv ty_eq_dsubst_conv
  (proj1 (proj2 (proj2 judg_cof_le)))
  (proj1 (proj2 (proj2 (proj2 judg_cof_le))))
  (proj2 (proj2 (proj2 (proj2 judg_cof_le))))
  (proj1 (proj2 (proj2 judg_subst)))
  (proj1 (proj2 (proj2 (proj2 judg_subst))))
  (proj2 (proj2 (proj2 (proj2 judg_subst))))).

(** Each variable of [Γ], at the image of its type under [θ]. *)
Definition subst_ok_unifier := gen UnifierInst.subst_ok_unifier.

Theorem has_ty_unifier psi theta Gamma t A :
  entails_unifier psi theta -> wf_ctx psi Gamma ->
  has_ty [] (dctx theta Gamma) t A -> has_ty psi Gamma t A.
Proof. apply (gen UnifierInst.has_ty_unifier). Qed.

Theorem ty_eq_unifier psi theta Gamma A B :
  entails_unifier psi theta -> wf_ctx psi Gamma ->
  ty_eq [] (dctx theta Gamma) A B -> ty_eq psi Gamma A B.
Proof. apply (gen UnifierInst.ty_eq_unifier). Qed.

Theorem tm_eq_unifier psi theta Gamma t u A :
  entails_unifier psi theta -> wf_ctx psi Gamma ->
  tm_eq [] (dctx theta Gamma) t u A -> tm_eq psi Gamma t u A.
Proof. apply (gen UnifierInst.tm_eq_unifier). Qed.

Theorem ty_eq_unifier_le psi chi theta Gamma A B :
  entails_unifier psi theta -> wf_ctx psi Gamma -> cof_le psi chi ->
  ty_eq chi (dctx theta Gamma) A B -> ty_eq psi Gamma A B.
Proof. apply (gen UnifierInst.ty_eq_unifier_le). Qed.

Theorem tm_eq_unifier_le psi chi theta Gamma t u A :
  entails_unifier psi theta -> wf_ctx psi Gamma -> cof_le psi chi ->
  tm_eq chi (dctx theta Gamma) t u A -> tm_eq psi Gamma t u A.
Proof. apply (gen UnifierInst.tm_eq_unifier_le). Qed.
