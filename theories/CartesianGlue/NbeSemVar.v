(** The semantic rule of variables in C2's completeness model: a
    variable of a valid context is semantically typed at its weakened
    type, which the related substitutions of NbeSubst.v substitute as
    they substitute the type in the context.

    Source: Written here, following C1c's NbeSemVar.v
    (CartesianPiSigma), unchanged but for its imports, since C2's
    completeness model keeps C1c's laws, with Glue cases, under the
    names its proofs use. C1c's file follows Abel, Normalization by
    Evaluation: Dependent Types and Impredicativity, habilitation
    thesis, LMU München, §4.4 (p. 46), whose semantic judgments justify
    the typing rules of its Fig. 4.2; here, the rule of variables. A
    weakened type substituted is the type substituted by the tail of the
    substitution (SubstLaws.v).

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.NbeSemForm, CartesianGlue.SubstLaws.

    License: MIT. *)

From Loquat.CartesianGlue Require Export NbeSemForm.
From Loquat.CartesianGlue Require Import SubstLaws.

(** * Variables *)

(** The variable [n] of [Γ], under related substitutions, is related
    at its type, and the type is equal to itself under them. *)
Lemma csub_per_var Gamma n A delta : in_ctx Gamma n A ->
  forall tau rho tau' rho', csub_per Gamma delta tau rho tau' rho' ->
    cper (ty_subst tau A) rho delta (ceval (tau n) rho delta) (ceval (tau' n) rho' delta).
Proof.
  induction 1 as [Gamma A | Gamma A B n _ IH]; intros tau rho tau' rho' (H & HA);
    rewrite ty_subst_ren.
  - exact HA.
  - exact (IH _ _ _ _ H).
Qed.

Lemma csctx_var Gamma n A delta : in_ctx Gamma n A -> csctx Gamma delta ->
  forall tau rho tau' rho', cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
    cteq (ty_subst tau A) rho delta (ty_subst tau' A) rho' delta.
Proof.
  induction 1 as [Gamma A | Gamma A B n _ IH]; intros (HG & HA) tau rho tau' rho' G G' (H & _);
    rewrite !ty_subst_ren.
  - exact (HA _ _ _ _ G G' H).
  - exact (IH HG _ _ _ _ G G' H).
Qed.

Theorem csem_var phi Gamma n A : csem_ctx phi Gamma -> in_ctx Gamma n A ->
  csem_has_ty phi Gamma (var n) A.
Proof.
  intros HG Hn.
  split; [split; [exact HG |] |]; intros delta tau rho tau' rho' Hs G G' H;
    [exact (csctx_var _ _ _ _ Hn (HG _ Hs) _ _ _ _ G G' H) |].
  exact (csub_per_var _ _ _ _ Hn _ _ _ _ H).
Qed.

(** * Examples *)

(** The variable of a boolean context is a boolean. *)
Example csem_var_bool : csem_has_ty nil (TBool :: nil) (var 0) TBool.
Proof.
  apply (csem_var _ _ _ _ (csem_ctx_cons _ _ _ (csem_ctx_nil _) (csem_bool _ _ (csem_ctx_nil _)))
    (in_here nil TBool)).
Qed.
