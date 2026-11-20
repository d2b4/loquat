(** Corollary 10's partial elements extended, in C5 (part (u3c) of
    docs/plans/d4-d5-cons.md): the type [glue_sig l b] of pairs of a
    code [X] of the universe at [l] and an equivalence from [El X] to
    [El b], and the extension [glue_ext c t f b] of its partial element
    [(t, f)] on a cofibration [c] to the total element of the Glue code
    [cglue c t f b] and UaUnglueEquivExt.v's [unglue_equiv_ext]
    ([glue_ext_typed]), equal to [(t, f)] where [c] holds
    ([glue_ext_face]).

    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1, the proof of Corollary 10 (p. 16): a
    partial element [φ ⊢ (T, f)] of [(X : U) × Equiv X A] extends to
    [unglue]'s equivalence from the Glue type, which by footnote 11
    (p. 32) extends [f] itself, so that no proof that [isEquiv] is a
    proposition is needed. Difference: [A] is the decoding of a code
    [b] at a level [l].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping UaUnglueEquivExt.
From Loquat.CartesianTarget Require RowWeakGlueTyping Typing Presupposition ComGlueLaws IdentityEquivTyping.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** ** The type and its partial elements' extension *)

(** The type [Σ (X : U l), Equiv (El X) (El b)]. *)
Definition glue_sig (l : nat) (b : tm) : ty :=
  TSigma (TU l) (equiv (TEl (var 0)) (TEl (tm_ren S b))).

Lemma glue_sig_wf phi Gamma l b : has_ty phi Gamma b (TU l) -> wf_ty phi Gamma (glue_sig l b).
Proof.
  intros Hb; pose proof (Presupposition.has_ty_wf_ctx _ _ _ _ Hb) as HC.
  assert (HC1 : wf_ctx phi (TU l :: Gamma)) by (apply Typing.C_cons; [exact HC | apply Typing.W_U, HC]).
  apply Typing.W_sigma; [apply Typing.W_U, HC |].
  apply IdentityEquivTyping.equiv_wf; apply (Typing.W_El _ _ l).
  - apply Typing.T_var; [exact HC1 | constructor].
  - exact (has_ty_weaken _ _ _ _ _ Hb HC1).
Qed.

Lemma glue_sig_subst1 b t : ty_subst1 t (equiv (TEl (var 0)) (TEl (tm_ren S b))) = equiv (TEl t) (TEl b).
Proof.
  transitivity (equiv (ty_subst1 t (TEl (var 0))) (ty_subst1 t (ty_ren S (TEl b)))).
  - unfold ty_subst1; apply ComGlueLaws.ty_subst_equiv.
  - rewrite ty_subst1_shift; reflexivity.
Qed.

(** The total element extending a partial element [(t, f)] of [glue_sig l b] on [c]. *)
Definition glue_ext (c : cof) (t f b : tm) : tm :=
  pair (cglue c t f b) (unglue_equiv_ext c (TEl t) f (TEl b)).

(** Its Glue type: the code's decoding. *)
Lemma glue_ext_parts phi Gamma l c t f b :
  has_ty phi Gamma b (TU l) -> has_ty (c :: phi) Gamma t (TU l) ->
  has_ty (c :: phi) Gamma f (equiv (TEl t) (TEl b)) ->
  has_ty phi Gamma (cglue c t f b) (TU l) /\
  wf_ty phi Gamma (TGlue c (TEl t) f (TEl b)) /\
  ty_eq phi Gamma (TEl (cglue c t f b)) (TGlue c (TEl t) f (TEl b)).
Proof.
  intros Hb Ht Hf; pose proof (Typing.T_cglue _ _ _ _ _ _ _ Hb Ht Hf) as Hg.
  pose proof (Typing.TE_El_glue _ _ _ _ _ _ _ Hg) as E.
  split; [exact Hg | split; [| exact E]].
  apply Typing.W_glue; [apply (Typing.W_El _ _ l), Hb | apply (Typing.W_El _ _ l), Ht | exact Hf].
Qed.

Lemma glue_ext_typed phi Gamma l c t f b :
  has_ty phi Gamma b (TU l) -> has_ty (c :: phi) Gamma t (TU l) ->
  has_ty (c :: phi) Gamma f (equiv (TEl t) (TEl b)) ->
  has_ty phi Gamma (glue_ext c t f b) (glue_sig l b).
Proof.
  intros Hb Ht Hf; destruct (glue_ext_parts _ _ _ _ _ _ _ Hb Ht Hf) as (Hg & HG & E).
  pose proof (glue_sig_wf _ _ _ _ Hb) as HS; unfold glue_sig in HS |- *.
  destruct (wf_sigma_inv _ _ _ _ HS) as [HU HP].
  apply Typing.T_pair; [exact HU | exact HP | exact Hg |]; rewrite glue_sig_subst1.
  apply (Typing.T_conv _ _ _ _ _ (unglue_equiv_ext_typed _ _ _ _ _ _ HG)).
  apply equiv_eq; [exact HG | apply (Typing.W_El _ _ l), Hb | apply Typing.TE_sym, E |
    apply Typing.TE_refl, (Typing.W_El _ _ l), Hb].
Qed.

(** Where [c] holds, the extension is the partial element. *)
Lemma glue_ext_face phi Gamma l c t f b :
  has_ty phi Gamma b (TU l) -> has_ty (c :: phi) Gamma t (TU l) ->
  has_ty (c :: phi) Gamma f (equiv (TEl t) (TEl b)) -> entails phi c ->
  tm_eq phi Gamma (glue_ext c t f b) (pair t f) (glue_sig l b).
Proof.
  intros Hb Ht Hf Hc; destruct (glue_ext_parts _ _ _ _ _ _ _ Hb Ht Hf) as (Hg & HG & E).
  pose proof (glue_sig_wf _ _ _ _ Hb) as HS; unfold glue_sig in HS |- *.
  destruct (wf_sigma_inv _ _ _ _ HS) as [HU HP].
  pose proof (Typing.E_cglue_face _ _ _ _ _ _ _ Hb Ht Hf Hc) as Ec.
  apply Typing.E_pair; [exact HU | exact HP | exact Ec |]; rewrite glue_sig_subst1.
  pose proof (unglue_equiv_ext_face _ _ _ _ _ _ HG Hc) as Ee.
  apply (Typing.E_conv _ _ _ _ _ _ Ee).
  pose proof (has_ty_cof_cut _ _ _ _ _ Hc Ht) as Ht'.
  apply equiv_eq; [apply (Typing.W_El _ _ l), Ht' | apply (Typing.W_El _ _ l), Hb |
    apply Typing.TE_sym, (Typing.TE_El _ _ l), Ec | apply Typing.TE_refl, (Typing.W_El _ _ l), Hb].
Qed.

Lemma glue_sig_dshift l b : ty_dshift (glue_sig l b) = glue_sig l (tm_dshift b).
Proof.
  unfold glue_sig.
  transitivity (Syntax.TSigma (Syntax.TU l) (Syntax.ty_dsubst Syntax.dshift
    (Equivalences.equiv (Syntax.TEl (Syntax.var 0)) (Syntax.TEl (Syntax.tm_ren S b))))); [reflexivity |].
  rewrite ComGlueLaws.ty_dsubst_equiv; cbn [Syntax.ty_dsubst Syntax.tm_dsubst].
  change (Syntax.tm_dsubst Syntax.dshift (Syntax.tm_ren S b)) with (tm_dshift (tm_ren S b)).
  rewrite <- tm_ren_dshift; reflexivity.
Qed.

Lemma glue_sig_ren l b : ty_ren S (glue_sig l b) = glue_sig l (tm_ren S b).
Proof.
  unfold glue_sig.
  transitivity (Syntax.TSigma (Syntax.TU l) (Syntax.ty_ren (up_ren S)
    (Equivalences.equiv (Syntax.TEl (Syntax.var 0)) (Syntax.TEl (Syntax.tm_ren S b))))); [reflexivity |].
  rewrite ComGlueLaws.ty_ren_equiv; cbn [Syntax.ty_ren Syntax.tm_ren].
  rewrite ComGlueLaws.tm_ren_up_shift; reflexivity.
Qed.
