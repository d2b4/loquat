(** The feature pilot's product of booleans and binary sums with their
    codes in the universes, without Π, over C1a-Conj's interval, as a
    feature set of the indexed syntax: its types, terms and
    constructors, each guard discharged, and the laws of its
    substitution of dimension terms, renaming of term variables and
    substitution of terms, each the library's at this feature set;
    examples of the operations the typing rules read; and its judgments,
    the library's at this feature set, with an example derivation by
    sums' lemma at every feature set with sums, and that derivation
    weakened by the library's renaming, under the two facts of contexts
    the renaming takes and without them, the library's stability under
    cofibrations and under dimension substitutions giving both at the
    laws of C1a-Conj's interval; and sums' case of the
    fundamental lemma at the left injection of [true], over any model
    of the product's syntax as a parameter. It is not a prefix of the
    pilot's other products: it has sums and no Π.

    Source: Written here, following C5's [Syntax.v], [SyntaxLaws.v],
    [SubstLaws.v] and [Typing.v] (CartesianTarget), whose constructors,
    laws and rules these are at this product's formers, and its
    [CofStability.v] and [DimStability.v], whose two facts of contexts
    these are; Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.3 (dimension substitution and its composition law,
    p. 436) and §2.4 (p. 439). Part (p4) of the reuse plan, version
    (iii): one syntax indexed by a feature record.

    System: FeaturePilot_Indexed. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical.FeatureIndexed Require Import SubstLaws Typing Renaming
  CofStability DimStability FundamentalSum.
From Loquat.FeaturePilot_Indexed Require Import Intervals IntervalLaws.

Import ListNotations.

Module BoolSumU.

Definition F : Features :=
  {| fint := C1aConj.interval;
     has_bool := true; has_pi := false; has_sum := true; has_univ := true |}.

(** * Types and terms *)

Notation ty := (ty F).
Notation tm := (tm F).
Notation TBool := (TBool F eq_refl).
Notation TSum := (TSum F eq_refl).
Notation TU := (TU F eq_refl).
Notation TEl := (TEl F eq_refl).
Notation var := (var F).
Notation com := (com F).
Notation abort := (abort F).
Notation tsplit := (tsplit F).
Notation ttrue := (ttrue F eq_refl).
Notation tfalse := (tfalse F eq_refl).
Notation tif := (tif F eq_refl).
Notation tinl := (tinl F eq_refl).
Notation tinr := (tinr F eq_refl).
Notation sumrec := (sumrec F eq_refl).
Notation cU := (cU F eq_refl).
Notation clift := (clift F eq_refl).
Notation cbool := (cbool F eq_refl eq_refl).
Notation csum := (csum F eq_refl eq_refl).

(** * Laws of the substitution of dimension terms *)

Definition ty_dsubst_ext := ty_dsubst_ext (F := F).
Definition tm_dsubst_ext := tm_dsubst_ext (F := F).
Definition ty_dsubst_id := ty_dsubst_id (F := F).
Definition tm_dsubst_id := tm_dsubst_id (F := F).
Definition ty_dsubst_comp := ty_dsubst_comp (F := F).
Definition tm_dsubst_comp := tm_dsubst_comp (F := F).

(** * Laws of the renaming of term variables *)

Definition ty_ren_ext := ty_ren_ext (F := F).
Definition tm_ren_ext := tm_ren_ext (F := F).
Definition ty_ren_comp := ty_ren_comp (F := F).
Definition tm_ren_comp := tm_ren_comp (F := F).
Definition ty_dsubst_ren := ty_dsubst_ren (F := F).
Definition tm_dsubst_ren := tm_dsubst_ren (F := F).

(** * Laws of the substitution of terms *)

Definition ty_subst_ext := ty_subst_ext (F := F).
Definition tm_subst_ext := tm_subst_ext (F := F).
Definition ty_subst_ren := ty_subst_ren (F := F).
Definition tm_subst_ren := tm_subst_ren (F := F).
Definition ty_ren_subst := ty_ren_subst (F := F).
Definition tm_ren_subst := tm_ren_subst (F := F).
Definition ty_dsubst_subst := ty_dsubst_subst (F := F).
Definition tm_dsubst_subst := tm_dsubst_subst (F := F).
Definition ty_subst_id := ty_subst_id (F := F).
Definition tm_subst_id := tm_subst_id (F := F).
Definition ty_subst_comp := ty_subst_comp (F := F).
Definition tm_subst_comp := tm_subst_comp (F := F).

(** The laws rewrite as equations, and the constructors compute: the
    branches of [sumrec] are under a binder, its scrutinee is not. *)
Example dsubst_id_rewrites A : ty_dsubst dvar (TSum A A) = TSum A A.
Proof. rewrite ty_dsubst_id; reflexivity. Qed.
Example ren_sumrec xi C l r s : tm_ren xi (sumrec C l r s)
  = sumrec (ty_ren (up_ren xi) C) (tm_ren (up_ren xi) l) (tm_ren (up_ren xi) r)
      (tm_ren xi s).
Proof. reflexivity. Qed.

(** * Operations the typing rules read

    A variable's type in a context, and coercion, at this feature set. *)

Example in_ctx_second (A B : ty) : Ops.in_ctx [A; B] 1 (ty_ren S (ty_ren S B)).
Proof. repeat constructor. Qed.
Example coe_unfolds A r r' b : Ops.coe A r r' b = com A r r' cbot abort b.
Proof. reflexivity. Qed.

(** * Judgments

    The judgments at this feature set; a rule of an optional former
    takes its guards, here [eq_refl]. *)

Notation wf_ctx := (wf_ctx F).
Notation wf_ty := (wf_ty F).
Notation has_ty := (has_ty F).
Notation ty_eq := (ty_eq F).
Notation tm_eq := (tm_eq F).

(** The left injection of a variable of the universe, by sums' lemma at
    every feature set with sums. *)
Example inl_var : has_ty [] [TU 0] (tinl (var 0)) (TSum (TU 0) (TU 0)).
Proof.
  change (TSum (TU 0) (TU 0)) with (TSum (ty_ren S (TU 0)) (TU 0)).
  apply TypingFacts.inl_var_typed; repeat first [apply C_cons | apply C_nil | apply W_U].
Qed.

(** * Renaming

    Stability under renaming holds at every feature set; here the left
    injection of a variable of the universe, weakened by a second
    variable of the universe. *)
Example inl_var_weakened : IndexRen.cof_stable (F := F) -> IndexRen.dshift_stable (F := F) ->
  has_ty [] [TU 0; TU 0] (tinl (var 1)) (TSum (TU 0) (TU 0)).
Proof.
  intros Hcof Hdsh; apply (IndexRen.has_ty_weaken Hcof Hdsh _ [TU 0] _ _ (TU 0) inl_var).
  repeat first [apply C_cons | apply C_nil | apply W_U].
Qed.

(** * Stability under cofibrations and dimension substitutions

    Both hold at every feature set, given the laws of its interval; at
    C1a-Conj's, they give the renaming's two hypotheses, and with them
    the weakened injection holds without them. *)
Corollary wf_ctx_cof_cons : IndexRen.cof_stable (F := F).
Proof. exact (IndexCof.wf_ctx_cof_cons (F := F) C1aConjLaws.laws). Qed.
Corollary wf_ctx_dshift : IndexRen.dshift_stable (F := F).
Proof. exact (IndexDim.wf_ctx_dshift (F := F) C1aConjLaws.laws). Qed.

Example inl_var_weakened_unconditional :
  has_ty [] [TU 0; TU 0] (tinl (var 1)) (TSum (TU 0) (TU 0)).
Proof. exact (inl_var_weakened wf_ctx_cof_cons wf_ctx_dshift). Qed.

(** * Sums' case of the fundamental lemma

    Over any model of this product's syntax, the left injection of
    [true] is valid. *)
Section SumFundamental.
Import IndexFund.Model IndexFundSum.
Context (M : BaseModel F) (SM : SumModel F M).

Example inl_true_valid phi Gamma :
  sty F M phi Gamma TBool -> shas F M phi Gamma ttrue TBool ->
  fv_has F M phi Gamma (tinl ttrue) (TSum TBool TBool).
Proof.
  intros HA Ht; apply (IndexFundSum.fund_T_inl M SM); [exact HA | exact HA | split; assumption].
Qed.
End SumFundamental.

End BoolSumU.
