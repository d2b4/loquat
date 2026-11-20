(** The feature pilot's product of Π with its code in the universes,
    without booleans, over C1a's interval, as a feature set of the
    indexed syntax: its types, terms and constructors, each guard
    discharged, and the laws of its substitution of dimension terms,
    renaming of term variables and substitution of terms, each the
    library's at this feature set; examples of the operations the
    typing rules read; and its judgments, the library's at this feature
    set, with an example derivation by Π's lemma at every feature set
    with Π, and that derivation weakened by the library's renaming,
    under the two facts of contexts the renaming takes and without
    them, the library's stability under cofibrations and under
    dimension substitutions giving both at the laws of C1a's interval;
    and Π's case of the fundamental lemma at the identity, over any
    model of the product's syntax as a parameter.
    The booleans' constructors stay in its syntax with a guard that
    cannot hold, so it names none of them.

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
  CofStability DimStability Fundamental.
From Loquat.FeaturePilot_Indexed Require Import Intervals IntervalLaws.

Import ListNotations.

Module PiU.

Definition F : Features :=
  {| fint := C1a.interval;
     has_bool := false; has_pi := true; has_sum := false; has_univ := true |}.

(** * Types and terms *)

Notation ty := (ty F).
Notation tm := (tm F).
Notation TPi := (TPi F eq_refl).
Notation TU := (TU F eq_refl).
Notation TEl := (TEl F eq_refl).
Notation var := (var F).
Notation com := (com F).
Notation abort := (abort F).
Notation tsplit := (tsplit F).
Notation lam := (lam F eq_refl).
Notation app := (app F eq_refl).
Notation cU := (cU F eq_refl).
Notation clift := (clift F eq_refl).
Notation cpi := (cpi F eq_refl eq_refl).

(** The booleans' guard cannot hold, so no term of this product has
    their constructors. *)
Lemma no_bool : ~ On (has_bool F).
Proof. discriminate. Qed.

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

(** The laws rewrite as equations, and the constructors compute. *)
Example dsubst_id_rewrites A : ty_dsubst dvar (TPi A A) = TPi A A.
Proof. rewrite ty_dsubst_id; reflexivity. Qed.
Example ren_lam xi t : tm_ren xi (lam t) = lam (tm_ren (up_ren xi) t).
Proof. reflexivity. Qed.

(** * Operations the typing rules read

    A variable's type in a context, and Π's composition, at this feature
    set, with Π's guard discharged. *)

Notation com_pi := (Ops.com_pi (F := F) eq_refl).

Example in_ctx_second (A B : ty) : Ops.in_ctx [A; B] 1 (ty_ren S (ty_ren S B)).
Proof. repeat constructor. Qed.
Example com_pi_lam A B r r' a t b : exists u, com_pi A B r r' a t b = lam u.
Proof. eexists; reflexivity. Qed.

(** * Judgments

    The judgments at this feature set; a rule of an optional former
    takes its guards, here [eq_refl]. *)

Notation wf_ctx := (wf_ctx F).
Notation wf_ty := (wf_ty F).
Notation has_ty := (has_ty F).
Notation ty_eq := (ty_eq F).
Notation tm_eq := (tm_eq F).

(** The identity of the universe's elements, by Π's lemma at every
    feature set with Π. *)
Example lam_id : has_ty [] [] (lam (var 0)) (TPi (TU 0) (TU 0)).
Proof.
  change (TPi (TU 0) (TU 0)) with (TPi (TU 0) (ty_ren S (TU 0))).
  apply TypingFacts.lam_id_typed; repeat first [apply C_cons | apply C_nil | apply W_U].
Qed.

(** * Renaming

    Stability under renaming holds at every feature set; here the
    identity of the universe's elements, weakened by a variable of the
    universe. *)
Example lam_id_weakened : IndexRen.cof_stable (F := F) -> IndexRen.dshift_stable (F := F) ->
  has_ty [] [TU 0] (lam (var 0)) (TPi (TU 0) (TU 0)).
Proof.
  intros Hcof Hdsh; apply (IndexRen.has_ty_weaken Hcof Hdsh _ [] _ _ (TU 0) lam_id).
  repeat first [apply C_cons | apply C_nil | apply W_U].
Qed.

(** * Stability under cofibrations and dimension substitutions

    Both hold at every feature set, given the laws of its interval; at
    C1a's, they give the renaming's two hypotheses, and with them
    the weakened identity holds without them. *)
Corollary wf_ctx_cof_cons : IndexRen.cof_stable (F := F).
Proof. exact (IndexCof.wf_ctx_cof_cons (F := F) C1aLaws.laws). Qed.
Corollary wf_ctx_dshift : IndexRen.dshift_stable (F := F).
Proof. exact (IndexDim.wf_ctx_dshift (F := F) C1aLaws.laws). Qed.

Example lam_id_weakened_unconditional :
  has_ty [] [TU 0] (lam (var 0)) (TPi (TU 0) (TU 0)).
Proof. exact (lam_id_weakened wf_ctx_cof_cons wf_ctx_dshift). Qed.

(** * Π's case of the fundamental lemma

    Over any model of this product's syntax, the identity of the
    universe's elements is valid. *)
Section PiFundamental.
Import IndexFund.Model.
Context (M : BaseModel F) (PM : PiModel F M).

Example lam_id_valid phi Gamma :
  sty F M phi Gamma (TU 0) -> sty F M phi ((TU 0) :: Gamma) (TU 0) ->
  shas F M phi ((TU 0) :: Gamma) (var 0) (TU 0) ->
  fv_has F M phi Gamma (lam (var 0)) (TPi (TU 0) (TU 0)).
Proof.
  intros HA HA' Hv; apply (IndexFund.fund_T_lam M PM); [exact HA | exact HA' | split; assumption].
Qed.
End PiFundamental.

End PiU.
