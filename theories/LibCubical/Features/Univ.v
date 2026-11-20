(** The universes as a former of the feature pilot: [TU l], the
    elements [TEl a] of a code, the code [cU l j] of a lower universe
    and the lift [clift a] of a code to the next level; their clauses of
    the base's operations, and their cases of its laws.

    Source: Written here, following C5's [Syntax.v], [SyntaxLaws.v] and
    [SubstLaws.v] (CartesianTarget), whose constructors, clauses and laws
    these are, and Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.12
    (universes, p. 449). Part (p4) of the reuse plan, version (ii): one
    module type per former.

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Loquat.LibCubical.Features Require Export BaseLaws.

Module Type UnivSyntax (Import I : Interval) (Import B : Base I).
  Parameter Inline TU : nat -> ty.
  Parameter Inline TEl : tm -> ty.
  Parameter Inline cU : nat -> nat -> tm.
  Parameter Inline clift : tm -> tm.
  Parameter Inline ty_dsubst_TU : forall sigma l,
    ty_dsubst sigma (TU l) = TU l.
  Parameter Inline ty_dsubst_TEl : forall sigma a,
    ty_dsubst sigma (TEl a) = TEl (tm_dsubst sigma a).
  Parameter Inline tm_dsubst_cU : forall sigma l j,
    tm_dsubst sigma (cU l j) = cU l j.
  Parameter Inline tm_dsubst_clift : forall sigma a,
    tm_dsubst sigma (clift a) = clift (tm_dsubst sigma a).
  Parameter Inline ty_ren_TU : forall xi l,
    ty_ren xi (TU l) = TU l.
  Parameter Inline ty_ren_TEl : forall xi a,
    ty_ren xi (TEl a) = TEl (tm_ren xi a).
  Parameter Inline tm_ren_cU : forall xi l j,
    tm_ren xi (cU l j) = cU l j.
  Parameter Inline tm_ren_clift : forall xi a,
    tm_ren xi (clift a) = clift (tm_ren xi a).
  Parameter Inline ty_subst_TU : forall tau l,
    ty_subst tau (TU l) = TU l.
  Parameter Inline ty_subst_TEl : forall tau a,
    ty_subst tau (TEl a) = TEl (tm_subst tau a).
  Parameter Inline tm_subst_cU : forall tau l j,
    tm_subst tau (cU l j) = cU l j.
  Parameter Inline tm_subst_clift : forall tau a,
    tm_subst tau (clift a) = clift (tm_subst tau a).
End UnivSyntax.

Module UnivLaws (Import I : Interval) (Import B : Base I)
    (Import F : UnivSyntax I B) (Import P : BasePredsT I B).
  Module Import H := LawHints I B P.
  Local Hint Rewrite ty_dsubst_TU ty_dsubst_TEl tm_dsubst_cU tm_dsubst_clift
    ty_ren_TU ty_ren_TEl tm_ren_cU tm_ren_clift : feature_eqs.

  Lemma TU_dsubst_ext l : dsubst_ext_ty (TU l).
  Proof. law. Qed.
  Lemma TU_dsubst_id l : dsubst_id_ty (TU l).
  Proof. law. Qed.
  Lemma TU_dsubst_comp l : dsubst_comp_ty (TU l).
  Proof. law. Qed.
  Lemma TU_ren_ext l : ren_ext_ty (TU l).
  Proof. law. Qed.
  Lemma TU_ren_comp l : ren_comp_ty (TU l).
  Proof. law. Qed.
  Lemma TU_dsubst_ren l : dsubst_ren_ty (TU l).
  Proof. law. Qed.

  Lemma TEl_dsubst_ext a : dsubst_ext_tm a -> dsubst_ext_ty (TEl a).
  Proof. law. Qed.
  Lemma TEl_dsubst_id a : dsubst_id_tm a -> dsubst_id_ty (TEl a).
  Proof. law. Qed.
  Lemma TEl_dsubst_comp a : dsubst_comp_tm a -> dsubst_comp_ty (TEl a).
  Proof. law. Qed.
  Lemma TEl_ren_ext a : ren_ext_tm a -> ren_ext_ty (TEl a).
  Proof. law. Qed.
  Lemma TEl_ren_comp a : ren_comp_tm a -> ren_comp_ty (TEl a).
  Proof. law. Qed.
  Lemma TEl_dsubst_ren a : dsubst_ren_tm a -> dsubst_ren_ty (TEl a).
  Proof. law. Qed.

  Lemma cU_dsubst_ext l j : dsubst_ext_tm (cU l j).
  Proof. law. Qed.
  Lemma cU_dsubst_id l j : dsubst_id_tm (cU l j).
  Proof. law. Qed.
  Lemma cU_dsubst_comp l j : dsubst_comp_tm (cU l j).
  Proof. law. Qed.
  Lemma cU_ren_ext l j : ren_ext_tm (cU l j).
  Proof. law. Qed.
  Lemma cU_ren_comp l j : ren_comp_tm (cU l j).
  Proof. law. Qed.
  Lemma cU_dsubst_ren l j : dsubst_ren_tm (cU l j).
  Proof. law. Qed.

  Lemma clift_dsubst_ext a : dsubst_ext_tm a -> dsubst_ext_tm (clift a).
  Proof. law. Qed.
  Lemma clift_dsubst_id a : dsubst_id_tm a -> dsubst_id_tm (clift a).
  Proof. law. Qed.
  Lemma clift_dsubst_comp a : dsubst_comp_tm a -> dsubst_comp_tm (clift a).
  Proof. law. Qed.
  Lemma clift_ren_ext a : ren_ext_tm a -> ren_ext_tm (clift a).
  Proof. law. Qed.
  Lemma clift_ren_comp a : ren_comp_tm a -> ren_comp_tm (clift a).
  Proof. law. Qed.
  Lemma clift_dsubst_ren a : dsubst_ren_tm a -> dsubst_ren_tm (clift a).
  Proof. law. Qed.

  Global Hint Resolve TU_dsubst_ext TU_dsubst_id TU_dsubst_comp TU_ren_ext
    TU_ren_comp TU_dsubst_ren TEl_dsubst_ext TEl_dsubst_id TEl_dsubst_comp
    TEl_ren_ext TEl_ren_comp TEl_dsubst_ren cU_dsubst_ext cU_dsubst_id
    cU_dsubst_comp cU_ren_ext cU_ren_comp cU_dsubst_ren clift_dsubst_ext
    clift_dsubst_id clift_dsubst_comp clift_ren_ext clift_ren_comp
    clift_dsubst_ren : feature_cases.
End UnivLaws.

(** Its cases of the laws of the substitution of terms. The laws after
    extensionality take as section hypotheses those that a product has
    proved of every term before them. *)
Module UnivSubstLaws (Import I : Interval) (Import B : Base I)
    (Import F : UnivSyntax I B) (Import P : BasePredsT I B).
  Module Import H := LawHints I B P.
  Local Hint Rewrite ty_dsubst_TU ty_dsubst_TEl tm_dsubst_cU tm_dsubst_clift
    ty_ren_TU ty_ren_TEl tm_ren_cU tm_ren_clift ty_subst_TU
    ty_subst_TEl tm_subst_cU tm_subst_clift : feature_eqs.

  Lemma TU_subst_ext l : subst_ext_ty (TU l).
  Proof. slaw. Qed.
  Lemma TEl_subst_ext a : subst_ext_tm a -> subst_ext_ty (TEl a).
  Proof. slaw. Qed.
  Lemma cU_subst_ext l j : subst_ext_tm (cU l j).
  Proof. slaw. Qed.
  Lemma clift_subst_ext a : subst_ext_tm a -> subst_ext_tm (clift a).
  Proof. slaw. Qed.

  Section Laws.
  Hypotheses (ty_subst_ext : forall A, subst_ext_ty A)
    (tm_subst_ext : forall t, subst_ext_tm t) (tm_ren_ext : forall t, ren_ext_tm t)
    (tm_ren_comp : forall t, ren_comp_tm t) (tm_dsubst_ext : forall t, dsubst_ext_tm t)
    (tm_dsubst_comp : forall t, dsubst_comp_tm t)
    (tm_dsubst_ren : forall t, dsubst_ren_tm t).

    Lemma TU_subst_ren l : subst_ren_ty (TU l).
    Proof. slaw. Qed.
    Lemma TEl_subst_ren a : subst_ren_tm a -> subst_ren_ty (TEl a).
    Proof. slaw. Qed.
    Lemma cU_subst_ren l j : subst_ren_tm (cU l j).
    Proof. slaw. Qed.
    Lemma clift_subst_ren a : subst_ren_tm a -> subst_ren_tm (clift a).
    Proof. slaw. Qed.
    Lemma TU_ren_subst l : ren_subst_ty (TU l).
    Proof. slaw. Qed.
    Lemma TEl_ren_subst a : ren_subst_tm a -> ren_subst_ty (TEl a).
    Proof. slaw. Qed.
    Lemma cU_ren_subst l j : ren_subst_tm (cU l j).
    Proof. slaw. Qed.
    Lemma clift_ren_subst a : ren_subst_tm a -> ren_subst_tm (clift a).
    Proof. slaw. Qed.
    Lemma TU_dsubst_subst l : dsubst_subst_ty (TU l).
    Proof. slaw. Qed.
    Lemma TEl_dsubst_subst a : dsubst_subst_tm a -> dsubst_subst_ty (TEl a).
    Proof. slaw. Qed.
    Lemma cU_dsubst_subst l j : dsubst_subst_tm (cU l j).
    Proof. slaw. Qed.
    Lemma clift_dsubst_subst a : dsubst_subst_tm a -> dsubst_subst_tm (clift a).
    Proof. slaw. Qed.
    Lemma TU_subst_id l : subst_id_ty (TU l).
    Proof. slaw. Qed.
    Lemma TEl_subst_id a : subst_id_tm a -> subst_id_ty (TEl a).
    Proof. slaw. Qed.
    Lemma cU_subst_id l j : subst_id_tm (cU l j).
    Proof. slaw. Qed.
    Lemma clift_subst_id a : subst_id_tm a -> subst_id_tm (clift a).
    Proof. slaw. Qed.

  Section Comp.
  Hypotheses (tm_subst_ren : forall t, subst_ren_tm t)
    (tm_ren_subst : forall t, ren_subst_tm t)
    (tm_dsubst_subst : forall t, dsubst_subst_tm t).

    Lemma TU_subst_comp l : subst_comp_ty (TU l).
    Proof. slaw. Qed.
    Lemma TEl_subst_comp a : subst_comp_tm a -> subst_comp_ty (TEl a).
    Proof. slaw. Qed.
    Lemma cU_subst_comp l j : subst_comp_tm (cU l j).
    Proof. slaw. Qed.
    Lemma clift_subst_comp a : subst_comp_tm a -> subst_comp_tm (clift a).
    Proof. slaw. Qed.
  End Comp.
  End Laws.

  Global Hint Resolve TU_subst_ext TEl_subst_ext cU_subst_ext clift_subst_ext
    TU_subst_ren TEl_subst_ren cU_subst_ren clift_subst_ren TU_ren_subst
    TEl_ren_subst cU_ren_subst clift_ren_subst TU_dsubst_subst TEl_dsubst_subst
    cU_dsubst_subst clift_dsubst_subst TU_subst_id TEl_subst_id cU_subst_id
    clift_subst_id TU_subst_comp TEl_subst_comp cU_subst_comp clift_subst_comp : feature_cases.
End UnivSubstLaws.
