(** The rules of the schema of inductive families of D5-Ind, generic
    over the terms and the judgments: the typing of a list of terms
    against a telescope, each entry instantiated by the terms before
    it, and a class of the four rules over a signature (a family's
    formation, its constructors, its eliminator and the ι-rule), which
    the variant's judgments are to instantiate. A telescope's step is
    carried along a substitution, from its head's and its tail's typings
    substituted.

    Source: Written here, following the scratch file Typing.v of the
    experiment "Inductive families on a small system"
    (docs/experiments/inductive-families.md, as of its batch 6), its
    rules stated over LibLogRel's judgment classes and its list of
    branches checked entry by entry (docs/plans/d5-families.md, part
    (i3)).

    System: MLTTTarget (row D5-Ind). Layer: specification.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws.
From Loquat.MLTTTarget.Families Require Import Schema Scoping.

Section Tele.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}.

Lemma inst_from_high k ts i : inst_from k ts (length ts + i) = ids (k + i).
Proof.
  induction ts as [|t ts IH] using rev_ind; [reflexivity|].
  rewrite inst_from_snoc, length_app. cbn.
  replace (length ts + 1 + i) with (S (length ts + i)) by lia. exact IH.
Qed.

Lemma lift_by_inst us (t : term) : subst1 (inst us) (lift_by (length us) t) = t.
Proof.
  rewrite lift_by_as_subst, subst_comp.
  transitivity (subst1 ids t); [|apply subst_ids]. apply subst_ext. intros i.
  unfold funcomp. rewrite subst_var. unfold inst. apply inst_from_high.
Qed.

(** Instantiating a telescope's entry, then substituting, is
    substituting under the entry's binders, then instantiating by the
    substituted terms. *)
Lemma inst_subst_comm pre (σ : nat -> term) A :
  subst1 σ (subst1 (inst pre) A) =
  subst1 (inst (map (subst1 σ) pre)) (subst1 (upn_subst (length pre) σ) A).
Proof.
  rewrite !subst_comp. apply subst_ext. intros i. unfold funcomp.
  destruct (Nat.lt_ge_cases i (length pre)) as [Hl|Hl].
  - rewrite upn_subst_low, subst_var by exact Hl.
    now apply inst_from_subst.
  - replace i with (length pre + (i - length pre)) by lia.
    rewrite upn_subst_high. unfold inst at 1. rewrite inst_from_high, subst_var.
    rewrite <- (length_map (subst1 σ) pre), lift_by_inst. reflexivity.
Qed.

End Tele.

Section Schema_rules.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
  `{Sort : HasSort term} `{El : HasEl term}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}
  `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
  `{!ConvTerm term ta}.

(** [tele_ty Γ pre ts D]: the terms [ts] in [Γ] have the types of the
    telescope [D], each entry instantiated by the terms before it,
    [pre] then the earlier ones of [ts]. *)
Fixpoint tele_ty (Γ : list term) (pre ts D : list term) : Type :=
  match ts, D with
  | nil, nil => unit
  | t :: ts, A :: D =>
      prod (typing Γ (subst1 (inst pre) A) t) (tele_ty Γ (pre ++ t :: nil) ts D)
  | _, _ => Empty_set
  end.

(** The rules of the schema over a signature [Σ]: a family's
    formation, its constructors, its eliminator and the ι-rule. *)
Class FamilyRules (Σ : fsig term) := {
  fam_ind Γ d D ps is :
    nth_error Σ d = Some D -> wf_context Γ ->
    tele_ty Γ nil ps (d_pars D) -> tele_ty Γ nil is (inst_tele ps (d_idx D)) ->
    wf_type Γ (Ind d ps is) ;
  fam_con Γ d D k c ps xs :
    nth_error Σ d = Some D -> nth_error (d_ctors D) k = Some c -> wf_context Γ ->
    tele_ty Γ nil ps (d_pars D) -> tele_ty Γ nil xs (inst_tele ps (arg_tele d D c)) ->
    typing Γ (Ind d ps (con_ret c ps xs)) (Con d k ps xs) ;
  fam_elim Γ d D l ps P bs is t :
    nth_error Σ d = Some D -> tele_ty Γ nil ps (d_pars D) ->
    typing Γ (motive_ty d D ps l) P -> length bs = length (d_ctors D) ->
    (forall k c, nth_error (d_ctors D) k = Some c ->
       typing Γ (branch_ty d D ps P k c) (nth k bs fam_dflt)) ->
    tele_ty Γ nil is (inst_tele ps (d_idx D)) -> typing Γ (Ind d ps is) t ->
    typing Γ (motive_at P is t) (Elim d ps P bs is t) ;
  fam_iota Γ d D l k c ps P bs xs :
    nth_error Σ d = Some D -> nth_error (d_ctors D) k = Some c ->
    tele_ty Γ nil ps (d_pars D) ->
    typing Γ (motive_ty d D ps l) P -> length bs = length (d_ctors D) ->
    (forall k c, nth_error (d_ctors D) k = Some c ->
       typing Γ (branch_ty d D ps P k c) (nth k bs fam_dflt)) ->
    tele_ty Γ nil xs (inst_tele ps (arg_tele d D c)) ->
    conv_term Γ (motive_at P (con_ret c ps xs) (Con d k ps xs))
      (Elim d ps P bs (con_ret c ps xs) (Con d k ps xs))
      (iota_rhs d ps P bs k c xs) }.

(** A telescope of one entry: its type instantiated by no term. *)
Example tele_ty_one Γ t A :
  tele_ty Γ nil (t :: nil) (A :: nil) = prod (typing Γ (subst1 (inst nil) A) t) unit.
Proof. reflexivity. Qed.

Context {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}.

Lemma tele_ty_length Γ pre ts D : tele_ty Γ pre ts D -> length ts = length D.
Proof.
  revert pre D; induction ts as [|t ts IH]; intros pre [|A D] H; cbn in *;
    try contradiction; [reflexivity|].
  destruct H as [_ H]. f_equal. exact (IH _ _ H).
Qed.

(** A telescope's step under a substitution: its head's typing and
    its tail's, each substituted, give the telescope's, as the cases of
    an induction over the judgments have them. *)
Lemma tele_ty_cons_subst Δ (σ : nat -> term) pre t ts A D :
  typing Δ (subst1 σ (subst1 (inst pre) A)) (subst1 σ t) ->
  tele_ty Δ (map (subst1 σ) (pre ++ t :: nil)) (map (subst1 σ) ts)
    (mapi (fun j A => subst1 (upn_subst j σ) A) (length (pre ++ t :: nil)) D) ->
  tele_ty Δ (map (subst1 σ) pre) (map (subst1 σ) (t :: ts))
    (mapi (fun j A => subst1 (upn_subst j σ) A) (length pre) (A :: D)).
Proof.
  intros Ht H. cbn. split.
  - rewrite <- inst_subst_comm. exact Ht.
  - rewrite map_app, length_app in H. cbn in H.
    now rewrite Nat.add_1_r in H.
Qed.

End Schema_rules.
