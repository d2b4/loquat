(** The four rules of the schema of inductive families of D5-Ind under
    substitution, generic over the terms and the judgments: each rule's
    premises substituted by σ at Δ, as the induction hypotheses of the
    substitution theorem give them, give its conclusion substituted, by
    the laws of the computed types (SchemaLaws.v, SchemaSubst.v). These
    are the family's cases of the variant's substitution theorem, and
    of its weakening, a renaming being a substitution.

    Source: Written here, following the scratch file Subst.v of the
    experiment "Inductive families on a small system"
    (docs/experiments/inductive-families.md, as of its batch 6), whose
    induction over its judgments had these four cases
    (docs/plans/d5-families.md, part (i3)).

    System: MLTTTarget (row D5-Ind). Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  PiLaws FormerLaws Lifts.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws
  SchemaSubst Rules.

Section Rules_subst.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
  `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term}
  `{App : HasApp term} `{Sort : HasSort term} `{El : HasEl term}
  `{Lift : HasLift term}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
  {SoLaws : FormerLaws (Sort := Sort)} {ElLaws : LiftLaws (Lift := Lift) (El := El)}
  {FLaws : FamilyLaws (Ind := Ind) (Con := Con) (Elim := Elim)}
  `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
  `{!ConvTerm term ta}
  (Σ : fsig term) {FR : FamilyRules Σ}.

(** A closed telescope is unchanged by a substitution. *)
Lemma closed_tele_subst k D (σ : nat -> term) :
  tele_scoped k D -> mapi (fun j A => subst1 (upn_subst j σ) A) k D = D.
Proof.
  revert k; induction D as [|A D IH]; intros k HD; cbn in *; [reflexivity|].
  destruct HD as [HA HD]. f_equal; [|now apply IH].
  transitivity (subst1 ids A); [|apply subst_ids].
  apply HA. intros i Hi. now apply upn_subst_low.
Qed.

Variables (Δ : list term) (σ : nat -> term).

(** A telescope's entries under the substitution, the [j]-th under [j]
    more binders, as the telescope cases of an induction give them. *)
Local Notation tsub D := (mapi (fun j A => subst1 (upn_subst j σ) A) 0 D).

Lemma pars_subst D ps :
  decl_scoped D -> tele_ty Δ nil (map (subst1 σ) ps) (tsub (d_pars D)) ->
  tele_ty Δ nil (map (subst1 σ) ps) (d_pars D).
Proof.
  intros (Hpars & _ & _). now rewrite (closed_tele_subst 0 (d_pars D) σ Hpars).
Qed.

Lemma inst_tele_ty_subst ps xs E :
  tele_scoped (length ps) E ->
  tele_ty Δ nil (map (subst1 σ) xs) (tsub (inst_tele ps E)) ->
  tele_ty Δ nil (map (subst1 σ) xs) (inst_tele (map (subst1 σ) ps) E).
Proof. intros HE. now rewrite <- inst_tele_subst by exact HE. Qed.

Lemma ctor_scoped_nth D k c :
  decl_scoped D -> nth_error (d_ctors D) k = Some c ->
  ctor_scoped (length (d_pars D)) c.
Proof.
  intros (_ & _ & Hcs) Hc. apply nth_error_In in Hc.
  exact (proj1 (Forall_forall _ _) Hcs c Hc).
Qed.

Lemma tsub_length us D :
  tele_ty Δ nil (map (subst1 σ) us) (tsub D) -> length us = length D.
Proof.
  intros H. apply tele_ty_length in H. now rewrite length_map, length_mapi in H.
Qed.

Lemma arg_count d D c ps xs :
  tele_ty Δ nil (map (subst1 σ) xs) (tsub (inst_tele ps (arg_tele d D c))) ->
  length (c_args c) + length (c_recs c) = length xs.
Proof.
  intros H. apply tsub_length in H. rewrite H.
  unfold inst_tele, arg_tele. now rewrite length_mapi, length_app, length_mapi.
Qed.

(** The formation rule's instance under the substitution. *)
Lemma fam_ind_subst d D ps is :
  nth_error Σ d = Some D -> decl_scoped D -> wf_context Δ ->
  tele_ty Δ nil (map (subst1 σ) ps) (tsub (d_pars D)) ->
  tele_ty Δ nil (map (subst1 σ) is) (tsub (inst_tele ps (d_idx D))) ->
  wf_type Δ (subst1 σ (Ind d ps is)).
Proof.
  intros HD Hsc HΔ Hps His. rewrite Ind_subst.
  apply (fam_ind Δ d D); auto using pars_subst.
  apply inst_tele_ty_subst; [|exact His].
  rewrite (tsub_length ps _ Hps). apply Hsc.
Qed.

(** The constructor rule's instance under the substitution. *)
Lemma fam_con_subst d D k c ps xs :
  nth_error Σ d = Some D -> nth_error (d_ctors D) k = Some c ->
  decl_scoped D -> wf_context Δ ->
  tele_ty Δ nil (map (subst1 σ) ps) (tsub (d_pars D)) ->
  tele_ty Δ nil (map (subst1 σ) xs) (tsub (inst_tele ps (arg_tele d D c))) ->
  typing Δ (subst1 σ (Ind d ps (con_ret c ps xs))) (subst1 σ (Con d k ps xs)).
Proof.
  intros HD Hc Hsc HΔ Hps Hxs.
  pose proof (ctor_scoped_nth D k c Hsc Hc) as Hcs.
  pose proof (arg_count d D c ps xs Hxs) as Hn.
  rewrite Ind_subst, Con_subst, (con_ret_subst D c ps xs σ)
    by (auto using tsub_length; lia).
  apply (fam_con Δ d D k c); auto using pars_subst.
  apply inst_tele_ty_subst; [|exact Hxs].
  rewrite (tsub_length ps _ Hps). now apply arg_tele_scoped.
Qed.

Lemma branches_subst d D ps P bs :
  decl_scoped D -> length ps = length (d_pars D) -> length bs = length (d_ctors D) ->
  (forall k c, nth_error (d_ctors D) k = Some c ->
     typing Δ (subst1 σ (branch_ty d D ps P k c)) (subst1 σ (nth k bs fam_dflt))) ->
  forall k c, nth_error (d_ctors D) k = Some c ->
  typing Δ (branch_ty d D (map (subst1 σ) ps) (subst1 σ P) k c)
    (nth k (map (subst1 σ) bs) fam_dflt).
Proof.
  intros Hsc Hps Hbs Hb k c Hc.
  pose proof (ctor_scoped_nth D k c Hsc Hc) as Hcs.
  rewrite <- nth_subst, <- branch_ty_subst by
    (auto; rewrite Hbs; apply nth_error_Some; congruence).
  now apply Hb.
Qed.

(** The eliminator's rule's instance under the substitution. *)
Lemma fam_elim_subst d D l ps P bs is t :
  nth_error Σ d = Some D -> decl_scoped D ->
  tele_ty Δ nil (map (subst1 σ) ps) (tsub (d_pars D)) ->
  typing Δ (subst1 σ (motive_ty d D ps l)) (subst1 σ P) -> length bs = length (d_ctors D) ->
  (forall k c, nth_error (d_ctors D) k = Some c ->
     typing Δ (subst1 σ (branch_ty d D ps P k c)) (subst1 σ (nth k bs fam_dflt))) ->
  tele_ty Δ nil (map (subst1 σ) is) (tsub (inst_tele ps (d_idx D))) ->
  typing Δ (subst1 σ (Ind d ps is)) (subst1 σ t) ->
  typing Δ (subst1 σ (motive_at P is t)) (subst1 σ (Elim d ps P bs is t)).
Proof.
  intros HD Hsc Hps HP Hbs Hb His Ht.
  pose proof (tsub_length ps _ Hps) as Hn.
  rewrite motive_at_subst, Elim_subst.
  apply (fam_elim Δ d D l); auto using pars_subst.
  - rewrite <- motive_ty_subst by (auto; apply Hsc). exact HP.
  - now rewrite length_map.
  - now apply branches_subst.
  - apply inst_tele_ty_subst; [|exact His]. rewrite Hn. apply Hsc.
  - rewrite <- Ind_subst. exact Ht.
Qed.

(** The ι-rule's instance under the substitution. *)
Lemma fam_iota_subst d D l k c ps P bs xs :
  nth_error Σ d = Some D -> nth_error (d_ctors D) k = Some c -> decl_scoped D ->
  tele_ty Δ nil (map (subst1 σ) ps) (tsub (d_pars D)) ->
  typing Δ (subst1 σ (motive_ty d D ps l)) (subst1 σ P) -> length bs = length (d_ctors D) ->
  (forall k c, nth_error (d_ctors D) k = Some c ->
     typing Δ (subst1 σ (branch_ty d D ps P k c)) (subst1 σ (nth k bs fam_dflt))) ->
  tele_ty Δ nil (map (subst1 σ) xs) (tsub (inst_tele ps (arg_tele d D c))) ->
  conv_term Δ (subst1 σ (motive_at P (con_ret c ps xs) (Con d k ps xs)))
    (subst1 σ (Elim d ps P bs (con_ret c ps xs) (Con d k ps xs)))
    (subst1 σ (iota_rhs d ps P bs k c xs)).
Proof.
  intros HD Hc Hsc Hps HP Hbs Hb Hxs.
  pose proof (ctor_scoped_nth D k c Hsc Hc) as Hcs.
  pose proof (arg_count d D c ps xs Hxs) as Hn.
  pose proof (tsub_length ps _ Hps) as Hnp.
  assert (Hk : k < length bs).
  { rewrite Hbs. apply nth_error_Some. congruence. }
  rewrite motive_at_subst, Elim_subst, (iota_rhs_subst d D ps P bs k c xs σ)
    by (auto; lia).
  rewrite Con_subst, (con_ret_subst D c ps xs σ) by (auto; lia).
  apply (fam_iota Δ d D l k c); auto using pars_subst.
  - rewrite <- motive_ty_subst by (auto; apply Hsc). exact HP.
  - now rewrite length_map.
  - now apply branches_subst.
  - apply inst_tele_ty_subst; [|exact Hxs]. rewrite Hnp.
    now apply arg_tele_scoped.
Qed.

End Rules_subst.
