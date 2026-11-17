(** The ι-rule of the schema of inductive families of D5-Ind under
    substitution, generic over the terms: the return indices, the
    induction hypotheses and the right side of the ι-rule commute with
    any substitution of the context, given the declaration's scoping,
    as does the motive's type,
    and enough branches and arguments. An example computes the
    successor's branch type of the natural numbers by the laws.

    Source: Written here, following the scratch file SchemaSubst.v of
    the experiment "Inductive families on a small system"
    (docs/experiments/inductive-families.md, as of its batch 6)
    (docs/plans/d5-families.md, part (i2)).

    System: MLTTTarget (row D5-Ind). Layer: syntax.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  PiLaws FormerLaws Lifts.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws.
Import ListNotations.

Section Laws.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
  `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term}
  `{App : HasApp term} `{Sort : HasSort term} `{El : HasEl term}
  `{Lift : HasLift term}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
  {SoLaws : FormerLaws (Sort := Sort)} {ElLaws : LiftLaws (Lift := Lift) (El := El)}
  {FLaws : FamilyLaws (Ind := Ind) (Con := Con) (Elim := Elim)}.
Section Decl.

Variables (d : nat) (D : decl term).
(** The motive's type commutes with substitution. *)
Lemma motive_ty_subst ps l (σ : nat -> term) :
  length ps = length (d_pars D) -> tele_scoped (length (d_pars D)) (d_idx D) ->
  subst1 σ (motive_ty d D ps l) = motive_ty d D (map (subst1 σ) ps) l.
Proof.
  intros Hps Hidx. unfold motive_ty.
  rewrite Pis_subst, inst_tele_subst by now rewrite Hps.
  replace (length (inst_tele ps (d_idx D))) with (length (d_idx D))
    by (unfold inst_tele; now rewrite length_mapi).
  f_equal.
  rewrite Prod_subst, up_subst_eq, Ind_subst, !map_map, Sort_subst. f_equal.
  f_equal.
  - apply map_ext. intros t. apply lift_by_upn.
  - unfold vars. rewrite ?map_map. apply map_ext_in. intros i Hi%in_seq.
    rewrite subst_var. apply upn_subst_low. lia.
Qed.

Lemma nth_subst i ts (σ : nat -> term) :
  i < length ts -> subst1 σ (nth i ts fam_dflt) = nth i (map (subst1 σ) ts) fam_dflt.
Proof.
  clear d.
  intros Hi. rewrite (nth_indep (map (subst1 σ) ts) fam_dflt (subst1 σ fam_dflt))
    by now rewrite length_map.
  now rewrite map_nth.
Qed.

Lemma inst_pre_subst ps xs n t (σ : nat -> term) :
  n <= length xs -> scoped (n + length ps) t ->
  subst1 σ (subst1 (inst (ps ++ firstn n xs)) t) =
  subst1 (inst (map (subst1 σ) ps ++ firstn n (map (subst1 σ) xs))) t.
Proof.
  clear d.
  intros Hn Ht. rewrite firstn_map, <- map_app.
  apply (inst_upn_subst 0). eapply scoped_mono; [|exact Ht].
  rewrite length_app, length_firstn. lia.
Qed.

(** The return indices commute with substitution. *)
Lemma con_ret_subst c ps xs (σ : nat -> term) :
  length ps = length (d_pars D) -> ctor_scoped (length (d_pars D)) c ->
  length (c_args c) <= length xs ->
  map (subst1 σ) (con_ret c ps xs) = con_ret c (map (subst1 σ) ps) (map (subst1 σ) xs).
Proof.
  clear d.
  intros Hps (_ & _ & Hret) Hn. unfold con_ret. rewrite map_map.
  apply map_ext_in. intros t Ht. apply inst_pre_subst; [exact Hn|].
  rewrite Hps. now apply (proj1 (Forall_forall _ _) Hret).
Qed.

Lemma ih_val_subst ps P bs n xs r ra (σ : nat -> term) :
  length ps = length (d_pars D) -> n + r < length xs ->
  recarg_scoped (n + length (d_pars D)) ra ->
  subst1 σ (ih_val d ps P bs n xs r ra) =
  ih_val d (map (subst1 σ) ps) (subst1 σ P) (map (subst1 σ) bs) n
    (map (subst1 σ) xs) r ra.
Proof.
  intros Hps Hr Hra. rewrite <- Hps in Hra.
  destruct ra as [[A|] ix]; cbn [ih_val]; cbn in Hra.
  - destruct Hra as [HA Hix].
    rewrite Lam_subst, up_subst_eq. f_equal.
    + apply inst_pre_subst; [lia|exact HA].
    + change (up_subst σ) with (upn_subst 1 σ).
      rewrite Elim_subst, !map_map, !lift_by_upn, App_subst, lift_by_upn,
        subst_var, upn_subst_low, nth_subst by lia.
      f_equal; try (apply map_ext; intros t; apply lift_by_upn).
      apply map_ext_in. intros t Ht.
      rewrite firstn_map, <- map_app.
      apply (inst_upn_subst 1). eapply scoped_mono;
        [|exact (proj1 (Forall_forall _ _) Hix t Ht)].
      rewrite length_app, length_firstn. lia.
  - rewrite Elim_subst, nth_subst by lia. f_equal.
    rewrite map_map. apply map_ext_in. intros t Ht.
    apply inst_pre_subst; [lia|].
    now apply (proj1 (Forall_forall _ _) Hra).
Qed.

Lemma ih_vals_subst_gen ps P bs n xs k recs (σ : nat -> term) :
  length ps = length (d_pars D) -> n + k + length recs <= length xs ->
  Forall (recarg_scoped (n + length (d_pars D))) recs ->
  map (subst1 σ) (mapi (ih_val d ps P bs n xs) k recs) =
  mapi (ih_val d (map (subst1 σ) ps) (subst1 σ P) (map (subst1 σ) bs) n
    (map (subst1 σ) xs)) k recs.
Proof.
  intros Hps Hk Hrecs. revert k Hk.
  induction Hrecs as [|ra recs Hra _ IH]; intros k Hk; cbn in *; [reflexivity|].
  rewrite ih_val_subst by (auto; lia). f_equal. apply IH. lia.
Qed.

(** The right side of the ι-rule commutes with substitution, for a
    branch for each constructor and as many arguments as it takes. *)
Lemma iota_rhs_subst ps P bs k c xs (σ : nat -> term) :
  length ps = length (d_pars D) -> ctor_scoped (length (d_pars D)) c ->
  k < length bs -> length (c_args c) + length (c_recs c) <= length xs ->
  subst1 σ (iota_rhs d ps P bs k c xs) =
  iota_rhs d (map (subst1 σ) ps) (subst1 σ P) (map (subst1 σ) bs) k c
    (map (subst1 σ) xs).
Proof.
  intros Hps (_ & Hrecs & _) Hk Hxs. unfold iota_rhs, ih_vals.
  rewrite apps_subst, nth_subst, map_app by exact Hk. f_equal. f_equal.
  apply ih_vals_subst_gen; auto. lia.
Qed.
End Decl.

End Laws.

Section Examples.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
  `{Prod : HasProd term} `{App : HasApp term} `{El : HasEl term}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}
  {FLaws : FamilyLaws (Ind := Ind) (Con := Con) (Elim := Elim)}.
(** The natural numbers as the family 0: the successor's branch takes
    the predecessor, the induction hypothesis, the motive at the
    predecessor, and returns the motive at its successor. *)
Example nat_succ_branch_ty (P : term) :
  let N := {| d_pars := []; d_idx := [];
              d_ctors := [{| c_args := []; c_recs := []; c_ret := [] |};
                          {| c_args := []; c_recs := [(None, [])]; c_ret := [] |}] |} in
  branch_ty 0 N [] P 1 {| c_args := []; c_recs := [(None, [])]; c_ret := [] |} =
  Prod (Ind 0 [] [])
    (Prod (El (App (lift_by 1 P) (ids 0)))
       (El (App (lift_by 2 P) (Con 0 1 [] [ids 1])))).
Proof.
  cbn -[lift_by inst]. rewrite lift_by_0, subst_inst_nil, lift_by_ids. reflexivity.
Qed.

End Examples.
