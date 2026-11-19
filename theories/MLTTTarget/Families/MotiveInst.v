(** The instantiation of a telescope's variables by the parameters
    and the prefixes of D5-Ind's logical relation, and the motive's type
    as an instance, generic over the terms: past a list appended to the
    instances, a variable is instantiated by the list before it, below,
    by an entry of the list ([inst_from_app_high], [inst_from_app_low]);
    a telescope's variables instantiated are the instances
    ([inst_vars]); an instance renamed is the renamed list's
    ([ren_inst_lt]); and the motive's type at parameters [ps] is the
    iterated Π-type of the index telescope and a codomain under the
    parameters and the indices ([motive_cod]), instantiated by [ps]
    ([motive_ty_inst]), so that LogRelApps.v's [ProdsRed_red] applies
    to it (docs/plans/d5-families.md, part (i6b2)).

    Source: Written here, for the schema of Families/Schema.v and the
    instantiations [inst_at] of Families/LogRelInd.v.

    System: MLTTTarget (row D5-Ind). Layer: syntax.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws.

(** * Instantiations of telescopes *)

Section Inst.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}.

(** The variables past [ts] are those of [pre]. *)
Lemma inst_from_app_high k pre ts i :
  inst_from k (pre ++ ts) (length ts + i) = inst_from k pre i.
Proof.
  revert i; induction ts as [|t ts IH] using rev_ind; intros i; [now rewrite app_nil_r|].
  rewrite app_assoc, inst_from_snoc, length_app; cbn [length].
  replace (length ts + 1 + i) with (S (length ts + i)) by lia.
  exact (IH i).
Qed.

(** The variables below [length ts] are the entries of [ts], the last
    for the variable 0. *)
Lemma inst_from_app_low k pre ts i : i < length ts ->
  inst_from k (pre ++ ts) i = nth (length ts - S i) ts fam_dflt.
Proof.
  revert i; induction ts as [|t ts IH] using rev_ind; intros i hi; cbn in hi; [lia|].
  rewrite app_assoc, inst_from_snoc; rewrite length_app in hi; cbn in hi.
  destruct i as [|i]; cbn [scons].
  - rewrite length_app; cbn [length].
    replace (length ts + 1 - 1) with (length ts) by lia.
    now rewrite nth_middle.
  - rewrite IH by lia. rewrite length_app; cbn [length].
    rewrite app_nth1 by lia. f_equal; lia.
Qed.

(** The telescope's variables, instantiated, are the instances. *)
Lemma inst_vars pre ts : map (subst1 (inst (pre ++ ts))) (vars (length ts)) = ts.
Proof.
  unfold vars.
  apply (nth_ext _ _ fam_dflt fam_dflt); [now rewrite !length_map, length_seq|].
  intros n hn; rewrite !length_map, length_seq in hn.
  rewrite (nth_indep _ fam_dflt (subst1 (inst (pre ++ ts)) fam_dflt))
    by now rewrite !length_map, length_seq.
  rewrite map_nth, (nth_indep _ fam_dflt (ids (length ts - S 0)))
    by now rewrite length_map, length_seq.
  rewrite (map_nth (fun i => ids (length ts - S i))), seq_nth by exact hn.
  rewrite subst_var; unfold inst; rewrite inst_from_app_low by lia.
  f_equal; lia.
Qed.

(** A term lifted over [ts], instantiated by [pre ++ ts], is
    instantiated by [pre]. *)
Lemma inst_app_lift pre ts t :
  subst1 (inst (pre ++ ts)) (lift_by (length ts) t) = subst1 (inst pre) t.
Proof.
  rewrite lift_by_as_subst, subst_comp; apply subst_ext; intros i.
  unfold funcomp; rewrite subst_var; exact (inst_from_app_high 0 pre ts i).
Qed.

(** An instance renamed, below the length of the instances. *)
Lemma ren_inst_lt (ξ : nat -> nat) L i : i < length L ->
  ren1 ξ (inst L i) = inst (map (ren1 ξ) L) i.
Proof.
  intros h; rewrite ren_as_subst.
  rewrite (map_ext (ren1 ξ) (subst1 (funcomp ids ξ)) (fun u => ren_as_subst ξ u)).
  exact (inst_from_subst 0 0 _ L i h).
Qed.

(** The [k]-th entry of a telescope over [n] variables lives under
    [k + n]. *)
Lemma tele_scoped_nth n I k A : tele_scoped n I -> nth_error I k = Some A ->
  scoped (k + n) A.
Proof.
  revert n k; induction I as [|B I IH]; intros n [|k] hI hk; cbn in *; try discriminate.
  - injection hk as <-; exact (proj1 hI).
  - replace (S (k + n)) with (k + S n) by lia; exact (IH _ _ (proj2 hI) hk).
Qed.

End Inst.

(** * The motive's type as an instance *)

Section MotiveTy.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
  `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
  `{Sort : HasSort term}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
  {SoLaws : FormerLaws (Sort := Sort)}
  {FLaws : FamilyLaws (Ind := Ind) (Con := Con) (Elim := Elim)}.

Variables (d : nat) (D : decl term).

Local Notation np := (length (d_pars D)).
Local Notation ni := (length (d_idx D)).

(** The motive's last domain, the family at the indices, under the
    parameters and the indices. *)
Definition motive_dom : term := Ind d (map (lift_by ni) (vars np)) (vars ni).

(** The motive's codomain, under the parameters and the indices. *)
Definition motive_cod (m : nat) : term := Prod motive_dom (Sort m).

Lemma scoped_motive_cod m : scoped (ni + np) (motive_cod m).
Proof.
  apply scoped_Prod; [apply scoped_Ind|].
  - apply Forall_map; refine (Forall_impl _ _ (Forall_vars np np (le_n _))).
    intros t ht; exact (scoped_lift_by ni np t ht).
  - apply Forall_vars; lia.
  - intros σ τ _; now rewrite !Sort_subst.
Qed.

(** The last domain at the parameters [pre] and the indices [is]. *)
Lemma motive_dom_inst pre is : length pre = np -> length is = ni ->
  subst1 (inst (pre ++ is)) motive_dom = Ind d pre is.
Proof.
  intros hp hi; unfold motive_dom; rewrite Ind_subst, map_map; f_equal.
  - rewrite (map_ext (fun t => subst1 (inst (pre ++ is)) (lift_by ni t)) (subst1 (inst pre)))
      by (intros t; rewrite <- hi; apply inst_app_lift).
    rewrite <- hp; exact (inst_vars nil pre).
  - rewrite <- hi; exact (inst_vars pre is).
Qed.

(** The codomain at the parameters [pre] and the indices [is]. *)
Lemma motive_cod_inst m pre is : length pre = np -> length is = ni ->
  subst1 (inst (pre ++ is)) (motive_cod m) = Prod (Ind d pre is) (Sort m).
Proof.
  intros hp hi; unfold motive_cod.
  rewrite Prod_subst, Sort_subst, motive_dom_inst by assumption; reflexivity.
Qed.

(** The motive's type at the parameters [ps]: the iterated Π-type of
    the index telescope and the codomain, instantiated by [ps]. *)
Lemma motive_ty_inst ps m : length ps = np ->
  motive_ty d D ps m = subst1 (inst ps) (Pis (d_idx D) (motive_cod m)).
Proof.
  intros hp; rewrite Pis_subst; unfold motive_ty, motive_cod, motive_dom; f_equal.
  rewrite Prod_subst, Ind_subst, Sort_subst, map_map; do 2 f_equal.
  - rewrite (map_ext (fun t => subst1 (upn_subst ni (inst ps)) (lift_by ni t))
      (fun t => lift_by ni (subst1 (inst ps) t))) by (intros t; apply lift_by_upn).
    rewrite <- (map_map (subst1 (inst ps)) (lift_by ni)).
    f_equal; rewrite <- hp; symmetry; exact (inst_vars nil ps).
  - unfold vars; rewrite map_map; apply map_ext_in; intros i hi%in_seq.
    rewrite subst_var; symmetry; apply upn_subst_low; lia.
Qed.

End MotiveTy.
