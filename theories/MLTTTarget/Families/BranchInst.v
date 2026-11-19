(** The entries and the codomain of the branch's telescope
    (BranchTele.v) instantiated by the motive, the parameters and a
    prefix, generic over the terms: an argument's type, without the
    motive ([branch_inst_arg]); the family at a recursive argument's
    indices ([branch_inst_fin], under a binder for an infinitary one,
    [branch_inst_inf]); the motive at those indices and at the
    argument, for an induction hypothesis ([branch_inst_ih_fin],
    applied for an infinitary one, [branch_inst_ih_inf]); and the
    motive at the constructor's return indices and at the constructor
    applied, for the codomain ([branch_inst_cod]). Before them, a term
    and a renaming substituted after a lift by one
    ([lift1_subst_scons]) and after an instance under one binder
    ([upn1_inst_scons]). Part (i6b3b) of
    docs/plans/d5-families.md.

    Source: Written here, for the branch types of Families/Schema.v.

    System: MLTTTarget (row D5-Ind). Layer: syntax.

    License: MIT. *)


From Stdlib Require Import List Lia.
From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws Lifts.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws MotiveInst BranchTele.
Import UnscopedNotations.

(** * The branch type's entries instantiated *)

Section BranchTy.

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

(** Substituting the variable [a] and a renaming [ξ] after lifting by
    one, and after instantiating under one binder. *)
Lemma lift1_subst_scons (a p : term) (ξ : nat -> nat) : (lift_by 1 p)[a .: ξ >> ids] = p⟨ξ⟩.
Proof.
  rewrite lift_by_as_subst, subst_comp, ren_as_subst; apply subst_ext; intros i; unfold funcomp.
  rewrite subst_var; reflexivity.
Qed.

Lemma upn1_inst_scons L (a : term) (ξ : nat -> nat) t : scoped (S (length L)) t ->
  t[upn_subst 1 (inst L)][a .: ξ >> ids] = t[inst (map (ren1 ξ) L ++ a :: nil)].
Proof.
  intros st; rewrite subst_comp; apply st; intros [|i] hi; unfold funcomp, inst; rewrite inst_from_snoc.
  - rewrite upn_subst_low by lia; rewrite subst_var; reflexivity.
  - change (S i) with (1 + i); rewrite upn_subst_high, (lift1_subst_scons a _ ξ : (lift_by 1 _)[a .: (fun x => ids (ξ x))] = _); cbn [scons Nat.add].
    rewrite ren_as_subst, (inst_from_subst 0 0 (ξ >> ids) L i) by (cbn in hi; lia).
    f_equal; apply map_ext; intros u; symmetry; apply ren_as_subst.
Qed.

Variables (d : nat) (D : decl term).

Local Notation np := (length (d_pars D)).

(** An argument's type instantiated with the motive is instantiated
    without it. *)
Lemma branch_inst_arg c ps P xs T : ctor_scoped np c -> length ps = np ->
  nth_error (c_args c) (length xs) = Some T ->
  subst1 (inst (P :: ps ++ xs)) T = subst1 (inst (ps ++ xs)) T.
Proof.
  intros (ha & _) hp h; apply subst_inst_cons.
  replace (length (ps ++ xs)) with (length xs + np) by (rewrite length_app; lia).
  exact (tele_scoped_nth _ _ _ _ ha h).
Qed.

(** A finitary recursive argument's type instantiated: the family at
    its indices. *)
Lemma branch_inst_fin c ps P xs ix r : ctor_scoped np c -> length ps = np ->
  nth_error (c_recs c) r = Some (None, ix) -> length xs = length (c_args c) + r ->
  subst1 (inst (P :: ps ++ xs)) (lift_by r (rec_ty d D (length (c_args c)) (None, ix))) =
  Ind d ps (map (subst1 (inst (ps ++ firstn (length (c_args c)) xs))) ix).
Proof.
  intros (_ & hr & _) hp h hx; set (n := length (c_args c)) in *.
  pose proof (proj1 (Forall_forall _ _) hr _ (nth_error_In _ _ h)) as hra.
  rewrite subst_inst_cons.
  2:{ replace (length (ps ++ xs)) with (r + (n + np)) by (rewrite length_app; lia).
      apply scoped_lift_by, rec_ty_scoped; exact hra. }
  rewrite (inst_lift_firstn ps xs n r _ hx); cbn [rec_ty]; rewrite Ind_subst, map_map; f_equal.
  assert (hf : length (firstn n xs) = n) by (rewrite length_firstn; lia).
  rewrite (map_ext (fun t => subst1 (inst (ps ++ firstn n xs)) (lift_by n t)) (subst1 (inst ps)))
    by (intros t; rewrite <- (inst_app_lift ps (firstn n xs) t), hf; reflexivity).
  rewrite <- hp; exact (inst_vars nil ps).
Qed.

(** An infinitary recursive argument's type instantiated: a function
    from its domain into the family at its indices. *)
Lemma branch_inst_inf c ps P xs A ix r : ctor_scoped np c -> length ps = np ->
  nth_error (c_recs c) r = Some (Some A, ix) -> length xs = length (c_args c) + r ->
  subst1 (inst (P :: ps ++ xs)) (lift_by r (rec_ty d D (length (c_args c)) (Some A, ix))) =
  Prod (subst1 (inst (ps ++ firstn (length (c_args c)) xs)) A)
    (Ind d (map (lift_by 1) ps)
       (map (subst1 (upn_subst 1 (inst (ps ++ firstn (length (c_args c)) xs)))) ix)).
Proof.
  intros (_ & hr & _) hp h hx; set (n := length (c_args c)) in *.
  pose proof (proj1 (Forall_forall _ _) hr _ (nth_error_In _ _ h)) as hra.
  rewrite subst_inst_cons.
  2:{ replace (length (ps ++ xs)) with (r + (n + np)) by (rewrite length_app; lia).
      apply scoped_lift_by, rec_ty_scoped; exact hra. }
  rewrite (inst_lift_firstn ps xs n r _ hx); cbn [rec_ty].
  rewrite Prod_subst, up_subst_eq.
  change (up_subst (inst (ps ++ firstn n xs))) with (upn_subst 1 (inst (ps ++ firstn n xs))).
  rewrite Ind_subst, map_map; do 2 f_equal.
  assert (hf : length (firstn n xs) = n) by (rewrite length_firstn; lia).
  rewrite (map_ext (fun t => subst1 (upn_subst 1 (inst (ps ++ firstn n xs))) (lift_by (S n) t))
    (fun t => lift_by 1 (subst1 (inst ps) t))).
  2:{ intros t; change (S n) with (1 + n); rewrite <- lift_by_add, lift_by_upn.
      rewrite <- (inst_app_lift ps (firstn n xs) t), hf; reflexivity. }
  rewrite <- (map_map (subst1 (inst ps)) (lift_by 1)); f_equal.
  rewrite <- hp; exact (inst_vars nil ps).
Qed.

(** The motive, past the parameters and [xs]. *)
Lemma inst_motive ps P xs a : length ps = np -> a = length xs ->
  subst1 (inst (P :: ps ++ xs)) (lift_by a (ids np)) = P.
Proof.
  intros hp ->; rewrite lift_by_ids, subst_var.
  replace (length xs + np) with (length (ps ++ xs)) by (rewrite length_app; lia).
  apply inst_cons_top.
Qed.

(** An index of the motive's application, under [n] of [xs] and lifted
    past the other [w]. *)
Lemma inst_index ps P xs n w t : length ps = np -> length xs = n + w -> scoped (n + np) t ->
  subst1 (inst (P :: ps ++ xs)) (lift_by w (subst1 (upn_subst n (inst (vars np))) t)) =
  subst1 (inst (ps ++ firstn n xs)) t.
Proof.
  intros hp hx st; rewrite upn_inst_vars by exact st.
  change (P :: ps ++ xs) with ((P :: ps) ++ xs); rewrite (inst_lift_firstn (P :: ps) xs n w _ hx).
  change ((P :: ps) ++ firstn n xs) with (P :: ps ++ firstn n xs); apply subst_inst_cons.
  replace (length (ps ++ firstn n xs)) with (n + np) by (rewrite length_app, length_firstn; lia).
  exact st.
Qed.

(** The [i]-th of [xs] is the variable [length xs - S i]. *)
Lemma inst_arg ps P xs i : i < length xs ->
  inst (P :: ps ++ xs) (length xs - S i) = nth i xs fam_dflt.
Proof.
  intros h; change (P :: ps ++ xs) with ((P :: ps) ++ xs); unfold inst.
  rewrite inst_from_app_low by lia; f_equal; lia.
Qed.

(** A finitary induction hypothesis's type instantiated: the motive at
    the recursive argument's indices and at the argument. *)
Lemma branch_inst_ih_fin c ps P xs ix r : ctor_scoped np c -> length ps = np ->
  nth_error (c_recs c) r = Some (None, ix) ->
  length xs = length (c_args c) + length (c_recs c) + r ->
  subst1 (inst (P :: ps ++ xs))
    (ih_ty (vars np) (ids np) (length (c_args c)) (length (c_recs c)) r (None, ix)) =
  motive_at P (map (subst1 (inst (ps ++ firstn (length (c_args c)) xs))) ix)
    (nth (length (c_args c) + r) xs fam_dflt).
Proof.
  intros (_ & hr & _) hp h hx.
  set (n := length (c_args c)) in *; set (m := length (c_recs c)) in *.
  pose proof (proj1 (Forall_forall _ _) hr _ (nth_error_In _ _ h)) as hix; cbn in hix.
  assert (hrm : r < m) by (apply nth_error_Some; rewrite h; discriminate).
  unfold ih_ty; cbv zeta; rewrite motive_at_subst; f_equal.
  - apply inst_motive; [exact hp|lia].
  - rewrite map_map; apply map_ext_in; intros t ht.
    apply inst_index; [exact hp|lia|exact (proj1 (Forall_forall _ _) hix t ht)].
  - rewrite subst_var; replace (m - 1) with (length xs - S (n + r)) by lia.
    apply inst_arg; lia.
Qed.

(** An infinitary induction hypothesis's type instantiated: a function
    from the recursive argument's domain into the motive at its indices
    and at the argument applied. *)
Lemma branch_inst_ih_inf c ps P xs A ix r : ctor_scoped np c -> length ps = np ->
  nth_error (c_recs c) r = Some (Some A, ix) ->
  length xs = length (c_args c) + length (c_recs c) + r ->
  subst1 (inst (P :: ps ++ xs))
    (ih_ty (vars np) (ids np) (length (c_args c)) (length (c_recs c)) r (Some A, ix)) =
  Prod (subst1 (inst (ps ++ firstn (length (c_args c)) xs)) A)
    (motive_at (lift_by 1 P)
       (map (subst1 (upn_subst 1 (inst (ps ++ firstn (length (c_args c)) xs)))) ix)
       (App (lift_by 1 (nth (length (c_args c) + r) xs fam_dflt)) (ids 0))).
Proof.
  intros (_ & hr & _) hp h hx.
  set (n := length (c_args c)) in *; set (m := length (c_recs c)) in *.
  pose proof (proj1 (Forall_forall _ _) hr _ (nth_error_In _ _ h)) as (hA & hix); cbn in hix.
  assert (hrm : r < m) by (apply nth_error_Some; rewrite h; discriminate).
  unfold ih_ty; cbv zeta; rewrite Prod_subst, up_subst_eq.
  set (σ := inst (P :: ps ++ xs)).
  change (up_subst σ) with (upn_subst 1 σ).
  f_equal; [apply inst_index; [exact hp|lia|exact hA]|].
  rewrite motive_at_subst; f_equal.
  - change (S (n + (m + r))) with (1 + (n + (m + r))); rewrite <- lift_by_add, lift_by_upn.
    f_equal; apply inst_motive; [exact hp|lia].
  - rewrite map_map; apply map_ext_in; intros t ht.
    pose proof (proj1 (Forall_forall _ _) hix t ht) as st.
    rewrite upn_inst_vars by exact st.
    rewrite ren_as_subst, subst_comp; apply st; intros i hi; unfold funcomp; rewrite subst_var.
    destruct i as [|i]; [reflexivity|].
    transitivity (lift_by 1 (σ (m + r + i))); [exact (upn_subst_high 1 σ (m + r + i))|].
    transitivity (lift_by 1 (inst (ps ++ firstn n xs) i));
      [|symmetry; exact (upn_subst_high 1 (inst (ps ++ firstn n xs)) i)].
    f_equal; unfold σ; change (P :: ps ++ xs) with ((P :: ps) ++ xs).
    rewrite (inst_skip (P :: ps) xs n (m + r) i) by lia.
    change ((P :: ps) ++ firstn n xs) with ((P :: nil) ++ (ps ++ firstn n xs)).
    apply inst_app_low; rewrite length_app, length_firstn; lia.
  - rewrite App_subst, !subst_var; f_equal.
    replace m with (1 + (m - 1)) at 1 by lia; rewrite upn_subst_high; f_equal.
    unfold σ; replace (m - 1) with (length xs - S (n + r)) by lia; apply inst_arg; lia.
Qed.

(** The codomain instantiated: the motive at the constructor's return
    indices and at the constructor applied to the arguments. *)
Lemma branch_inst_cod c k ps P xs : ctor_scoped np c -> length ps = np ->
  length xs = length (c_args c) + (length (c_recs c) + length (c_recs c)) ->
  subst1 (inst (P :: ps ++ xs)) (branch_cod d D k c) =
  motive_at P (con_ret c ps xs)
    (Con d k ps (firstn (length (c_args c) + length (c_recs c)) xs)).
Proof.
  intros (_ & _ & hret) hp hx; unfold branch_cod, con_ret; cbv zeta.
  set (n := length (c_args c)) in *; set (m := length (c_recs c)) in *.
  rewrite motive_at_subst; f_equal.
  - apply inst_motive; [exact hp|lia].
  - rewrite map_map; apply map_ext_in; intros t ht.
    apply inst_index; [exact hp|lia|exact (proj1 (Forall_forall _ _) hret t ht)].
  - rewrite Con_subst, !map_map; f_equal.
    + rewrite (map_ext (fun t => subst1 (inst (P :: ps ++ xs)) (lift_by (n + (m + m)) t))
        (subst1 (inst (P :: ps)))).
      2:{ intros t; change (P :: ps ++ xs) with ((P :: ps) ++ xs); rewrite <- hx.
          apply inst_app_lift. }
      rewrite <- hp; exact (inst_vars (P :: nil) ps).
    + rewrite (map_ext (fun t => subst1 (inst (P :: ps ++ xs)) (lift_by m t))
        (subst1 (inst ((P :: ps) ++ firstn (n + m) xs)))).
      2:{ intros t; change (P :: ps ++ xs) with ((P :: ps) ++ xs).
          apply inst_lift_firstn; lia. }
      assert (hf : length (firstn (n + m) xs) = n + m) by (rewrite length_firstn; lia).
      pose proof (inst_vars (P :: ps) (firstn (n + m) xs)) as e; rewrite hf in e; exact e.
Qed.

End BranchTy.
