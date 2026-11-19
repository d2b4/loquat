(** The branch types' telescope of D5-Ind's eliminator at related
    parameters and motives, for the logical relation of D5-Ind, generic
    over the terms and over the relation, in D5's form
    (Families/LogRelApps.v): Prop-valued, at numbered levels, its rules
    for Π types and weakening hypotheses. The telescope
    (BranchTele.v's [branch_tele]) is related entry by entry at each
    entry's instance on the left ([branch_rel]), as LogRelMotive.v's
    [tele_red] asks, along weakenings ([branch_rel_wk]); its prefix of
    non-recursive arguments is then related at the constructor's
    argument relation of the family's case ([branch_rel_args]); and
    each entry before the induction hypotheses is reducible at related
    prefixes ([branch_ent_red]): an argument's type by the case's
    premise on arguments, a finitary recursive argument's, the family
    at its indices, by the family's formers at related indices, and an
    infinitary one's, a Π type, by the Π rule, its domain's premise and
    the indices' relation under a related argument. The case's premises
    (LogRelInd.v's [IndRedAdequate]) are hypotheses at the relation's
    types. Part (i6b3c2a) of docs/plans/d5-families.md.

    Source: Written here, for the branch types of Families/Schema.v,
    over LogRelMotive.v's [ent_at] and BranchInst.v's instances.

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws
  Lifts RawWeakening WellWeakening.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws LogRelTele LogRelInd
  LogRelIndWk LogRelMotive LogRelMotiveApp MotiveInst BranchTele BranchInst BranchScoped.
Import UnscopedNotations.

Section Branch.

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
  `{ta : tag} `{!WfContext term ta}.

Variables (RedTyEq : nat -> list term -> term -> term -> Prop)
  (RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop) (l : nat).

Hypothesis tm_wk : forall {Γ Δ} (ρ : Δ ≤ Γ) {t t' A}, [|- Δ] ->
  RedTmEq l Γ t t' A A -> RedTmEq l Δ t⟨ρ⟩ t'⟨ρ⟩ A⟨ρ⟩ A⟨ρ⟩.

Variables (d : nat) (D : decl term) (c : ctor term).

Local Notation np := (length (d_pars D)).
Local Notation n := (length (c_args c)).

Hypothesis hc : ctor_scoped np c.

Variables (Γ : list term) (psL psR : list term) (PL PR : term).

Hypothesis lenL : length psL = np.
Hypothesis lenR : length psR = np.

(** * The branch telescope's relation *)

Definition branch_rel : TeleRel Γ :=
  fun Δ ρ xs xs' a b => forall T, nth_error (branch_tele d D c) (length xs) = Some T ->
    RedTmEq l Δ a b T[inst_at ρ (PL :: psL) xs] T[inst_at ρ (PL :: psL) xs].

Lemma branch_rel_wk Δ Δ' (ρ : Δ ≤ Γ) (ρ' : Δ' ≤ Δ) xs xs' : [|- Δ'] ->
  PreRel branch_rel ρ xs xs' -> PreRel branch_rel (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs').
Proof.
  intros wfΔ'; apply PreRel_map; intros ts us t u _ h T hT.
  rewrite length_map in hT; specialize (h T hT).
  pose proof (tele_scoped_nth _ _ _ _ (branch_tele_scoped d D c hc) hT) as sT.
  pose proof (tm_wk ρ' wfΔ' h) as h'.
  assert (sT' : scoped (length ts + length (PL :: psL)) T)
    by (cbn [length]; rewrite lenL; exact sT).
  rewrite (ent_at Γ (PL :: psL) ρ ρ' (PL :: psL) ts T _ sT' eq_refl (fun _ _ => eq_refl)) in h'.
  exact h'.
Qed.

Lemma PreRel_firstn {Δ} (R : TeleRel Γ) (ρ : Δ ≤ Γ) xs xs' j : PreRel R ρ xs xs' -> j <= length xs ->
  PreRel R ρ (firstn j xs) (firstn j xs').
Proof.
  intros h hj; destruct (Nat.lt_ge_cases j (length xs)) as [lt|ge];
    [exact (proj1 (PreRel_nth R ρ xs xs' h j lt))|].
  pose proof (PreRel_length R ρ xs xs' h) as e.
  rewrite !firstn_all2 by lia; exact h.
Qed.

Lemma branch_tele_arg j T : nth_error (c_args c) j = Some T -> nth_error (branch_tele d D c) j = Some T.
Proof.
  intros h; pose proof (nth_error_Some (c_args c) j) as e; rewrite h in e.
  assert (hj : j < n) by (apply e; discriminate).
  unfold branch_tele, arg_tele; cbv zeta; rewrite <- app_assoc, nth_error_app1 by exact hj; exact h.
Qed.

(** * The non-recursive arguments *)

Variable RA : TeleRel Γ.

Hypothesis argRel : forall Δ (ρ : Δ ≤ Γ) xs xs' T a b, [|- Δ] -> PreRel RA ρ xs xs' ->
  nth_error (c_args c) (length xs) = Some T ->
  RedTmEq l Δ a b T[inst_at ρ psL xs] T[inst_at ρ psL xs] -> RA Δ ρ xs xs' a b.

Hypothesis argRed : forall Δ (ρ : Δ ≤ Γ) xs xs' T, [|- Δ] -> PreRel RA ρ xs xs' ->
  nth_error (c_args c) (length xs) = Some T ->
  RedTyEq l Δ T[inst_at ρ psL xs] T[inst_at ρ psR xs'].

Lemma inst_at_cons {Δ} (ρ : Δ ≤ Γ) P ps xs : inst_at ρ (P :: ps) xs = inst (P⟨ρ⟩ :: map (ren1 ρ) ps ++ xs).
Proof. reflexivity. Qed.

Lemma branch_rel_args Δ (ρ : Δ ≤ Γ) xs xs' : [|- Δ] -> PreRel branch_rel ρ xs xs' -> length xs <= n ->
  PreRel RA ρ xs xs'.
Proof.
  intros wfΔ h hn; refine (PreRel_both branch_rel RA ρ n _ xs xs' h hn).
  intros ts us hl _ hA t u r.
  destruct (nth_error (c_args c) (length ts)) as [T|] eqn:eT; [|apply nth_error_None in eT; lia].
  apply (argRel Δ ρ ts us T t u wfΔ hA eT).
  specialize (r T (branch_tele_arg _ _ eT)); rewrite inst_at_cons in r.
  rewrite (branch_inst_arg D c (map (ren1 ρ) psL) PL⟨ρ⟩ ts T hc) in r
    by (rewrite ?length_map; assumption).
  exact r.
Qed.

Lemma branch_ent_arg Δ (ρ : Δ ≤ Γ) xs xs' T : [|- Δ] -> PreRel branch_rel ρ xs xs' ->
  nth_error (c_args c) (length xs) = Some T ->
  RedTyEq l Δ T[inst_at ρ (PL :: psL) xs] T[inst_at ρ (PR :: psR) xs'].
Proof.
  intros wfΔ h eT; pose proof (PreRel_length _ ρ xs xs' h) as e.
  assert (hn : length xs < n) by (apply nth_error_Some; congruence).
  rewrite !inst_at_cons.
  rewrite (branch_inst_arg D c (map (ren1 ρ) psL) PL⟨ρ⟩ xs T hc), (branch_inst_arg D c (map (ren1 ρ) psR) PR⟨ρ⟩ xs' T hc)
    by (rewrite ?length_map, <- ?e; assumption).
  exact (argRed Δ ρ xs xs' T wfΔ (branch_rel_args Δ ρ xs xs' wfΔ h ltac:(lia)) eT).
Qed.

(** * The finitary recursive arguments *)

Variable RI : TeleRel Γ.

Hypothesis recLen : forall r o ix, nth_error (c_recs c) r = Some (o, ix) -> length ix = length (d_idx D).

Hypothesis finIdxRel : forall r ix Δ (ρ : Δ ≤ Γ) xs xs', nth_error (c_recs c) r = Some (None, ix) ->
  [|- Δ] -> PreRel RA ρ xs xs' -> length xs = n ->
  PreRel RI ρ (map (subst1 (inst_at ρ psL xs)) ix) (map (subst1 (inst_at ρ psR xs')) ix).

Hypothesis indRed : forall Δ (ρ : Δ ≤ Γ) is is', [|- Δ] -> PreRel RI ρ is is' ->
  length is = length (d_idx D) ->
  RedTyEq l Δ (Ind d (map (ren1 ρ) psL) is) (Ind d (map (ren1 ρ) psR) is').

Lemma branch_rel_argsn Δ (ρ : Δ ≤ Γ) xs xs' : [|- Δ] -> PreRel branch_rel ρ xs xs' -> n <= length xs ->
  PreRel RA ρ (firstn n xs) (firstn n xs').
Proof.
  intros wfΔ h hn; apply (branch_rel_args Δ ρ); [exact wfΔ| |rewrite length_firstn; lia].
  exact (PreRel_firstn _ ρ xs xs' n h hn).
Qed.

Lemma branch_ent_fin Δ (ρ : Δ ≤ Γ) xs xs' r ix : [|- Δ] -> PreRel branch_rel ρ xs xs' ->
  nth_error (c_recs c) r = Some (None, ix) -> length xs = n + r ->
  RedTyEq l Δ (lift_by r (rec_ty d D n (None, ix)))[inst_at ρ (PL :: psL) xs]
    (lift_by r (rec_ty d D n (None, ix)))[inst_at ρ (PR :: psR) xs'].
Proof.
  intros wfΔ h er hl; pose proof (PreRel_length _ ρ xs xs' h) as e.
  rewrite !inst_at_cons.
  rewrite (branch_inst_fin d D c (map (ren1 ρ) psL) PL⟨ρ⟩ xs ix r hc),
    (branch_inst_fin d D c (map (ren1 ρ) psR) PR⟨ρ⟩ xs' ix r hc) by (rewrite ?length_map, <- ?e; assumption).
  apply (indRed Δ ρ _ _ wfΔ).
  - exact (finIdxRel r ix Δ ρ _ _ er wfΔ (branch_rel_argsn Δ ρ xs xs' wfΔ h ltac:(lia))
      ltac:(rewrite length_firstn; lia)).
  - rewrite length_map; exact (recLen r None ix er).
Qed.

(** * The infinitary recursive arguments *)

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

Lemma rec_inf_scoped r A ix : nth_error (c_recs c) r = Some (Some A, ix) ->
  scoped (n + np) A /\ Forall (scoped (S (n + np))) ix.
Proof.
  intros er; destruct hc as (_ & hr & _).
  exact (proj1 (Forall_forall _ _) hr _ (nth_error_In _ _ er)).
Qed.

Lemma inf_cod {Δ Δ'} (ρ : Δ ≤ Γ) (ρ' : Δ' ≤ Δ) ps xs ix (a : term) : length ps = np -> length xs = n ->
  Forall (scoped (S (n + np))) ix ->
  (Ind d (map (lift_by 1) (map (ren1 ρ) ps)) (map (subst1 (upn_subst 1 (inst (map (ren1 ρ) ps ++ xs)))) ix))
    [a .: ρ' >> ids] =
  Ind d (map (ren1 (ρ' ∘w ρ)) ps) (map (subst1 (inst_at (ρ' ∘w ρ) ps (map (ren1 ρ') xs ++ a :: nil))) ix).
Proof.
  intros hp hx six; rewrite Ind_subst, !map_map; f_equal.
  - rewrite <- map_wk_comp, map_map; apply map_ext; intros p; apply lift1_subst_scons.
  - apply map_ext_in; intros t ht; rewrite upn1_inst_scons.
    + unfold inst_at; rewrite map_app, <- (map_wk_comp ρ ρ' ps), <- app_assoc; reflexivity.
    + rewrite length_app, length_map, hp, hx, Nat.add_comm; exact (proj1 (Forall_forall _ _) six t ht).
Qed.

Hypothesis ty_prod : forall {l Γ F F' G G'}, [|- Γ] ->
  (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RedTyEq l Δ F⟨ρ⟩ F'⟨ρ⟩) ->
  (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
    RedTyEq l Δ G[a .: (ρ >> ids)] G'[b .: (ρ >> ids)]) ->
  RedTyEq l Γ (Prod F G) (Prod F' G').

Variable RD : nat -> TeleRel Γ.

Hypothesis domRed : forall r A ix Δ (ρ : Δ ≤ Γ) xs xs', nth_error (c_recs c) r = Some (Some A, ix) ->
  [|- Δ] -> PreRel RA ρ xs xs' -> length xs = n ->
  RedTyEq l Δ A[inst_at ρ psL xs] A[inst_at ρ psR xs'].

Hypothesis domRel : forall r A ix Δ (ρ : Δ ≤ Γ) xs xs' a b, nth_error (c_recs c) r = Some (Some A, ix) ->
  [|- Δ] -> PreRel RA ρ xs xs' -> length xs = n ->
  RedTmEq l Δ a b A[inst_at ρ psL xs] A[inst_at ρ psL xs] -> RD r Δ ρ xs xs' a b.

Hypothesis infIdxRel : forall r A ix Δ (ρ : Δ ≤ Γ) xs xs' a a', nth_error (c_recs c) r = Some (Some A, ix) ->
  [|- Δ] -> PreRel RA ρ xs xs' -> length xs = n -> RD r Δ ρ xs xs' a a' ->
  PreRel RI ρ (map (subst1 (inst_at ρ psL (xs ++ a :: nil))) ix)
    (map (subst1 (inst_at ρ psR (xs' ++ a' :: nil))) ix).

Lemma branch_ent_inf Δ (ρ : Δ ≤ Γ) xs xs' r A ix : [|- Δ] -> PreRel branch_rel ρ xs xs' ->
  nth_error (c_recs c) r = Some (Some A, ix) -> length xs = n + r ->
  RedTyEq l Δ (lift_by r (rec_ty d D n (Some A, ix)))[inst_at ρ (PL :: psL) xs]
    (lift_by r (rec_ty d D n (Some A, ix)))[inst_at ρ (PR :: psR) xs'].
Proof.
  intros wfΔ h er hl; pose proof (PreRel_length _ ρ xs xs' h) as e.
  destruct (rec_inf_scoped r A ix er) as (sA & six).
  rewrite !inst_at_cons.
  rewrite (branch_inst_inf d D c (map (ren1 ρ) psL) PL⟨ρ⟩ xs A ix r hc),
    (branch_inst_inf d D c (map (ren1 ρ) psR) PR⟨ρ⟩ xs' A ix r hc) by (rewrite ?length_map, <- ?e; assumption).
  set (xsn := firstn n xs); set (xsn' := firstn n xs').
  assert (hx : length xsn = n) by (unfold xsn; rewrite length_firstn; lia).
  assert (hx' : length xsn' = n) by (unfold xsn'; rewrite length_firstn; lia).
  assert (hW : forall Δ' (ρ' : Δ' ≤ Δ), [|- Δ'] ->
      PreRel RA (ρ' ∘w ρ) (map (ren1 ρ') xsn) (map (ren1 ρ') xsn')).
  { intros Δ' ρ' wfΔ'; unfold xsn, xsn'; rewrite <- !firstn_map.
    apply branch_rel_argsn; [exact wfΔ'|exact (branch_rel_wk Δ Δ' ρ ρ' xs xs' wfΔ' h)|].
    rewrite length_map; lia. }
  assert (eA : forall Δ' (ρ' : Δ' ≤ Δ) ps ys, length ps = np -> length ys = n ->
      A[inst (map (ren1 ρ) ps ++ ys)]⟨ρ'⟩ = A[inst_at (ρ' ∘w ρ) ps (map (ren1 ρ') ys)]).
  { intros Δ' ρ' ps ys hp hy.
    refine (ent_at Γ ps ρ ρ' ps ys A _ _ eq_refl (fun _ _ => eq_refl)).
    rewrite hp, hy; exact sA. }
  apply (ty_prod wfΔ).
  - intros Δ' ρ' wfΔ'; rewrite (eA Δ' ρ' psL xsn lenL hx), (eA Δ' ρ' psR xsn' lenR hx').
    exact (domRed r A ix Δ' (ρ' ∘w ρ) _ _ er wfΔ' (hW Δ' ρ' wfΔ') ltac:(rewrite length_map; exact hx)).
  - intros Δ' a b ρ' wfΔ' hab; rewrite (eA Δ' ρ' psL xsn lenL hx) in hab.
    pose proof (domRel r A ix Δ' (ρ' ∘w ρ) _ _ a b er wfΔ' (hW Δ' ρ' wfΔ')
      ltac:(rewrite length_map; exact hx) hab) as hRD.
    rewrite (inf_cod ρ ρ' psL xsn ix a lenL hx six), (inf_cod ρ ρ' psR xsn' ix b lenR hx' six).
    apply (indRed Δ' (ρ' ∘w ρ) _ _ wfΔ').
    + exact (infIdxRel r A ix Δ' (ρ' ∘w ρ) _ _ a b er wfΔ' (hW Δ' ρ' wfΔ')
        ltac:(rewrite length_map; exact hx) hRD).
    + rewrite length_map; exact (recLen r (Some A) ix er).
Qed.

(** * The entries up to the induction hypotheses *)

(** Each entry of the branch telescope before the induction
    hypotheses, an argument's type or a recursive argument's, is
    reducible at related prefixes. *)
Theorem branch_ent_red Δ (ρ : Δ ≤ Γ) xs xs' T : [|- Δ] -> PreRel branch_rel ρ xs xs' ->
  nth_error (branch_tele d D c) (length xs) = Some T -> length xs < n + length (c_recs c) ->
  RedTyEq l Δ T[inst_at ρ (PL :: psL) xs] T[inst_at ρ (PR :: psR) xs'].
Proof.
  intros wfΔ h eT hl.
  destruct (branch_tele_cases d D c (length xs) T eT) as [ha|[(r & ra & hj & er & ->)|(r & ra & hj & _)]].
  - exact (branch_ent_arg Δ ρ xs xs' T wfΔ h ha).
  - destruct ra as [[A|] ix].
    + exact (branch_ent_inf Δ ρ xs xs' r A ix wfΔ h er hj).
    + exact (branch_ent_fin Δ ρ xs xs' r ix wfΔ h er hj).
  - lia.
Qed.

(** * Examples *)

(** Two terms equal at the first entry's instance on the left are
    related along the prefix of one entry. *)
Example branch_rel_one Δ (ρ : Δ ≤ Γ) T a b : nth_error (branch_tele d D c) 0 = Some T ->
  RedTmEq l Δ a b T[inst_at ρ (PL :: psL) nil] T[inst_at ρ (PL :: psL) nil] ->
  PreRel branch_rel ρ (a :: nil) (b :: nil).
Proof.
  intros eT h; apply PreRel_one; intros T' eT'; cbn [length] in eT'; rewrite eT in eT'.
  injection eT' as <-; exact h.
Qed.

End Branch.
