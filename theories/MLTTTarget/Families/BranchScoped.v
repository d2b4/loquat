(** The scoping of the branch's telescope and codomain (BranchTele.v)
    under the motive and the parameters, generic over the terms: an
    induction hypothesis's type lives under the motive, the
    parameters, the constructor's arguments and the hypotheses before
    it ([ih_ty_scoped]); so the telescope's [j]-th entry lives under
    the motive, the parameters and the [j] entries before it
    ([branch_tele_scoped]), and the codomain under them all
    ([branch_cod_scoped]), as LogRelMotive.v's [tele_red] asks of the
    telescope and the codomain it is given; and a constructor's
    infinitary recursive argument has its domain under the arguments
    and the parameters, its indices under one more variable
    ([rec_inf_scoped]). Part (i6b3c1) of docs/plans/d5-families.md.

    Source: Written here, for the branch types of Families/Schema.v.

    System: MLTTTarget (row D5-Ind). Layer: syntax.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws Lifts.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws BranchTele.


Section BranchScoped.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
  `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term}
  `{App : HasApp term} `{El : HasEl term}
  `{Lift : HasLift term}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
  {ElLaws : LiftLaws (Lift := Lift) (El := El)}
  {FLaws : FamilyLaws (Ind := Ind) (Con := Con) (Elim := Elim)}.

(** ** Scoping of the formers *)

Lemma scoped_ren k k' (ξ : nat -> nat) (t : term) :
  (forall i, i < k -> ξ i < k') -> scoped k t -> scoped k' (ren1 ξ t).
Proof.
  intros hξ ht σ τ h; rewrite !ren_as_subst, !subst_comp; apply ht.
  intros i hi; unfold funcomp; rewrite !subst_var; apply h, hξ, hi.
Qed.

Lemma scoped_App n (t u : term) : scoped n t -> scoped n u -> scoped n (App t u).
Proof. intros ht hu σ τ h; rewrite !App_subst, (ht σ τ h), (hu σ τ h); reflexivity. Qed.

Lemma scoped_motive_at n (P t : term) is : scoped n P -> Forall (scoped n) is -> scoped n t ->
  scoped n (motive_at P is t).
Proof.
  intros hP his ht σ τ h; rewrite !motive_at_subst, (hP σ τ h), (ht σ τ h).
  rewrite (map_subst_scoped n is σ τ his h); reflexivity.
Qed.

Lemma scoped_Con n d k (ps xs : list term) :
  Forall (scoped n) ps -> Forall (scoped n) xs -> scoped n (Con d k ps xs).
Proof.
  intros hps hxs σ τ h; rewrite !Con_subst.
  rewrite (map_subst_scoped n ps σ τ hps h), (map_subst_scoped n xs σ τ hxs h); reflexivity.
Qed.

Lemma tele_scoped_mono L : forall n n', n <= n' -> tele_scoped n L -> tele_scoped n' L.
Proof.
  induction L as [|A L IH]; intros n n' hn; cbn; [trivial|].
  intros [hA hL]; split; [exact (scoped_mono n n' A hn hA)|].
  exact (IH (S n) (S n') ltac:(lia) hL).
Qed.

(** ** The branch *)

Variables (d : nat) (D : decl term).

Local Notation np := (length (d_pars D)).

(** A constructor's infinitary recursive argument: its domain is
    scoped under the arguments and the parameters, its indices under
    one more variable. *)
Lemma rec_inf_scoped c r A ix : ctor_scoped np c -> nth_error (c_recs c) r = Some (Some A, ix) ->
  scoped (length (c_args c) + np) A /\ Forall (scoped (S (length (c_args c) + np))) ix.
Proof.
  intros hc er; destruct hc as (_ & hr & _).
  exact (proj1 (Forall_forall _ _) hr _ (nth_error_In _ _ er)).
Qed.

(** An instantiation of the parameters by their own variables, under
    [n] binders, leaves an index or a domain unchanged. *)
Lemma scoped_inst_vars_lift j w n (t : term) : scoped (j + n + np) t ->
  scoped (w + (j + n + np)) (lift_by w (subst1 (upn_subst (j + n) (inst (vars np))) t)).
Proof.
  intros ht; rewrite upn_inst_vars by (rewrite <- Nat.add_assoc in ht |- *; exact ht).
  apply scoped_lift_by; exact ht.
Qed.

(** The [r]-th induction hypothesis's type, of a constructor with [n]
    non-recursive and [m] recursive arguments, lives under the motive,
    the parameters, the arguments and the [r] hypotheses before it. *)
Lemma ih_ty_scoped n m r ra : r < m -> recarg_scoped (n + np) ra ->
  scoped (n + m + r + S np) (ih_ty (vars np) (ids np) n m r ra).
Proof.
  intros hr; destruct ra as [[A|] ix]; cbn [ih_ty recarg_scoped].
  - intros [hA hix]; apply scoped_Prod.
    + rewrite <- (Nat.add_0_l (n + np)) in hA.
      refine (scoped_mono _ _ _ _ (scoped_inst_vars_lift 0 (m + r) n A hA)); lia.
    + apply scoped_motive_at.
      * replace (S (n + m + r + S np)) with (S (n + (m + r)) + S np) by lia.
        apply scoped_lift_by, scoped_ids; lia.
      * apply Forall_map, Forall_forall; intros t ht'.
        pose proof (proj1 (Forall_forall _ _) hix t ht') as ht.
        rewrite upn_inst_vars by (replace (S n + np) with (S (n + np)) by lia; exact ht).
        refine (scoped_ren (S (n + np)) _ _ t _ ht).
        intros [|i] hi; cbn; lia.
      * apply scoped_App; apply scoped_ids; lia.
  - intros hix; apply scoped_motive_at.
    + replace (n + m + r + S np) with (n + (m + r) + S np) by lia.
      apply scoped_lift_by, scoped_ids; lia.
    + apply Forall_map, Forall_forall; intros t ht'.
      pose proof (proj1 (Forall_forall _ _) hix t ht') as ht.
      rewrite <- (Nat.add_0_l (n + np)) in ht.
      refine (scoped_mono _ _ _ _ (scoped_inst_vars_lift 0 (m + r) n t ht)); lia.
    + apply scoped_ids; lia.
Qed.

Lemma ih_tele_scoped_gen n m k recs : k + length recs = m ->
  Forall (recarg_scoped (n + np)) recs ->
  tele_scoped (n + m + k + S np) (mapi (ih_ty (vars np) (ids np) n m) k recs).
Proof.
  intros hk hrecs; revert k hk; induction hrecs as [|ra recs hra _ IH]; intros k hk; cbn; [trivial|].
  cbn in hk; split; [apply ih_ty_scoped; [lia|exact hra]|].
  replace (S (n + m + k + S np)) with (n + m + S k + S np) by lia; apply IH; lia.
Qed.

(** The branch's telescope lives under the motive and the parameters. *)
Lemma branch_tele_scoped c : ctor_scoped np c -> tele_scoped (S np) (branch_tele d D c).
Proof.
  intros hc; unfold branch_tele; apply tele_scoped_app.
  - exact (tele_scoped_mono _ np (S np) ltac:(lia) (arg_tele_scoped d D c hc)).
  - destruct hc as (_ & hrecs & _).
    replace (length (arg_tele d D c) + S np)
      with (length (c_args c) + length (c_recs c) + 0 + S np)
      by (unfold arg_tele; rewrite length_app, length_mapi; lia).
    exact (ih_tele_scoped_gen _ _ 0 _ eq_refl hrecs).
Qed.

(** The branch's codomain lives under the motive, the parameters and
    the telescope. *)
Lemma branch_cod_scoped k c : ctor_scoped np c ->
  scoped (length (branch_tele d D c) + S np) (branch_cod d D k c).
Proof.
  intros (_ & _ & hret); rewrite length_branch_tele; unfold branch_cod; cbv zeta.
  set (n := length (c_args c)) in *; set (m := length (c_recs c)) in *.
  apply scoped_motive_at.
  - apply scoped_lift_by, scoped_ids; lia.
  - apply Forall_map, Forall_forall; intros t ht'.
    pose proof (proj1 (Forall_forall _ _) hret t ht') as ht.
    rewrite <- (Nat.add_0_l (n + np)) in ht.
    refine (scoped_mono _ _ _ _ (scoped_inst_vars_lift 0 (m + m) n t ht)); lia.
  - apply scoped_Con.
    + apply Forall_map, Forall_forall; intros t ht'.
      apply (scoped_mono (n + (m + m) + np)); [lia|].
      apply scoped_lift_by.
      exact (proj1 (Forall_forall _ _) (Forall_vars np np (le_n _)) t ht').
    + apply Forall_map, Forall_forall; intros t ht'.
      apply (scoped_mono (m + (n + m))); [lia|].
      apply scoped_lift_by.
      exact (proj1 (Forall_forall _ _) (Forall_vars (n + m) (n + m) (le_n _)) t ht').
Qed.

End BranchScoped.
