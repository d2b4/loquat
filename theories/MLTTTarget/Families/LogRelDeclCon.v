(** The constructor of D5-Ind's family at related parameters of a valid
    declaration, its first part, for the logical relation of D5-Ind,
    generic over the terms and over a Prop-valued reducibility relation
    at numbered levels in D5's form ([L], D5's LogRel), whose
    irrelevance across levels and right-hand types is a hypothesis and
    whose PER laws and weakening are LibLogRel's classes. Given that
    [L] relates a family's formers at the term relation of the family's
    case (Families/LogRelIndTm.v's [IndRedTmEqTop]) wherever the
    case's premises hold, two terms are related by [L] at the family's
    left former, at related indices of a valid declaration, exactly
    when the case's term relation relates them ([caseRel_iff]). For a
    constructor and a prefix related along the branch telescope
    (Families/LogRelBranch.v's [branch_rel]), what the case's
    constructor clause ([conReq]) asks of it: its non-recursive
    arguments related at the case's argument relations, here and along
    weakenings ([con_args], [con_args_wk]); its return indices related
    to the left ones on the left ([con_ret_l]) and, taken at the left
    parameters, on the right ([con_ret_r]), by Families/LogRelTelePer.v;
    and its finitary recursive arguments related at the case at their
    indices ([con_fin]). Part (i6d2b1) of docs/plans/d5-families.md.

    Source: Written here, for the canonical relations of
    Families/LogRelIndRed.v and the case's term relation of
    Families/LogRelIndTm.v.

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations
  LogRelPreludeProp LogRelPropLaws RedTypeProperties.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws
  Lifts WellWeakening WellWeakeningLemmas.
From Loquat.MLTTTarget.Families Require Import Schema SchemaLaws LogRelTele LogRelInd
  LogRelIndTm LogRelIndWk LogRelIndRed BranchTele BranchInst LogRelBranch LogRelDeclTy
  LogRelTelePer.
Import UnscopedNotations.

Section DeclCon.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term} {red : term -> term -> Set}
  `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term}
  `{App : HasApp term} `{Sort : HasSort term} `{El : HasEl term}
  `{Lift : HasLift term}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
  {SoLaws : FormerLaws (Sort := Sort)} {ElLaws : LiftLaws (Lift := Lift) (El := El)}
  {FLaws : FamilyLaws (Ind := Ind) (Con := Con) (Elim := Elim)}
  `{ta : tag}
  `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
  `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
  `{!RedType term ta} `{!RedTerm term ta}
  `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
  (Σ : fsig term).

(** The reducibility relation, its irrelevance and its laws. *)
Variable L : nat -> RedRel term.

Hypothesis L_equiv : forall l Γ A B R R', L l Γ A B R -> RelEquiv R R' -> L l Γ A B R'.
Hypothesis L_irr : forall l l' Γ A B B' R R', L l Γ A B R -> L l' Γ A B' R' -> RelEquiv R R'.

Local Notation RedTyEq := (RedTyEqL L).
Local Notation RedTmEq := (RedTmEqL L).

Context {RP : RedRelPER RedTyEq RedTmEq} {RW : RedRelWkVar RedTyEq RedTmEq}.

(** The identity renames a list to itself. *)
Lemma map_wk_id {Δ : list term} (ps : list term) : map (ren1 (wk_id (Γ := Δ))) ps = ps.
Proof. rewrite <- (map_id ps) at 2; apply map_ext; intros t; apply wk_id_ren_on. Qed.

Section Decl.

Variables (l : nat) (Γ : list term) (d : nat) (D : decl term) (psL psR : list term).

Local Notation RI := (teleRel L l (d_idx D) psL psR).

(** The declaration of the family [d], valid at [psL] and [psR], and
    the relation's rule for the family's case, with its term
    relation. *)
Hypothesis hD : nth_error Σ d = Some D.
Hypothesis hV : DeclValid L l Γ d D psL psR.
Hypothesis ind_rel : forall Δ A B (IA : IndRedTy Σ Δ A B) RI RA RD,
  IndRedAdequate IA RI RA RD (L l) -> L l Δ A B (IndRedTmEqTop IA RI RA RD).

(** The case's term relation at the weakening [ρ], the identity of
    [Δ] and the indices [is], over the canonical relations. *)
Definition caseRel {Δ} (ρ : Δ ≤ Γ) (is : list term) : term -> term -> Prop :=
  IndRedTmEq d D (map (ren1 ρ) psL) (TeleWk ρ RI)
    (fun k => TeleWk ρ (teleRel L l (args_at D k) psL psR))
    (fun k r => TeleWk ρ (fun Δ0 ρ0 xs xs' => optRel L l (dom_at D k r) psL psR Δ0 ρ0 xs xs'))
    Δ wk_id is.

(** At related indices, [L]'s relation at the family's left former is
    the case's term relation. *)
Lemma caseRel_iff Δ (ρ : Δ ≤ Γ) is is' t u : [|- Δ] -> PreRel RI ρ is is' ->
  length is = length (d_idx D) ->
  RedTmEq l Δ t u (Ind d (map (ren1 ρ) psL) is) (Ind d (map (ren1 ρ) psL) is) <-> caseRel ρ is t u.
Proof.
  intros wfΔ hI hl; destruct (formerWf L l Γ d D psL psR hV Δ ρ is is' wfΔ hI hl) as [h].
  pose proof (ind_rel _ _ _ _ _ _ _ (DeclValid_adequate Σ L L_equiv
    (fun l Γ A B R R' => L_irr l l Γ A B B R R') l Γ d D psL psR hD hV ρ is is' h hI)) as Lc.
  split.
  - intros (R & hR & r); exact (proj1 (L_irr _ _ _ _ _ _ _ _ hR Lc t u) r).
  - intros r; apply (tm_left L L_irr (B := Ind d (map (ren1 ρ) psR) is')); exists (IndRedTmEqTop (IndRedTy_at Σ Γ d D psL psR hD ρ is is' h)
      (TeleWk ρ RI) (fun k => TeleWk ρ (teleRel L l (args_at D k) psL psR))
      (fun k r => TeleWk ρ (fun Δ0 ρ0 xs xs' => optRel L l (dom_at D k r) psL psR Δ0 ρ0 xs xs'))).
    split; [exact Lc|exact r].
Qed.

(** The index telescope's entries and an argument telescope's are
    reducibly convertible at related prefixes. *)
Lemma idx_ty Δ (ρ : Δ ≤ Γ) : [|- Δ] -> forall xs xs' T, PreRel RI ρ xs xs' ->
  nth_error (d_idx D) (length xs) = Some T ->
  RedTyEq l Δ (subst1 (inst_at ρ psL xs) T) (subst1 (inst_at ρ psR xs') T).
Proof. intros wfΔ xs xs' T hp hT; eapply idxValid; eassumption. Qed.

(** Related lists at [ρ] are related at the identity of the weakened
    relation, and at [ρ' ∘w ρ] at [ρ' ∘w wk_id]. *)
Lemma tele_wk_id {Δ} (ρ : Δ ≤ Γ) Ts xs xs' : PreRel (teleRel L l Ts psL psR) ρ xs xs' ->
  PreRel (TeleWk ρ (teleRel L l Ts psL psR)) wk_id xs xs'.
Proof.
  intros h; apply (proj2 (PreRel_TeleWk ρ _ wk_id xs xs')).
  exact (PreRel_teleRel_wk L l ρ _ Ts psL psR (map_wk_lunit ρ psL) (map_wk_lunit ρ psR) xs xs' h).
Qed.

Lemma tele_wk_comp {Δ Δ'} (ρ : Δ ≤ Γ) (ρ' : Δ' ≤ Δ) Ts xs xs' :
  PreRel (teleRel L l Ts psL psR) (ρ' ∘w ρ) xs xs' ->
  PreRel (TeleWk ρ (teleRel L l Ts psL psR)) (ρ' ∘w wk_id) xs xs'.
Proof.
  intros h; apply (proj2 (PreRel_TeleWk ρ _ _ xs xs')).
  refine (PreRel_teleRel_wk L l (ρ' ∘w ρ) _ Ts psL psR _ _ xs xs' h);
    rewrite <- !map_wk_comp, map_wk_id; reflexivity.
Qed.

Section Con.

(** The constructor [k] of [D], scoped, and a motive [PL]. *)
Variables (k : nat) (c : ctor term) (PL : term).

Hypothesis hk : nth_error (d_ctors D) k = Some c.
Hypothesis hc : ctor_scoped (length (d_pars D)) c.
Hypothesis lenL : length psL = length (d_pars D).
Hypothesis lenR : length psR = length (d_pars D).

Local Notation n := (length (c_args c)).
Local Notation RAc := (teleRel L l (c_args c) psL psR).
Local Notation BR := (branch_rel RedTmEq l d D c Γ psL PL).

(** The constructor's argument telescope, as the declaration's. *)
Lemma args_at_k : args_at D k = c_args c.
Proof. unfold args_at; rewrite hk; reflexivity. Qed.

Lemma arg_ty Δ (ρ : Δ ≤ Γ) : [|- Δ] -> forall xs xs' T, PreRel RAc ρ xs xs' ->
  nth_error (c_args c) (length xs) = Some T ->
  RedTyEq l Δ (subst1 (inst_at ρ psL xs) T) (subst1 (inst_at ρ psR xs') T).
Proof. intros wfΔ xs xs' T hp hT; eapply argValid; eassumption. Qed.

(** Terms related at an argument's left instance are related at its
    canonical relation. *)
Lemma arg_of_left Δ (ρ : Δ ≤ Γ) xs xs' T a b : [|- Δ] -> PreRel RAc ρ xs xs' ->
  nth_error (c_args c) (length xs) = Some T ->
  RedTmEq l Δ a b (subst1 (inst_at ρ psL xs) T) (subst1 (inst_at ρ psL xs) T) ->
  RAc Δ ρ xs xs' a b.
Proof.
  intros wfΔ hp hT hab; apply (teleRel_of_left L L_irr l Γ _ psL psR Δ ρ xs xs' T a b hT);
    [exact (arg_ty Δ ρ wfΔ xs xs' T hp hT)|exact hab].
Qed.

(** * The non-recursive arguments *)

(** The non-recursive arguments of a related branch prefix are related
    at the case's argument relation, at the identity and along
    weakenings. *)
Lemma con_args Δ (ρ : Δ ≤ Γ) xs xs' : [|- Δ] -> PreRel BR ρ xs xs' -> n <= length xs ->
  PreRel (TeleWk ρ (teleRel L l (args_at D k) psL psR)) wk_id (firstn n xs) (firstn n xs').
Proof.
  intros wfΔ h hn; rewrite args_at_k; apply tele_wk_id.
  exact (branch_rel_argsn RedTmEq l d D c hc Γ psL psR PL lenL lenR RAc arg_of_left Δ ρ xs xs' wfΔ h hn).
Qed.

Lemma con_args_wk Δ (ρ : Δ ≤ Γ) xs xs' : PreRel BR ρ xs xs' -> n <= length xs ->
  forall Δ' (ρ' : Δ' ≤ Δ), [|- Δ'] ->
  PreRel (TeleWk ρ (teleRel L l (args_at D k) psL psR)) (ρ' ∘w wk_id)
    (map (ren1 ρ') (firstn n xs)) (map (ren1 ρ') (firstn n xs')).
Proof.
  intros h hn Δ' ρ' wfΔ'; rewrite args_at_k; apply tele_wk_comp.
  exact (branch_rel_argsn_wk RedTmEq l (fun Γ Δ ρ t t' A wfΔ h => rr_tm_wk ρ wfΔ h) d D c hc
    Γ psL psR PL lenL lenR RAc arg_of_left Δ Δ' ρ ρ' xs xs' wfΔ' h hn).
Qed.

(** * The return indices *)

(** The parameters weakened by [ρ], at the identity, instantiate as at
    [ρ]. *)
Lemma inst_at_wk_id {Δ} (ρ : Δ ≤ Γ) xs :
  inst_at (wk_id (Γ := Δ)) (map (ren1 ρ) psL) xs = inst_at ρ psL xs.
Proof. unfold inst_at; rewrite map_wk_id; reflexivity. Qed.

(** On the left, related to themselves. *)
Lemma con_ret_l Δ (ρ : Δ ≤ Γ) xs xs' : [|- Δ] -> PreRel RAc ρ xs xs' -> length xs = n ->
  PreRel (TeleWk ρ RI) wk_id (map (subst1 (inst_at ρ psL xs)) (c_ret c))
    (map (subst1 (inst_at (wk_id (Γ := Δ)) (map (ren1 ρ) psL) xs)) (c_ret c)).
Proof.
  intros wfΔ hp hl; rewrite inst_at_wk_id; apply tele_wk_id.
  apply (tele_refl_l L L_irr l Γ Δ ρ (d_idx D) psL psR (idx_ty Δ ρ wfΔ) _ _
    (retValid L l Γ d D psL psR hV k c Δ ρ xs xs' hk wfΔ hp hl)).
Qed.

(** On the right, the right arguments' return indices at the left
    parameters. *)
Lemma con_ret_r Δ (ρ : Δ ≤ Γ) xs xs' : [|- Δ] -> PreRel RAc ρ xs xs' -> length xs = n ->
  PreRel (TeleWk ρ RI) wk_id (map (subst1 (inst_at ρ psL xs)) (c_ret c))
    (map (subst1 (inst_at (wk_id (Γ := Δ)) (map (ren1 ρ) psL) xs')) (c_ret c)).
Proof.
  intros wfΔ hp hl; rewrite inst_at_wk_id; apply tele_wk_id.
  pose proof (PreRel_length _ ρ xs xs' hp) as e.
  pose proof (tele_refl_r L L_irr l Γ Δ ρ (c_args c) psL psR (arg_ty Δ ρ wfΔ) _ _ hp) as hp'.
  apply (tele_zigzag L L_irr l Γ Δ ρ (d_idx D) psL psR (idx_ty Δ ρ wfΔ) _ _
    (retValid L l Γ d D psL psR hV k c Δ ρ xs xs' hk wfΔ hp hl)).
  exact (retValid L l Γ d D psL psR hV k c Δ ρ xs' xs' hk wfΔ hp' ltac:(congruence)).
Qed.

(** * The finitary recursive arguments *)

Hypothesis recLen : forall r o ix, nth_error (c_recs c) r = Some (o, ix) ->
  length ix = length (d_idx D).

(** A finitary recursive argument of a related list is related at the
    family's case at its indices. *)
Lemma con_fin Δ (ρ : Δ ≤ Γ) xs xs' r ix : [|- Δ] -> PreRel BR ρ xs xs' ->
  nth_error (c_recs c) r = Some (None, ix) -> n + r < length xs ->
  caseRel ρ (map (subst1 (inst_at ρ psL (firstn n xs))) ix)
    (nth (n + r) xs fam_dflt) (nth (n + r) xs' fam_dflt).
Proof.
  intros wfΔ h er hlt.
  destruct (PreRel_nth _ ρ xs xs' fam_dflt h (n + r) hlt) as [hp hent].
  assert (lp : length (firstn (n + r) xs) = n + r) by (rewrite length_firstn; lia).
  unfold branch_rel in hent; rewrite lp in hent; specialize (hent _ (branch_tele_rec d D c r (None, ix) er)).
  rewrite inst_at_cons, (branch_inst_fin d D c (map (ren1 ρ) psL) PL⟨ρ⟩ _ ix r hc) in hent
    by (rewrite ?length_map; assumption).
  rewrite firstn_firstn, Nat.min_l in hent by lia.
  assert (hpa : PreRel RAc ρ (firstn n xs) (firstn n xs')).
  { exact (branch_rel_argsn RedTmEq l d D c hc Γ psL psR PL lenL lenR RAc arg_of_left Δ ρ xs xs'
      wfΔ h ltac:(lia)). }
  apply (caseRel_iff Δ ρ _ (map (subst1 (inst_at ρ psR (firstn n xs'))) ix) _ _ wfΔ).
  - exact (finValid L l Γ d D psL psR hV k c r ix Δ ρ _ _ hk er wfΔ hpa
      ltac:(rewrite length_firstn; lia)).
  - rewrite length_map; exact (recLen r None ix er).
  - exact hent.
Qed.

End Con.

End Decl.
End DeclCon.
