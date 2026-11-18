(** The term relation of an inductive family (Families/LogRelIndTm.v)
    along a weakening, generic over the terms: related terms in [Δ], at
    a weakening [ρ] of the family's context and an index list, stay
    related, renamed, in every well-formed [Δ'] that weakens [Δ], at the
    composite weakening and the indices renamed. The family's former and
    its constructors commute with renaming ([tyAt_wk], [Con_ren]); the
    instances of a declaration's telescopes do too, for entries scoped
    by the declaration ([ren_inst_scoped], [map_inst_at_wk]), and so
    does a telescope's conversion ([tele_conv_wk]). The constructor
    case's arguments are already related in every weaker context, and
    its infinitary recursive arguments at every weaker context, so they
    move by reassociating the weakenings ([IndRedTmEq_ext]); its
    finitary ones move by induction. The case's relations hold at
    weakenings equal as renamings ([TeleExt]), and the index relation
    holds along a weakening at related prefixes, hypotheses that part
    (i7) gets from the relations' irrelevance and weakening, as it gets
    the declaration's scoping and its parameters' number from the
    declaration's check. Part (i5b) of docs/plans/d5-families.md.

    Source: Written here, following LibLogRel's weakening of the term
    relations of its cases (LibLogRel/LogRelWeakeningCasesProp.v),
    adapted from LogRel-Coq at commit 9ca549d, for the term relation of
    Families/LogRelIndTm.v.

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations
  TypingBaseProperties ConvTermBaseProperties ConvNeuBaseProperties RedTermBaseProperties.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws RawWeakening
  WellWeakening WellWeakeningLemmas.
From Loquat.MLTTTarget.Families Require Import Schema SchemaLaws Scoping Congruence
  LogRelTele LogRelInd LogRelIndTm LogRelIndWk LogRelIndTmExt.

(** * Renaming the instances of a telescope *)

Section Inst.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}.

(** Renaming an entry instantiated by [L], when the entry lives under
    as many variables as [L] has, is instantiating it by [L] renamed. *)
Lemma ren_inst_scoped (ξ : nat -> nat) (L : list term) (t : term) :
  scoped (length L) t ->
  ren1 ξ (subst1 (inst L) t) = subst1 (inst (map (ren1 ξ) L)) t.
Proof.
  intros h.
  rewrite ren_as_subst.
  rewrite (map_ext (ren1 ξ) (subst1 (funcomp ids ξ)) (fun u => ren_as_subst ξ u)).
  exact (inst_upn_subst 0 (funcomp ids ξ) L t h).
Qed.

Lemma nth_map_lt (f : term -> term) r (l : list term) :
  r < length l -> nth r (map f l) fam_dflt = f (nth r l fam_dflt).
Proof.
  intros h; rewrite (nth_indep (map f l) fam_dflt (f fam_dflt)) by now rewrite length_map.
  now rewrite map_nth.
Qed.

End Inst.

(** * Renaming a constructor *)

Section Ren.
Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}
  {FLaws : FamilyLaws (Ind := Ind) (Con := Con) (Elim := Elim)}.

Lemma Con_ren d k ps xs (ξ : nat -> nat) :
  ren1 ξ (Con d k ps xs) = Con d k (map (ren1 ξ) ps) (map (ren1 ξ) xs).
Proof.
  rewrite ren_as_subst, Con_subst; f_equal; apply map_ext; intros t; now rewrite ren_as_subst.
Qed.
End Ren.

(** * The term relation along a weakening *)

Section IndTmMon.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term} {red : term -> term -> Set}
  {whne : term -> Type}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term} `{App : HasApp term}
  {FLaws : FamilyLaws (Ind := Ind) (Con := Con) (Elim := Elim)}
  `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!RedType term ta}
  `{!ConvType term ta} `{!Typing term ta} `{!ConvNeuConv term ta}
  `{!ConvTerm term ta} `{!RedTerm term ta}
  `{!TypingBaseProperties (term := term) (ta := ta)}
  `{!ConvTermBaseProperties (term := term) (ta := ta)}
  `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
  `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
  {Γ : list term}.

(** A telescope's conversion along a weakening. *)
Lemma tele_conv_wk {Δ Δ'} (ρ' : Δ' ≤ Δ) : [|- Δ'] ->
  forall pre ts us T, tele_scoped (length pre) T ->
  tele_conv Δ pre ts us T ->
  tele_conv Δ' (map (ren1 ρ') pre) (map (ren1 ρ') ts) (map (ren1 ρ') us) T.
Proof.
  intros wf pre ts; revert pre; induction ts as [|t ts IH];
    intros pre [|u us] [|A T] hs H; cbn in *; try contradiction; [exact tt|].
  destruct hs as [hA hs], H as [Ht H]; split.
  - pose proof (convtm_wk ρ' wf Ht) as h.
    replace (subst1 (inst (map (ren1 ρ') pre)) A) with (subst1 (inst pre) A)⟨ρ'⟩
      by exact (ren_inst_scoped ρ' pre A hA).
    exact h.
  - specialize (IH (pre ++ t :: nil) us T).
    rewrite map_app in IH; apply IH; [|exact H].
    now rewrite length_app, Nat.add_comm.
Qed.

Variables (d : nat) (D : decl term) (psL : list term)
  (RI : TeleRel Γ) (RA : nat -> TeleRel Γ) (RD : nat -> nat -> TeleRel Γ).

(** The family's former, and the instances of the declaration's
    entries, at a weakening then renamed, are at the composite. *)
Lemma tyAt_wk {Δ Δ'} (ρ : Δ ≤ Γ) (ρ' : Δ' ≤ Δ) is :
  (tyAt d psL ρ is)⟨ρ'⟩ = tyAt d psL (ρ' ∘w ρ) (map (ren1 ρ') is).
Proof. unfold tyAt; rewrite <- map_wk_comp; exact (Ind_ren _ _ _ ρ'). Qed.

Lemma map_inst_at_wk {Δ Δ'} (ρ : Δ ≤ Γ) (ρ' : Δ' ≤ Δ) xs l :
  Forall (scoped (length xs + length psL)) l ->
  map (ren1 ρ') (map (subst1 (inst_at ρ psL xs)) l) =
  map (subst1 (inst_at (ρ' ∘w ρ) psL (map (ren1 ρ') xs))) l.
Proof.
  intros hl; rewrite map_map; apply map_ext_in; intros t ht.
  unfold inst_at; rewrite <- (map_wk_comp ρ ρ'), <- map_app.
  refine (ren_inst_scoped ρ' _ t _).
  rewrite length_app, length_map, Nat.add_comm.
  exact (proj1 (Forall_forall _ _) hl t ht).
Qed.

Hypotheses (eI : TeleExt RI) (eA : forall k, TeleExt (RA k)) (eD : forall k r, TeleExt (RD k r))
  (mI : forall Δ (ρ : Δ ≤ Γ) Δ' (ρ' : Δ' ≤ Δ) ts us t u, [|- Δ'] ->
    PreRel RI ρ ts us -> RI Δ ρ ts us t u ->
    RI Δ' (ρ' ∘w ρ) (map (ren1 ρ') ts) (map (ren1 ρ') us) t⟨ρ'⟩ u⟨ρ'⟩)
  (sD : decl_scoped D) (lP : length psL = length (d_pars D)).

(** Related terms stay related along a weakening. *)
Theorem IndRedTmEq_mon Δ (ρ : Δ ≤ Γ) is t u :
  IndRedTmEq d D psL RI RA RD Δ ρ is t u ->
  forall Δ' (ρ' : Δ' ≤ Δ), [|- Δ'] ->
  IndRedTmEq d D psL RI RA RD Δ' (ρ' ∘w ρ) (map (ren1 ρ') is) t⟨ρ'⟩ u⟨ρ'⟩.
Proof.
  intros H; revert Δ ρ is t u H.
  apply (IndRedTmEq_mut_ind d D psL RI RA RD
    (fun Δ ρ is t u _ => forall Δ' (ρ' : Δ' ≤ Δ), [|- Δ'] ->
      IndRedTmEq d D psL RI RA RD Δ' (ρ' ∘w ρ) (map (ren1 ρ') is) t⟨ρ'⟩ u⟨ρ'⟩)
    (fun Δ ρ is t u _ => forall Δ' (ρ' : Δ' ≤ Δ), [|- Δ'] ->
      IndPropEq d D psL RI RA RD Δ' (ρ' ∘w ρ) (map (ren1 ρ') is) t⟨ρ'⟩ u⟨ρ'⟩)).
  - intros Δ ρ is t u nfL nfR redL redR eq prop IH Δ' ρ' wf.
    pose proof (redtmwf_wk ρ' wf redL) as rL; pose proof (redtmwf_wk ρ' wf redR) as rR.
    pose proof (convtm_wk ρ' wf eq) as e.
    rewrite tyAt_wk in rL, rR, e.
    econstructor; [exact rL|exact rR|exact e|exact (IH Δ' ρ' wf)].
  - intros Δ ρ is k c ps ps' xs xs' ys ys' hc pL pR aR aRW aL rL rR lL lR fR IHf iR IHi Δ' ρ' wf.
    assert (hsc : ctor_scoped (length (d_pars D)) c).
    { destruct sD as (_ & _ & hcs); exact (proj1 (Forall_forall _ _) hcs c (nth_error_In _ _ hc)). }
    destruct hsc as (_ & hrecs & hret).
    assert (lx : length xs' = length xs) by (symmetry; exact (PreRel_length _ _ _ _ aR)).
    rewrite <- lP, <- aL in hrecs, hret.
    replace (Con d k ps (xs ++ ys))⟨ρ'⟩
      with (Con d k (map (ren1 ρ') ps) (map (ren1 ρ') xs ++ map (ren1 ρ') ys))
      by (rewrite <- map_app; symmetry; exact (Con_ren d k ps (xs ++ ys) ρ')).
    replace (Con d k ps' (xs' ++ ys'))⟨ρ'⟩
      with (Con d k (map (ren1 ρ') ps') (map (ren1 ρ') xs' ++ map (ren1 ρ') ys'))
      by (rewrite <- map_app; symmetry; exact (Con_ren d k ps' (xs' ++ ys') ρ')).
    eapply conReq with (c := c); [exact hc|..].
    + rewrite <- map_wk_comp.
      exact (tele_conv_wk ρ' wf nil ps (map (ren1 ρ) psL) (d_pars D) (proj1 sD) pL).
    + rewrite <- map_wk_comp.
      exact (tele_conv_wk ρ' wf nil ps' (map (ren1 ρ) psL) (d_pars D) (proj1 sD) pR).
    + exact (aRW Δ' ρ' wf).
    + intros Δ'' ρ'' wf''; rewrite !map_wk_comp.
      refine (PreRel_ext _ _ _ _ _ (eA k) (wk_comp_assoc ρ ρ' ρ'') _).
      exact (aRW Δ'' (ρ'' ∘w ρ') wf'').
    + now rewrite length_map.
    + rewrite <- (map_inst_at_wk ρ ρ' xs _ hret).
      exact (PreRel_map RI RI ρ (ρ' ∘w ρ) (ren1 ρ')
        (fun ts us t u h r => mI Δ ρ Δ' ρ' ts us t u wf h r) _ _ rL).
    + rewrite <- lx in hret; rewrite <- (map_inst_at_wk ρ ρ' xs' _ hret).
      exact (PreRel_map RI RI ρ (ρ' ∘w ρ) (ren1 ρ')
        (fun ts us t u h r => mI Δ ρ Δ' ρ' ts us t u wf h r) _ _ rR).
    + now rewrite length_map.
    + now rewrite length_map.
    + intros r ix hr.
      assert (hix : Forall (scoped (length xs + length psL)) ix)
        by exact (proj1 (Forall_forall _ _) hrecs _ (nth_error_In _ _ hr)).
      assert (hlt : r < length ys) by (rewrite lL; apply nth_error_Some; congruence).
      assert (hlt' : r < length ys') by (rewrite lR; apply nth_error_Some; congruence).
      rewrite <- (map_inst_at_wk ρ ρ' xs _ hix), (nth_map_lt _ _ _ hlt), (nth_map_lt _ _ _ hlt').
      exact (IHf r ix hr Δ' ρ' wf).
    + intros r T ix hr Δ'' ρ'' a a' wf'' ha.
      pose proof (wk_comp_assoc ρ ρ' ρ'') as e.
      assert (hlt : r < length ys) by (rewrite lL; apply nth_error_Some; congruence).
      assert (hlt' : r < length ys') by (rewrite lR; apply nth_error_Some; congruence).
      assert (ha' : RD k r Δ'' ((ρ'' ∘w ρ') ∘w ρ) (map (ren1 (ρ'' ∘w ρ')) xs)
        (map (ren1 (ρ'' ∘w ρ')) xs') a a').
      { rewrite <- !map_wk_comp; exact (eD k r _ _ _ _ _ _ _ (fun x => eq_sym (e x)) ha). }
      rewrite !map_wk_comp.
      rewrite (nth_map_lt _ _ _ hlt), (nth_map_lt _ _ _ hlt'), !wk_comp_ren_on.
      pose proof (iR r T ix hr Δ'' (ρ'' ∘w ρ') a a' wf'' ha') as h.
      rewrite <- (inst_at_ext d psL RA RD _ _ _ e).
      exact (IndRedTmEq_ext d D psL RI RA RD eI eA eD _ _ _ _ _ h _ e).
  - intros Δ ρ is n n' tn tn' c Δ' ρ' wf.
    pose proof (ty_wk ρ' wf tn) as h; pose proof (ty_wk ρ' wf tn') as h';
      pose proof (convneu_wk ρ' wf c) as hc.
    rewrite tyAt_wk in h, h', hc; apply neReq; assumption.
Qed.

(** * Examples *)

(** Along two weakenings, one after the other. *)
Example IndRedTmEq_mon_twice {Δ Δ' Δ''} (ρ : Δ ≤ Γ) (ρ' : Δ' ≤ Δ) (ρ'' : Δ'' ≤ Δ') is t u :
  [|- Δ'] -> [|- Δ''] -> IndRedTmEq d D psL RI RA RD Δ ρ is t u ->
  IndRedTmEq d D psL RI RA RD Δ'' (ρ'' ∘w (ρ' ∘w ρ)) (map (ren1 ρ'') (map (ren1 ρ') is))
    t⟨ρ'⟩⟨ρ''⟩ u⟨ρ'⟩⟨ρ''⟩.
Proof.
  intros w' w'' H.
  exact (IndRedTmEq_mon _ _ _ _ _ (IndRedTmEq_mon _ _ _ _ _ H _ ρ' w') _ ρ'' w'').
Qed.

End IndTmMon.
