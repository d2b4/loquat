(** Symmetry of the family's case of the logical relation of D5-Ind,
    generic over the terms: the data [IndRedTy] with its two sides
    swapped; the case's premises at the swapped data and the flipped
    relations, from the premises' own symmetry; and the term relation
    flipped, transported to the swapped data. The relation depends on
    the left type only, as D5's do, so a constructor's return indices,
    related to the family's left indices, are related to the right ones
    through the index telescope's relation, a partial equivalence on
    the prefixes related along it, as LibLogRel's identity case goes
    through its type's relation; the infinitary arguments' domain
    relations, quantified over, are flipped only.

    Source: Written here, following LibLogRel's IdRedTy_sym,
    IdPropEq_sym and IdRedTmEq_sym (LibLogRel/LogRelSymmetryCasesProp.v),
    adapted from LogRel-Coq at commit 9ca549d (its symIdRedTmEq), by the
    mutual scheme of Families/LogRelIndTm.v (docs/plans/d5-families.md,
    part (i5b)).

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia CRelationClasses.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  TypingBaseProperties ConvTypeBaseProperties ConvTermBaseProperties
  ConvNeuBaseProperties RedTermBaseProperties LogRelPreludeProp.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws WellWeakening.
From Loquat.MLTTTarget.Families Require Import Schema Congruence LogRelTele LogRelInd
  LogRelIndTm LogRelIndIrr.

Section IndSym.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {whne : term -> Type} {red : term -> term -> Set}
  {Ind : HasInd term} {Con : HasCon term} {App : HasApp term}
  `{ta : tag}
  `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
  `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
  `{!RedType term ta} `{!RedTerm term ta}
  `{!TypingBaseProperties (term := term) (ta := ta)}
  `{!ConvTypeBaseProperties (term := term) (ta := ta)}
  `{!ConvTermBaseProperties (term := term) (ta := ta)}
  `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
  `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
  (Σ : fsig term).

(** The data with its two sides swapped. *)
Definition IndRedTy_sym {Γ A B} (h : IndRedTy Σ Γ A B) : IndRedTy Σ Γ B A :=
  {| IndRedTy_lookup := IndRedTy_lookup _ _ _ _ h ;
     IndRedTy_parsL := IndRedTy_parsR h ; IndRedTy_parsR := IndRedTy_parsL h ;
     IndRedTy_idxL := IndRedTy_idxR h ; IndRedTy_idxR := IndRedTy_idxL h ;
     IndRedTy_redL := IndRedTy_redR _ _ _ _ h ;
     IndRedTy_redR := IndRedTy_redL _ _ _ _ h ;
     IndRedTy_eq := symmetry (IndRedTy_eq _ _ _ _ h) |}.

Section Sym.

Variables (Γ : list term) (A B : term) (IA : IndRedTy Σ Γ A B)
  (RI : TeleRel Γ) (RA : nat -> TeleRel Γ) (RD : nat -> nat -> TeleRel Γ)
  (L : RedRel term).

Let d := IndRedTy_dec IA.
Let D := IndRedTy_decl IA.
Let psL := IndRedTy_parsL IA.
Let psR := IndRedTy_parsR IA.

(** The flipped relations, those of the swapped data. *)
Definition RAs (k : nat) : TeleRel Γ := TeleFlip (RA k).
Definition RDs (k r : nat) : TeleRel Γ := TeleFlip (RD k r).

(** ** The premises at the swapped data *)

(** The case's premises hold at the swapped data and the flipped
    relations, given the symmetry of the reducibility relation at the
    premises' own instances, the form the induction hypothesis of the
    relation's symmetry takes there. *)
Lemma IndRedAdequate_sym :
  IndRedAdequate IA RI RA RD L ->
  (forall Δ (ρ : Δ ≤ Γ) is is' T, [ |- Δ ] -> PreRel RI ρ is is' ->
     nth_error (d_idx D) (length is) = Some T ->
     L Δ (subst1 (inst_at ρ psR is') T) (subst1 (inst_at ρ psL is) T)
       (fun a b => RI Δ ρ is is' b a)) ->
  (forall k c Δ (ρ : Δ ≤ Γ) xs xs' T, nth_error (d_ctors D) k = Some c ->
     [ |- Δ ] -> PreRel (RA k) ρ xs xs' -> nth_error (c_args c) (length xs) = Some T ->
     L Δ (subst1 (inst_at ρ psR xs') T) (subst1 (inst_at ρ psL xs) T)
       (fun a b => RA k Δ ρ xs xs' b a)) ->
  (forall k c r T ix Δ (ρ : Δ ≤ Γ) xs xs', nth_error (d_ctors D) k = Some c ->
     nth_error (c_recs c) r = Some (Some T, ix) ->
     [ |- Δ ] -> PreRel (RA k) ρ xs xs' -> length xs = length (c_args c) ->
     L Δ (subst1 (inst_at ρ psR xs') T) (subst1 (inst_at ρ psL xs) T)
       (fun a b => RD k r Δ ρ xs xs' b a)) ->
  IndRedAdequate (IndRedTy_sym IA) (TeleFlip RI) RAs RDs L.
Proof.
  intros hAd hI hA hD; split; cbn.
  - intros Δ ρ is is' T hΔ hp hT.
    pose proof (PreRel_flip _ _ _ _ hp) as hp'.
    apply (hI Δ ρ is' is T hΔ hp'); rewrite (PreRel_length _ _ _ _ hp'); exact hT.
  - intros k c Δ ρ xs xs' T hc hΔ hp hT.
    pose proof (PreRel_flip _ _ _ _ hp) as hp'.
    apply (hA k c Δ ρ xs' xs T hc hΔ hp'); rewrite (PreRel_length _ _ _ _ hp'); exact hT.
  - intros k c r T ix Δ ρ xs xs' hc hr hΔ hp hl.
    pose proof (PreRel_flip _ _ _ _ hp) as hp'.
    apply (hD k c r T ix Δ ρ xs' xs hc hr hΔ hp'); rewrite (PreRel_length _ _ _ _ hp'); exact hl.
  - exact (PreRel_flip _ _ _ _ (idxRel _ _ _ _ _ _ _ _ _ hAd)).
  - intros k c Δ ρ xs xs' hc hΔ hp hl.
    pose proof (PreRel_flip _ _ _ _ hp) as hp'.
    apply PreRel_flip, (retRel _ _ _ _ _ _ _ _ _ hAd k c Δ ρ xs' xs hc hΔ hp').
    rewrite (PreRel_length _ _ _ _ hp'); exact hl.
  - intros k c r ix Δ ρ xs xs' hc hr hΔ hp hl.
    pose proof (PreRel_flip _ _ _ _ hp) as hp'.
    apply PreRel_flip, (finIdxRel _ _ _ _ _ _ _ _ _ hAd k c r ix Δ ρ xs' xs hc hr hΔ hp').
    rewrite (PreRel_length _ _ _ _ hp'); exact hl.
  - intros k c r T ix Δ ρ xs xs' a a' hc hr hΔ hp hl hd.
    pose proof (PreRel_flip _ _ _ _ hp) as hp'.
    apply PreRel_flip, (infIdxRel _ _ _ _ _ _ _ _ _ hAd k c r T ix Δ ρ xs' xs a' a hc hr hΔ hp');
      [|exact hd].
    rewrite (PreRel_length _ _ _ _ hp'); exact hl.
Qed.

(** ** The term relation *)

Section Tm.

Hypotheses (hAd : IndRedAdequate IA RI RA RD L) (hret : RetLen D).

(** The lists related along the index telescope, and along each
    constructor's arguments, form partial equivalences, below the
    telescopes' lengths. *)
Hypothesis hIsym : forall Δ (ρ : Δ ≤ Γ) a b, [ |- Δ ] -> length a <= length (d_idx D) ->
  PreRel RI ρ a b -> PreRel RI ρ b a.
Hypothesis hItrans : forall Δ (ρ : Δ ≤ Γ) a b c, [ |- Δ ] -> length a <= length (d_idx D) ->
  PreRel RI ρ a b -> PreRel RI ρ b c -> PreRel RI ρ a c.
Hypothesis hAsym : forall k c Δ (ρ : Δ ≤ Γ) a b, nth_error (d_ctors D) k = Some c ->
  [ |- Δ ] -> length a <= length (c_args c) -> PreRel (RA k) ρ a b -> PreRel (RA k) ρ b a.
Hypothesis hAtrans : forall k c Δ (ρ : Δ ≤ Γ) a b e, nth_error (d_ctors D) k = Some c ->
  [ |- Δ ] -> length a <= length (c_args c) ->
  PreRel (RA k) ρ a b -> PreRel (RA k) ρ b e -> PreRel (RA k) ρ a e.

(** The family's former at related indices is convertible from left to
    right, and so are its parameters. *)
Hypothesis hconvTy : forall Δ (ρ : Δ ≤ Γ) is is', [ |- Δ ] -> PreRel RI ρ is is' ->
  [Δ |- tyAt d psL ρ is ≅ tyAt d psR ρ is'].
Hypothesis hpar : forall Δ (ρ : Δ ≤ Γ) qs, [ |- Δ ] ->
  tele_conv Δ nil qs (map (ren1 ρ) psL) (d_pars D) ->
  tele_conv Δ nil qs (map (ren1 ρ) psR) (d_pars D).

(** A constructor's return indices, related to the family's left
    indices [is], are related to its right ones [is'], on the left. *)
Lemma ret_swap {Δ} (ρ : Δ ≤ Γ) k c xs xs' is is' : nth_error (d_ctors D) k = Some c ->
  [ |- Δ ] -> PreRel (RA k) ρ xs xs' -> length xs' = length (c_args c) ->
  PreRel RI ρ is (map (subst1 (inst_at ρ psL xs')) (c_ret c)) -> PreRel RI ρ is is' ->
  PreRel RI ρ (map (subst1 (inst_at ρ psR xs')) (c_ret c)) is'.
Proof.
  intros hc hΔ hp hl hr hii.
  assert (hn : forall xs0 ps0, length (map (subst1 (inst_at ρ ps0 xs0)) (c_ret c)) <= length (d_idx D))
    by (intros; rewrite length_map, (hret k c hc); lia).
  assert (hpp : PreRel (RA k) ρ xs' xs')
    by (eapply (hAtrans k c); [exact hc|exact hΔ|rewrite hl; lia| |exact hp];
        eapply (hAsym k c); [exact hc|exact hΔ| |exact hp];
        rewrite (PreRel_length _ _ _ _ hp), hl; lia).
  pose proof (retRel _ _ _ _ _ _ _ _ _ hAd k c Δ ρ xs' xs' hc hΔ hpp hl) as r1.
  eapply hItrans; [exact hΔ|apply hn| |exact hii].
  eapply hItrans; [exact hΔ|apply hn|apply hIsym; [exact hΔ|apply hn|exact r1]|].
  apply hIsym; [exact hΔ| |exact hr].
  rewrite (PreRel_length _ _ _ _ hr); apply hn.
Qed.

Lemma IndRedTmEq_sym :
  (forall Δ ρ is t u, IndRedTmEq d D psL RI RA RD Δ ρ is t u -> [ |- Δ ] ->
     forall is', PreRel RI ρ is is' ->
     IndRedTmEq d D psR (TeleFlip RI) RAs RDs Δ ρ is' u t) /\
  (forall Δ ρ is t u, IndPropEq d D psL RI RA RD Δ ρ is t u -> [ |- Δ ] ->
     forall is', PreRel RI ρ is is' ->
     IndPropEq d D psR (TeleFlip RI) RAs RDs Δ ρ is' u t).
Proof.
  apply (IndRedTmEq_IndPropEq_ind d D psL RI RA RD
    (fun Δ ρ is t u _ => [ |- Δ ] -> forall is', PreRel RI ρ is is' ->
       IndRedTmEq d D psR (TeleFlip RI) RAs RDs Δ ρ is' u t)
    (fun Δ ρ is t u _ => [ |- Δ ] -> forall is', PreRel RI ρ is is' ->
       IndPropEq d D psR (TeleFlip RI) RAs RDs Δ ρ is' u t)).
  - intros Δ ρ is t u nfL nfR redL redR eq _ IH hΔ is' hii.
    pose proof (hconvTy Δ ρ is is' hΔ hii) as hT.
    apply Build_IndRedTmEq with (nfL := nfR) (nfR := nfL).
    + eapply redtmwf_conv; [exact redR|exact hT].
    + eapply redtmwf_conv; [exact redL|exact hT].
    + eapply convtm_conv; [symmetry; exact eq|exact hT].
    + exact (IH hΔ is' hii).
  - intros Δ ρ is k c ps ps' xs xs' ys ys' hc pL pR aRel aWk aLen rL rR lL lR
      _ IHfin _ IHinf hΔ is' hii.
    assert (aLen' : length xs' = length (c_args c))
      by (rewrite <- (PreRel_length _ _ _ _ aRel); exact aLen).
    apply (conReq d D psR (TeleFlip RI) RAs RDs Δ ρ is' k c ps' ps xs' xs ys' ys hc
      (hpar Δ ρ ps' hΔ pR) (hpar Δ ρ ps hΔ pL) (PreRel_flip _ _ _ _ aRel)
      (fun Δ' ρ' h' => PreRel_flip _ _ _ _ (aWk Δ' ρ' h')) aLen').
    + apply PreRel_flip; exact (ret_swap ρ k c xs xs' is is' hc hΔ aRel aLen' rR hii).
    + apply PreRel_flip.
      assert (hxx : PreRel (RA k) ρ xs xs)
        by (eapply (hAtrans k c); [exact hc|exact hΔ|rewrite aLen; lia|exact aRel|];
            eapply (hAsym k c); [exact hc|exact hΔ|rewrite aLen; lia|exact aRel]).
      exact (ret_swap ρ k c xs xs is is' hc hΔ hxx aLen rL hii).
    + exact lR.
    + exact lL.
    + intros r ix hr.
      exact (IHfin r ix hr hΔ _ (finIdxRel _ _ _ _ _ _ _ _ _ hAd k c r ix Δ ρ xs xs' hc hr hΔ aRel aLen)).
    + intros r T ix hr Δ' ρ' a a' h' hd.
      apply (IHinf r T ix hr Δ' ρ' a' a h' hd h').
      apply (infIdxRel _ _ _ _ _ _ _ _ _ hAd k c r T ix Δ' (ρ' ∘w ρ) (map (ren1 ρ') xs)
        (map (ren1 ρ') xs') a' a hc hr h' (aWk Δ' ρ' h')); [|exact hd].
      now rewrite length_map.
  - intros Δ ρ is n n' tn tn' hnn hΔ is' hii.
    pose proof (hconvTy Δ ρ is is' hΔ hii) as hT.
    apply neReq.
    + eapply ty_conv; [exact tn'|exact hT].
    + eapply ty_conv; [exact tn|exact hT].
    + eapply convneu_conv; [symmetry; exact hnn|exact hT].
Qed.

(** The relation of the case at the swapped data and the flipped
    relations is the flipped relation. *)
Lemma IndRedTmEqTop_sym t u : [ |- Γ ] ->
  IndRedTmEqTop (Con := Con) (App := App) IA RI RA RD t u ->
  IndRedTmEqTop (Con := Con) (App := App) (IndRedTy_sym IA) (TeleFlip RI) RAs RDs u t.
Proof.
  intros hΓ h; exact (proj1 IndRedTmEq_sym _ _ _ _ _ h hΓ _ (idxRel _ _ _ _ _ _ _ _ _ hAd)).
Qed.

End Tm.

End Sym.

End IndSym.
