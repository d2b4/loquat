(** The entries of the branch types' telescope of D5-Ind's eliminator
    reducible at related prefixes, parameters and motives, under the
    premises on the relations of the telescope's parts that one record
    bundles ([BranchRedAdequate]), for the logical relation of D5-Ind,
    generic over the terms and over the relation, in D5's form
    (Families/LogRelApps.v): Prop-valued, at numbered levels, its rules
    for Π types, application, weakening and decoding hypotheses. Along a
    prefix related at LogRelBranch.v's [branch_rel], each recursive
    argument is related at its own entry ([branch_rec_rel]). An
    infinitary recursive argument's entry, a Π type, is reducible by the
    Π rule, its domain by the case's premise along weakenings
    ([inf_dom_red]) and its codomain, the family, at indices that the
    case relates under a related point ([inf_idx_rel],
    [branch_ent_inf]). A finitary one's induction hypothesis, the motive
    at its indices and at it, is reducible by LogRelMotiveApp.v's
    [motive_app_red] ([branch_ent_ih_fin]); an infinitary one's, a Π
    type, by the Π rule, its domain the recursive argument's and its
    codomain the motive at the argument applied to the point
    ([branch_ent_ih_inf]). So every entry is reducible
    ([branch_ent_red]), with LogRelBranch.v's for the arguments and the
    finitary recursive arguments. Part (i6b3c2b) of
    docs/plans/d5-families.md.

    Source: Written here, for the branch types of Families/Schema.v,
    over BranchInst.v's instances and LogRelMotiveApp.v's
    [motive_app_red].

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws
  Lifts RawWeakening WellWeakening WellWeakeningLemmas WeakeningSubstLemmas.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws LogRelTele LogRelInd
  LogRelMotiveApp BranchTele BranchInst BranchScoped LogRelBranch.
Import UnscopedNotations.

Section BranchEnt.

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

(** The relation at level [l], and its rules for weakening,
    application and the decoding of the motive's universe [U um]. *)
Variables (RedTyEq : nat -> list term -> term -> term -> Prop)
  (RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop) (l um : nat).

Hypothesis tm_wk : forall {Γ Δ} (ρ : Δ ≤ Γ) {t t' A}, [|- Δ] ->
  RedTmEq l Γ t t' A A -> RedTmEq l Δ t⟨ρ⟩ t'⟨ρ⟩ A⟨ρ⟩ A⟨ρ⟩.
Hypothesis tm_app : forall {l Γ F G t t' u u'},
  RedTmEq l Γ t t' (Prod F G) (Prod F G) -> RedTmEq l Γ u u' F F ->
  RedTmEq l Γ (App t u) (App t' u') G[u..] G[u..].
Hypothesis tm_el : forall Δ t t', [|- Δ] ->
  RedTmEq l Δ t t' (Sort um) (Sort um) -> RedTyEq l Δ (El t) (El t').

Variables (d : nat) (D : decl term) (c : ctor term).

Local Notation np := (length (d_pars D)).
Local Notation n := (length (c_args c)).
Local Notation mr := (length (c_recs c)).

Hypothesis hc : ctor_scoped np c.
Hypothesis scIdx : tele_scoped np (d_idx D).

Variables (Γ : list term) (psL psR : list term) (PL PR : term).

Hypothesis lenL : length psL = np.
Hypothesis lenR : length psR = np.

Local Notation BR := (branch_rel RedTmEq l d D c Γ psL PL).

(** * The recursive arguments at their entries *)

(** A recursive argument of a related prefix is related at its entry,
    the recursive argument's type, instantiated by the prefix before
    it. *)
Lemma branch_rec_rel Δ (ρ : Δ ≤ Γ) xs xs' r ra : PreRel BR ρ xs xs' ->
  nth_error (c_recs c) r = Some ra -> n + r < length xs ->
  RedTmEq l Δ (nth (n + r) xs fam_dflt) (nth (n + r) xs' fam_dflt)
    (lift_by r (rec_ty d D n ra))[inst_at ρ (PL :: psL) (firstn (n + r) xs)]
    (lift_by r (rec_ty d D n ra))[inst_at ρ (PL :: psL) (firstn (n + r) xs)].
Proof.
  intros h er hl; destruct (PreRel_nth BR ρ xs xs' fam_dflt h (n + r) hl) as (_ & hr).
  apply hr; rewrite length_firstn, Nat.min_l by exact (Nat.lt_le_incl _ _ hl).
  exact (branch_tele_rec d D c r ra er).
Qed.

(** * The premises *)

(** The relations of the index telescope [RI], of the non-recursive
    arguments [RA] and of the [r]-th recursive argument's domain [RD r],
    at the non-recursive arguments. *)
Variables (RI RA : TeleRel Γ) (RD : nat -> TeleRel Γ).

(** [BranchRedAdequate]: the premises on the motives, the arguments and
    the recursive arguments' domains and indices under which a branch's
    telescope is reducible. *)
Record BranchRedAdequate : Prop := {
  br_idxTm Δ (ρ : Δ ≤ Γ) is is' T a b : [|- Δ] -> PreRel RI ρ is is' ->
    nth_error (d_idx D) (length is) = Some T -> RI Δ ρ is is' a b ->
    RedTmEq l Δ a b T[inst_at ρ psL is] T[inst_at ρ psL is] ;
  br_motRel : RedTmEq l Γ PL PR (motive_ty d D psL um) (motive_ty d D psL um) ;
  br_recLen r o ix : nth_error (c_recs c) r = Some (o, ix) -> length ix = length (d_idx D) ;
  br_argRel Δ (ρ : Δ ≤ Γ) xs xs' T a b : [|- Δ] -> PreRel RA ρ xs xs' ->
    nth_error (c_args c) (length xs) = Some T ->
    RedTmEq l Δ a b T[inst_at ρ psL xs] T[inst_at ρ psL xs] -> RA Δ ρ xs xs' a b ;
  br_argRed Δ (ρ : Δ ≤ Γ) xs xs' T : [|- Δ] -> PreRel RA ρ xs xs' ->
    nth_error (c_args c) (length xs) = Some T ->
    RedTyEq l Δ T[inst_at ρ psL xs] T[inst_at ρ psR xs'] ;
  br_finIdxRel r ix Δ (ρ : Δ ≤ Γ) xs xs' : nth_error (c_recs c) r = Some (None, ix) ->
    [|- Δ] -> PreRel RA ρ xs xs' -> length xs = n ->
    PreRel RI ρ (map (subst1 (inst_at ρ psL xs)) ix) (map (subst1 (inst_at ρ psR xs')) ix) ;
  br_indRed Δ (ρ : Δ ≤ Γ) is is' : [|- Δ] -> PreRel RI ρ is is' ->
    length is = length (d_idx D) ->
    RedTyEq l Δ (Ind d (map (ren1 ρ) psL) is) (Ind d (map (ren1 ρ) psR) is') ;
  br_domRed r A ix Δ (ρ : Δ ≤ Γ) xs xs' : nth_error (c_recs c) r = Some (Some A, ix) ->
    [|- Δ] -> PreRel RA ρ xs xs' -> length xs = n ->
    RedTyEq l Δ A[inst_at ρ psL xs] A[inst_at ρ psR xs'] ;
  br_domRel r A ix Δ (ρ : Δ ≤ Γ) xs xs' a b : nth_error (c_recs c) r = Some (Some A, ix) ->
    [|- Δ] -> PreRel RA ρ xs xs' -> length xs = n ->
    RedTmEq l Δ a b A[inst_at ρ psL xs] A[inst_at ρ psL xs] -> RD r Δ ρ xs xs' a b ;
  br_infIdxRel r A ix Δ (ρ : Δ ≤ Γ) xs xs' a a' : nth_error (c_recs c) r = Some (Some A, ix) ->
    [|- Δ] -> PreRel RA ρ xs xs' -> length xs = n -> RD r Δ ρ xs xs' a a' ->
    PreRel RI ρ (map (subst1 (inst_at ρ psL (xs ++ a :: nil))) ix)
      (map (subst1 (inst_at ρ psR (xs' ++ a' :: nil))) ix) ;
}.

Variable BA : BranchRedAdequate.

Local Notation motive_red :=
  (motive_app_red d D scIdx RedTyEq l l um RedTmEq (@tm_app) (@tm_wk) tm_el Γ psL RI PL PR lenL
    (br_idxTm BA) (br_motRel BA)).
Local Notation argsn :=
  (branch_rel_argsn RedTmEq l d D c hc Γ psL psR PL lenL lenR RA (br_argRel BA)).
Local Notation argsn_wk :=
  (branch_rel_argsn_wk RedTmEq l (@tm_wk) d D c hc Γ psL psR PL lenL lenR RA (br_argRel BA)).

(** * The recursive arguments' domains *)

(** An infinitary recursive argument's domain, at a related prefix, is
    reducible along weakenings. *)
Lemma inf_dom_red Δ (ρ : Δ ≤ Γ) xs xs' r A ix : PreRel BR ρ xs xs' ->
  nth_error (c_recs c) r = Some (Some A, ix) -> n <= length xs ->
  forall Δ' (ρ' : Δ' ≤ Δ), [|- Δ'] ->
  RedTyEq l Δ' A[inst (map (ren1 ρ) psL ++ firstn n xs)]⟨ρ'⟩ A[inst (map (ren1 ρ) psR ++ firstn n xs')]⟨ρ'⟩.
Proof.
  intros h er hn Δ' ρ' wfΔ'; pose proof (PreRel_length _ ρ xs xs' h) as e.
  rewrite (inf_dom_at D c hc Γ ρ ρ' r A ix psL _ er lenL), (inf_dom_at D c hc Γ ρ ρ' r A ix psR _ er lenR)
    by (rewrite length_firstn; lia).
  exact (br_domRed BA r A ix Δ' (ρ' ∘w ρ) _ _ er wfΔ' (argsn_wk Δ Δ' ρ ρ' xs xs' wfΔ' h hn)
    ltac:(rewrite length_map, length_firstn; lia)).
Qed.

(** Its indices, at a related prefix and two points related at the
    domain, are related. *)
Lemma inf_idx_rel Δ (ρ : Δ ≤ Γ) xs xs' r A ix Δ' (ρ' : Δ' ≤ Δ) a b : [|- Δ'] -> PreRel BR ρ xs xs' ->
  nth_error (c_recs c) r = Some (Some A, ix) -> n <= length xs ->
  RedTmEq l Δ' a b A[inst (map (ren1 ρ) psL ++ firstn n xs)]⟨ρ'⟩
    A[inst (map (ren1 ρ) psL ++ firstn n xs)]⟨ρ'⟩ ->
  PreRel RI (ρ' ∘w ρ) (map (subst1 (inst_at (ρ' ∘w ρ) psL (map (ren1 ρ') (firstn n xs) ++ a :: nil))) ix)
    (map (subst1 (inst_at (ρ' ∘w ρ) psR (map (ren1 ρ') (firstn n xs') ++ b :: nil))) ix).
Proof.
  intros wfΔ' h er hn hab; pose proof (argsn_wk Δ Δ' ρ ρ' xs xs' wfΔ' h hn) as hW.
  assert (hl : length (map (ren1 ρ') (firstn n xs)) = n) by (rewrite length_map, length_firstn; lia).
  rewrite (inf_dom_at D c hc Γ ρ ρ' r A ix psL _ er lenL) in hab by (rewrite length_firstn; lia).
  exact (br_infIdxRel BA r A ix Δ' (ρ' ∘w ρ) _ _ a b er wfΔ' hW hl
    (br_domRel BA r A ix Δ' (ρ' ∘w ρ) _ _ a b er wfΔ' hW hl hab)).
Qed.

(** * The infinitary recursive arguments *)

Hypothesis ty_prod : forall {l Γ F F' G G'}, [|- Γ] ->
  (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RedTyEq l Δ F⟨ρ⟩ F'⟨ρ⟩) ->
  (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
    RedTyEq l Δ G[a .: (ρ >> ids)] G'[b .: (ρ >> ids)]) ->
  RedTyEq l Γ (Prod F G) (Prod F' G').

Lemma branch_ent_inf Δ (ρ : Δ ≤ Γ) xs xs' r A ix : [|- Δ] -> PreRel BR ρ xs xs' ->
  nth_error (c_recs c) r = Some (Some A, ix) -> length xs = n + r ->
  RedTyEq l Δ (lift_by r (rec_ty d D n (Some A, ix)))[inst_at ρ (PL :: psL) xs]
    (lift_by r (rec_ty d D n (Some A, ix)))[inst_at ρ (PR :: psR) xs'].
Proof.
  intros wfΔ h er hl; pose proof (PreRel_length _ ρ xs xs' h) as e.
  destruct (rec_inf_scoped D c r A ix hc er) as (_ & six).
  rewrite !inst_at_cons.
  rewrite (branch_inst_inf d D c (map (ren1 ρ) psL) PL⟨ρ⟩ xs A ix r hc),
    (branch_inst_inf d D c (map (ren1 ρ) psR) PR⟨ρ⟩ xs' A ix r hc) by (rewrite ?length_map, <- ?e; assumption).
  apply (ty_prod wfΔ); [exact (inf_dom_red Δ ρ xs xs' r A ix h er ltac:(lia))|].
  intros Δ' a b ρ' wfΔ' hab.
  rewrite (inf_cod d D c Γ ρ ρ' psL _ ix a lenL), (inf_cod d D c Γ ρ ρ' psR _ ix b lenR)
    by first [exact six|rewrite length_firstn; lia].
  apply (br_indRed BA Δ' (ρ' ∘w ρ) _ _ wfΔ'); [exact (inf_idx_rel Δ ρ xs xs' r A ix Δ' ρ' a b wfΔ' h er ltac:(lia) hab)|].
  rewrite length_map; exact (br_recLen BA r (Some A) ix er).
Qed.


(** * The induction hypotheses *)

Theorem branch_ent_ih_fin Δ (ρ : Δ ≤ Γ) xs xs' r ix : [|- Δ] -> PreRel BR ρ xs xs' ->
  nth_error (c_recs c) r = Some (None, ix) -> length xs = n + mr + r ->
  RedTyEq l Δ (ih_ty (vars np) (ids np) n mr r (None, ix))[inst_at ρ (PL :: psL) xs]
    (ih_ty (vars np) (ids np) n mr r (None, ix))[inst_at ρ (PR :: psR) xs'].
Proof.
  intros wfΔ h er hl; pose proof (PreRel_length _ ρ xs xs' h) as e.
  assert (hr : r < mr) by (apply nth_error_Some; congruence).
  rewrite !inst_at_cons.
  rewrite (branch_inst_ih_fin D c (map (ren1 ρ) psL) PL⟨ρ⟩ xs ix r hc),
    (branch_inst_ih_fin D c (map (ren1 ρ) psR) PR⟨ρ⟩ xs' ix r hc) by (rewrite ?length_map, <- ?e; assumption).
  apply motive_red; [exact wfΔ| |rewrite length_map; exact (br_recLen BA r None ix er)|].
  - exact (br_finIdxRel BA r ix Δ ρ _ _ er wfΔ (argsn Δ ρ xs xs' wfΔ h ltac:(lia))
      ltac:(rewrite length_firstn; lia)).
  - pose proof (branch_rec_rel Δ ρ xs xs' r (None, ix) h er ltac:(lia)) as hx.
    rewrite inst_at_cons, (branch_inst_fin d D c (map (ren1 ρ) psL) PL⟨ρ⟩ _ ix r hc) in hx
      by first [assumption|rewrite ?length_map, ?length_firstn; lia].
    rewrite firstn_firstn, Nat.min_l in hx by lia; exact hx.
Qed.

Theorem branch_ent_ih_inf Δ (ρ : Δ ≤ Γ) xs xs' r A ix : [|- Δ] -> PreRel BR ρ xs xs' ->
  nth_error (c_recs c) r = Some (Some A, ix) -> length xs = n + mr + r ->
  RedTyEq l Δ (ih_ty (vars np) (ids np) n mr r (Some A, ix))[inst_at ρ (PL :: psL) xs]
    (ih_ty (vars np) (ids np) n mr r (Some A, ix))[inst_at ρ (PR :: psR) xs'].
Proof.
  intros wfΔ h er hl; pose proof (PreRel_length _ ρ xs xs' h) as e.
  assert (hr : r < mr) by (apply nth_error_Some; congruence).
  destruct (rec_inf_scoped D c r A ix hc er) as (_ & six).
  rewrite !inst_at_cons.
  rewrite (branch_inst_ih_inf D c (map (ren1 ρ) psL) PL⟨ρ⟩ xs A ix r hc),
    (branch_inst_ih_inf D c (map (ren1 ρ) psR) PR⟨ρ⟩ xs' A ix r hc) by (rewrite ?length_map, <- ?e; assumption).
  apply (ty_prod wfΔ); [exact (inf_dom_red Δ ρ xs xs' r A ix h er ltac:(lia))|].
  intros Δ' a b ρ' wfΔ' hab.
  pose proof (inf_idx_rel Δ ρ xs xs' r A ix Δ' ρ' a b wfΔ' h er ltac:(lia) hab) as hI.
  assert (eP : forall u P : term, (lift_by 1 P⟨ρ⟩)[u .: ρ' >> ids] = P⟨ρ' ∘w ρ⟩)
    by (intros; rewrite <- wk_comp_ren_on; exact (lift1_subst_scons _ _ _)).
  assert (ex : forall u t : term, (lift_by 1 t)[u .: ρ' >> ids] = t⟨ρ'⟩)
    by (intros; exact (lift1_subst_scons _ _ _)).
  rewrite !motive_at_subst, !App_subst, !eP, !ex.
  rewrite (inf_idx D c Γ ρ ρ' psL _ ix a lenL), (inf_idx D c Γ ρ ρ' psR _ ix b lenR)
    by first [exact six|rewrite length_firstn; lia].
  rewrite !subst_var; cbn [scons].
  apply motive_red; [exact wfΔ'|exact hI|rewrite length_map; exact (br_recLen BA r (Some A) ix er)|].
  pose proof (branch_rec_rel Δ ρ xs xs' r (Some A, ix) h er ltac:(lia)) as hx.
  rewrite inst_at_cons, (branch_inst_inf d D c (map (ren1 ρ) psL) PL⟨ρ⟩ _ A ix r hc) in hx
    by first [assumption|rewrite ?length_map, ?length_firstn; lia].
  rewrite firstn_firstn, Nat.min_l in hx by lia.
  pose proof (tm_wk ρ' wfΔ' hx) as hx'; rewrite <- wk_prod in hx'.
  pose proof (tm_app hx' hab) as happ.
  rewrite <- subst1_ren_wk_up, (inf_cod d D c Γ ρ ρ' psL _ ix a lenL) in happ
    by first [exact six|rewrite length_firstn; lia].
  exact happ.
Qed.

(** * Every entry *)

(** Each entry of the branch telescope, an argument's type, a
    recursive argument's or an induction hypothesis's, is reducible at
    related prefixes. *)
Theorem branch_ent_red Δ (ρ : Δ ≤ Γ) xs xs' T : [|- Δ] -> PreRel BR ρ xs xs' ->
  nth_error (branch_tele d D c) (length xs) = Some T ->
  RedTyEq l Δ T[inst_at ρ (PL :: psL) xs] T[inst_at ρ (PR :: psR) xs'].
Proof.
  intros wfΔ h eT.
  destruct (branch_tele_cases d D c (length xs) T eT)
    as [ha|[(r & [[A|] ix] & hj & er & ->)|(r & [[A|] ix] & hj & er & ->)]].
  - exact (branch_ent_arg RedTyEq RedTmEq l d D c hc Γ psL psR PL PR lenL lenR RA (br_argRel BA) (br_argRed BA)
      Δ ρ xs xs' T wfΔ h ha).
  - exact (branch_ent_inf Δ ρ xs xs' r A ix wfΔ h er hj).
  - exact (branch_ent_fin RedTyEq RedTmEq l d D c hc Γ psL psR PL PR lenL lenR RA (br_argRel BA) RI
      (br_recLen BA) (br_finIdxRel BA) (br_indRed BA) Δ ρ xs xs' r ix wfΔ h er hj).
  - exact (branch_ent_ih_inf Δ ρ xs xs' r A ix wfΔ h er hj).
  - exact (branch_ent_ih_fin Δ ρ xs xs' r ix wfΔ h er hj).
Qed.

End BranchEnt.

Arguments br_idxTm {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments br_motRel {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments br_recLen {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments br_argRel {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments br_argRed {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments br_finIdxRel {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments br_indRed {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments br_domRed {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments br_domRel {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments br_infIdxRel {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
