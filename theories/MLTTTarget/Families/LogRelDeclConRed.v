(** The constructor of D5-Ind's family at related parameters of a valid
    declaration, its second part, for the logical relation of D5-Ind,
    generic over the terms and over a Prop-valued reducibility relation
    at numbered levels in D5's form ([L], D5's LogRel), as
    Families/LogRelDeclCon.v is. A related branch prefix's infinitary
    recursive arguments, applied under a weakening to points related at
    their domain's canonical relation, are related at the case of the
    family at their indices, moved to the weakened data
    ([con_inf], by Families/LogRelIndTmMove.v). With the parts of
    Families/LogRelDeclCon.v, the constructor applied to the parameters
    and to a related prefix is related at the family's left former
    ([con_red]), given the parameters' conversion and the constructor's
    typing and conversion; so the branch types at related parameters
    and related motives are reducibly convertible without the
    hypothesis [conRel] of Families/LogRelDeclTy.v
    ([branch_ty_valid_con]). Part (i6d2b2) of
    docs/plans/d5-families.md.

    Source: Written here, for the canonical relations of
    Families/LogRelIndRed.v and the case's term relation of
    Families/LogRelIndTm.v.

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations
  LogRelPreludeProp LogRelPropLaws RedTypeProperties RedTermBaseProperties.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws RawWeakening
  Lifts WellWeakening WellWeakeningLemmas WeakeningSubstLemmas.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws Congruence LogRelTele LogRelInd
  LogRelIndTm LogRelIndWk LogRelIndTmExt LogRelIndTmMove LogRelIndRed BranchTele BranchInst
  BranchScoped LogRelBranch LogRelDeclTy LogRelDeclCon.
Import UnscopedNotations.

Section DeclConRed.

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
  `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
  (Σ : fsig term).

(** The reducibility relation, its irrelevance, its laws and its rule
    for application. *)
Variable L : nat -> RedRel term.

Hypothesis L_equiv : forall l Γ A B R R', L l Γ A B R -> RelEquiv R R' -> L l Γ A B R'.
Hypothesis L_irr : forall l l' Γ A B B' R R', L l Γ A B R -> L l' Γ A B' R' -> RelEquiv R R'.

Local Notation RedTyEq := (RedTyEqL L).
Local Notation RedTmEq := (RedTmEqL L).

Context {RP : RedRelPER RedTyEq RedTmEq} {RW : RedRelWkVar RedTyEq RedTmEq}.

Hypothesis tm_app : forall {l Γ F G t t' u u'},
  RedTmEq l Γ t t' (Prod F G) (Prod F G) -> RedTmEq l Γ u u' F F ->
  RedTmEq l Γ (App t u) (App t' u') G[u..] G[u..].

(** The canonical relations hold at weakenings equal as renamings. *)
Lemma inst_at_wk_ext {Γ Δ} (ρ1 ρ2 : Δ ≤ Γ) ps xs :
  Morphisms.pointwise_relation nat eq ρ1 ρ2 -> inst_at ρ1 ps xs = inst_at ρ2 ps xs.
Proof. intros e; unfold inst_at; now rewrite (map_ren_wk_ext ρ1 ρ2 ps e). Qed.

Lemma optRel_ext {Γ} l o psL psR :
  TeleExt (Γ := Γ) (fun Δ ρ xs xs' => optRel L l o psL psR Δ ρ xs xs').
Proof.
  intros Δ ρ1 ρ2 ts us t u e; unfold optRel; destruct o as [T|]; [|trivial].
  now rewrite !(inst_at_wk_ext ρ1 ρ2 _ _ e).
Qed.

Lemma teleRel_ext {Γ} l Ts psL psR : TeleExt (Γ := Γ) (teleRel L l Ts psL psR).
Proof. intros Δ ρ1 ρ2 ts us t u; exact (optRel_ext l (nth_error Ts (length ts)) psL psR Δ ρ1 ρ2 ts us t u). Qed.

Section Decl.

Variables (l : nat) (Γ : list term) (d : nat) (D : decl term) (psL psR : list term).

Local Notation RI := (teleRel L l (d_idx D) psL psR).
Local Notation RAk := (fun k => teleRel L l (args_at D k) psL psR).
Local Notation RDk := (fun k r Δ0 ρ0 xs xs' => optRel L l (dom_at D k r) psL psR Δ0 ρ0 xs xs').

(** The case's term relation at the data weakened by [ρ]. *)
Local Notation IndW ρ :=
  (IndRedTmEq d D (map (ren1 ρ) psL) (TeleWk ρ RI) (fun k => TeleWk ρ (RAk k))
    (fun k r => TeleWk ρ (RDk k r))).

Hypothesis hD : nth_error Σ d = Some D.
Hypothesis hV : DeclValid L l Γ d D psL psR.
Hypothesis ind_rel : forall Δ A B (IA : IndRedTy Σ Δ A B) RI RA RD,
  IndRedAdequate IA RI RA RD (L l) -> L l Δ A B (IndRedTmEqTop IA RI RA RD).

(** The case at [ρ' ∘w ρ] is the case at the data weakened by [ρ], at
    [ρ' ∘w wk_id]. *)
Lemma case_move {Δ Δ'} (ρ : Δ ≤ Γ) (ρ' : Δ' ≤ Δ) is t u :
  caseRel L l Γ d D psL psR (ρ' ∘w ρ) is t u -> IndW ρ Δ' (ρ' ∘w wk_id) is t u.
Proof.
  intros h.
  pose proof (IndRedTmEq_unmove (ρ' ∘w ρ) d D psL RI RAk RDk (teleRel_ext _ _ _ _)
    (fun k => teleRel_ext _ _ _ _) (fun k r => optRel_ext _ _ _ _) Δ' wk_id is t u h (ρ' ∘w ρ)
    (fun x => eq_sym (wk_comp_lunit _ x))) as h'.
  refine (IndRedTmEq_move ρ d D psL RI RAk RDk (teleRel_ext _ _ _ _)
    (fun k => teleRel_ext _ _ _ _) (fun k r => optRel_ext _ _ _ _) Δ' (ρ' ∘w ρ) is t u h'
    (ρ' ∘w wk_id) _).
  exact (wk_comp_move ρ ρ wk_id ρ' (fun x => eq_sym (wk_comp_lunit ρ x))).
Qed.

Section Con.

(** The constructor [k] of [D], scoped, and a motive [PL]. *)
Variables (k : nat) (c : ctor term) (PL : term).

Hypothesis hk : nth_error (d_ctors D) k = Some c.
Hypothesis hc : ctor_scoped (length (d_pars D)) c.
Hypothesis lenL : length psL = length (d_pars D).
Hypothesis lenR : length psR = length (d_pars D).
Hypothesis recLen : forall r o ix, nth_error (c_recs c) r = Some (o, ix) ->
  length ix = length (d_idx D).

Local Notation n := (length (c_args c)).
Local Notation RAc := (teleRel L l (c_args c) psL psR).
Local Notation BR := (branch_rel RedTmEq l d D c Γ psL PL).

(** * The infinitary recursive arguments *)

(** An infinitary recursive argument of a related list, applied under
    a weakening to points related at its domain, is related at the
    family's case at its indices, at the weakened data. *)
Lemma con_inf Δ (ρ : Δ ≤ Γ) xs xs' r A ix : [|- Δ] -> PreRel BR ρ xs xs' ->
  nth_error (c_recs c) r = Some (Some A, ix) -> n + r < length xs ->
  forall Δ' (ρ' : Δ' ≤ Δ) a a', [|- Δ'] ->
  TeleWk ρ (RDk k r) Δ' (ρ' ∘w wk_id) (map (ren1 ρ') (firstn n xs)) (map (ren1 ρ') (firstn n xs'))
    a a' ->
  IndW ρ Δ' (ρ' ∘w wk_id)
    (map (subst1 (inst_at (ρ' ∘w wk_id) (map (ren1 ρ) psL) (map (ren1 ρ') (firstn n xs) ++ a :: nil)))
      ix)
    (App (ren1 ρ' (nth (n + r) xs fam_dflt)) a) (App (ren1 ρ' (nth (n + r) xs' fam_dflt)) a').
Proof.
  intros wfΔ h er hlt Δ' ρ' a a' wfΔ' ha.
  destruct (rec_inf_scoped D c r A ix hc er) as (_ & six).
  pose proof (PreRel_length _ ρ xs xs' h) as e.
  assert (ln : length (firstn n xs) = n) by (rewrite length_firstn; lia).
  assert (ln' : length (map (ren1 ρ') (firstn n xs)) = n) by (rewrite length_map; exact ln).
  assert (eρ : Morphisms.pointwise_relation nat eq (ρ' ∘w ρ) ((ρ' ∘w wk_id) ∘w ρ))
    by exact (wk_comp_move ρ ρ wk_id ρ' (fun x => eq_sym (wk_comp_lunit ρ x))).
  (* The point, related at the domain at [ρ' ∘w ρ]. *)
  unfold TeleWk, optRel, dom_at in ha; rewrite hk, er in ha.
  rewrite !(inst_at_wk_ext _ (ρ' ∘w ρ) _ _ (fun x => eq_sym (eρ x))) in ha.
  pose proof (tm_left L L_irr ha) as hab.
  rewrite <- (inf_dom_at D c hc Γ ρ ρ' r A ix psL _ er lenL ln) in hab.
  (* The entry, a function into the family. *)
  destruct (PreRel_nth _ ρ xs xs' fam_dflt h (n + r) hlt) as [hp hent].
  assert (lp : length (firstn (n + r) xs) = n + r) by (rewrite length_firstn; lia).
  unfold branch_rel in hent; rewrite lp in hent.
  specialize (hent _ (branch_tele_rec d D c r (Some A, ix) er)).
  rewrite inst_at_cons, (branch_inst_inf d D c (map (ren1 ρ) psL) PL⟨ρ⟩ _ A ix r hc) in hent
    by first [assumption|rewrite ?length_map, ?length_firstn; lia].
  rewrite firstn_firstn, Nat.min_l in hent by lia.
  pose proof (rr_tm_wk ρ' wfΔ' hent) as hx; rewrite <- wk_prod in hx.
  pose proof (tm_app hx hab) as happ.
  rewrite <- subst1_ren_wk_up, (inf_cod d D c Γ ρ ρ' psL _ ix a lenL) in happ
    by first [exact six|exact ln].
  (* The case at [ρ' ∘w ρ], moved. *)
  rewrite <- (inst_at_move ρ d psL RAk RDk (ρ' ∘w ρ) (ρ' ∘w wk_id) _ eρ).
  apply case_move.
  refine (proj1 (caseRel_iff Σ L L_equiv L_irr l Γ d D psL psR hD hV ind_rel Δ' (ρ' ∘w ρ) _
    (map (subst1 (inst_at (ρ' ∘w ρ) psR (map (ren1 ρ') (firstn n xs') ++ a' :: nil))) ix) _ _
    wfΔ' _ _) happ).
  - refine (infValid L l Γ d D psL psR hV k c r A ix Δ' (ρ' ∘w ρ) _ _ a a' hk er wfΔ' _ ln' ha).
    exact (branch_rel_argsn_wk RedTmEq l (fun Γ Δ ρ t t' A wfΔ h => rr_tm_wk ρ wfΔ h) d D c hc
      Γ psL psR PL lenL lenR RAc (arg_of_left L L_irr l Γ d D psL psR hV k c hk)
      Δ Δ' ρ ρ' xs xs' wfΔ' h ltac:(lia)).
  - rewrite length_map; exact (recLen r (Some A) ix er).
Qed.

(** * The constructor *)

(** The parameters' conversion, and the constructor applied to a
    related prefix typed and convertible at the family's left
    former. *)
Hypothesis retLen : length (c_ret c) = length (d_idx D).
Hypothesis parConvL : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
  tele_conv Δ nil (map (ren1 ρ) psL) (map (ren1 ρ) psL) (d_pars D).
Hypothesis parConvR : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
  tele_conv Δ nil (map (ren1 ρ) psR) (map (ren1 ρ) psL) (d_pars D).

Local Notation conTy ρ xs := (Ind d (map (ren1 ρ) psL) (con_ret c (map (ren1 ρ) psL) xs)).

Hypothesis conTyL : forall Δ (ρ : Δ ≤ Γ) xs xs', [|- Δ] -> PreRel BR ρ xs xs' ->
  length xs = n + length (c_recs c) -> [Δ |- Con d k (map (ren1 ρ) psL) xs : conTy ρ xs].
Hypothesis conTyR : forall Δ (ρ : Δ ≤ Γ) xs xs', [|- Δ] -> PreRel BR ρ xs xs' ->
  length xs = n + length (c_recs c) -> [Δ |- Con d k (map (ren1 ρ) psR) xs' : conTy ρ xs].
Hypothesis conConv : forall Δ (ρ : Δ ≤ Γ) xs xs', [|- Δ] -> PreRel BR ρ xs xs' ->
  length xs = n + length (c_recs c) ->
  [Δ |- Con d k (map (ren1 ρ) psL) xs ≅ Con d k (map (ren1 ρ) psR) xs' : conTy ρ xs].

(** The constructor applied to the parameters and a related prefix is
    related at the family's left former. *)
Theorem con_red Δ (ρ : Δ ≤ Γ) xs xs' : [|- Δ] -> PreRel BR ρ xs xs' ->
  length xs = n + length (c_recs c) ->
  RedTmEq l Δ (Con d k (map (ren1 ρ) psL) xs) (Con d k (map (ren1 ρ) psR) xs') (conTy ρ xs) (conTy ρ xs).
Proof.
  intros wfΔ h hl; pose proof (PreRel_length _ ρ xs xs' h) as e.
  assert (hpa : PreRel RAc ρ (firstn n xs) (firstn n xs')).
  { exact (branch_rel_argsn RedTmEq l d D c hc Γ psL psR PL lenL lenR RAc
      (arg_of_left L L_irr l Γ d D psL psR hV k c hk) Δ ρ xs xs' wfΔ h ltac:(lia)). }
  assert (ln : length (firstn n xs) = n) by (rewrite length_firstn; lia).
  change (con_ret c (map (ren1 ρ) psL) xs) with (map (subst1 (inst_at ρ psL (firstn n xs))) (c_ret c)).
  refine (proj2 (caseRel_iff Σ L L_equiv L_irr l Γ d D psL psR hD hV ind_rel Δ ρ _
    (map (subst1 (inst_at ρ psR (firstn n xs'))) (c_ret c)) _ _ wfΔ
    (retValid L l Γ d D psL psR hV k c Δ ρ _ _ hk wfΔ hpa ln)
    ltac:(rewrite length_map; exact retLen)) _).
  unfold caseRel; econstructor.
  1,2,3: unfold tyAt; rewrite map_wk_id.
  - apply redtmwf_refl; exact (conTyL Δ ρ xs xs' wfΔ h hl).
  - apply redtmwf_refl; exact (conTyR Δ ρ xs xs' wfΔ h hl).
  - exact (conConv Δ ρ xs xs' wfΔ h hl).
  - replace (Con d k (map (ren1 ρ) psL) xs) with (Con d k (map (ren1 ρ) psL) (firstn n xs ++ skipn n xs))
      by now rewrite firstn_skipn.
    replace (Con d k (map (ren1 ρ) psR) xs') with (Con d k (map (ren1 ρ) psR) (firstn n xs' ++ skipn n xs'))
      by now rewrite firstn_skipn.
    eapply conReq with (c := c); [exact hk|..].
    + rewrite map_wk_id; exact (parConvL Δ ρ wfΔ).
    + rewrite map_wk_id; exact (parConvR Δ ρ wfΔ).
    + exact (con_args L L_irr l Γ d D psL psR hV k c PL hk hc lenL lenR Δ ρ xs xs' wfΔ h ltac:(lia)).
    + exact (con_args_wk L L_irr l Γ d D psL psR hV k c PL hk hc lenL lenR Δ ρ xs xs' h ltac:(lia)).
    + exact ln.
    + exact (con_ret_l L L_irr l Γ d D psL psR hV k c hk Δ ρ _ _ wfΔ hpa ln).
    + exact (con_ret_r L L_irr l Γ d D psL psR hV k c hk Δ ρ _ _ wfΔ hpa ln).
    + rewrite length_skipn; lia.
    + rewrite length_skipn; lia.
    + intros r ix er; rewrite !nth_skipn, inst_at_wk_id.
      assert (r < length (c_recs c)) by (apply nth_error_Some; congruence).
      exact (con_fin Σ L L_equiv L_irr l Γ d D psL psR hD hV ind_rel k c PL hk hc lenL lenR recLen
        Δ ρ xs xs' r ix wfΔ h er ltac:(lia)).
    + intros r T ix er Δ' ρ' a a' wfΔ' ha; rewrite !nth_skipn.
      assert (r < length (c_recs c)) by (apply nth_error_Some; congruence).
      exact (con_inf Δ ρ xs xs' r T ix wfΔ h er ltac:(lia) Δ' ρ' a a' wfΔ' ha).
Qed.

(** * The branch types *)

(** The branch types at related parameters and related motives are
    reducibly convertible, given the constructor's judgments. *)
Theorem branch_ty_valid_con (um : nat) (PR : term) :
  tele_scoped (length (d_pars D)) (d_idx D) ->
  (forall {l Γ F F' G G'}, [|- Γ] ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RedTyEq l Δ F⟨ρ⟩ F'⟨ρ⟩) ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
      RedTyEq l Δ G[a .: (ρ >> ids)] G'[b .: (ρ >> ids)]) ->
    RedTyEq l Γ (Prod F G) (Prod F' G')) ->
  (forall Δ t t', [|- Δ] -> RedTmEq l Δ t t' (Sort um) (Sort um) -> RedTyEq l Δ (El t) (El t')) ->
  RedTmEq l Γ PL PR (motive_ty d D psL um) (motive_ty d D psL um) ->
  [|- Γ] -> RedTyEq l Γ (branch_ty d D psL PL k c) (branch_ty d D psR PR k c).
Proof.
  intros scIdx ty_prod tm_el motRel.
  refine (branch_ty_valid Σ L L_equiv L_irr l Γ d D psL psR hD hV lenL lenR scIdx _ ty_prod
    um k c PL PR hk hc recLen retLen (@tm_app) tm_el motRel con_red).
  intros Δ A B IA RI RA RD h; exists (IndRedTmEqTop IA RI RA RD); exact (ind_rel Δ A B IA RI RA RD h).
Qed.

End Con.

End Decl.
End DeclConRed.
