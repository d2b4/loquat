(** A constructor's η-expanded arguments along the branch telescope, for
    the eliminator of D5-Ind in its logical relation, generic over the
    terms and over a Prop-valued reducibility relation at numbered
    levels in D5's form ([L], D5's LogRel), as Families/LogRelDeclCon.v
    is. At a valid declaration's related parameters, the case's term
    relation at the data at [Γ] and a weakening is [L]'s relation at
    the family's left former ([case_red]). From the clause of the case
    for a constructor, its non-recursive arguments related along their
    telescope and its recursive arguments related at the case, an
    infinitary one by its applications, the arguments with the
    recursive ones η-expanded (Families/IotaEta.v) are related along
    the prefix of the branch telescope of the arguments
    ([eta_args_rel]): an infinitary argument's expansion is an
    abstraction, related at its Π-type by the relation's rule for
    abstractions ([tm_lam], the hypothesis of
    LibLogRel/ValidityIntroLambdaProp.v), since its body at a point is
    the argument applied there ([eta_body_rel], with its domain's
    well-formedness, [inf_dom_wf]).

    Source: Written here, for the case's term relation of
    Families/LogRelIndTm.v and the branch telescope's relation of
    Families/LogRelBranch.v (docs/plans/d5-families.md, part (i6d3a);
    the decision of 2026-11-19 in docs/process/decisions.md).

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations
  LogRelPreludeProp LogRelPropLaws RedTypeProperties.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws
  Lifts RawWeakening WellWeakening WellWeakeningLemmas.
From Loquat.MLTTTarget.Families Require Import Schema SchemaLaws LogRelTele LogRelInd
  LogRelIndTm LogRelIndTmMove LogRelIndRed BranchTele BranchInst BranchScoped LogRelBranch
  LogRelDeclTy LogRelDeclCon LogRelDeclConRed IotaEta.
Import UnscopedNotations.

Section ElimArgs.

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

(** The reducibility relation, its irrelevance, its laws, and its rules
    for Π types and abstractions. *)
Variable L : nat -> RedRel term.

Hypothesis L_equiv : forall l Γ A B R R', L l Γ A B R -> RelEquiv R R' -> L l Γ A B R'.
Hypothesis L_irr : forall l l' Γ A B B' R R', L l Γ A B R -> L l' Γ A B' R' -> RelEquiv R R'.

Local Notation RedTyEq := (RedTyEqL L).
Local Notation RedTmEq := (RedTmEqL L).

Context {RL : RedRelLaws RedTyEq RedTmEq} {RW : RedRelWkVar RedTyEq RedTmEq}.

Hypothesis ty_prod : forall {l Γ F F' G G'}, [|- Γ] ->
  (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RedTyEq l Δ F⟨ρ⟩ F'⟨ρ⟩) ->
  (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
    RedTyEq l Δ G[a .: (ρ >> ids)] G'[b .: (ρ >> ids)]) ->
  RedTyEq l Γ (Prod F G) (Prod F' G').
Hypothesis tm_lam : forall {l Γ F G A A'} {t u : term},
  RedTyEq l Γ (Prod F G) (Prod F G) -> [Γ |- A] -> [Γ |- A'] -> [Γ |- F ≅ A] -> [Γ |- F ≅ A'] ->
  (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
    RedTmEq l Δ t[a .: (ρ >> ids)] u[b .: (ρ >> ids)] G[a .: (ρ >> ids)] G[a .: (ρ >> ids)]) ->
  RedTmEq l Γ (Lam A t) (Lam A' u) (Prod F G) (Prod F G).

Section Decl.

Variables (l : nat) (Γ : list term) (d : nat) (D : decl term) (psL psR : list term).

Local Notation RI := (teleRel L l (d_idx D) psL psR).
Local Notation RAk := (fun k => teleRel L l (args_at D k) psL psR).
Local Notation RDk := (fun k r Δ0 ρ0 xs xs' => optRel L l (dom_at D k r) psL psR Δ0 ρ0 xs xs').

Hypothesis hD : nth_error Σ d = Some D.
Hypothesis hV : DeclValid L l Γ d D psL psR.
Hypothesis ind_rel : forall Δ A B (IA : IndRedTy Σ Δ A B) RI RA RD,
  IndRedAdequate IA RI RA RD (L l) -> L l Δ A B (IndRedTmEqTop IA RI RA RD).

(** * The case's relation at the data at [Γ] *)

(** At related indices, [L]'s relation at the family's left former,
    weakened by [ρ], is the case's term relation at the data at [Γ]
    and the weakening [ρ]. *)
Lemma case_red Δ (ρ : Δ ≤ Γ) is is' t u : [|- Δ] -> PreRel RI ρ is is' ->
  length is = length (d_idx D) ->
  RedTmEq l Δ t u (Ind d (map (ren1 ρ) psL) is) (Ind d (map (ren1 ρ) psL) is) <->
  IndRedTmEq d D psL RI RAk RDk Δ ρ is t u.
Proof.
  intros wfΔ hI hl.
  rewrite (caseRel_iff Σ L L_equiv L_irr l Γ d D psL psR hD hV ind_rel Δ ρ is is' t u wfΔ hI hl).
  unfold caseRel; split; intros h.
  - exact (IndRedTmEq_unmove ρ d D psL RI RAk RDk (teleRel_ext L _ _ _ _)
      (fun k => teleRel_ext L _ _ _ _) (fun k r => optRel_ext L _ _ _ _) Δ wk_id is t u h ρ
      (fun x => eq_sym (wk_comp_lunit ρ x))).
  - exact (IndRedTmEq_move ρ d D psL RI RAk RDk (teleRel_ext L _ _ _ _)
      (fun k => teleRel_ext L _ _ _ _) (fun k r => optRel_ext L _ _ _ _) Δ ρ is t u h wk_id
      (fun x => eq_sym (wk_comp_lunit ρ x))).
Qed.

Section Con.

Variables (k : nat) (c : ctor term) (PL : term).

Hypothesis hk : nth_error (d_ctors D) k = Some c.
Hypothesis hc : ctor_scoped (length (d_pars D)) c.
Hypothesis lenL : length psL = length (d_pars D).
Hypothesis lenR : length psR = length (d_pars D).
Hypothesis recLen : forall r o ix, nth_error (c_recs c) r = Some (o, ix) ->
  length ix = length (d_idx D).

Local Notation n := (length (c_args c)).
Local Notation m := (length (c_recs c)).
Local Notation RAc := (teleRel L l (c_args c) psL psR).
Local Notation BR := (branch_rel RedTmEq l d D c Γ psL PL).

(** The non-recursive arguments' relation along weakenings. *)
Lemma args_wk Δ Δ' (ρ : Δ ≤ Γ) (ρ' : Δ' ≤ Δ) xs xs' : [|- Δ'] -> PreRel RAc ρ xs xs' ->
  PreRel RAc (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs').
Proof.
  apply (teleRel_wk L L_irr l Γ _ psL psR ltac:(congruence)); rewrite lenL; exact (proj1 hc).
Qed.

(** * An infinitary recursive argument's type *)

(** An infinitary recursive argument's type, at related non-recursive
    arguments, is reducible. *)
Lemma inf_ty_red Δ (ρ : Δ ≤ Γ) xs xs' r A ix : [|- Δ] -> PreRel RAc ρ xs xs' -> length xs = n ->
  nth_error (c_recs c) r = Some (Some A, ix) ->
  RedTyEq l Δ
    (Prod A[inst (map (ren1 ρ) psL ++ xs)]
      (Ind d (map (lift_by 1) (map (ren1 ρ) psL))
        (map (subst1 (upn_subst 1 (inst (map (ren1 ρ) psL ++ xs)))) ix)))
    (Prod A[inst (map (ren1 ρ) psR ++ xs')]
      (Ind d (map (lift_by 1) (map (ren1 ρ) psR))
        (map (subst1 (upn_subst 1 (inst (map (ren1 ρ) psR ++ xs')))) ix))).
Proof.
  intros wfΔ hp hl er; pose proof (PreRel_length _ ρ xs xs' hp) as e.
  destruct (rec_inf_scoped D c r A ix hc er) as (_ & six).
  apply (ty_prod wfΔ).
  - intros Δ' ρ' wfΔ'.
    rewrite (inf_dom_at D c hc Γ ρ ρ' r A ix psL xs er lenL hl),
      (inf_dom_at D c hc Γ ρ ρ' r A ix psR xs' er lenR ltac:(lia)).
    exact (domValid L l Γ d D psL psR hV k c r A ix Δ' (ρ' ∘w ρ) _ _ hk er wfΔ'
      (args_wk Δ Δ' ρ ρ' xs xs' wfΔ' hp) ltac:(rewrite length_map; exact hl)).
  - intros Δ' a b ρ' wfΔ' hab.
    rewrite (inf_cod d D c Γ ρ ρ' psL xs ix a lenL hl six),
      (inf_cod d D c Γ ρ ρ' psR xs' ix b lenR ltac:(lia) six).
    rewrite (inf_dom_at D c hc Γ ρ ρ' r A ix psL _ er lenL hl) in hab.
    pose proof (args_wk Δ Δ' ρ ρ' xs xs' wfΔ' hp) as hW.
    assert (hl' : length (map (ren1 ρ') xs) = n) by (rewrite length_map; exact hl).
    pose proof (domValid L l Γ d D psL psR hV k c r A ix Δ' (ρ' ∘w ρ) _ _ hk er wfΔ' hW hl') as hdom.
    refine (decl_ind_red Σ L L_equiv (fun l Γ A B R R' => L_irr l l Γ A B B R R') l Γ d D psL psR
      hD _ hV Δ' (ρ' ∘w ρ) _ _ wfΔ'
      (infValid L l Γ d D psL psR hV k c r A ix Δ' (ρ' ∘w ρ) _ _ a b hk er wfΔ' hW hl'
        (tm_right L L_irr hdom hab)) _).
    + intros Δ0 A0 B0 IA RI0 RA0 RD0 h; exists (IndRedTmEqTop IA RI0 RA0 RD0); exact (ind_rel _ _ _ _ _ _ _ h).
    + rewrite length_map; exact (recLen r (Some A) ix er).
Qed.

(** Its domain, at related non-recursive arguments, is well-formed on
    either side and convertible. *)
Lemma inf_dom_wf Δ (ρ : Δ ≤ Γ) xs xs' r A ix : [|- Δ] -> PreRel RAc ρ xs xs' -> length xs = n ->
  nth_error (c_recs c) r = Some (Some A, ix) ->
  inhabited ([Δ |- A[inst (map (ren1 ρ) psL ++ xs)]] * [Δ |- A[inst (map (ren1 ρ) psR ++ xs')]]
    * [Δ |- A[inst (map (ren1 ρ) psL ++ xs)] ≅ A[inst (map (ren1 ρ) psL ++ xs)]]
    * [Δ |- A[inst (map (ren1 ρ) psL ++ xs)] ≅ A[inst (map (ren1 ρ) psR ++ xs')]])%type.
Proof.
  intros wfΔ hp hl er.
  pose proof (domValid L l Γ d D psL psR hV k c r A ix Δ ρ _ _ hk er wfΔ hp hl) as hdom.
  destruct (rr_escape_ty hdom) as [[tyL tyR cLR]].
  destruct (rr_escape_ty (rr_ty_refl_l hdom)) as [[_ _ cLL]].
  constructor; exact (tyL, tyR, cLL, cLR).
Qed.

(** * The η-expanded arguments *)

(** An infinitary recursive argument's η-expansion: its bodies at
    points related at the domain are related at the family's former at
    the indices those points give, when the argument's applications are
    related at the case. *)
Lemma eta_body_rel Δ (ρ : Δ ≤ Γ) xs xs' r A ix y y' : [|- Δ] -> PreRel RAc ρ xs xs' -> length xs = n ->
  nth_error (c_recs c) r = Some (Some A, ix) ->
  (forall Δ' (ρ' : Δ' ≤ Δ) a a', [|- Δ'] ->
    RDk k r Δ' (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs') a a' ->
    IndRedTmEq d D psL RI RAk RDk Δ' (ρ' ∘w ρ)
      (map (subst1 (inst_at (ρ' ∘w ρ) psL (map (ren1 ρ') xs ++ a :: nil))) ix)
      (App (ren1 ρ' y) a) (App (ren1 ρ' y') a')) ->
  forall Δ' a b (ρ' : Δ' ≤ Δ), [|- Δ'] ->
  RedTmEq l Δ' a b A[inst (map (ren1 ρ) psL ++ xs)]⟨ρ'⟩ A[inst (map (ren1 ρ) psL ++ xs)]⟨ρ'⟩ ->
  RedTmEq l Δ' (App (lift_by 1 y) (ids 0))[a .: ρ' >> ids] (App (lift_by 1 y') (ids 0))[b .: ρ' >> ids]
    (Ind d (map (lift_by 1) (map (ren1 ρ) psL))
      (map (subst1 (upn_subst 1 (inst (map (ren1 ρ) psL ++ xs)))) ix))[a .: ρ' >> ids]
    (Ind d (map (lift_by 1) (map (ren1 ρ) psL))
      (map (subst1 (upn_subst 1 (inst (map (ren1 ρ) psL ++ xs)))) ix))[a .: ρ' >> ids].
Proof.
  intros wfΔ hp hl er infRel Δ' a b ρ' wfΔ' hab.
  destruct (rec_inf_scoped D c r A ix hc er) as (_ & six).
  rewrite !eta_body_inst, (inf_cod d D c Γ ρ ρ' psL xs ix a lenL hl six).
  rewrite (inf_dom_at D c hc Γ ρ ρ' r A ix psL _ er lenL hl) in hab.
  pose proof (args_wk Δ Δ' ρ ρ' xs xs' wfΔ' hp) as hW.
  assert (hl' : length (map (ren1 ρ') xs) = n) by (rewrite length_map; exact hl).
  pose proof (domValid L l Γ d D psL psR hV k c r A ix Δ' (ρ' ∘w ρ) _ _ hk er wfΔ' hW hl') as hdom'.
  pose proof (tm_right L L_irr hdom' hab) as hab'.
  refine (proj2 (case_red Δ' (ρ' ∘w ρ) _ _ _ _ wfΔ'
    (infValid L l Γ d D psL psR hV k c r A ix Δ' (ρ' ∘w ρ) _ _ a b hk er wfΔ' hW hl' hab') _) _).
  - rewrite length_map; exact (recLen r (Some A) ix er).
  - apply (infRel Δ' ρ' a b wfΔ').
    cbn beta; unfold optRel, dom_at; rewrite hk, er; exact hab'.
Qed.

(** From the clause of the case for the constructor [k]: its
    non-recursive arguments [xs] and [xs'] related along their
    telescope, its finitary recursive arguments related at the case at
    their indices, and its infinitary ones applied at every weakening
    to points related at their domain, the arguments with the
    recursive ones η-expanded are related along the branch telescope's
    prefix of arguments. *)
Theorem eta_args_rel Δ (ρ : Δ ≤ Γ) xs xs' ys ys' : [|- Δ] ->
  PreRel RAc ρ xs xs' -> length xs = n -> length ys = m -> length ys' = m ->
  (forall r ix, nth_error (c_recs c) r = Some (None, ix) ->
    IndRedTmEq d D psL RI RAk RDk Δ ρ (map (subst1 (inst_at ρ psL xs)) ix)
      (nth r ys fam_dflt) (nth r ys' fam_dflt)) ->
  (forall r T ix, nth_error (c_recs c) r = Some (Some T, ix) ->
    forall Δ' (ρ' : Δ' ≤ Δ) a a', [|- Δ'] ->
    RDk k r Δ' (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs') a a' ->
    IndRedTmEq d D psL RI RAk RDk Δ' (ρ' ∘w ρ)
      (map (subst1 (inst_at (ρ' ∘w ρ) psL (map (ren1 ρ') xs ++ a :: nil))) ix)
      (App (ren1 ρ' (nth r ys fam_dflt)) a) (App (ren1 ρ' (nth r ys' fam_dflt)) a')) ->
  PreRel BR ρ (eta_args (map (ren1 ρ) psL) c (xs ++ ys)) (eta_args (map (ren1 ρ) psR) c (xs' ++ ys')).
Proof.
  intros wfΔ hp hl hy hy' finRel infRel; pose proof (PreRel_length _ ρ xs xs' hp) as e.
  assert (hn : n <= length (xs ++ ys)) by (rewrite length_app; lia).
  assert (hn' : n <= length (xs' ++ ys')) by (rewrite length_app; lia).
  assert (fx : firstn n (xs ++ ys) = xs) by (rewrite firstn_app; replace (n - length xs) with 0 by lia;
    rewrite firstn_all2 by lia; cbn [firstn]; apply app_nil_r).
  assert (fx' : firstn n (xs' ++ ys') = xs') by (rewrite firstn_app; replace (n - length xs') with 0 by lia;
    rewrite firstn_all2 by lia; cbn [firstn]; apply app_nil_r).
  apply (PreRel_of_nth BR ρ _ _ fam_dflt); [rewrite !length_eta_args by assumption; reflexivity|].
  rewrite length_eta_args by exact hn; intros j hj hpre T hT.
  rewrite length_firstn, length_eta_args, Nat.min_l in hT by first [exact hn|lia].
  assert (hlj : length (firstn j (eta_args (map (ren1 ρ) psL) c (xs ++ ys))) = j)
    by (rewrite length_firstn, length_eta_args by exact hn; lia).
  destruct (Nat.lt_ge_cases j n) as [hjn|hjn].
  (* A non-recursive argument. *)
  - assert (fj : forall ps zs, length zs = n -> forall ws,
      firstn j (eta_args ps c (zs ++ ws)) = firstn j zs).
    { intros ps zs hz ws.
      transitivity (firstn j (firstn n (eta_args ps c (zs ++ ws))));
        [rewrite firstn_firstn, Nat.min_l by lia; reflexivity|].
      rewrite firstn_eta_args by (rewrite length_app; lia).
      rewrite firstn_app; replace (n - length zs) with 0 by lia; cbn [firstn].
      rewrite app_nil_r, firstn_firstn, Nat.min_l by lia; reflexivity. }
    rewrite (fj _ xs hl), (nth_eta_args_arg c _ _ j hjn hn), app_nth1 by lia.
    rewrite (nth_eta_args_arg c _ _ j hjn hn'), app_nth1 by lia.
    destruct (nth_error (c_args c) j) as [T0|] eqn:eT0;
      [|apply nth_error_None in eT0; lia].
    rewrite (branch_tele_arg d D c j T0 eT0) in hT; injection hT as <-.
    destruct (PreRel_nth RAc ρ xs xs' fam_dflt hp j ltac:(lia)) as (_ & hr).
    unfold teleRel, optRel in hr; rewrite length_firstn, Nat.min_l, eT0 in hr by lia.
    rewrite inst_at_cons, (branch_inst_arg D c (map (ren1 ρ) psL) PL⟨ρ⟩ (firstn j xs) T0 hc)
      by (rewrite ?length_map, ?length_firstn, ?Nat.min_l; first [exact lenL|lia|exact eT0]).
    exact (tm_left L L_irr hr).
  (* A recursive argument. *)
  - destruct (Nat.le_exists_sub n j hjn) as (r & -> & _); rewrite Nat.add_comm in *.
    assert (hr : r < m) by lia.
    destruct (nth_error (c_recs c) r) as [ra|] eqn:er; [|apply nth_error_None in er; lia].
    rewrite (branch_tele_rec d D c r ra er) in hT; injection hT as <-.
    rewrite !(nth_eta_args_rec c _ _ r ra) by assumption; rewrite fx, fx', !app_nth2 by lia.
    rewrite <- e, hl, Nat.add_sub_swap, Nat.sub_diag by lia; cbn [Nat.add].
    assert (fpre : firstn n (firstn (n + r) (eta_args (map (ren1 ρ) psL) c (xs ++ ys))) = xs).
    { rewrite firstn_firstn, Nat.min_l by lia; rewrite firstn_eta_args by exact hn; exact fx. }
    rewrite inst_at_cons.
    destruct ra as [[A|] ix].
    (* Infinitary: its expansion, by the rule for abstractions. *)
    + rewrite (branch_inst_inf d D c (map (ren1 ρ) psL) PL⟨ρ⟩ _ A ix r hc) by
        first [rewrite length_map; exact lenL|exact er|rewrite hlj; lia].
      rewrite fpre; cbn [eta_rec].
      pose proof (inf_ty_red Δ ρ xs xs' r A ix wfΔ hp hl er) as hΠ.
      destruct (inf_dom_wf Δ ρ xs xs' r A ix wfΔ hp hl er) as [[[[tyL tyR] cLL] cLR]].
      exact (tm_lam (rr_ty_refl_l hΠ) tyL tyR cLL cLR
        (eta_body_rel Δ ρ xs xs' r A ix _ _ wfΔ hp hl er (infRel r A ix er))).
    (* Finitary: as it is. *)
    + rewrite (branch_inst_fin d D c (map (ren1 ρ) psL) PL⟨ρ⟩ _ ix r hc) by
        first [rewrite length_map; exact lenL|exact er|rewrite hlj; lia].
      rewrite fpre; cbn [eta_rec].
      refine (proj2 (case_red Δ ρ _ _ _ _ wfΔ
        (finValid L l Γ d D psL psR hV k c r ix Δ ρ _ _ hk er wfΔ hp hl) _) _).
      * rewrite length_map; exact (recLen r None ix er).
      * exact (finRel r ix er).
Qed.

End Con.

End Decl.

End ElimArgs.
