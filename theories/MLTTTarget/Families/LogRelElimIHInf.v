(** An infinitary induction hypothesis of D5-Ind's ι-reduct, for the
    eliminator in its logical relation, generic over the terms and over
    a Prop-valued reducibility relation at numbered levels in D5's form
    ([L], D5's LogRel), as Families/LogRelElimArgs.v is. Given the
    case's relation at an infinitary recursive argument's applications
    and the eliminator's relation there, the hypothesis, an abstraction
    whose body at a point is the eliminator at the argument applied
    there (Families/IotaEta.v), is related at its type in the branch
    telescope at a prefix whose recursive argument is the argument's
    η-expansion ([ih_inf_rel]). That type at a point is the motive at
    the expansion applied there, a β-redex: the redex and the argument
    applied are related at the family by β on one side ([tm_beta], the
    lemma [lam_beta_wk_prop] of LibLogRel/LogRelIntroLambdaProp.v), so
    the motive gives reducibly convertible types.

    Source: Written here, for the ι-reduct of Families/IotaEta.v and the
    branch telescope's relation of Families/LogRelBranch.v
    (docs/plans/d5-families.md, part (i6d3b1)).

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations
  LogRelPreludeProp LogRelPropLaws RedTypeProperties.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws
  Lifts RawWeakening WellWeakening WellWeakeningLemmas.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws LogRelTele LogRelInd
  LogRelIndTm LogRelIndRed LogRelIndWk BranchInst BranchScoped LogRelBranch LogRelBranchEnt
  LogRelMotiveApp LogRelDeclTy IotaEta LogRelElimArgs.
Import UnscopedNotations.

Section ElimIH.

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
    for Π types, abstractions, β on one side, application and the
    decoding of a universe [U um]. *)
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
Hypothesis tm_beta : forall {l Γ F G A} {t u : term},
  RedTyEq l Γ (Prod F G) (Prod F G) -> [Γ |- A] -> [Γ |- F ≅ A] ->
  (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
    RedTmEq l Δ t[a .: (ρ >> ids)] u[b .: (ρ >> ids)] G[a .: (ρ >> ids)] G[a .: (ρ >> ids)]) ->
  forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
  RedTmEq l Δ (App (Lam A t)⟨ρ⟩ a) u[b .: (ρ >> ids)] G[a .: (ρ >> ids)] G[a .: (ρ >> ids)].
Hypothesis tm_app : forall {l Γ F G t t' u u'},
  RedTmEq l Γ t t' (Prod F G) (Prod F G) -> RedTmEq l Γ u u' F F ->
  RedTmEq l Γ (App t u) (App t' u') G[u..] G[u..].

Section Decl.

Variables (l um : nat) (Γ : list term) (d : nat) (D : decl term) (psL psR : list term).

Local Notation np := (length (d_pars D)).
Local Notation RI := (teleRel L l (d_idx D) psL psR).
Local Notation RAk := (fun k => teleRel L l (args_at D k) psL psR).
Local Notation RDk := (fun k r Δ0 ρ0 xs xs' => optRel L l (dom_at D k r) psL psR Δ0 ρ0 xs xs').

Hypothesis hD : nth_error Σ d = Some D.
Hypothesis hV : DeclValid L l Γ d D psL psR.
Hypothesis ind_rel : forall Δ A B (IA : IndRedTy Σ Δ A B) RI RA RD,
  IndRedAdequate IA RI RA RD (L l) -> L l Δ A B (IndRedTmEqTop IA RI RA RD).
Hypothesis scIdx : tele_scoped np (d_idx D).
Hypothesis tm_el : forall Δ t t', [|- Δ] ->
  RedTmEq l Δ t t' (Sort um) (Sort um) -> RedTyEq l Δ (El t) (El t').

Section Con.

Variables (k : nat) (c : ctor term) (PL PR : term) (bsL bsR : list term).

Hypothesis hk : nth_error (d_ctors D) k = Some c.
Hypothesis hc : ctor_scoped np c.
Hypothesis lenL : length psL = np.
Hypothesis lenR : length psR = np.
Hypothesis recLen : forall r o ix, nth_error (c_recs c) r = Some (o, ix) ->
  length ix = length (d_idx D).
Hypothesis motRel : RedTmEq l Γ PL PR (motive_ty d D psL um) (motive_ty d D psL um).

Local Notation n := (length (c_args c)).
Local Notation m := (length (c_recs c)).
Local Notation RAc := (teleRel L l (c_args c) psL psR).
Local Notation BR := (branch_rel RedTmEq l d D c Γ psL PL).

Let BA := branch_adequate Σ L L_equiv L_irr l Γ d D psL psR hD hV
  (fun Δ A B IA RI RA RD h => ex_intro _ (IndRedTmEqTop IA RI RA RD) (ind_rel Δ A B IA RI RA RD h))
  um k c PL PR hk recLen motRel.

Local Notation tmwk := (fun Γ Δ ρ t t' A wfΔ h => rr_tm_wk (Γ := Γ) (Δ := Δ) (t := t) (u := t') (A := A) ρ wfΔ h).
Local Notation etaBody := (eta_body_rel Σ L L_equiv L_irr l Γ d D psL psR hD hV ind_rel k c hk hc
  lenL lenR recLen).
Local Notation infTy := (inf_ty_red Σ L L_equiv L_irr (@ty_prod) l Γ d D psL psR hD hV ind_rel k c hk hc
  lenL lenR recLen).
Local Notation infDom := (inf_dom_wf L l Γ d D psL psR hV k c hk).
Local Notation ihInf := (branch_ent_ih_inf RedTyEq RedTmEq l um tmwk (@tm_app) tm_el d D c hc scIdx
  Γ psL psR PL PR lenL lenR RI RAc (domRel L l Γ psL psR c) BA (@ty_prod)).
Local Notation motRed := (motive_app_red d D scIdx RedTyEq l l um RedTmEq (@tm_app) tmwk tm_el
  Γ psL RI PL PR lenL (br_idxTm BA) motRel).

(** The indices of the [r]-th recursive argument at a point [a]. *)
Local Notation ixAt ρ ρ' ps xs ix a :=
  (map (subst1 (inst_at (ρ' ∘w ρ) ps (map (ren1 ρ') xs ++ a :: nil))) ix).

(** * An infinitary induction hypothesis *)

(** Given the case's relation at an infinitary recursive argument's
    applications and the eliminator's there, its induction hypothesis
    is related at its type in the branch telescope, at a related prefix
    whose recursive argument there is the argument's η-expansion. *)
Lemma ih_inf_rel Δ (ρ : Δ ≤ Γ) xs xs' ys ys' r A ix pre pre' : [|- Δ] ->
  PreRel RAc ρ xs xs' -> length xs = n -> nth_error (c_recs c) r = Some (Some A, ix) ->
  PreRel BR ρ pre pre' -> length pre = n + m + r -> firstn n pre = xs ->
  nth (n + r) pre fam_dflt = eta_rec (map (ren1 ρ) psL ++ xs) (Some A, ix) (nth r ys fam_dflt) ->
  (forall Δ' (ρ' : Δ' ≤ Δ) a a', [|- Δ'] ->
    RDk k r Δ' (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs') a a' ->
    IndRedTmEq d D psL RI RAk RDk Δ' (ρ' ∘w ρ) (ixAt ρ ρ' psL xs ix a)
      (App (ren1 ρ' (nth r ys fam_dflt)) a) (App (ren1 ρ' (nth r ys' fam_dflt)) a')) ->
  (forall Δ' (ρ' : Δ' ≤ Δ) a a', [|- Δ'] ->
    RDk k r Δ' (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs') a a' ->
    RedTmEq l Δ'
      (Elim d (map (ren1 (ρ' ∘w ρ)) psL) PL⟨ρ' ∘w ρ⟩ (map (ren1 (ρ' ∘w ρ)) bsL) (ixAt ρ ρ' psL xs ix a)
        (App (ren1 ρ' (nth r ys fam_dflt)) a))
      (Elim d (map (ren1 (ρ' ∘w ρ)) psR) PR⟨ρ' ∘w ρ⟩ (map (ren1 (ρ' ∘w ρ)) bsR) (ixAt ρ ρ' psR xs' ix a')
        (App (ren1 ρ' (nth r ys' fam_dflt)) a'))
      (motive_at PL⟨ρ' ∘w ρ⟩ (ixAt ρ ρ' psL xs ix a) (App (ren1 ρ' (nth r ys fam_dflt)) a))
      (motive_at PL⟨ρ' ∘w ρ⟩ (ixAt ρ ρ' psL xs ix a) (App (ren1 ρ' (nth r ys fam_dflt)) a))) ->
  RedTmEq l Δ
    (ih_val d (map (ren1 ρ) psL) PL⟨ρ⟩ (map (ren1 ρ) bsL) n (xs ++ ys) r (Some A, ix))
    (ih_val d (map (ren1 ρ) psR) PR⟨ρ⟩ (map (ren1 ρ) bsR) n (xs' ++ ys') r (Some A, ix))
    (ih_ty (vars np) (ids np) n m r (Some A, ix))[inst_at ρ (PL :: psL) pre]
    (ih_ty (vars np) (ids np) n m r (Some A, ix))[inst_at ρ (PL :: psL) pre].
Proof.
  intros wfΔ hp hl er hpre hlp hfp hnp infRel infElim.
  pose proof (PreRel_length _ ρ xs xs' hp) as e.
  destruct (rec_inf_scoped D c r A ix hc er) as (_ & six).
  pose proof (rr_ty_refl_l (ihInf Δ ρ pre pre' r A ix wfΔ hpre er hlp)) as hΠ.
  rewrite !inst_at_cons, (branch_inst_ih_inf D c (map (ren1 ρ) psL) PL⟨ρ⟩ pre A ix r hc) in hΠ |- *
    by (rewrite ?length_map; assumption).
  rewrite hfp, hnp in hΠ |- *.
  assert (fx : forall zs ws : list term, length zs = n -> firstn n (zs ++ ws) = zs)
    by (intros zs ws hz; rewrite firstn_app, hz, Nat.sub_diag, firstn_all2 by lia;
        cbn [firstn]; apply app_nil_r).
  assert (nx : forall zs ws : list term, length zs = n -> nth (n + r) (zs ++ ws) fam_dflt = nth r ws fam_dflt)
    by (intros zs ws hz; rewrite app_nth2 by lia; f_equal; lia).
  unfold ih_val; rewrite !fx, !nx by lia.
  cbn [eta_rec] in hΠ |- *.
  destruct (infDom Δ ρ xs xs' r A ix wfΔ hp hl er) as [[[[tyL tyR] cLL] cLR]].
  apply (tm_lam hΠ tyL tyR cLL cLR).
  intros Δ' a b ρ' wfΔ' hab.
  (* The bodies at the points, and the codomain there. *)
  assert (eP : forall u P : term, (lift_by 1 P⟨ρ⟩)[u .: ρ' >> ids] = P⟨ρ' ∘w ρ⟩)
    by (intros; rewrite <- wk_comp_ren_on; exact (lift1_subst_scons _ _ _)).
  assert (eM : forall u ps, map (subst1 (u .: ρ' >> ids)) (map (lift_by 1) (map (ren1 ρ) ps)) =
    map (ren1 (ρ' ∘w ρ)) ps)
    by (intros; rewrite <- map_wk_comp, map_map; apply map_ext; intros; exact (lift1_subst_scons _ _ _)).
  assert (eB : forall ps (P : term) bs zs y w, length ps = np -> length zs = n ->
    (Elim d (map (lift_by 1) (map (ren1 ρ) ps)) (lift_by 1 P⟨ρ⟩) (map (lift_by 1) (map (ren1 ρ) bs))
      (map (subst1 (up_subst (inst (map (ren1 ρ) ps ++ zs)))) ix) (App (lift_by 1 y) (ids 0)))[w .: ρ' >> ids] =
    Elim d (map (ren1 (ρ' ∘w ρ)) ps) P⟨ρ' ∘w ρ⟩ (map (ren1 (ρ' ∘w ρ)) bs) (ixAt ρ ρ' ps zs ix w)
      (App y⟨ρ'⟩ w)).
  { intros ps P bs zs y w hps hzs; rewrite Elim_subst, eta_body_inst, eP, !eM.
    change (up_subst (inst (map (ren1 ρ) ps ++ zs))) with (upn_subst 1 (inst (map (ren1 ρ) ps ++ zs))).
    rewrite (inf_idx D c Γ ρ ρ' ps zs ix w hps hzs six); reflexivity. }
  rewrite !eB by first [assumption|lia].
  rewrite motive_at_subst, App_subst, eP, lift1_subst_scons.
  rewrite (inf_idx D c Γ ρ ρ' psL xs ix a lenL hl six), subst_var; cbn [scons].
  (* The points related at the domain's canonical relation. *)
  pose proof hab as hab0.
  rewrite (inf_dom_at D c hc Γ ρ ρ' r A ix psL _ er lenL hl) in hab.
  pose proof (args_wk L L_irr l Γ D psL psR c hc lenL lenR Δ Δ' ρ ρ' xs xs' wfΔ' hp) as hW.
  assert (hl' : length (map (ren1 ρ') xs) = n) by (rewrite length_map; exact hl).
  pose proof (domValid L l Γ d D psL psR hV k c r A ix Δ' (ρ' ∘w ρ) _ _ hk er wfΔ' hW hl') as hdom'.
  pose proof (tm_right L L_irr hdom' hab) as hab'.
  assert (hRD : RDk k r Δ' (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs') a b)
    by (cbn beta; unfold optRel, dom_at; rewrite hk, er; exact hab').
  pose proof (infValid L l Γ d D psL psR hV k c r A ix Δ' (ρ' ∘w ρ) _ _ a b hk er wfΔ' hW hl' hab') as hI.
  assert (hlen : length (ixAt ρ ρ' psL xs ix a) = length (d_idx D))
    by (rewrite length_map; exact (recLen r (Some A) ix er)).
  (* The argument applied, and its η-expansion applied, related at the family. *)
  pose proof (proj2 (case_red Σ L L_equiv L_irr l Γ d D psL psR hD hV ind_rel Δ' (ρ' ∘w ρ) _ _ _ _
    wfΔ' hI hlen) (infRel Δ' ρ' a b wfΔ' hRD)) as hS2.
  pose proof (tm_beta (rr_ty_refl_l (infTy Δ ρ xs xs' r A ix wfΔ hp hl er)) tyL cLL
    (etaBody Δ ρ xs xs' r A ix _ _ wfΔ hp hl er infRel) Δ' a b ρ' wfΔ' hab0) as hS1.
  rewrite eta_body_inst, (inf_cod d D c Γ ρ ρ' psL xs ix a lenL hl six) in hS1.
  (* The motive at either. *)
  pose proof (motRed Δ' (ρ' ∘w ρ) _ _ _ _ wfΔ' hI hlen hS1) as m1.
  pose proof (motRed Δ' (ρ' ∘w ρ) _ _ _ _ wfΔ' hI hlen hS2) as m2.
  exact (rr_tm_conv (rr_ty_trans m1 (rr_ty_sym m2)) (infElim Δ' ρ' a b wfΔ' hRD)).
Qed.

End Con.

End Decl.

End ElimIH.
