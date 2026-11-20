(** The validity of the ι-rule of D5-Ind's family, generic over the
    terms and over a Prop-valued reducibility relation at numbered
    levels in D5's form ([L], D5's LogRel), over LibLogRel's
    ValidityProp.v: the eliminator at a constructor applied to valid
    parameters, a valid motive, valid branches and valid arguments is
    valid against the rule's reduct, the branch applied to the
    arguments and their induction hypotheses, at the motive's instance
    at the constructor ([VTmEq_Iota]), given that the declaration is
    valid at related parameters, the eliminator's and the
    constructor's judgments at the substituted data
    (Families/ValidityElim.v's [ElimJudg], Families/ValidityCon.v's
    [ConJudg]) and the validity of that instance. At one context ([iota_at]),
    Families/LogRelElimCon.v's [iota_rule_rel] gives it: the
    arguments, related along the branch telescope, give the recursive
    arguments at the case (Families/LogRelDeclCon.v's [con_fin],
    Families/LogRelDeclConRed.v's [con_inf]), Families/LogRelElim.v's
    [elim_rel] their eliminations, and the declaration's validity
    ([domValid]) the infinitary domains' instances reducibly
    convertible. Part (i6d4d3) of docs/plans/d5-families.md.

    Source: Written here, over LibLogRel's ValidityProp.v ([VCtx],
    [VTyEq], [VTmEq]), Families/ValidityElim.v's [ElimJudg],
    Families/ValidityCon.v's [ConJudg] and Families/LogRelElimCon.v's
    [iota_rule_rel].

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations   GenericProperties LogRelPreludeProp LogRelPropLaws RedTypeProperties RedTermBaseProperties
  ValidityProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws
  Lifts RawWeakening WellWeakening WellWeakeningLemmas.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws SchemaSubst LogRelTele
  LogRelInd LogRelIndTm LogRelIndRed LogRelIndTmMove BranchTele BranchInst
  LogRelTelePer LogRelBranch LogRelDeclCon LogRelDeclConRed LogRelElimArgs LogRelElim
  LogRelElimCon ValidityTele ValidityCon ValidityElim.
Import UnscopedNotations.

Section ValidityIota.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term} {red : term -> term -> Set}
  {isLift : term -> bool}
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
  `{!WfContextProperties (term := term) (ta := ta)}
  `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
  (Σ : fsig term).

(** The reducibility relation, its irrelevance, its laws, and the rules
    that Families/LogRelElim.v's [elim_rel] takes. *)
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
Hypothesis tm_neu : forall {l Γ A n n'}, RedTyEq l Γ A A -> isLift n = false -> isLift n' = false ->
  [Γ |- n : A] -> [Γ |- n' : A] -> [Γ |- n ~ n' : A] -> RedTmEq l Γ n n' A A.
Hypothesis isLift_Elim : forall d ps P bs is t, isLift (Elim d ps P bs is t) = false.
Hypothesis prod_dom : forall {l Γ F G}, RedTyEq l Γ (Prod F G) (Prod F G) -> RedTyEq l Γ F F.
Hypothesis body_wf : forall {l Γ F G t u},
  RedTyEq l Γ (Prod F G) (Prod F G) ->
  (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
    RedTmEq l Δ t[a .: (ρ >> ids)] u[b .: (ρ >> ids)] G[a .: (ρ >> ids)] G[a .: (ρ >> ids)]) ->
  forall {A}, [Γ |- A] -> [Γ |- F ≅ A] -> inhabited ([A :: Γ |- t : G]).
Hypothesis tm_funext : forall {l Γ F G f g},
  RedTmEq l Γ f f (Prod F G) (Prod F G) -> RedTmEq l Γ g g (Prod F G) (Prod F G) ->
  (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
    RedTmEq l Δ (App f⟨ρ⟩ a) (App g⟨ρ⟩ b) G[a .: (ρ >> ids)] G[a .: (ρ >> ids)]) ->
  RedTmEq l Γ f g (Prod F G) (Prod F G).
Hypothesis beta_wk : forall {Γ Δ A t G a} (ρ : Δ ≤ Γ),
  [|- Δ] -> [Γ |- A] -> [A :: Γ |- t : G] -> [Δ |- a : A⟨ρ⟩] ->
  [Δ |- App (Lam A t)⟨ρ⟩ a ⤳* t[a .: (ρ >> ids)] : G[a .: (ρ >> ids)]].

Local Notation VTyEq := (VTyEq RedTyEq RedTmEq).
Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).

(** The family [d], declared by [D], at the level [l], with motives
    into the universe at [um]. *)
Variables (l um d : nat) (D : decl term).

Local Notation np := (length (d_pars D)).

Hypothesis hD : nth_error Σ d = Some D.
Hypothesis ind_rel : forall Δ A B (IA : IndRedTy Σ Δ A B) RI RA RD,
  IndRedAdequate IA RI RA RD (L l) -> L l Δ A B (IndRedTmEqTop IA RI RA RD).
Hypothesis scIdx : tele_scoped np (d_idx D).
Hypothesis tm_el : forall Δ t t', [|- Δ] ->
  RedTmEq l Δ t t' (Sort um) (Sort um) -> RedTyEq l Δ (El t) (El t').
Hypothesis hcS : forall k c, nth_error (d_ctors D) k = Some c -> ctor_scoped np c.
Hypothesis recLenS : forall k c r o ix, nth_error (d_ctors D) k = Some c ->
  nth_error (c_recs c) r = Some (o, ix) -> length ix = length (d_idx D).
Hypothesis retLenS : forall k c, nth_error (d_ctors D) k = Some c ->
  length (c_ret c) = length (d_idx D).

Local Notation n c := (length (c_args c)).
Local Notation m c := (length (c_recs c)).

(** * The ι-rule at one context *)

(** At parameters [psL] and [psR] at which the declaration is valid,
    related motives and branches, and arguments related along the
    constructor's argument telescope, the eliminator at the constructor
    on the left is related to the rule's reduct on the right, at the
    motive's instance at the constructor, given the eliminator's and
    the constructor's judgments. *)
Lemma iota_at Δ k c psL psR PL PR bsL bsR xs xs' : [|- Δ] -> nth_error (d_ctors D) k = Some c ->
  length psL = np -> length psR = np -> length xs = n c + m c ->
  DeclValid L l Δ d D psL psR ->
  RedTmEq l Δ PL PR (motive_ty d D psL um) (motive_ty d D psL um) ->
  (forall Δ' (ρ : Δ' ≤ Δ) k c, [|- Δ'] -> nth_error (d_ctors D) k = Some c ->
    RedTmEq l Δ' (nth k (map (ren1 ρ) bsL) fam_dflt) (nth k (map (ren1 ρ) bsR) fam_dflt)
      (branch_ty d D (map (ren1 ρ) psL) PL⟨ρ⟩ k c) (branch_ty d D (map (ren1 ρ) psL) PL⟨ρ⟩ k c)) ->
  ElimJudg L l d D Δ psL psR PL PR bsL bsR -> ConJudg L l d k D c Δ psL psR ->
  PreRel (teleRel L l (arg_tele d D c) psL psR) (wk_id (Γ := Δ)) xs xs' ->
  RedTmEq l Δ (Elim d psL PL bsL (con_ret c psL xs) (Con d k psL xs))
    (iota_rhs d psR PR bsR k c xs') (motive_at PL (con_ret c psL xs) (Con d k psL xs))
    (motive_at PL (con_ret c psL xs) (Con d k psL xs)).
Proof.
  intros wfΔ hk lenL lenR lx hV hmot hbs J CJ hxx.
  pose proof (hcS k c hk) as hc.
  pose proof (retLenS k c hk) as retLen.
  pose proof (fun r o ix => recLenS k c r o ix hk) as recLen.
  pose proof (PreRel_length _ _ _ _ hxx) as ex.
  destruct J as [j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11].
  destruct CJ as [jpL jpR jtL jtR jc].
  pose proof (branch_rel_of_tele L L_irr l d D c hc wk_id psL psR PL xs xs' lenL hxx) as hBR.
  pose proof (args_of_tele L l d D c retLen wk_id psL psR xs xs' hxx) as hpa.
  assert (ln : length (firstn (n c) xs) = n c) by (rewrite length_firstn; lia).
  pose proof (elim_rel Σ L L_equiv L_irr (@ty_prod) (@tm_lam) (@tm_beta) (@tm_app) (@tm_neu)
    isLift_Elim l um Δ d D psL psR hD hV ind_rel scIdx tm_el lenL lenR hcS recLenS
    PL PR bsL bsR hmot hbs j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11) as hE.
  (* The constructor's typing, at the arguments split. *)
  assert (tyC : [Δ |- Con d k (map (ren1 (wk_id (Γ := Δ))) psL) (firstn (n c) xs ++ skipn (n c) xs) :
    Ind d (map (ren1 (wk_id (Γ := Δ))) psL) (con_ret c (map (ren1 (wk_id (Γ := Δ))) psL) xs)]).
  { rewrite firstn_skipn; exact (jtL PL Δ wk_id xs xs' wfΔ hBR lx). }
  assert (hli : length (con_ret c (map (ren1 (wk_id (Γ := Δ))) psL) xs) = length (d_idx D)).
  { unfold con_ret; rewrite length_map; exact retLen. }
  assert (ly : length (skipn (n c) xs) = m c) by (rewrite length_skipn; lia).
  (* The arguments in every weakening. *)
  assert (hpw : forall Δ' (ρ' : Δ' ≤ Δ), [|- Δ'] ->
    PreRel (teleRel L l (c_args c) psL psR) (ρ' ∘w wk_id)
      (map (ren1 ρ') (firstn (n c) xs)) (map (ren1 ρ') (firstn (n c) xs'))).
  { intros Δ' ρ' wfΔ'.
    exact (branch_rel_argsn_wk RedTmEq l (fun Γ Δ ρ t t' A wfΔ h => rr_tm_wk ρ wfΔ h) d D c hc
      Δ psL psR PL lenL lenR _ (arg_of_left L L_irr l Δ d D psL psR hV k c hk)
      Δ Δ' wk_id ρ' xs xs' wfΔ' hBR ltac:(lia)). }
  (* A finitary recursive argument, related at the family. *)
  assert (finRed : forall r ix, nth_error (c_recs c) r = Some (None, ix) ->
    RedTmEq l Δ (nth r (skipn (n c) xs) fam_dflt) (nth r (skipn (n c) xs') fam_dflt)
      (Ind d (map (ren1 (wk_id (Γ := Δ))) psL) (map (subst1 (inst_at (wk_id (Γ := Δ)) psL (firstn (n c) xs))) ix))
      (Ind d (map (ren1 (wk_id (Γ := Δ))) psL) (map (subst1 (inst_at (wk_id (Γ := Δ)) psL (firstn (n c) xs))) ix))).
  { intros r ix er; rewrite !nth_skipn.
    assert (r < m c) by (apply nth_error_Some; congruence).
    exact (proj2 (caseRel_iff Σ L L_equiv L_irr l Δ d D psL psR hD hV ind_rel Δ wk_id _ _ _ _ wfΔ
      (finValid L l Δ d D psL psR hV k c r ix Δ wk_id _ _ hk er wfΔ hpa ln)
      ltac:(rewrite length_map; exact (recLen r None ix er)))
      (con_fin Σ L L_equiv L_irr l Δ d D psL psR hD hV ind_rel k c PL hk hc lenL lenR recLen
        Δ wk_id xs xs' r ix wfΔ hBR er ltac:(lia))). }
  (* An infinitary recursive argument, at a point of its domain. *)
  assert (infR : forall r A ix, nth_error (c_recs c) r = Some (Some A, ix) ->
    forall Δ' (ρ' : Δ' ≤ Δ) a a', [|- Δ'] ->
    optRel L l (dom_at D k r) psL psR Δ' (ρ' ∘w wk_id)
      (map (ren1 ρ') (firstn (n c) xs)) (map (ren1 ρ') (firstn (n c) xs')) a a' ->
    IndRedTmEq d D psL (teleRel L l (d_idx D) psL psR) (fun k => teleRel L l (args_at D k) psL psR)
      (fun k r Δ0 ρ0 xs xs' => optRel L l (dom_at D k r) psL psR Δ0 ρ0 xs xs') Δ' (ρ' ∘w wk_id)
      (map (subst1 (inst_at (ρ' ∘w wk_id) psL (map (ren1 ρ') (firstn (n c) xs) ++ a :: nil))) ix)
      (App (ren1 ρ' (nth r (skipn (n c) xs) fam_dflt)) a)
      (App (ren1 ρ' (nth r (skipn (n c) xs') fam_dflt)) a')).
  { intros r A ix er Δ' ρ' a a' wfΔ' hd; rewrite !nth_skipn.
    assert (r < m c) by (apply nth_error_Some; congruence).
    assert (eρ : Morphisms.pointwise_relation nat eq (ρ' ∘w wk_id) ((ρ' ∘w wk_id) ∘w wk_id))
      by exact (fun x => eq_sym (wk_comp_runit (ρ' ∘w wk_id) x)).
    pose proof (con_inf Σ L L_equiv L_irr (@tm_app) l Δ d D psL psR hD hV ind_rel k c PL hk hc
      lenL lenR recLen Δ wk_id xs xs' r A ix wfΔ hBR er ltac:(lia) Δ' ρ' a a' wfΔ'
      (optRel_ext L l _ psL psR Δ' _ _ _ _ a a' eρ hd)) as hi.
    pose proof (IndRedTmEq_unmove wk_id d D psL _ _ _ (teleRel_ext L l _ psL psR)
      (fun k => teleRel_ext L l _ psL psR) (fun k r => optRel_ext L l _ psL psR)
      Δ' (ρ' ∘w wk_id) _ _ _ hi (ρ' ∘w wk_id) eρ) as hu.
    unfold inst_at in hu |- *; rewrite map_wk_id in hu; exact hu. }
  (* The indices of an infinitary recursive argument at a point. *)
  assert (infI : forall r A ix, nth_error (c_recs c) r = Some (Some A, ix) ->
    forall Δ' (ρ' : Δ' ≤ Δ) a a', [|- Δ'] ->
    optRel L l (dom_at D k r) psL psR Δ' (ρ' ∘w wk_id)
      (map (ren1 ρ') (firstn (n c) xs)) (map (ren1 ρ') (firstn (n c) xs')) a a' ->
    PreRel (teleRel L l (d_idx D) psL psR) (ρ' ∘w wk_id)
      (map (subst1 (inst_at (ρ' ∘w wk_id) psL (map (ren1 ρ') (firstn (n c) xs) ++ a :: nil))) ix)
      (map (subst1 (inst_at (ρ' ∘w wk_id) psR (map (ren1 ρ') (firstn (n c) xs') ++ a' :: nil))) ix)).
  { intros r A ix er Δ' ρ' a a' wfΔ' hd.
    unfold optRel, dom_at in hd; rewrite hk, er in hd.
    exact (infValid L l Δ d D psL psR hV k c r A ix Δ' (ρ' ∘w wk_id) _ _ a a' hk er wfΔ'
      (hpw Δ' ρ' wfΔ') ltac:(rewrite length_map; exact ln) hd). }
  refine (_ (iota_rule_rel Σ L L_equiv L_irr (@ty_prod) (@tm_lam) (@tm_beta) (@tm_app)
    (@prod_dom) (@body_wf) (@tm_funext) (@beta_wk) l um Δ d D psL psR hD hV ind_rel scIdx tm_el
    k c PL PR bsL bsR hk hc lenL lenR recLen hmot Δ wk_id (con_ret c (map (ren1 (wk_id (Γ := Δ))) psL) xs)
    (map (ren1 (wk_id (Γ := Δ))) psL) (firstn (n c) xs) (firstn (n c) xs') (skipn (n c) xs) (skipn (n c) xs')
    (Elim d (map (ren1 (wk_id (Γ := Δ))) psL) PL⟨wk_id (Γ := Δ)⟩ (map (ren1 (wk_id (Γ := Δ))) bsL)
      (con_ret c (map (ren1 (wk_id (Γ := Δ))) psL) xs)
      (Con d k (map (ren1 (wk_id (Γ := Δ))) psL) (firstn (n c) xs ++ skipn (n c) xs)))
    wfΔ (redtmwf_refl tyC) (j1 Δ wk_id wfΔ) (j1 Δ wk_id wfΔ) hpa hpw ln hli _
    ly ltac:(rewrite length_skipn; lia) _ _ _ _ _ _ (hbs Δ wk_id k c wfΔ hk)
    (j3 Δ wk_id _ k c _ _ _ wfΔ hk (j1 Δ wk_id wfΔ) ln ly tyC)
    (j4 Δ wk_id _ k c _ _ _ wfΔ hk (j1 Δ wk_id wfΔ) ln ly tyC)
    (j10 Δ wk_id _ k c _ _ _ wfΔ hk hli tyC))).
  - intros h; rewrite !firstn_skipn, !map_wk_id, !wk_id_ren_on in h; exact h.
  - (* The return indices, on the left related to themselves. *)
    exact (tele_refl_l L L_irr l Δ Δ wk_id (d_idx D) psL psR (idx_ty L l Δ d D psL psR hV Δ wk_id wfΔ)
      _ _ (retValid L l Δ d D psL psR hV k c Δ wk_id _ _ hk wfΔ hpa ln)).
  - intros r ix er.
    exact (proj1 (case_red Σ L L_equiv L_irr l Δ d D psL psR hD hV ind_rel Δ wk_id _ _ _ _ wfΔ
      (finValid L l Δ d D psL psR hV k c r ix Δ wk_id _ _ hk er wfΔ hpa ln)
      ltac:(rewrite length_map; exact (recLen r None ix er))) (finRed r ix er)).
  - intros r A ix er Δ' ρ' a a' wfΔ' hd; exact (infR r A ix er Δ' ρ' a a' wfΔ' hd).
  - intros r ix er.
    exact (hE Δ wk_id _ _ _ _ wfΔ (finValid L l Δ d D psL psR hV k c r ix Δ wk_id _ _ hk er wfΔ hpa ln)
      ltac:(rewrite length_map; exact (recLen r None ix er)) (finRed r ix er)).
  - intros r A ix er Δ' ρ' a a' wfΔ' hd.
    pose proof (infI r A ix er Δ' ρ' a a' wfΔ' hd) as hI.
    exact (hE Δ' (ρ' ∘w wk_id) _ _ _ _ wfΔ' hI
      ltac:(rewrite length_map; exact (recLen r (Some A) ix er))
      (proj2 (case_red Σ L L_equiv L_irr l Δ d D psL psR hD hV ind_rel Δ' (ρ' ∘w wk_id) _ _ _ _ wfΔ'
        hI ltac:(rewrite length_map; exact (recLen r (Some A) ix er))) (infR r A ix er Δ' ρ' a a' wfΔ' hd))).
  - intros r A ix er.
    exact (domValid L l Δ d D psL psR hV k c r A ix Δ wk_id _ _ hk er wfΔ hpa ln).
  - intros r A ix er; rewrite !nth_skipn.
    assert (r < m c) by (apply nth_error_Some; congruence).
    destruct (PreRel_nth _ wk_id xs xs' fam_dflt hBR (n c + r) ltac:(lia)) as [_ hent].
    assert (lp : length (firstn (n c + r) xs) = n c + r) by (rewrite length_firstn; lia).
    unfold branch_rel in hent; rewrite lp in hent.
    specialize (hent _ (branch_tele_rec d D c r (Some A, ix) er)).
    rewrite inst_at_cons, (branch_inst_inf d D c (map (ren1 (wk_id (Γ := Δ))) psL) PL⟨wk_id (Γ := Δ)⟩ _ A ix r hc) in hent
      by first [assumption|rewrite ?length_map, ?length_firstn; lia].
    rewrite firstn_firstn, Nat.min_l in hent by lia.
    exact (rr_tm_refl_l (rr_tm_sym hent)).
Qed.

(** * The ι-rule *)

Theorem VTmEq_Iota Γ k c ps P bs xs : nth_error (d_ctors D) k = Some c ->
  length ps = np -> length bs = length (d_ctors D) -> length xs = n c + m c ->
  (forall Δ psL psR, [|- Δ] -> PreRel (parRel L l (Γ := Δ) D) wk_id psL psR ->
     DeclValid L l Δ d D psL psR) ->
  (forall Δ psL psR PL PR bsL bsR, [|- Δ] -> PreRel (parRel L l (Γ := Δ) D) wk_id psL psR ->
     RedTmEq l Δ PL PR (motive_ty d D psL um) (motive_ty d D psL um) ->
     (forall Δ' (ρ : Δ' ≤ Δ) k c, [|- Δ'] -> nth_error (d_ctors D) k = Some c ->
       RedTmEq l Δ' (nth k (map (ren1 ρ) bsL) fam_dflt) (nth k (map (ren1 ρ) bsR) fam_dflt)
         (branch_ty d D (map (ren1 ρ) psL) PL⟨ρ⟩ k c)
         (branch_ty d D (map (ren1 ρ) psL) PL⟨ρ⟩ k c)) ->
     ElimJudg L l d D Δ psL psR PL PR bsL bsR) ->
  (forall Δ psL psR, [|- Δ] -> PreRel (parRel L l (Γ := Δ) D) wk_id psL psR ->
     ConJudg L l d k D c Δ psL psR) ->
  VTele L l Γ (d_pars D) nil nil ps ps ->
  VTmEq l Γ P P (motive_ty d D ps um) ->
  (forall k c, nth_error (d_ctors D) k = Some c ->
     VTmEq l Γ (nth k bs fam_dflt) (nth k bs fam_dflt) (branch_ty d D ps P k c)) ->
  VTele L l Γ (arg_tele d D c) ps ps xs xs ->
  VTyEq l Γ (motive_at P (con_ret c ps xs) (Con d k ps xs))
    (motive_at P (con_ret c ps xs) (Con d k ps xs)) ->
  VTmEq l Γ (Elim d ps P bs (con_ret c ps xs) (Con d k ps xs)) (iota_rhs d ps P bs k c xs)
    (motive_at P (con_ret c ps xs) (Con d k ps xs)).
Proof.
  intros hk lenP lenB lx hDV hJ hCJ (S1 & hS1 & hp) (S2 & hS2 & hP) hB (S3 & hS3 & hx)
    (S4 & hS4 & hA).
  pose proof (hcS k c hk) as hc.
  assert (hkb : k < length bs) by (rewrite lenB; apply nth_error_Some; congruence).
  exists S1; split; [exact hS1|]; intros Δ σ σ' hσ.
  destruct (VCtx_wf_prop _ _ hS1 hσ) as [wfΔ].
  assert (tr : forall S, VCtx RedTyEq RedTmEq Γ S -> S Δ σ σ')
    by (intros S hS; exact (proj1 (VCtx_irrel_prop _ _ hS1 hS Δ σ σ') hσ)).
  split; [exact (hA Δ σ σ' (tr _ hS4))|].
  pose proof (hp Δ σ σ' hσ) as hpp.
  pose proof (PreRel_length _ _ _ _ hpp) as eP; rewrite !length_map in eP.
  pose proof (proj2 (hP Δ σ σ' (tr _ hS2))) as hmot.
  rewrite motive_ty_subst in hmot by first [exact lenP | exact scIdx].
  pose proof (hx Δ σ σ' (tr _ hS3)) as hxx.
  (* The branches, related in every weakening. *)
  assert (hbs : forall Δ' (ρ : Δ' ≤ Δ) k c, [|- Δ'] -> nth_error (d_ctors D) k = Some c ->
    RedTmEq l Δ' (nth k (map (ren1 ρ) (map (subst1 σ) bs)) fam_dflt)
      (nth k (map (ren1 ρ) (map (subst1 σ') bs)) fam_dflt)
      (branch_ty d D (map (ren1 ρ) (map (subst1 σ) ps)) P[σ]⟨ρ⟩ k c)
      (branch_ty d D (map (ren1 ρ) (map (subst1 σ) ps)) P[σ]⟨ρ⟩ k c)).
  { intros Δ' ρ k' c' wfΔ' hc'.
    assert (hk' : k' < length (d_ctors D)) by (apply nth_error_Some; congruence).
    destruct (hB k' c' hc') as (S6 & hS6 & hb).
    pose proof (rr_tm_wk ρ wfΔ' (proj2 (hb Δ σ σ' (tr _ hS6)))) as h.
    rewrite (branch_ty_subst d D ps P k' c' σ lenP (hcS k' c' hc')), !nth_subst in h
      by (rewrite ?lenB; exact hk').
    rewrite branch_ty_wk, !nth_wk in h
      by (rewrite ?length_map, ?lenB; first [exact hk' | exact (hcS k' c' hc') | lia]).
    exact h. }
  pose proof (iota_at Δ k c (map (subst1 σ) ps) (map (subst1 σ') ps) P[σ] P[σ']
    (map (subst1 σ) bs) (map (subst1 σ') bs) (map (subst1 σ) xs) (map (subst1 σ') xs) wfΔ hk ltac:(rewrite length_map; exact lenP)
    ltac:(rewrite length_map; lia) ltac:(rewrite length_map; exact lx) (hDV Δ _ _ wfΔ hpp) hmot hbs
    (hJ Δ _ _ _ _ _ _ wfΔ hpp hmot hbs) (hCJ Δ _ _ wfΔ hpp) hxx) as h.
  rewrite Elim_subst, !motive_at_subst, !Con_subst, (con_ret_subst D),
    (iota_rhs_subst d D ps P bs k c xs σ') by first [lia | exact hc | exact lenP].
  exact h.
Qed.

End ValidityIota.
