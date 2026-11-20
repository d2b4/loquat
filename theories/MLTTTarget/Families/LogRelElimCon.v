(** D5-Ind's eliminator at a constructor in the eliminator's logical
    relation, generic over the terms and over a Prop-valued reducibility
    relation at numbered levels in D5's form ([L], D5's LogRel), as
    Families/LogRelElimIota.v is: the constructor case of the induction
    on the case's term relation. Two terms reducing to the ι-reducts at
    a constructor whose arguments meet the case's clause are related at
    the motive's instance at the constructor ([elim_con_rel]), given the
    induction hypotheses at its recursive arguments and the branch's
    relation: the ι-reducts are related at the motive at the
    constructor's return indices and the constructor at the η-expanded
    arguments (Families/LogRelElimIota.v's [iota_eta_rel]), which is
    reducibly convertible to the motive's instance, the constructor and
    its η-expansion being related at the case
    (Families/LogRelElimScrut.v's [scrut_eta_rel],
    Families/LogRelElimArgs.v's [case_red]) and the indices at the
    return indices ([motive_app_red]); closure under
    expansion ([rr_tm_redSubst]) gives the two terms. Part (i6d3c1) of
    docs/plans/d5-families.md.

    The ι-rule ([iota_rule_rel]): a term reducing on the left to the
    η-expanded ι-reduct is related to the rule's reduct with the
    arguments as given ([iota_rhs]) on the right, given, at each
    infinitary recursive argument, its domain on the right typed and
    convertible to the left's and the argument on the right related to
    itself at its type on the left: the arguments are then related to
    their η-expansions (Families/LogRelElimIotaEta.v's [eta_arg_rel]),
    so the reducts are (Families/LogRelElimIotaRhs.v's
    [iota_rhs_rel]), and closure under expansion on the left, with no
    step on the right, gives the term. Part (i6d4d3a) of
    docs/plans/d5-families.md.

    Source: Written here, for the ι-reduct of Families/IotaEta.v, the
    ι-rule of Families/Rules.v and the case's term relation of
    Families/LogRelIndTm.v.

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  GenericProperties LogRelPreludeProp LogRelPropLaws RedTypeProperties RedTermBaseProperties.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws
  Lifts RawWeakening WellWeakening.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws Congruence LogRelTele LogRelInd
  LogRelIndTm LogRelIndRed LogRelBranchEnt LogRelMotiveApp LogRelDeclTy IotaEta LogRelElimArgs
  LogRelElimIota LogRelElimScrut LogRelElimIotaRhs LogRelElimIotaEta.
Import UnscopedNotations.

Section ElimCon.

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
  `{!WfContextProperties (term := term) (ta := ta)}
  `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
  (Σ : fsig term).

(** The reducibility relation, its irrelevance, its laws, and its rules
    for Π types, abstractions, β on one side, application and the
    decoding of a universe [U um]; then, for the ι-rule, Π's domain, a
    related abstraction's body, function extensionality and β under a
    weakening, as Families/LogRelElimIotaEta.v takes them. *)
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
(** The indices of the [r]-th recursive argument at a point [a]. *)
Local Notation ixAt ρ ρ' ps xs ix a :=
  (map (subst1 (inst_at (ρ' ∘w ρ) ps (map (ren1 ρ') xs ++ a :: nil))) ix).
(** The type of an infinitary recursive argument with domain [A] and
    indices [ix], at the parameters [ps] and the arguments [xs]. *)
Local Notation infTy ρ ps xs A ix :=
  (Prod (subst1 (inst_at ρ ps xs) A)
    (Ind d (map (lift_by 1) (map (ren1 ρ) ps)) (map (subst1 (upn_subst 1 (inst_at ρ ps xs))) ix))).
(** The constructor at the family's parameters and the η-expanded
    arguments. *)
Local Notation conEta ρ xs ys :=
  (Con d k (map (ren1 ρ) psL) (eta_args (map (ren1 ρ) psL) c (xs ++ ys))).

Let BA := branch_adequate Σ L L_equiv L_irr l Γ d D psL psR hD hV
  (fun Δ A B IA RI RA RD h => ex_intro _ (IndRedTmEqTop IA RI RA RD) (ind_rel Δ A B IA RI RA RD h))
  um k c PL PR hk recLen motRel.

Local Notation tmwk := (fun Γ Δ ρ t t' A wfΔ h => rr_tm_wk (Γ := Γ) (Δ := Δ) (t := t) (u := t') (A := A) ρ wfΔ h).
Local Notation iotaEta := (iota_eta_rel Σ L L_equiv L_irr (@ty_prod) (@tm_lam) (@tm_beta) (@tm_app)
  l um Γ d D psL psR hD hV ind_rel scIdx tm_el k c PL PR bsL bsR hk hc lenL lenR recLen motRel).
Local Notation iotaRhs := (iota_rhs_rel Σ L L_equiv L_irr (@ty_prod) (@tm_lam) (@tm_beta) (@tm_app)
  l um Γ d D psL psR hD hV ind_rel scIdx tm_el k c PL PR bsL bsR hk hc lenL lenR recLen motRel).
Local Notation scrutEta := (scrut_eta_rel Σ L L_equiv L_irr (@ty_prod) (@tm_beta) l Γ d D psL psR hD hV
  ind_rel k c hk hc lenL lenR recLen).
Local Notation caseRed := (case_red Σ L L_equiv L_irr l Γ d D psL psR hD hV ind_rel).
(** The motive against itself at related indices and elements. *)
Local Notation motRedL := (motive_app_red d D scIdx RedTyEq l l um RedTmEq (@tm_app) tmwk tm_el
  Γ psL RI PL PL lenL (br_idxTm BA) (rr_tm_refl_l motRel)).

(** * The eliminator at a constructor *)

(** Two terms reducing to the ι-reducts at a constructor [k] at
    parameters [ps] convertible to the family's, with arguments that
    meet the case's clause for [k], are related at the motive's
    instance at the constructor, given the induction hypotheses at the
    recursive arguments, the branch's relation, and the typing of the
    constructor at the η-expanded arguments and its conversion to the
    constructor. *)
Theorem elim_con_rel Δ (ρ : Δ ≤ Γ) is ps xs xs' ys ys' tL tR : [|- Δ] ->
  [Δ |- Con d k ps (xs ++ ys) :⤳*: Con d k ps (xs ++ ys) : Ind d (map (ren1 ρ) psL) is] ->
  tele_conv Δ nil ps (map (ren1 ρ) psL) (d_pars D) ->
  tele_conv Δ nil (map (ren1 ρ) psL) (map (ren1 ρ) psL) (d_pars D) ->
  PreRel RAc ρ xs xs' ->
  (forall Δ' (ρ' : Δ' ≤ Δ), [|- Δ'] -> PreRel RAc (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs')) ->
  length xs = n -> length is = length (d_idx D) ->
  PreRel RI ρ is (map (subst1 (inst_at ρ psL xs)) (c_ret c)) ->
  length ys = m -> length ys' = m ->
  (forall r ix, nth_error (c_recs c) r = Some (None, ix) ->
    IndRedTmEq d D psL RI RAk RDk Δ ρ (map (subst1 (inst_at ρ psL xs)) ix)
      (nth r ys fam_dflt) (nth r ys' fam_dflt)) ->
  (forall r T ix, nth_error (c_recs c) r = Some (Some T, ix) ->
    forall Δ' (ρ' : Δ' ≤ Δ) a a', [|- Δ'] ->
    RDk k r Δ' (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs') a a' ->
    IndRedTmEq d D psL RI RAk RDk Δ' (ρ' ∘w ρ) (ixAt ρ ρ' psL xs ix a)
      (App (ren1 ρ' (nth r ys fam_dflt)) a) (App (ren1 ρ' (nth r ys' fam_dflt)) a')) ->
  (forall r ix, nth_error (c_recs c) r = Some (None, ix) ->
    RedTmEq l Δ
      (Elim d (map (ren1 ρ) psL) PL⟨ρ⟩ (map (ren1 ρ) bsL) (map (subst1 (inst_at ρ psL xs)) ix)
        (nth r ys fam_dflt))
      (Elim d (map (ren1 ρ) psR) PR⟨ρ⟩ (map (ren1 ρ) bsR) (map (subst1 (inst_at ρ psR xs')) ix)
        (nth r ys' fam_dflt))
      (motive_at PL⟨ρ⟩ (map (subst1 (inst_at ρ psL xs)) ix) (nth r ys fam_dflt))
      (motive_at PL⟨ρ⟩ (map (subst1 (inst_at ρ psL xs)) ix) (nth r ys fam_dflt))) ->
  (forall r T ix, nth_error (c_recs c) r = Some (Some T, ix) ->
    forall Δ' (ρ' : Δ' ≤ Δ) a a', [|- Δ'] ->
    RDk k r Δ' (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs') a a' ->
    RedTmEq l Δ'
      (Elim d (map (ren1 (ρ' ∘w ρ)) psL) PL⟨ρ' ∘w ρ⟩ (map (ren1 (ρ' ∘w ρ)) bsL) (ixAt ρ ρ' psL xs ix a)
        (App (ren1 ρ' (nth r ys fam_dflt)) a))
      (Elim d (map (ren1 (ρ' ∘w ρ)) psR) PR⟨ρ' ∘w ρ⟩ (map (ren1 (ρ' ∘w ρ)) bsR) (ixAt ρ ρ' psR xs' ix a')
        (App (ren1 ρ' (nth r ys' fam_dflt)) a'))
      (motive_at PL⟨ρ' ∘w ρ⟩ (ixAt ρ ρ' psL xs ix a) (App (ren1 ρ' (nth r ys fam_dflt)) a))
      (motive_at PL⟨ρ' ∘w ρ⟩ (ixAt ρ ρ' psL xs ix a) (App (ren1 ρ' (nth r ys fam_dflt)) a))) ->
  RedTmEq l Δ (nth k (map (ren1 ρ) bsL) fam_dflt) (nth k (map (ren1 ρ) bsR) fam_dflt)
    (branch_ty d D (map (ren1 ρ) psL) PL⟨ρ⟩ k c) (branch_ty d D (map (ren1 ρ) psL) PL⟨ρ⟩ k c) ->
  [Δ |- conEta ρ xs ys : Ind d (map (ren1 ρ) psL) is] ->
  [Δ |- Con d k ps (xs ++ ys) ≅ conEta ρ xs ys : Ind d (map (ren1 ρ) psL) is] ->
  [Δ |- tL ⤳* iota_eta d (map (ren1 ρ) psL) PL⟨ρ⟩ (map (ren1 ρ) bsL) k c (xs ++ ys) :
    motive_at PL⟨ρ⟩ is (Con d k ps (xs ++ ys))] ->
  [Δ |- tR ⤳* iota_eta d (map (ren1 ρ) psR) PR⟨ρ⟩ (map (ren1 ρ) bsR) k c (xs' ++ ys') :
    motive_at PL⟨ρ⟩ is (Con d k ps (xs ++ ys))] ->
  RedTmEq l Δ tL tR (motive_at PL⟨ρ⟩ is (Con d k ps (xs ++ ys)))
    (motive_at PL⟨ρ⟩ is (Con d k ps (xs ++ ys))).
Proof.
  intros wfΔ rc pc pc' hp hpw hl hli hret hy hy' finRel infRel finElim infElim hb ty cv redL redR.
  (* The ι-reducts, at the motive at the return indices and the η-expanded constructor. *)
  pose proof (iotaEta Δ ρ xs xs' ys ys' wfΔ hp hl hy hy' finRel infRel finElim infElim hb) as h0.
  (* The constructor and its η-expansion, related at the family. *)
  pose proof (scrutEta Δ ρ is _ ps xs xs' ys ys' wfΔ rc pc pc' hp hpw hl hret hy hy' finRel infRel ty cv)
    as hs.
  apply (proj2 (caseRed Δ ρ is _ _ _ wfΔ hret hli)) in hs.
  (* So the motive's instance at the constructor is convertible to the
     ι-reducts' type. *)
  pose proof (motRedL Δ ρ is _ _ _ wfΔ hret hli hs) as hT.
  exact (rr_tm_redSubst (rr_tm_conv hT h0) redL redR).
Qed.

(** * The ι-rule *)

(** A term reducing to the η-expanded ι-reduct at a constructor [k] at
    parameters [ps] convertible to the family's, with arguments that
    meet the case's clause for [k], is related to the rule's reduct with
    the arguments on the right as given, at the motive's instance at the
    constructor, given the premises of [elim_con_rel] and, at each
    infinitary recursive argument, its domain on the right typed and
    convertible to the left's and the argument on the right related to
    itself at its type on the left. *)
Theorem iota_rule_rel Δ (ρ : Δ ≤ Γ) is ps xs xs' ys ys' tL : [|- Δ] ->
  [Δ |- Con d k ps (xs ++ ys) :⤳*: Con d k ps (xs ++ ys) : Ind d (map (ren1 ρ) psL) is] ->
  tele_conv Δ nil ps (map (ren1 ρ) psL) (d_pars D) ->
  tele_conv Δ nil (map (ren1 ρ) psL) (map (ren1 ρ) psL) (d_pars D) ->
  PreRel RAc ρ xs xs' ->
  (forall Δ' (ρ' : Δ' ≤ Δ), [|- Δ'] -> PreRel RAc (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs')) ->
  length xs = n -> length is = length (d_idx D) ->
  PreRel RI ρ is (map (subst1 (inst_at ρ psL xs)) (c_ret c)) ->
  length ys = m -> length ys' = m ->
  (forall r ix, nth_error (c_recs c) r = Some (None, ix) ->
    IndRedTmEq d D psL RI RAk RDk Δ ρ (map (subst1 (inst_at ρ psL xs)) ix)
      (nth r ys fam_dflt) (nth r ys' fam_dflt)) ->
  (forall r T ix, nth_error (c_recs c) r = Some (Some T, ix) ->
    forall Δ' (ρ' : Δ' ≤ Δ) a a', [|- Δ'] ->
    RDk k r Δ' (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs') a a' ->
    IndRedTmEq d D psL RI RAk RDk Δ' (ρ' ∘w ρ) (ixAt ρ ρ' psL xs ix a)
      (App (ren1 ρ' (nth r ys fam_dflt)) a) (App (ren1 ρ' (nth r ys' fam_dflt)) a')) ->
  (forall r ix, nth_error (c_recs c) r = Some (None, ix) ->
    RedTmEq l Δ
      (Elim d (map (ren1 ρ) psL) PL⟨ρ⟩ (map (ren1 ρ) bsL) (map (subst1 (inst_at ρ psL xs)) ix)
        (nth r ys fam_dflt))
      (Elim d (map (ren1 ρ) psR) PR⟨ρ⟩ (map (ren1 ρ) bsR) (map (subst1 (inst_at ρ psR xs')) ix)
        (nth r ys' fam_dflt))
      (motive_at PL⟨ρ⟩ (map (subst1 (inst_at ρ psL xs)) ix) (nth r ys fam_dflt))
      (motive_at PL⟨ρ⟩ (map (subst1 (inst_at ρ psL xs)) ix) (nth r ys fam_dflt))) ->
  (forall r T ix, nth_error (c_recs c) r = Some (Some T, ix) ->
    forall Δ' (ρ' : Δ' ≤ Δ) a a', [|- Δ'] ->
    RDk k r Δ' (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs') a a' ->
    RedTmEq l Δ'
      (Elim d (map (ren1 (ρ' ∘w ρ)) psL) PL⟨ρ' ∘w ρ⟩ (map (ren1 (ρ' ∘w ρ)) bsL) (ixAt ρ ρ' psL xs ix a)
        (App (ren1 ρ' (nth r ys fam_dflt)) a))
      (Elim d (map (ren1 (ρ' ∘w ρ)) psR) PR⟨ρ' ∘w ρ⟩ (map (ren1 (ρ' ∘w ρ)) bsR) (ixAt ρ ρ' psR xs' ix a')
        (App (ren1 ρ' (nth r ys' fam_dflt)) a'))
      (motive_at PL⟨ρ' ∘w ρ⟩ (ixAt ρ ρ' psL xs ix a) (App (ren1 ρ' (nth r ys fam_dflt)) a))
      (motive_at PL⟨ρ' ∘w ρ⟩ (ixAt ρ ρ' psL xs ix a) (App (ren1 ρ' (nth r ys fam_dflt)) a))) ->
  (forall r A ix, nth_error (c_recs c) r = Some (Some A, ix) ->
    [Δ |- subst1 (inst_at ρ psR xs') A]) ->
  (forall r A ix, nth_error (c_recs c) r = Some (Some A, ix) ->
    [Δ |- subst1 (inst_at ρ psL xs) A ≅ subst1 (inst_at ρ psR xs') A]) ->
  (forall r A ix, nth_error (c_recs c) r = Some (Some A, ix) ->
    RedTmEq l Δ (nth r ys' fam_dflt) (nth r ys' fam_dflt) (infTy ρ psL xs A ix) (infTy ρ psL xs A ix)) ->
  RedTmEq l Δ (nth k (map (ren1 ρ) bsL) fam_dflt) (nth k (map (ren1 ρ) bsR) fam_dflt)
    (branch_ty d D (map (ren1 ρ) psL) PL⟨ρ⟩ k c) (branch_ty d D (map (ren1 ρ) psL) PL⟨ρ⟩ k c) ->
  [Δ |- conEta ρ xs ys : Ind d (map (ren1 ρ) psL) is] ->
  [Δ |- Con d k ps (xs ++ ys) ≅ conEta ρ xs ys : Ind d (map (ren1 ρ) psL) is] ->
  [Δ |- tL ⤳* iota_eta d (map (ren1 ρ) psL) PL⟨ρ⟩ (map (ren1 ρ) bsL) k c (xs ++ ys) :
    motive_at PL⟨ρ⟩ is (Con d k ps (xs ++ ys))] ->
  RedTmEq l Δ tL
    (iota_rhs d (map (ren1 ρ) psR) PR⟨ρ⟩ (map (ren1 ρ) bsR) k c (xs' ++ ys'))
    (motive_at PL⟨ρ⟩ is (Con d k ps (xs ++ ys)))
    (motive_at PL⟨ρ⟩ is (Con d k ps (xs ++ ys))).
Proof.
  intros wfΔ rc pc pc' hp hpw hl hli hret hy hy' finRel infRel finElim infElim hty hconv hrel hb ty cv
    redL.
  pose proof (eta_arg_rel L (@tm_lam) (@tm_app) (@prod_dom) (@body_wf) (@tm_funext) (@beta_wk)
    l Γ d D psL psR c PL hc lenL Δ ρ xs xs' ys ys' hl hy hty hconv hrel) as infEta.
  pose proof (iotaRhs Δ ρ xs xs' ys ys' wfΔ hp hl hy hy' finRel infRel finElim infElim infEta hb)
    as h0.
  pose proof (scrutEta Δ ρ is _ ps xs xs' ys ys' wfΔ rc pc pc' hp hpw hl hret hy hy' finRel infRel ty cv)
    as hs.
  apply (proj2 (caseRed Δ ρ is _ _ _ wfΔ hret hli)) in hs.
  pose proof (rr_tm_conv (motRedL Δ ρ is _ _ _ wfΔ hret hli hs) h0) as h1.
  destruct (rr_escape_tm h1) as [[_ tyR _]].
  exact (rr_tm_redSubst h1 redL (redtm_refl tyR)).
Qed.

End Con.

End Decl.

End ElimCon.
