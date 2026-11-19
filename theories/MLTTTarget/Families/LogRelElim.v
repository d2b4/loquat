(** D5-Ind's eliminator in its logical relation, generic over the terms
    and over a Prop-valued reducibility relation at numbered levels in
    D5's form ([L], D5's LogRel), as Families/LogRelElimCon.v is: two
    terms related at a family, at indices related at its index
    telescope, have their eliminations related at the motive's instance
    at the left term ([elim_rel]). The proof is an induction on the
    case's term relation and its clause on normal forms
    ([elim_rel_ind], by [IndRedTmEq_IndPropEq_ind]): along the
    reductions to the normal forms by Families/LogRelElimRed.v's
    [elim_red_rel], at a constructor by Families/LogRelElimCon.v's
    [elim_con_rel], the recursive arguments' eliminations by the
    induction hypotheses at the indices that the declaration's validity
    relates, and at a neutral by Families/LogRelElimNe.v's
    [elim_ne_rel]. The eliminator's rules at the family's data are
    hypotheses of the section: its typing and neutral congruence at
    neutrals, its reductions along the scrutinee's and by the ι-rule,
    the right one typed at the left's instance, the branches' relation,
    and a constructor's conversion to its η-expansion. Part (i6d3c3b)
    of docs/plans/d5-families.md.

    Source: Written here, following LibLogRel's LogRelIntroIdElimProp.v
    (its induction on the identity type's term relation), whose header
    gives its source, for the case's term relation of
    Families/LogRelIndTm.v, with the motive's quantification over the
    right indices of Families/LogRelIndSym.v's [IndRedTmEq_sym].

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  LogRelPreludeProp LogRelPropLaws RedTypeProperties RedTermBaseProperties.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws
  Lifts RawWeakening WellWeakening.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws Congruence LogRelTele LogRelInd
  LogRelIndTm LogRelIndRed IotaEta LogRelElimArgs LogRelElimCon LogRelElimNe LogRelElimRed.
Import UnscopedNotations.

Section Elim.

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
  `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
  (Σ : fsig term).

(** The reducibility relation, its irrelevance, its laws, and its rules
    for Π types, abstractions, β on one side, application, neutrals
    other than lifts, among them the eliminations, and the decoding of
    a universe [U um]. *)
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
Hypothesis lenL : length psL = np.
Hypothesis lenR : length psR = np.
Hypothesis hcS : forall k c, nth_error (d_ctors D) k = Some c -> ctor_scoped np c.
Hypothesis recLenS : forall k c r o ix, nth_error (d_ctors D) k = Some c ->
  nth_error (c_recs c) r = Some (o, ix) -> length ix = length (d_idx D).

Variables (PL PR : term) (bsL bsR : list term).

Hypothesis motRel : RedTmEq l Γ PL PR (motive_ty d D psL um) (motive_ty d D psL um).

Local Notation IndAt ρ is := (Ind d (map (ren1 ρ) psL) is).
Local Notation ElimL ρ is n := (Elim d (map (ren1 ρ) psL) PL⟨ρ⟩ (map (ren1 ρ) bsL) is n).
Local Notation ElimR ρ is n := (Elim d (map (ren1 ρ) psR) PR⟨ρ⟩ (map (ren1 ρ) bsR) is n).

(** The constructor at the family's parameters and the η-expanded
    arguments. *)
Local Notation conEta ρ k c xs ys :=
  (Con d k (map (ren1 ρ) psL) (eta_args (map (ren1 ρ) psL) c (xs ++ ys))).

(** ** The eliminator's rules at the family's data *)

(** The branches, related at their types. *)
Hypothesis bsRel : forall Δ (ρ : Δ ≤ Γ) k c, [|- Δ] -> nth_error (d_ctors D) k = Some c ->
  RedTmEq l Δ (nth k (map (ren1 ρ) bsL) fam_dflt) (nth k (map (ren1 ρ) bsR) fam_dflt)
    (branch_ty d D (map (ren1 ρ) psL) PL⟨ρ⟩ k c) (branch_ty d D (map (ren1 ρ) psL) PL⟨ρ⟩ k c).
(** The family's parameters, convertible to themselves. *)
Hypothesis parsRefl : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
  tele_conv Δ nil (map (ren1 ρ) psL) (map (ren1 ρ) psL) (d_pars D).
(** Neutral conversion at the family is conversion. *)
Hypothesis neConv : forall Δ (ρ : Δ ≤ Γ) is n n', [Δ |- n ~ n' : IndAt ρ is] ->
  [Δ |- n ≅ n' : IndAt ρ is].
(** A constructor typed at the family is convertible to its η-expansion,
    which is typed there. *)
Hypothesis conEtaTy : forall Δ (ρ : Δ ≤ Γ) is k c ps xs ys, [|- Δ] ->
  nth_error (d_ctors D) k = Some c -> tele_conv Δ nil ps (map (ren1 ρ) psL) (d_pars D) ->
  length xs = length (c_args c) -> length ys = length (c_recs c) ->
  [Δ |- Con d k ps (xs ++ ys) : IndAt ρ is] -> [Δ |- conEta ρ k c xs ys : IndAt ρ is].
Hypothesis conEtaConv : forall Δ (ρ : Δ ≤ Γ) is k c ps xs ys, [|- Δ] ->
  nth_error (d_ctors D) k = Some c -> tele_conv Δ nil ps (map (ren1 ρ) psL) (d_pars D) ->
  length xs = length (c_args c) -> length ys = length (c_recs c) ->
  [Δ |- Con d k ps (xs ++ ys) : IndAt ρ is] ->
  [Δ |- Con d k ps (xs ++ ys) ≅ conEta ρ k c xs ys : IndAt ρ is].
(** The eliminations at neutrals: typed at the motive's instance at the
    left scrutinee, and neutrally convertible there. *)
Hypothesis elimNeTyL : forall Δ (ρ : Δ ≤ Γ) is n, [|- Δ] -> length is = length (d_idx D) ->
  [Δ |- n : IndAt ρ is] -> [Δ |- ElimL ρ is n : motive_at PL⟨ρ⟩ is n].
Hypothesis elimNeTyR : forall Δ (ρ : Δ ≤ Γ) is is' n n', [|- Δ] -> PreRel RI ρ is is' ->
  length is = length (d_idx D) -> [Δ |- n ≅ n' : IndAt ρ is] ->
  [Δ |- n' : IndAt ρ is] -> [Δ |- ElimR ρ is' n' : motive_at PL⟨ρ⟩ is n].
Hypothesis elimNeConv : forall Δ (ρ : Δ ≤ Γ) is is' n n', [|- Δ] -> PreRel RI ρ is is' ->
  length is = length (d_idx D) -> [Δ |- n ~ n' : IndAt ρ is] ->
  [Δ |- ElimL ρ is n ~ ElimR ρ is' n' : motive_at PL⟨ρ⟩ is n].
(** The eliminations along reductions of their scrutinees, the right one
    typed at the left's instance. *)
Hypothesis elimRedL : forall Δ (ρ : Δ ≤ Γ) is t nf, [|- Δ] -> length is = length (d_idx D) ->
  [Δ |- t :⤳*: nf : IndAt ρ is] -> [Δ |- ElimL ρ is t ⤳* ElimL ρ is nf : motive_at PL⟨ρ⟩ is t].
Hypothesis elimRedR : forall Δ (ρ : Δ ≤ Γ) is is' t u nfL nfR, [|- Δ] -> PreRel RI ρ is is' ->
  length is = length (d_idx D) -> [Δ |- t :⤳*: nfL : IndAt ρ is] ->
  [Δ |- u :⤳*: nfR : IndAt ρ is] -> [Δ |- nfL ≅ nfR : IndAt ρ is] ->
  [Δ |- ElimR ρ is' u ⤳* ElimR ρ is' nfR : motive_at PL⟨ρ⟩ is t].
(** The ι-rule at a constructor on the left, and on the right typed at
    the left's instance. *)
Hypothesis iotaL : forall Δ (ρ : Δ ≤ Γ) is k c ps xs ys, [|- Δ] ->
  nth_error (d_ctors D) k = Some c -> length is = length (d_idx D) ->
  [Δ |- Con d k ps (xs ++ ys) : IndAt ρ is] ->
  [Δ |- ElimL ρ is (Con d k ps (xs ++ ys)) ⤳*
    iota_eta d (map (ren1 ρ) psL) PL⟨ρ⟩ (map (ren1 ρ) bsL) k c (xs ++ ys) :
    motive_at PL⟨ρ⟩ is (Con d k ps (xs ++ ys))].
Hypothesis iotaR : forall Δ (ρ : Δ ≤ Γ) is is' k c ps ps' xs xs' ys ys', [|- Δ] ->
  nth_error (d_ctors D) k = Some c -> PreRel RI ρ is is' -> length is = length (d_idx D) ->
  [Δ |- Con d k ps (xs ++ ys) : IndAt ρ is] ->
  [Δ |- Con d k ps (xs ++ ys) ≅ Con d k ps' (xs' ++ ys') : IndAt ρ is] ->
  [Δ |- ElimR ρ is' (Con d k ps' (xs' ++ ys')) ⤳*
    iota_eta d (map (ren1 ρ) psR) PR⟨ρ⟩ (map (ren1 ρ) bsR) k c (xs' ++ ys') :
    motive_at PL⟨ρ⟩ is (Con d k ps (xs ++ ys))].

Local Notation elimCon k c hk := (elim_con_rel Σ L L_equiv L_irr (@ty_prod) (@tm_lam) (@tm_beta)
  (@tm_app) l um Γ d D psL psR hD hV ind_rel scIdx tm_el k c PL PR bsL bsR hk (hcS k c hk)
  lenL lenR (fun r o ix => recLenS k c r o ix hk) motRel).
Local Notation elimNe := (elim_ne_rel Σ L L_equiv L_irr (@tm_app) (@tm_neu) isLift_Elim
  l um Γ d D psL psR hD hV ind_rel scIdx tm_el lenL PL PR bsL bsR motRel).
Local Notation elimRed := (elim_red_rel Σ L L_equiv L_irr (@tm_app)
  l um Γ d D psL psR hD hV ind_rel scIdx tm_el lenL PL PR bsL bsR motRel).


(** * The eliminator at related scrutinees *)

Theorem elim_rel_ind :
  (forall Δ (ρ : Δ ≤ Γ) is t u, IndRedTmEq d D psL RI RAk RDk Δ ρ is t u -> [|- Δ] ->
     forall is', PreRel RI ρ is is' -> length is = length (d_idx D) ->
     RedTmEq l Δ (ElimL ρ is t) (ElimR ρ is' u) (motive_at PL⟨ρ⟩ is t) (motive_at PL⟨ρ⟩ is t)) /\
  (forall Δ (ρ : Δ ≤ Γ) is t u, IndPropEq d D psL RI RAk RDk Δ ρ is t u -> [|- Δ] ->
     [Δ |- t : IndAt ρ is] -> [Δ |- t ≅ u : IndAt ρ is] ->
     forall is', PreRel RI ρ is is' -> length is = length (d_idx D) ->
     RedTmEq l Δ (ElimL ρ is t) (ElimR ρ is' u) (motive_at PL⟨ρ⟩ is t) (motive_at PL⟨ρ⟩ is t)).
Proof.
  apply (IndRedTmEq_IndPropEq_ind d D psL RI RAk RDk
    (fun Δ (ρ : Δ ≤ Γ) is t u _ => [|- Δ] -> forall is', PreRel RI ρ is is' -> length is = length (d_idx D) ->
       RedTmEq l Δ (ElimL ρ is t) (ElimR ρ is' u) (motive_at PL⟨ρ⟩ is t) (motive_at PL⟨ρ⟩ is t))
    (fun Δ (ρ : Δ ≤ Γ) is t u _ => [|- Δ] -> [Δ |- t : IndAt ρ is] -> [Δ |- t ≅ u : IndAt ρ is] ->
       forall is', PreRel RI ρ is is' -> length is = length (d_idx D) ->
       RedTmEq l Δ (ElimL ρ is t) (ElimR ρ is' u) (motive_at PL⟨ρ⟩ is t) (motive_at PL⟨ρ⟩ is t))).
  - intros Δ ρ is t u nfL nfR redL redR eq p IH wfΔ is' hI hl.
    exact (elimRed Δ ρ is is' t u nfL nfR _ _ wfΔ hI hl redL redR eq p
      (IH wfΔ (tmr_wf_r redL) eq is' hI hl) (elimRedL Δ ρ is t nfL wfΔ hl redL)
      (elimRedR Δ ρ is is' t u nfL nfR wfΔ hI hl redL redR eq)).
  - intros Δ ρ is k c ps ps' xs xs' ys ys' hc pL pR aRel aWk aLen rL rR lL lR fin IHfin inf IHinf
      wfΔ ty cv is' hI hl.
    unfold args_at in aRel, aWk; rewrite hc in aRel, aWk.
    refine (elimCon k c hc Δ ρ is ps xs xs' ys ys' _ _ wfΔ (redtmwf_refl ty) pL (parsRefl Δ ρ wfΔ)
      aRel aWk aLen hl rL lL lR fin inf _ _ (bsRel Δ ρ k c wfΔ hc)
      (conEtaTy Δ ρ is k c ps xs ys wfΔ hc pL aLen lL ty)
      (conEtaConv Δ ρ is k c ps xs ys wfΔ hc pL aLen lL ty)
      (iotaL Δ ρ is k c ps xs ys wfΔ hc hl ty)
      (iotaR Δ ρ is is' k c ps ps' xs xs' ys ys' wfΔ hc hI hl ty cv)).
    + intros r ix hr.
      apply (IHfin r ix hr wfΔ).
      * exact (finValid L l Γ d D psL psR hV k c r ix Δ ρ _ _ hc hr wfΔ aRel aLen).
      * rewrite length_map; exact (recLenS k c r None ix hc hr).
    + intros r T ix hr Δ' ρ' a a' wfΔ' hd.
      apply (IHinf r T ix hr Δ' ρ' a a' wfΔ' hd wfΔ').
      * pose proof hd as hd'; cbn beta in hd'; unfold optRel, dom_at in hd'; rewrite hc, hr in hd'.
        refine (infValid L l Γ d D psL psR hV k c r T ix Δ' (ρ' ∘w ρ) _ _ a a' hc hr wfΔ' (aWk Δ' ρ' wfΔ') _ hd').
        rewrite length_map; exact aLen.
      * rewrite length_map; exact (recLenS k c r (Some T) ix hc hr).
  - intros Δ ρ is n n' tn tn' hnn wfΔ _ _ is' hI hl.
    apply (elimNe Δ ρ is is' n n' wfΔ hI hl).
    + exact (Build_IndRedTmEq d D psL RI RAk RDk Δ ρ is n n' n n' (redtmwf_refl tn) (redtmwf_refl tn')
        (neConv Δ ρ is n n' hnn) (neReq d D psL RI RAk RDk Δ ρ is n n' tn tn' hnn)).
    + exact (elimNeTyL Δ ρ is n wfΔ hl tn).
    + exact (elimNeTyR Δ ρ is is' n n' wfΔ hI hl (neConv Δ ρ is n n' hnn) tn').
    + exact (elimNeConv Δ ρ is is' n n' wfΔ hI hl hnn).
Qed.

(** Two terms related at the family, at indices related at its index
    telescope, have their eliminations related at the motive's instance
    at the left one. *)
Corollary elim_rel Δ (ρ : Δ ≤ Γ) is is' t u : [|- Δ] -> PreRel RI ρ is is' ->
  length is = length (d_idx D) -> RedTmEq l Δ t u (IndAt ρ is) (IndAt ρ is) ->
  RedTmEq l Δ (ElimL ρ is t) (ElimR ρ is' u) (motive_at PL⟨ρ⟩ is t) (motive_at PL⟨ρ⟩ is t).
Proof.
  intros wfΔ hI hl h.
  apply (proj1 (case_red Σ L L_equiv L_irr l Γ d D psL psR hD hV ind_rel Δ ρ is is' t u wfΔ hI hl)) in h.
  exact (proj1 elim_rel_ind Δ ρ is t u h wfΔ is' hI hl).
Qed.

End Decl.

End Elim.
