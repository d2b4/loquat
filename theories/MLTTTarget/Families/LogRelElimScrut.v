(** The scrutinee of D5-Ind's eliminator at a constructor, for the
    eliminator in its logical relation, generic over the terms and over
    a Prop-valued reducibility relation at numbered levels in D5's form
    ([L], D5's LogRel), as Families/LogRelElimArgs.v is. A term that
    reduces to a constructor whose arguments meet the case's clause is
    related at the family to the constructor at the family's
    parameters and the arguments with the recursive ones η-expanded
    ([scrut_eta_rel]), the term whose motive's instance
    Families/LogRelElimIota.v's [iota_eta_rel] relates the ι-reducts
    at. The two constructors' parameters are only convertible, which
    the case's clause allows. An infinitary argument applied at a point
    is related to its η-expansion applied at a related point
    ([inf_eta_rel]): by β on one side ([tm_beta], as in
    Families/LogRelElimIHInf.v) at the second point, the family's
    formers at the two points' indices being reducibly convertible.

    Source: Written here, for the case's term relation of
    Families/LogRelIndTm.v and the η-expanded arguments of
    Families/IotaEta.v (docs/plans/d5-families.md, part (i6d3b2)).

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  LogRelPreludeProp LogRelPropLaws RedTypeProperties RedTermBaseProperties.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws
  Lifts RawWeakening WellWeakening.
From Loquat.MLTTTarget.Families Require Import Schema SchemaLaws Congruence LogRelTele LogRelTelePer
  LogRelInd LogRelIndTm LogRelIndRed BranchScoped LogRelBranch LogRelDeclTy IotaEta
  LogRelElimArgs.
Import UnscopedNotations.

Section ElimScrut.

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

(** The reducibility relation, its irrelevance, its laws, and its rules
    for Π types and β on one side. *)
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
Hypothesis tm_beta : forall {l Γ F G A} {t u : term},
  RedTyEq l Γ (Prod F G) (Prod F G) -> [Γ |- A] -> [Γ |- F ≅ A] ->
  (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
    RedTmEq l Δ t[a .: (ρ >> ids)] u[b .: (ρ >> ids)] G[a .: (ρ >> ids)] G[a .: (ρ >> ids)]) ->
  forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
  RedTmEq l Δ (App (Lam A t)⟨ρ⟩ a) u[b .: (ρ >> ids)] G[a .: (ρ >> ids)] G[a .: (ρ >> ids)].

Section Decl.

Variables (l : nat) (Γ : list term) (d : nat) (D : decl term) (psL psR : list term).

Local Notation RI := (teleRel L l (d_idx D) psL psR).
Local Notation RAk := (fun k => teleRel L l (args_at D k) psL psR).
Local Notation RDk := (fun k r Δ0 ρ0 xs xs' => optRel L l (dom_at D k r) psL psR Δ0 ρ0 xs xs').

Hypothesis hD : nth_error Σ d = Some D.
Hypothesis hV : DeclValid L l Γ d D psL psR.
Hypothesis ind_rel : forall Δ A B (IA : IndRedTy Σ Δ A B) RI RA RD,
  IndRedAdequate IA RI RA RD (L l) -> L l Δ A B (IndRedTmEqTop IA RI RA RD).

Section Con.

Variables (k : nat) (c : ctor term).

Hypothesis hk : nth_error (d_ctors D) k = Some c.
Hypothesis hc : ctor_scoped (length (d_pars D)) c.
Hypothesis lenL : length psL = length (d_pars D).
Hypothesis lenR : length psR = length (d_pars D).
Hypothesis recLen : forall r o ix, nth_error (c_recs c) r = Some (o, ix) ->
  length ix = length (d_idx D).

Local Notation n := (length (c_args c)).
Local Notation m := (length (c_recs c)).
Local Notation RAc := (teleRel L l (c_args c) psL psR).

(** The indices of the [r]-th recursive argument at a point [a]. *)
Local Notation ixAt ρ ρ' ps xs ix a :=
  (map (subst1 (inst_at (ρ' ∘w ρ) ps (map (ren1 ρ') xs ++ a :: nil))) ix).

Local Notation caseRed := (case_red Σ L L_equiv L_irr l Γ d D psL psR hD hV ind_rel).
Local Notation indRed := (decl_ind_red Σ L L_equiv (fun l Γ A B R R' => L_irr l l Γ A B B R R')
  l Γ d D psL psR hD
  (fun Δ A B IA RI RA RD h => ex_intro _ (IndRedTmEqTop IA RI RA RD) (ind_rel Δ A B IA RI RA RD h)) hV).

(** * An infinitary argument and its η-expansion *)

(** Given the case's relation at an infinitary recursive argument's
    applications, the argument applied at a point is related at the
    case to its η-expansion applied at a related point. *)
Lemma inf_eta_rel Δ (ρ : Δ ≤ Γ) xs xs' r A ix y y' : [|- Δ] -> PreRel RAc ρ xs xs' -> length xs = n ->
  nth_error (c_recs c) r = Some (Some A, ix) ->
  (forall Δ' (ρ' : Δ' ≤ Δ) a a', [|- Δ'] ->
    RDk k r Δ' (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs') a a' ->
    IndRedTmEq d D psL RI RAk RDk Δ' (ρ' ∘w ρ) (ixAt ρ ρ' psL xs ix a)
      (App (ren1 ρ' y) a) (App (ren1 ρ' y') a')) ->
  forall Δ' (ρ' : Δ' ≤ Δ) a a', [|- Δ'] ->
  RDk k r Δ' (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs) a a' ->
  IndRedTmEq d D psL RI RAk RDk Δ' (ρ' ∘w ρ) (ixAt ρ ρ' psL xs ix a)
    (App (ren1 ρ' y) a) (App (ren1 ρ' (eta_rec (map (ren1 ρ) psL ++ xs) (Some A, ix) y)) a').
Proof.
  intros wfΔ hp hl er infRel Δ' ρ' a a' wfΔ' ha.
  destruct (rec_inf_scoped D c r A ix hc er) as (_ & six).
  pose proof (args_wk L L_irr l Γ D psL psR c hc lenL lenR Δ Δ' ρ ρ' xs xs' wfΔ' hp) as hW.
  assert (hl' : length (map (ren1 ρ') xs) = n) by (rewrite length_map; exact hl).
  pose proof (domValid L l Γ d D psL psR hV k c r A ix Δ' (ρ' ∘w ρ) _ _ hk er wfΔ' hW hl') as hdom.
  (* Both points related at the domain at the arguments [xs] and [xs']. *)
  cbn beta in ha; unfold optRel, dom_at in ha; rewrite hk, er in ha.
  pose proof (tm_left L L_irr ha) as haa.
  pose proof (rr_tm_trans (rr_tm_sym haa) haa) as ha'a'.
  pose proof (tm_right L L_irr hdom haa) as hR.
  pose proof (infValid L l Γ d D psL psR hV k c r A ix Δ' (ρ' ∘w ρ) _ _ a a' hk er wfΔ' hW hl' hR) as hI.
  pose proof (infValid L l Γ d D psL psR hV k c r A ix Δ' (ρ' ∘w ρ) _ _ a' a' hk er wfΔ' hW hl'
    (tm_right L L_irr hdom ha'a')) as hI'.
  assert (hlen : forall b, length (ixAt ρ ρ' psL xs ix b) = length (d_idx D))
    by (intros; rewrite length_map; exact (recLen r (Some A) ix er)).
  (* The family's formers at the two points' indices. *)
  pose proof (rr_ty_trans (indRed Δ' (ρ' ∘w ρ) _ _ wfΔ' hI (hlen a))
    (rr_ty_sym (indRed Δ' (ρ' ∘w ρ) _ _ wfΔ' hI' (hlen a')))) as cv.
  (* The argument applied at the two points, and the expansion against the argument at the second. *)
  assert (hRD : RDk k r Δ' (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs') a a')
    by (cbn beta; unfold optRel, dom_at; rewrite hk, er; exact hR).
  pose proof (proj2 (caseRed Δ' (ρ' ∘w ρ) _ _ _ _ wfΔ' hI (hlen a)) (infRel Δ' ρ' a a' wfΔ' hRD)) as hS2.
  rewrite <- (inf_dom_at D c hc Γ ρ ρ' r A ix psL _ er lenL hl) in ha'a'.
  destruct (inf_dom_wf L l Γ d D psL psR hV k c hk Δ ρ xs xs' r A ix wfΔ hp hl er) as [[[[tyL _] cLL] _]].
  pose proof (tm_beta (rr_ty_refl_l (inf_ty_red Σ L L_equiv L_irr (@ty_prod) l Γ d D psL psR hD hV
    ind_rel k c hk hc lenL lenR recLen Δ ρ xs xs' r A ix wfΔ hp hl er)) tyL cLL
    (eta_body_rel Σ L L_equiv L_irr l Γ d D psL psR hD hV ind_rel k c hk hc lenL lenR recLen
      Δ ρ xs xs' r A ix _ _ wfΔ hp hl er infRel) Δ' a' a' ρ' wfΔ' ha'a') as hS1.
  rewrite eta_body_inst, (inf_cod d D c Γ ρ ρ' psL xs ix a' lenL hl six) in hS1.
  refine (proj1 (caseRed Δ' (ρ' ∘w ρ) _ _ _ _ wfΔ' hI (hlen a)) _); cbn [eta_rec].
  exact (rr_tm_trans hS2 (rr_tm_sym (rr_tm_conv cv hS1))).
Qed.

(** * The scrutinee *)

(** A term reducing to the constructor [k] at parameters [ps]
    convertible to the family's, with arguments that meet the case's
    clause for [k], is related at the case to the constructor at the
    family's parameters and the arguments with the recursive ones
    η-expanded, given the latter's typing and its conversion to the
    former. *)
Theorem scrut_eta_rel Δ (ρ : Δ ≤ Γ) is t ps xs xs' ys ys' : [|- Δ] ->
  [Δ |- t :⤳*: Con d k ps (xs ++ ys) : Ind d (map (ren1 ρ) psL) is] ->
  tele_conv Δ nil ps (map (ren1 ρ) psL) (d_pars D) ->
  tele_conv Δ nil (map (ren1 ρ) psL) (map (ren1 ρ) psL) (d_pars D) ->
  PreRel RAc ρ xs xs' ->
  (forall Δ' (ρ' : Δ' ≤ Δ), [|- Δ'] -> PreRel RAc (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs')) ->
  length xs = n -> PreRel RI ρ is (map (subst1 (inst_at ρ psL xs)) (c_ret c)) ->
  length ys = m -> length ys' = m ->
  (forall r ix, nth_error (c_recs c) r = Some (None, ix) ->
    IndRedTmEq d D psL RI RAk RDk Δ ρ (map (subst1 (inst_at ρ psL xs)) ix)
      (nth r ys fam_dflt) (nth r ys' fam_dflt)) ->
  (forall r T ix, nth_error (c_recs c) r = Some (Some T, ix) ->
    forall Δ' (ρ' : Δ' ≤ Δ) a a', [|- Δ'] ->
    RDk k r Δ' (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs') a a' ->
    IndRedTmEq d D psL RI RAk RDk Δ' (ρ' ∘w ρ) (ixAt ρ ρ' psL xs ix a)
      (App (ren1 ρ' (nth r ys fam_dflt)) a) (App (ren1 ρ' (nth r ys' fam_dflt)) a')) ->
  [Δ |- Con d k (map (ren1 ρ) psL) (eta_args (map (ren1 ρ) psL) c (xs ++ ys)) :
    Ind d (map (ren1 ρ) psL) is] ->
  [Δ |- Con d k ps (xs ++ ys) ≅ Con d k (map (ren1 ρ) psL) (eta_args (map (ren1 ρ) psL) c (xs ++ ys)) :
    Ind d (map (ren1 ρ) psL) is] ->
  IndRedTmEq d D psL RI RAk RDk Δ ρ is t
    (Con d k (map (ren1 ρ) psL) (eta_args (map (ren1 ρ) psL) c (xs ++ ys))).
Proof.
  intros wfΔ rt pc pc' hp hpw hl hret hy hy' finRel infRel ty cv.
  assert (hn : n <= length (xs ++ ys)) by (rewrite length_app; lia).
  assert (fx : firstn n (xs ++ ys) = xs)
    by (rewrite firstn_app, hl, Nat.sub_diag, firstn_all2 by lia; cbn [firstn]; apply app_nil_r).
  (* The η-expanded arguments: the non-recursive ones, then the recursive ones. *)
  assert (eE : eta_args (map (ren1 ρ) psL) c (xs ++ ys) =
    xs ++ skipn n (eta_args (map (ren1 ρ) psL) c (xs ++ ys))).
  { rewrite <- (firstn_skipn n (eta_args (map (ren1 ρ) psL) c (xs ++ ys))) at 1.
    rewrite (firstn_eta_args c (map (ren1 ρ) psL) (xs ++ ys) hn), fx; reflexivity. }
  assert (nE : forall r ra, nth_error (c_recs c) r = Some ra ->
    nth r (skipn n (eta_args (map (ren1 ρ) psL) c (xs ++ ys))) fam_dflt =
    eta_rec (map (ren1 ρ) psL ++ xs) ra (nth r ys fam_dflt)).
  { intros r ra er; rewrite nth_skipn, (nth_eta_args_rec c _ _ r ra hn er), fx, app_nth2 by lia.
    f_equal; f_equal; lia. }
  econstructor; [exact rt|apply redtmwf_refl; exact ty|exact cv|].
  rewrite eE; eapply conReq with (c := c) (xs' := xs); [exact hk|exact pc|exact pc'|..].
  - cbn beta; unfold args_at; rewrite hk.
    exact (tele_refl_l L L_irr l Γ Δ ρ (c_args c) psL psR
      (fun zs zs' T hz hT => argValid L l Γ d D psL psR hV k c Δ ρ zs zs' T hk wfΔ hz hT) xs xs' hp).
  - intros Δ' ρ' wfΔ'; cbn beta; unfold args_at; rewrite hk.
    exact (tele_refl_l L L_irr l Γ Δ' (ρ' ∘w ρ) (c_args c) psL psR
      (fun zs zs' T hz hT => argValid L l Γ d D psL psR hV k c Δ' (ρ' ∘w ρ) zs zs' T hk wfΔ' hz hT)
      _ _ (hpw Δ' ρ' wfΔ')).
  - exact hl.
  - exact hret.
  - exact hret.
  - exact hy.
  - rewrite length_skipn, length_eta_args by exact hn; lia.
  - intros r ix er; rewrite (nE r _ er); cbn [eta_rec].
    pose proof (finValid L l Γ d D psL psR hV k c r ix Δ ρ _ _ hk er wfΔ hp hl) as hI.
    assert (hlen : length (map (subst1 (inst_at ρ psL xs)) ix) = length (d_idx D))
      by (rewrite length_map; exact (recLen r None ix er)).
    apply (proj1 (caseRed Δ ρ _ _ _ _ wfΔ hI hlen)).
    exact (rr_tm_refl_l (proj2 (caseRed Δ ρ _ _ _ _ wfΔ hI hlen) (finRel r ix er))).
  - intros r T ix er Δ' ρ' a a' wfΔ' ha; rewrite (nE r _ er).
    exact (inf_eta_rel Δ ρ xs xs' r T ix _ _ wfΔ hp hl er (infRel r T ix er) Δ' ρ' a a' wfΔ' ha).
Qed.

End Con.

End Decl.

End ElimScrut.
