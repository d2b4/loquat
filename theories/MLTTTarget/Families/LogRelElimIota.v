(** D5-Ind's ι-reduct in the eliminator's logical relation, generic
    over the terms and over a Prop-valued reducibility relation at
    numbered levels in D5's form ([L], D5's LogRel), as
    Families/LogRelElimArgs.v is. A branch related at its type, applied
    to the η-expanded arguments and the induction hypotheses, which
    Families/LogRelElimIH.v relates along the branch telescope, is
    related at the motive at the constructor's return indices and the
    constructor at the η-expanded arguments ([iota_eta_rel]), by the
    step that applies the branch to any list related to those
    arguments and hypotheses along the telescope ([iota_apps_rel]).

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
  Lifts RawWeakening WellWeakening.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws LogRelTele LogRelInd
  LogRelIndTm LogRelIndRed BranchTele BranchInst LogRelBranch LogRelMotiveApp LogRelApps
  IotaEta LogRelElimIH.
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
(** The indices of the [r]-th recursive argument at a point [a]. *)
Local Notation ixAt ρ ρ' ps xs ix a :=
  (map (subst1 (inst_at (ρ' ∘w ρ) ps (map (ren1 ρ') xs ++ a :: nil))) ix).


Local Notation ihValsRel := (ih_vals_rel Σ L L_equiv L_irr (@ty_prod) (@tm_lam) (@tm_beta) (@tm_app)
  l um Γ d D psL psR hD hV ind_rel scIdx tm_el k c PL PR bsL bsR hk hc lenL lenR recLen motRel).

(** * The ι-reduct *)

(** A branch related at its type, applied on the left to the
    η-expanded arguments and the induction hypotheses and on the right
    to any list related to them along the branch telescope, is related
    at the motive at the constructor's return indices and the
    constructor at the η-expanded arguments. *)
Lemma iota_apps_rel Δ (ρ : Δ ≤ Γ) xs ys vs : length xs = n -> length ys = m ->
  PreRel BR ρ
    (eta_args (map (ren1 ρ) psL) c (xs ++ ys) ++ ih_vals d (map (ren1 ρ) psL) PL⟨ρ⟩ (map (ren1 ρ) bsL) c (xs ++ ys))
    vs ->
  RedTmEq l Δ (nth k (map (ren1 ρ) bsL) fam_dflt) (nth k (map (ren1 ρ) bsR) fam_dflt)
    (branch_ty d D (map (ren1 ρ) psL) PL⟨ρ⟩ k c) (branch_ty d D (map (ren1 ρ) psL) PL⟨ρ⟩ k c) ->
  RedTmEq l Δ
    (iota_eta d (map (ren1 ρ) psL) PL⟨ρ⟩ (map (ren1 ρ) bsL) k c (xs ++ ys))
    (apps (nth k (map (ren1 ρ) bsR) fam_dflt) vs)
    (motive_at PL⟨ρ⟩ (map (subst1 (inst_at ρ psL xs)) (c_ret c))
      (Con d k (map (ren1 ρ) psL) (eta_args (map (ren1 ρ) psL) c (xs ++ ys))))
    (motive_at PL⟨ρ⟩ (map (subst1 (inst_at ρ psL xs)) (c_ret c))
      (Con d k (map (ren1 ρ) psL) (eta_args (map (ren1 ρ) psL) c (xs ++ ys)))).
Proof.
  intros hl hy hR hb.
  set (us := eta_args (map (ren1 ρ) psL) c (xs ++ ys) ++ _) in hR.
  set (us' := vs) in hR.
  assert (hps : length (map (ren1 ρ) psL) = np) by (rewrite length_map; exact lenL).
  assert (hlu : length us = length (branch_tele d D c)).
  { unfold us, ih_vals; rewrite length_branch_tele, length_app, length_eta_args, length_mapi
      by (rewrite length_app; lia); lia. }
  assert (hlu' : length us' = length (branch_tele d D c))
    by (rewrite <- (PreRel_length _ ρ us us' hR); exact hlu).
  rewrite (branch_ty_tele d D _ PL⟨ρ⟩ k c hps hc) in hb.
  assert (hP : PisRel RedTmEq Δ l (inst_tele (PL⟨ρ⟩ :: map (ren1 ρ) psL) (branch_tele d D c))
    (subst1 (upn_subst (length (branch_tele d D c)) (inst (PL⟨ρ⟩ :: map (ren1 ρ) psL)))
      (branch_cod d D k c)) us us').
  { apply PisRel_inst; [exact hlu|exact hlu'|]; intros j T hT.
    assert (hj : j < length us) by (rewrite hlu; apply nth_error_Some; congruence).
    destruct (PreRel_nth BR ρ us us' fam_dflt hR j hj) as (_ & h).
    unfold branch_rel in h; rewrite length_firstn, Nat.min_l in h by lia; exact (h T hT). }
  pose proof (appsTerm RedTmEq (@tm_app) _ hb (PisRel_apps RedTmEq _ hP)) as h.
  rewrite pis_inst_inst in h by exact hlu.
  change ((PL⟨ρ⟩ :: map (ren1 ρ) psL) ++ us) with (PL⟨ρ⟩ :: map (ren1 ρ) psL ++ us) in h.
  rewrite (branch_inst_cod d D c k _ PL⟨ρ⟩ us hc hps) in h by (rewrite <- (length_branch_tele d D c); exact hlu).
  unfold con_ret in h.
  assert (hn : n <= length (xs ++ ys)) by (rewrite length_app; lia).
  assert (fu : firstn (n + m) us = eta_args (map (ren1 ρ) psL) c (xs ++ ys)).
  { unfold us; rewrite firstn_app, length_eta_args, Nat.sub_diag by exact hn; cbn [firstn].
    rewrite app_nil_r; apply firstn_all2; rewrite length_eta_args by exact hn; lia. }
  assert (fn : firstn n us = xs).
  { transitivity (firstn n (firstn (n + m) us)); [rewrite firstn_firstn, Nat.min_l by lia; reflexivity|].
    rewrite fu, firstn_eta_args by exact hn.
    rewrite firstn_app, hl, Nat.sub_diag, firstn_all2 by lia; cbn [firstn]; apply app_nil_r. }
  rewrite fu, fn in h; exact h.
Qed.

(** A branch related at its type, applied to the η-expanded arguments
    and the induction hypotheses, is related at the motive at the
    constructor's return indices and the constructor at the η-expanded
    arguments. *)
Corollary iota_eta_rel Δ (ρ : Δ ≤ Γ) xs xs' ys ys' : [|- Δ] ->
  PreRel RAc ρ xs xs' -> length xs = n -> length ys = m -> length ys' = m ->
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
  RedTmEq l Δ
    (iota_eta d (map (ren1 ρ) psL) PL⟨ρ⟩ (map (ren1 ρ) bsL) k c (xs ++ ys))
    (iota_eta d (map (ren1 ρ) psR) PR⟨ρ⟩ (map (ren1 ρ) bsR) k c (xs' ++ ys'))
    (motive_at PL⟨ρ⟩ (map (subst1 (inst_at ρ psL xs)) (c_ret c))
      (Con d k (map (ren1 ρ) psL) (eta_args (map (ren1 ρ) psL) c (xs ++ ys))))
    (motive_at PL⟨ρ⟩ (map (subst1 (inst_at ρ psL xs)) (c_ret c))
      (Con d k (map (ren1 ρ) psL) (eta_args (map (ren1 ρ) psL) c (xs ++ ys)))).
Proof.
  intros wfΔ hp hl hy hy' finRel infRel finElim infElim hb.
  exact (iota_apps_rel Δ ρ xs ys _ hl hy
    (ihValsRel Δ ρ xs xs' ys ys' wfΔ hp hl hy hy' finRel infRel finElim infElim) hb).
Qed.

End Con.

End Decl.

End ElimIH.
