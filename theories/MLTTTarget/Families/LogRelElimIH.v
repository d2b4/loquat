(** The induction hypotheses of D5-Ind's ι-reduct along the branch
    telescope, for the eliminator in its logical relation, generic over
    the terms and over a Prop-valued reducibility relation at numbered
    levels in D5's form ([L], D5's LogRel), as Families/LogRelElimArgs.v
    is. Given the eliminator's relation at a constructor's recursive
    arguments (a finitary one, and an infinitary one applied at related
    points), the η-expanded arguments then the induction hypotheses
    (Families/IotaEta.v) are related along the whole branch telescope
    ([ih_vals_rel]), an infinitary hypothesis by
    Families/LogRelElimIHInf.v. With the telescope's entry of an
    induction hypothesis and the hypotheses' entries.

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
  LogRelIndTm LogRelIndRed BranchTele BranchInst LogRelBranch IotaEta LogRelElimArgs
  LogRelElimIHInf.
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

(** The induction hypotheses' entry of the branch telescope. *)
Lemma branch_tele_ih d D c r ra : nth_error (c_recs c) r = Some ra ->
  nth_error (branch_tele d D c) (length (c_args c) + length (c_recs c) + r) =
  Some (ih_ty (vars (length (d_pars D))) (ids (length (d_pars D))) (length (c_args c))
    (length (c_recs c)) r ra).
Proof.
  intros er; unfold branch_tele, arg_tele, ih_tele.
  rewrite nth_error_app2 by (rewrite length_app, length_mapi; lia).
  rewrite length_app, length_mapi; replace (_ + _ + r - _) with r by lia.
  rewrite nth_error_mapi, er; reflexivity.
Qed.

(** The [r]-th induction hypothesis at a constructor's arguments. *)
Lemma nth_ih_vals d ps P bs c xs r ra : nth_error (c_recs c) r = Some ra ->
  nth r (ih_vals d ps P bs c xs) fam_dflt = ih_val d ps P bs (length (c_args c)) xs r ra.
Proof.
  intros er; apply nth_error_nth; unfold ih_vals; rewrite nth_error_mapi, er; reflexivity.
Qed.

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


Local Notation ihInfRel := (ih_inf_rel Σ L L_equiv L_irr (@ty_prod) (@tm_lam) (@tm_beta) (@tm_app)
  l um Γ d D psL psR hD hV ind_rel scIdx tm_el k c PL PR bsL bsR hk hc lenL lenR recLen motRel).

(** * The arguments and the induction hypotheses *)

(** The η-expanded arguments then the induction hypotheses along the
    whole branch telescope, given the case's clause for the constructor
    [k] and the eliminator's relation at its recursive arguments: a
    finitary one, and an infinitary one applied to points related at
    its domain. *)
Theorem ih_vals_rel Δ (ρ : Δ ≤ Γ) xs xs' ys ys' : [|- Δ] ->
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
  PreRel BR ρ
    (eta_args (map (ren1 ρ) psL) c (xs ++ ys) ++ ih_vals d (map (ren1 ρ) psL) PL⟨ρ⟩ (map (ren1 ρ) bsL) c (xs ++ ys))
    (eta_args (map (ren1 ρ) psR) c (xs' ++ ys') ++ ih_vals d (map (ren1 ρ) psR) PR⟨ρ⟩ (map (ren1 ρ) bsR) c (xs' ++ ys')).
Proof.
  intros wfΔ hp hl hy hy' finRel infRel finElim infElim; pose proof (PreRel_length _ ρ xs xs' hp) as e.
  pose proof (eta_args_rel Σ L L_equiv L_irr (@ty_prod) (@tm_lam) l Γ d D psL psR hD hV ind_rel k c PL
    hk hc lenL lenR recLen Δ ρ xs xs' ys ys' wfΔ hp hl hy hy' finRel infRel) as hE.
  assert (hn : forall zs ws : list term, length zs = n -> n <= length (zs ++ ws))
    by (intros zs ws hz; rewrite length_app; lia).
  assert (fx : forall zs ws : list term, length zs = n -> firstn n (zs ++ ws) = zs)
    by (intros zs ws hz; rewrite firstn_app, hz, Nat.sub_diag, firstn_all2 by lia;
        cbn [firstn]; apply app_nil_r).
  set (etaL := eta_args (map (ren1 ρ) psL) c (xs ++ ys)) in *.
  set (etaR := eta_args (map (ren1 ρ) psR) c (xs' ++ ys')) in *.
  set (ihL := ih_vals d (map (ren1 ρ) psL) PL⟨ρ⟩ (map (ren1 ρ) bsL) c (xs ++ ys)).
  set (ihR := ih_vals d (map (ren1 ρ) psR) PR⟨ρ⟩ (map (ren1 ρ) bsR) c (xs' ++ ys')).
  assert (lE : length etaL = n + m) by (apply length_eta_args, hn, hl).
  assert (lE' : length etaR = n + m) by (apply length_eta_args, hn; lia).
  assert (lI : length ihL = m) by apply length_mapi.
  assert (lI' : length ihR = m) by apply length_mapi.
  apply (PreRel_of_nth BR ρ _ _ fam_dflt); [rewrite !length_app; lia|].
  rewrite length_app, lE, lI; intros j hj hpre.
  destruct (Nat.lt_ge_cases j (n + m)) as [hjm|hjm].
  (* An argument, η-expanded if infinitary. *)
  - rewrite !firstn_app, lE, lE', !app_nth1 by lia; replace (j - (n + m)) with 0 by lia.
    cbn [firstn]; rewrite !app_nil_r.
    exact (proj2 (PreRel_nth BR ρ etaL etaR fam_dflt hE j ltac:(lia))).
  (* An induction hypothesis. *)
  - destruct (Nat.le_exists_sub (n + m) j hjm) as (r & -> & _); rewrite Nat.add_comm in hj, hpre |- *.
    assert (hr : r < m) by lia.
    destruct (nth_error (c_recs c) r) as [ra|] eqn:er; [|apply nth_error_None in er; lia].
    rewrite !app_nth2 by lia; rewrite lE, lE', Nat.add_sub_swap, Nat.sub_diag by lia; cbn [Nat.add].
    rewrite (nth_ih_vals d _ _ _ c _ r ra er : nth r ihL fam_dflt = _),
      (nth_ih_vals d _ _ _ c _ r ra er : nth r ihR fam_dflt = _).
    intros T hT; rewrite length_firstn, length_app, lE, lI, Nat.min_l in hT by lia.
    rewrite (branch_tele_ih d D c r ra er) in hT; injection hT as <-.
    set (pre := firstn (n + m + r) (etaL ++ ihL)) in *.
    assert (hlp : length pre = n + m + r)
      by (unfold pre; rewrite length_firstn, length_app; lia).
    assert (hfp : firstn n pre = xs).
    { unfold pre; rewrite firstn_firstn, Nat.min_l, firstn_app, lE by lia.
      replace (n - (n + m)) with 0 by lia; cbn [firstn]; rewrite app_nil_r.
      unfold etaL; rewrite firstn_eta_args by (apply hn, hl); exact (fx _ _ hl). }
    assert (hnp : nth (n + r) pre fam_dflt =
      eta_rec (map (ren1 ρ) psL ++ xs) ra (nth r ys fam_dflt)).
    { unfold pre; rewrite nth_firstn; destruct (Nat.ltb_spec (n + r) (n + m + r)); [|lia].
      rewrite app_nth1 by lia; unfold etaL; rewrite (nth_eta_args_rec c _ _ r ra (hn _ _ hl) er).
      rewrite fx, app_nth2 by lia; f_equal; f_equal; lia. }
    destruct ra as [[A|] ix].
    + exact (ihInfRel Δ ρ xs xs' ys ys' r A ix pre _ wfΔ hp hl er hpre hlp hfp hnp
        (infRel r A ix er) (infElim r A ix er)).
    + rewrite inst_at_cons, (branch_inst_ih_fin D c (map (ren1 ρ) psL) PL⟨ρ⟩ pre ix r hc)
        by (rewrite ?length_map; assumption).
      rewrite hfp, hnp; cbn [eta_rec]; unfold ih_val.
      assert (nx : forall zs ws : list term, length zs = n -> nth (n + r) (zs ++ ws) fam_dflt = nth r ws fam_dflt)
        by (intros zs ws hz; rewrite app_nth2 by lia; f_equal; lia).
      rewrite !fx, !nx by lia.
      exact (finElim r ix er).
Qed.

End Con.

End Decl.

End ElimIH.
