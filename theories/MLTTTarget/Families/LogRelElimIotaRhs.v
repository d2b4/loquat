(** D5-Ind's ι-reduct with the arguments as given, in the eliminator's
    logical relation, generic over the terms and over a Prop-valued
    reducibility relation at numbered levels in D5's form ([L], D5's
    LogRel), as Families/LogRelElimIota.v is. The declarative ι-rule
    (Families/Rules.v) applies the branch to the constructor's
    arguments as given ([iota_rhs]), the relation's reduct to their
    η-expansions ([iota_eta]). Lists related along the branch telescope
    stay related when the right one changes entry by entry to terms
    related to its own ([branch_rel_change_r]); so the η-expanded
    reduct on the left is related to the reduct with the arguments as
    given on the right ([iota_rhs_rel]), given each infinitary argument
    on the right related to its η-expansion at its type there. Part
    (i6d4d1) of docs/plans/d5-families.md.

    Source: Written here, for the ι-reduct of Families/IotaEta.v against
    the ι-rule of Families/Rules.v, over Families/LogRelElimIota.v's
    [iota_apps_rel].

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations
  LogRelPreludeProp LogRelPropLaws RedTypeProperties.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws
  Lifts RawWeakening WellWeakening.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws LogRelTele LogRelInd
  LogRelIndTm LogRelIndRed BranchTele LogRelBranch IotaEta LogRelElimIH LogRelElimIota.
Import UnscopedNotations.

Section ElimIotaRhs.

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

(** * Changing the right list *)

(** A list related along the branch telescope to another stays related
    to a third whose entries are related to the other's at the
    telescope's types. *)
Lemma branch_rel_change_r Δ (ρ : Δ ≤ Γ) ts us vs :
  PreRel BR ρ ts us -> length us = length vs ->
  (forall j T, j < length ts -> nth_error (branch_tele d D c) j = Some T ->
    RedTmEq l Δ (nth j us fam_dflt) (nth j us fam_dflt)
      T[inst_at ρ (PL :: psL) (firstn j ts)] T[inst_at ρ (PL :: psL) (firstn j ts)] ->
    RedTmEq l Δ (nth j us fam_dflt) (nth j vs fam_dflt)
      T[inst_at ρ (PL :: psL) (firstn j ts)] T[inst_at ρ (PL :: psL) (firstn j ts)]) ->
  PreRel BR ρ ts vs.
Proof.
  intros h hl hch; pose proof (PreRel_length _ ρ ts us h) as e.
  apply (PreRel_of_nth BR ρ ts vs fam_dflt); [congruence|]; intros j hj _ T hT.
  destruct (PreRel_nth BR ρ ts us fam_dflt h j hj) as (_ & hr).
  unfold branch_rel in hr; specialize (hr T hT).
  rewrite length_firstn, Nat.min_l in hT by lia.
  exact (rr_tm_trans hr (hch j T hj hT (rr_tm_refl_l (rr_tm_sym hr)))).
Qed.

(** * The ι-reduct with the arguments as given *)

(** The η-expanded ι-reduct on the left is related to the one with the
    arguments as given on the right, given the premises of
    [iota_eta_rel] and each infinitary argument on the right related to
    its η-expansion at its type in the branch telescope. *)
Theorem iota_rhs_rel Δ (ρ : Δ ≤ Γ) xs xs' ys ys' : [|- Δ] ->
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
  (forall r A ix T, nth_error (c_recs c) r = Some (Some A, ix) ->
    nth_error (branch_tele d D c) (n + r) = Some T ->
    forall X, X = T[inst_at ρ (PL :: psL) (firstn (n + r) (eta_args (map (ren1 ρ) psL) c (xs ++ ys)))] ->
    RedTmEq l Δ (eta_rec (map (ren1 ρ) psR ++ xs') (Some A, ix) (nth r ys' fam_dflt))
      (eta_rec (map (ren1 ρ) psR ++ xs') (Some A, ix) (nth r ys' fam_dflt)) X X ->
    RedTmEq l Δ (eta_rec (map (ren1 ρ) psR ++ xs') (Some A, ix) (nth r ys' fam_dflt))
      (nth r ys' fam_dflt) X X) ->
  RedTmEq l Δ (nth k (map (ren1 ρ) bsL) fam_dflt) (nth k (map (ren1 ρ) bsR) fam_dflt)
    (branch_ty d D (map (ren1 ρ) psL) PL⟨ρ⟩ k c) (branch_ty d D (map (ren1 ρ) psL) PL⟨ρ⟩ k c) ->
  RedTmEq l Δ
    (iota_eta d (map (ren1 ρ) psL) PL⟨ρ⟩ (map (ren1 ρ) bsL) k c (xs ++ ys))
    (iota_rhs d (map (ren1 ρ) psR) PR⟨ρ⟩ (map (ren1 ρ) bsR) k c (xs' ++ ys'))
    (motive_at PL⟨ρ⟩ (map (subst1 (inst_at ρ psL xs)) (c_ret c))
      (Con d k (map (ren1 ρ) psL) (eta_args (map (ren1 ρ) psL) c (xs ++ ys))))
    (motive_at PL⟨ρ⟩ (map (subst1 (inst_at ρ psL xs)) (c_ret c))
      (Con d k (map (ren1 ρ) psL) (eta_args (map (ren1 ρ) psL) c (xs ++ ys)))).
Proof.
  intros wfΔ hp hl hy hy' finRel infRel finElim infElim infEta hb.
  pose proof (PreRel_length _ ρ xs xs' hp) as e.
  pose proof (ihValsRel Δ ρ xs xs' ys ys' wfΔ hp hl hy hy' finRel infRel finElim infElim) as hR.
  assert (hn' : n <= length (xs' ++ ys')) by (rewrite length_app; lia).
  refine (iota_apps_rel L (@tm_app) l Γ d D psL psR k c PL bsL bsR hc lenL lenR Δ ρ xs ys _ hl hy
    _ hb).
  refine (branch_rel_change_r Δ ρ _ _ _ hR _ _).
  { rewrite !length_app, length_eta_args by exact hn'; lia. }
  intros j T hj hT hrefl.
  pose proof (PreRel_length _ ρ _ _ hR) as eR.
  destruct (Nat.lt_ge_cases j (n + m)) as [hjm | hjm].
  - rewrite !app_nth1 in hrefl |- * by (rewrite ?length_eta_args, ?length_app by exact hn'; lia).
    destruct (Nat.lt_ge_cases j n) as [hjn | hjn].
    + rewrite (nth_eta_args_arg c _ _ j hjn hn') in hrefl |- *.
      rewrite (app_nth1 (xs' ++ ys')) by (rewrite length_app; lia); exact hrefl.
    + destruct (Nat.le_exists_sub n j hjn) as (r & -> & _); rewrite Nat.add_comm in *.
      destruct (nth_error (c_recs c) r) as [ra|] eqn:er; [|apply nth_error_None in er; lia].
      rewrite (app_nth1 (xs' ++ ys')) by (rewrite length_app; lia).
      rewrite (nth_eta_args_rec c _ _ r ra hn' er) in hrefl |- *.
      assert (fx' : firstn n (xs' ++ ys') = xs') by (rewrite firstn_app; replace (n - length xs') with 0 by lia;
        rewrite firstn_all2 by lia; cbn [firstn]; apply app_nil_r).
      rewrite fx', app_nth2 in hrefl |- * by lia.
      replace (n + r - length xs') with r in hrefl |- * by lia.
      destruct ra as [[A|] ix].
      * assert (hn0 : n <= length (xs ++ ys)) by (rewrite length_app; lia).
        assert (fu : firstn (n + r) (eta_args (map (ren1 ρ) psL) c (xs ++ ys)
            ++ ih_vals d (map (ren1 ρ) psL) PL⟨ρ⟩ (map (ren1 ρ) bsL) c (xs ++ ys))
          = firstn (n + r) (eta_args (map (ren1 ρ) psL) c (xs ++ ys)))
          by (rewrite firstn_app, length_eta_args by exact hn0;
              replace (n + r - (n + m)) with 0 by lia; cbn [firstn]; apply app_nil_r).
        rewrite fu in hrefl |- *; exact (infEta r A ix T er hT _ eq_refl hrefl).
      * exact hrefl.
  - rewrite !app_nth2 in hrefl |- * by (rewrite ?length_eta_args, ?length_app by exact hn'; lia).
    rewrite !length_eta_args, length_app in * by exact hn'.
    rewrite (app_nth2 (xs' ++ ys')), length_app by (rewrite length_app; lia).
    replace (length xs' + length ys') with (n + m) by lia; exact hrefl.
Qed.

End Con.

End Decl.

End ElimIotaRhs.
