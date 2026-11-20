(** D5-Ind's infinitary recursive arguments related to their
    η-expansions, the premise of Families/LogRelElimIotaRhs.v's
    [iota_rhs_rel], generic over the terms and over a Prop-valued
    reducibility relation at numbered levels in D5's form ([L], D5's
    LogRel), as that file is. A function related to itself at a Π type
    is related to its η-expansion at any domain convertible to the Π
    type's ([eta_conv_rel], by LibLogRel's [RedTmEq_eta_prop] and the
    abstraction rule); so an infinitary argument on the right, related
    to itself at its type in the branch telescope, is related to its
    η-expansion at the right's domain, given that domain convertible to
    the left's ([eta_arg_rel]). Part (i6d4d2) of
    docs/plans/d5-families.md.

    Source: Written here, for the η-expansion of Families/IotaEta.v's
    [eta_rec], over LibLogRel's LogRelIntroEtaProp.v.

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericProperties
  RedTermBaseProperties LogRelPreludeProp LogRelPropLaws LogRelIntroEtaProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws Lifts
  RawWeakening WellWeakening.
From Loquat.MLTTTarget.Families Require Import Schema SchemaLaws BranchTele BranchInst LogRelInd
  LogRelIndRed IotaEta.
Import UnscopedNotations.

Section ElimIotaEta.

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
  `{!WfContextProperties (term := term) (ta := ta)}
  `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}.

(** The reducibility relation and its laws, and its rules for
    abstractions, application, Π's domain, a related abstraction's
    body, function extensionality and β under a weakening, as
    LogRelIntroEtaProp.v's [RedTmEq_eta_prop] takes them. *)
Variable L : nat -> RedRel term.

Local Notation RedTyEq := (RedTyEqL L).
Local Notation RedTmEq := (RedTmEqL L).

Context {RL : RedRelLaws RedTyEq RedTmEq} {RW : RedRelWkVar RedTyEq RedTmEq}.

Hypothesis tm_lam : forall {l Γ F G A A'} {t u : term},
  RedTyEq l Γ (Prod F G) (Prod F G) -> [Γ |- A] -> [Γ |- A'] -> [Γ |- F ≅ A] -> [Γ |- F ≅ A'] ->
  (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
    RedTmEq l Δ t[a .: (ρ >> ids)] u[b .: (ρ >> ids)] G[a .: (ρ >> ids)] G[a .: (ρ >> ids)]) ->
  RedTmEq l Γ (Lam A t) (Lam A' u) (Prod F G) (Prod F G).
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

(** * η at a convertible domain *)

(** A function related to itself at a Π type is related to its
    η-expansion at a domain convertible to the Π type's. *)
Lemma eta_conv_rel {l Γ F G A y} :
  RedTmEq l Γ y y (Prod F G) (Prod F G) -> [Γ |- A] -> [Γ |- F ≅ A] ->
  RedTmEq l Γ (Lam A (App (lift_by 1 y) (ids 0))) y (Prod F G) (Prod F G).
Proof.
  intros hy tyA cA.
  assert (tm_ty : forall {l Γ t u A}, RedTmEq l Γ t u A A -> RedTyEq l Γ A A)
    by (intros ? ? ? ? ? (R & h & _); exists R; exact h).
  pose proof (tm_ty _ _ _ _ _ hy) as hΠ.
  destruct (rr_escape_ty (prod_dom hΠ)) as [[tyF _ cF]].
  pose proof (RedTmEq_eta_prop RedTyEq RedTmEq (@tm_app) (@tm_ty) (@prod_dom) (@body_wf)
    (@tm_lam) (@tm_funext) (@beta_wk) hy) as he.
  assert (hbody : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
    RedTmEq l Δ (App y⟨↑⟩ (Rel 0))[a .: (ρ >> ids)] (App y⟨↑⟩ (Rel 0))[b .: (ρ >> ids)]
      G[a .: (ρ >> ids)] G[a .: (ρ >> ids)]).
  { intros Δ a b ρ wfΔ hab; rewrite 2!eta_expand_subst_wk_prop.
    exact (RedTmEq_app_wk_prop RedTyEq RedTmEq (@tm_app) ρ wfΔ hy hab). }
  pose proof (tm_lam hΠ tyA tyF cA cF hbody) as hl.
  rewrite Rel_ids in hl, he; exact (rr_tm_trans hl he).
Qed.

(** * The premise of the ι-reduct with the arguments as given *)

Section Con.

Variables (l : nat) (Γ : list term) (d : nat) (D : decl term) (psL psR : list term)
  (c : ctor term) (PL : term).

Local Notation np := (length (d_pars D)).
Local Notation n := (length (c_args c)).
Local Notation m := (length (c_recs c)).

Hypothesis hc : ctor_scoped np c.
Hypothesis lenL : length psL = np.

(** The type of an infinitary recursive argument with domain [A] and
    indices [ix], at the parameters [ps] and the arguments [xs]. *)
Local Notation infTy ρ ps xs A ix :=
  (Prod (subst1 (inst_at ρ ps xs) A)
    (Ind d (map (lift_by 1) (map (ren1 ρ) ps)) (map (subst1 (upn_subst 1 (inst_at ρ ps xs))) ix))).

(** An infinitary recursive argument on the right, related to itself
    at its type on the left, its domain on the right typed and
    convertible to the left's, is related to its η-expansion: the
    premise of LogRelElimIotaRhs.v's [iota_rhs_rel]. *)
Lemma eta_arg_rel Δ (ρ : Δ ≤ Γ) xs xs' ys ys' : length xs = n -> length ys = m ->
  (forall r A ix, nth_error (c_recs c) r = Some (Some A, ix) -> [Δ |- subst1 (inst_at ρ psR xs') A]) ->
  (forall r A ix, nth_error (c_recs c) r = Some (Some A, ix) ->
    [Δ |- subst1 (inst_at ρ psL xs) A ≅ subst1 (inst_at ρ psR xs') A]) ->
  (forall r A ix, nth_error (c_recs c) r = Some (Some A, ix) ->
    RedTmEq l Δ (nth r ys' fam_dflt) (nth r ys' fam_dflt) (infTy ρ psL xs A ix) (infTy ρ psL xs A ix)) ->
  forall r A ix T, nth_error (c_recs c) r = Some (Some A, ix) ->
    nth_error (branch_tele d D c) (n + r) = Some T ->
    forall X, X = T[inst_at ρ (PL :: psL) (firstn (n + r) (eta_args (map (ren1 ρ) psL) c (xs ++ ys)))] ->
    RedTmEq l Δ (eta_rec (map (ren1 ρ) psR ++ xs') (Some A, ix) (nth r ys' fam_dflt))
      (eta_rec (map (ren1 ρ) psR ++ xs') (Some A, ix) (nth r ys' fam_dflt)) X X ->
    RedTmEq l Δ (eta_rec (map (ren1 ρ) psR ++ xs') (Some A, ix) (nth r ys' fam_dflt))
      (nth r ys' fam_dflt) X X.
Proof.
  intros hl hy hty hconv hrel r A ix T er hT X -> _.
  assert (eT : T = lift_by r (rec_ty d D n (Some A, ix)))
    by (rewrite (branch_tele_rec d D c r _ er) in hT; congruence); subst T.
  assert (hr : r < m) by (apply nth_error_Some; congruence).
  assert (hn : n <= length (xs ++ ys)) by (rewrite length_app; lia).
  assert (hps : length (map (ren1 ρ) psL) = np) by (rewrite length_map; exact lenL).
  rewrite inst_at_cons, (branch_inst_inf d D c _ _ _ A ix r hc hps er)
    by (rewrite length_firstn, length_eta_args by exact hn; lia).
  rewrite firstn_firstn, Nat.min_l, firstn_eta_args, firstn_app, hl, Nat.sub_diag, firstn_all2
    by (try exact hn; lia).
  cbn [firstn]; rewrite app_nil_r.
  exact (eta_conv_rel (hrel r A ix er) (hty r A ix er) (hconv r A ix er)).
Qed.

End Con.

End ElimIotaEta.
