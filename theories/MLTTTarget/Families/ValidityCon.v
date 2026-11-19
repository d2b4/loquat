(** The validity of the constructor of D5-Ind's family, generic over
    the terms and over a Prop-valued reducibility relation at numbered
    levels in D5's form ([L], D5's LogRel), over LibLogRel's
    ValidityProp.v. Arguments related along the constructor's argument
    telescope (Schema.v's [arg_tele]: its non-recursive arguments, then
    its recursive ones) are related at the branch telescope's relation
    that Families/LogRelDeclConRed.v's [con_red] reads, at any motive
    ([branch_rel_of_tele]); the constructor's return indices at valid
    parameters and arguments are valid along the index telescope
    ([VTele_con_ret]); and the constructor applied to valid parameters
    and valid arguments is valid at the family's former at its return
    indices ([VTmEq_Con]), given that the declaration is valid at
    related parameters and the constructor's judgments that [con_red]
    takes ([ConJudg]), and the former's validity, which valid data at
    the left give alike ([VTmEq_Con_refl]). Part (i6d4b) of
    docs/plans/d5-families.md.

    Source: Written here, over LibLogRel's ValidityProp.v ([VCtx],
    [VTyEq], [VTmEq]), Families/ValidityTele.v's [VTele] and
    Families/LogRelDeclConRed.v's [con_red].

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations
  LogRelPreludeProp LogRelPropLaws RedTypeProperties RedTermBaseProperties ValidityProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws Lifts
  WellWeakening.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws SchemaSubst Congruence
  MotiveInst LogRelTele LogRelInd LogRelIndTm LogRelIndRed BranchTele LogRelBranch LogRelDeclTy
  LogRelDeclConRed ValidityTele.
Import UnscopedNotations.

Section ValidityCon.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term} {red : term -> term -> Set}
  `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term}
  `{App : HasApp term} `{El : HasEl term} `{Lift : HasLift term}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
  {ElLaws : LiftLaws (Lift := Lift) (El := El)}
  {FLaws : FamilyLaws (Ind := Ind) (Con := Con) (Elim := Elim)}
  `{ta : tag}
  `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
  `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
  `{!RedType term ta} `{!RedTerm term ta}
  `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
  `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
  (Σ : fsig term).

(** The reducibility relation, its laws and its rule for
    application. *)
Variable L : nat -> RedRel term.

Hypothesis L_equiv : forall l Γ A B R R', L l Γ A B R -> RelEquiv R R' -> L l Γ A B R'.
Hypothesis L_irr : forall l l' Γ A B B' R R', L l Γ A B R -> L l' Γ A B' R' -> RelEquiv R R'.

Local Notation RedTyEq := (RedTyEqL L).
Local Notation RedTmEq := (RedTmEqL L).

Context {RP : RedRelPER RedTyEq RedTmEq} {RW : RedRelWkVar RedTyEq RedTmEq}.

Hypothesis tm_app : forall {l Γ F G t t' u u'},
  RedTmEq l Γ t t' (Prod F G) (Prod F G) -> RedTmEq l Γ u u' F F ->
  RedTmEq l Γ (App t u) (App t' u') G[u..] G[u..].

Local Notation VCtx := (VCtx RedTyEq RedTmEq).
Local Notation VTyEq := (VTyEq RedTyEq RedTmEq).
Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).

(** The constructor [k] of the declaration [D] of the family [d], at
    the level [l]. *)
Variables (l d k : nat) (D : decl term) (c : ctor term).

Local Notation np := (length (d_pars D)).
Local Notation n := (length (c_args c)).

Hypothesis hD : nth_error Σ d = Some D.
Hypothesis hk : nth_error (d_ctors D) k = Some c.
Hypothesis hc : ctor_scoped np c.
Hypothesis recLen : forall r o ix, nth_error (c_recs c) r = Some (o, ix) ->
  length ix = length (d_idx D).
Hypothesis retLen : length (c_ret c) = length (d_idx D).
Hypothesis ind_rel : forall Δ A B (IA : IndRedTy Σ Δ A B) RI RA RD,
  IndRedAdequate IA RI RA RD (L l) -> L l Δ A B (IndRedTmEqTop IA RI RA RD).

(** * The arguments *)

(** Lists related along the argument telescope are related along the
    branch telescope, at any motive. *)
Lemma branch_rel_of_tele {Γ Δ} (ρ : Δ ≤ Γ) psL psR PL xs xs' : length psL = np ->
  PreRel (teleRel L l (arg_tele d D c) psL psR) ρ xs xs' ->
  PreRel (branch_rel RedTmEq l d D c Γ psL PL) ρ xs xs'.
Proof.
  intros lenL; apply PreRel_equiv; intros ts us t u h T hT.
  unfold teleRel, optRel in h.
  destruct (nth_error (arg_tele d D c) (length ts)) as [T'|] eqn:e; [|contradiction].
  assert (hlt : length ts < length (arg_tele d D c)) by (apply nth_error_Some; congruence).
  unfold branch_tele in hT; rewrite nth_error_app1 in hT by exact hlt.
  rewrite e in hT; injection hT as <-.
  rewrite inst_at_cons, subst_inst_cons; [exact (tm_left L L_irr h)|].
  rewrite length_app, length_map, lenL, Nat.add_comm.
  exact (tele_scoped_nth _ _ _ _ (arg_tele_scoped d D c hc) e).
Qed.

(** The non-recursive arguments of lists related along the argument
    telescope are related along the constructor's argument
    telescope. *)
Lemma args_of_tele {Γ Δ} (ρ : Δ ≤ Γ) psL psR xs xs' :
  PreRel (teleRel L l (arg_tele d D c) psL psR) ρ xs xs' ->
  PreRel (teleRel L l (c_args c) psL psR) ρ (firstn n xs) (firstn n xs').
Proof.
  intros h; refine (PreRel_impl_lt _ _ ρ n _ _ _ (PreRel_firstn _ ρ xs xs' n h) _).
  - intros ts us t u hlt _ r; unfold teleRel, optRel in *.
    unfold arg_tele in r; cbv zeta in r; rewrite nth_error_app1 in r by exact hlt; exact r.
  - rewrite length_firstn; lia.
Qed.

(** * The return indices *)

(** Valid parameters and valid arguments make the constructor's return
    indices valid along the index telescope, given that the declaration
    is valid at related parameters. *)
Lemma VTele_con_ret Γ ps ps' xs xs' : length ps = np ->
  (forall Δ psL psR, [|- Δ] -> PreRel (parRel L l (Γ := Δ) D) wk_id psL psR ->
     DeclValid L l Δ d D psL psR) ->
  VTele L l Γ (d_pars D) nil nil ps ps' -> VTele L l Γ (arg_tele d D c) ps ps' xs xs' ->
  n <= length xs ->
  VTele L l Γ (d_idx D) ps ps' (con_ret c ps xs) (con_ret c ps' xs').
Proof.
  intros lenP hDV (S1 & hS1 & hp) (S2 & hS2 & ha) hn.
  exists S1; split; [exact hS1|]; intros Δ σ σ' hσ.
  destruct (VCtx_wf_prop _ _ hS1 hσ) as [wfΔ].
  pose proof (hp Δ σ σ' hσ) as hpp.
  pose proof (ha Δ σ σ' (proj1 (VCtx_irrel_prop _ _ hS1 hS2 Δ σ σ') hσ)) as hxx.
  pose proof (PreRel_length _ _ _ _ hpp) as eP; rewrite !length_map in eP.
  pose proof (PreRel_length _ _ _ _ hxx) as eX; rewrite !length_map in eX.
  rewrite !(con_ret_subst D) by first [lia|exact hc].
  pose proof (retValid L l Δ d D _ _ (hDV Δ _ _ wfΔ hpp) k c Δ wk_id _ _ hk wfΔ
    (args_of_tele wk_id _ _ _ _ hxx) ltac:(rewrite length_firstn, length_map; lia)) as h.
  unfold inst_at in h; rewrite !map_wk_id in h; exact h.
Qed.

(** * The constructor *)

(** The constructor's judgments at the parameters [psL] and [psR] of
    [Δ] that [con_red] takes: the parameters' conversion, and the
    constructor applied to a prefix related along the branch telescope
    at any motive typed and convertible at the family's left
    former. *)
Record ConJudg (Δ psL psR : list term) : Type := {
  cj_parL Δ' (ρ : Δ' ≤ Δ) : [|- Δ'] ->
    tele_conv Δ' nil (map (ren1 ρ) psL) (map (ren1 ρ) psL) (d_pars D) ;
  cj_parR Δ' (ρ : Δ' ≤ Δ) : [|- Δ'] ->
    tele_conv Δ' nil (map (ren1 ρ) psR) (map (ren1 ρ) psL) (d_pars D) ;
  cj_tyL PL Δ' (ρ : Δ' ≤ Δ) xs xs' : [|- Δ'] ->
    PreRel (branch_rel RedTmEq l d D c Δ psL PL) ρ xs xs' -> length xs = n + length (c_recs c) ->
    [Δ' |- Con d k (map (ren1 ρ) psL) xs :
      Ind d (map (ren1 ρ) psL) (con_ret c (map (ren1 ρ) psL) xs)] ;
  cj_tyR PL Δ' (ρ : Δ' ≤ Δ) xs xs' : [|- Δ'] ->
    PreRel (branch_rel RedTmEq l d D c Δ psL PL) ρ xs xs' -> length xs = n + length (c_recs c) ->
    [Δ' |- Con d k (map (ren1 ρ) psR) xs' :
      Ind d (map (ren1 ρ) psL) (con_ret c (map (ren1 ρ) psL) xs)] ;
  cj_conv PL Δ' (ρ : Δ' ≤ Δ) xs xs' : [|- Δ'] ->
    PreRel (branch_rel RedTmEq l d D c Δ psL PL) ρ xs xs' -> length xs = n + length (c_recs c) ->
    [Δ' |- Con d k (map (ren1 ρ) psL) xs ≅ Con d k (map (ren1 ρ) psR) xs' :
      Ind d (map (ren1 ρ) psL) (con_ret c (map (ren1 ρ) psL) xs)] }.

(** The constructor applied to valid parameters and valid arguments is
    valid at the family's former at its return indices, given that
    former's validity. *)
Theorem VTmEq_Con Γ ps ps' xs xs' : length ps = np ->
  (forall Δ psL psR, [|- Δ] -> PreRel (parRel L l (Γ := Δ) D) wk_id psL psR ->
     DeclValid L l Δ d D psL psR) ->
  (forall Δ psL psR, [|- Δ] -> PreRel (parRel L l (Γ := Δ) D) wk_id psL psR ->
     ConJudg Δ psL psR) ->
  VTele L l Γ (d_pars D) nil nil ps ps' -> VTele L l Γ (arg_tele d D c) ps ps' xs xs' ->
  length xs = n + length (c_recs c) ->
  VTyEq l Γ (Ind d ps (con_ret c ps xs)) (Ind d ps (con_ret c ps xs)) ->
  VTmEq l Γ (Con d k ps xs) (Con d k ps' xs') (Ind d ps (con_ret c ps xs)).
Proof.
  intros lenP hDV hJ (S1 & hS1 & hp) (S2 & hS2 & ha) hl (S3 & hS3 & hA).
  exists S1; split; [exact hS1|]; intros Δ σ σ' hσ.
  destruct (VCtx_wf_prop _ _ hS1 hσ) as [wfΔ].
  pose proof (hp Δ σ σ' hσ) as hpp.
  pose proof (ha Δ σ σ' (proj1 (VCtx_irrel_prop _ _ hS1 hS2 Δ σ σ') hσ)) as hxx.
  split; [exact (hA Δ σ σ' (proj1 (VCtx_irrel_prop _ _ hS1 hS3 Δ σ σ') hσ))|].
  pose proof (PreRel_length _ _ _ _ hpp) as eP; rewrite !length_map in eP.
  destruct (hJ Δ _ _ wfΔ hpp) as [jpL jpR jtL jtR jc].
  pose proof (con_red Σ L L_equiv L_irr (@tm_app) l Δ d D _ _ hD (hDV Δ _ _ wfΔ hpp) ind_rel
    k c fam_dflt hk hc ltac:(rewrite length_map; exact lenP) ltac:(rewrite length_map; lia)
    recLen retLen jpL jpR (jtL fam_dflt) (jtR fam_dflt) (jc fam_dflt) Δ wk_id _ _ wfΔ
    (branch_rel_of_tele wk_id _ _ fam_dflt _ _ ltac:(rewrite length_map; exact lenP) hxx)
    ltac:(rewrite length_map; exact hl)) as h.
  rewrite !map_wk_id in h.
  rewrite !Con_subst, Ind_subst, (con_ret_subst D) by first [lia|exact hc]; exact h.
Qed.

(** At valid data on both sides alike, the former's validity follows:
    the constructor applied to valid parameters and valid arguments is
    valid at the family's former at its return indices. *)
Corollary VTmEq_Con_refl Γ ps xs : length ps = np ->
  (forall Δ psL psR, [|- Δ] -> PreRel (parRel L l (Γ := Δ) D) wk_id psL psR ->
     DeclValid L l Δ d D psL psR) ->
  (forall Δ psL psR, [|- Δ] -> PreRel (parRel L l (Γ := Δ) D) wk_id psL psR ->
     ConJudg Δ psL psR) ->
  VTele L l Γ (d_pars D) nil nil ps ps -> VTele L l Γ (arg_tele d D c) ps ps xs xs ->
  length xs = n + length (c_recs c) ->
  VTmEq l Γ (Con d k ps xs) (Con d k ps xs) (Ind d ps (con_ret c ps xs)).
Proof.
  intros lenP hDV hJ hp ha hl.
  apply (VTmEq_Con Γ ps ps xs xs lenP hDV hJ hp ha hl).
  refine (VTyEq_Ind L l Γ d D ps ps _ _ _ hp (VTele_con_ret Γ ps ps xs xs lenP hDV hp ha ltac:(lia)) _).
  - intros Δ psL psR wfΔ hP.
    refine (decl_ind_red Σ L L_equiv (fun l0 Γ0 A B R R' h h' => L_irr l0 l0 Γ0 A B B R R' h h')
      l Δ d D psL psR hD _ (hDV Δ psL psR wfΔ hP)).
    intros Δ0 A B IA RI RA RD h; exists (IndRedTmEqTop IA RI RA RD); exact (ind_rel Δ0 A B IA RI RA RD h).
  - unfold con_ret; rewrite length_map; exact retLen.
Qed.

End ValidityCon.
