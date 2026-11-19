(** The motive of D5-Ind's eliminator applied at related indices and
    related elements of the family, for the logical relation of D5-Ind,
    generic over the terms and over the relation, in D5's form
    (Families/LogRelApps.v): Prop-valued, at numbered levels, its rules
    for application, weakening and decoding hypotheses. A telescope
    instantiated by a prefix, its tail at one more term, is the
    telescope instantiated by both ([tele_at_inst]); so arguments
    related at its instantiated entries are related along its iterated
    Π-type ([PisRel_inst]), and a function applied to them has the
    codomain instantiated by them all ([pis_inst_inst]). The motive's
    type is such a Π-type ([motive_ty_tele]), so two motives related at
    it, applied to related indices and elements, give reducibly
    convertible types ([motive_app_red]), as the induction hypotheses
    and a branch's result ask. Part (i6b3a) of docs/plans/d5-families.md.

    Source: Written here, over LogRelApps.v's appsTerm and PisRel_apps
    (written here), for the motive of Families/Schema.v.

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws
  Lifts RawWeakening WellWeakening.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws SchemaSubst LogRelTele
  LogRelInd LogRelApps MotiveInst.
Import UnscopedNotations.

(** * Telescopes instantiated by a prefix *)

Section Inst.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term} `{Prod : HasProd term}.

(** [u] substituted under [j] binders after [σ] under one more is
    [u .: σ] under [j] binders. *)
Lemma upn_subst_scons j (σ : nat -> term) u t :
  subst1 (upn_subst j (scons u ids)) (subst1 (upn_subst (S j) σ) t) =
  subst1 (upn_subst j (scons u σ)) t.
Proof.
  rewrite subst_comp; apply subst_ext; intros i; unfold funcomp.
  destruct (Nat.lt_ge_cases i j) as [hi|hi].
  - rewrite (upn_subst_low (S j)), subst_var, !upn_subst_low by lia; reflexivity.
  - replace i with (j + (i - j)) by lia; generalize (i - j); intros k.
    replace (upn_subst (S j) σ) with (upn_subst j (upn_subst 1 σ))
      by (rewrite upn_subst_add, Nat.add_1_r; reflexivity).
    rewrite !upn_subst_high, lift_by_upn; f_equal.
    destruct k as [|k]; cbn [upn_subst up_subst scons]; [apply subst_var|].
    unfold funcomp; rewrite ren_as_subst, subst_comp.
    transitivity (subst1 ids (σ k)); [|apply subst_ids].
    apply subst_ext; intros n; unfold funcomp; rewrite subst_var; reflexivity.
Qed.

Lemma tele_at_inst_gen pre u Rest : forall k,
  mapi (fun j A => subst1 (upn_subst j (scons u ids)) A) k
    (mapi (fun j A => subst1 (upn_subst j (inst pre)) A) (S k) Rest) =
  mapi (fun j A => subst1 (upn_subst j (inst (pre ++ u :: nil))) A) k Rest.
Proof.
  induction Rest as [|A Rest IH]; intros k; cbn [mapi]; [reflexivity|].
  rewrite upn_subst_scons, IH; unfold inst; rewrite inst_from_snoc; reflexivity.
Qed.

(** The tail of a telescope instantiated by [pre], at [u]. *)
Lemma tele_at_inst pre u Rest :
  tele_at (mapi (fun j A => subst1 (upn_subst j (inst pre)) A) 1 Rest) u =
  inst_tele (pre ++ u :: nil) Rest.
Proof. exact (tele_at_inst_gen pre u Rest 0). Qed.

(** A codomain under [S n] binders instantiated by [pre], at [u]. *)
Lemma cod_at_inst n pre u B :
  subst1 (upn_subst n (scons u ids)) (subst1 (upn_subst (S n) (inst pre)) B) =
  subst1 (upn_subst n (inst (pre ++ u :: nil))) B.
Proof. rewrite upn_subst_scons; unfold inst; rewrite inst_from_snoc; reflexivity. Qed.

(** A function of type [Pis (inst_tele pre Rest) B] applied to one
    argument for each entry has the codomain instantiated by [pre] and
    them. *)
Lemma pis_inst_inst Rest : forall pre (B : term) us, length us = length Rest ->
  pis_inst (inst_tele pre Rest) (subst1 (upn_subst (length Rest) (inst pre)) B) us =
  subst1 (inst (pre ++ us)) B.
Proof.
  induction Rest as [|A Rest IH]; intros pre B us hl;
    destruct us as [|u us]; cbn in hl; try discriminate.
  - rewrite app_nil_r; reflexivity.
  - unfold inst_tele; cbn [mapi pis_inst length].
    rewrite length_mapi, tele_at_inst, cod_at_inst, IH by congruence.
    rewrite <- app_assoc; reflexivity.
Qed.

(** Lists related along a telescope: each entry at the relation of
    the prefixes before it. *)
Lemma PreRel_nth {Γ} (R : TeleRel Γ) {Δ} (ρ : Δ ≤ Γ) ts us : PreRel R ρ ts us ->
  forall j, j < length ts -> PreRel R ρ (firstn j ts) (firstn j us) /\
    R Δ ρ (firstn j ts) (firstn j us) (nth j ts fam_dflt) (nth j us fam_dflt).
Proof.
  induction 1 as [|ts us t u hp IH r]; intros j hj; cbn in hj; [lia|].
  assert (hl := PreRel_length R ρ ts us hp); rewrite length_app in hj; cbn in hj.
  destruct (Nat.lt_ge_cases j (length ts)) as [hj'|hj'].
  - rewrite !firstn_app, !app_nth1 by lia.
    replace (j - length ts) with 0 by lia; replace (j - length us) with 0 by lia.
    cbn [firstn]; rewrite !app_nil_r; apply IH; exact hj'.
  - replace j with (length ts) by lia.
    rewrite firstn_app, Nat.sub_diag, firstn_all, nth_middle, hl, firstn_app, Nat.sub_diag,
      firstn_all, nth_middle; cbn [firstn]; rewrite !app_nil_r; split; assumption.
Qed.

Section Rel.

Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

(** Arguments related at the entries of a telescope instantiated by
    [pre] and the arguments before them are related along its iterated
    Π-type. *)
Lemma PisRel_inst Δ l Rest : forall pre (B : term) us us',
  length us = length Rest -> length us' = length Rest ->
  (forall j T, nth_error Rest j = Some T ->
    RedTmEq l Δ (nth j us fam_dflt) (nth j us' fam_dflt)
      (subst1 (inst (pre ++ firstn j us)) T) (subst1 (inst (pre ++ firstn j us)) T)) ->
  PisRel RedTmEq Δ l (inst_tele pre Rest)
    (subst1 (upn_subst (length Rest) (inst pre)) B) us us'.
Proof.
  induction Rest as [|A Rest IH]; intros pre B us us' hl hl' h;
    destruct us as [|u us], us' as [|u' us']; cbn in hl, hl'; try discriminate; [exact I|].
  unfold inst_tele; cbn [mapi PisRel length]; split.
  - specialize (h 0 A eq_refl); cbn [nth firstn] in h; rewrite app_nil_r in h; exact h.
  - rewrite length_mapi, tele_at_inst, cod_at_inst.
    apply IH; [congruence|congruence|]; intros j T hT.
    specialize (h (S j) T hT); cbn [nth firstn] in h; rewrite <- app_assoc; exact h.
Qed.

End Rel.

End Inst.

(** * The motive applied *)

Section Motive.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
  `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term}
  `{App : HasApp term} `{Sort : HasSort term} `{El : HasEl term}
  `{Lift : HasLift term}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
  {SoLaws : FormerLaws (Sort := Sort)} {ElLaws : LiftLaws (Lift := Lift) (El := El)}
  {FLaws : FamilyLaws (Ind := Ind) (Con := Con) (Elim := Elim)}
  `{ta : tag} `{!WfContext term ta}.

Variables (d : nat) (D : decl term).

Local Notation np := (length (d_pars D)).
Local Notation ni := (length (d_idx D)).
Hypothesis scIdx : tele_scoped np (d_idx D).

(** The motive's type renamed. *)
Lemma motive_ty_ren ps m (ξ : nat -> nat) : length ps = np ->
  ren1 ξ (motive_ty d D ps m) = motive_ty d D (map (ren1 ξ) ps) m.
Proof.
  intros hp; rewrite ren_as_subst, motive_ty_subst by assumption; f_equal.
  apply map_ext; intros t; symmetry; apply ren_as_subst.
Qed.

(** The motive's type: the iterated Π-type of the index telescope and
    the family at the indices, into the universe. *)
Lemma motive_ty_tele ps m : length ps = np ->
  motive_ty d D ps m =
  Pis (inst_tele ps (d_idx D ++ motive_dom d D :: nil))
    (subst1 (upn_subst (length (d_idx D ++ motive_dom d D :: nil)) (inst ps)) (Sort m)).
Proof.
  intros hp; rewrite (motive_ty_inst d D ps m hp); replace (Pis (d_idx D) (motive_cod d D m)) with (Pis (d_idx D ++ motive_dom d D :: nil) (Sort m))
    by (unfold Pis; rewrite fold_right_app; reflexivity).
  exact (Pis_subst _ _ _).
Qed.

(** The relation, and its rules for application, weakening and the
    decoding of the motive's universe [U m] into level [l']. *)
Variables (RedTyEq : nat -> list term -> term -> term -> Prop) (l l' m : nat).
Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

Hypothesis tm_app : forall {l Γ F G t t' u u'},
  RedTmEq l Γ t t' (Prod F G) (Prod F G) -> RedTmEq l Γ u u' F F ->
  RedTmEq l Γ (App t u) (App t' u') G[u..] G[u..].
Hypothesis tm_wk : forall {Γ Δ} (ρ : Δ ≤ Γ) {t t' A}, [|- Δ] ->
  RedTmEq l Γ t t' A A -> RedTmEq l Δ t⟨ρ⟩ t'⟨ρ⟩ A⟨ρ⟩ A⟨ρ⟩.
Hypothesis tm_el : forall Δ t t', [|- Δ] ->
  RedTmEq l Δ t t' (Sort m) (Sort m) -> RedTyEq l' Δ (El t) (El t').

(** The parameters [psL], the relations [RI] of the index telescope,
    and two motives related at the motive's type at [psL]. *)
Variables (Γ : list term) (psL : list term) (RI : TeleRel Γ) (PL PR : term).

Hypothesis lenL : length psL = np.

(** Indices related at the index telescope's relation are related at
    its entry. *)
Hypothesis idxTm : forall Δ (ρ : Δ ≤ Γ) is is' T a b, [|- Δ] -> PreRel RI ρ is is' ->
  nth_error (d_idx D) (length is) = Some T -> RI Δ ρ is is' a b ->
  RedTmEq l Δ a b T[inst_at ρ psL is] T[inst_at ρ psL is].

Hypothesis motRel : RedTmEq l Γ PL PR (motive_ty d D psL m) (motive_ty d D psL m).

(** The motives at related indices and related elements of the family
    give reducibly convertible types. *)
Theorem motive_app_red Δ (ρ : Δ ≤ Γ) is is' t t' : [|- Δ] -> PreRel RI ρ is is' ->
  length is = ni ->
  RedTmEq l Δ t t' (Ind d (map (ren1 ρ) psL) is) (Ind d (map (ren1 ρ) psL) is) ->
  RedTyEq l' Δ (motive_at PL⟨ρ⟩ is t) (motive_at PR⟨ρ⟩ is' t').
Proof.
  intros wfΔ hp hl ht; unfold motive_at; apply (tm_el Δ _ _ wfΔ).
  assert (hl' : length is' = ni) by (rewrite <- (PreRel_length RI ρ is is' hp); exact hl).
  assert (hlen : length (map (ren1 ρ) psL) = np) by (rewrite length_map; exact lenL).
  pose proof (tm_wk ρ wfΔ motRel) as hP.
  replace (ren1 ρ (motive_ty d D psL m)) with (motive_ty d D (map (ren1 ρ) psL) m) in hP
    by (symmetry; exact (motive_ty_ren psL m ρ lenL)).
  rewrite (motive_ty_tele _ m hlen) in hP.
  set (Rest := d_idx D ++ motive_dom d D :: nil) in hP.
  assert (hRest : length Rest = S ni) by (unfold Rest; rewrite length_app, Nat.add_1_r; reflexivity).
  assert (hus : PisRel RedTmEq Δ l (inst_tele (map (ren1 ρ) psL) Rest)
    (subst1 (upn_subst (length Rest) (inst (map (ren1 ρ) psL))) (Sort m))
    (is ++ t :: nil) (is' ++ t' :: nil)).
  { apply PisRel_inst; [rewrite length_app, hRest, hl, Nat.add_1_r; reflexivity
      |rewrite length_app, hRest, hl', Nat.add_1_r; reflexivity|].
    intros j T hT; unfold Rest in hT.
    destruct (Nat.lt_ge_cases j ni) as [hj|hj].
    - rewrite nth_error_app1 in hT by exact hj.
      rewrite firstn_app, !app_nth1 by lia.
      replace (j - length is) with 0 by lia; cbn [firstn]; rewrite app_nil_r.
      destruct (PreRel_nth RI ρ is is' hp j ltac:(lia)) as (hpre & hr).
      assert (hT' : nth_error (d_idx D) (length (firstn j is)) = Some T)
        by (rewrite length_firstn, Nat.min_l by lia; exact hT).
      exact (idxTm Δ ρ _ _ T _ _ wfΔ hpre hT' hr).
    - rewrite nth_error_app2 in hT by exact hj.
      destruct (j - ni) as [|k] eqn:e; [|destruct k; discriminate].
      injection hT as <-; replace j with (length is) by lia.
      rewrite firstn_app, Nat.sub_diag, firstn_all, nth_middle; cbn [firstn].
      rewrite app_nil_r, (motive_dom_inst d D _ _ hlen hl), hl, <- hl', nth_middle; exact ht. }
  pose proof (appsTerm RedTmEq (@tm_app) _ hP (PisRel_apps RedTmEq _ hus)) as h.
  rewrite pis_inst_inst, Sort_subst in h by (rewrite length_app, hRest, hl, Nat.add_1_r; reflexivity).
  exact h.
Qed.

End Motive.
