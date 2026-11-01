(** C4's completeness model under renamings (NbePer.v): given a
    derivation of [teq_] and one from its left closure renamed by [ξ],
    the first's relation carries pairs it relates, renamed by [ξ], into
    the second's, given the same of the relations at the universes
    below the level. Part (n3d5c3) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's NbePerRen.v (CartesianCircle),
    whose [cper_ren] proves the same of C3's relation, defined by
    recursion on the type, at the renamed closure. Departures: C4's
    relations are an inductive family, so the law takes the derivation
    at the renamed closure as given and inverts it, as irrelevance does
    (NbePerIrrel.v), rather than building it as the law under stages
    does (NbePerShift.v): [teq_glue]'s clauses on the equivalence and
    on ungluing are Kripke in stages but not in renamings, so a
    derivation at the renamed closure is not built from the first (the
    decision of 2026-10-31 on the law under renamings). A clause's
    Kripke premises in renamings are related by irrelevance at the
    composite renaming; its other premises by the induction
    hypotheses.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeRenLaws, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export NbeRenLaws.
Import ListNotations.

Section Ren.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_ren : forall j, j < l -> forall xi c c', U j c c' -> U j (cren xi c) (cren xi c').

Local Notation teq_mv := (teq_mv l U U_creg U_ext).
Local Notation teq_cext := (teq_cext l U U_creg U_ext).
Local Notation teq_irr := (teq_irr l U U_creg).

(** [teq_rhead] at regular environments. *)
Lemma teq_rhead_reg A rho delta A' rho' delta' R :
  teq_ l U A rho delta A' rho' delta' R -> cereg rho' -> lhead A rho delta ->
  exists A2 rho2 delta2, cereg rho2 /\ lhead A2 rho2 delta2 /\
    teq_ l U A rho delta A2 rho2 delta2 R.
Proof.
  induction 1; intros Hr' Hl.
  all: try solve [eexists; exists rho', delta'; split; [eassumption | split; [| econstructor; eassumption]];
                  (exact I || assumption)].
  - unfold lhead in Hl; congruence.
  - exact (IHteq_ Hr' Hl).
  - destruct (H dvar) as (A1 & delta1 & Hc0); destruct (Hl _ _ Hc0).
  - destruct (H0 dvar) as (A1 & delta1 & Hc0).
    exact (H2 _ _ Hc0 (cereg_code _ _ (creg_eval _ _ _ Hr')) Hl).
  - exists (TEl t'), rho', delta'; split; [exact Hr' | split; [| eapply teq_ne; eassumption]].
    destruct H as (e & e' & _ & He' & _).
    apply (lhead_ne _ _ _ e' (cereg_mono _ Hr') He').
Qed.

(** Moves [K] to a right closure at its head, by [Hl], and inverts it,
    dismissing the constructors that need a right closure off its
    head. *)
Ltac ren_head K GY Hl :=
  let Hh3 := fresh "Hh3" in let K3 := fresh "K3" in
  destruct (teq_rhead_reg _ _ _ _ _ _ _ K GY Hl) as (? & ? & ? & ? & Hh3 & K3); clear K;
  inversion K3; subst;
  try (unfold lhead in Hh3; congruence);
  try (match goal with H : forall _, exists _ _, ccode _ _ _ _ |- _ =>
         let Hc := fresh in destruct (H dvar) as (? & ? & Hc); destruct (Hh3 _ _ Hc) end).

(** * The law *)

Theorem teq_ren A rho delta A' rho' delta' R :
  teq_ l U A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  forall xi Y rhoY deltaY R', teq_ l U A (cenv_ren xi rho) delta Y rhoY deltaY R' -> cereg rhoY ->
  forall c c', R c c' -> R' (cren xi c) (cren xi c').
Proof.
  intros D; induction D; intros Gr Gr' xi Y rY dY R2 K GY c c' Hc.
  - (* bool *)
    ren_head K GY I. match goal with HR : releq R2 _ |- _ => apply HR end. apply bool_rel_ren, H, Hc.
  - (* the circle *)
    ren_head K GY I. match goal with HR : releq R2 _ |- _ => apply HR end. apply s1_rel_ren, H, Hc.
  - (* universes *)
    ren_head K GY I. match goal with HR : releq R2 _ |- _ => apply HR end. apply U_ren, H0, Hc; exact H.
  - (* Π: the premises at a renaming [ξ'] are those at [ξ' ∘ ξ], by irrelevance. *)
    ren_head K GY I.
    apply H3 in Hc; destruct Hc as (Cc & Cc' & Hf).
    apply H15; split; [apply creg_ren, Cc | split; [apply creg_ren, Cc' |]].
    intros xi' sigma a a' Ha.
    set (zeta := fun n => xi' (xi n)).
    destruct (teq_creg l U U_creg _ _ _ _ _ _ _ (H7 xi' sigma) _ _ Ha) as [Ca Ca'].
    assert (MA : teq_ l U A (cenv_ren xi' (cenv_shift sigma (cenv_ren xi rho))) (dcomp sigma delta)
                   A' (cenv_ren zeta (cenv_shift sigma rho')) (dcomp sigma delta') (RA zeta sigma))
      by (apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H zeta sigma)); [reg | reg | reg | reg
          | exact (ceenv_sym _ _ (ceenv_ren_comp xi' xi (cenv_shift sigma rho))) | apply seq_refl
          | apply ceenv_refl | apply seq_refl]).
    pose proof (proj2 (teq_irr _ _ _ _ _ _ _ _ _ _ _ MA (H7 xi' sigma) ltac:(reg) ltac:(reg) a a') Ha) as Ha0.
    assert (MB : teq_ l U B (ccons a (cenv_ren xi' (cenv_shift sigma (cenv_ren xi rho)))) (dcomp sigma delta)
                   B' (ccons a' (cenv_ren zeta (cenv_shift sigma rho'))) (dcomp sigma delta') (RB zeta sigma a a'))
      by (apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H1 zeta sigma a a' Ha0)); [reg | reg | reg | reg
          | apply ceenv_ccons; [apply comp_eq_refl | exact (ceenv_sym _ _ (ceenv_ren_comp xi' xi (cenv_shift sigma rho)))]
          | apply seq_refl | apply ceenv_refl | apply seq_refl]).
    apply (teq_irr _ _ _ _ _ _ _ _ _ _ _ MB (H8 xi' sigma a a' Ha) ltac:(reg) ltac:(reg)).
    apply (teq_cext _ _ _ _ _ _ _ MB ltac:(reg) ltac:(reg) _ _ _ _ (Hf zeta sigma a a' Ha0)); [| | reg | reg];
      (apply comp_eq_app; [apply comp_eq_sym, (comp_eq_ren_comp xi' xi) | apply comp_eq_refl]).
  - (* Σ *)
    ren_head K GY I.
    apply H6 in Hc; destruct Hc as (Cc & Cc' & Ha & Hb & Hn & Hs).
    assert (Ha1 : RA1 (cfst (cren xi c)) (cfst (cren xi c'))).
    { apply (teq_cext _ _ _ _ _ _ _ H10 ltac:(reg) ltac:(reg) _ _ _ _ (IHD Gr Gr' xi _ _ _ _ H10 H7 _ _ Ha));
        [apply comp_eq_ren_fst | apply comp_eq_ren_fst | reg | reg]. }
    apply H21; split; [apply creg_ren, Cc | split; [apply creg_ren, Cc' | split; [exact Ha1 | split; [| split]]]].
    + assert (KB : teq_ l U B (cenv_ren xi (ccons (cfst c) rho)) delta B'0 (ccons (cfst (cren xi c')) x0) x1
                     (RB1 (cfst (cren xi c)) (cfst (cren xi c'))))
        by (apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H11 _ _ Ha1)); [reg | reg | reg | reg | | apply seq_refl
            | apply ceenv_refl | apply seq_refl];
            intros [| k]; [apply comp_eq_sym, comp_eq_ren_fst | apply comp_eq_refl]).
      apply (teq_cext _ _ _ _ _ _ _ KB ltac:(reg) ltac:(reg) _ _ _ _
               (H0 _ _ Ha ltac:(reg) ltac:(reg) xi _ _ _ _ KB ltac:(reg) _ _ Hb));
        [apply comp_eq_ren_snd | apply comp_eq_ren_snd | reg | reg].
    + (* A neutral reading of a renamed computation is the renaming of
         one of the computation, whose clause holds at the composite
         renaming. *)
      intros d xi' sigma m A1 B1 rho1 delta1 e Hd Hm a a' Ha2 e' He'.
      assert (Hx : exists d0, (d0 = c \/ d0 = c') /\ d = cren xi d0 /\ creg d0)
        by (destruct Hd as [-> | ->]; eexists; (split; [| split; [reflexivity | eassumption]]); tauto).
      destruct Hx as (d0 & Hd0 & -> & Cd0).
      assert (Hn0 : exists rho0 e0, d0 m sigma = RNe (TSigma A1 B1) rho0 delta1 e0).
      { unfold cren, vren in Hm. destruct (d0 m sigma); try discriminate Hm.
        injection Hm as -> _ -> _. eexists _, _; reflexivity. }
      destruct Hn0 as (rho0 & e0 & Hm0).
      set (zeta := fun n => xi' (xi n)).
      destruct (teq_creg l U U_creg _ _ _ _ _ _ _ (H12 xi' sigma) _ _ Ha2) as [Ca Ca'].
      assert (MA : teq_ l U A (cenv_ren xi' (cenv_shift sigma (cenv_ren xi rho))) (dcomp sigma delta)
                     A' (cenv_ren zeta (cenv_shift sigma rho')) (dcomp sigma delta') (RA zeta sigma))
        by (apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H1 zeta sigma)); [reg | reg | reg | reg
            | exact (ceenv_sym _ _ (ceenv_ren_comp xi' xi (cenv_shift sigma rho))) | apply seq_refl
            | apply ceenv_refl | apply seq_refl]).
      pose proof (proj2 (teq_irr _ _ _ _ _ _ _ _ _ _ _ MA (H12 xi' sigma) ltac:(reg) ltac:(reg) a a') Ha2) as Ha0.
      assert (MB : teq_ l U B (ccons a (cenv_ren xi' (cenv_shift sigma (cenv_ren xi rho)))) (dcomp sigma delta)
                     B' (ccons a' (cenv_ren zeta (cenv_shift sigma rho'))) (dcomp sigma delta') (RB zeta sigma a a'))
        by (apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H3 zeta sigma a a' Ha0)); [reg | reg | reg | reg
            | apply ceenv_ccons; [apply comp_eq_refl | exact (ceenv_sym _ _ (ceenv_ren_comp xi' xi (cenv_shift sigma rho)))]
            | apply seq_refl | apply ceenv_refl | apply seq_refl]).
      apply (teq_irr _ _ _ _ _ _ _ _ _ _ _ MB (H13 xi' sigma a a' Ha2) ltac:(reg) ltac:(reg)).
      assert (En : ceenv (cenv_ren zeta (cne_env d0 sigma)) (cenv_ren xi' (cne_env (cren xi d0) sigma))).
      { intros k. eapply comp_eq_trans; [apply comp_eq_sym, (ceenv_ren_comp xi' xi _ k) |].
        apply comp_eq_ren, comp_eq_sym, ceenv_cne_ren. }
      apply (teq_cext _ _ _ _ _ _ _ MB ltac:(reg) ltac:(reg) _ _ _ _
               (Hn d0 zeta sigma m A1 B1 rho0 delta1 e0 Hd0 Hm0 a a' Ha0 e' He')); [| | reg | reg];
        (apply creflect_ext; [apply ceenv_ccons; [apply comp_eq_refl |] | apply seq_refl]).
      * exact (ceenv_sym _ _ (ceenv_ren_comp xi' xi (cenv_shift sigma rho))).
      * exact En.
    + (* The second projection at a first projection, at the composite
         renaming. *)
      intros d xi' sigma a Hd Ha2.
      assert (Hx : exists d0, (d0 = c \/ d0 = c') /\ d = cren xi d0 /\ creg d0)
        by (destruct Hd as [-> | ->]; eexists; (split; [| split; [reflexivity | eassumption]]); tauto).
      destruct Hx as (d0 & Hd0 & -> & Cd0).
      set (zeta := fun n => xi' (xi n)).
      destruct (teq_creg l U U_creg _ _ _ _ _ _ _ (H12 xi' sigma) _ _ Ha2) as [Ca Cfa].
      assert (MA : teq_ l U A (cenv_ren xi' (cenv_shift sigma (cenv_ren xi rho))) (dcomp sigma delta)
                     A' (cenv_ren zeta (cenv_shift sigma rho')) (dcomp sigma delta') (RA zeta sigma))
        by (apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H1 zeta sigma)); [reg | reg | reg | reg
            | exact (ceenv_sym _ _ (ceenv_ren_comp xi' xi (cenv_shift sigma rho))) | apply seq_refl
            | apply ceenv_refl | apply seq_refl]).
      pose proof (proj2 (teq_irr _ _ _ _ _ _ _ _ _ _ _ MA (H12 xi' sigma) ltac:(reg) ltac:(reg) _ _) Ha2) as Ha0.
      assert (E : comp_eq (cren xi' (comp_shift sigma (cren xi d0))) (cren zeta (comp_shift sigma d0)))
        by exact (comp_eq_ren_comp xi' xi (comp_shift sigma d0)).
      assert (Ha3 : RA zeta sigma a (cfst (cren zeta (comp_shift sigma d0))))
        by (apply (teq_cext _ _ _ _ _ _ _ MA ltac:(reg) ltac:(reg) _ _ _ _ Ha0);
            [apply comp_eq_refl | apply comp_eq_fst, E | reg | reg]).
      assert (MB : teq_ l U B (ccons a (cenv_ren xi' (cenv_shift sigma (cenv_ren xi rho)))) (dcomp sigma delta)
                     B' (ccons (cfst (cren zeta (comp_shift sigma d0))) (cenv_ren zeta (cenv_shift sigma rho')))
                     (dcomp sigma delta') (RB zeta sigma a (cfst (cren zeta (comp_shift sigma d0)))))
        by (apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H3 zeta sigma _ _ Ha3)); [reg | reg | reg | reg
            | apply ceenv_ccons; [apply comp_eq_refl | exact (ceenv_sym _ _ (ceenv_ren_comp xi' xi (cenv_shift sigma rho)))]
            | apply seq_refl | apply ceenv_refl | apply seq_refl]).
      apply (teq_irr _ _ _ _ _ _ _ _ _ _ _ MB (H13 xi' sigma _ _ Ha2) ltac:(reg) ltac:(reg)).
      apply (teq_cext _ _ _ _ _ _ _ MB ltac:(reg) ltac:(reg) _ _ _ _ (Hs d0 zeta sigma a Hd0 Ha3));
        [apply comp_eq_snd_at; [apply comp_eq_sym, E | apply comp_eq_refl] | apply comp_eq_snd, comp_eq_sym, E
        | apply creg_snd_at; reg | reg].
  - (* paths: the premises at stages by the induction hypotheses *)
    ren_head K GY I.
    apply H3 in Hc; destruct Hc as (Cc & Cc' & Hp & E0 & E0' & E1 & E1').
    assert (EE : forall (R0 R0' : crel) (r : dim) (a : tm) (x : comp),
      teq_ l U A (cenv_ren xi rho) (dscons r delta) A'0 x0 (dscons r x1) R0' ->
      (forall y y', R0 y y' -> R0' (cren xi y) (cren xi y')) -> creg x ->
      R0 (cpapp x r) (ceval a rho delta) -> R0' (cpapp (cren xi x) r) (ceval a (cenv_ren xi rho) delta)).
    { intros R0 R0' r a x Dx M Cx X.
      apply (teq_cext _ _ _ _ _ _ _ Dx ltac:(reg) ltac:(reg) _ _ _ _ (M _ _ X));
        [apply comp_eq_ren_papp | apply comp_eq_ren_eval | reg | reg]. }
    pose proof (IHD1 Gr Gr' xi _ _ _ _ H9 H4) as M0; pose proof (IHD2 Gr Gr' xi _ _ _ _ H10 H4) as M1.
    apply H19; split; [apply creg_ren, Cc | split; [apply creg_ren, Cc' | split]].
    + intros sigma r.
      apply (teq_cext _ _ _ _ _ _ _ (H8 sigma r) ltac:(reg) ltac:(reg) _ _ _ _
               (H0 sigma r ltac:(reg) ltac:(reg) xi _ _ _ _ (H8 sigma r) ltac:(reg) _ _ (Hp sigma r)));
        [apply comp_eq_ren_papp | apply comp_eq_ren_papp | reg | reg].
    + split; [exact (EE _ _ _ _ _ H9 M0 Cc E0) | split; [exact (EE _ _ _ _ _ H9 M0 Cc' E0') |]].
      split; [exact (EE _ _ _ _ _ H10 M1 Cc E1) | exact (EE _ _ _ _ _ H10 M1 Cc' E1')].
  - (* Glue types off their cofibration: ungluing renamed, and at later
       stages [T] *)
    ren_head K GY H.
    apply H13 in Hc; destruct Hc as (Cc & Cc' & Hb & Ht).
    match goal with HR : releq R2 _ |- _ => apply HR end.
    split; [apply creg_ren, Cc | split; [apply creg_ren, Cc' | split]].
    + apply (teq_cext _ _ _ _ _ _ _ H22 ltac:(reg) ltac:(reg) _ _ _ _ (IHD Gr Gr' xi _ _ _ _ H22 H14 _ _ Hb));
        [apply comp_eq_ren_unglue | apply comp_eq_ren_unglue | reg | reg].
    + intros sigma Hs.
      exact (H5 sigma Hs ltac:(reg) ltac:(reg) xi _ _ _ _ (H24 sigma Hs) ltac:(reg) _ _ (Ht sigma Hs)).
  - (* Glue types on their cofibration *)
    inversion K; subst; try (unfold lhead in *; congruence).
    eapply IHD; eassumption.
  - eapply IHD; eassumption.
  - (* decodings: the renamed term reads the same code, at a renamed
       environment *)
    pose proof (creg_eval t rho delta Gr) as Ct.
    destruct (H dvar) as (A1 & d1 & Hc1).
    destruct (ccode_ext _ _ _ _ _ (comp_eq_ren_eval xi t rho delta) (proj2 (ccode_ren xi _ _ _ _) Hc1))
      as (d2 & Hc2 & S).
    pose proof (teq_el_l_inv l U _ _ _ _ _ _ _ _ _ (cereg_mono _ (cereg_ren _ _ Gr)) Hc2 K) as K1.
    assert (K2 : teq_ l U A1 (cenv_ren xi (ccode_env (ceval t rho delta) dvar)) d1 Y rY dY R2).
    { apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ K1); [reg | reg | reg | reg | | apply seq_sym, S | apply ceenv_refl
        | apply seq_refl].
      eapply ceenv_trans; [apply ceenv_code, comp_eq_sym, comp_eq_ren_eval | apply ceenv_code_ren]. }
    exact (H1 _ _ Hc1 (cereg_code _ _ Ct) Gr' xi _ _ _ _ K2 GY _ _ Hc).
  - destruct (H0 dvar) as (A1 & d1 & Hc1).
    exact (H2 _ _ Hc1 Gr (cereg_code _ _ (creg_eval _ _ _ Gr')) xi _ _ _ _ K GY _ _ Hc).
  - (* neutral codes: the renamed term reads the renamed neutral codes,
       and the same codes elsewhere *)
    pose proof H as H'; destruct H' as (e & e' & He & _ & _).
    pose proof (creg_eval t rho delta Gr) as Ct; pose proof (creg_eval t' rho' delta' Gr') as Ct'.
    assert (Hl : lhead (TEl t) (cenv_ren xi rho) delta)
      by (apply lhead_ren, (lhead_ne _ _ _ e (cereg_mono _ Gr) He)).
    ren_head K GY Hl.
    all: pose proof (ccne_ext _ _ _ _ (comp_eq_ren_eval xi t rho delta) (ccne_ren xi _ _ _ He)) as He2.
    1: { destruct (H12 dvar) as (B1 & b1 & Hb).
         destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ (cereg_mono _ (cereg_ren _ _ Gr))) He2 Hb). }
    apply H3 in Hc; destruct Hc as (Cc & Cc' & Hs).
    pose proof (comp_eq_ren_eval xi t rho delta) as Er.
    match goal with HR : releq R2 _ |- _ => apply HR end.
    split; [apply creg_ren, Cc | split; [apply creg_ren, Cc' |]].
    intros sigma; destruct (Hs sigma) as [Hn Hcd]; split.
    + intros (f & Hf).
      destruct (ccne_ren_inv _ _ _ _ (ccne_ext _ _ _ _ (comp_eq_sym _ _ Er) Hf)) as (f0 & Hf0 & ->).
      destruct (Hn (ex_intro _ f0 Hf0)) as (x2 & Hx & Hx').
      exists (tm_ren xi x2); split; apply cnf_ren; assumption.
    + intros (B & b & Hb).
      destruct (H13 sigma) as [(f & f' & Hf & _) | (B2 & b2 & B2' & b2' & Hk & Hk')];
        [destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ (cereg_mono _ (cereg_ren _ _ Gr))) Hf Hb) |].
      destruct (ccode_ext _ _ _ _ _ (comp_eq_sym _ _ Er) Hk) as (b3 & Hk1 & S3).
      pose proof (proj1 (ccode_ren _ _ _ _ _) Hk1) as Hk0.
      destruct (H0 sigma) as [(f & f' & Hf & _) | (A3 & d3 & A3' & d3' & _ & Hc3')];
        [destruct (ccne_ccode _ _ _ _ _ (creg_mono _ Ct) Hf Hk0) |].
      assert (KS : teq_ l U B2 (cenv_ren xi (ccode_env (ceval t rho delta) sigma)) b3 B2'
                     (ccode_env (ceval t'0 x0 x1) sigma) b2' (Rs0 sigma)).
      { apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H14 _ _ _ _ _ Hk Hk')); [reg | reg | reg | reg | | exact S3
          | apply ceenv_refl | apply seq_refl].
        eapply ceenv_trans; [apply ceenv_code, comp_eq_sym, Er | apply ceenv_code_ren]. }
      exact (H2 sigma _ _ _ _ Hk0 Hc3' ltac:(reg) ltac:(reg) xi _ _ _ _ KS ltac:(reg) _ _
               (Hcd (ex_intro _ _ (ex_intro _ _ Hk0)))).
Qed.

End Ren.

(** * At the levels *)

Corollary teq_ren_lvl l A rho delta A' rho' delta' R :
  teq l A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  forall xi Y rhoY deltaY R', teq l A (cenv_ren xi rho) delta Y rhoY deltaY R' -> cereg rhoY ->
  forall c c', R c c' -> R' (cren xi c) (cren xi c').
Proof.
  apply teq_ren; [intros j _; apply uels_creg | intros j Hj; apply (uels_laws l j Hj) | intros j _; apply uels_ren].
Qed.

(** * Examples *)

(** The functions from [bool] to [bool] that a derivation relates are
    related, renamed, by any derivation at the renamed closures. *)
Example teq_ren_pi_bool l xi rho delta Y rhoY deltaY R c c' :
  cereg rho -> cereg rhoY ->
  teq l (TPi TBool TBool) (cenv_ren xi rho) delta Y rhoY deltaY R ->
  (forall xi' sigma a a', bool_rel a a' ->
     bool_rel (capp (cren xi' (comp_shift sigma c)) a) (capp (cren xi' (comp_shift sigma c')) a')) ->
  creg c -> creg c' -> R (cren xi c) (cren xi c').
Proof.
  intros Gr GY D H Cc Cc'.
  exact (teq_ren_lvl _ _ _ _ _ _ _ _ (teq_pi_bool l rho delta rho delta) Gr Gr xi _ _ _ _ D GY c c'
           (conj Cc (conj Cc' H))).
Qed.
