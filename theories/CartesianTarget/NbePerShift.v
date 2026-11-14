(** C5's completeness model under stages (NbePer.v): a derivation of
    [teq_] at closures shifted by a stage [τ], whose relation holds of
    the shifts by [τ] of the computations the first relates, given the
    same of the relations at the universes below the level. A part of
    C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbePerShift.v
    (CartesianUniverses), whose header gives the technique and its
    sources. Departures for C5: the cases of the natural numbers, the
    empty type and the unit type shift their relations
    (NbeShiftSumId.v); at a sum and an identity type, the shifted
    derivation takes the families at the composite stages, as at Π,
    and the clauses [sum_at] and [id_at] move from a composite shift to
    two shifts; at an identity type, a path constant where its
    cofibration holds at a later stage [s] is related at the family's
    stage [s ∘ σ ∘ τ], equal to [(s ∘ σ) ∘ τ] up to reassociation,
    whose relations agree by irrelevance.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeShiftSumId.
From Loquat.CartesianTarget Require Export NbeShiftNat.
From Loquat.CartesianTarget Require Import NbeRegularRead.
Import ListNotations.


Section Shift.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').

Local Notation teq_mv := (teq_mv l U U_creg U_ext).
Local Notation teq_cext := (teq_cext l U U_creg U_ext).
Local Notation teq_irr := (teq_irr l U U_creg).
Local Notation teq_nat_shift := (teq_nat_shift l U U_creg U_per U_ext).
Local Notation teq_ne_shift := (teq_ne_shift l U U_creg U_per U_ext).
Local Notation ne_nat_shift := (ne_nat_shift l U U_creg U_ext).
Local Notation el_of_ne := (el_of_ne l U U_creg U_ext).
Local Notation el_ne_of_ne := (el_ne_of_ne l U U_creg U_ext).

(** * The law *)

Theorem teq_shift A rho delta A' rho' delta' R :
  teq_ l U A rho delta A' rho' delta' R -> cereg rho -> cereg rho' -> forall tau,
  exists R', teq_ l U A (cenv_shift tau rho) (dcomp tau delta) A' (cenv_shift tau rho') (dcomp tau delta') R' /\
    forall c c', R c c' -> R' (comp_shift tau c) (comp_shift tau c').
Proof.
  intros D; pose proof D as D0; revert D0.
  induction D; intros D0 Gr Gr' tau.
  - (* bool *)
    exists bool_rel; split; [apply teq_bool, releq_refl |].
    intros c c' Hc; apply bool_rel_shift, H, Hc.
  - (* the circle *)
    exists s1_rel; split; [apply teq_s1, releq_refl |].
    intros c c' Hc; apply s1_rel_shift, H, Hc.
  - (* the natural numbers *)
    exists nat_rel; split; [apply teq_nat, releq_refl |].
    intros c c' Hc; apply nat_rel_shift, H, Hc.
  - (* the empty type *)
    exists empty_rel; split; [apply teq_empty, releq_refl |].
    intros c c' Hc; apply empty_rel_shift, H, Hc.
  - (* the unit type *)
    exists unit_rel; split; [apply teq_unit, releq_refl |].
    intros c c' Hc; apply unit_rel_shift, H, Hc.
  - (* universes *)
    exists (U j); split; [apply teq_univ; [exact H | apply releq_refl] |].
    intros c c' Hc; apply U_shift, H0, Hc; exact H.
  - (* Π *)
    assert (EA : forall xi sigma rho0, cereg rho0 ->
      ceenv (cenv_ren xi (cenv_shift (dcomp sigma tau) rho0)) (cenv_ren xi (cenv_shift sigma (cenv_shift tau rho0))))
      by (intros; apply ceenv_ren, ceenv_sym, ceenv_shift_comp; assumption).
    assert (CA : forall xi sigma a a', RA xi sigma a a' -> creg a /\ creg a')
      by (intros xi sigma a a' Ha; exact (teq_creg l U U_creg _ _ _ _ _ _ _ (H xi sigma) _ _ Ha)).
    exists (fun c c' => creg c /\ creg c' /\ forall xi sigma a a', RA xi (dcomp sigma tau) a a' ->
      RB xi (dcomp sigma tau) a a' (capp (cren xi (comp_shift sigma c)) a) (capp (cren xi (comp_shift sigma c')) a')).
    split.
    + apply (teq_pi _ _ _ _ _ _ _ _ _ _ (fun xi sigma => RA xi (dcomp sigma tau))
               (fun xi sigma => RB xi (dcomp sigma tau))); [| | apply releq_refl].
      * intros xi sigma; apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H xi (dcomp sigma tau)));
          [reg | reg | reg | reg | apply EA, Gr | apply dcomp_assoc | apply EA, Gr' | apply dcomp_assoc].
      * intros xi sigma a a' Ha; destruct (CA _ _ _ _ Ha) as [Ca Ca'].
        apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H1 xi (dcomp sigma tau) a a' Ha)); [reg | reg | reg | reg | | apply dcomp_assoc | | apply dcomp_assoc];
          (apply ceenv_ccons; [apply comp_eq_refl | apply EA; assumption]).
    + intros c c' Hc; apply H3 in Hc; destruct Hc as (Cc & Cc' & Hf).
      split; [apply creg_shift, Cc | split; [apply creg_shift, Cc' |]].
      intros xi sigma a a' Ha; destruct (CA _ _ _ _ Ha) as [Ca Ca'].
      apply (teq_cext _ _ _ _ _ _ _ (H1 xi (dcomp sigma tau) a a' Ha) ltac:(reg) ltac:(reg) _ _ _ _
               (Hf xi (dcomp sigma tau) a a' Ha)); [| | reg | reg];
        (apply comp_eq_app; [apply comp_eq_ren, comp_eq_sym, comp_eq_shift_comp; assumption | apply comp_eq_refl]).
  - (* Σ *)
    assert (EA : forall xi sigma rho0, cereg rho0 ->
      ceenv (cenv_ren xi (cenv_shift (dcomp sigma tau) rho0)) (cenv_ren xi (cenv_shift sigma (cenv_shift tau rho0))))
      by (intros; apply ceenv_ren, ceenv_sym, ceenv_shift_comp; assumption).
    assert (CA : forall xi sigma a a', RA xi sigma a a' -> creg a /\ creg a')
      by (intros xi sigma a a' Ha; exact (teq_creg l U U_creg _ _ _ _ _ _ _ (H1 xi sigma) _ _ Ha)).
    assert (CA0 : forall a a', RA0 a a' -> creg a /\ creg a')
      by (intros a a' Ha; exact (teq_creg l U U_creg _ _ _ _ _ _ _ D _ _ Ha)).
    (* The Kripke premises at the stage itself. *)
    assert (KA : teq_ l U A (cenv_shift tau rho) (dcomp tau delta) A' (cenv_shift tau rho') (dcomp tau delta')
                   (RA (fun n => n) tau))
      by (apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H1 (fun n => n) tau));
          [reg | reg | reg | reg | apply ceenv_ren_id | apply seq_refl | apply ceenv_ren_id | apply seq_refl]).
    assert (KB : forall a a', RA (fun n => n) tau a a' ->
      teq_ l U B (ccons a (cenv_shift tau rho)) (dcomp tau delta) B' (ccons a' (cenv_shift tau rho'))
        (dcomp tau delta') (RB (fun n => n) tau a a')).
    { intros a a' Ha; destruct (CA _ _ _ _ Ha) as [Ca Ca'].
      apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H3 _ _ _ _ Ha)); [reg | reg | reg | reg | | apply seq_refl | | apply seq_refl];
        (apply ceenv_ccons; [apply comp_eq_refl | apply ceenv_ren_id]). }
    destruct (IHD D Gr Gr' tau) as (RA0s & DA0 & MA0).
    pose proof (teq_irr _ _ _ _ _ _ _ _ _ _ _ DA0 KA ltac:(reg) ltac:(reg)) as IA.
    exists (fun c c' => creg c /\ creg c' /\ RA (fun n => n) tau (cfst c) (cfst c') /\
      RB (fun n => n) tau (cfst c) (cfst c') (csnd c) (csnd c') /\
      (forall d xi sigma m A1 B1 rho1 delta1 e, d = c \/ d = c' ->
        d m sigma = RNe (TSigma A1 B1) rho1 delta1 e ->
        forall a a', RA xi (dcomp sigma tau) a a' -> forall e', nterm e' ->
        RB xi (dcomp sigma tau) a a'
          (creflect B (ccons a (cenv_ren xi (cenv_shift sigma (cenv_shift tau rho)))) (dcomp sigma (dcomp tau delta)) e')
          (creflect B1 (ccons a' (cenv_ren xi (cne_env d sigma))) delta1 e')) /\
      forall d xi sigma a, d = c \/ d = c' ->
        RA xi (dcomp sigma tau) a (cfst (cren xi (comp_shift sigma d))) ->
        RB xi (dcomp sigma tau) a (cfst (cren xi (comp_shift sigma d)))
          (csnd_at (cren xi (comp_shift sigma d)) a) (csnd (cren xi (comp_shift sigma d)))).
    split.
    + apply (teq_sigma _ _ _ _ _ _ _ _ _ _ (RA (fun n => n) tau) (RB (fun n => n) tau)
               (fun xi sigma => RA xi (dcomp sigma tau)) (fun xi sigma => RB xi (dcomp sigma tau)));
        [exact KA | exact KB | | | | apply releq_refl].
      * intros xi sigma; apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H1 xi (dcomp sigma tau)));
          [reg | reg | reg | reg | apply EA, Gr | apply dcomp_assoc | apply EA, Gr' | apply dcomp_assoc].
      * intros xi sigma a a' Ha; destruct (CA _ _ _ _ Ha) as [Ca Ca'].
        apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H3 xi (dcomp sigma tau) a a' Ha));
          [reg | reg | reg | reg | | apply dcomp_assoc | | apply dcomp_assoc];
          (apply ceenv_ccons; [apply comp_eq_refl | apply EA; assumption]).
      * intros xi sigma a a' Ha e' He'; destruct (CA _ _ _ _ Ha) as [Ca Ca'].
        apply (teq_cext _ _ _ _ _ _ _ (H3 xi (dcomp sigma tau) a a' Ha) ltac:(reg) ltac:(reg) _ _ _ _
                 (H5 xi (dcomp sigma tau) a a' Ha e' He')); [| | reg | reg];
          (apply creflect_ext; [apply ceenv_ccons; [apply comp_eq_refl | apply EA; assumption] | apply dcomp_assoc]).
    + intros c c' Hc; apply H6 in Hc; destruct Hc as (Cc & Cc' & Ha & Hb & Hn & Hs).
      destruct (CA0 _ _ Ha) as [Cf Cf'].
      assert (Ha' : RA (fun n => n) tau (cfst (comp_shift tau c)) (cfst (comp_shift tau c'))).
      { apply (teq_cext _ _ _ _ _ _ _ KA ltac:(reg) ltac:(reg) _ _ _ _ (proj1 (IA _ _) (MA0 _ _ Ha)));
          [apply comp_eq_shift_fst | apply comp_eq_shift_fst | reg | reg]. }
      split; [apply creg_shift, Cc | split; [apply creg_shift, Cc' | split; [exact Ha' | split; [| split]]]].
      * destruct (H0 _ _ Ha (H _ _ Ha) ltac:(reg) ltac:(reg) tau) as (RBs & DB & MB).
        assert (DB' : teq_ l U B (ccons (cfst (comp_shift tau c)) (cenv_shift tau rho)) (dcomp tau delta)
                        B' (ccons (cfst (comp_shift tau c')) (cenv_shift tau rho')) (dcomp tau delta') RBs).
        { apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ DB); [reg | reg | reg | reg | | apply seq_refl | | apply seq_refl];
            (intros [| k]; [apply comp_eq_shift_fst | apply comp_eq_refl]). }
        pose proof (teq_irr _ _ _ _ _ _ _ _ _ _ _ DB' (KB _ _ Ha') ltac:(reg) ltac:(reg)) as IB.
        apply (teq_cext _ _ _ _ _ _ _ (KB _ _ Ha') ltac:(reg) ltac:(reg) _ _ _ _ (proj1 (IB _ _) (MB _ _ Hb)));
          [apply comp_eq_shift_snd, Cc | apply comp_eq_shift_snd, Cc' | reg | reg].
      * intros d xi sigma m A1 B1 rho1 delta1 e Hd Hm a a' Ha2 e' He'.
        destruct (CA _ _ _ _ Ha2) as [Ca Ca'].
        assert (Hd' : exists d0, d = comp_shift tau d0 /\ (d0 = c \/ d0 = c') /\ creg d0)
          by (destruct Hd as [-> | ->]; eexists; (split; [reflexivity | split; [tauto | assumption]])).
        destruct Hd' as (d0 & -> & Hd0 & Cd0).
        apply (teq_cext _ _ _ _ _ _ _ (H3 xi (dcomp sigma tau) a a' Ha2) ltac:(reg) ltac:(reg) _ _ _ _
                 (Hn d0 xi (dcomp sigma tau) m A1 B1 rho1 delta1 e Hd0 Hm a a' Ha2 e' He'));
          [| apply comp_eq_refl | reg | reg].
        apply creflect_ext; [apply ceenv_ccons; [apply comp_eq_refl | apply EA; assumption] | apply dcomp_assoc].
      * intros d xi sigma a Hd Ha2.
        assert (Hd' : exists d0, d = comp_shift tau d0 /\ (d0 = c \/ d0 = c') /\ creg d0)
          by (destruct Hd as [-> | ->]; eexists; (split; [reflexivity | split; [tauto | assumption]])).
        destruct Hd' as (d0 & -> & Hd0 & Cd0); destruct (CA _ _ _ _ Ha2) as [Ca Cfa].
        assert (E : comp_eq (cren xi (comp_shift sigma (comp_shift tau d0)))
                      (cren xi (comp_shift (dcomp sigma tau) d0)))
          by (apply comp_eq_ren, comp_eq_shift_comp, Cd0).
        assert (Ha3 : RA xi (dcomp sigma tau) a (cfst (cren xi (comp_shift (dcomp sigma tau) d0))))
          by (apply (teq_cext _ _ _ _ _ _ _ (H1 xi (dcomp sigma tau)) ltac:(reg) ltac:(reg) _ _ _ _ Ha2);
              [apply comp_eq_refl | apply comp_eq_fst, E | reg | reg]).
        destruct (CA _ _ _ _ Ha3) as [_ Cf3].
        pose proof (teq_irr _ _ _ _ _ _ _ _ _ _ _ (H3 _ _ _ _ Ha3) (H3 _ _ _ _ Ha2) ltac:(reg) ltac:(reg)) as Q2.
        apply Q2, (teq_cext _ _ _ _ _ _ _ (H3 _ _ _ _ Ha3) ltac:(reg) ltac:(reg) _ _ _ _
                     (Hs d0 xi (dcomp sigma tau) a Hd0 Ha3));
          [apply comp_eq_snd_at; [apply comp_eq_sym, E | apply comp_eq_refl] | apply comp_eq_snd, comp_eq_sym, E
          | apply creg_snd_at; reg | reg].
  - (* paths *)
    assert (EP : forall sigma rho0, cereg rho0 ->
      ceenv (cenv_shift (dcomp sigma tau) rho0) (cenv_shift sigma (cenv_shift tau rho0)))
      by (intros; apply ceenv_sym, ceenv_shift_comp; assumption).
    assert (SD : forall (dl : stage) (r : dim), seq (dcomp tau (dscons r dl)) (dscons (dsubst tau r) (dcomp tau dl)))
      by (intros dl r [| n]; reflexivity).
    destruct (IHD1 D1 Gr Gr' tau) as (RA0s & DA0 & MA0).
    destruct (IHD2 D2 Gr Gr' tau) as (RA1s & DA1 & MA1).
    assert (DA0' : teq_ l U A (cenv_shift tau rho) (dscons d0 (dcomp tau delta))
                    A' (cenv_shift tau rho') (dscons d0 (dcomp tau delta')) RA0s)
      by (apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ DA0);
          [reg | reg | reg | reg | apply ceenv_refl | apply SD | apply ceenv_refl | apply SD]).
    pose proof (teq_irr _ _ _ _ _ _ _ _ _ _ _ DA0' (H tau d0) ltac:(reg) ltac:(reg)) as IA0.
    assert (DA1' : teq_ l U A (cenv_shift tau rho) (dscons d1 (dcomp tau delta))
                    A' (cenv_shift tau rho') (dscons d1 (dcomp tau delta')) RA1s)
      by (apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ DA1);
          [reg | reg | reg | reg | apply ceenv_refl | apply SD | apply ceenv_refl | apply SD]).
    pose proof (teq_irr _ _ _ _ _ _ _ _ _ _ _ DA1' (H tau d1) ltac:(reg) ltac:(reg)) as IA1.
    (* An endpoint's relation at the shifts. *)
    assert (EE : forall (R0 R0s : crel) (r : dim) (a : tm) (x : comp), creg x -> releq R0s (RA tau r) ->
      (forall y y', R0 y y' -> R0s (comp_shift tau y) (comp_shift tau y')) -> dsubst tau r = r ->
      R0 (cpapp x r) (ceval a rho delta) ->
      RA tau r (cpapp (comp_shift tau x) r) (ceval a (cenv_shift tau rho) (dcomp tau delta))).
    { intros R0 R0s r a x Cx I M Er X.
      apply (teq_cext _ _ _ _ _ _ _ (H tau r) ltac:(reg) ltac:(reg) _ _ _ _ (proj1 (I _ _) (M _ _ X)));
        [| apply comp_eq_shift_eval, Gr | reg | reg].
      pose proof (comp_eq_shift_papp tau x r) as Q; rewrite Er in Q; exact Q. }
    exists (fun c c' => creg c /\ creg c' /\
      (forall sigma r, RA (dcomp sigma tau) r (cpapp (comp_shift sigma c) r) (cpapp (comp_shift sigma c') r)) /\
      RA tau d0 (cpapp c d0) (ceval a0 (cenv_shift tau rho) (dcomp tau delta)) /\
      RA tau d0 (cpapp c' d0) (ceval a0 (cenv_shift tau rho) (dcomp tau delta)) /\
      RA tau d1 (cpapp c d1) (ceval a1 (cenv_shift tau rho) (dcomp tau delta)) /\
      RA tau d1 (cpapp c' d1) (ceval a1 (cenv_shift tau rho) (dcomp tau delta))).
    split.
    + apply (teq_path _ _ _ _ _ _ _ _ _ _ _ _ (fun sigma r => RA (dcomp sigma tau) r) (RA tau d0) (RA tau d1));
        [| exact (H tau d0) | exact (H tau d1) | | | apply releq_refl].
      * intros sigma r; apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H (dcomp sigma tau) r));
          [reg | reg | reg | reg | apply EP, Gr | apply dscons_seq, dcomp_assoc
          | apply EP, Gr' | apply dscons_seq, dcomp_assoc].
      * apply (teq_cext _ _ _ _ _ _ _ (H tau d0) ltac:(reg) ltac:(reg) _ _ _ _ (proj1 (IA0 _ _) (MA0 _ _ H1)));
          [apply comp_eq_shift_eval, Gr | apply comp_eq_shift_eval, Gr' | reg | reg].
      * apply (teq_cext _ _ _ _ _ _ _ (H tau d1) ltac:(reg) ltac:(reg) _ _ _ _ (proj1 (IA1 _ _) (MA1 _ _ H2)));
          [apply comp_eq_shift_eval, Gr | apply comp_eq_shift_eval, Gr' | reg | reg].
    + intros c c' Hc; apply H3 in Hc; destruct Hc as (Cc & Cc' & Hp & E0 & E0' & E1 & E1').
      split; [apply creg_shift, Cc | split; [apply creg_shift, Cc' | split]].
      * intros sigma r; apply (teq_cext _ _ _ _ _ _ _ (H (dcomp sigma tau) r) ltac:(reg) ltac:(reg) _ _ _ _
                                 (Hp (dcomp sigma tau) r)); [| | reg | reg];
          (apply comp_eq_papp, comp_eq_sym, comp_eq_shift_comp; assumption).
      * split; [exact (EE _ _ _ _ _ Cc IA0 MA0 eq_refl E0) | split; [exact (EE _ _ _ _ _ Cc' IA0 MA0 eq_refl E0') |]].
        split; [exact (EE _ _ _ _ _ Cc IA1 MA1 eq_refl E1) | exact (EE _ _ _ _ _ Cc' IA1 MA1 eq_refl E1')].
  - (* sums *)
    assert (EA : forall xi sigma rho0, cereg rho0 ->
      ceenv (cenv_ren xi (cenv_shift (dcomp sigma tau) rho0)) (cenv_ren xi (cenv_shift sigma (cenv_shift tau rho0))))
      by (intros; apply ceenv_ren, ceenv_sym, ceenv_shift_comp; assumption).
    eexists; split.
    + apply (teq_sum _ _ _ _ _ _ _ _ _ _ (fun xi sigma => RA xi (dcomp sigma tau)) (fun xi sigma => RB xi (dcomp sigma tau)));
        [| | apply releq_refl | |].
      * intros xi sigma; apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H xi (dcomp sigma tau)));
          [reg | reg | reg | reg | apply EA, Gr | apply dcomp_assoc | apply EA, Gr' | apply dcomp_assoc].
      * intros xi sigma; apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H1 xi (dcomp sigma tau)));
          [reg | reg | reg | reg | apply EA, Gr | apply dcomp_assoc | apply EA, Gr' | apply dcomp_assoc].
      * intros xi sigma e' He'.
        apply (teq_cext _ _ _ _ _ _ _ (H xi (dcomp sigma tau)) ltac:(reg) ltac:(reg) _ _ _ _ (H4 xi (dcomp sigma tau) e' He'));
          [| | reg | reg]; (apply creflect_ext; [apply EA; assumption | apply dcomp_assoc]).
      * intros xi sigma e' He'.
        apply (teq_cext _ _ _ _ _ _ _ (H1 xi (dcomp sigma tau)) ltac:(reg) ltac:(reg) _ _ _ _ (H5 xi (dcomp sigma tau) e' He'));
          [| | reg | reg]; (apply creflect_ext; [apply EA; assumption | apply dcomp_assoc]).
    + intros c c' Hc; apply H3 in Hc; destruct Hc as (Cc & Cc' & Hs & Hn).
      split; [apply creg_shift, Cc | split; [apply creg_shift, Cc' | split]].
      * intros xi sigma; apply sum_at_shift_comp; [| | exact Cc | exact Cc' | exact (Hs xi (dcomp sigma tau))].
        -- exact (teq_cext _ _ _ _ _ _ _ (H xi (dcomp sigma tau)) ltac:(reg) ltac:(reg)).
        -- exact (teq_cext _ _ _ _ _ _ _ (H1 xi (dcomp sigma tau)) ltac:(reg) ltac:(reg)).
      * intros d xi sigma tau1 m A1 B1 rho1 delta1 e Hd Hm e' He'.
        assert (Hd' : exists d0, d = comp_shift tau d0 /\ (d0 = c \/ d0 = c') /\ creg d0)
          by (destruct Hd as [-> | ->]; eexists; (split; [reflexivity | split; [tauto | assumption]])).
        destruct Hd' as (d0 & -> & Hd0 & Cd0).
        destruct (Hn d0 xi (dcomp sigma tau) tau1 m A1 B1 rho1 delta1 e Hd0 Hm e' He') as [Na Nb].
        assert (S : seq (dcomp tau1 (dcomp sigma tau)) (dcomp (dcomp tau1 sigma) tau))
          by (apply seq_sym, dcomp_assoc).
        assert (ES : forall rho0, cereg rho0 ->
          ceenv (cenv_ren xi (cenv_shift (dcomp tau1 (dcomp sigma tau)) rho0))
                (cenv_ren xi (cenv_shift (dcomp tau1 sigma) (cenv_shift tau rho0)))).
        { intros rho0 G0; eapply ceenv_trans; [| apply EA, G0].
          apply ceenv_ren; intros k; apply comp_eq_shift_seq; [apply G0 | exact S]. }
        assert (SD : forall delta0, seq (dcomp (dcomp tau1 (dcomp sigma tau)) delta0) (dcomp (dcomp tau1 sigma) (dcomp tau delta0)))
          by (intros delta0; eapply seq_trans; [apply dcomp_seq; [exact S | apply seq_refl] | apply dcomp_assoc]).
        split.
        -- assert (M : teq_ l U A (cenv_ren xi (cenv_shift (dcomp tau1 (dcomp sigma tau)) rho)) (dcomp (dcomp tau1 (dcomp sigma tau)) delta)
                    A' (cenv_ren xi (cenv_shift (dcomp (dcomp tau1 sigma) tau) rho')) (dcomp (dcomp (dcomp tau1 sigma) tau) delta')
                    (RA xi (dcomp (dcomp tau1 sigma) tau)))
             by (apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H xi (dcomp (dcomp tau1 sigma) tau))); [reg | reg | reg | reg
                   | apply ceenv_ren; intros k; apply comp_eq_shift_seq; [apply Gr | apply seq_sym, S]
                   | apply dcomp_seq; [apply seq_sym, S | apply seq_refl] | apply ceenv_refl | apply seq_refl]).
           pose proof (teq_irr _ _ _ _ _ _ _ _ _ _ _ (H xi (dcomp tau1 (dcomp sigma tau))) M ltac:(reg) ltac:(reg)) as RS.
           apply (proj1 (RS _ _)) in Na.
           apply (teq_cext _ _ _ _ _ _ _ (H xi (dcomp (dcomp tau1 sigma) tau)) ltac:(reg) ltac:(reg) _ _ _ _ Na);
             [apply creflect_ext; [apply ES; assumption | apply SD] | apply comp_eq_refl | reg | reg].
        -- assert (M : teq_ l U B (cenv_ren xi (cenv_shift (dcomp tau1 (dcomp sigma tau)) rho)) (dcomp (dcomp tau1 (dcomp sigma tau)) delta)
                    B' (cenv_ren xi (cenv_shift (dcomp (dcomp tau1 sigma) tau) rho')) (dcomp (dcomp (dcomp tau1 sigma) tau) delta')
                    (RB xi (dcomp (dcomp tau1 sigma) tau)))
             by (apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H1 xi (dcomp (dcomp tau1 sigma) tau))); [reg | reg | reg | reg
                   | apply ceenv_ren; intros k; apply comp_eq_shift_seq; [apply Gr | apply seq_sym, S]
                   | apply dcomp_seq; [apply seq_sym, S | apply seq_refl] | apply ceenv_refl | apply seq_refl]).
           pose proof (teq_irr _ _ _ _ _ _ _ _ _ _ _ (H1 xi (dcomp tau1 (dcomp sigma tau))) M ltac:(reg) ltac:(reg)) as RS.
           apply (proj1 (RS _ _)) in Nb.
           apply (teq_cext _ _ _ _ _ _ _ (H1 xi (dcomp (dcomp tau1 sigma) tau)) ltac:(reg) ltac:(reg) _ _ _ _ Nb);
             [apply creflect_ext; [apply ES; assumption | apply SD] | apply comp_eq_refl | reg | reg].
  - (* identity types *)
    assert (EA : forall xi sigma rho0, cereg rho0 ->
      ceenv (cenv_ren xi (cenv_shift (dcomp sigma tau) rho0)) (cenv_ren xi (cenv_shift sigma (cenv_shift tau rho0))))
      by (intros; apply ceenv_ren, ceenv_sym, ceenv_shift_comp; assumption).
    assert (ES : forall xi s1 s2 rho0, cereg rho0 -> seq s1 s2 ->
      ceenv (cenv_ren xi (cenv_shift s1 rho0)) (cenv_ren xi (cenv_shift s2 rho0)))
      by (intros xi s1 s2 rho0 G S; apply ceenv_ren; intros k; apply comp_eq_shift_seq; [apply G | exact S]).
    (* The relations at [A] at stages that agree pointwise. *)
    assert (RS : forall xi s1 s2, seq s1 s2 -> releq (RA xi s1) (RA xi s2)).
    { intros xi s1 s2 S.
      assert (M : teq_ l U A (cenv_ren xi (cenv_shift s1 rho)) (dcomp s1 delta)
                    A' (cenv_ren xi (cenv_shift s2 rho')) (dcomp s2 delta') (RA xi s2))
        by (apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H xi s2)); [reg | reg | reg | reg | apply ES; [exact Gr | apply seq_sym, S]
              | apply dcomp_seq; [apply seq_sym, S | apply seq_refl] | apply ceenv_refl | apply seq_refl]).
      exact (teq_irr _ _ _ _ _ _ _ _ _ _ _ (H xi s1) M ltac:(reg) ltac:(reg)). }
    eexists; split.
    + apply (teq_id _ _ _ _ _ _ _ _ _ _ _ _ (fun xi sigma => RA xi (dcomp sigma tau)) (fun xi sigma => RP xi (dcomp sigma tau)));
        [| | apply releq_refl | | |].
      * intros xi sigma; apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H xi (dcomp sigma tau)));
          [reg | reg | reg | reg | apply EA, Gr | apply dcomp_assoc | apply EA, Gr' | apply dcomp_assoc].
      * intros xi sigma; apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H1 xi (dcomp sigma tau)));
          [reg | reg | reg | reg | apply EA, Gr | apply dcomp_assoc | apply EA, Gr' | apply dcomp_assoc].
      * intros xi sigma.
        apply (teq_cext _ _ _ _ _ _ _ (H xi (dcomp sigma tau)) ltac:(reg) ltac:(reg) _ _ _ _ (H4 xi (dcomp sigma tau)));
          [| | reg | reg]; (apply comp_eq_eval; [apply EA; assumption | apply dcomp_assoc]).
      * intros xi sigma.
        apply (teq_cext _ _ _ _ _ _ _ (H xi (dcomp sigma tau)) ltac:(reg) ltac:(reg) _ _ _ _ (H5 xi (dcomp sigma tau)));
          [| | reg | reg]; (apply comp_eq_eval; [apply EA; assumption | apply dcomp_assoc]).
      * intros xi sigma e' He'.
        apply (teq_cext _ _ _ _ _ _ _ (H xi (dcomp sigma tau)) ltac:(reg) ltac:(reg) _ _ _ _ (H6 xi (dcomp sigma tau) e' He'));
          [| | reg | reg]; (apply creflect_ext; [apply EA; assumption | apply dcomp_assoc]).
    + intros c c' Hc; apply H3 in Hc; destruct Hc as (Cc & Cc' & Hs & Hp & Hn).
      split; [apply creg_shift, Cc | split; [apply creg_shift, Cc' | split; [| split]]].
      * intros xi sigma; apply id_at_shift_comp; [| exact Cc | exact Cc' | exact (Hs xi (dcomp sigma tau))].
        exact (teq_cext _ _ _ _ _ _ _ (H1 xi (dcomp sigma tau)) ltac:(reg) ltac:(reg)).
      * intros d xi sigma cf Hd Hcf s r Hsat.
        assert (Hd' : exists d0, d = comp_shift tau d0 /\ (d0 = c \/ d0 = c') /\ creg d0)
          by (destruct Hd as [-> | ->]; eexists; (split; [reflexivity | split; [tauto | assumption]])).
        destruct Hd' as (d0 & -> & Hd0 & Cd0).
        pose proof (Hp d0 xi (dcomp sigma tau) cf Hd0 (cidp_shift_comp _ _ _ _ Cd0 Hcf) s r Hsat) as P.
        apply (proj1 (RS xi _ _ (seq_sym _ _ (dcomp_assoc s sigma tau)) _ _)).
        apply (teq_cext _ _ _ _ _ _ _ (H xi (dcomp s (dcomp sigma tau))) ltac:(reg) ltac:(reg) _ _ _ _ P); [| | reg | reg].
        -- apply comp_eq_papp, comp_eq_idpath, comp_eq_ren.
           eapply comp_eq_trans; [apply comp_eq_shift_seq; [exact Cd0 | apply seq_sym, dcomp_assoc] |].
           apply comp_eq_sym, comp_eq_shift_comp, Cd0.
        -- apply comp_eq_eval.
           ++ eapply ceenv_trans; [apply ES; [exact Gr | apply seq_sym, dcomp_assoc] | apply EA, Gr].
           ++ eapply seq_trans; [apply dcomp_seq; [apply seq_sym, dcomp_assoc | apply seq_refl] | apply dcomp_assoc].
      * intros d xi sigma tau1 m A1 a01 a11 rho1 delta1 e Hd Hm.
        assert (Hd' : exists d0, d = comp_shift tau d0 /\ (d0 = c \/ d0 = c') /\ creg d0)
          by (destruct Hd as [-> | ->]; eexists; (split; [reflexivity | split; [tauto | assumption]])).
        destruct Hd' as (d0 & -> & Hd0 & Cd0).
        destruct (Hn d0 xi (dcomp sigma tau) tau1 m A1 a01 a11 rho1 delta1 e Hd0 Hm) as (N0 & N1 & Nr).
        assert (S1 : seq (dcomp tau1 (dcomp sigma tau)) (dcomp (dcomp tau1 sigma) tau))
          by (apply seq_sym, dcomp_assoc).
        assert (ES1 : forall rho0, cereg rho0 ->
          ceenv (cenv_ren xi (cenv_shift (dcomp tau1 (dcomp sigma tau)) rho0))
                (cenv_ren xi (cenv_shift (dcomp tau1 sigma) (cenv_shift tau rho0)))).
        { intros rho0 G0; eapply ceenv_trans; [| apply EA, G0].
          apply ceenv_ren; intros k; apply comp_eq_shift_seq; [apply G0 | exact S1]. }
        assert (SD1 : forall delta0, seq (dcomp (dcomp tau1 (dcomp sigma tau)) delta0) (dcomp (dcomp tau1 sigma) (dcomp tau delta0)))
          by (intros delta0; eapply seq_trans; [apply dcomp_seq; [exact S1 | apply seq_refl] | apply dcomp_assoc]).
        assert (M1 : teq_ l U A (cenv_ren xi (cenv_shift (dcomp tau1 (dcomp sigma tau)) rho)) (dcomp (dcomp tau1 (dcomp sigma tau)) delta)
                    A' (cenv_ren xi (cenv_shift (dcomp (dcomp tau1 sigma) tau) rho')) (dcomp (dcomp (dcomp tau1 sigma) tau) delta')
                    (RA xi (dcomp (dcomp tau1 sigma) tau)))
          by (apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H xi (dcomp (dcomp tau1 sigma) tau))); [reg | reg | reg | reg
                | apply ceenv_ren; intros k; apply comp_eq_shift_seq; [apply Gr | apply seq_sym, S1]
                | apply dcomp_seq; [apply seq_sym, S1 | apply seq_refl] | apply ceenv_refl | apply seq_refl]).
        pose proof (teq_irr _ _ _ _ _ _ _ _ _ _ _ (H xi (dcomp tau1 (dcomp sigma tau))) M1 ltac:(reg) ltac:(reg)) as RS1.
        split; [| split].
        -- apply (proj1 (RS1 _ _)) in N0.
           apply (teq_cext _ _ _ _ _ _ _ (H xi (dcomp (dcomp tau1 sigma) tau)) ltac:(reg) ltac:(reg) _ _ _ _ N0);
             [apply comp_eq_refl | apply comp_eq_eval; [apply ES1; assumption | apply SD1] | reg | reg].
        -- apply (proj1 (RS1 _ _)) in N1.
           apply (teq_cext _ _ _ _ _ _ _ (H xi (dcomp (dcomp tau1 sigma) tau)) ltac:(reg) ltac:(reg) _ _ _ _ N1);
             [apply comp_eq_refl | apply comp_eq_eval; [apply ES1; assumption | apply SD1] | reg | reg].
        -- intros e' He'; pose proof (proj1 (RS1 _ _) (Nr e' He')) as Ne.
           apply (teq_cext _ _ _ _ _ _ _ (H xi (dcomp (dcomp tau1 sigma) tau)) ltac:(reg) ltac:(reg) _ _ _ _ Ne);
             [apply creflect_ext; [apply ES1; assumption | apply SD1] | apply comp_eq_refl | reg | reg].
  - (* Glue types off their cofibration *)
    assert (EP : forall sigma rho0, cereg rho0 ->
      ceenv (cenv_shift (dcomp sigma tau) rho0) (cenv_shift sigma (cenv_shift tau rho0)))
      by (intros; apply ceenv_sym, ceenv_shift_comp; assumption).
    (* The relations at [T] at [τ] and later stages agree. *)
    assert (IT : forall sigma, decide [] (csubst (dcomp sigma (dcomp tau delta)) a) = true ->
               releq (RT2 tau sigma) (RT (dcomp sigma tau))).
    { intros sigma Hd; pose proof Hd as Hd'; rewrite decide_assoc in Hd'.
      assert (DT : teq_ l U T (cenv_shift sigma (cenv_shift tau rho)) (dcomp sigma (dcomp tau delta))
                     T' (cenv_shift sigma (cenv_shift tau rho')) (dcomp sigma (dcomp tau delta')) (RT (dcomp sigma tau)))
        by (apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H4 _ Hd'));
            [reg | reg | reg | reg | apply EP, Gr | apply dcomp_assoc | apply EP, Gr' | apply dcomp_assoc]).
      exact (teq_irr _ _ _ _ _ _ _ _ _ _ _ (H6 _ _ Hd) DT ltac:(reg) ltac:(reg)). }
    destruct (decide [] (csubst (dcomp tau delta) a)) eqn:Ht.
    + (* On its cofibration at [τ]. *)
      assert (Ht' : decide [] (csubst (dcomp tau delta') a') = true) by (rewrite <- H1; exact Ht).
      exists (RT tau); split.
      * apply teq_glue_l; [exact Ht |].
        apply (teq_glue_r_any l U _ _ _ _ _ _ _ (H4 _ Ht) (cereg_mono _ (cereg_shift _ _ Gr))), Ht'.
      * intros c c' Hc; apply H13 in Hc; destruct Hc as (_ & _ & _ & Ht2); exact (Ht2 _ Ht).
    + assert (Hf' : decide [] (csubst (dcomp tau delta') a') = false) by (rewrite <- H1; exact Ht).
      destruct (IHD D Gr Gr' tau) as (RB0s & DB & MB).
      pose proof (teq_irr _ _ _ _ _ _ _ _ _ _ _ DB (H2 tau) ltac:(reg) ltac:(reg)) as IB.
      assert (DS : forall sigma s, decide [] (csubst (dcomp s (dcomp sigma (dcomp tau delta))) a) = true ->
                     decide [] (csubst (dcomp s (dcomp (dcomp sigma tau) delta)) a) = true)
        by (intros sigma s Hd; rewrite (decide_seq a _ _ (dcomp_seq _ _ _ _ (seq_refl s) (dcomp_assoc sigma tau delta)));
            exact Hd).
      exists (fun c c' => creg c /\ creg c' /\
        RB tau (cunglue a (cenv_shift tau rho) (dcomp tau delta) (ceval f (cenv_shift tau rho) (dcomp tau delta)) c)
          (cunglue a (cenv_shift tau rho) (dcomp tau delta) (ceval f (cenv_shift tau rho) (dcomp tau delta)) c') /\
        forall sigma, decide [] (csubst (dcomp sigma (dcomp tau delta)) a) = true ->
          RT2 tau sigma (comp_shift sigma c) (comp_shift sigma c')).
      split.
      * apply (teq_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ (RB tau) (fun sigma => RB (dcomp sigma tau))
                 (fun sigma => RT2 tau sigma) (fun sigma s => RT2 (dcomp sigma tau) s) _
                 (fun sigma => RE (dcomp sigma tau)));
          [exact Ht | exact Hf' | | exact (H2 tau) | | | | | | | | | apply releq_refl | |].
        -- intros sigma; rewrite !decide_assoc; apply H1.
        -- intros sigma; apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H2 (dcomp sigma tau)));
             [reg | reg | reg | reg | apply EP, Gr | apply dcomp_assoc | apply EP, Gr' | apply dcomp_assoc].
        -- intros sigma Hd; exact (H6 _ _ Hd).
        -- intros sigma s Hd; apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H6 _ _ (DS _ _ Hd)));
             [reg | reg | reg | reg | apply ceenv_shift, EP, Gr | apply dcomp_seq; [apply seq_refl | apply dcomp_assoc]
             | apply ceenv_shift, EP, Gr' | apply dcomp_seq; [apply seq_refl | apply dcomp_assoc]].
        -- intros sigma Hd x x' Hx; pose proof Hd as Hd'; rewrite decide_assoc in Hd'.
           destruct (teq_creg l U U_creg _ _ _ _ _ _ _ (H6 _ _ Hd) _ _ Hx) as [Cx Cx'].
           apply (teq_cext _ _ _ _ _ _ _ (H2 (dcomp sigma tau)) ltac:(reg) ltac:(reg) _ _ _ _
                    (H8 _ Hd' _ _ (proj1 (IT _ Hd _ _) Hx))); [| | reg | reg];
             (apply comp_eq_app; [apply comp_eq_fst, comp_eq_eval; [apply EP; assumption | apply dcomp_assoc]
                                 | apply comp_eq_refl]).
        -- intros c c' Cc Cc' X Y; exact (H11 tau c c' Ht Cc Cc' X Y).
        -- intros c c' Cc Cc' X Y; exact (H12 tau c c' Ht Cc Cc' X Y).
        -- intros sigma c c' Hd Cc Cc' X Y; pose proof Hd as Hd'; rewrite decide_assoc in Hd'.
           assert (X' : RB (dcomp sigma tau)
             (cunglue a (cenv_shift (dcomp sigma tau) rho) (dcomp (dcomp sigma tau) delta)
                (ceval f (cenv_shift (dcomp sigma tau) rho) (dcomp (dcomp sigma tau) delta)) c)
             (cunglue a (cenv_shift (dcomp sigma tau) rho) (dcomp (dcomp sigma tau) delta)
                (ceval f (cenv_shift (dcomp sigma tau) rho) (dcomp (dcomp sigma tau) delta)) c'))
             by (apply (teq_cext _ _ _ _ _ _ _ (H2 (dcomp sigma tau)) ltac:(reg) ltac:(reg) _ _ _ _ X); [| | reg | reg];
                 (apply comp_eq_sym, comp_eq_unglue_comp, Gr)).
           apply (teq_cext _ _ _ _ _ _ _ (H2 (dcomp sigma tau)) ltac:(reg) ltac:(reg) _ _ _ _
                    (H11 _ c c' Hd' Cc Cc' X' (fun s Hs => Y s (eq_trans (eq_sym (decide_seq a _ _
                       (dcomp_seq _ _ _ _ (seq_refl s) (dcomp_assoc sigma tau delta)))) Hs))));
             [apply comp_eq_unglue_comp, Gr | apply comp_eq_unglue_comp, Gr' | reg | reg].
        -- intros sigma c c' Hd Cc Cc' X Y; pose proof Hd as Hd'; rewrite decide_assoc in Hd'.
           assert (X' : RB (dcomp sigma tau)
             (cunglue a' (cenv_shift (dcomp sigma tau) rho') (dcomp (dcomp sigma tau) delta')
                (ceval f' (cenv_shift (dcomp sigma tau) rho') (dcomp (dcomp sigma tau) delta')) c)
             (cunglue a' (cenv_shift (dcomp sigma tau) rho') (dcomp (dcomp sigma tau) delta')
                (ceval f' (cenv_shift (dcomp sigma tau) rho') (dcomp (dcomp sigma tau) delta')) c'))
             by (apply (teq_cext _ _ _ _ _ _ _ (H2 (dcomp sigma tau)) ltac:(reg) ltac:(reg) _ _ _ _ X); [| | reg | reg];
                 (apply comp_eq_sym, comp_eq_unglue_comp, Gr')).
           apply (teq_cext _ _ _ _ _ _ _ (H2 (dcomp sigma tau)) ltac:(reg) ltac:(reg) _ _ _ _
                    (H12 _ c c' Hd' Cc Cc' X' (fun s Hs => Y s (eq_trans (eq_sym (decide_seq a _ _
                       (dcomp_seq _ _ _ _ (seq_refl s) (dcomp_assoc sigma tau delta)))) Hs))));
             [apply comp_eq_unglue_comp, Gr | apply comp_eq_unglue_comp, Gr' | reg | reg].
        -- intros sigma Hd; pose proof Hd as Hd'; rewrite decide_assoc in Hd'.
           apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H14 _ Hd'));
             [reg | reg | reg | reg | apply EP, Gr | apply dcomp_assoc | apply EP, Gr' | apply dcomp_assoc].
        -- intros sigma Hd; pose proof Hd as Hd'; rewrite decide_assoc in Hd'.
           apply (teq_cext _ _ _ _ _ _ _ (H14 _ Hd') ltac:(reg) ltac:(reg) _ _ _ _ (H16 _ Hd')); [| | reg | reg];
             (apply comp_eq_eval; [apply EP; assumption | apply dcomp_assoc]).
      * intros c c' Hc; apply H13 in Hc; destruct Hc as (Cc & Cc' & Hb & Ht2).
        split; [apply creg_shift, Cc | split; [apply creg_shift, Cc' | split]].
        -- apply (teq_cext _ _ _ _ _ _ _ (H2 tau) ltac:(reg) ltac:(reg) _ _ _ _ (proj1 (IB _ _) (MB _ _ Hb)));
             [apply comp_eq_unglue_shift; assumption | apply comp_eq_unglue_shift; assumption | reg | reg].
        -- intros sigma Hd; pose proof Hd as Hd'; rewrite decide_assoc in Hd'.
           destruct (teq_creg l U U_creg _ _ _ _ _ _ _ (H4 _ Hd') _ _ (Ht2 _ Hd')) as [Cs Cs'].
           apply (teq_cext _ _ _ _ _ _ _ (H6 _ _ Hd) ltac:(reg) ltac:(reg) _ _ _ _ (proj2 (IT _ Hd _ _) (Ht2 _ Hd')));
             [| | reg | reg]; (apply comp_eq_sym, comp_eq_shift_comp; assumption).
  - (* Glue types on their cofibration *)
    destruct (IHD D Gr Gr' tau) as (R' & D' & M); exists R'; split; [| exact M].
    apply teq_glue_l; [apply decide_dcomp, H | exact D'].
  - destruct (IHD D Gr Gr' tau) as (R' & D' & M); exists R'; split; [| exact M].
    apply (teq_glue_r_any l U _ _ _ _ _ _ _ D' (cereg_mono _ (cereg_shift _ _ Gr))), decide_dcomp, H0.
  - (* decodings *)
    pose proof (creg_eval t rho delta Gr) as Ct.
    destruct (proj1 H) as (A1 & d1 & Hc1).
    destruct (H1 _ _ Hc1 (H0 _ _ Hc1) ltac:(reg) Gr' tau) as (R1 & D1 & M1).
    destruct (proj2 H (dcomp dvar tau)) as [(A2 & d2 & Hc2) | (x & Hx)].
    2: { (* A neutral code at [τ]: the clause's last premise there. *)
      assert (N2 : teq_ l U (TEl t) (cenv_shift tau rho) (dcomp tau delta)
                     A1 (cenv_shift tau (ccode_env (ceval t rho delta) dvar)) (dcomp tau d1) (Rn (dcomp dvar tau))).
      { apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H4 _ _ _ _ Hc1 Hx)); [reg | reg | reg | reg
          | intros k; apply comp_eq_shift_seq; [apply Gr | apply dcomp_id_l]
          | apply dcomp_seq; [apply dcomp_id_l | apply seq_refl] | |
          apply dcomp_seq; [apply dcomp_id_l | apply seq_refl]].
        intros k; apply comp_eq_shift_seq; [apply (cereg_code _ _ Ct) | apply dcomp_id_l]. }
      assert (I2 : releq (Rn (dcomp dvar tau)) R1)
        by (eapply (teq_irrel_x l U U_creg U_per); [| | | exact N2 | exact D1]; apply cereg_mono; reg).
      exists (Rn (dcomp dvar tau)); split; [| intros c c' Hc; apply (proj2 (I2 _ _)), M1, Hc].
      exact (teq_trans l U U_creg U_per _ _ _ _ _ _ _ N2 ltac:(apply cereg_mono; reg) ltac:(apply cereg_mono; reg)
               _ _ _ _ D1 ltac:(apply cereg_mono; reg)). }
    assert (N2 : teq_ l U A2 (ccode_env (ceval t rho delta) (dcomp dvar tau)) d2
                   A1 (cenv_shift tau (ccode_env (ceval t rho delta) dvar)) (dcomp tau d1) (Rn (dcomp dvar tau))).
    { apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H2 _ _ _ _ _ Hc1 Hc2));
        [reg | reg | reg | reg | apply ceenv_refl | apply seq_refl | | apply dcomp_seq; [apply dcomp_id_l | apply seq_refl]].
      intros k; apply comp_eq_shift_seq; [apply (cereg_code _ _ Ct) | apply dcomp_id_l]. }
    assert (I2 : releq (Rn (dcomp dvar tau)) R1)
      by (eapply (teq_irrel_x l U U_creg U_per); [| | | exact N2 | exact D1]; apply cereg_mono; reg).
    pose proof (teq_trans l U U_creg U_per _ _ _ _ _ _ _ N2 ltac:(apply cereg_mono; reg) ltac:(apply cereg_mono; reg)
                  _ _ _ _ D1 ltac:(apply cereg_mono; reg)) as T2.
    exists (Rn (dcomp dvar tau)); split; [| intros c c' Hc; apply (proj2 (I2 _ _)), M1, Hc].
    apply (teq_el_l _ _ _ _ _ _ _ _ (fun sigma => Rn (dcomp sigma tau))).
    + destruct (ccode_stage_seq _ _ _ _ _ Ct (dcomp_id_l tau) Hc2) as (d3 & Hc3 & _).
      exact (ccodes_shift _ _ _ _ _ _ Gr H Hc3).
    + intros B e Hb; destruct (ccode_shift _ _ _ _ _ _ _ Gr Hb) as (e' & Hb' & Se).
      destruct (ccode_unique _ _ _ _ _ _ (creg_mono _ Ct) Hc2 Hb') as [<- S2].
      apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ T2); [reg | reg | reg | reg | apply ceenv_code_shift, Gr
        | eapply seq_trans; [exact S2 | apply seq_sym, Se] | apply ceenv_refl | apply seq_refl].
    + apply (teq_nat_shift _ _ _ _ _ _ _ Gr Hc1 H2).
      intros sigma B1 e1 B2 e2 s Hb1 Hb2.
      destruct (H3 _ _ _ _ _ Hb1 Hb2 (H2 _ _ _ _ _ Hb1 Hb2) ltac:(reg) ltac:(reg) s) as (Rx & DX & _).
      exists Rx; exact DX.
    + apply (teq_ne_shift _ _ _ _ _ _ _ Gr Hc1 H4).
      intros sigma B1 e1 B2 e2 s Hb1 Hb2.
      destruct (H3 _ _ _ _ _ Hb1 Hb2 (H2 _ _ _ _ _ Hb1 Hb2) ltac:(reg) ltac:(reg) s) as (Rx & DX & _).
      exists Rx; exact DX.
    + exact (cheads_eval_shift _ _ _ _ Gr H6).
  - pose proof (creg_eval t' rho' delta' Gr') as Ct.
    destruct (proj1 H0) as (A1 & d1 & Hc1).
    destruct (H2 _ _ Hc1 (H1 _ _ Hc1) Gr ltac:(reg) tau) as (R1 & D1 & M1).
    destruct (proj2 H0 (dcomp dvar tau)) as [(A2 & d2 & Hc2) | (x & Hx)].
    2: { (* A neutral code at [τ]: the clause's last premise there. *)
      assert (N2 : teq_ l U (TEl t') (cenv_shift tau rho') (dcomp tau delta')
                     A1 (cenv_shift tau (ccode_env (ceval t' rho' delta') dvar)) (dcomp tau d1) (Rn (dcomp dvar tau))).
      { apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H5 _ _ _ _ Hc1 Hx)); [reg | reg | reg | reg
          | intros k; apply comp_eq_shift_seq; [apply Gr' | apply dcomp_id_l]
          | apply dcomp_seq; [apply dcomp_id_l | apply seq_refl] | |
          apply dcomp_seq; [apply dcomp_id_l | apply seq_refl]].
        intros k; apply comp_eq_shift_seq; [apply (cereg_code _ _ Ct) | apply dcomp_id_l]. }
      pose proof (proj1 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ N2 ltac:(apply cereg_mono; reg)
                           ltac:(apply cereg_mono; reg))) as S2.
      exists R1; split; [| exact M1].
      exact (teq_trans l U U_creg U_per _ _ _ _ _ _ _ D1 ltac:(apply cereg_mono; reg) ltac:(apply cereg_mono; reg)
               _ _ _ _ S2 ltac:(apply cereg_mono; reg)). }
    assert (N2 : teq_ l U A2 (ccode_env (ceval t' rho' delta') (dcomp dvar tau)) d2
                   A1 (cenv_shift tau (ccode_env (ceval t' rho' delta') dvar)) (dcomp tau d1) (Rn (dcomp dvar tau))).
    { apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H3 _ _ _ _ _ Hc1 Hc2));
        [reg | reg | reg | reg | apply ceenv_refl | apply seq_refl | | apply dcomp_seq; [apply dcomp_id_l | apply seq_refl]].
      intros k; apply comp_eq_shift_seq; [apply (cereg_code _ _ Ct) | apply dcomp_id_l]. }
    pose proof (proj1 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ N2 ltac:(apply cereg_mono; reg)
                         ltac:(apply cereg_mono; reg))) as S2.
    pose proof (teq_trans l U U_creg U_per _ _ _ _ _ _ _ D1 ltac:(apply cereg_mono; reg) ltac:(apply cereg_mono; reg)
                  _ _ _ _ S2 ltac:(apply cereg_mono; reg)) as T2.
    exists R1; split; [| exact M1].
    apply (teq_el_r_any l U _ _ _ _ _ _ _ D1 (cereg_mono _ (cereg_shift _ _ Gr)) _ _ _ (fun sigma => Rn (dcomp sigma tau))).
    + destruct (ccode_stage_seq _ _ _ _ _ Ct (dcomp_id_l tau) Hc2) as (d3 & Hc3 & _).
      exact (ccodes_shift _ _ _ _ _ _ Gr' H0 Hc3).
    + intros B e Hb; destruct (ccode_shift _ _ _ _ _ _ _ Gr' Hb) as (e' & Hb' & Se).
      destruct (ccode_unique _ _ _ _ _ _ (creg_mono _ Ct) Hc2 Hb') as [<- S3].
      apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ T2); [reg | reg | reg | reg | apply ceenv_refl | apply seq_refl
        | apply ceenv_code_shift, Gr' | eapply seq_trans; [exact S3 | apply seq_sym, Se]].
    + apply (teq_nat_shift _ _ _ _ _ _ _ Gr' Hc1 H3).
      intros sigma B1 e1 B2 e2 s Hb1 Hb2.
      destruct (H4 _ _ _ _ _ Hb1 Hb2 (H3 _ _ _ _ _ Hb1 Hb2) ltac:(reg) ltac:(reg) s) as (Rx & DX & _).
      exists Rx; exact DX.
    + apply (teq_ne_shift _ _ _ _ _ _ _ Gr' Hc1 H5).
      intros sigma B1 e1 B2 e2 s Hb1 Hb2.
      destruct (H4 _ _ _ _ _ Hb1 Hb2 (H3 _ _ _ _ _ Hb1 Hb2) ltac:(reg) ltac:(reg) s) as (Rx & DX & _).
      exists Rx; exact DX.
    + exact (cheads_eval_shift _ _ _ _ Gr' H7).
  - (* neutral codes *)
    pose proof (creg_eval t rho delta Gr) as Ct; pose proof (creg_eval t' rho' delta' Gr') as Ct'.
    pose proof (creg_eval t _ _ (cereg_shift tau _ Gr) : creg (ceval t (cenv_shift tau rho) (dcomp tau delta))) as Cs.
    pose proof (creg_eval t' _ _ (cereg_shift tau _ Gr') : creg (ceval t' (cenv_shift tau rho') (dcomp tau delta')))
      as Cs'.
    destruct (ne_nat_shift _ _ _ tau _ Gr H4 H5 H10) as (P1 & N1 & Q1).
    destruct (ne_nat_shift _ _ _ tau _ Gr' H7 H8 H12) as (P1' & N1' & Q1').
    destruct (H0 (dcomp dvar tau)) as [(e & e' & He & He' & E) | (A2 & d2 & A2' & d2' & Hc2 & Hc2')].
    + (* Neutral at [τ]: neutral codes. *)
      exists (fun c c' => creg c /\ creg c' /\ forall sigma,
        ((exists e, ccne (ceval t (cenv_shift tau rho) (dcomp tau delta)) sigma e) ->
           exists x, cnf c sigma x /\ cnf c' sigma x) /\
        ((exists A1 d1, ccode (ceval t (cenv_shift tau rho) (dcomp tau delta)) sigma A1 d1) ->
           Rs (dcomp sigma tau) (comp_shift sigma c) (comp_shift sigma c'))).
      split.
      * apply (teq_ne _ _ _ _ _ _ _ _ (fun sigma => Rs (dcomp sigma tau)) _ (fun sigma s => Rq (dcomp sigma tau) s)
                 (fun sigma s => Rq' (dcomp sigma tau) s));
          [| | | apply releq_refl | exact P1 | exact N1 | exact P1' | exact N1' | exact Q1 | exact Q1'
           | apply cheads_eval_shift; [exact Gr | assumption] | apply cheads_eval_shift; [exact Gr' | assumption]].
        -- exists e, e'; split; [apply (proj2 (ccne_shift _ _ _ _ _ _ Gr)), He |].
           split; [apply (proj2 (ccne_shift _ _ _ _ _ _ Gr')), He' | exact E].
        -- intros sigma; destruct (H0 (dcomp sigma tau)) as [(f & f' & Hf & Hf' & Ef) | (B1 & b1 & B1' & b1' & Hb & Hb')].
           ++ left; exists f, f'; split; [apply (proj2 (ccne_shift _ _ _ _ _ _ Gr)), Hf |].
              split; [apply (proj2 (ccne_shift _ _ _ _ _ _ Gr')), Hf' | exact Ef].
           ++ right; destruct (ccode_shift_r _ _ _ _ _ _ _ Gr Hb) as (b2 & Hb2 & _),
                (ccode_shift_r _ _ _ _ _ _ _ Gr' Hb') as (b2' & Hb2' & _).
              exists B1, b2, B1', b2'; split; assumption.
        -- intros sigma B1 b1 B1' b1' Hb Hb'.
           destruct (ccode_shift _ _ _ _ _ _ _ Gr Hb) as (b2 & Hb2 & S2),
             (ccode_shift _ _ _ _ _ _ _ Gr' Hb') as (b2' & Hb2' & S2').
           apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (H1 _ _ _ _ _ Hb2 Hb2')); [reg | reg | reg | reg
             | apply ceenv_code_shift, Gr | apply seq_sym, S2 | apply ceenv_code_shift, Gr' | apply seq_sym, S2'].
      * intros c c' Hc; apply H3 in Hc; destruct Hc as (Cc & Cc' & Hs).
        split; [apply creg_shift, Cc | split; [apply creg_shift, Cc' |]].
        intros sigma; destruct (Hs (dcomp sigma tau)) as [Hn Hcd]; split.
        -- intros (f & Hf); exact (Hn (ex_intro _ f (proj1 (ccne_shift _ _ _ _ _ _ Gr) Hf))).
        -- intros (B & b & Hb); destruct (ccode_shift _ _ _ _ _ _ _ Gr Hb) as (b2 & Hb2 & _).
           destruct (H0 (dcomp sigma tau)) as [(f & f' & Hf & _ & _) | (B1 & b1 & B1' & b1' & Hb1 & Hb1')];
             [destruct (ccne_ccode _ _ _ _ _ (creg_mono _ Ct) Hf Hb2) |].
           apply (teq_cext _ _ _ _ _ _ _ (H1 _ _ _ _ _ Hb1 Hb1') ltac:(reg) ltac:(reg) _ _ _ _
                    (Hcd (ex_intro _ _ (ex_intro _ _ Hb2)))); [| | reg | reg];
             (apply comp_eq_sym, comp_eq_shift_comp; assumption).
    + (* Codes at [τ]: the decodings. *)
      destruct (ccode_shift_r _ _ _ _ _ _ _ Gr Hc2) as (e2 & Hd & S2).
      destruct (ccode_shift_r _ _ _ _ _ _ _ Gr' Hc2') as (e2' & Hd' & S2').
      destruct (el_of_ne _ _ _ _ Cs Hd P1 N1) as (X & NX).
      destruct (el_of_ne _ _ _ _ Cs' Hd' P1' N1') as (X' & NX').
      pose proof (H1 _ _ _ _ _ Hc2 Hc2') as K.
      exists (Rs (dcomp dvar tau)); split.
      * apply (teq_el_l _ _ _ _ _ _ _ _ (fun sigma => Rq (dcomp dvar tau) sigma)); [exact X | | exact NX | | apply cheads_eval_shift; [exact Gr | assumption]];
          [| exact (el_ne_of_ne _ _ _ (fun sigma s => Rq (dcomp sigma tau) s) (cereg_shift _ _ Gr) Q1)].
        intros B b Hb; destruct (ccode_unique _ _ _ _ _ _ (creg_mono _ Cs) Hd Hb) as [<- Sb].
        assert (K2 : teq_ l U A2 (ccode_env (ceval t (cenv_shift tau rho) (dcomp tau delta)) dvar) b
                       A2' (ccode_env (ceval t' (cenv_shift tau rho') (dcomp tau delta')) dvar) e2'
                       (Rs (dcomp dvar tau)))
          by (apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ K); [reg | reg | reg | reg | apply ceenv_code_shift, Gr
                | eapply seq_trans; [exact S2 | exact Sb] | apply ceenv_code_shift, Gr' | exact S2']).
        apply (teq_el_r_any l U _ _ _ _ _ _ _ K2 (cereg_mono _ (cereg_code _ _ Cs)) _ _ _
                 (fun sigma => Rq' (dcomp dvar tau) sigma) _ X'); [| exact NX' | | apply cheads_eval_shift; [exact Gr' | assumption]];
          [| exact (el_ne_of_ne _ _ _ (fun sigma s => Rq' (dcomp sigma tau) s) (cereg_shift _ _ Gr') Q1')].
        intros B' b' Hb'; destruct (ccode_unique _ _ _ _ _ _ (creg_mono _ Cs') Hd' Hb') as [<- Sb'].
        apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ K2);
          [reg | reg | reg | reg | apply ceenv_refl | apply seq_refl | apply ceenv_refl | exact Sb'].
      * intros c c' Hc; apply H3 in Hc; destruct Hc as (Cc & Cc' & Hs).
        destruct (Hs (dcomp dvar tau)) as [_ Hcd].
        apply (teq_cext _ _ _ _ _ _ _ K ltac:(reg) ltac:(reg) _ _ _ _ (Hcd (ex_intro _ _ (ex_intro _ _ Hc2))));
          [| | reg | reg]; (apply comp_eq_shift_seq; [assumption | apply dcomp_id_l]).
Qed.

End Shift.
