(** The hypotheses of the Kan predicate of C4's completeness model at a
    universe, as one bundle stable under renamings and stages (C4's
    Norm, part (n3d8g7c4b3b1), docs/plans/c4-norm.md): the directions
    and cofibrations of two compositions in [TU j] agree, their bases
    and tubes are related at the universe and the tube meets the base,
    as [ckan_at] asks, and the predicate holds at the lines of the
    tube's decodings, at every renaming and stage ([cuhyps]). The
    relation at a universe is stable under renamings
    ([cper_univ_ren]), so the bundle moves to every renaming of every
    later stage ([cuhyps_move]), and gives NbeKanUFun.v's clause of
    [teq_glue] at [com_u]'s equivalence there ([cuhyps_fun]), as
    NbeGlueCodes.v's [urel_cglue] asks the Glue types equal at every
    renaming and stage. It also holds at environments equal to its own
    ([cuhyps_eenv]), so at every later stage ([cuhyps_shift]).

    Source: Written here, with the moves of NbeNeApp.v's
    [ceenv_ren_shift] and NbeSubst.v's [comp_eq_eval_kripke].

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.StageDecisions, CartesianUniverses.NbeRegular,
    CartesianUniverses.NbeNeApp, CartesianUniverses.NbeShiftLaws,
    CartesianUniverses.NbeRenLaws, CartesianUniverses.NbePerRen,
    CartesianUniverses.NbeSubst, CartesianUniverses.NbeSubstWk,
    CartesianUniverses.NbeCperStat, CartesianUniverses.NbeSemEl,
    CartesianUniverses.NbeKanExt, CartesianUniverses.ComU, CartesianUniverses.NbeKanUFun, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import StageDecisions.
From Loquat.CartesianUniverses Require Import NbeRegular NbeNeApp NbeShiftLaws NbeRenLaws NbePerRen NbeSubst
  NbeSubstWk NbeCperStat NbeSemEl NbeKanExt ComU.
From Loquat.CartesianUniverses Require Export NbeKanUFun.
Import ListNotations.

(** * Renamings at a universe *)

(** The relation at a universe is stable under renamings. *)
Lemma cper_univ_ren j rho0 d0 rho1 d1 c c' xi : cereg rho0 -> cereg rho1 ->
  cper (TU j) rho0 d0 c c' -> cper (TU j) rho1 d1 (cren xi c) (cren xi c').
Proof.
  intros G0 G1 H.
  assert (D : forall E D0, teq (S j) (TU j) E D0 (TU j) E D0 (uels (S j) j))
    by (intros; apply teq_univ; [lia | apply releq_refl]).
  apply (cper_univ_move _ (cenv_ren xi rho0) d0).
  apply (proj2 (cper_iff _ _ _ _ _ _ _ _ _ _ (cereg_ren xi _ G0) (cereg_ren xi _ G0) (D _ _))).
  apply (teq_ren_lvl _ _ _ _ _ _ _ _ (D rho0 d0) G0 G0 xi _ _ _ _ (D _ _) (cereg_ren xi _ G0)).
  exact (proj1 (cper_iff _ _ _ _ _ _ _ _ _ _ G0 G0 (D rho0 d0)) H).
Qed.

(** An evaluation renamed at a later stage is the evaluation at the
    shift of the renamed closure. *)
Lemma comp_eq_moved u xi s sigma rho D D' : cereg rho -> seq D D' ->
  comp_eq (cren xi (ceval u (cenv_shift (dcomp s sigma) rho) D))
    (ceval u (cenv_shift s (cenv_ren xi (cenv_shift sigma rho))) D').
Proof.
  intros G Q; refine (comp_eq_trans _ _ _ (comp_eq_ren_eval _ _ _ _) _).
  exact (comp_eq_eval _ _ _ _ _ (ceenv_ren_shift xi s sigma rho G) Q).
Qed.

(** * The bundle *)

(** [cuhyps]: the hypotheses of [ckan_at] at [TU j] for the
    compositions from [r] to [r'] under [a] of [t] on [b] and from [r1]
    to [r1'] under [a'] of [t'] on [b'], and the predicate at the lines
    of the tube's decodings at every renaming and later stage. *)
Definition cuhyps (j : nat) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm) (rho rho' : cenv)
  (delta : stage) : Prop :=
  dsubst delta r = dsubst delta r1 /\ dsubst delta r' = dsubst delta r1' /\
  (forall sigma, Semantics.sat (dcomp sigma delta) a <-> Semantics.sat (dcomp sigma delta) a') /\
  cper (TU j) rho (dscons (dsubst delta r) delta) (ceval b rho delta) (ceval b' rho' delta) /\
  (forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     cper (TU j) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)) /\
  (forall sigma, Semantics.sat (dcomp sigma delta) a ->
     cper (TU j) (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
       (ctube t rho delta sigma (dsubst (dcomp sigma delta) r)) (comp_shift sigma (ceval b rho delta))) /\
  (forall xi sigma x x', creg x -> creg x' -> Semantics.sat (dcomp sigma delta) a ->
     ckan_at j (TEl (tm_ren S t)) (TEl (tm_ren S t')) (ccons x (cenv_ren xi (cenv_shift sigma rho)))
       (ccons x' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta)).

Section Move.

Variables (j : nat) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho').

(** The bundle moves to every renaming of every later stage. *)
Theorem cuhyps_move xi sigma : cuhyps j r r1 r' r1' a a' t t' b b' rho rho' delta ->
  cuhyps j r r1 r' r1' a a' t t' b b' (cenv_ren xi (cenv_shift sigma rho))
    (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta).
Proof.
  intros (Er & Er' & Ea & Hb & Ht & Htb & K).
  set (E := cenv_ren xi (cenv_shift sigma rho)); set (E' := cenv_ren xi (cenv_shift sigma rho')).
  set (D := dcomp sigma delta).
  assert (GE : cereg E) by exact (cereg_ren _ _ (cereg_shift _ _ G)).
  assert (GE' : cereg E') by exact (cereg_ren _ _ (cereg_shift _ _ G')).
  assert (Ers : forall q q1, dsubst delta q = dsubst delta q1 -> dsubst D q = dsubst D q1)
    by (intros q q1 Eq; unfold D; rewrite !dsubst_dcomp, Eq; reflexivity).
  assert (Sa : forall s, Semantics.sat (dcomp s D) a -> Semantics.sat (dcomp (dcomp s sigma) delta) a)
    by (intros s Hs; exact (proj1 (sat_later_iff s sigma delta a) Hs)).
  assert (QA : forall s x, seq (dscons x (dcomp (dcomp s sigma) delta)) (dscons x (dcomp s D)))
    by (intros s x; exact (dscons_seq _ _ _ (dcomp_assoc s sigma delta))).
  split; [exact (Ers _ _ Er) | split; [exact (Ers _ _ Er') | split; [| split; [| split; [| split]]]]].
  - intros s; unfold D; rewrite (sat_later_iff s sigma delta a), (sat_later_iff s sigma delta a'); apply Ea.
  - pose proof (cper_univ_ren _ _ _ E (dscons (dsubst D r) D) _ _ xi (cereg_shift _ _ G) GE
      (cper_shift _ _ _ _ _ sigma G Hb)) as H.
    exact (cper_r_eq _ _ _ _ _ _ GE (creg_eval _ _ _ GE') (comp_eq_eval_kripke b' xi sigma rho' delta G')
             (cper_l_eq _ _ _ _ _ _ GE (creg_eval _ _ _ GE) (comp_eq_eval_kripke b xi sigma rho delta G) H)).
  - intros s x Hs; pose proof (cereg_shift s _ GE) as GsE.
    pose proof (cper_univ_ren _ _ _ (cenv_shift s E) (dscons x (dcomp s D)) _ _ xi (cereg_shift _ _ G) GsE
      (Ht (dcomp s sigma) x (Sa s Hs))) as H.
    exact (cper_r_eq _ _ _ _ _ _ GsE (creg_eval _ _ _ (cereg_shift _ _ GE')) (comp_eq_moved _ _ _ _ _ _ _ G' (QA s x))
             (cper_l_eq _ _ _ _ _ _ GsE (creg_eval _ _ _ GsE) (comp_eq_moved _ _ _ _ _ _ _ G (QA s x)) H)).
  - intros s Hs; pose proof (cereg_shift s _ GE) as GsE.
    assert (Q : seq (dscons (dsubst (dcomp (dcomp s sigma) delta) r) (dcomp (dcomp s sigma) delta))
                  (dscons (dsubst (dcomp s D) r) (dcomp s D))).
    { rewrite (dsubst_seq _ _ r (dcomp_assoc s sigma delta)); exact (QA s _). }
    pose proof (cper_univ_ren _ _ _ (cenv_shift s E) (dscons (dsubst (dcomp s D) r) (dcomp s D)) _ _ xi
      (cereg_shift _ _ G) GsE (Htb (dcomp s sigma) (Sa s Hs))) as H.
    refine (cper_r_eq _ _ _ _ _ _ GsE (creg_shift _ _ (creg_eval _ _ _ GE)) _
              (cper_l_eq _ _ _ _ _ _ GsE (creg_eval _ _ _ GsE) (comp_eq_moved _ _ _ _ _ _ _ G Q) H)).
    refine (comp_eq_trans _ _ _ (comp_eq_ren xi _ _ (comp_eq_shift_eval _ b rho delta G)) _).
    refine (comp_eq_trans _ _ _ (comp_eq_moved _ _ _ _ _ _ _ G (dcomp_assoc s sigma delta)) _).
    exact (comp_eq_sym _ _ (comp_eq_shift_eval s b E D GE)).
  - intros xi1 s x x' Rx Rx' Hs.
    assert (Q : forall rho0, cereg rho0 -> forall y, ceenv (ccons y (cenv_ren (fun n => xi1 (xi n)) (cenv_shift (dcomp s sigma) rho0)))
                  (ccons y (cenv_ren xi1 (cenv_shift s (cenv_ren xi (cenv_shift sigma rho0)))))).
    { intros rho0 G0 y; apply ceenv_ccons; [apply comp_eq_refl |].
      refine (ceenv_trans _ _ _ (ceenv_sym _ _ (ceenv_ren_comp xi1 xi _)) _).
      exact (ceenv_ren xi1 _ _ (ceenv_ren_shift xi s sigma rho0 G0)). }
    assert (GK : forall rho0 xi0 s0 y, cereg rho0 -> creg y -> cereg (ccons y (cenv_ren xi0 (cenv_shift s0 rho0))))
      by (intros rho0 xi0 s0 y G0 Ry; exact (cereg_ccons _ _ Ry (cereg_ren _ _ (cereg_shift _ _ G0)))).
    refine (ckan_at_ext _ _ _ _ _ _ _ _ _ (GK _ _ _ _ G Rx) (GK _ _ _ _ G' Rx') (GK _ _ _ _ GE Rx) (GK _ _ _ _ GE' Rx')
              (Q _ G x) (Q _ G' x') (dcomp_assoc s sigma delta) _).
    exact (K _ _ _ _ Rx Rx' (Sa s Hs)).
Qed.

(** The bundle gives the clause of [teq_glue] at [com_u]'s
    equivalence. *)
Corollary cuhyps_fun x x' : cuhyps j r r1 r' r1' a a' t t' b b' rho rho' delta ->
  Semantics.sat delta (cor a (ceq r r')) ->
  cper (TEl (tsplit a (tm_dsubst1 r' t) (ceq r r') b)) rho delta x x' ->
  cper (TEl b) rho delta
    (capp (cfst (ceval (tsplit a (pair (coe_fun t r' r) (coe_is_equiv t r r')) (ceq r r') (id_equiv (TEl b)))
                   rho delta)) x)
    (capp (cfst (ceval (tsplit a' (pair (coe_fun t' r1' r1) (coe_is_equiv t' r1 r1')) (ceq r1 r1')
                          (id_equiv (TEl b'))) rho' delta)) x').
Proof.
  intros (Er & Er' & Ea & Hb & Ht & Htb & K).
  apply (cper_com_u_fun j r r1 r' r1' a a' t t' b b' rho rho' delta G G' Er Er' Ea Hb Ht Htb).
  intros sigma y y' Ry Ry' Hs.
  assert (GK : forall rho0 y0, cereg rho0 -> creg y0 -> cereg (ccons y0 (cenv_shift sigma rho0)))
    by (intros rho0 y0 G0 R0; exact (cereg_ccons _ _ R0 (cereg_shift _ _ G0))).
  assert (GK1 : forall rho0 y0, cereg rho0 -> creg y0 ->
                  cereg (ccons y0 (cenv_ren (fun n => n) (cenv_shift sigma rho0))))
    by (intros rho0 y0 G0 R0; exact (cereg_ccons _ _ R0 (cereg_ren _ _ (cereg_shift _ _ G0)))).
  refine (ckan_at_ext _ _ _ _ _ _ _ _ _ (GK1 _ _ G Ry) (GK1 _ _ G' Ry') (GK _ _ G Ry) (GK _ _ G' Ry')
            (ceenv_ccons _ _ _ _ (comp_eq_refl _) (ceenv_ren_id _))
            (ceenv_ccons _ _ _ _ (comp_eq_refl _) (ceenv_ren_id _)) (seq_refl _) _).
  exact (K _ _ _ _ Ry Ry' Hs).
Qed.

End Move.

(** So it gives the clause at every renaming of every later stage. *)
Corollary cuhyps_fun_at j r r1 r' r1' a a' t t' b b' rho rho' delta xi sigma x x' :
  cereg rho -> cereg rho' -> cuhyps j r r1 r' r1' a a' t t' b b' rho rho' delta ->
  let E := cenv_ren xi (cenv_shift sigma rho) in
  let E' := cenv_ren xi (cenv_shift sigma rho') in
  Semantics.sat (dcomp sigma delta) (cor a (ceq r r')) ->
  cper (TEl (tsplit a (tm_dsubst1 r' t) (ceq r r') b)) E (dcomp sigma delta) x x' ->
  cper (TEl b) E (dcomp sigma delta)
    (capp (cfst (ceval (tsplit a (pair (coe_fun t r' r) (coe_is_equiv t r r')) (ceq r r') (id_equiv (TEl b)))
                   E (dcomp sigma delta))) x)
    (capp (cfst (ceval (tsplit a' (pair (coe_fun t' r1' r1) (coe_is_equiv t' r1 r1')) (ceq r1 r1')
                          (id_equiv (TEl b'))) E' (dcomp sigma delta))) x').
Proof.
  intros G G' H E E'.
  exact (cuhyps_fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ G))
           (cereg_ren _ _ (cereg_shift _ _ G')) x x' (cuhyps_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' xi sigma H)).
Qed.

(** * Equal environments *)

(** The bundle holds at environments equal to its own. *)
Lemma cuhyps_eenv j r r1 r' r1' a a' t t' b b' rho rho' rho2 rho2' delta :
  cereg rho -> cereg rho' -> cereg rho2 -> cereg rho2' -> ceenv rho rho2 -> ceenv rho' rho2' ->
  cuhyps j r r1 r' r1' a a' t t' b b' rho rho' delta -> cuhyps j r r1 r' r1' a a' t t' b b' rho2 rho2' delta.
Proof.
  intros G G' G2 G2' E E' (Er & Er' & Ea & Hb & Ht & Htb & K).
  assert (Es : forall sigma, ceenv (cenv_shift sigma rho) (cenv_shift sigma rho2)) by (intros; apply ceenv_shift, E).
  assert (Es' : forall sigma, ceenv (cenv_shift sigma rho') (cenv_shift sigma rho2')) by (intros; apply ceenv_shift, E').
  split; [exact Er | split; [exact Er' | split; [exact Ea | split; [| split; [| split]]]]].
  - apply (cper_univ_move _ _ _ rho2 (dscons (dsubst delta r) delta)) in Hb.
    exact (cper_r_eq _ _ _ _ _ _ G2 (creg_eval _ _ _ G2') (comp_eq_eval _ _ _ _ _ E' (seq_refl _))
             (cper_l_eq _ _ _ _ _ _ G2 (creg_eval _ _ _ G2) (comp_eq_eval _ _ _ _ _ E (seq_refl _)) Hb)).
  - intros sigma x Hs; pose proof (cereg_shift sigma _ G2) as Gs.
    pose proof (cper_univ_move _ _ _ (cenv_shift sigma rho2) (dscons x (dcomp sigma delta)) _ _ (Ht sigma x Hs)) as T.
    unfold ctube in T |- *.
    exact (cper_r_eq _ _ _ _ _ _ Gs (creg_eval _ _ _ (cereg_shift _ _ G2')) (comp_eq_eval _ _ _ _ _ (Es' sigma) (seq_refl _))
             (cper_l_eq _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs) (comp_eq_eval _ _ _ _ _ (Es sigma) (seq_refl _)) T)).
  - intros sigma Hs; pose proof (cereg_shift sigma _ G2) as Gs.
    pose proof (cper_univ_move _ _ _ (cenv_shift sigma rho2) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
                  _ _ (Htb sigma Hs)) as T.
    unfold ctube in T |- *.
    refine (cper_r_eq _ _ _ _ _ _ Gs (creg_shift _ _ (creg_eval _ _ _ G2)) _
             (cper_l_eq _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs) (comp_eq_eval _ _ _ _ _ (Es sigma) (seq_refl _)) T)).
    refine (comp_eq_trans _ _ _ (comp_eq_shift_eval _ b rho delta G) _).
    refine (comp_eq_trans _ _ _ (comp_eq_eval _ _ _ _ _ (Es sigma) (seq_refl _)) _).
    exact (comp_eq_sym _ _ (comp_eq_shift_eval _ b rho2 delta G2)).
  - intros xi sigma x x' Rx Rx' Hs.
    assert (GK : forall rho0 y, cereg rho0 -> creg y -> cereg (ccons y (cenv_ren xi (cenv_shift sigma rho0))))
      by (intros rho0 y G0 Ry; exact (cereg_ccons _ _ Ry (cereg_ren _ _ (cereg_shift _ _ G0)))).
    refine (ckan_at_ext _ _ _ _ _ _ _ _ _ (GK _ _ G Rx) (GK _ _ G' Rx') (GK _ _ G2 Rx) (GK _ _ G2' Rx')
              (ceenv_ccons _ _ _ _ (comp_eq_refl _) (ceenv_ren _ _ _ (Es sigma)))
              (ceenv_ccons _ _ _ _ (comp_eq_refl _) (ceenv_ren _ _ _ (Es' sigma))) (seq_refl _) _).
    exact (K _ _ _ _ Rx Rx' Hs).
Qed.

(** So it holds at every later stage. *)
Corollary cuhyps_shift j r r1 r' r1' a a' t t' b b' rho rho' delta sigma : cereg rho -> cereg rho' ->
  cuhyps j r r1 r' r1' a a' t t' b b' rho rho' delta ->
  cuhyps j r r1 r' r1' a a' t t' b b' (cenv_shift sigma rho) (cenv_shift sigma rho') (dcomp sigma delta).
Proof.
  intros G G' H.
  pose proof (cuhyps_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' (fun n => n) sigma H) as H1.
  exact (cuhyps_eenv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ G)) (cereg_ren _ _ (cereg_shift _ _ G'))
           (cereg_shift _ _ G) (cereg_shift _ _ G') (ceenv_ren_id _) (ceenv_ren_id _) H1).
Qed.
