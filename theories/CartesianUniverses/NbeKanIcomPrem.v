(** The premises of composition at two Glue lines in C4's completeness
    model (C4's Norm, part (n3d8g5d1), docs/plans/c4-norm.md): the
    premises of [ckan_at] at one right side hold at every later stage,
    as do those at two Glue lines with the lines of [B] equal, the
    cofibrations agreeing and the equivalences related where they
    hold. The moves the incoherent composition needs between a line
    and its stages are in NbeLineInstance.v.

    Source: Written here, following C3's NbeKanIcomPrem.v
    (CartesianCircle), with C4's relations, which move along
    equivalent environments by NbeSemDsubst.v's [cper_eenv] and
    [cteq_eenv], and whose lines are equal at a level, the one at
    which [ckan_at] composes. C3's file follows C2's NbeKanIcomPrem.v
    (CartesianGlue) and C2's OpenWeakGlue.v ([ocomp_icom_glue]), for
    the definitions of Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.11 ([icom], p. 449).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanGlueUng,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeShiftLaws,
    CartesianUniverses.NbeCperStat, CartesianUniverses.Equivalences,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws StageDecisions.
From Loquat.CartesianUniverses Require Export NbeKanGlueUng.
From Loquat.CartesianUniverses Require Import NbeSemDsubst NbeShiftLaws NbeCperStat Equivalences.
Import ListNotations.

(** * The premises of composition at every later stage *)

(** The premises of [ckan_at A A'] at one right side. *)
Definition ckan_prem (l : nat) (A A' : ty) (rho rho' : cenv) (delta : stage) (r r1 r' r1' : dim)
  (a a' : cof) (t t' b b' : tm) : Prop :=
  dsubst delta r = dsubst delta r1 /\ dsubst delta r' = dsubst delta r1' /\
  (forall sigma, Semantics.sat (dcomp sigma delta) a <-> Semantics.sat (dcomp sigma delta) a') /\
  (forall sigma x, cteq l A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     A' (cenv_shift sigma rho') (dscons x (dcomp sigma delta))) /\
  cper A rho (dscons (dsubst delta r) delta) (ceval b rho delta) (ceval b' rho' delta) /\
  (forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     cper A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)) /\
  (forall sigma, Semantics.sat (dcomp sigma delta) a ->
     cper A (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
       (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))).

(** A tube at a stage after a later one is the tube at the composite. *)
Lemma comp_eq_ctube_later t rho delta sigma s x : cereg rho ->
  comp_eq (ctube t rho delta (dcomp sigma s) x) (ctube t (cenv_shift s rho) (dcomp s delta) sigma x).
Proof.
  intros G; unfold ctube; apply comp_eq_eval;
    [apply ceenv_sym, ceenv_shift_comp, G | apply seq_later_cons].
Qed.

(** The premises hold at every later stage where they hold. *)
Lemma ckan_prem_shift l A A' rho rho' delta r r1 r' r1' a a' t t' b b' s :
  cereg rho -> cereg rho' ->
  ckan_prem l A A' rho rho' delta r r1 r' r1' a a' t t' b b' ->
  ckan_prem l A A' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta) r r1 r' r1' a a' t t' b b'.
Proof.
  intros G G' (Er & Er' & Ea & HA & Hb & Ht & Htb).
  assert (GS : forall E sigma, cereg E -> cereg (cenv_shift sigma (cenv_shift s E)))
    by (intros; do 2 apply cereg_shift; assumption).
  split; [rewrite !dsubst_dcomp, Er; reflexivity |].
  split; [rewrite !dsubst_dcomp, Er'; reflexivity |].
  split; [intros sigma; rewrite !sat_later_iff; apply Ea |].
  split.
  { intros sigma x.
    exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') (GS _ _ G)
      (GS _ _ G') (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) (seq_later_cons _ _ _ _)
      (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G')) (seq_later_cons _ _ _ _) (HA (dcomp sigma s) x)). }
  split.
  { pose proof (cper_shift _ _ _ _ _ s G Hb) as P.
    apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G) (ceenv_refl _)
      (seq_shift_cons _ _ _)) in P.
    apply (cper_l_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_eval _ _ _ (cereg_shift _ _ G))
      (comp_eq_shift_eval _ _ _ _ G)) in P.
    exact (cper_r_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_eval _ _ _ (cereg_shift _ _ G'))
      (comp_eq_shift_eval _ _ _ _ G') P). }
  split.
  { intros sigma x Hs; apply sat_later_iff in Hs; pose proof (Ht (dcomp sigma s) x Hs) as P.
    apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G) (GS _ _ G)
      (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) (seq_later_cons _ _ _ _)) in P.
    exact (cper_ext _ _ _ _ _ _ _ (GS _ _ G) (comp_eq_ctube_later _ _ _ _ _ _ G)
      (comp_eq_ctube_later _ _ _ _ _ _ G') (creg_eval _ _ _ (GS _ _ G)) (creg_eval _ _ _ (GS _ _ G'))
      P). }
  intros sigma Hs; apply sat_later_iff in Hs.
  pose proof (Htb (dcomp sigma s) Hs) as P.
  rewrite (dsubst_seq _ _ r (dcomp_assoc sigma s delta)) in P.
  apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G) (GS _ _ G)
    (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) (seq_later_cons _ _ _ _)) in P.
  refine (cper_ext _ _ _ _ _ _ _ (GS _ _ G) (comp_eq_ctube_later _ _ _ _ _ _ G) _
    (creg_eval _ _ _ (GS _ _ G)) (creg_shift _ _ (creg_eval _ _ _ (cereg_shift _ _ G))) P).
  eapply comp_eq_trans; [apply comp_eq_shift_eval, G |].
  eapply comp_eq_trans; [apply comp_eq_eval2, G |].
  apply comp_eq_sym, comp_eq_shift_eval, cereg_shift, G.
Qed.

(** * The premises at two Glue lines *)

(** The premises of composition at two Glue lines, with the lines of
    [B] equal, the cofibrations agreeing and the equivalences related
    where they hold, at every point of the line. *)
Definition ic_hyps (l : nat) (a : cof) (T : ty) (f : tm) (B : ty) (a' : cof) (T' : ty) (f' : tm) (B' : ty)
  (rho rho' : cenv) (delta : stage) (r r1 r' r1' : dim) (c c' : cof) (t t' b b' : tm) : Prop :=
  ckan_prem l (TGlue a T f B) (TGlue a' T' f' B') rho rho' delta r r1 r' r1' c c' t t' b b' /\
  (forall sigma x, cteq l B (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     B' (cenv_shift sigma rho') (dscons x (dcomp sigma delta))) /\
  (forall sigma x, decide [] (csubst (dscons x (dcomp sigma delta)) a)
     = decide [] (csubst (dscons x (dcomp sigma delta)) a')) /\
  (forall sigma x, decide [] (csubst (dscons x (dcomp sigma delta)) a) = true ->
     cper (equiv T B) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ceval f (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))
       (ceval f' (cenv_shift sigma rho') (dscons x (dcomp sigma delta)))).

Lemma ic_hyps_shift l a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b' s :
  cereg rho -> cereg rho' ->
  ic_hyps l a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b' ->
  ic_hyps l a T f B a' T' f' B' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta)
    r r1 r' r1' c c' t t' b b'.
Proof.
  intros G G' (P & HB & Da & HE).
  assert (GS : forall E sigma, cereg E -> cereg (cenv_shift sigma (cenv_shift s E)))
    by (intros; do 2 apply cereg_shift; assumption).
  assert (Ec : forall sigma x e, csubst (dscons x (dcomp sigma (dcomp s delta))) e
                 = csubst (dscons x (dcomp (dcomp sigma s) delta)) e)
    by (intros; apply csubst_ext; intros n; symmetry; apply seq_later_cons).
  split; [exact (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G' P) |].
  split.
  { intros sigma x.
    exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') (GS _ _ G)
      (GS _ _ G') (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) (seq_later_cons _ _ _ _)
      (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G')) (seq_later_cons _ _ _ _) (HB (dcomp sigma s) x)). }
  split; [intros sigma x; rewrite !Ec; apply Da |].
  intros sigma x Hs; rewrite Ec in Hs; pose proof (HE (dcomp sigma s) x Hs) as PE.
  apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G) (GS _ _ G)
    (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) (seq_later_cons _ _ _ _)) in PE.
  refine (cper_ext _ _ _ _ _ _ _ (GS _ _ G) _ _ (creg_eval _ _ _ (GS _ _ G))
    (creg_eval _ _ _ (GS _ _ G')) PE);
    apply comp_eq_eval; first [apply ceenv_sym, ceenv_shift_comp; assumption | apply seq_later_cons].
Qed.
