(** The Kan predicate of C4's completeness model at two Glue lines off
    their cofibrations along the line, valid at every substitution of
    dimensions ([ckv], NbeKanValid.v), reduced to the premises of the
    incoherent composition for the aligned composition's widened tube
    ([ic_kan]). [ckan_at_glue_glue] (NbeKanGlue.v) asks along the line
    the lines of [B] equal, the cofibrations deciding alike and the
    equivalences related where they hold, which [ckv]'s clause at two
    Glue types gives at every stage that satisfies [φ]; and the Kan
    predicate of [T] at the later stages where [∀z.α] holds, also with
    a dimension inserted, which the predicate at the lines of [T] valid
    under the cofibration gives, since those stages satisfy [α] with
    [φ] along their lines. C4's Norm, part (n3d8g7c1),
    docs/plans/c4-norm.md.

    Source: Written here, following C3's NbeKanLineGlueOff.v
    (CartesianCircle), with C4's levels: the lines of [B] are equal at
    the predicate's level ([csem_ty_lvl]), since [ckan_at_glue_glue]
    asks them at it. C3's file follows C2's NbeKanLineGlueOff.v
    (CartesianGlue), unchanged; C2's file is written here, following C1c's
    NbeKanLineAll.v (CartesianPiSigma), whose induction on the line this
    file prepares at Glue types, for the Glue types of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.11 (p. 448), read in the
    completeness model of NbePer.v at judgment level (NbeSemJudg.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanLineGlue, CartesianUniverses.NbeKanGlue,
    CartesianUniverses.NbeKanIcomAlign, CartesianUniverses.ComGlueLaws,
    CartesianUniverses.NbeRegular, CartesianUniverses.NbeSemPath,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws,
    CartesianInterval.Instances, CartesianInterval.StageDecisions,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Stages StageDecisions.
From Loquat.CartesianInterval Require Instances InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeKanLineGlue NbeKanGlue.
From Loquat.CartesianUniverses Require Import NbeKanIcomAlign ComGlueLaws NbeRegular NbeSemPath.
Import ListNotations.

(** * Hypotheses that entail each other *)

(** Two cofibrations that entail each other under [φ] are decided alike
    at a stage that satisfies [φ]. *)
Lemma decide_sat_iff rho phi a a' : Instances.sat rho phi ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  decide [] (csubst rho a) = decide [] (csubst rho a').
Proof.
  intros Hs E1 E2; destruct (decide [] (csubst rho a)) eqn:Ha.
  - symmetry; apply decide_complete.
    exact (Instances.sat_entails _ _ _ (Instances.sat_cons _ _ _ Hs (decide_sound _ _ Ha)) E1).
  - destruct (decide [] (csubst rho a')) eqn:Ha'; [| reflexivity].
    rewrite (decide_complete _ _
      (Instances.sat_entails _ _ _ (Instances.sat_cons _ _ _ Hs (decide_sound _ _ Ha')) E2)) in Ha.
    discriminate.
Qed.

(** * The hypotheses of a line at its later stages *)

Section Later.

Variables (phi : list cof) (Gamma : list ty) (delta : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (Hs : forall sigma x, Instances.sat (dscons x (dcomp sigma delta)) phi)
  (Ht : forall sigma x, csub_per Gamma (dscons x (dcomp sigma delta)) tau (cenv_shift sigma rho)
     tau' (cenv_shift sigma rho')).

(** A later stage where [∀z.α] holds satisfies [α] with [φ] along its
    line. *)
Lemma sat_line_later a s : Semantics.sat (dcomp s delta) (call a) ->
  forall sigma x, Instances.sat (dscons x (dcomp sigma (dcomp s delta))) (a :: phi).
Proof.
  intros Ha sigma x; apply Instances.sat_cons.
  - exact (InstanceLaws.sat_seq _ _ _ (dscons_seq _ _ _ (dcomp_assoc sigma s delta)) (Hs (dcomp sigma s) x)).
  - exact (decide_sound _ _ (sat_call_at _ _ sigma x Ha)).
Qed.

Lemma csub_per_line_later s : forall sigma x,
  csub_per Gamma (dscons x (dcomp sigma (dcomp s delta))) tau (cenv_shift sigma (cenv_shift s rho))
    tau' (cenv_shift sigma (cenv_shift s rho')).
Proof.
  intros sigma x.
  refine (csub_per_ext _ _ _ _ _ _ _ _ _ _ _ _ _ (ceenv_refl _) (ceenv_refl _)
    (dscons_seq _ _ _ (dcomp_assoc sigma s delta)) (csub_per_line_shift _ _ _ _ _ _ s sigma x G G' Ht)).
  all: apply cereg_shift, cereg_shift; assumption.
Qed.

(** A line Kan under [α] with [φ] is Kan at the later stages where
    [∀z.α] holds. *)
Lemma ckan_line_later l a A A' : ckan_line (a :: phi) Gamma l A A' ->
  forall s, Semantics.sat (dcomp s delta) (call a) ->
  ckan_at l (ty_subst tau A) (ty_subst tau' A') (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta).
Proof.
  intros K s Ha; apply K; [apply cereg_shift, G | apply cereg_shift, G' | exact (sat_line_later _ _ Ha) |].
  exact (csub_per_line_later s).
Qed.

Lemma ckan_line_later_dup l a A A' :
  ckan_line (map (csubst (dup dshift)) (a :: phi)) (map (ty_dsubst (dup dshift)) Gamma)
    l (ty_dsubst (dup dshift) A) (ty_dsubst (dup dshift) A') ->
  forall s, Semantics.sat (dcomp s delta) (call a) -> forall sigma y,
  ckan_at l (ty_dsubst (dup dshift) (ty_subst tau A)) (ty_dsubst (dup dshift) (ty_subst tau' A'))
    (cenv_shift sigma (cenv_shift s rho)) (cenv_shift sigma (cenv_shift s rho'))
    (dscons y (dcomp sigma (dcomp s delta))).
Proof.
  intros K s Ha; exact (ckan_line_dup _ _ _ _ _ K _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
    (sat_line_later _ _ Ha) (csub_per_line_later s)).
Qed.

End Later.

(** * Two valid Glue lines off their cofibrations *)

(** Two Glue lines whose parts are valid as [ckv]'s clause asks, with
    [T] Kan under the cofibration, also with a dimension inserted, are
    Kan along a line that satisfies [φ] where the premises of the
    incoherent composition hold of the widened tube. *)
Theorem ckan_at_glue_glue_valid phi Gamma l a T f B a' T' f' B' delta tau rho tau' rho' :
  cereg rho -> cereg rho' ->
  (forall sigma x, Instances.sat (dscons x (dcomp sigma delta)) phi) ->
  (forall sigma x, csub_per Gamma (dscons x (dcomp sigma delta)) tau (cenv_shift sigma rho)
     tau' (cenv_shift sigma rho')) ->
  entails (a :: phi) a' -> entails (a' :: phi) a -> csem_ty_lvl phi Gamma l B B' ->
  csem_tm_eq (a :: phi) Gamma f f' (equiv T B) ->
  ckan_line (a :: phi) Gamma l T T' ->
  ckan_line (map (csubst (dup dshift)) (a :: phi)) (map (ty_dsubst (dup dshift)) Gamma)
    l (ty_dsubst (dup dshift) T) (ty_dsubst (dup dshift) T') ->
  (forall r r1 r' r1' c c' t t' b b',
     ic_hyps l a (ty_subst tau T) (tm_subst tau f) (ty_subst tau B)
       a' (ty_subst tau' T') (tm_subst tau' f') (ty_subst tau' B') rho rho' delta
       r r1 r' r1' c c' t t' b b' ->
     ic_kan l a (ty_subst tau T) (tm_subst tau f) (ty_subst tau B)
       a' (ty_subst tau' T') (tm_subst tau' f') (ty_subst tau' B') rho rho' delta
       r r1 r' r1' (cor c (call a)) (cor c' (call a'))
       (tsplit (cshift c) t (cshift (call a)) (fill (ty_subst tau T) r c t b))
       (tsplit (cshift c') t' (cshift (call a')) (fill (ty_subst tau' T') r1 c' t' b')) b b') ->
  (forall s, Semantics.sat (dcomp s delta) (call a) -> forall r r1 r' r1' c c' t t' b b',
     ic_hyps l a (ty_subst tau T) (tm_subst tau f) (ty_subst tau B)
       a' (ty_subst tau' T') (tm_subst tau' f') (ty_subst tau' B') (cenv_shift s rho) (cenv_shift s rho')
       (dcomp s delta) r r1 r' r1' c c' t t' b b' ->
     ic_kan l a (ty_subst tau T) (tm_subst tau f) (ty_subst tau B)
       a' (ty_subst tau' T') (tm_subst tau' f') (ty_subst tau' B') (cenv_shift s rho) (cenv_shift s rho')
       (dcomp s delta) r r1 r' r1' (cor c (call a)) (cor c' (call a'))
       (tsplit (cshift c) t (cshift (call a)) (fill (ty_subst tau T) r c t b))
       (tsplit (cshift c') t' (cshift (call a')) (fill (ty_subst tau' T') r1 c' t' b')) b b') ->
  ckan_at l (ty_subst tau (TGlue a T f B)) (ty_subst tau' (TGlue a' T' f' B')) rho rho' delta.
Proof.
  intros G G' Hs Ht E1 E2 HB Hf KT KT1 Kic Kics; cbn [ty_subst].
  apply ckan_at_glue_glue; [exact G | exact G' | | | | | | exact Kic | exact Kics].
  - intros sigma x.
    exact (HB _ _ _ _ _ (Hs sigma x) (cereg_shift _ _ G) (cereg_shift _ _ G') (Ht sigma x)).
  - intros sigma x; exact (decide_sat_iff _ _ _ _ (Hs sigma x) E1 E2).
  - intros sigma x Ha; rewrite <- ty_subst_equiv.
    exact (proj2 Hf _ _ _ _ _ (Instances.sat_cons _ _ _ (Hs sigma x) (decide_sound _ _ Ha))
      (cereg_shift _ _ G) (cereg_shift _ _ G') (Ht sigma x)).
  - exact (ckan_line_later_dup _ _ _ _ _ _ _ G G' Hs Ht _ _ _ _ KT1).
  - exact (ckan_line_later _ _ _ _ _ _ _ G G' Hs Ht _ _ _ _ KT).
Qed.
