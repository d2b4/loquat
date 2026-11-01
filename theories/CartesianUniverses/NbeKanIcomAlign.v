(** The aligned composition's premises in C4's completeness model
    (C4's Norm, part (n3d8g5f1), docs/plans/c4-norm.md): where a Glue
    line's cofibration holds along the whole line, the premises of
    composition at two Glue lines are premises at their [T], which the
    filler of [T] reads (NbeKanFill.v); and the cofibrations of the
    aligned composition's tube, [β ∨ ∀z.α], agree at the two lines.

    Source: Written here, following C3's NbeKanIcomAlign.v
    (CartesianCircle), with the lines of [T] equal read from the Glue
    lines' by NbeKan.v's [cteq_glue_on_r] on both sides. C3's file
    follows C2's NbeKanIcomAlign.v (CartesianGlue) and C2's
    OpenKanGlue.v ([kan_comp_glue]), for the definitions of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.11 (the aligned
    composition at Glue types, p. 449).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanIcomPrem,
    CartesianUniverses.NbeUnglueCross, CartesianUniverses.NbeKanFill,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Decision InstanceLaws StageDecisions.
From Loquat.CartesianUniverses Require Export NbeKanIcomPrem.
From Loquat.CartesianUniverses Require Import NbeUnglueCross NbeKanFill.
Import ListNotations.

(** * A Glue line on its cofibration *)

(** Where [∀z.α] holds, [α] holds at every point of the line. *)
Lemma sat_call_point a D x : Semantics.sat D (call a) -> Semantics.sat (dscons x D) a.
Proof.
  intros H; apply decide_csubst, decide_call_point, decide_csubst, H.
Qed.

Lemma sat_call_at a D sigma x : Semantics.sat D (call a) ->
  decide [] (csubst (dscons x (dcomp sigma D)) a) = true.
Proof. intros H; apply decide_call_at, decide_csubst, H. Qed.

(** Two Glue types on their cofibrations are equal as their [T]s
    are. *)
Lemma cteq_glue_on l a T f B a' T' f' B' E D E' D' : cereg E -> cereg E' ->
  decide [] (csubst D a) = true -> decide [] (csubst D' a') = true ->
  cteq l (TGlue a T f B) E D (TGlue a' T' f' B') E' D' -> cteq l T E D T' E' D'.
Proof.
  intros G G' Ha Ha' X.
  apply (cteq_glue_on_r l T E D a' T' f' B' E' D' G G' Ha').
  apply cteq_sym; [exact G' | exact G |].
  apply (cteq_glue_on_r l (TGlue a' T' f' B') E' D' a T f B E D G' G Ha).
  apply cteq_sym; [exact G | exact G' | exact X].
Qed.

(** The premises of composition at two Glue lines whose cofibrations
    hold along them are premises at their [T]. *)
Lemma ckan_prem_glue_on l a T f B a' T' f' B' E E' D r r1 r' r1' c c' t t' b b' :
  cereg E -> cereg E' -> Semantics.sat D (call a) -> Semantics.sat D (call a') ->
  ckan_prem l (TGlue a T f B) (TGlue a' T' f' B') E E' D r r1 r' r1' c c' t t' b b' ->
  ckan_prem l T T' E E' D r r1 r' r1' c c' t t' b b'.
Proof.
  intros GE GE' Ha Ha' (Er & Er' & Ec & HA & Hb & Ht & Htb).
  split; [exact Er |]; split; [exact Er' |]; split; [exact Ec |]; split; [| split; [| split]].
  - intros sigma x.
    exact (cteq_glue_on _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ GE) (cereg_shift _ _ GE')
      (sat_call_at _ _ sigma x Ha) (sat_call_at _ _ sigma x Ha') (HA sigma x)).
  - exact (proj1 (cper_glue_on _ _ _ _ _ _ _ _ GE
      (decide_call_point _ _ _ (proj2 (decide_csubst _ _) Ha))) Hb).
  - intros sigma x Hs.
    exact (proj1 (cper_glue_on _ _ _ _ _ _ _ _ (cereg_shift _ _ GE) (sat_call_at _ _ sigma x Ha))
      (Ht sigma x Hs)).
  - intros sigma Hs.
    exact (proj1 (cper_glue_on _ _ _ _ _ _ _ _ (cereg_shift _ _ GE) (sat_call_at _ _ sigma _ Ha))
      (Htb sigma Hs)).
Qed.

(** * The premises at the aligned composition's tube *)

Section Align.

Variables (l : nat) (a a' c c' : cof) (T T' B B' : ty) (f f' t t' b b' : tm)
  (r r1 r' r1' : dim) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (H : ic_hyps l a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b').

(** [∀z.α] holds at the same later stages at the two lines, and so
    does the cofibration of the aligned composition's tube. *)
Lemma ica_call s :
  Semantics.sat (dcomp s delta) (call a) <-> Semantics.sat (dcomp s delta) (call a').
Proof.
  pose proof H as (_ & _ & Da & _).
  assert (Q : forall n, dscons (dvar 0) (dcomp dshift (dcomp s delta)) n
                        = dscons (dvar 0) (dcomp (dcomp dshift s) delta) n)
    by (intros [| n]; [reflexivity | cbn; symmetry; apply dcomp_assoc]).
  rewrite <- !decide_csubst, !decide_call_generic, !(csubst_ext _ _ _ Q).
  rewrite (Da (dcomp dshift s) (dvar 0)).
  reflexivity.
Qed.

Lemma ica_cof s : Semantics.sat (dcomp s delta) (cor c (call a)) <->
  Semantics.sat (dcomp s delta) (cor c' (call a')).
Proof.
  pose proof H as ((_ & _ & Ec & _) & _); cbn [Semantics.sat]; rewrite (Ec s), (ica_call s).
  reflexivity.
Qed.

(** Where [∀z.α] holds, the premises at the two Glue lines are
    premises at [T], and the filler of [T] is related to the other, to
    the other tube where [β] holds, and to the other base at [r]. *)
Lemma ica_prem s : Semantics.sat (dcomp s delta) (call a) ->
  ckan_prem l T T' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta) r r1 r' r1' c c' t t' b b'.
Proof.
  intros Hs.
  pose proof (ic_hyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G' H) as (P & _).
  exact (ckan_prem_glue_on _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G)
    (cereg_shift _ _ G') Hs (proj1 (ica_call s) Hs) P).
Qed.

Theorem ica_fill s : Semantics.sat (dcomp s delta) (call a) ->
  (forall sigma y, ckan_at l (ty_dsubst (dup dshift) T) (ty_dsubst (dup dshift) T')
     (cenv_shift sigma (cenv_shift s rho)) (cenv_shift sigma (cenv_shift s rho'))
     (dscons y (dcomp sigma (dcomp s delta)))) ->
  forall sigma y, let E := cenv_shift sigma (cenv_shift s rho) in
  let E' := cenv_shift sigma (cenv_shift s rho') in
  let D := dscons y (dcomp sigma (dcomp s delta)) in
  cper T E D (ceval (fill T r c t b) E D) (ceval (fill T' r1 c' t' b') E' D) /\
  (Semantics.sat (dcomp sigma (dcomp s delta)) c ->
   cper T E D (ceval (fill T r c t b) E D)
     (ctube t' (cenv_shift s rho') (dcomp s delta) sigma y)) /\
  (dsubst (dcomp sigma (dcomp s delta)) r = y ->
   cper T E D (ceval (fill T r c t b) E D)
     (comp_shift sigma (ceval b' (cenv_shift s rho') (dcomp s delta)))).
Proof.
  intros Hs K sigma y; destruct (ica_prem s Hs) as (Er & _ & Ec & HL & Hb & Ht & Htb).
  exact (fill_kan l T T' r r1 c c' t t' b b' _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
    Er Ec HL Hb Ht Htb K sigma y).
Qed.

End Align.
