(** The composition in [B] of the [unglue]s of a tube and base along
    two Glue lines in C4's completeness model (C4's Norm, part
    (n3d8g5d2), docs/plans/c4-norm.md): given the premises of [ckan_at]
    at the two lines, the lines of [B] equal, the cofibrations agreeing
    along the line and the equivalences related where they hold, and
    [B] Kan at the stage, the two compositions [b'] are related, equal
    to the tube's [unglue] at [r'] where [β] holds and to the base's
    where [r = r']. The tube of the incoherent composition is in
    NbeKanIcomTube.v.

    Source: Written here, following C3's NbeKanIcomB.v
    (CartesianCircle), with C4's relations, whose lines are equal at a
    level, the one at which [ckan_at] composes, and whose PER laws ask
    no equal types. C3's file follows C2's NbeKanIcomB.v
    (CartesianGlue) and C2's OpenWeakGlue.v ([ocomp_icom_glue]), for
    the definitions of Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.11 ([icom], p. 449).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanIcomPrem,
    CartesianUniverses.NbeLineInstance, CartesianUniverses.NbeGlueEval,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeKanIcomPrem NbeLineInstance.
From Loquat.CartesianUniverses Require Import NbeGlueEval.
Import ListNotations.

(** * The [unglue]s of the base and the tube *)

Section Ung.

Variables (l : nat) (a a' c c' : cof) (T T' B B' : ty) (f f' t t' b b' : tm)
  (r r1 r' r1' : dim) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (H : ic_hyps l a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b').

(** At each point of the line, related elements have related
    [unglue]s. *)
Lemma ic_cung x u u' : cper (TGlue a T f B) rho (dscons x delta) u u' ->
  cper B rho (dscons x delta) (cunglue a rho (dscons x delta) (ceval f rho (dscons x delta)) u)
    (cunglue a' rho' (dscons x delta) (ceval f' rho' (dscons x delta)) u').
Proof.
  intros P; destruct H as ((_ & _ & _ & HA & _) & _ & Da & HE).
  refine (cper_cung_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G'
    (cteq_line_dvar _ _ _ _ _ _ _ G G' (HA dvar x)) _ _ P).
  - rewrite <- !(csubst_line_dvar _ x delta); apply Da.
  - intros Hd; apply cper_line_dvar; [exact G | exact G' |].
    apply HE; rewrite csubst_line_dvar; exact Hd.
Qed.

(** The [unglue]s of the bases are related at [r]. *)
Lemma icb_base : cper B rho (dscons (dsubst delta r) delta)
  (ceval (unglue (csubst1 r a) (tm_dsubst1 r f) b) rho delta)
  (ceval (unglue (csubst1 r1 a') (tm_dsubst1 r1 f') b') rho' delta).
Proof.
  pose proof H as ((Er & _ & _ & _ & Hb & _) & _).
  apply cper_l_unglue1; [exact G | exact G |]; apply cper_r_unglue1; [exact G | exact G' |].
  rewrite <- Er; exact (ic_cung _ _ _ Hb).
Qed.

End Ung.

Section Com.

Variables (l : nat) (a a' c c' : cof) (T T' B B' : ty) (f f' t t' b b' : tm)
  (r r1 r' r1' : dim) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (H : ic_hyps l a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b')
  (KB : ckan_at l B B' rho rho' delta).

(** The [unglue]s of the tube at [r] are the base's. *)
Lemma icb_tube_base sigma : Semantics.sat (dcomp sigma delta) c ->
  cper B (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
    (ctube (unglue a f t) rho delta sigma (dsubst (dcomp sigma delta) r))
    (comp_shift sigma (ceval (unglue (csubst1 r a) (tm_dsubst1 r f) b) rho delta)).
Proof.
  intros Hs; pose proof H as ((_ & _ & _ & HA & _ & _ & Htb) & HB & _).
  pose proof (ic_hyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' H) as Hs'.
  pose proof (cereg_shift sigma _ G) as GS; pose proof (cereg_shift sigma _ G') as GS'.
  pose proof Hs' as ((Er & _ & _ & _ & Hb & _) & _).
  set (y := dsubst (dcomp sigma delta) r) in *.
  (* the tube at [r] related to the right base *)
  assert (P : cper (TGlue a T f B) (cenv_shift sigma rho) (dscons y (dcomp sigma delta))
                (ctube t rho delta sigma y) (ceval b' (cenv_shift sigma rho') (dcomp sigma delta))).
  { refine (cper_trans _ _ _ _ _ _ GS (Htb sigma Hs) _).
    exact (cper_l_eq _ _ _ _ _ _ GS (creg_shift _ _ (creg_eval _ _ _ G))
      (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G)) Hb). }
  pose proof (ic_cung _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ GS GS' Hs' _ _ _ P) as X.
  apply (cper_l_ccof _ _ _ _ _ _ GS (creg_eval _ _ _ GS) (ccof_sym _ _ (ccof_eval_unglue _ _ _ _ _ GS)))
    in X.
  assert (X' : cper B (cenv_shift sigma rho) (dscons y (dcomp sigma delta))
                 (ctube (unglue a f t) rho delta sigma y)
                 (ceval (unglue (csubst1 r1 a') (tm_dsubst1 r1 f') b') (cenv_shift sigma rho')
                    (dcomp sigma delta)))
    by (apply cper_r_unglue1; [exact GS | exact GS' |]; rewrite <- Er; exact X).
  pose proof (icb_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ GS GS' Hs') as Y.
  refine (cper_r_eq _ _ _ _ _ _ GS (creg_shift _ _ (creg_eval _ _ _ G))
    (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G)) _).
  exact (cper_trans _ _ _ _ _ _ GS X' (cper_sym _ _ _ _ _ GS Y)).
Qed.

(** The composition [b'] in [B] of the [unglue]s of the tube and base:
    related, equal where [β] holds to the other tube's [unglue] at
    [r'], and where [r = r'] to the other base's [unglue]. *)
Theorem icb_com :
  cper B rho (dscons (dsubst delta r') delta)
    (ceval (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)) rho delta)
    (ceval (com B' r1 r1' c' (unglue a' f' t') (unglue (csubst1 r1 a') (tm_dsubst1 r1 f') b'))
       rho' delta) /\
  (Semantics.sat delta c -> cper B rho (dscons (dsubst delta r') delta)
     (ceval (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)) rho delta)
     (ceval (unglue a' f' t') rho' (dscons (dsubst delta r') delta))) /\
  (dsubst delta r = dsubst delta r' -> cper B rho (dscons (dsubst delta r') delta)
     (ceval (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)) rho delta)
     (ceval (unglue (csubst1 r1 a') (tm_dsubst1 r1 f') b') rho' delta)).
Proof.
  pose proof H as ((Er & Er' & Ec & HA & _ & Ht & _) & HB & Da & HE).
  exact (KB r r1 r' r1' c c' _ _ _ _ Er Er' Ec HB
    (icb_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H)
    (cper_unglue_tube _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' HA Da HE Ht) icb_tube_base).
Qed.

End Com.
