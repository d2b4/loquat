(** The Kan predicate at a decoding on the left in C4's completeness
    model, from the line's derivation (C4's Norm, part (n3d8g6d5b),
    docs/plans/c4-norm.md). A line between two decodings [TEl c] and
    [TEl c'] is related at its generic point by one of three
    constructors: [teq_el_l], whose left code line reads a code at
    the identity stage, so that NbeKanElLeft.v's [ckan_at_el_l] asks
    at neutral codes only where the code line turns neutral at a later
    stage, which is a hypothesis; [teq_el_r], whose right code line
    does, and NbeKanElRight.v's [ckan_at_el_r] likewise; or [teq_ne],
    whose code lines read, at every stage, neutral codes with the same
    [unlift] or codes, which is the hypothesis of NbeKanElNe.v's
    [ckan_at_el_ne] ([ckan_at_el_el]). Against a right side at its
    head that is not a decoding, only [teq_el_l] relates them
    ([ckan_at_el_head]); a Glue type whose cofibration holds is left to
    the predicate at every valid line. The code line at a later stage
    is the code line at the generic point read at that stage
    ([el_line_ne]).

    Source: Written here, after C4's NbeKanElNe.v; C3 has no
    universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanElNe, CartesianUniverses.NbeKanElRight,
    CartesianUniverses.NbeKanSelf, CartesianUniverses.NbeKanIcomPrem,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeCtx,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.NbePerIrrel,
    CartesianUniverses.NbeExtReadings, CartesianInterval.Decision, CartesianInterval.Stages,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Stages.
From Loquat.CartesianUniverses Require Export NbeKanElNe NbeKanElRight.
From Loquat.CartesianUniverses Require Import NbeKanSelf NbeKanIcomPrem NbeSemDsubst NbeCtx
  NbeShiftLaws NbePerIrrel NbeExtReadings.
Import ListNotations.

(** * The code line at a later stage *)

(** The code line at a later stage is the shift of the code line at
    the generic point. *)
Lemma el_line_at c rho delta sigma : cereg rho ->
  comp_eq (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta)))
    (comp_shift (dup sigma) (ceval c (cenv_shift dshift rho) (dscons (dvar 0) (dcomp dshift delta)))).
Proof.
  intros G; assert (Gs : cereg (cenv_shift dshift rho)) by (apply cereg_shift, G).
  refine (comp_eq_trans _ _ _ _ (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ Gs))).
  apply comp_eq_eval.
  - refine (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) _).
    refine (ceenv_trans _ _ _ _ (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G))).
    apply ceenv_shift_seq; [exact G |].
    intros n; reflexivity.
  - apply seq_sym, dcomp_dup_dup_seq.
Qed.

(** The neutral codes it reads there are those the code line at the
    generic point reads at the stage [dup σ]. *)
Lemma el_line_ne c rho delta sigma e : cereg rho ->
  ccne (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))) dvar e <->
  ccne (ceval c (cenv_shift dshift rho) (dscons (dvar 0) (dcomp dshift delta))) (dcomp dvar (dup sigma)) e.
Proof.
  intros G; pose proof (el_line_at c rho delta sigma G) as E; split; intros H.
  - exact (ccne_ext _ _ _ _ E H).
  - exact (ccne_ext _ _ _ _ (comp_eq_sym _ _ E) H).
Qed.

(** * The derivations between two decodings *)

Lemma teq_el_el_cases l U c rho delta c' rho' delta' R :
  teq_ l U (TEl c) rho delta (TEl c') rho' delta' R ->
  ccodes (ceval c rho delta) \/ ccodes (ceval c' rho' delta') \/
  (forall s,
     (exists e e', ccne (ceval c rho delta) s e /\ ccne (ceval c' rho' delta') s e' /\ unlift e = unlift e') \/
     (exists A1 d1 A1' d1', ccode (ceval c rho delta) s A1 d1 /\ ccode (ceval c' rho' delta') s A1' d1')).
Proof.
  intros D; inversion D; subst; [left | right; left | right; right]; assumption.
Qed.

(** * Two decodings *)

(** A line between two decodings is Kan, given each side's Kan
    predicate with itself at every later stage where the other's code
    line reads a neutral code, and the Kan predicate
    at the abstraction of either decoding, against the other, where
    its code line reads a code. *)
Theorem ckan_at_el_el l c c' rho rho' delta : cereg rho -> cereg rho' ->
  (forall sigma e, ccne (ceval c' (cenv_shift dshift (cenv_shift sigma rho')) (dup (dcomp sigma delta))) dvar e ->
     ckan_at l (TEl c) (TEl c) (cenv_shift sigma rho) (cenv_shift sigma rho) (dcomp sigma delta)) ->
  (forall sigma e, ccne (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))) dvar e ->
     ckan_at l (TEl c') (TEl c') (cenv_shift sigma rho') (cenv_shift sigma rho') (dcomp sigma delta)) ->
  (forall r r1 r' r1' a a' t t' b b', ckan_prem l (TEl c) (TEl c') rho rho' delta r r1 r' r1' a a' t t' b b' ->
     forall sigma A1 delta1,
     ccode (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))) dvar A1 delta1 ->
     ckan_at l (ty_abs [] 2 (ty_dsubst delta1 A1)) (ty_dsubst (dup (dcomp sigma delta)) (TEl c'))
       (el_env c t b (cenv_shift sigma rho) (dcomp sigma delta) A1 delta1) (cenv_shift sigma rho') dvar) ->
  (forall r r1 r' r1' a a' t t' b b', ckan_prem l (TEl c') (TEl c) rho' rho delta r r1 r' r1' a a' t t' b b' ->
     forall sigma A1 delta1,
     ccode (ceval c' (cenv_shift dshift (cenv_shift sigma rho')) (dup (dcomp sigma delta))) dvar A1 delta1 ->
     ckan_at l (ty_abs [] 2 (ty_dsubst delta1 A1)) (ty_dsubst (dup (dcomp sigma delta)) (TEl c))
       (el_env c' t b (cenv_shift sigma rho') (dcomp sigma delta) A1 delta1) (cenv_shift sigma rho) dvar) ->
  (forall r r1 r' r1' a a' t t' b b', ckan_prem l (TEl c) (TEl c') rho rho' delta r r1 r' r1' a a' t t' b b' ->
     forall sigma e A0 d0,
     dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r') = false ->
     decide [] (csubst (dcomp sigma delta) a) = false ->
     ccode (ceval c (cenv_shift dshift rho) (dscons (dvar 0) (dcomp dshift delta))) dvar A0 d0 ->
     ccne (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))) dvar e ->
     exists x, cper (TEl c) (cenv_shift sigma rho) (dcomp sigma (dscons (dsubst delta r') delta)) x
         (comp_shift sigma (ceval (com (TEl c') r1 r1' a' t' b') rho' delta)) /\
       cagree l (uels l) (TEl c) (cenv_shift sigma rho) (dcomp sigma (dscons (dsubst delta r') delta))
         (ceval (com (TEl c) r r' a t b) rho delta) sigma x) ->
  (forall r r1 r' r1' a a' t t' b b', ckan_prem l (TEl c') (TEl c) rho' rho delta r r1 r' r1' a a' t t' b b' ->
     forall sigma e A0 d0,
     dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r') = false ->
     decide [] (csubst (dcomp sigma delta) a) = false ->
     ccode (ceval c' (cenv_shift dshift rho') (dscons (dvar 0) (dcomp dshift delta))) dvar A0 d0 ->
     ccne (ceval c' (cenv_shift dshift (cenv_shift sigma rho')) (dup (dcomp sigma delta))) dvar e ->
     exists x, cper (TEl c') (cenv_shift sigma rho') (dcomp sigma (dscons (dsubst delta r') delta)) x
         (comp_shift sigma (ceval (com (TEl c) r1 r1' a' t' b') rho delta)) /\
       cagree l (uels l) (TEl c') (cenv_shift sigma rho') (dcomp sigma (dscons (dsubst delta r') delta))
         (ceval (com (TEl c') r r' a t b) rho' delta) sigma x) ->
  ckan_at l (TEl c) (TEl c') rho rho' delta.
Proof.
  intros G G' KL KR KA KA' KT KT' r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb.
  assert (GL : cereg (cenv_shift dshift rho)) by (apply cereg_shift, G).
  assert (GL' : cereg (cenv_shift dshift rho')) by (apply cereg_shift, G').
  destruct (HA dshift (dvar 0)) as (R0 & D0).
  set (L0 := ceval c (cenv_shift dshift rho) (dscons (dvar 0) (dcomp dshift delta))) in *.
  set (L0' := ceval c' (cenv_shift dshift rho') (dscons (dvar 0) (dcomp dshift delta))) in *.
  assert (M : cmono L0) by (apply creg_mono, creg_eval, GL).
  destruct (teq_el_el_cases _ _ _ _ _ _ _ _ _ D0) as [HC | [HC | HN]].
  - (* the left code line reads a code at the identity stage *)
    refine (ckan_at_el_l _ _ _ _ _ _ G G' (el_kr _ _ _ _ _ _ G G' KR) KA _ r r1 r' r1' a a' t t' b b'
    Er Er' Ea HA Hb Ht Htb).
    intros ? ? ? ? ? ? ? ? ? ? P sigma e Hr Ha He; destruct (proj1 HC) as (A0 & d0 & Hc0).
    exact (KT _ _ _ _ _ _ _ _ _ _ P sigma e A0 d0 Hr Ha Hc0 He).
  - (* the right code line reads a code at the identity stage *)
    refine (ckan_at_el_r _ _ _ _ _ _ G G' KL KA' _ r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb).
    intros ? ? ? ? ? ? ? ? ? ? P sigma e Hr Ha He; destruct (proj1 HC) as (A0 & d0 & Hc0).
    exact (KT' _ _ _ _ _ _ _ _ _ _ P sigma e A0 d0 Hr Ha Hc0 He).
  - (* neutral codes with the same [unlift], or codes *)
    refine (ckan_at_el_ne _ _ _ _ _ _ G G' KA _ r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb).
    intros sigma e He; apply (el_line_ne _ _ _ _ _ G) in He.
    destruct (HN (dcomp dvar (dup sigma))) as [(e0 & e0' & H0 & H0' & U0) | (A1 & d1 & A1' & d1' & Hc & _)].
    + exists e0'; split; [exact (proj2 (el_line_ne _ _ _ _ _ G') H0') |].
      rewrite (ccne_unique _ _ _ _ M He H0); exact U0.
    + exfalso; exact (ccne_ccode _ _ _ _ _ M He Hc).
Qed.

(** * A right side at its head *)

(** Against a right side at its head that is not a decoding, the left
    code line reads a code at the identity stage, and a code or a
    neutral code at every stage, since only [teq_el_l] relates them. *)
Lemma teq_el_head_cases l U c rho delta A' rho' delta' R :
  teq_ l U (TEl c) rho delta A' rho' delta' R -> (forall t', A' <> TEl t') -> lhead A' rho' delta' ->
  ccodes (ceval c rho delta).
Proof.
  intros D N H; inversion D; subst; try assumption.
  - simpl in H; congruence.
  - exfalso; exact (N _ eq_refl).
  - exfalso; exact (N _ eq_refl).
Qed.

(** A line between a decoding and a right side at its head at the
    generic point, not a decoding, is Kan, given the right side's Kan
    predicate with itself at every later stage where the code line
    reads a neutral code, and the Kan predicate
    at the abstraction of the decoding where its code line reads a
    code. *)
Theorem ckan_at_el_head l c A' rho rho' delta : cereg rho -> cereg rho' ->
  (forall t', A' <> TEl t') -> lhead A' (cenv_shift dshift rho') (dscons (dvar 0) (dcomp dshift delta)) ->
  (forall sigma e, ccne (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))) dvar e ->
     ckan_at l A' A' (cenv_shift sigma rho') (cenv_shift sigma rho') (dcomp sigma delta)) ->
  (forall r r1 r' r1' a a' t t' b b', ckan_prem l (TEl c) A' rho rho' delta r r1 r' r1' a a' t t' b b' ->
     forall sigma A1 delta1,
     ccode (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))) dvar A1 delta1 ->
     ckan_at l (ty_abs [] 2 (ty_dsubst delta1 A1)) (ty_dsubst (dup (dcomp sigma delta)) A')
       (el_env c t b (cenv_shift sigma rho) (dcomp sigma delta) A1 delta1) (cenv_shift sigma rho') dvar) ->
  (forall r r1 r' r1' a a' t t' b b', ckan_prem l (TEl c) A' rho rho' delta r r1 r' r1' a a' t t' b b' ->
     forall sigma e A0 d0,
     dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r') = false ->
     decide [] (csubst (dcomp sigma delta) a) = false ->
     ccode (ceval c (cenv_shift dshift rho) (dscons (dvar 0) (dcomp dshift delta))) dvar A0 d0 ->
     ccne (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))) dvar e ->
     exists x, cper (TEl c) (cenv_shift sigma rho) (dcomp sigma (dscons (dsubst delta r') delta)) x
         (comp_shift sigma (ceval (com A' r1 r1' a' t' b') rho' delta)) /\
       cagree l (uels l) (TEl c) (cenv_shift sigma rho) (dcomp sigma (dscons (dsubst delta r') delta))
         (ceval (com (TEl c) r r' a t b) rho delta) sigma x) ->
  ckan_at l (TEl c) A' rho rho' delta.
Proof.
  intros G G' N H KR KA KT r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb.
  assert (GL : cereg (cenv_shift dshift rho)) by (apply cereg_shift, G).
  destruct (HA dshift (dvar 0)) as (R0 & D0).
  assert (M : cmono (ceval c (cenv_shift dshift rho) (dscons (dvar 0) (dcomp dshift delta))))
    by (apply creg_mono, creg_eval, GL).
  pose proof (teq_el_head_cases _ _ _ _ _ _ _ _ _ D0 N H) as HC.
  refine (ckan_at_el_l _ _ _ _ _ _ G G' (el_kr _ _ _ _ _ _ G G' KR) KA _ r r1 r' r1' a a' t t' b b'
    Er Er' Ea HA Hb Ht Htb).
  intros ? ? ? ? ? ? ? ? ? ? P sigma e Hr Ha He; destruct (proj1 HC) as (A0 & d0 & Hc0).
  exact (KT _ _ _ _ _ _ _ _ _ _ P sigma e A0 d0 Hr Ha Hc0 He).
Qed.
