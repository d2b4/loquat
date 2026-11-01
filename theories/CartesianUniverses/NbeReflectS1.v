(** The statements of NbeReflect.v at the circle, C4's Norm, part
    (n3d7b3b2) (docs/plans/c4-norm.md): reflection, gluing and eventual
    definedness at the circle and a relation equivalent to [s1_rel];
    readback is NbeRbS1.v's. At the circle, [s1_rel] asks [s1per]
    (NbePerS1.v) at every stage, and reflection reads a neutral as a
    normal form, so a computation that reads the same neutral as
    another is related to it, and one that agrees at each stage with a
    related computation is related to what that one is related to, by
    induction on [s1per] ([s1per_glue]), since its coherence relates
    the shifts. Reflection excludes [base] and [loop], which [s1per]
    asks to be stable.

    Source: Written here, following C3's NbeGlueS1.v (CartesianCircle), whose
    [cs1] is C4's [s1per], and which follows Sterling and Angiuli,
    Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Fig. 10 (p. 21). Departure: the statements are at a
    closure and a relation equivalent to [s1_rel].

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeS1Agree,
    CartesianUniverses.NbeCofS1, CartesianUniverses.NbeExtReadings,
    CartesianUniverses.NbeS1Laws, CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith.
From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianUniverses Require Import NbeCofS1 NbeExtReadings NbeS1Laws.
From Loquat.CartesianUniverses Require Export NbeS1Agree.

(** * Gluing at the circle *)

(** [c] glues to [e]: at each stage [s], it agrees with a computation
    related to [e]'s shift there. *)
Definition cglues (c e : comp) : Prop := forall s, exists x, s1per x (comp_shift s e) /\ cagree1 c s x.

Lemma cglues_shift c e s : creg e -> cglues c e -> cglues (comp_shift s c) (comp_shift s e).
Proof.
  intros R G s'; destruct (G (dcomp s' s)) as (x & S & A); exists x; split; [| exact A].
  exact (s1per_ext _ _ S _ _ (comp_eq_refl _) (comp_eq_sym _ _ (comp_eq_shift_comp _ _ _ R))).
Qed.

(** A regular computation glued to [e] is related to what [e] is
    related to, by induction on [s1per]: its reading at [dvar] is [e]'s,
    and its coherence at a later stage comes from [e]'s there, the
    pairs of its whole shifts by the induction. *)
Lemma s1per_glue e e' : s1per e e' -> creg e -> cmono e' ->
  forall c, creg c -> cglues c e -> s1per c e'.
Proof.
  induction 1 as [e e' t He He' Se Se' | e e' r r' a a' He He' Ha Te _ Be _ Le _ Le' _ Ke IHk Ue
    Ke' _ Ue']; intros Re Me' c Rc G; destruct (G dvar) as (x0 & S0 & A0).
  - pose proof (cagree1_crnf _ _ _ t Rc A0 (s1per_crnf_r _ _ _ (s1per_sym _ _ S0) He)) as Hc.
    apply (s1per_nf _ _ t Hc He'); [| exact Se'].
    intros Ht s; destruct (G s) as (x & S & A).
    exact (cagree1_crnf _ _ _ _ Rc A (s1per_crnf_r _ _ _ (s1per_sym _ _ S) (Se Ht s))).
  - destruct (s1per_hcom_inv _ _ _ _ _ S0 He) as (a0 & Hx0 & Ha0 & Tx0 & Bx0 & Lx0).
    destruct (cagree1_chcom _ _ _ _ _ _ Rc A0 Hx0) as (Hc & LT & LB).
    pose proof (cmono_tube_base _ (proj1 Rc)) as (MT & MB).
    pose proof (cmono_tube_base _ (proj1 Re)) as (MTe & MBe).
    pose proof (cmono_tube_base _ Me') as (MT' & MB').
    assert (Na : forall s, ~ Semantics.sat s a0 -> ~ Semantics.sat s a)
      by (intros s N H; apply N, Ha0, H).
    assert (Sa : forall s s', Semantics.sat s' (csubst s a0) <-> Semantics.sat s' (csubst s a))
      by (intros s s'; rewrite !Semantics.sat_csubst; apply Ha0).
    apply (s1per_hcom c e' r r' a0 a' Hc He').
    + intros sigma; rewrite Ha0; apply Ha.
    + intros sigma z Hs; apply (s1per_move_l (comp_shift (dscons z sigma) (chtube x0)));
        [| apply cmono_shift, MT | apply cmono_shift, MT' | apply cle1_shift, LT].
      exact (s1per_trans _ _ _ (Tx0 sigma z Hs) (Te sigma z (proj1 (Ha0 sigma) Hs))).
    + intros sigma; apply (s1per_move_l (comp_shift sigma (chbase x0)));
        [| apply cmono_shift, MB | apply cmono_shift, MB' | apply cle1_shift, LB].
      exact (s1per_trans _ _ _ (Bx0 sigma) (Be sigma)).
    + intros sigma Hs; apply (s1per_cle0 _ _ (Lx0 sigma Hs));
        [apply cmono_shift, MT | apply cmono_shift, MB | apply cle1_shift, LT | apply cle1_shift, LB].
    + exact Le'.
    + intros f f' K; destruct K as [s E | s E Hs | s s' z E Hs Hs' | s s' E Hs].
      * pose proof (IHk _ _ (s1coh_diag e r r' a s E) (creg_shift s _ Re) (cmono_shift s _ MBe)
          _ (creg_shift s _ Rc) (cglues_shift _ _ s Re G)) as D.
        apply (s1per_move_r _ (comp_shift s (chbase x0)));
          [| apply cmono_shift, (proj1 Rc) | apply cmono_shift, MB | apply cle1_shift, LB].
        exact (s1per_trans _ _ _ D (s1per_sym _ _ (Bx0 s))).
      * pose proof (IHk _ _ (s1coh_tube e r r' a s E (proj1 (Ha0 s) Hs)) (creg_shift s _ Re)
          (cmono_shift _ _ MTe) _ (creg_shift s _ Rc) (cglues_shift _ _ s Re G)) as D.
        apply (s1per_move_r _ (comp_shift (dscons (dsubst s r') s) (chtube x0)));
          [| apply cmono_shift, (proj1 Rc) | apply cmono_shift, MT | apply cle1_shift, LT].
        exact (s1per_trans _ _ _ D (s1per_sym _ _ (Tx0 s _ Hs))).
      * destruct (G s) as (x & S & A).
        destruct (Ue s E (Na s Hs)) as (a1 & Hes & Ha1).
        destruct (s1per_hcom_inv _ _ _ _ _ S Hes) as (ax & Hx & Hax & Tx & _ & _).
        destruct (cagree1_chcom _ _ _ _ _ _ Rc A Hx) as (_ & LTs & _).
        assert (Hsx : Semantics.sat s' ax) by (apply Hax, Ha1, Sa, Hs').
        pose proof (Ke _ _ (s1coh_htube e r r' a s s' z E (Na s Hs) (proj1 (Sa s s') Hs'))) as K1.
        assert (Hs0 : Semantics.sat (dcomp s' s) a0) by exact (proj1 (Semantics.sat_csubst _ _ _) Hs').
        apply (s1per_cle0 _ _ (s1per_trans _ _ _ (Tx s' z Hsx) (s1per_trans _ _ _ K1 (s1per_sym _ _ (Tx0 _ z Hs0)))));
          [apply cmono_shift, (cmono_tube_base _ (proj1 (creg_shift s _ Rc))) | apply cmono_shift, MT
          | apply cle1_shift, LTs | apply cle1_shift, LT].
      * destruct (G s) as (x & S & A).
        destruct (Ue s E (Na s Hs)) as (a1 & Hes & Ha1).
        destruct (s1per_hcom_inv _ _ _ _ _ S Hes) as (ax & Hx & _ & _ & Bx & _).
        destruct (cagree1_chcom _ _ _ _ _ _ Rc A Hx) as (_ & _ & LBs).
        pose proof (Ke _ _ (s1coh_hbase e r r' a s s' E (Na s Hs))) as K1.
        apply (s1per_cle0 _ _ (s1per_trans _ _ _ (Bx s') (s1per_trans _ _ _ K1 (s1per_sym _ _ (Bx0 _)))));
          [apply cmono_shift, (cmono_tube_base _ (proj1 (creg_shift s _ Rc))) | apply cmono_shift, MB
          | apply cle1_shift, LBs | apply cle1_shift, LB].
    + intros s E N; destruct (G s) as (x & S & A).
      destruct (Ue s E (Na s N)) as (a1 & Hes & Ha1).
      destruct (s1per_hcom_inv _ _ _ _ _ S Hes) as (ax & Hx & Hax & _).
      destruct (cagree1_chcom _ _ _ _ _ _ Rc A Hx) as (Hcs & _).
      exists ax; split; [exact Hcs |]; intros sigma; rewrite Hax, Ha1; symmetry; apply Sa.
    + exact Ke'.
    + exact Ue'.
Qed.

(** * Reflection, gluing and definedness *)

Section Statements.

Variables (l : nat) (U : nat -> crel).

Lemma crefl_s1 rho delta R : releq R s1_rel -> crefl_at l U TS1 rho delta R.
Proof.
  intros HR c c' Rc Rc' H; apply HR.
  split; [exact Rc | split; [exact Rc' |]]; intros sigma.
  destruct (H sigma) as [(e & (_ & Ns) & N & N') | (R' & D & HR')].
  - apply (s1per_nf _ _ e); try (intros Hs; contradiction); apply crnf_shift;
      [exact Rc | exact (cneu_s1 _ _ _ _ _ _ _ (proj1 Rc) N)
      | exact Rc' | exact (cneu_s1 _ _ _ _ _ _ _ (proj1 Rc') N')].
  - apply (teq_s1_rel _ _ _ _ _ _ _ D) in HR'; destruct HR' as (_ & _ & P).
    exact (P dvar).
Qed.

Lemma cglue_s1 rho delta R : releq R s1_rel -> cglue_at l U TS1 rho delta R.
Proof.
  intros HR c d Rc Hd H; apply HR; apply HR in Hd.
  destruct Hd as (Rd & _ & Pd).
  split; [exact Rc | split; [exact Rd |]]; intros sigma.
  apply (s1per_glue _ _ (Pd sigma) (creg_shift _ _ Rd) (proj1 (creg_shift _ _ Rd)) _ (creg_shift _ _ Rc)).
  intros s; destruct (H (dcomp s sigma)) as (x & R' & D & Hx & Ax).
  apply (teq_s1_rel _ _ _ _ _ _ _ D) in Hx; destruct Hx as (Rx & _ & Px); exists x; split.
  - exact (s1per_ext _ _ (Px dvar) _ _ (comp_eq_refl _) (comp_eq_sym _ _ (comp_eq_shift_comp _ _ _ Rd))).
  - destruct Ax as [L | (e & N & Nx)]; [left; exact (cagree_rcof _ _ _ Rc L) | right; exists e; split].
    + exact (cneu_s1 _ _ _ _ _ _ _ (proj1 Rc) N).
    + exact (cneu_s1 _ _ _ _ _ _ _ (proj1 Rx) Nx).
Qed.

End Statements.

Lemma cdef_s1 R : releq R s1_rel -> cdef_at R.
Proof.
  intros HR c c' Hc sigma; apply HR in Hc; destruct Hc as (Rc & _ & P).
  destruct (s1per_def _ _ (P sigma)) as (m & D); exists m; intros E; apply D.
  pose proof (creg_rle c m _ _ Rc (dcomp_id_l sigma)) as L; rewrite E in L.
  exact (rle_bot_inv _ L).
Qed.
