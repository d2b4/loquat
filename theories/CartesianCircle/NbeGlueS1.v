(** The circle's cases of reflection, gluing, readback and definedness
    in C3's completeness model (NbeGlue.v's statements): at the circle,
    [cper] asks [cs1] (NbePerS1.v), and reflection reads a neutral as a
    normal form, so a computation that reads the same neutral as
    another is related to it, and one that agrees at each stage with a
    related computation is related to what that one is related to, by
    induction on [cs1] ([cs1_glue]), since its coherence relates the
    shifts. Reflection excludes [base] and [loop], which [cs1] asks to
    be stable.
    Related computations read back alike at the circle, by induction on
    [cs1]: a stuck composition reads back as a composition with its
    tube read at the faces of its cofibration (Evaluation.v's
    [readback]), each face a stage at which the cofibration holds, as
    [cs1] relates the tubes there; cofibrations that hold at the same
    stages have the same faces (CartesianInterval's [faces_iff]).

    Source: Written here, for the circle's clause of NbePer.v, after the
    cases at [bool] of C2's NbeGlueBool.v (CartesianGlue) and Sterling
    and Angiuli, Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Fig. 10 (p. 21), whose [fhcom] in the circle's
    normalization structure holds the tube and base as elements. The
    laws of [cs1] and of agreement it glues by are NbeS1Agree.v's.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeS1Agree, CartesianCircle.NbeS1Laws,
    CartesianInterval.FacesCanon, CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import FacesCanon.
From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianCircle Require Export NbeS1Agree.
Import ListNotations.

(** * Gluing at the circle *)

(** [c] glues to [e]: at each stage [s], it agrees with a computation
    related to [e]'s shift there. *)
Definition cglues (c e : comp) : Prop := forall s, exists x, cs1 x (comp_shift s e) /\ cagree1 c s x.

Lemma cglues_shift c e s : creg e -> cglues c e -> cglues (comp_shift s c) (comp_shift s e).
Proof.
  intros R G s'; destruct (G (dcomp s' s)) as (x & S & A); exists x; split; [| exact A].
  exact (cs1_comp_eq _ _ _ _ (comp_eq_refl _) (comp_eq_sym _ _ (comp_eq_shift_comp _ _ _ R)) S).
Qed.

(** A regular computation glued to [e] is related to what [e] is
    related to, by induction on [cs1]: its reading at [dvar] is [e]'s,
    and its coherence at a later stage comes from [e]'s there, the
    pairs of its whole shifts by the induction. *)
Lemma cs1_glue e e' : cs1 e e' -> creg e -> cmono e' ->
  forall c, creg c -> cglues c e -> cs1 c e'.
Proof.
  induction 1 as [e e' t He He' Se Se' | e e' r r' a a' He He' Ha Te _ Be _ Le _ Le' _ Ke IHk Ue
    Ke' _ Ue']; intros Re Me' c Rc G; destruct (G dvar) as (x0 & S0 & A0).
  - pose proof (cagree1_crnf _ _ _ t Rc A0 (cs1_crnf_r _ _ _ (cs1_sym _ _ S0) He)) as Hc.
    apply (cs1_nf _ _ t Hc He'); [| exact Se'].
    intros Ht s; destruct (G s) as (x & S & A).
    exact (cagree1_crnf _ _ _ _ Rc A (cs1_crnf_r _ _ _ (cs1_sym _ _ S) (Se Ht s))).
  - destruct (cs1_hcom_inv _ _ _ _ _ S0 He) as (a0 & Hx0 & Ha0 & Tx0 & Bx0 & Lx0).
    destruct (cagree1_chcom _ _ _ _ _ _ Rc A0 Hx0) as (Hc & LT & LB).
    pose proof (cmono_tube_base _ (proj1 Rc)) as (MT & MB).
    pose proof (cmono_tube_base _ (proj1 Re)) as (MTe & MBe).
    pose proof (cmono_tube_base _ Me') as (MT' & MB').
    assert (Na : forall s, ~ Semantics.sat s a0 -> ~ Semantics.sat s a)
      by (intros s N H; apply N, Ha0, H).
    assert (Sa : forall s s', Semantics.sat s' (csubst s a0) <-> Semantics.sat s' (csubst s a))
      by (intros s s'; rewrite !Semantics.sat_csubst; apply Ha0).
    apply (cs1_hcom c e' r r' a0 a' Hc He').
    + intros sigma; rewrite Ha0; apply Ha.
    + intros sigma z Hs; apply (cs1_move_l (comp_shift (dscons z sigma) (chtube x0)));
        [| apply cmono_shift, MT | apply cmono_shift, MT' | apply cle1_shift, LT].
      exact (cs1_trans _ _ _ (Tx0 sigma z Hs) (Te sigma z (proj1 (Ha0 sigma) Hs))).
    + intros sigma; apply (cs1_move_l (comp_shift sigma (chbase x0)));
        [| apply cmono_shift, MB | apply cmono_shift, MB' | apply cle1_shift, LB].
      exact (cs1_trans _ _ _ (Bx0 sigma) (Be sigma)).
    + intros sigma Hs; apply (cs1_cle0 _ _ (Lx0 sigma Hs));
        [apply cmono_shift, MT | apply cmono_shift, MB | apply cle1_shift, LT | apply cle1_shift, LB].
    + exact Le'.
    + intros f f' K; destruct K as [s E | s E Hs | s s' z E Hs Hs' | s s' E Hs].
      * pose proof (IHk _ _ (s1coh_diag e r r' a s E) (creg_shift s _ Re) (cmono_shift s _ MBe)
          _ (creg_shift s _ Rc) (cglues_shift _ _ s Re G)) as D.
        apply (cs1_move_r _ (comp_shift s (chbase x0)));
          [| apply cmono_shift, (proj1 Rc) | apply cmono_shift, MB | apply cle1_shift, LB].
        exact (cs1_trans _ _ _ D (cs1_sym _ _ (Bx0 s))).
      * pose proof (IHk _ _ (s1coh_tube e r r' a s E (proj1 (Ha0 s) Hs)) (creg_shift s _ Re)
          (cmono_shift _ _ MTe) _ (creg_shift s _ Rc) (cglues_shift _ _ s Re G)) as D.
        apply (cs1_move_r _ (comp_shift (dscons (dsubst s r') s) (chtube x0)));
          [| apply cmono_shift, (proj1 Rc) | apply cmono_shift, MT | apply cle1_shift, LT].
        exact (cs1_trans _ _ _ D (cs1_sym _ _ (Tx0 s _ Hs))).
      * destruct (G s) as (x & S & A).
        destruct (Ue s E (Na s Hs)) as (a1 & Hes & Ha1).
        destruct (cs1_hcom_inv _ _ _ _ _ S Hes) as (ax & Hx & Hax & Tx & _ & _).
        destruct (cagree1_chcom _ _ _ _ _ _ Rc A Hx) as (_ & LTs & _).
        assert (Hsx : Semantics.sat s' ax) by (apply Hax, Ha1, Sa, Hs').
        pose proof (Ke _ _ (s1coh_htube e r r' a s s' z E (Na s Hs) (proj1 (Sa s s') Hs'))) as K1.
        assert (Hs0 : Semantics.sat (dcomp s' s) a0) by exact (proj1 (Semantics.sat_csubst _ _ _) Hs').
        apply (cs1_cle0 _ _ (cs1_trans _ _ _ (Tx s' z Hsx) (cs1_trans _ _ _ K1 (cs1_sym _ _ (Tx0 _ z Hs0)))));
          [apply cmono_shift, (cmono_tube_base _ (proj1 (creg_shift s _ Rc))) | apply cmono_shift, MT
          | apply cle1_shift, LTs | apply cle1_shift, LT].
      * destruct (G s) as (x & S & A).
        destruct (Ue s E (Na s Hs)) as (a1 & Hes & Ha1).
        destruct (cs1_hcom_inv _ _ _ _ _ S Hes) as (ax & Hx & _ & _ & Bx & _).
        destruct (cagree1_chcom _ _ _ _ _ _ Rc A Hx) as (_ & _ & LBs).
        pose proof (Ke _ _ (s1coh_hbase e r r' a s s' E (Na s Hs))) as K1.
        apply (cs1_cle0 _ _ (cs1_trans _ _ _ (Bx s') (cs1_trans _ _ _ K1 (cs1_sym _ _ (Bx0 _)))));
          [apply cmono_shift, (cmono_tube_base _ (proj1 (creg_shift s _ Rc))) | apply cmono_shift, MB
          | apply cle1_shift, LBs | apply cle1_shift, LB].
    + intros s E N; destruct (G s) as (x & S & A).
      destruct (Ue s E (Na s N)) as (a1 & Hes & Ha1).
      destruct (cs1_hcom_inv _ _ _ _ _ S Hes) as (ax & Hx & Hax & _).
      destruct (cagree1_chcom _ _ _ _ _ _ Rc A Hx) as (Hcs & _).
      exists ax; split; [exact Hcs |]; intros sigma; rewrite Hax, Ha1; symmetry; apply Sa.
    + exact Ke'.
    + exact Ue'.
Qed.

(** * Reflection, gluing and definedness *)

Lemma crefl_s1 : crefl_at TS1.
Proof.
  intros rho delta c c' _ _ Rc Rc' H.
  split; [exact Rc | split; [exact Rc' |]]; intros sigma.
  destruct (H sigma) as [(e & _ & Ns & N & N') | (_ & _ & P)].
  - apply (cs1_nf _ _ e); try (intros Hs; contradiction); apply crnf_shift;
      [exact Rc | exact (cneu_s1 _ _ _ _ _ (proj1 Rc) N)
      | exact Rc' | exact (cneu_s1 _ _ _ _ _ (proj1 Rc') N')].
  - exact (P dvar).
Qed.

Lemma cglue_s1 : cglue_at TS1.
Proof.
  intros rho delta c d _ _ Rc Hd H.
  destruct Hd as (Rd & _ & Pd).
  split; [exact Rc | split; [exact Rd |]]; intros sigma.
  apply (cs1_glue _ _ (Pd sigma) (creg_shift _ _ Rd) (proj1 (creg_shift _ _ Rd)) _ (creg_shift _ _ Rc)).
  intros s; destruct (H (dcomp s sigma)) as (x & (Rx & _ & Px) & Ax); exists x; split.
  - exact (cs1_comp_eq _ _ _ _ (comp_eq_refl _) (comp_eq_sym _ _ (comp_eq_shift_comp _ _ _ Rd)) (Px dvar)).
  - destruct Ax as [L | (e & N & Nx)]; [left; exact L | right; exists e; split].
    + exact (cneu_s1 _ _ _ _ _ (proj1 Rc) N).
    + exact (cneu_s1 _ _ _ _ _ (proj1 Rx) Nx).
Qed.

Lemma cdef_s1 : cdef_at TS1.
Proof.
  intros rho delta c c' _ _ (Rc & _ & P) sigma.
  destruct (cs1_def _ _ (P sigma)) as (m & D); exists m; intros E; apply D.
  pose proof (creg_rle c m _ _ Rc (dcomp_id_l sigma)) as L; rewrite E in L.
  exact (rle_bot_inv _ L).
Qed.

(** * Readback *)

(** [rbs1 c t]: from some fuel on, every value above [c]'s reads back
    to [t] at the circle, under any environment and stage. *)
Definition rbs1 (c : comp) (t : tm) : Prop :=
  exists m0, forall m, m0 <= m -> forall rho delta v, vle (c m) v ->
    readback m TS1 rho delta v = Some t.

Lemma rbs1_nf c t : crnf c t -> rbs1 c t.
Proof.
  intros (m0 & E); exists (S m0); intros [| n] Hn rho delta v V; [lia |].
  pose proof (V dvar) as V0; rewrite (E (S n) ltac:(lia)) in V0; simpl in V0.
  simpl; rewrite V0; reflexivity.
Qed.

(** Below a stuck composition at a later fuel are the tube and base of
    the readings at earlier fuels. *)
Lemma tube_le c m m' r r' a t u : cmono c -> m <= m' -> c m' dvar = RHcom r r' a t u ->
  vle (chtube c m) t /\ vle (chbase c m) u.
Proof.
  intros M Hm E; destruct (vle_tube_base _ _ (M _ _ Hm dvar)) as (Ht & Hu).
  rewrite E in Ht, Hu; split; intros s; [apply Ht | apply Hu].
Qed.

(** The tubes of two families, read back alike at each face, give one
    system at every fuel from some fuel on. *)
Lemma rsys_rbs1 (F : list eqn) (X X' : eqn -> comp) :
  (forall e, In e F -> exists T, rbs1 (X e) T /\ rbs1 (X' e) T) ->
  exists S m0,
    (forall m, m0 <= m -> forall rho delta (f : eqn -> val), (forall e, In e F -> vle (X e m) (f e)) ->
       rsys F (fun e => readback m TS1 rho delta (f e)) = Some S) /\
    (forall m, m0 <= m -> forall rho delta (f : eqn -> val), (forall e, In e F -> vle (X' e m) (f e)) ->
       rsys F (fun e => readback m TS1 rho delta (f e)) = Some S).
Proof.
  induction F as [| e F IH]; intros H.
  - exists abort, 0; split; intros; reflexivity.
  - destruct (H e (or_introl eq_refl)) as (T & (m1 & H1) & (m2 & H2)).
    destruct IH as (S & m3 & H3 & H3'); [intros e' He'; apply H; right; exact He' |].
    exists (tsplit (cshift (eqc e)) T (cshift (disj F)) S), (Nat.max m1 (Nat.max m2 m3)).
    split; intros m Hm rho delta f Hf; simpl.
    + rewrite (H1 m ltac:(lia) rho delta (f e) (Hf e (or_introl eq_refl))).
      rewrite (H3 m ltac:(lia) rho delta f (fun e' He' => Hf e' (or_intror He'))); reflexivity.
    + rewrite (H2 m ltac:(lia) rho delta (f e) (Hf e (or_introl eq_refl))).
      rewrite (H3' m ltac:(lia) rho delta f (fun e' He' => Hf e' (or_intror He'))); reflexivity.
Qed.

Lemma cs1_rb c c' : cs1 c c' -> cmono c -> cmono c' -> exists t, rbs1 c t /\ rbs1 c' t.
Proof.
  induction 1 as [c c' t Hc Hc' _ _ | c c' r r' a a' Hc Hc' Ha _ IHt _ IHb _ _ _ _ _ _ _ _ _ _];
    intros M M'.
  - exists t; split; apply rbs1_nf; assumption.
  - destruct (cmono_tube_base _ M) as (Mt & Mb), (cmono_tube_base _ M') as (Mt' & Mb').
    assert (HF : forall e, In e (faces a) -> exists T,
      rbs1 (comp_shift (dup (face_mgu e)) (chtube c)) T /\
      rbs1 (comp_shift (dup (face_mgu e)) (chtube c')) T).
    { intros e He; apply (IHt (dcomp dshift (face_mgu e)) (dvar 0));
        [| apply cmono_shift, Mt | apply cmono_shift, Mt'].
      apply Semantics.sat_mono, face_mgu_sat_cof, He. }
    destruct (rsys_rbs1 _ _ _ HF) as (Sy & m1 & H1 & H1').
    destruct (IHb dvar (cmono_shift _ _ Mb) (cmono_shift _ _ Mb')) as (b & (m2 & H2) & (m3 & H3)).
    destruct Hc as (m4 & E), Hc' as (m5 & E').
    pose proof (faces_iff _ _ Ha) as FE.
    exists (com TS1 r r' (disj (faces a)) Sy b); split.
    + exists (S (Nat.max m1 (Nat.max m2 m4))); intros [| n] Hn rho delta v V; [lia |].
      destruct (E (S n) ltac:(lia)) as (t & u & Et).
      pose proof (V dvar) as V0; rewrite Et in V0.
      destruct (rle_hcom_inv _ _ _ _ _ _ V0) as (t' & u' & Ev & Vt & Vu).
      destruct (tube_le c n (S n) _ _ _ _ _ M ltac:(lia) Et) as (Lt & Lb).
      assert (R1 : rsys (faces a) (fun e => readback n TS1 rho delta (vshift (dup (face_mgu e)) t'))
                   = Some Sy)
        by exact (H1 n ltac:(lia) rho delta (fun e => vshift (dup (face_mgu e)) t')
                    (fun e _ => vle_shift _ _ _ (vle_trans _ _ _ Lt Vt))).
      assert (R2 : readback n TS1 rho delta u' = Some b)
        by exact (H2 n ltac:(lia) rho delta u' (vle_trans _ _ _ Lb Vu)).
      simpl; rewrite Ev, R1, R2; reflexivity.
    + exists (S (Nat.max m1 (Nat.max m3 m5))); intros [| n] Hn rho delta v V; [lia |].
      destruct (E' (S n) ltac:(lia)) as (t & u & Et).
      pose proof (V dvar) as V0; rewrite Et in V0.
      destruct (rle_hcom_inv _ _ _ _ _ _ V0) as (t' & u' & Ev & Vt & Vu).
      destruct (tube_le c' n (S n) _ _ _ _ _ M' ltac:(lia) Et) as (Lt & Lb).
      assert (R1 : rsys (faces a) (fun e => readback n TS1 rho delta (vshift (dup (face_mgu e)) t'))
                   = Some Sy)
        by exact (H1' n ltac:(lia) rho delta (fun e => vshift (dup (face_mgu e)) t')
                    (fun e _ => vle_shift _ _ _ (vle_trans _ _ _ Lt Vt))).
      assert (R2 : readback n TS1 rho delta u' = Some b)
        by exact (H3 n ltac:(lia) rho delta u' (vle_trans _ _ _ Lb Vu)).
      simpl; rewrite Ev, <- FE, R1, R2; reflexivity.
Qed.

Lemma crb_s1 : crb_at TS1.
Proof.
  apply crb_at_head; intros rho delta A' rho' delta' c c' Hh _ _ T (Rc & Rc' & P).
  pose proof (cteq_s1_head _ _ _ _ _ T) as EA; rewrite Hh in EA; subst A'.
  destruct (cs1_rb c c' (P dvar) (proj1 Rc) (proj1 Rc')) as (t & (m & H) & (m' & H')).
  exists t; split; [exists m; apply (H m (le_n m)) | exists m'; apply (H' m' (le_n m'))];
    apply vle_refl.
Qed.
