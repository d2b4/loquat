(** The circle's cases of reflection, gluing, readback and definedness
    in C3's completeness model (NbeGlue.v's statements): at the circle,
    [cper] asks [cs1] (NbePer.v), and reflection reads a neutral as a
    normal form, so a computation that reads the same neutral as
    another is related to it, and one that agrees at each stage with a
    related computation is related to what that one is related to.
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
    normalization structure holds the tube and base as elements.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeGlue, CartesianCircle.NbeS1Laws,
    CartesianInterval.Faces, CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianCircle Require Export NbeGlue.
Import ListNotations.

(** * Readings at pointwise equal stages *)

Lemma creg_rle c m sigma sigma' : creg c -> seq sigma sigma' -> rle (c m sigma) (c m sigma').
Proof. intros (_ & R) Hs; exact (proj1 (rrel_req _ _ (R m sigma sigma' Hs))). Qed.

Lemma creg_nf c m sigma sigma' t : creg c -> seq sigma sigma' -> c m sigma = RNf t ->
  c m sigma' = RNf t.
Proof. intros R Hs E; pose proof (creg_rle c m _ _ R Hs) as L; rewrite E in L; exact L. Qed.

Lemma rle_bot_inv a : rle a RBot -> a = RBot.
Proof. destruct a; simpl; try discriminate; try contradiction; reflexivity. Qed.

(** * Neutrals at the circle *)

Lemma cteq_s1_head rho delta A1 rho1 delta1 :
  cteq TS1 rho delta A1 rho1 delta1 -> ty_head A1 delta1 = TS1.
Proof. simpl; destruct (ty_head A1 delta1); try contradiction; reflexivity. Qed.

(** Reflection at the circle reads the neutral as a normal form, so a
    neutral reading at the circle is that normal form from some fuel
    on. *)
Lemma cneu_s1 rho delta c sigma e : cmono c -> cneu TS1 rho delta c sigma e ->
  exists m0, forall m, m0 <= m -> c m sigma = RNf e.
Proof.
  intros M (A1 & rho1 & delta1 & _ & T & _ & L).
  destruct (L 0) as (m0 & H); rewrite rreflect_head, (cteq_s1_head _ _ _ _ _ T) in H.
  exists m0; intros m Hm; pose proof (M _ _ Hm sigma) as Mm; simpl in H; rewrite H in Mm.
  exact Mm.
Qed.

Lemma crnf_shift c sigma e : creg c -> (exists m0, forall m, m0 <= m -> c m sigma = RNf e) ->
  crnf (comp_shift sigma c) e.
Proof.
  intros R (m0 & E); exists m0; intros m Hm.
  exact (creg_nf c m sigma _ e R (seq_sym _ _ (dcomp_id_l sigma)) (E m Hm)).
Qed.

Lemma cs1_crnf_r c c' t : cs1 c c' -> crnf c t -> crnf c' t.
Proof.
  intros S; destruct S as [c c' t' Ht Ht' | c c' r r' a a' Hh]; intros C.
  - rewrite (crnf_unique _ _ _ C Ht); exact Ht'.
  - exfalso; exact (crnf_chcom _ _ _ _ _ C Hh).
Qed.

Lemma cs1_def c c' : cs1 c c' -> exists m, c m dvar <> RBot.
Proof.
  intros S; destruct S as [c c' t (m & E) _ | c c' r r' a a' (m & E) _ _ _ _ _ _]; exists m.
  - rewrite (E m (le_n m)); discriminate.
  - destruct (E m (le_n m)) as (t & u & ->); discriminate.
Qed.

(** * Reflection, gluing and definedness *)

Lemma crefl_s1 : crefl_at TS1.
Proof.
  intros rho delta c c' _ _ Rc Rc' H.
  split; [exact Rc | split; [exact Rc' |]]; intros sigma.
  destruct (H sigma) as [(e & _ & N & N') | (_ & _ & P)].
  - apply (cs1_nf _ _ e); apply crnf_shift;
      [exact Rc | exact (cneu_s1 _ _ _ _ _ (proj1 Rc) N)
      | exact Rc' | exact (cneu_s1 _ _ _ _ _ (proj1 Rc') N')].
  - exact (P dvar).
Qed.

Lemma cglue_s1 : cglue_at TS1.
Proof.
  intros rho delta c d _ _ Rc Hd H.
  destruct Hd as (Rd & _ & _).
  split; [exact Rc | split; [exact Rd |]]; intros sigma.
  destruct (H sigma) as (x & (Rx & _ & Px) & Ax).
  assert (S : cs1 x (comp_shift sigma d)) by exact (Px dvar).
  destruct Ax as [(_ & L) | (e & N & Nx)].
  - apply (cs1_cle0 _ _ S).
    + intros m m' Hm; exact (proj1 Rc _ _ Hm _).
    + intros m m' Hm; exact (proj1 Rd _ _ Hm _).
    + intros m; destruct (L m) as (m' & Lm); exists m'.
      eapply rle_trans; [exact Lm | exact (creg_rle c m' sigma _ Rc (seq_sym _ _ (dcomp_id_l sigma)))].
    + intros m; exists m; apply rle_refl.
  - destruct (cneu_s1 _ _ _ _ _ (proj1 Rx) Nx) as (m0 & Ex).
    apply (cs1_nf _ _ e); [apply crnf_shift; [exact Rc | exact (cneu_s1 _ _ _ _ _ (proj1 Rc) N)] |].
    apply (cs1_crnf_r _ _ _ S); exists m0; exact Ex.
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
  induction 1 as [c c' t Hc Hc' | c c' r r' a a' Hc Hc' Ha _ IHt _ IHb _ _ _ _]; intros M M'.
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
