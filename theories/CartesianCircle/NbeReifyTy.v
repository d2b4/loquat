(** Type readback in C3's completeness model at every type: equal type
    closures read back to one normal type, at some fuel ([crbty_rel]),
    by induction on the type from its cases (NbeReifyTyCases.v), with
    the right closure taken at its head (NbeGlue.v). Equal Glue
    closures off their cofibration share their cofibration's faces and
    base (NbeGlueGlue.v's [ccanon_agree]), and their equivalences read
    back alike at those faces (NbePer.v's [ceqv]); the circle reads
    back as itself.

    Source: Written here, following C2's NbeReifyTy.v (CartesianGlue),
    with the circle's case. C2's file is written here, following C1c's
    NbeReify.v (CartesianPiSigma), its type readback, which follows
    Abel, Normalization by Evaluation: Dependent Types and
    Impredicativity, habilitation thesis, LMU München, §4.5
    (pp. 47–48). Split from NbeReify.v.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeReifyTyCases,
    CartesianInterval.Decision, CartesianInterval.FacesCanon,
    CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision FacesCanon Semantics.
From Loquat.CartesianCircle Require Export NbeReifyTyCases.
Import ListNotations.

(** * At every type *)

(** Type readback need only be shown at the head of the closure. *)
Lemma crbty_head A rho delta X : cereg rho ->
  crbty (ty_head A delta) rho delta X -> crbty A rho delta X.
Proof.
  intros Gr; induction A; simpl; try exact (fun H => H).
  destruct (decide [] (csubst delta c)) eqn:E; [| exact (fun H => H)].
  intros H; exact (crbty_glue_on _ _ _ _ _ _ _ Gr E (IHA1 H)).
Qed.

(** Equal type closures read back alike. *)
Theorem crbty_rel A : forall rho delta A' rho' delta', cereg rho -> cereg rho' ->
  cteq A rho delta A' rho' delta' -> exists T, crbty A rho delta T /\ crbty A' rho' delta' T.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB |];
    intros rho delta A0 rho' delta' Gr Gr' T0;
    enough (H : exists X, crbty _ rho delta X /\ crbty (ty_head A0 delta') rho' delta' X)
      by (destruct H as (X & H1 & H2); exists X; split;
          [exact H1 | exact (crbty_head _ _ _ _ Gr' H2)]);
    pose proof (proj1 (cteq_head_r _ _ _ _ _ _) T0) as T1; clear T0;
    pose proof (ty_head_idem A0 delta') as Hh;
    destruct (ty_head A0 delta') as [| A' B' | A' B' | A' a0' a1' | a' T' f' B' |];
    simpl in T1, Hh; try rewrite Hh in T1; try contradiction.
  (* A Glue type: its [T] where its cofibration holds, else its base. *)
  5-10: destruct (decide [] (csubst delta a)) eqn:E;
    [destruct (IHT _ _ _ _ _ Gr Gr' T1) as (X & HX & HX');
     exists X; split; [exact (crbty_glue_on _ _ _ _ _ _ _ Gr E HX) | exact HX'] |];
    try contradiction.
  - exists TBool; split; exists 1; reflexivity.
  - destruct (IHA rho delta A' rho' delta' Gr Gr') as (TA & HA & HA').
    { refine (cteq_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                (cteq_pi_dom _ _ _ _ _ _ _ _ (fun n => n) Gr Gr' T1)); cregs;
        first [apply ceenv_ren_id | apply seq_refl]. }
    destruct T1 as (T1 & T2).
    assert (G1 : cereg (cenv_ren S (cenv_shift dvar rho))) by cregs.
    assert (G1' : cereg (cenv_ren S (cenv_shift dvar rho'))) by cregs.
    pose proof (cvar_rel _ _ _ _ _ _ (crefl A) G1 G1' (T1 S dvar)) as Hx.
    destruct (IHB _ _ _ _ _ (cereg_ccons _ _ (creg_cvar _ _ _ G1) G1)
                (cereg_ccons _ _ (creg_cvar _ _ _ G1') G1') (T2 S dvar _ _ Hx))
      as (TB & HB & HB').
    exists (TPi TA TB); split; apply crbty_pi; assumption.
  - destruct T1 as (T0 & _ & T1 & T2).
    destruct (IHA rho delta A' rho' delta' Gr Gr' T0) as (TA & HA & HA').
    assert (G1 : cereg (cenv_ren S (cenv_shift dvar rho))) by cregs.
    assert (G1' : cereg (cenv_ren S (cenv_shift dvar rho'))) by cregs.
    pose proof (cvar_rel _ _ _ _ _ _ (crefl A) G1 G1' (T1 S dvar)) as Hx.
    destruct (IHB _ _ _ _ _ (cereg_ccons _ _ (creg_cvar _ _ _ G1) G1)
                (cereg_ccons _ _ (creg_cvar _ _ _ G1') G1') (T2 S dvar _ _ Hx))
      as (TB & HB & HB').
    exists (TSigma TA TB); split; apply crbty_sigma; assumption.
  - destruct T1 as (L & T0 & T1 & E0 & E1).
    destruct (IHA _ _ _ _ _ (cereg_shift _ _ Gr) (cereg_shift _ _ Gr') (L dshift (dvar 0)))
      as (TL & HL & HL').
    destruct (crb_rel A _ _ _ _ _ _ _ Gr Gr' T0 E0) as (t0 & H0 & H0').
    destruct (crb_rel A _ _ _ _ _ _ _ Gr Gr' T1 E1) as (t1 & H1 & H1').
    exists (TPath TL t0 t1); split; apply crbty_path; assumption.
  - (* Off the cofibration: [T] and the equivalences at its faces, where
       the closures relate their [T]s and read their equivalences alike
       ([ceqv]), and the base. *)
    pose proof (ty_head_off (TGlue a' T' f' B') delta' a' T' f' B' Hh) as E'.
    destruct T1 as (D & TB & _ & TT & _ & _ & _ & _ & _ & _ & Q).
    destruct (IHB _ _ _ _ _ Gr Gr' TB) as (X & HX & HX').
    assert (Ee : forall e, In e (faces (csubst delta a)) ->
                 decide [] (csubst (dcomp (face_mgu e) delta) a) = true)
      by (intros e He; exact (proj2 (decide_stage_sat _ _ _) (face_mgu_sat_cof _ _ He))).
    destruct (crbtys_agree T rho delta T' rho' delta' (faces (csubst delta a)) Gr Gr')
      as (S' & HS & HS').
    { intros e He. exact (IHT _ _ _ _ _ (cereg_shift _ _ Gr) (cereg_shift _ _ Gr') (TT _ (Ee e He))). }
    destruct (crbeqv_agree T B f rho delta T' B' f' rho' delta' (faces (csubst delta a)) Gr Gr')
      as (s & Hs & Hs').
    { intros e He. destruct (Q (fun n => n) (face_mgu e) (Ee e He)) as (t & Q1 & Q2).
      exists t; split; [revert Q1 | revert Q2]; apply crbe_ext;
        first [apply ceenv_ren_id | apply seq_refl
              | apply comp_eq_eval; [apply ceenv_ren_id | apply seq_refl]]. }
    exists (TGlue (ccanon (csubst delta a)) S' s X); split;
      [| rewrite (ccanon_agree _ _ _ _ D); rewrite (faces_agree _ _ _ _ D) in HS', Hs'];
      apply crbty_glue_off; assumption.
  - exists TS1; split; exists 1; reflexivity.
Qed.
