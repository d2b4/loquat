(** Reflection and reification for C4's gluing family (GluingReflectBase.v)
    at a Glue type off its cofibration, given them at its parts. Reflection of
    a neutral: its [unglue] is the neutral [unglue] readback writes
    ([no_unglue]), reflected at the base, whose parts' normal forms read
    the equivalence's, which the clause holds ([gglue_parts_nf]). Reification: at the
    faces of the cofibration the term is glued at [T], at the base its
    [unglue] is glued ([gl_unglue]), and the model's readback gives the [glue]
    ([nf_glue]). Part (n4c5d) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingReflection.v (CartesianCircle),
    whose cases at Glue types it restates over the clauses of GluingClauses.v.
    Departures: the equivalence's normal form is the clause's, and the
    model's relation at it is read from the derivation at the Glue type; and
    the readback of a term
    is read through the model's ([crb_glue_off], [crb_unique]), not inverted,
    since a computation's readings are by fuel.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingTieGlue,
    CartesianUniverses.GluingReflectPath,
    CartesianUniverses.GluingUnglue, CartesianUniverses.NbeKanElLeft,
    CartesianUniverses.NbeNeUnglue, CartesianInterval.Decision, CartesianInterval.Faces,
    CartesianInterval.FacesCanon, CartesianInterval.StageDecisions, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat Lia.
From Loquat.CartesianInterval Require Import Decision Faces FacesCanon StageDecisions.
From Loquat.CartesianUniverses Require Export GluingReflectPath GluingUnglue.
From Loquat.CartesianUniverses Require Import GluingTieGlue NbeKanElLeft NbeNeUnglue.
Import ListNotations.

(** * The equivalence *)

(** The relation at a Glue type off its cofibration holds its equivalence's
    relation, at every stage where the cofibration holds. *)
Lemma cper_glue_equiv a T f B rho delta c c' s : cereg rho -> decide [] (csubst delta a) = false ->
  cper (TGlue a T f B) rho delta c c' -> decide [] (csubst (dcomp s delta) a) = true ->
  cper (equiv T B) (cenv_shift s rho) (dcomp s delta) (ceval f (cenv_shift s rho) (dcomp s delta))
    (ceval f (cenv_shift s rho) (dcomp s delta)).
Proof.
  intros _ Hoff (l & R & D & _) Hs.
  inversion D as [| | | | | | ? ? ? ? ? ? ? ? ? ? ? ? RB0 RB RT RT2 ? RE _ _ _ _ _ _ _ _ _ _ _ _ _ HE HF
                 | | | | | ]; subst; try congruence.
  exists l, (RE s); split; [exact (HE s Hs) | exact (HF s Hs)].
Qed.

(** The relation at a Glue type off its cofibration, read from itself. *)
Lemma cper_glue_off_parts a T f B rho delta c c' : cereg rho -> decide [] (csubst delta a) = false ->
  cper (TGlue a T f B) rho delta c c' -> creg c /\ creg c' /\
    cper B rho delta (cunglue a rho delta (ceval f rho delta) c)
      (cunglue a rho delta (ceval f rho delta) c') /\
    forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
      cper T (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma c) (comp_shift sigma c').
Proof.
  intros Gr Hoff Hc; pose proof Hc as (l & R & D & _).
  exact (proj1 (cper_glue_off_iff _ _ _ _ _ _ _ _ _ _ Gr Hoff D) Hc).
Qed.

(** * The case at a Glue type *)

Lemma grr_glue l a T f B rho delta PB EB PT ET PF EF : cereg rho -> decide [] (csubst delta a) = false ->
  (forall s, glu l B (cenv_shift s rho) (dcomp s delta) (PB s) (EB s)) ->
  (forall s, decide [] (csubst (dcomp s delta) a) = true ->
     glu l T (cenv_shift s rho) (dcomp s delta) (PT s) (ET s)) ->
  (forall s, decide [] (csubst (dcomp s delta) a) = true ->
     glu l (equiv T B) (cenv_shift s rho) (dcomp s delta) (PF s) (EF s)) ->
  (forall s, grr B (cenv_shift s rho) (dcomp s delta) (PB s) (EB s)) ->
  (forall s, decide [] (csubst (dcomp s delta) a) = true ->
     grr T (cenv_shift s rho) (dcomp s delta) (PT s) (ET s)) ->
  grr (TGlue a T f B) rho delta (gglue_ty a T f B rho delta PB PT EF) (gglue_tm a T f B rho delta PB EB PT EF).
Proof.
  intros Gr Hoff HB HT HF RB RT.
  assert (Gs := fun s => cereg_shift s _ Gr).
  assert (Ce := ceenv_sym _ _ (ceenv_shift_dvar _ Gr)).
  assert (Sd := seq_sym _ _ (dcomp_id_l delta)).
  split.
  - intros Gamma X u e c (Ht & a' & T' & f' & B' & EX & Pa) He Hc Hq.
    pose proof (proj1 (cper_reg _ _ _ _ _ Hc)) as Rc.
    destruct (gglue_parts_nf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Hoff HB HT
      (tyof_conv _ _ _ _ _ _ Ht EX) Pa) as (S' & s & X' & _ & Ng & Nb).
    destruct (ccanon_entails _ _ (proj1 Pa) (proj1 (proj2 Pa)) Hoff) as [H1 H2].
    split; [exact (conj Rc (conj (ne_of_typed _ _ _ _ He) Ht)) |].
    exists a', T', f', B'; split; [exact EX | split; [exact Pa |]].
    destruct Rc as [Mc _].
    destruct (cper_glue_off_parts _ _ _ _ _ _ _ _ Gr Hoff Hc) as (_ & _ & Cu & _).
    pose proof (proj1 (proj2 (proj2 Pa)) dvar) as Pb; rewrite dctx_id, ty_dsubst_id in Pb.
    refine (proj1 (RB dvar) _ _ _ (unglue (ccanon (csubst delta a)) abort e) _ Pb
      (no_unglue _ _ _ _ _ _ _ _ _ _ _ _ (ne_of_ty _ _ _ _ _ He EX) Ng Nb H1 H2)
      (cper_eenv _ _ _ _ _ _ _ Gr (Gs dvar) Ce Sd Cu) _).
    assert (Hd : decide [] (csubst (dcomp dvar delta) a) = false) by (rewrite (csubst_ext _ _ a (dcomp_id_l delta)); exact Hoff).
    refine (rcof_trans _ _ _ (rcof_cunglue_off _ _ _ _ _ _ Mc Hd) _).
    refine (rcof_trans _ _ _ (rcof_vunglue _ _ (fun m m' Hm => Mc _ _ Hm dvar) _ Hq) _).
    + intros m m' Hm; apply reflect_le; [exact Hm | intros k; apply (cereg_mono _ Gr); lia | apply seq_refl].
    + refine (rcof_trans _ _ _ (rcof_unglue_reflect _ _ _ _ _ _ e (cereg_mono _ Gr) Hoff) _).
      apply rcof_req; intros m; apply req_reflect; [intros k s0; exact (Ce k m s0) | exact Sd].
  - intros l' Gamma X u c t ((Rc & Tu & Ht) & a' & T' & f' & B' & EX & Pa & Hun) Gc Hy Hc Hd.
    pose proof (fun s => cper_glue_equiv _ _ _ _ _ _ _ _ s Gr Hoff Hc) as Hcf.
    destruct (gglue_parts_nf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Hoff HB HT
      (tyof_conv _ _ _ _ _ _ Ht EX) Pa) as (S' & s0 & X' & _ & Ng & Nb).
    set (k := Nat.max l l').
    assert (HBk := fun s => glu_cumu l k _ _ _ _ _ (Nat.le_max_l l l') (HB s)).
    assert (HTk := fun s Hs => glu_cumu l k _ _ _ _ _ (Nat.le_max_l l l') (HT s Hs)).
    assert (HFk := fun s Hs => glu_cumu l k _ _ _ _ _ (Nat.le_max_l l l') (HF s Hs)).
    pose proof (gl_cumu l' k _ _ _ _ _ _ _ (Nat.le_max_r l l') Gc) as Gk.
    destruct (cper_glue_off_parts _ _ _ _ _ _ _ _ Gr Hoff Hc) as (_ & _ & Cu & Ct).
    pose proof (gl_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr HBk HTk HFk Hcf Hc EX Pa Gk Hy) as Gu.
    destruct (cper_crb_self _ _ _ _ Gr Cu) as (b & Cb).
    pose proof (creg_unglue a rho delta _ _ (creg_eval f _ delta Gr) Rc) as Ru.
    assert (Hg : forall s, decide [] (csubst (dcomp s delta) a) = true ->
      gtie (dctx s Gamma) (ty_dsubst s (TPi T' (ty_ren S B'))) (tm_dsubst s (fst f'))
        (cfst (ceval f (cenv_shift s rho) (dcomp s delta)))).
    { intros s Hs; exact (proj2 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Pa)) s Hs))))). }
    pose proof (gtie_unglue _ _ _ _ _ _ _ _ _ _ _ _ Gr Rc EX (proj1 Pa) (proj1 (proj2 Pa)) Hg Hy) as Yu.
    pose proof (proj2 (RB dvar) k _ _ _ _ b Hun (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gr (Gs dvar) Ce Sd Ru (comp_eq_refl _) Gu) Yu
      (cper_eenv _ _ _ _ _ _ _ Gr (Gs dvar) Ce Sd Cu) (crb_move _ _ _ _ _ _ _ _ Ce Sd (comp_eq_refl _) Cb)) as Nu.
    assert (Hfc : forall e, In e (faces (csubst delta a)) -> decide [] (csubst (dcomp (face_mgu e) delta) a) = true)
      by (intros e He; exact (proj2 (decide_stage_sat _ _ _) (face_mgu_sat_cof _ _ He))).
    destruct (crbsys_agree T rho delta T rho delta c c (faces (csubst delta a)) Gr Gr Rc Rc) as (s & Cs & _).
    { intros e He; destruct (cper_crb_self _ _ _ _ (Gs _) (Ct _ (Hfc e He))) as (n & Hn); exists n; exact (conj Hn Hn). }
    rewrite (crb_unique _ _ _ _ _ _ (cereg_mono _ Gr) (proj1 Rc) Hd (crb_glue_off _ _ _ _ _ _ _ _ _ Gr Rc Hoff Cs Cb)).
    refine (nf_of_ty _ _ _ _ _ _ (TE_sym _ _ _ _ EX)).
    refine (nf_glue _ _ _ _ _ _ _ _ _ _ _ _ (T_conv _ _ _ _ _ Tu EX) Ng Nb _ Nu).
    destruct Cs as (m & Es).
    refine (rbsys_nfsys _ _ _ _ _ _ (faces_proper _) _ Es).
    intros e n He En.
    pose proof (gl_glue_part _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Rc (proj1 Pa) (proj1 (proj2 Pa)) EX (Hfc e He) Gk) as Ge.
    pose proof (gl_self _ _ _ _ _ _ _ _ _ _ _ (Gs _) (creg_shift _ _ Rc) (HTk _ (Hfc e He)) Ge) as Ee.
    exact (proj2 (RT _ (Hfc e He)) k _ _ _ _ n Ee Ge
      (gtie_glue_part _ _ _ _ _ _ _ _ _ _ _ Rc (proj1 Pa) (proj1 (proj2 Pa)) EX (Hfc e He) Hy) (Ct _ (Hfc e He)) (ex_intro _ m En)).
Qed.

(** * Examples *)

(** The parts of a Glue type whose cofibration holds nowhere ask nothing at
    its faces: no stage's decision holds. *)
Example gglue_parts_bot T f B rho delta PB PT EF Gamma a' T' f' B' :
  entails [a'] (csubst delta (ceq d0 d1)) -> entails [csubst delta (ceq d0 d1)] a' ->
  (forall sigma, PB sigma (dctx sigma Gamma) (ty_dsubst sigma B')) ->
  gglue_parts (ceq d0 d1) T f B rho delta PB PT EF Gamma a' T' f' B'.
Proof. intros H1 H2 Hb; refine (conj H1 (conj H2 (conj Hb _))); intros s Hs; cbn in Hs; discriminate. Qed.
