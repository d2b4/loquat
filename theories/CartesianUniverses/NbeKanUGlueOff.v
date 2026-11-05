(** The Kan clause at a [com_u] code where its cofibration fails,
    against a Glue type off its cofibration, in C4's completeness model
    (C4's Norm, part (n3d8h2c3c), docs/plans/c4-norm.md). Off its
    cofibration a Glue code reads its Glue type (NbeGlueReadings.v's
    [ccode_cglue_off_eq]) under an environment cofinal with its own, so
    every closure related to the code's by [clsame] is related to the
    Glue type's, and [ucl]'s abstraction moves to that type's
    ([ckan_rel_abs_same]). That abstraction is a Glue type whose [T]
    and [B] are decodings of slots, each slot computing, at every point
    of the line, cofinally with its part (NbeAbsSlots.v's
    [cabs_com_el]); so where the parts are codes related at [TU j],
    the slots are too ([slot_univ]), and NbeKanGlueEl.v's
    [ckan_at_glue_el] gives the predicate ([ucl_glue],
    [ucl_glue_off]). [com_u]'s bundle relates its base at [TU j], and
    its part where the cofibration holds ([cuhyps_ucl_glue_off]).

    Source: Written here, following NbeNeLayers.v's [nlay_el_abs] for
    the move to the abstraction; C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanGlueEl,
    CartesianUniverses.NbeKanSame, CartesianUniverses.NbeKanRel,
    CartesianUniverses.NbeAbsSlots, CartesianUniverses.NbeGlueReadings,
    CartesianUniverses.NbeKanUCong, CartesianUniverses.NbeKanCoeEquivPair,
    CartesianUniverses.NbeKanCof, CartesianUniverses.NbeComEl,
    CartesianUniverses.NbeKanU, CartesianUniverses.NbeCofReadings,
    CartesianUniverses.NbeKanLeftSubst, CartesianUniverses.ComU,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeKanGlueEl.
From Loquat.CartesianUniverses Require Import NbeKanSame NbeKanRel NbeAbsSlots NbeGlueReadings NbeKanUCong
  NbeKanCoeEquivPair NbeKanCof NbeComEl NbeKanU NbeCofReadings NbeKanLeftSubst ComU.
Import ListNotations.

(** [ucl_glue j c]: [ucl]'s predicate at [c] against the Glue types
    off their cofibrations at the line's identity stage. *)
Definition ucl_glue (j : nat) (c : comp) : Prop :=
  forall A1 delta1, ccode c dvar A1 delta1 ->
  forall A2 rho2 delta2, clsame A1 (ccode_env c dvar) delta1 A2 rho2 delta2 ->
  forall u v a' T' f' B' rho', creg u -> creg v -> cereg rho' -> decide [] (csubst (dup dvar) a') = false ->
  ckan_rel (teq j) (ty_abs [] 2 (ty_dsubst delta2 A2)) (TGlue a' T' f' B')
    (abs_env u v (ty_parts [] (ty_dsubst delta2 A2)) rho2) rho' dvar.

(** * A Glue code off its cofibration *)

Section GlueOff.

Variables (j : nat) (cf : cof) (P F w : tm) (rho : cenv) (delta : stage).
Hypothesis G : cereg rho.
Hypothesis Ed : decide [] (csubst delta cf) = false.
Hypothesis HB : forall s, exists c, cper (TU j) rho delta (ceval w (cenv_shift s rho) (dcomp s delta)) c.
Hypothesis HP : forall s, decide [] (csubst (dcomp s delta) cf) = true ->
  exists c, cper (TU j) rho delta (ceval P (cenv_shift s rho) (dcomp s delta)) c.

Let X := ceval (cglue cf P F w) rho delta.
Let A := TGlue cf (TEl P) F (TEl w).

(** The code's closure at the identity stage is related to the Glue
    type's. *)
Lemma clsame_glue_off : forall A1 delta1, ccode X dvar A1 delta1 ->
  clsame A rho delta A1 (ccode_env X dvar) delta1.
Proof.
  intros A1 delta1 Hc.
  assert (Ed0 : decide [] (csubst (dcomp dvar delta) cf) = false)
    by (rewrite (decide_seq cf _ _ (dcomp_id_l delta)); exact Ed).
  destruct (ccode_cglue_off_eq _ _ _ _ _ _ _ _ _ Ed0 Hc) as (-> & ->).
  apply (clsame_trans _ _ _ A (cenv_shift dvar rho) (dcomp dvar delta)).
  - apply clsame_eq; [exact G | apply cereg_shift, G | exact (ceenv_sym _ _ (ceenv_shift_id _ G)) |].
    exact (seq_sym _ _ (dcomp_id_l delta)).
  - apply clsame_cof; [apply cereg_shift, G | apply cereg_code, creg_eval, G | | apply seq_refl].
    exact (cenv_cof_sym _ _ (cenv_cof_cglue_off _ _ _ _ _ _ G _ Ed0)).
Qed.

(** A slot computing cofinally with a part related at [TU j] at the
    point is related at [TU j]. *)
Lemma slot_univ (t : tm) k E sigma x :
  ccof (ceval (tslot [] k) (cenv_shift sigma E) (dscons x sigma))
    (ceval (tm_dsubst delta t) (cenv_shift (dscons x sigma) rho) (dscons x sigma)) ->
  cereg E ->
  (exists c, cper (TU j) rho delta (ceval t (cenv_shift (dscons x sigma) rho) (dcomp (dscons x sigma) delta)) c) ->
  exists c, cper (TU j) E dvar (ceval (tslot [] k) (cenv_shift sigma E) (dscons x (dcomp sigma dvar))) c.
Proof.
  intros C GE (c0 & H0).
  pose proof (cereg_shift (dscons x sigma) _ G) as Gs.
  pose proof (cereg_shift sigma _ GE) as GEs.
  pose proof (cper_refl _ _ _ _ _ G (cper_l_sim _ _ _ _ _ _ G (creg_eval _ _ _ Gs) (csim_dsubst_at _ _ _ _) H0))
    as H1.
  pose proof (cper_cof _ _ _ _ _ _ _ _ G G (cenv_cof_refl rho) (creg_eval _ _ _ GEs) (creg_eval _ _ _ GEs)
                (ccof_sym _ _ C) (ccof_sym _ _ C) H1) as H2.
  eexists; refine (cper_l_eq _ _ _ _ _ _ GE (creg_eval _ _ _ GEs) _ (cper_univ_move _ _ _ E dvar _ _ H2)).
  apply comp_eq_eval; [apply ceenv_refl | apply dscons_seq; intros n; reflexivity].
Qed.

(** The Kan predicate at the abstraction of every closure related to
    the code's, against a Glue type off its cofibration. *)
Theorem ucl_glue_off : ucl_glue j X.
Proof.
  intros A1 d1 Hc A2 r2 d2 Hs u v a' T' f' B' r' Ru Rv G' Ea'.
  pose proof (clsame_trans _ _ _ _ _ _ _ _ _ (clsame_glue_off _ _ Hc) Hs) as Hs2.
  apply (proj1 (ckan_rel_abs_same _ _ _ _ _ _ _ Hs2 u v _ _ Ru Rv G')).
  assert (GX : cereg (abs_env u v (ty_parts [] (ty_dsubst delta A)) rho)) by exact (cereg_abs_env _ _ _ _ Ru Rv G).
  apply (proj1 (ckan_rel_iff _ _ _ _ _ _ GX G')).
  pose proof (fun sigma x => cabs_com_el (ty_dsubst delta A) rho u v G Ru Rv sigma x) as HX.
  set (E := abs_env u v _ rho) in *.
  unfold A in *; cbn [ty_dsubst ty_abs ty_parts length Nat.add] in *.
  assert (S0 : seq (dcomp (dup dvar) delta) delta)
    by (intros n; unfold dcomp; destruct (delta n); try destruct n0; reflexivity).
  apply (ckan_at_glue_el j j _ _ _ _ _ _ _ _ E r' dvar GX G').
  - intros sigma x; destruct (HX sigma x) as (_ & _ & HBc & _).
    exact (slot_univ w 4 E sigma x HBc GX (HB _)).
  - intros sigma x Hd; destruct (HX sigma x) as (_ & HT & _).
    apply (slot_univ P 2 E sigma x HT GX), HP.
    rewrite (decide_sim cf delta _ (dcomp (dscons x sigma) delta)) in Hd; [exact Hd |].
    exact (dcomp_seq _ _ _ _ (dscons_seq x _ _ (fun n => eq_refl)) (seq_refl delta)).
  - rewrite (decide_sim cf delta _ delta S0); exact Ed.
  - exact Ea'.
Qed.

End GlueOff.

(** * [com_u]'s codes *)

(** Where its cofibration fails, the bundle gives the predicate at
    both [com_u] codes: it relates their bases at [TU j], and their
    parts where the cofibration holds. *)
Corollary cuhyps_ucl_glue_off j r r1 r' r1' a a' t t' b b' rho rho' delta : cereg rho -> cereg rho' ->
  cuhyps j r r1 r' r1' a a' t t' b b' rho rho' delta -> decide [] (csubst delta (cor a (ceq r r'))) = false ->
  ucl_glue j (ceval (com_u r r' a t b) rho delta) /\ ucl_glue j (ceval (com_u r1 r1' a' t' b') rho' delta).
Proof.
  intros G G' H Off.
  pose proof (fun s => cuhyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G' H) as Hs.
  pose proof (fun s => cper_univ_bases _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Hs s)) as HB.
  pose proof (fun s Ds => cuhyps_part _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift s _ G) (cereg_shift s _ G') (Hs s)
                            (proj1 (decide_csubst _ _) Ds)) as HP.
  assert (Off' : decide [] (csubst delta (cor a' (ceq r1 r1'))) = false).
  { destruct (decide [] (csubst delta (cor a' (ceq r1 r1')))) eqn:D; [exfalso | reflexivity].
    pose proof (proj1 (decide_csubst _ _) D) as Hd.
    pose proof (proj1 (sat_dvar_iff _ _) (proj2 (cuhyps_sat _ _ _ _ _ _ _ _ _ _ _ _ _ _ H dvar)
                                            (proj2 (sat_dvar_iff _ _) Hd))) as Hd'.
    rewrite (proj2 (decide_csubst _ _) Hd') in Off; discriminate. }
  split; unfold com_u.
  - apply (ucl_glue_off j _ _ _ _ rho delta G Off).
    + intros s; eexists; exact (cper_univ_move _ _ _ rho delta _ _ (HB s)).
    + intros s Ds; eexists; exact (cper_univ_move _ _ _ rho delta _ _ (HP s Ds)).
  - apply (ucl_glue_off j _ _ _ _ rho' delta G' Off').
    + intros s; eexists; exact (cper_univ_move _ _ _ rho' delta _ _ (cper_sym _ _ _ _ _ (cereg_shift s _ G) (HB s))).
    + intros s Ds'.
      assert (Ds : decide [] (csubst (dcomp s delta) (cor a (ceq r r'))) = true).
      { apply (proj2 (decide_csubst _ _)), (proj2 (cuhyps_sat _ _ _ _ _ _ _ _ _ _ _ _ _ _ H s)).
        exact (proj1 (decide_csubst _ _) Ds'). }
      eexists; exact (cper_univ_move _ _ _ rho' delta _ _ (cper_sym _ _ _ _ _ (cereg_shift s _ G) (HP s Ds))).
Qed.
