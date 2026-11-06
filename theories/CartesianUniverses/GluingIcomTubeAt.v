(** The tube of the incoherent composition at a Glue line ([icom_glue], ComGlue.v) at its target, in
    C4's gluing family (Gluing.v): where the composition's cofibration or [r = r'] holds, [tsplit] of
    the tube at the target and the base is glued and tied to its value ([gl_icom_tube_at]), at the
    Glue closure, with the line's instance at the target related to that closure
    ([gty_rel_target]). The first half of (n4e5d) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingIcomTubeAt.v (CartesianCircle),
    [rglued_icom_tube_at]. Departure: C3 reads the value's branch at every fuel; here the value
    is moved along the model, from the tube at the target by [ccof_split_l] and from the base by
    [ict_base], since where only [r = r'] holds the value may read the tube at a later stage, so
    that no [ccof] holds; the tie moves by [gtie_along].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Export GluingKanGlueUnglue.
From Loquat.CartesianUniverses Require Import NbeKanIcomTube NbeSemComplete NbeSplit Presupposition GluingKanPathEnd GluingPathConst.
Import ListNotations.

(** * A tie along the model *)

(** Along one relation in the model: the instance's relation to its closure gives the closure at
    each renaming the tie reads, so no family over every renaming is asked, as [gtie_move] asks. *)
Theorem gtie_along Gamma T A rho delta u c c' : cereg rho ->
  gty_rel Gamma T A rho delta -> cper A rho delta c c' -> gtie Gamma T u c -> gtie Gamma T u c'.
Proof.
  intros Gr Ht P H tau xi Delta Hxi HD.
  pose proof (cereg_cenv_ctx Delta (fun n => n)) as GE.
  pose proof (cereg_shift tau _ Gr) as Gs.
  pose proof (cereg_ren xi _ Gs) as Gx.
  destruct (Ht tau xi Delta Hxi HD) as (l & C).
  refine (cper_trans _ _ _ _ _ _ GE (H tau xi Delta Hxi HD) (proj2 (cper_teq _ _ _ _ _ _ _ _ _ GE Gx C) _)).
  destruct (cper_shift _ _ _ _ _ tau Gr P) as (k & R1 & D1 & H1).
  pose proof (cteq_trans _ _ _ _ _ _ _ _ _ _ Gx GE Gx (cteq_sym _ _ _ _ _ _ _ GE Gx C) C) as Cs.
  destruct (cteq_cumu _ (max k l) _ _ _ _ _ _ (Nat.le_max_r k l) Cs) as (R2 & D2).
  apply (proj2 (cper_iff _ _ _ _ _ _ _ _ _ _ Gx Gx D2)).
  exact (teq_rel_ren_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (teq_cumu_max_l _ _ _ _ _ _ _ _ _ D1) D2 Gs Gs Gx Gx
    (fun _ => comp_eq_refl _) (seq_refl _) (fun _ => comp_eq_refl _) (seq_refl _) H1).
Qed.

(** * The tube at the target *)

Section Tube.
Variables (l : nat) (c0 : cof) (T0 : ty) (f0 : tm) (B0 : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (Hoff : decide [] (csubst delta (call c0)) = false)
  (H : gcom_prem l (TGlue c0 T0 f0 B0) rho delta Delta A' r r' a t b T B).
Variables (a' : cof) (T' : ty) (f' : tm) (B' : ty).
Hypothesis (QL : ty_eq [] (dshift_ctx Delta) A' (TGlue a' T' f' B')).

Local Notation Ac := (TGlue c0 T0 f0 B0).
Local Notation Es s := (cenv_shift s rho).
Local Notation Ds s := (dcomp s delta).
Local Notation Dt s := (dscons (dsubst (dcomp s delta) r') (dcomp s delta)).
Local Notation r1 := (dsubst delta r).
Local Notation r2 := (dsubst delta r').
Local Notation gi := (tsplit (csubst delta a) (tm_dsubst1 r2 t) (ceq r1 r2) b).
Local Notation gc := (tsplit a (tm_dsubst1 r' T) (ceq r r') B).

Let GS s : cereg (Es s) := cereg_shift s _ G.
Let Hh : ic_hyps l c0 T0 f0 B0 c0 T0 f0 B0 rho rho delta r r r' r' a a T T B B := gu_hyps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G Hoff H.

Let gi_typed : has_ty [cor (csubst delta a) (ceq r1 r2)] Delta gi (ty_dsubst1 r2 A').
Proof.
  destruct (icom_glue_parts _ _ _ _ _ _ _ _ _ _ _ (kan_ok_conv _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) QL)) as (_ & Hg & _).
  refine (T_conv _ _ _ _ _ Hg (TE_sym _ _ _ _ _)).
  exact (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ (ty_eq_dsubst1 [] _ _ _ r2 QL) _ (cof_le_tl [] _)).
Qed.

Let gi_at s : Semantics.sat (Ds s) (cor a (ceq r r')) ->
  has_ty [] (dctx s Delta) (tm_dsubst s gi) (ty_dsubst s (ty_dsubst1 r2 A')).
Proof.
  intros Hs.
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ gi_typed s) as Hg; cbn [map] in Hg.
  refine (has_ty_cof_cut _ _ _ _ _ _ Hg).
  change (cor (csubst delta a) (ceq r1 r2)) with (csubst delta (cor a (ceq r r'))).
  rewrite csubst_comp; exact (sat_entails_nil _ _ Hs).
Qed.

Let ty_at s x r0 X : x = dsubst s r0 -> ty_dsubst s (ty_dsubst1 r0 X) = ty_dsubst (dscons x s) X.
Proof.
  intros ->; unfold ty_dsubst1; rewrite ty_dsubst_comp; apply ty_dsubst_ext; intros [| i]; reflexivity.
Qed.

Let tm_at s x r0 u : x = dsubst s r0 -> tm_dsubst s (tm_dsubst1 r0 u) = tm_dsubst (dscons x s) u.
Proof.
  intros ->; unfold tm_dsubst1; rewrite tm_dsubst_comp; apply tm_dsubst_ext; intros [| i]; reflexivity.
Qed.

(** The line's instance at the target, related to the closure. *)
Lemma gty_rel_target s :
  gty_rel (dctx s Delta) (ty_dsubst s (ty_dsubst1 r2 A')) Ac (Es s) (Dt s).
Proof.
  rewrite (ty_at s _ r2 A' eq_refl).
  pose proof (gty_rel_dsubst (dscons (dsubst s r2) s) _ _ _ _ _ (cereg_shift dshift _ G) (gp_rel _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as H1.
  rewrite dctx_dscons_dshift in H1.
  refine (gty_rel_eenv _ _ _ _ _ _ _ (cereg_shift _ _ (cereg_shift _ _ G)) (GS s) (gu_env rho G s _) _ H1).
  rewrite <- dsubst_dcomp; exact (gu_seq delta s _).
Qed.

Let finish s X u c : gl_one l Ac (Es s) (Dt s) (dctx s Delta) X u c -> gtie (dctx s Delta) X u c ->
  gty_rel (dctx s Delta) X Ac (Es s) (Dt s) ->
  cper Ac (Es s) (Dt s) c (ceval gc (Es s) (Ds s)) ->
  gl_one l Ac (Es s) (Dt s) (dctx s Delta) X u (ceval gc (Es s) (Ds s)) /\ gtie (dctx s Delta) X u (ceval gc (Es s) (Ds s)).
Proof.
  intros Gl Y Rl P; split.
  - exact (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS s) (gp_self _ _ _ _ _ _ _ _ _ _ _ _ _ H s _) P Gl).
  - exact (gtie_along _ _ _ _ _ _ _ _ (GS s) Rl P Y).
Qed.

(** Where [a] holds at the stage, the tube at the target; where [r = r'], the base. *)
Theorem gl_icom_tube_at s : Semantics.sat (Ds s) (cor a (ceq r r')) ->
  gl_one l Ac (Es s) (Dt s) (dctx s Delta) (ty_dsubst s (ty_dsubst1 r2 A')) (tm_dsubst s gi) (ceval gc (Es s) (Ds s)) /\
  gtie (dctx s Delta) (ty_dsubst s (ty_dsubst1 r2 A')) (tm_dsubst s gi) (ceval gc (Es s) (Ds s)).
Proof.
  intros Hs.
  pose proof (gi_at s Hs) as Tg.
  pose proof (gty_rel_target s) as Rl.
  pose proof (dsubst_dcomp s delta r') as Ex.
  pose proof (ic_hyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G Hh) as Hs0.
  pose proof Hh as ((_ & _ & _ & M4 & _ & M6 & _) & _).
  rewrite (ty_at s _ r2 A' Ex) in Tg, Rl |- *.
  pose proof (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Tg)) as Qz.
  destruct Hs as [Ha | Hr].
  - (* the tube *)
    assert (Ea0 : entails [] (csubst (Ds s) a)) by exact (sat_entails_nil _ _ Ha).
    assert (Ea : entails [] (csubst s (csubst delta a))) by (rewrite csubst_comp; exact Ea0).
    assert (Et : tm_eq [] (dctx s Delta) (tm_dsubst s gi) (tm_dsubst (dscons (dsubst (Ds s) r') s) t) (ty_dsubst (dscons (dsubst (Ds s) r') s) A')).
    { rewrite <- (tm_at s _ r2 t Ex); exact (E_split_l _ _ _ _ _ _ _ Tg Ea). }
    apply (finish s _ _ (ctube T rho delta s (dsubst (Ds s) r'))); [| | exact Rl |].
    + exact (gl_one_conv _ _ _ _ _ _ _ _ _ _ (GS s) (gp_tube _ _ _ _ _ _ _ _ _ _ _ _ _ H s _ Ha) Qz (E_sym _ _ _ _ _ Et)).
    + exact (gtie_conv _ _ _ _ _ _ Qz (E_sym _ _ _ _ _ Et) (gp_tube_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H s _ Ha)).
    + refine (cper_r_ccof _ _ _ _ _ _ (GS s) (creg_eval _ _ _ (GS s)) (ccof_sym _ _ (ccof_split_l _ _ _ _ _ _ (GS s) Ea0)) _).
      apply (cper_r_tm1 _ _ _ _ _ _ _ _ (GS s) (GS s) (creg_eval _ _ _ (GS s))).
      exact (M6 s _ Ha).
  - (* the base *)
    assert (Ex1 : dsubst (Ds s) r' = dsubst s r1) by (rewrite <- Hr; apply dsubst_dcomp).
    assert (Eb : entails [] (ceq (dsubst s r1) (dsubst s r2))).
    { rewrite <- !dsubst_dcomp; exact (sat_entails_nil (Ds s) (ceq r r') Hr). }
    assert (Et : tm_eq [] (dctx s Delta) (tm_dsubst s gi) (tm_dsubst s b) (ty_dsubst (dscons (dsubst (Ds s) r') s) A'))
      by exact (E_split_r _ _ _ _ _ _ _ Tg Eb).
    apply (finish s _ _ (ceval B (Es s) (Ds s))); [| | exact Rl |].
    + destruct (gp_base _ _ _ _ _ _ _ _ _ _ _ _ _ H s) as (P & E & D & He).
      rewrite (ty_at s _ r1 A' Ex1) in He.
      pose proof (ex_intro _ P (ex_intro _ E (conj D He)) :
        gl_one l Ac (Es s) (dcomp s (dscons r1 delta)) (dctx s Delta) (ty_dsubst (dscons (dsubst (Ds s) r') s) A') (tm_dsubst s b)
          (comp_shift s (ceval B rho delta))) as Gb.
      refine (gl_one_conv _ _ _ _ _ _ _ _ _ _ (GS s) (gl_one_ext _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS s) (fun _ => comp_eq_refl _) _ (creg_eval _ _ _ (GS s)) (comp_eq_shift_eval _ _ _ _ G) Gb) Qz (E_sym _ _ _ _ _ Et)).
      intros [| i]; [exact (eq_sym Ex1) | reflexivity].
    + pose proof (gtie_eval_stage _ _ _ _ _ _ s G (gp_base_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as Y.
      rewrite (ty_at s _ r1 A' Ex1) in Y.
      exact (gtie_conv _ _ _ _ _ _ Qz (E_sym _ _ _ _ _ Et) Y).
    + refine (cper_sym _ _ _ _ _ (GS s) (proj1 (cper_ty1 _ _ _ _ _ _ (GS s)) (ict_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS s) Hs0 Hr))).
Qed.
End Tube.

(** * Examples *)

(** Over the booleans as the base, the tube at the target is glued where its cofibration holds. *)
Example gl_icom_tube_at_bool l c0 T0 f0 rho delta Delta A' r r' a t b T B a' T' f' B' s : cereg rho ->
  decide [] (csubst delta (call c0)) = false ->
  gcom_prem l (TGlue c0 T0 f0 TBool) rho delta Delta A' r r' a t b T B ->
  ty_eq [] (dshift_ctx Delta) A' (TGlue a' T' f' B') ->
  Semantics.sat (dcomp s delta) (cor a (ceq r r')) ->
  gl_one l (TGlue c0 T0 f0 TBool) (cenv_shift s rho) (dscons (dsubst (dcomp s delta) r') (dcomp s delta)) (dctx s Delta)
    (ty_dsubst s (ty_dsubst1 (dsubst delta r') A'))
    (tm_dsubst s (tsplit (csubst delta a) (tm_dsubst1 (dsubst delta r') t) (ceq (dsubst delta r) (dsubst delta r')) b))
    (ceval (tsplit a (tm_dsubst1 r' T) (ceq r r') B) (cenv_shift s rho) (dcomp s delta)).
Proof. intros G Hoff H QL Hs; exact (proj1 (gl_icom_tube_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G Hoff H _ _ _ _ QL s Hs)). Qed.
