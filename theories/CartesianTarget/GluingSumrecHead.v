(** The head of a glued substitution at a sum, toward the rule of [sumrec]
    in C5's semantic judgments (GluingSemantic.v). A glued substitution's
    head is tied and glued at its type over the tail ([genv_head]). Where
    the type is a sum, the head's gluing at the identity stage reads either
    an injection, which the head equals, with its payload glued at the
    injection's part, or a neutral, a neutral form of the head
    ([gsum_head]): the gluing family names the parts' types only up to
    conversion, and these equal the instances of the sum's parts, both
    being read back from the same closures ([tyof_unique]). At an
    injection, the tail extended by the payload is a glued substitution
    ([genv_payload]), under which the branch of [sumrec] is glued. Part
    (n5d5e3b1) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingNatrecInd.v
    ([natrec_ih_head], a scrutinee's reading from the head of a glued
    substitution), GluingNatPred.v ([genv_pred], the tail extended by a
    part of the head) and GluingWeaken.v ([genv_tail]), whose headers give
    the sources. C4 has no sums.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingReflectSum GluingWeaken GluingSumRules NbeRbSum
  NbeSumPart.
Import ListNotations.

(** * The head of a glued substitution *)

(** Tied and glued at its type over the tail. *)
Lemma genv_head phi Gamma Delta tau rho delta A u X :
  genv phi (A :: Gamma) Delta (scons u tau) (ccons X rho) delta ->
  gtie Delta (ty_subst tau (ty_dsubst delta A)) u X /\
  exists l, gl l A rho delta Delta (ty_subst tau (ty_dsubst delta A)) u X.
Proof.
  intros Hg; pose proof Hg as (_ & HG & _ & Gr & _ & H).
  pose proof (genv_tail _ _ _ _ _ _ _ Hg) as Hg1; pose proof Hg1 as (_ & _ & _ & Gt & _).
  destruct (H 0 (ty_ren S A) (in_here _ _)) as (Hy & l & Hl).
  rewrite ty_dsubst_ren, ty_subst_ren in Hy, Hl.
  split; [exact Hy |].
  destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ (in_ctx_wf _ _ _ _ HG (in_here _ _))) Hg) as (k & C).
  exists (max l k).
  refine (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gt (proj1 (cteq_ty_ren_r _ _ _ _ _ _ _ _ Gr Gr) C) _ Hl).
  exact (proj1 (cper_ty_ren _ _ _ _ _ _ Gr) (genv_cper _ _ _ _ _ _ _ _ (in_here _ _) Hg)).
Qed.

(** * A head at a sum *)

Section Head.
  Variables (phi : list cof) (Gamma : list ty) (A B : ty) (Delta : list ty) (tau : nat -> tm)
    (rho : cenv) (delta : stage) (u : tm) (X : comp).
  Hypotheses (IA : gsem_ty phi Gamma A) (IB : gsem_ty phi Gamma B)
    (Hg : genv phi (TSum A B :: Gamma) Delta (scons u tau) (ccons X rho) delta).

  Local Notation A' := (ty_subst tau (ty_dsubst delta A)).
  Local Notation B' := (ty_subst tau (ty_dsubst delta B)).

  (** An injection with its payload glued at the part, or a neutral. *)
  Theorem gsum_head :
    (exists bp v l, cpart bp X /\ tm_eq [] Delta u (sinj bp v) (TSum A' B') /\
       gl l (spart bp A B) rho delta Delta (spart bp A' B') v (cout X)) \/
    (exists e, cneut_sum X e /\ ne_of Delta u e (TSum A' B')).
  Proof.
    pose proof Hg as (_ & _ & HD & Gx & _).
    pose proof (genv_tail _ _ _ _ _ _ _ Hg) as Hg1; pose proof Hg1 as (_ & _ & _ & Gr & _).
    cbn [stl] in Hg1.
    destruct (genv_head _ _ _ _ _ _ _ _ _ Hg) as (Hy & l & Gu); cbn [ty_dsubst ty_subst] in Hy, Gu.
    pose proof (proj1 (cper_reg _ _ _ _ _ (genv_cper _ _ _ _ _ _ _ _ (in_here _ _) Hg))) as RX; cbn in RX.
    (* The head's clause at the identity stage. *)
    destruct (Gu dvar) as (P & E & D & He).
    destruct (glu_sum_inv _ _ _ _ _ _ _ _ D) as (PA & EA & PB & EB & TA & TB & _ & SE).
    destruct (proj1 (SE _ _ _ _) He) as (Hb & T1 & T2 & EqT & Hp & Hc).
    rewrite dctx_id, tm_dsubst_id, ty_dsubst_id in *.
    assert (Gs : cereg (cenv_shift dvar rho)) by exact (cereg_shift _ _ Gr).
    assert (Hxi0 : ren_ok (fun n => n) (dctx dvar Delta) Delta) by (rewrite dctx_id; apply ren_ok_id).
    assert (Ev : ceenv (cenv_ren (fun n => n) (cenv_shift dvar (cenv_shift dvar rho))) rho)
      by exact (ceenv_trans _ _ _ (ceenv_ren_id_shift _ Gs) (ceenv_shift_dvar _ Gr)).
    assert (Sv : seq (dcomp dvar (dcomp dvar delta)) delta)
      by exact (seq_trans _ _ _ (dcomp_id_l _) (dcomp_id_l _)).
    (* The clause's part types equal the instances of the sum's parts. *)
    pose proof Hp as (_ & _ & Hpp); destruct (Hpp dvar _ _ Hxi0 HD) as [Pa Pb].
    rewrite ty_ren_id, ty_dsubst_id in Pa, Pb.
    pose proof (glu_tyof _ _ _ _ _ _ _ (TA _ dvar) (cereg_ren _ _ (cereg_shift _ _ Gs)) _ _ Pa) as Ya.
    pose proof (glu_tyof _ _ _ _ _ _ _ (TB _ dvar) (cereg_ren _ _ (cereg_shift _ _ Gs)) _ _ Pb) as Yb.
    destruct IA as (lA & IA'); destruct IB as (lB & IB').
    destruct (gty_at _ _ _ _ _ _ Gr (IA' _ _ _ _ Hg1)) as (PA0 & EA0 & DA0 & Ha0).
    destruct (gty_at _ _ _ _ _ _ Gr (IB' _ _ _ _ Hg1)) as (PB0 & EB0 & DB0 & Hb0).
    pose proof (tyof_unique _ _ _ _ _ _ _ _ Gr Ev Sv (glu_tyof _ _ _ _ _ _ _ DA0 Gr _ _ Ha0) Ya) as QA.
    pose proof (tyof_unique _ _ _ _ _ _ _ _ Gr Ev Sv (glu_tyof _ _ _ _ _ _ _ DB0 Gr _ _ Hb0) Yb) as QB.
    cbn [stl] in QA, QB.
    (* An injection: its payload glued at the part, moved to the head's closure. *)
    assert (Hcase : forall bp v, cpart bp (comp_shift dvar X) ->
        tm_eq [] Delta u (sinj bp v) (TSum T1 T2) ->
        gout (if bp then EA else EB) (fun n => n) dvar Delta (spart bp T1 T2) v (cout (comp_shift dvar X)) ->
        exists v' l0, cpart bp X /\ tm_eq [] Delta u (sinj bp v') (TSum A' B') /\
          gl l0 (spart bp A B) rho delta Delta (spart bp A' B') v' (cout X)).
    { intros bp v Hq Eu Ov; exists v, l.
      split; [exact (cpart_ext _ _ _ (comp_eq_shift_dvar _ RX) Hq) |].
      split; [exact (E_conv _ _ _ _ _ _ Eu (TE_sym _ _ _ _ EqT)) |].
      assert (G0 : gl l (spart bp A B) (cenv_ren (fun n => n) (cenv_shift dvar (cenv_shift dvar rho)))
          (dcomp dvar (dcomp dvar delta)) Delta (spart bp T1 T2) v (cout (comp_shift dvar X)))
        by (destruct bp; [exact (gl_of_gout _ _ _ _ _ _ _ _ _ _ _ _ Gs TA Ov) |
          exact (gl_of_gout _ _ _ _ _ _ _ _ _ _ _ _ Gs TB Ov)]).
      pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ Gs)) Gr Ev Sv (creg_out _ RX)
        (comp_eq_out _ _ (comp_eq_shift_dvar _ RX)) G0) as G1.
      refine (gl_conv _ _ _ _ _ _ _ _ _ _ Gr G1 _ (Typing.E_refl _ _ _ _ (gl_typed _ _ _ _ _ _ _ _ G1))).
      destruct bp; apply TE_sym; [exact QA | exact QB]. }
    destruct Hc as [(Hl & v & Eu & Ov) | [(Hr & v & Eu & Ov) | (e & Ne & Nu)]].
    - left; destruct (Hcase true v Hl Eu Ov) as (v' & l0 & H); exists true, v', l0; exact H.
    - left; destruct (Hcase false v Hr Eu Ov) as (v' & l0 & H); exists false, v', l0; exact H.
    - right; exists e; split; [exact (cneut_sum_ext _ _ _ (comp_eq_shift_dvar _ RX) Ne) | exact Nu].
  Qed.

  (** At an injection, the tail extended by the payload is a glued
      substitution at the injection's part. *)
  Theorem genv_payload bp v l : cpart bp X -> tm_eq [] Delta u (sinj bp v) (TSum A' B') ->
    gl l (spart bp A B) rho delta Delta (spart bp A' B') v (cout X) ->
    genv phi (spart bp A B :: Gamma) Delta (scons v tau) (ccons (cout X) rho) delta.
  Proof.
    intros Hq Eu Gv.
    pose proof Hg as (_ & HG & _ & Gx & _).
    pose proof (genv_tail _ _ _ _ _ _ _ Hg) as Hg1; pose proof Hg1 as (_ & _ & _ & Gr & _).
    destruct (genv_head _ _ _ _ _ _ _ _ _ Hg) as (Hy & _); cbn [ty_dsubst ty_subst] in Hy.
    pose proof (proj1 (cper_reg _ _ _ _ _ (genv_cper _ _ _ _ _ _ _ _ (in_here _ _) Hg))) as RX; cbn in RX.
    inversion HG as [| ? ? ? HG' WS]; subst.
    destruct (wf_sum_inv _ _ _ _ WS) as (WA & WB).
    pose proof (proj1 (cper_ty_ren _ _ _ _ _ _ Gx) (genv_cper _ _ _ _ _ _ _ _ (in_here _ _) Hg)) as Px.
    destruct (cper_sum_part_r bp _ _ _ _ _ _ Gr Px Hq) as (_ & Pp).
    pose proof (genv_wf_ty _ _ _ _ _ _ Hg1 _ WS) as WS'; cbn [ty_dsubst ty_subst stl] in WS'.
    assert (Ht : ty_subst tau (ty_dsubst delta (spart bp A B)) = spart bp A' B') by (destruct bp; reflexivity).
    change tau with (stl (scons u tau)); change rho with (fun k => ccons X rho (S k)).
    apply (genv_cons _ _ _ _ _ _ _ _ _ l Hg1); [destruct bp; assumption | exact Pp | |];
      change (stl (scons u tau)) with tau; rewrite Ht; [| exact Gv].
    exact (gtie_out bp _ _ _ _ _ _ _ (TE_refl _ _ _ WS') Eu RX Hy).
  Qed.
End Head.

(** * Examples *)

(** The head of the empty substitution extended by [inl true] is glued at
    [bool + bool]. *)
Example genv_head_inl_true rho : cereg rho ->
  exists l, gl l (TSum TBool TBool) rho dvar [] (TSum TBool TBool) (tinl ttrue) (ceval (tinl ttrue) rho dvar).
Proof.
  intros Gr; pose proof (W_bool [] [] (C_nil [])) as HB; pose proof (W_sum _ _ _ _ HB HB) as HS.
  pose proof (T_inl _ _ _ _ _ HB HB (T_true _ _ (C_nil []))) as Ti.
  pose proof (genv_nil _ Gr) as H0.
  destruct (gsem_tm_inst _ _ _ _ (gsem_W_sum _ _ _ _ HS (gsem_W_bool _ _) (gsem_W_bool _ _)) gsem_inl_true _ _ _ _ H0)
    as (l & G).
  exact (proj2 (genv_head _ _ _ _ _ _ _ _ _ (genv_cons _ _ _ _ _ _ _ _ _ l H0 HS
    (genv_tm_cper _ _ _ _ _ _ _ _ Ti H0) (genv_tm_tie _ _ _ _ _ _ _ _ Ti H0) G))).
Qed.
