(** The head of a glued substitution at an identity type, toward the rule
    of [idJ] in C5's semantic judgments (GluingSemantic.v). A glued
    substitution's head is glued at its type over the tail
    (GluingSumrecHead.v's [genv_head]). Where the type is an identity
    type, the head's gluing at the identity stage reads either a pair,
    whose cofibration is equivalent to the one its computation reads and
    which the head equals, with its path constant under the cofibration
    and glued at the instance of the path type; or a neutral, a neutral
    form of the head ([gid_head]). The gluing family names the pair's
    type and endpoints only up to conversion (GluingIdPart.v's
    [gl_id_pair]); its type equals the instance of the identity type's,
    both being read back from the same closure ([tyof_unique]), and its
    endpoints the instances of the identity type's, both being the ends
    of the path ([E_papp0], [E_papp1]). Part (n5d5e4c1) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingSumrecHead.v
    ([gsum_head]) and GluingIdPart.v ([gip_part], a pair's endpoints
    matched to another decomposition of its type), whose headers give
    the sources. C4 has no identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingIdPart GluingIdPairRule GluingSumrecHead GluingPathRules GluingWeaken
  NbeSemIdJRead Presupposition.
Import ListNotations.

(** * A head at an identity type *)

Section Head.
  Variables (phi : list cof) (Gamma : list ty) (A : ty) (a0 a1 : tm) (Delta : list ty)
    (tau : nat -> tm) (rho : cenv) (delta : stage) (u : tm) (X : comp).
  Hypotheses (IA : gsem_ty phi Gamma A) (I0 : gsem_tm phi Gamma a0 A) (I1 : gsem_tm phi Gamma a1 A)
    (Hg : genv phi (TId A a0 a1 :: Gamma) Delta (scons u tau) (ccons X rho) delta).

  Local Notation A' := (ty_subst tau (ty_dsubst delta A)).
  Local Notation a0' := (tm_subst tau (tm_dsubst delta a0)).
  Local Notation a1' := (tm_subst tau (tm_dsubst delta a1)).

  (** The path type of the identity type, glued at its instance. *)
  Lemma gid_path_gty : exists k,
    gty k (TPath (ty_dshift A) a0 a1) rho delta Delta (TPath (ty_dshift A') a0' a1').
  Proof.
    pose proof Hg as (_ & HG & _).
    pose proof (genv_tail _ _ _ _ _ _ _ Hg) as Hg1; cbn [stl] in Hg1.
    inversion HG as [| ? ? ? HG' WI]; subst.
    destruct (wf_id_inv _ _ _ _ _ WI) as (WA & T0 & T1).
    assert (WP : wf_ty phi Gamma (TPath (ty_dshift A) a0 a1)).
    { apply W_path; [exact (wf_ty_dshift _ _ _ WA) | rewrite ty_dsubst1_shift; exact T0 |
        rewrite ty_dsubst1_shift; exact T1]. }
    assert (IP : gsem_ty phi Gamma (TPath (ty_dshift A) a0 a1)).
    { apply (gsem_W_path _ _ _ _ _ WP (gsem_ty_dshift _ _ _ WA IA)); rewrite ty_dsubst1_shift; assumption. }
    destruct IP as (k & IP); exists k.
    pose proof (IP _ _ _ _ Hg1) as H; rewrite ty_dsubst_tpath_shift, ty_subst_tpath_shift in H; exact H.
  Qed.

  (** A pair, with its path constant under its cofibration and glued at
      the path type, or a neutral. *)
  Theorem gid_head :
    (exists cf cf' p l, cidp X cf' /\ entails [cf] cf' /\ entails [cf'] cf /\
       tm_eq [] Delta u (idpair cf p) (TId A' a0' a1') /\
       tm_eq [cf] Delta p (plam (tm_dshift a0')) (TPath (ty_dshift A') a0' a1') /\
       gl l (TPath (ty_dshift A) a0 a1) rho delta Delta (TPath (ty_dshift A') a0' a1') p (cidpath X)) \/
    (exists e, cneut_id X e /\ ne_of Delta u e (TId A' a0' a1')).
  Proof.
    pose proof (genv_tail _ _ _ _ _ _ _ Hg) as Hg1; pose proof Hg1 as (_ & _ & _ & Gr & _).
    cbn [stl] in Hg1.
    destruct (genv_head _ _ _ _ _ _ _ _ _ Hg) as (_ & l & Gu); cbn [ty_dsubst ty_subst] in Gu.
    pose proof (proj1 (cper_reg _ _ _ _ _ (genv_cper _ _ _ _ _ _ _ _ (in_here _ _) Hg))) as RX; cbn in RX.
    pose proof (comp_eq_shift_dvar _ RX) as EX.
    (* The head's clause at the identity stage. *)
    destruct (Gu dvar) as (P & E & D & He).
    destruct (glu_id_inv _ _ _ _ _ _ _ _ _ D) as (PA & EA & PP & EP & _ & _ & _ & SE).
    destruct (proj1 (SE _ _ _ _) He) as (_ & T1 & t0 & t1 & _ & _ & Hc).
    rewrite dctx_id, tm_dsubst_id, ty_dsubst_id in Hc.
    destruct Hc as [(cf0 & cf' & p0 & Hi & _) | (e & Hn & Hf)]; [left | right].
    2: exists e; exact (Logic.conj (cneut_id_ext _ _ _ EX Hn) Hf).
    (* A pair: its type and endpoints matched to the instance's. *)
    pose proof (cidp_ext _ _ _ EX Hi) as Hx.
    destruct (gl_id_pair _ _ _ _ _ _ _ _ _ _ _ Gr RX Gu Hx)
      as (T1' & t0' & t1' & cf & p & EqT & Ty & F1 & F2 & Eu & Ep & Gp).
    destruct gid_path_gty as (k & Hk).
    pose proof (gl_at_type _ _ _ _ _ _ _ _ _ _ Gr Hk Gp) as Gp'.
    exists cf, cf', p, l; split; [exact Hx | split; [exact F1 | split; [exact F2 | split]]].
    { exact (E_conv _ _ _ _ _ _ Eu (TE_sym _ _ _ _ EqT)). }
    split; [| exact Gp'].
    destruct IA as (lA & IA').
    destruct (gty_at _ _ _ _ _ _ Gr (IA' _ _ _ _ Hg1)) as (PA0 & EA0 & DA0 & Ha0).
    pose proof (tyof_unique _ _ _ _ _ _ _ _ Gr (ceenv_refl _) (seq_refl _) Ty
      (glu_tyof _ _ _ _ _ _ _ DA0 Gr _ _ Ha0)) as EqA.
    pose proof (gl_typed _ _ _ _ _ _ _ _ Gp) as Hp1.
    pose proof (gl_typed _ _ _ _ _ _ _ _ Gp') as Hp2.
    pose proof (E_papp0 _ _ _ _ _ _ Hp1) as G0; pose proof (E_papp0 _ _ _ _ _ _ Hp2) as G0'.
    pose proof (E_papp1 _ _ _ _ _ _ Hp1) as G1; pose proof (E_papp1 _ _ _ _ _ _ Hp2) as G1'.
    rewrite ty_dsubst1_shift in G0, G0', G1, G1'.
    assert (E0 : tm_eq [] Delta t0' a0' A')
      by exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ (E_conv _ _ _ _ _ _ G0 EqA)) G0').
    assert (E1 : tm_eq [] Delta t1' a1' A')
      by exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ (E_conv _ _ _ _ _ _ G1 EqA)) G1').
    assert (EqP : ty_eq [] Delta (TPath (ty_dshift T1') t0' t1') (TPath (ty_dshift A') a0' a1')).
    { apply TE_path; [exact (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ EqA dshift) | |];
        rewrite ty_dsubst1_shift.
      - exact (E_conv _ _ _ _ _ _ E0 (TE_sym _ _ _ _ EqA)).
      - exact (E_conv _ _ _ _ _ _ E1 (TE_sym _ _ _ _ EqA)). }
    assert (Lc : cof_le [cf] []) by exact (fun _ (H : In _ []) => match H with end).
    pose proof (E_conv _ _ _ _ _ _ Ep (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ EqP _ Lc)) as Ep'.
    pose proof (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ E0 _ Lc) as E0w.
    exact (E_trans _ _ _ _ _ _ Ep'
      (E_plam _ _ _ _ _ _ _ (proj2 (tm_eq_has_ty _ _ _ _ _ Ep')) (tm_eq_dshift _ _ _ _ _ E0w))).
  Qed.
End Head.

(** * Examples *)

(** The constant pair at [true] under the true cofibration, as the head
    of the empty substitution extended by it, reads a pair or a neutral. *)
Example gid_head_pair_true rho : cereg rho ->
  let X := ceval (idpair ctop (plam ttrue)) rho dvar in
  (exists cf', cidp X cf') \/ (exists e, cneut_id X e).
Proof.
  intros Gr X.
  pose proof (W_bool [] [] (C_nil [])) as HB; pose proof (T_true [] [] (C_nil [])) as Tt.
  pose proof (W_id _ _ _ _ _ HB Tt Tt) as HI; pose proof (Typing.E_refl _ _ _ _ Tt) as Et.
  assert (Tp : has_ty [] [] (plam ttrue) (TPath (ty_dshift TBool) ttrue ttrue)) by (apply T_plam; assumption).
  pose proof (T_idpair _ _ _ _ _ ctop _ HI Tp (Typing.E_refl _ _ _ _ (has_ty_cof_weaken _ _ _ _ _ Tp))) as Ti.
  pose proof (genv_nil _ Gr) as H0.
  destruct (gsem_tm_inst _ _ _ _ (gsem_W_id _ _ _ _ _ HI (gsem_W_bool _ _) (gsem_T_true _ _) (gsem_T_true _ _)) gsem_T_idpair_true _ _ _ _ H0)
    as (l & G).
  pose proof (genv_cons _ _ _ _ _ _ _ _ _ l H0 HI (genv_tm_cper _ _ _ _ _ _ _ _ Ti H0)
    (genv_tm_tie _ _ _ _ _ _ _ _ Ti H0) G) as H1.
  destruct (gid_head _ _ _ _ _ _ _ _ _ _ _ (gsem_W_bool _ _) (gsem_T_true _ _) (gsem_T_true _ _) H1)
    as [(cf & cf' & _ & _ & Hx & _) | (e & Hn & _)]; [left; exists cf' | right; exists e]; assumption.
Qed.
