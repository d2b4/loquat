(** The motive and the base case of an [idJ] in C5's semantic judgments
    (GluingSemantic.v), at the closure a neutral [idJ] reads them in.
    Under a glued substitution at which the scrutinee reads a neutral at
    an identity type, of a closure of its own, [idJ] reads back its
    motive under the variable [vsing] reflects at the singleton over the
    neutral's right end, and its base case at the motive under the pair
    of that end and its reflexivity (NbeNeIdJ.v's [ceval_idJ_ne]).
    Glued substitutions extend by the variable reflected at the
    singleton's own closure (GluingSumrecMotive.v's [genv_var]), where
    the motive is glued and so reads back to a normal type it is related
    to; the two variables are related (NbeIdJVar.v's
    [cper_sing_reflect]), so the motive reads back alike under both
    ([gidJ_motive]). The base case is glued at its type, so it reads
    back to a normal form it is related to, and that type is, in the
    model, the motive under the pair ([cper_pair_refl_end]), so the base
    case reads back alike at both ([gidJ_base]). Part (n5d5e4c5a) of
    C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingSumrecMotive.v
    ([gsumrec_motive]) and GluingSumrecBranch.v ([gsumrec_branch]),
    whose headers give the sources, and NbeSemIdJNe.v ([idJ_stage_ne])
    for the model's side. C4 has no identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingBranch GluingSumrecMotive GluingReflect NbeIdJVar NbeSemIdJNe
  NbeNeIdJ NbeRenLaws NbeRegularRead SubstOrder.

(** * At a neutral scrutinee *)

Section Motive.
  Variables (phi : list cof) (Gamma : list ty) (A : ty) (a0 a1 : tm) (C : ty) (c s : tm).
  Hypotheses (WA : wf_ty phi Gamma A) (HS : wf_ty phi Gamma (singleton A a1))
    (WC : wf_ty phi (singleton A a1 :: Gamma) C) (Ts : has_ty phi Gamma s (TId A a0 a1))
    (Tc : has_ty phi Gamma c (ty_subst1 (pair a1 (trefl a1)) C)).
  Hypothesis H1 : forall zeta,
    csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a1) (ty_dsubst zeta A).
  Hypotheses (IS : gsem_ty phi Gamma (singleton A a1)) (IC : gsem_ty phi (singleton A a1 :: Gamma) C)
    (IT : gsem_ty phi Gamma (ty_subst1 (pair a1 (trefl a1)) C))
    (Ic : gsem_tm phi Gamma c (ty_subst1 (pair a1 (trefl a1)) C)).
  Variables (Delta : list ty) (tau : nat -> tm) (rho : cenv) (delta : stage).
  Hypothesis Hg : genv phi Gamma Delta tau rho delta.
  Variables (m0 : nat) (A1 : ty) (a01 a11 : tm) (rho1 : nat -> stage -> rd) (d1 : stage) (e : tm).
  Hypothesis Eb : ceval s rho delta m0 (dcomp dvar dvar) = RNe (TId A1 a01 a11) rho1 d1 e.

  Local Notation rs := (cenv_shift dvar rho).
  Local Notation rS := (cenv_ren S (cenv_shift dvar rho)).
  Local Notation dS := (dcomp dvar delta).
  Local Notation N := (cne_env (ceval s rho delta) (dcomp dvar dvar)).
  Local Notation A' := (ty_subst tau (ty_dsubst delta A)).
  Local Notation a1' := (tm_subst tau (tm_dsubst delta a1)).
  Local Notation C0 := (ty_subst (up tau) (ty_dsubst delta C)).
  Local Notation cs := (fun m => vsing m A (cat rs m) dS (ceval a11 N d1 m)).

  (** The motive, under the variable [vsing] reflects at the neutral's
      closure: its readback, and the normal type it is related to. *)
  Theorem gidJ_motive : exists TC, crbty C (ccons cs rS) dS TC /\ nfty_of (singleton A' a1' :: Delta) C0 TC.
  Proof.
    pose proof Hg as (_ & _ & _ & Gr & _).
    (* Under the variable reflected at the singleton's own closure, the
       motive's normal type. *)
    pose proof (genv_var _ _ _ _ _ _ Hg (singleton A a1) HS IS) as Hv.
    pose proof Hv as (_ & _ & _ & Gv & _).
    destruct IC as (lC & ICl).
    pose proof (ICl _ _ _ _ Hv) as Hm; rewrite ty_motive_eq in Hm.
    destruct (gty_at _ _ _ _ _ _ Gv Hm) as (Pm & Em & Dm & Hpm).
    destruct (glu_tyof _ _ _ _ _ _ _ Dm Gv _ _ Hpm) as (TC & Rm & Nm & _).
    (* That variable is related to the one [vsing] reflects. *)
    pose proof (genv_under _ _ _ _ _ _ Hg (singleton A a1) HS) as Hg1; pose proof Hg1 as (Hs1 & _ & _ & G1 & E1 & _).
    pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Ts Hg) as Px.
    assert (GN : cereg N) by (apply cereg_cne, creg_eval, Gr).
    pose proof (id_end_part0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ S false Gr Px Eb) as P1S; cbv iota in P1S.
    apply (cper_l_eq _ _ _ _ (cren S (ceval a11 N d1))) in P1S;
      [| exact G1 | apply creg_ren, creg_eval, GN | apply comp_eq_sym, comp_eq_ren_eval].
    assert (P : cper (ty_subst var A) rS dS (cren S (ceval a11 N d1)) (ceval (tm_subst var a1) rS dS))
      by (rewrite ty_subst_id, tm_subst_id; exact P1S).
    pose proof (cper_sing_reflect _ _ _ _ H1 _ _ _ Hs1 G1 E1 A var _ _ _ (csem_ty_eq_of _ _ _ _ (TE_refl _ _ _ WA))
      G1 E1 P (cper_refl _ _ _ _ _ G1 P)) as V.
    rewrite !ty_subst_id in V.
    (* So the motive reads back alike under both. *)
    destruct (proj2 (csem_ty_eq_of _ _ _ _ (TE_refl _ _ _ WC))) as (lC' & HCl).
    pose proof (cmot_up _ _ _ _ _ _ HCl dS var rS var rS) as CC.
    rewrite (ty_subst_id (singleton A a1)), !ty_subst_up_var in CC.
    pose proof (CC _ _ Hs1 G1 G1 E1 V) as CV.
    destruct (cper_reg _ _ _ _ _ V) as (R0 & R1).
    destruct (cteq_crbty _ _ _ _ _ _ _ (cereg_ccons _ _ R0 G1) (cereg_ccons _ _ R1 G1) CV) as (TC' & H0 & H2).
    rewrite (crbty_unique _ _ _ _ _ Gv H0 Rm) in H2.
    exists TC; split; [exact (crbty_vsing _ _ _ _ _ _ H2) |].
    rewrite <- TypingLaws.ty_subst_singleton, <- TypingLaws.ty_dsubst_singleton; exact Nm.
  Qed.
  (** The base case, at the motive under the pair of the neutral's right
      end and its reflexivity: its readback, and the normal form it is
      related to. *)
  Theorem gidJ_base : exists t,
    crb C (ccons (ceval (pair (var 0) (trefl (var 0))) (ccons (ceval a11 N d1) rs) dvar) rs) dS (ceval c rs dS) t /\
    nf_of Delta (ty_subst1 (pair a1' (trefl a1')) C0) (tm_subst tau (tm_dsubst delta c)) t.
  Proof.
    pose proof Hg as (Hs & _ & _ & Gr & Ep & _).
    pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Ts Hg) as Px.
    (* The base, glued at its type, reads back to a normal form of it. *)
    destruct (Ic _ _ _ _ Hg) as (lc & T2 & Gc).
    destruct IT as (lT & ITl).
    pose proof (gl_at_type _ _ _ _ _ _ _ _ _ _ Gr (ITl _ _ _ _ Hg) Gc) as Gc2.
    pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Tc Hg) as Pc.
    pose proof (genv_tm_tie _ _ _ _ _ _ _ _ Tc Hg) as Yc.
    destruct (cper_crb_self _ _ _ _ Gr Pc) as (t & Ht).
    pose proof (gl_reify _ _ _ _ _ _ _ _ _ Gr Gc2 Yc Pc Ht) as Nt.
    rewrite ty_inst_subst1 in Nt; cbn [tm_dsubst tm_subst] in Nt.
    rewrite IdentityLaws.tm_dsubst_trefl, IdentityLaws.tm_subst_trefl in Nt.
    (* At the stage, the motive under the pair of the right end and its
       reflexivity is the base's type. *)
    pose proof (csat_comp _ dvar _ Hs) as Hs1.
    pose proof (cereg_shift dvar _ Gr) as G1.
    pose proof (csem_shift _ _ _ _ _ _ _ dvar (proj1 (csem_ty_eq_of _ _ _ _ (TE_refl _ _ _ WA))) Hs Gr Gr Ep) as E1.
    pose proof (id_end0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ false Gr Px Eb) as P1; cbv iota in P1.
    assert (P : cper (ty_subst var A) rs dS (ceval a11 N d1) (ceval (tm_subst var a1) rs dS))
      by (rewrite ty_subst_id, tm_subst_id; exact P1).
    pose proof (cper_pair_refl_end _ _ _ _ H1 _ _ _ Hs1 G1 E1 _ P) as Q.
    destruct (proj2 (csem_ty_eq_of _ _ _ _ (TE_refl _ _ _ WC))) as (lC & HCl).
    pose proof (cmot _ _ _ _ _ _ HCl _ _ _ _ _ _ _ Hs1 G1 G1 E1 Q) as Tb.
    rewrite ty_subst_up_var, tm_subst_id in Tb.
    change (ty_subst (scons (pair a1 (trefl a1)) var) C) with (ty_subst1 (pair a1 (trefl a1)) C) in Tb.
    pose proof (proj2 (csem_tm_eq_of _ _ _ _ _ (Typing.E_refl _ _ _ _ Tc)) _ _ _ _ _ Hs1 G1 G1 E1) as Pc1.
    rewrite ty_subst_id, tm_subst_id in Pc1.
    pose proof (proj1 (cper_reg _ _ _ _ _ Q)) as RQ.
    pose proof (cereg_ccons _ _ RQ G1) as GQ.
    destruct (cper_crb _ _ _ _ _ _ _ _ _ G1 GQ (cteq_sym _ _ _ _ _ _ _ GQ G1 Tb)
      Pc1) as (t' & Ht1 & Ht2).
    (* Both readbacks of the base agree. *)
    pose proof (ceenv_sym _ _ (ceenv_shift_dvar _ Gr)) as Er.
    pose proof (seq_sym _ _ (dcomp_id_l delta)) as Sd.
    pose proof (crb_move _ _ _ _ _ _ _ _ Er Sd (comp_eq_eval _ _ _ _ _ Er Sd) Ht) as Ht'.
    rewrite (crb_unique _ _ _ _ _ _ (cereg_mono _ G1) (proj1 (creg_eval _ _ _ G1)) Ht1 Ht') in Ht2.
    exists t; split; [exact Ht2 | exact Nt].
  Qed.
End Motive.
