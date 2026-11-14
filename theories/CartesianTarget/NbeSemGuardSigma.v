(** Σ types in the guarded judgments of C5's completeness model
    (NbeSemGuard.v): a family's instance at a guarded term, pairs, and
    pairs at the singleton type [Σx:A. Id_A(x, a1)]. The family and the
    Σ type are judged over every related substitution, as the
    singleton's and [idJ]'s motive are in [idJ_pair], whose path alone
    depends on the guarded head; their guarded judgments follow by
    [cgsem_ty_of]. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemSigma.v ([csem_pair]),
    NbeSemPi.v ([csem_family_at]) and NbeValidSubst.v
    ([csem_ty_subst1_eq]), restated over guarded substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeSemSigma NbeSemId NbeSemEquiv NbeSemGuardId ScontrTyping.
From Loquat.CartesianTarget Require Export NbeSemGuardEquiv.
Import ListNotations.

(** * A family at a guarded term *)

(** The family under the evaluated term consed to the environment is
    its instance at the term. *)
Lemma cgsem_family_at phi Gamma P c k A B u delta tau rho tau' rho' :
  csem_wf_ty phi (A :: P :: Gamma) B -> cgsem_tm_eq phi Gamma P c k u u A ->
  csat delta phi -> cereg rho -> cereg rho' -> cgsub Gamma P c k delta tau rho tau' rho' ->
  exists l, cteq l (ty_subst (up tau) B) (ccons (ceval (tm_subst tau u) rho delta) rho) delta
    (ty_subst tau (ty_subst1 u B)) rho delta.
Proof.
  intros HB Hu Hs G G' E; destruct (csem_motive _ _ _ _ _ HB) as (l & H); exists l.
  pose proof (cgsub_refl_l _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 Hu)) Hs G G' E) as El.
  rewrite ty_subst_subst1, ty_subst1_up.
  exact (H _ _ _ _ _ _ _ Hs G G (proj1 El) (proj2 Hu _ _ _ _ _ Hs G G El)).
Qed.

(** A family judged over every related substitution, at guarded terms
    related at its domain. *)
Theorem cgsem_ty_subst1 phi Gamma P c k A C C' u u' :
  csem_ty_eq phi (A :: P :: Gamma) C C' -> cgsem_tm_eq phi Gamma P c k u u' A ->
  cgsem_ty_eq phi Gamma P c k (ty_subst1 u C) (ty_subst1 u' C').
Proof.
  intros HC Hu; destruct (csem_motive_scons _ _ _ _ _ HC) as (l & HC').
  split; [exact (proj1 (proj1 Hu)) |]; exists l; intros delta tau rho tau' rho' Hs G G' E.
  rewrite !ty_subst_subst1, !ty_subst1_up.
  exact (HC' _ _ _ _ _ _ _ Hs G G' (proj1 E) (proj2 Hu _ _ _ _ _ Hs G G' E)).
Qed.

(** * Pairs *)

Theorem cgsem_pair phi Gamma P c k A B u u' v v' :
  csem_wf_ty phi (P :: Gamma) A -> csem_wf_ty phi (A :: P :: Gamma) B ->
  cgsem_tm_eq phi Gamma P c k u u' A -> cgsem_tm_eq phi Gamma P c k v v' (ty_subst1 u B) ->
  cgsem_tm_eq phi Gamma P c k (pair u v) (pair u' v') (TSigma A B).
Proof.
  intros HA HB Hu Hv; pose proof (proj1 HA) as HG.
  pose proof (cgsem_tm_trans _ _ _ _ _ _ _ _ _ Hu (cgsem_tm_sym _ _ _ _ _ _ _ _ Hu)) as Huu.
  pose proof (cgsem_ty_of _ _ _ c k _ _ (csem_ty_sigma _ _ _ _ _ _ HA HB)) as HS; split; [exact HS |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (cgsub_refl_l _ _ _ _ _ _ _ _ _ _ HG Hs G G' E) as El.
  destruct HS as (_ & l & HS); destruct (HS _ _ _ _ _ Hs G G El) as (R & D); cbn [ty_subst] in D.
  cbn [tm_subst ty_subst]; apply (proj2 (cper_sigma_iff _ _ _ _ _ _ _ _ G D)).
  set (cc := ceval (pair (tm_subst tau u) (tm_subst tau v)) rho delta).
  set (cc' := ceval (pair (tm_subst tau' u') (tm_subst tau' v')) rho' delta).
  assert (Rc : creg cc) by apply creg_eval, G.
  assert (Rc' : creg cc') by apply creg_eval, G'.
  pose proof (proj2 Hu _ _ _ _ _ Hs G G' E) as Pu.
  pose proof (proj2 Hv _ _ _ _ _ Hs G G' E) as Pv.
  destruct (cper_reg _ _ _ _ _ Pu) as (Ru & Ru').
  split; [exact Rc | split; [exact Rc' | split; [| split; [| split]]]].
  - exact (cper_ccof _ _ _ _ _ _ _ G (creg_fst _ Rc) (creg_fst _ Rc')
             (ccof_sym _ _ (ccof_fst_pair _ _ _ _ G)) (ccof_sym _ _ (ccof_fst_pair _ _ _ _ G')) Pu).
  - destruct (cgsem_family_at _ _ _ _ _ _ _ _ _ _ _ _ _ HB Huu Hs G G' E) as (lT & T).
    apply (proj2 (cper_teq _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ru G) G T)) in Pv.
    refine (cper_ccof _ _ _ _ _ _ _ (cereg_ccons _ _ (creg_fst _ Rc) G) (creg_snd _ Rc) (creg_snd _ Rc')
              (ccof_sym _ _ (ccof_snd_pair _ _ _ _ G)) (ccof_sym _ _ (ccof_snd_pair _ _ _ _ G')) _).
    exact (cper_cenv_cof _ _ _ _ _ _ (cereg_ccons _ _ Ru G) (cereg_ccons _ _ (creg_fst _ Rc) G)
             (cenv_cof_ccons _ _ _ _ Ru (creg_fst _ Rc) G G
                (ccof_sym _ _ (ccof_fst_pair _ _ _ _ G)) (cenv_cof_refl _)) Pv).
  - intros d xi sigma m A1 B1 rho1 delta1 e [-> | ->] Hd;
      exfalso; exact (ceval_pair_ne _ _ _ _ _ _ _ _ _ _ Hd).
  - (* The second component, related to itself at the family's
       instance at the first component, at the instance at [a]. *)
    intros d xi sigma a Hd Ha.
    destruct (cgsub_kripke _ _ _ _ _ _ _ _ _ _ xi sigma HG Hs G G' E) as (Hs1 & G1 & G1' & E1).
    pose proof (cgsub_refl_l _ _ _ _ _ _ _ _ _ _ HG Hs1 G1 G1' E1) as E1l.
    pose proof (proj2 Hu _ _ _ _ _ Hs1 G1 G1' E1) as Pu1.
    pose proof (proj2 Hv _ _ _ _ _ Hs1 G1 G1' E1) as Pv1.
    rewrite ty_subst_subst1, ty_subst1_up in Pv1.
    destruct (cper_reg _ _ _ _ _ Ha) as (Ra & _).
    assert (Ga : cereg (ccons a (cenv_ren xi (cenv_shift sigma rho)))) by (apply cereg_ccons; assumption).
    destruct (csem_motive _ _ _ _ _ HB) as (lM & M).
    assert (Ha1 : cper (ty_subst tau A) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a
                    (ceval (tm_subst tau u) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))).
    { destruct Hd as [-> | ->].
      - exact (cper_fst_pair _ _ _ _ _ _ _ _ _ _ G1 G Ha).
      - exact (cper_trans _ _ _ _ _ _ G1 (cper_fst_pair _ _ _ _ _ _ _ _ _ _ G1 G' Ha)
                 (cper_sym _ _ _ _ _ G1 Pu1)). }
    pose proof (M _ _ _ _ _ _ _ Hs1 G1 G1 (proj1 E1l) Ha1) as T.
    destruct Hd as [-> | ->]; apply (cper_snd_at_pair _ _ _ _ _ _ _ _ _ _ Ga); try assumption;
      apply (proj2 (cper_teq _ _ _ _ _ _ _ _ _ Ga G1 T)).
    + exact (cper_refl _ _ _ _ _ G1 Pv1).
    + exact (cper_refl_r _ _ _ _ _ G1 Pv1).
Qed.

(** * The singleton type *)

Lemma csem_singleton_fam phi Gamma A a1 :
  csem_wf_ty phi Gamma A -> csem_has_ty phi Gamma a1 A ->
  csem_wf_ty phi (A :: Gamma) (TId (ty_ren S A) (var 0) (tm_ren S a1)).
Proof.
  intros HA Ha1; apply csem_wf_id; [exact (csem_ty_wk _ _ _ _ _ HA HA) | |].
  - apply csem_var; [exact (proj1 (csem_ty_wk _ _ _ _ _ HA HA)) | apply in_here].
  - exact (csem_tm_wk _ _ _ _ _ _ HA Ha1).
Qed.

Corollary csem_wf_singleton phi Gamma A a1 :
  csem_wf_ty phi Gamma A -> csem_has_ty phi Gamma a1 A -> csem_wf_ty phi Gamma (singleton A a1).
Proof.
  intros HA Ha1; unfold singleton.
  exact (csem_ty_sigma _ _ _ _ _ _ HA (csem_singleton_fam _ _ _ _ HA Ha1)).
Qed.

(** An element of the singleton type from its two components, the
    guarded counterpart of ScontrTyping.v's [has_ty_pair_singleton]. *)
Theorem cgsem_pair_singleton phi Gamma P c k A a1 u u' q q' :
  csem_wf_ty phi (P :: Gamma) A -> csem_has_ty phi (P :: Gamma) a1 A ->
  cgsem_tm_eq phi Gamma P c k u u' A -> cgsem_tm_eq phi Gamma P c k q q' (TId A u a1) ->
  cgsem_tm_eq phi Gamma P c k (pair u q) (pair u' q') (singleton A a1).
Proof.
  intros HA Ha1 Hu Hq; unfold singleton.
  apply cgsem_pair; [exact HA | exact (csem_singleton_fam _ _ _ _ HA Ha1) | exact Hu |].
  rewrite singleton_fam_subst; exact Hq.
Qed.

(** * Examples *)

(** The pair of [true] and NbeSemGuardId.v's guarded identity pair, an
    element of the singleton type at [true]. *)
Example cgsem_pair_singleton_var :
  cgsem_tm_eq [] [] (TPath TBool ttrue ttrue) ctop (plam ttrue)
    (pair ttrue (idpair ctop (var 0))) (pair ttrue (idpair ctop (var 0))) (singleton TBool ttrue).
Proof.
  pose proof cgsem_idpair_var as Hq; pose proof (proj1 (proj1 Hq)) as HG.
  apply cgsem_pair_singleton; [apply csem_bool, HG | apply csem_true, HG | | exact Hq].
  exact (cgsem_tm_of _ _ _ _ _ _ _ _ (csem_true _ _ HG)).
Qed.
