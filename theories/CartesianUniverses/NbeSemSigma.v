(** The semantic rules of [Σ] in C4's completeness model (C4's Norm,
    part (n3d8d2c), docs/plans/c4-norm.md): congruence of pairing and
    of the projections, their computation rules and η (NbeSemJudg.v
    states the judgments, NbeSemForm.v the rule of [Σ] formation,
    NbeSemSigmaRel.v the relation at [Σ] and the projections).

    Source: Written here, following C3's NbeSemSigma.v
    (CartesianCircle), its rules named above. C3's file follows Abel,
    Normalization by Evaluation: Dependent Types and Impredicativity,
    habilitation thesis, LMU München, end of §4.4 (p. 47), through
    C2's and C1c's. Departures:
    - C3's relation at [Σ] is a clause of [cper]; C4's is read from
      any derivation at the [Σ] type ([cper_sigma_iff]).
    - C4's relation asks also, of each side under every renaming and
      stage, its second projection at a first projection related to its
      own ([csnd_at]). A pair's is its second component
      ([cper_snd_at_pair]), related to itself at the family's instance
      at its first component, which the related first projection
      gives by the family's judgment; the pair of η's right side takes
      it from the left side's clause. So the rules give this clause
      for pairs by their second components, as the plan's open point
      on what [cagree] asks expected.
    - A pair never reads as a neutral, so the clause for neutral
      readings at [Σ] holds of it vacuously, as in C3.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Instances, CartesianUniverses.NbeSemSigmaRel,
    CartesianUniverses.NbeSigmaRel, CartesianUniverses.SubstLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianUniverses Require Export NbeSemSigmaRel.
From Loquat.CartesianUniverses Require Import NbeSigmaRel SubstLaws.
Import ListNotations.

(** * Pairs under a renaming and a stage *)

(** The first projection of a pair, renamed and shifted, is its first
    component under the renamed and shifted environment. *)
Lemma cper_fst_pair X rhoX deltaX a s w rho delta xi sigma : cereg rhoX -> cereg rho ->
  cper X rhoX deltaX a (cfst (cren xi (comp_shift sigma (ceval (pair s w) rho delta)))) ->
  cper X rhoX deltaX a (ceval s (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)).
Proof.
  intros GX G P.
  assert (GW : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G).
  refine (cper_r_ccof _ _ _ _ _ _ GX (creg_eval _ _ _ GW) (ccof_fst_pair _ w _ _ GW) _).
  exact (cper_r_eq _ _ _ _ _ _ GX (creg_fst _ (creg_eval _ _ _ GW))
           (comp_eq_fst _ _ (comp_eq_eval_kripke _ xi sigma rho delta G)) P).
Qed.

(** The second projection of a pair at any first projection, renamed
    and shifted, is related as its second component. *)
Lemma cper_snd_at_pair X rhoX deltaX s w rho delta xi sigma a : cereg rhoX -> cereg rho -> creg a ->
  cper X rhoX deltaX (ceval w (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
    (ceval w (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) ->
  cper X rhoX deltaX (csnd_at (cren xi (comp_shift sigma (ceval (pair s w) rho delta))) a)
    (csnd (cren xi (comp_shift sigma (ceval (pair s w) rho delta)))).
Proof.
  intros GX G Ra P.
  assert (GW : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G).
  pose proof (creg_eval (pair s w) _ (dcomp sigma delta) GW) as Rp.
  pose proof (comp_eq_sym _ _ (comp_eq_eval_kripke (pair s w) xi sigma rho delta G)) as Ep.
  refine (cper_ext _ _ _ _ _ _ _ GX (comp_eq_snd_at _ _ _ _ Ep (comp_eq_refl a)) (comp_eq_snd _ _ Ep)
            (creg_snd_at _ _ (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G))) Ra)
            (creg_snd _ (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G)))) _).
  exact (cper_ccof _ _ _ _ _ _ _ GX (creg_snd_at _ _ Rp Ra) (creg_snd _ Rp)
           (ccof_sym _ _ (ccof_snd_at_pair _ _ _ _ a GW)) (ccof_sym _ _ (ccof_snd_pair _ _ _ _ GW)) P).
Qed.

(** * Congruence *)

Theorem csem_pair phi Gamma A B u u' v v' :
  csem_wf_ty phi Gamma A -> csem_wf_ty phi (A :: Gamma) B ->
  csem_tm_eq phi Gamma u u' A -> csem_tm_eq phi Gamma v v' (ty_subst1 u B) ->
  csem_tm_eq phi Gamma (pair u v) (pair u' v') (TSigma A B).
Proof.
  intros HA HB Hu Hv; pose proof (proj1 HA) as HG.
  pose proof (csem_tm_trans _ _ _ _ _ _ Hu (csem_tm_sym _ _ _ _ _ Hu)) as Huu.
  pose proof (csem_ty_sigma _ _ _ _ _ _ HA HB) as HS; split; [exact HS |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hs) G G' E) as El.
  destruct HS as (_ & l & HS); destruct (HS _ _ _ _ _ Hs G G El) as (R & D); cbn [ty_subst] in D.
  cbn [tm_subst ty_subst]; apply (proj2 (cper_sigma_iff _ _ _ _ _ _ _ _ G D)).
  set (c := ceval (pair (tm_subst tau u) (tm_subst tau v)) rho delta).
  set (c' := ceval (pair (tm_subst tau' u') (tm_subst tau' v')) rho' delta).
  assert (Rc : creg c) by apply creg_eval, G.
  assert (Rc' : creg c') by apply creg_eval, G'.
  pose proof (proj2 Hu _ _ _ _ _ Hs G G' E) as Pu.
  pose proof (proj2 Hv _ _ _ _ _ Hs G G' E) as Pv.
  destruct (cper_reg _ _ _ _ _ Pu) as (Ru & Ru').
  split; [exact Rc | split; [exact Rc' | split; [| split; [| split]]]].
  - exact (cper_ccof _ _ _ _ _ _ _ G (creg_fst _ Rc) (creg_fst _ Rc')
             (ccof_sym _ _ (ccof_fst_pair _ _ _ _ G)) (ccof_sym _ _ (ccof_fst_pair _ _ _ _ G')) Pu).
  - destruct (csem_family_at _ _ _ _ _ _ _ _ _ _ HB Huu Hs G G' E) as (lT & T).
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
    destruct (csem_kripke _ _ _ _ _ _ _ xi sigma HG Hs G G' E) as (Hs1 & G1 & G1' & E1).
    pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hs1) G1 G1' E1) as E1l.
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
    pose proof (M _ _ _ _ _ _ _ Hs1 G1 G1 E1l Ha1) as T.
    destruct Hd as [-> | ->]; apply (cper_snd_at_pair _ _ _ _ _ _ _ _ _ _ Ga); try assumption;
      apply (proj2 (cper_teq _ _ _ _ _ _ _ _ _ Ga G1 T)).
    + exact (cper_refl _ _ _ _ _ G1 Pv1).
    + exact (cper_refl_r _ _ _ _ _ G1 Pv1).
Qed.

Theorem csem_fst phi Gamma A B t t' :
  csem_tm_eq phi Gamma t t' (TSigma A B) -> csem_tm_eq phi Gamma (fst t) (fst t') A.
Proof.
  intros ((HG & lS & HS) & H); split.
  - split; [exact HG |]; exists lS; intros delta tau rho tau' rho' Hs G G' E.
    destruct (HS _ _ _ _ _ Hs G G' E) as (R & D); cbn [ty_subst] in D.
    destruct (teq_sigma_rel _ _ _ _ _ _ _ _ _ _ _ D) as (RA0 & _ & DA & _); exists RA0; exact DA.
  - intros delta tau rho tau' rho' Hs G G' E; cbn [tm_subst].
    pose proof (H _ _ _ _ _ Hs G G' E) as P0; cbn [ty_subst] in P0.
    pose proof P0 as (l & R & D & _).
    apply (cper_sigma_iff _ _ _ _ _ _ _ _ G D) in P0 as (_ & _ & P & _).
    exact (cper_ccof _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G')
             (ccof_sym _ _ (ccof_eval_fst _ _ _ G)) (ccof_sym _ _ (ccof_eval_fst _ _ _ G')) P).
Qed.

Theorem csem_snd phi Gamma A B t t' :
  csem_wf_ty phi (A :: Gamma) B ->
  csem_tm_eq phi Gamma t t' (TSigma A B) ->
  csem_tm_eq phi Gamma (snd t) (snd t') (ty_subst1 (fst t) B).
Proof.
  intros HB Ht.
  pose proof (csem_tm_trans _ _ _ _ _ _ Ht (csem_tm_sym _ _ _ _ _ Ht)) as Htt.
  pose proof (csem_fst _ _ _ _ _ _ Htt) as Hf.
  split; [exact (csem_wf_subst1 _ _ _ _ _ HB Hf) |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (proj2 Ht _ _ _ _ _ Hs G G' E) as P0; cbn [ty_subst] in P0.
  pose proof P0 as (l & R & D & _).
  apply (cper_sigma_iff _ _ _ _ _ _ _ _ G D) in P0 as (Rc & _ & _ & P & _).
  destruct (csem_family_at _ _ _ _ _ _ _ _ _ _ HB Hf Hs G G' E) as (lT & T).
  pose proof (creg_eval (tm_subst tau (fst t)) _ delta G) as Rf.
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Rf G) G T)).
  cbn [tm_subst] in Rf |- *.
  refine (cper_ccof _ _ _ _ _ _ _ (cereg_ccons _ _ Rf G) (creg_eval _ _ _ G) (creg_eval _ _ _ G')
            (ccof_sym _ _ (ccof_eval_snd _ _ _ G)) (ccof_sym _ _ (ccof_eval_snd _ _ _ G')) _).
  exact (cper_cenv_cof _ _ _ _ _ _ (cereg_ccons _ _ (creg_fst _ Rc) G) (cereg_ccons _ _ Rf G)
           (cenv_cof_ccons _ _ _ _ (creg_fst _ Rc) Rf G G
              (ccof_sym _ _ (ccof_eval_fst _ _ _ G)) (cenv_cof_refl _)) P).
Qed.

(** * Computation rules and η *)

Theorem csem_fst_beta phi Gamma A B u v :
  csem_wf_ty phi Gamma A -> csem_wf_ty phi (A :: Gamma) B ->
  csem_has_ty phi Gamma u A -> csem_has_ty phi Gamma v (ty_subst1 u B) ->
  csem_tm_eq phi Gamma (fst (pair u v)) u A.
Proof.
  intros _ _ (HA & H) _; split; [exact HA |]; intros delta tau rho tau' rho' Hs G G' E.
  cbn [tm_subst].
  exact (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G)
           (ccof_sym _ _ (ccof_trans _ _ _ (ccof_eval_fst _ _ _ G) (ccof_fst_pair _ _ _ _ G)))
           (H _ _ _ _ _ Hs G G' E)).
Qed.

Theorem csem_snd_beta phi Gamma A B u v :
  csem_wf_ty phi Gamma A -> csem_wf_ty phi (A :: Gamma) B ->
  csem_has_ty phi Gamma u A -> csem_has_ty phi Gamma v (ty_subst1 u B) ->
  csem_tm_eq phi Gamma (snd (pair u v)) v (ty_subst1 u B).
Proof.
  intros _ _ _ (HB & H); split; [exact HB |]; intros delta tau rho tau' rho' Hs G G' E.
  cbn [tm_subst].
  exact (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G)
           (ccof_sym _ _ (ccof_trans _ _ _ (ccof_eval_snd _ _ _ G) (ccof_snd_pair _ _ _ _ G)))
           (H _ _ _ _ _ Hs G G' E)).
Qed.

Theorem csem_pair_eta phi Gamma A B t :
  csem_has_ty phi Gamma t (TSigma A B) ->
  csem_tm_eq phi Gamma t (pair (fst t) (snd t)) (TSigma A B).
Proof.
  intros (HS & H); split; [exact HS |]; intros delta tau rho tau' rho' Hs G G' E.
  pose proof (H _ _ _ _ _ Hs G G' E) as P0; cbn [ty_subst tm_subst] in *.
  pose proof P0 as (l & R & D & _).
  apply (cper_sigma_iff _ _ _ _ _ _ _ _ G D) in P0 as (Rc & Rc' & P1 & P2 & P3 & P4).
  apply (cper_sigma_iff _ _ _ _ _ _ _ _ G D).
  set (c := ceval (tm_subst tau t) rho delta) in *.
  set (c' := ceval (tm_subst tau' t) rho' delta) in *.
  set (d := ceval (pair (fst (tm_subst tau' t)) (snd (tm_subst tau' t))) rho' delta).
  assert (Rd : creg d) by apply creg_eval, G'.
  split; [exact Rc | split; [exact Rd | split; [| split; [| split]]]].
  - exact (cper_r_ccof _ _ _ _ _ _ G (creg_fst _ Rd)
             (ccof_sym _ _ (ccof_trans _ _ _ (ccof_fst_pair _ _ _ _ G') (ccof_eval_fst _ _ _ G'))) P1).
  - destruct (cper_reg _ _ _ _ _ P1) as (Rf & _).
    exact (cper_r_ccof _ _ _ _ _ _ (cereg_ccons _ _ Rf G) (creg_snd _ Rd)
             (ccof_sym _ _ (ccof_trans _ _ _ (ccof_snd_pair _ _ _ _ G') (ccof_eval_snd _ _ _ G'))) P2).
  - intros d0 xi sigma m A1 B1 rho1 delta1 e [-> | ->] Hd.
    + exact (P3 c xi sigma m A1 B1 rho1 delta1 e (or_introl eq_refl) Hd).
    + exfalso; exact (ceval_pair_ne _ _ _ _ _ _ _ _ _ _ Hd).
  - intros d0 xi sigma a [-> | ->] Ha; [exact (P4 c xi sigma a (or_introl eq_refl) Ha) |].
    (* The right side's second component is the second projection of
       [t] under the right pair, related to itself by its clause. *)
    set (rho1' := cenv_ren xi (cenv_shift sigma rho')).
    assert (G1 : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G).
    assert (G1' : cereg rho1') by (apply cereg_ren, cereg_shift, G').
    destruct (cper_reg _ _ _ _ _ Ha) as (Ra & _).
    assert (Ga : cereg (ccons a (cenv_ren xi (cenv_shift sigma rho)))) by (apply cereg_ccons; assumption).
    pose proof (comp_eq_eval_kripke (tm_subst tau' t) xi sigma rho' delta G') as Et.
    set (cc := cren xi (comp_shift sigma c')) in Et.
    set (r := ceval (tm_subst tau' t) rho1' (dcomp sigma delta)) in Et.
    assert (Rr : creg r) by apply creg_eval, G1'.
    assert (Rcc : creg cc) by (apply creg_ren, creg_shift, Rc').
    apply (cper_fst_pair _ _ _ _ _ _ _ _ _ _ G1 G') in Ha.
    assert (Ha' : cper (ty_subst tau A) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a (cfst cc)).
    { refine (cper_r_eq _ _ _ _ _ _ G1 (creg_fst _ Rcc) (comp_eq_fst _ _ (comp_eq_sym _ _ Et)) _).
      exact (cper_r_ccof _ _ _ _ _ _ G1 (creg_fst _ Rr) (ccof_eval_fst _ _ _ G1') Ha). }
    pose proof (cper_refl_r _ _ _ _ _ Ga (P4 c' xi sigma a (or_intror eq_refl) Ha')) as Q.
    apply (cper_snd_at_pair _ _ _ _ _ _ _ _ _ _ Ga G' Ra).
    refine (cper_ccof _ _ _ _ _ _ _ Ga (creg_eval _ _ _ G1') (creg_eval _ _ _ G1')
              (ccof_sym _ _ (ccof_eval_snd _ _ _ G1')) (ccof_sym _ _ (ccof_eval_snd _ _ _ G1')) _).
    exact (cper_ext _ _ _ _ _ _ _ Ga (comp_eq_snd _ _ Et) (comp_eq_snd _ _ Et)
             (creg_snd _ Rr) (creg_snd _ Rr) Q).
Qed.

(** * Examples *)

(** The pair of [true] and [false] is a pair of booleans. *)
Example csem_pair_bool : csem_has_ty nil nil (pair ttrue tfalse) (TSigma TBool TBool).
Proof.
  pose proof (csem_bool _ _ (csem_ctx_nil [])) as Hb.
  apply csem_pair; [exact Hb | | apply csem_true, csem_ctx_nil | apply csem_false, csem_ctx_nil].
  apply csem_bool, csem_ctx_cons; [apply csem_ctx_nil | exact Hb].
Qed.
