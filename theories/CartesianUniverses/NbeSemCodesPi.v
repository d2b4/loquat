(** The semantic rules of C4's completeness model for the codes of [Π]
    and [Σ] (C4's Norm, part (n3d8e5c), docs/plans/c4-norm.md): codes
    whose domains are equal at a universe, and whose families are equal
    there over the domain's decoding, are equal at the universe
    (Typing.v's [E_cpi] and [E_csigma]; NbeSemJudg.v states the
    judgments).
    Since part (n3d8g7c5b2b2b) the rules take the codes' Kan clauses
    as hypotheses ([csem_kan], NbeSemJudg.v).

    Source: Written here. C3 (CartesianCircle) has no universes. A code
    that evaluates to the code of a type [A] under its environment is
    related at [TU l] by [urel] (NbePer.v) when [A]'s substitutions are
    equal at the level [l] ([csem_ty_lvl]) and the code reads back
    alike: [univ_rel] and [unat] ask the decodings, at the environments
    the codes' readings hold, which are cofinal with the code's
    (NbeSemElCodes.v's [cenv_cof_ccon]). For [Π] and [Σ], [A] is the
    type former at the decodings of the parts (NbeSemForm.v's
    [csem_ty_lvl_pi] and [csem_ty_lvl_sigma], NbeSemEl.v's
    [csem_el_lvl]), and the readback is NbeUrbCodes.v's, the family's
    relation at the fresh variable reflected at the domain's decoding
    giving the family's readback.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Instances, CartesianUniverses.NbeSemElCodes,
    CartesianUniverses.NbeUrbCodes, CartesianUniverses.NbeSemForm,
    CartesianUniverses.NbePerLaws, CartesianUniverses.NbePerLeft,
    CartesianUniverses.NbeNeApp, CartesianUniverses.NbeCofReadings,
    CartesianUniverses.NbeCofLevels, CartesianUniverses.NbeRenLaws,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeSubst, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianUniverses Require Export NbeSemElCodes NbeUrbCodes.
From Loquat.CartesianUniverses Require Import NbeSemForm NbePerLaws NbePerLeft NbeNeApp NbeCofReadings
  NbeCofLevels NbeRenLaws NbeSemDsubst NbeSubst.
Import ListNotations.

(** * Codes of a type under their environment, at a universe *)

(** Computations that read back alike at a universe read back alike at
    the identity stage and renaming. *)
Lemma urb_rel_id j c c' : creg c -> creg c' -> urb_rel j c c' -> exists t, urb j c t /\ urb j c' t.
Proof.
  intros C C' H; destruct (H (fun n => n) dvar) as (t & B & B'); exists t.
  assert (F : forall d, creg d -> urb j (cren (fun n => n) (comp_shift dvar d)) t -> urb j d t).
  { intros d Rd; apply (urb_eq _ _ _ _ (proj1 Rd)).
    intros m s; eapply req_trans; [apply rd_ren_id | apply (comp_eq_shift_dvar _ Rd)]. }
  split; [apply F; assumption | apply F; assumption].
Qed.

(** Codes of types equal at the level [l] at every stage and renaming
    are related by [univ_rel] at that level. *)
Lemma univ_ccon_lvl l t A rho delta t' A' rho' delta' : cereg rho -> cereg rho' ->
  ccon t A -> ccon t' A' ->
  (forall xi sigma, cteq l A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
                      A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta')) ->
  univ_rel (teq l) (ceval t rho delta) (ceval t' rho' delta').
Proof.
  intros G G' H H' HA; pose proof (creg_eval t _ delta G) as C; pose proof (creg_eval t' _ delta' G') as C'.
  split; [exact C | split; [exact C' |]]; intros xi sigma; right.
  destruct (ccon_read t A rho delta sigma H) as (A1 & d1 & K).
  destruct (ccon_read t' A' rho' delta' sigma H') as (A1' & d1' & K').
  destruct (ccon_ccode_eq _ _ _ _ _ _ _ H K) as (-> & ->).
  destruct (ccon_ccode_eq _ _ _ _ _ _ _ H' K') as (-> & ->).
  destruct (HA xi sigma) as (R & D).
  exists A, (dcomp sigma delta), A', (dcomp sigma delta'), R; split; [exact K | split; [exact K' |]].
  apply (proj1 (teq_cof_lvl _ _ _ _ _ _ _ _ D (cereg_ren _ _ (cereg_shift _ _ G))
                  (cereg_ren _ _ (cereg_shift _ _ G'))));
    [apply cereg_ren, cereg_code, C | apply cereg_ren, cereg_code, C' | |];
    apply cenv_cof_ren, cenv_cof_sym; eapply cenv_cof_ccon; eassumption.
Qed.

(** The codes of a type equal to itself at the level [l] at every stage
    and renaming persist and are natural at that level. *)
Lemma unat_ccon_lvl l t A rho delta : cereg rho -> ccon t A ->
  (forall xi sigma, cteq l A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
                      A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) ->
  unat (teq l) (ceval t rho delta).
Proof.
  intros G H HA; pose proof (creg_eval t _ delta G) as C.
  split; [intros sigma _ _ _ s; left; exact (ccon_read _ _ _ _ _ H) |].
  split; [| split; [intros xi sigma s A1 d1 e _ He; destruct (ccon_ne _ _ _ _ _ _ H He) | exact (ccon_cheads _ _ _ _ H)]].
  intros xi sigma s A1 d1 A2 d2 K1 K2.
  destruct (ccon_ccode_eq _ _ _ _ _ _ _ H K1) as (-> & ->).
  destruct (ccon_ccode_eq _ _ _ _ _ _ _ H K2) as (-> & ->).
  destruct (HA xi (dcomp s sigma)) as (R & D); exists R.
  assert (Gr : cereg (cenv_ren xi (cenv_shift (dcomp s sigma) rho))) by apply cereg_ren, cereg_shift, G.
  assert (Gr' : cereg (cenv_ren xi (cenv_shift s (cenv_shift sigma rho))))
    by apply cereg_ren, cereg_shift, cereg_shift, G.
  pose proof (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D Gr Gr) _ _ _ _ Gr Gr' (ceenv_refl _) (seq_refl _)
                (ceenv_ren _ _ _ (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G))) (dcomp_assoc _ _ _)) as D1.
  apply (proj1 (teq_cof_lvl _ _ _ _ _ _ _ _ D1 Gr Gr'));
    [apply cereg_ren, cereg_code, C | apply cereg_ren, cereg_shift, cereg_code, C | |].
  - apply cenv_cof_ren, cenv_cof_sym; eapply cenv_cof_ccon; eassumption.
  - apply cenv_cof_ren, cenv_cof_shift, cenv_cof_sym; eapply cenv_cof_ccon; eassumption.
Qed.

(** A code that evaluates, under every substitution, to the code of
    the substituted [A], and another that evaluates to the code of the
    substituted [A'], are equal at [TU l] when [A] and [A'] are equal at
    the level [l] and the codes read back alike at [l]. *)
Lemma csem_code_lvl phi Gamma l t t' A A' : csem_ctx phi Gamma ->
  (forall tau, ccon (tm_subst tau t) (ty_subst tau A)) ->
  (forall tau, ccon (tm_subst tau t') (ty_subst tau A')) ->
  csem_ty_lvl phi Gamma l A A' ->
  (forall delta tau rho tau' rho', Instances.sat delta phi -> cereg rho -> cereg rho' ->
     csub_per Gamma delta tau rho tau' rho' ->
     urb_rel l (ceval (tm_subst tau t) rho delta) (ceval (tm_subst tau' t') rho' delta)) ->
  csem_kan phi Gamma l t -> csem_kan phi Gamma l t' -> csem_tm_eq phi Gamma t t' (TU l).
Proof.
  intros HG Ht Ht' HA HU Kt Kt'; split; [apply csem_univ, HG |].
  intros delta tau rho tau' rho' Hs G G' E; cbn [ty_subst].
  apply (proj2 (cper_univ_iff _ _ _ _ _)).
  assert (K : forall tau1 rho1 tau2 rho2 xi sigma, cereg rho1 -> cereg rho2 ->
            csub_per Gamma delta tau1 rho1 tau2 rho2 ->
            cteq l (ty_subst tau1 A) (cenv_ren xi (cenv_shift sigma rho1)) (dcomp sigma delta)
              (ty_subst tau2 A') (cenv_ren xi (cenv_shift sigma rho2)) (dcomp sigma delta)).
  { intros tau1 rho1 tau2 rho2 xi sigma G1 G2 E1.
    destruct (csem_kripke _ _ _ _ _ _ _ xi sigma HG Hs G1 G2 E1) as (Hs' & G3 & G3' & E3).
    exact (HA _ _ _ _ _ Hs' G3 G3' E3). }
  pose proof (csem_ctx_csctx _ _ _ HG Hs) as HC.
  split; [apply (univ_ccon_lvl _ _ (ty_subst tau A) _ _ _ (ty_subst tau' A'));
    [exact G | exact G' | apply Ht | apply Ht' | intros xi sigma; apply K; assumption] |].
  split; [exact (HU _ _ _ _ _ Hs G G' E) |].
  split; [apply (unat_ccon_lvl _ _ (ty_subst tau A)); [exact G | apply Ht |]
         | split; [apply (unat_ccon_lvl _ _ (ty_subst tau' A')); [exact G' | apply Ht' |]
                  | split; [exact (Kt _ _ _ _ _ Hs G G' E)
                          | exact (Kt' _ _ _ _ _ Hs G' G (csub_per_sym _ _ HC _ _ _ _ G G' E))]]];
    intros xi sigma.
  - apply (cteq_refl _ _ _ _ (ty_subst tau A') (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta));
      [apply cereg_ren, cereg_shift, G | apply cereg_ren, cereg_shift, G |].
    apply K; [exact G | exact G | exact (csub_per_refl_l _ _ _ _ _ _ HC G G' E)].
  - apply (cteq_refl _ _ _ _ (ty_subst tau' A) (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta));
      [apply cereg_ren, cereg_shift, G' | apply cereg_ren, cereg_shift, G' |].
    apply cteq_sym; [apply cereg_ren, cereg_shift, G' | apply cereg_ren, cereg_shift, G' |].
    apply K; [exact G' | exact G' | exact (csub_per_refl_r _ _ _ _ _ _ HC G G' E)].
Qed.

(** * Families over the decoding of a code *)

(** Families equal at a universe over the decoding of a code read back
    alike at the fresh variable, reflected at the decodings of codes
    equal at the universe, at every stage and renaming. *)
Lemma urb_family phi Gamma l a a' b b' : csem_tm_eq phi Gamma a a' (TU l) ->
  csem_tm_eq phi (TEl a :: Gamma) b b' (TU l) ->
  forall delta tau rho tau' rho', Instances.sat delta phi -> cereg rho -> cereg rho' ->
    csub_per Gamma delta tau rho tau' rho' -> forall xi sigma, exists tb,
    urb l (ceval (tm_subst (up tau) b)
             (cfresh (TEl (tm_subst tau a)) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
             (dcomp sigma delta)) tb /\
    urb l (ceval (tm_subst (up tau') b')
             (cfresh (TEl (tm_subst tau' a')) (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta))
             (dcomp sigma delta)) tb.
Proof.
  intros ((HG & _) & Ha) (_ & Hb) delta tau rho tau' rho' Hs G G' E xi sigma.
  destruct (csem_kripke _ _ _ _ _ _ _ (fun n => S (xi n)) sigma HG Hs G G' E) as (Hs' & G1 & G1' & E1).
  assert (Gr : cereg (cenv_ren S (cenv_ren xi (cenv_shift sigma rho)))) by apply cereg_ren, cereg_ren, cereg_shift, G.
  assert (Gr' : cereg (cenv_ren S (cenv_ren xi (cenv_shift sigma rho'))))
    by apply cereg_ren, cereg_ren, cereg_shift, G'.
  assert (E2 : csub_per Gamma (dcomp sigma delta) tau (cenv_ren S (cenv_ren xi (cenv_shift sigma rho)))
                 tau' (cenv_ren S (cenv_ren xi (cenv_shift sigma rho')))).
  { apply (csub_per_ext _ (dcomp sigma delta) _ _ _ _ _ _ _ G1 Gr G1' Gr'); [| | apply seq_refl | exact E1];
      apply ceenv_sym, ceenv_ren_comp. }
  pose proof (Ha _ _ _ _ _ Hs' Gr Gr' E2) as Ua; apply cper_univ_iff in Ua.
  assert (Hv : nterm (var 0))
    by (split; [intros [H | H]; discriminate | intros [H | (r & H)]; discriminate]).
  pose proof (cteq_cper _ _ _ _ _ _ _ Gr Gr' (teq_decode_urel _ _ _ _ _ _ _ Gr Gr' Ua)) as D.
  pose proof (creflect_rel_lvl _ _ _ _ _ _ _ _ (var 0) Gr Gr' Hv D) as Hx.
  destruct (cper_reg _ _ _ _ _ Hx) as (Rx & Rx').
  pose proof (csub_per_up _ _ _ _ _ _ (TEl a) _ _ Gr Gr' E2 Hx) as E3.
  pose proof (Hb _ _ _ _ _ Hs' (cereg_ccons _ _ Rx Gr) (cereg_ccons _ _ Rx' Gr') E3) as Ub.
  apply cper_univ_iff in Ub; destruct Ub as ((C & C' & _) & Ub & _).
  exact (urb_rel_id _ _ _ C C' Ub).
Qed.

(** * The rules *)

Lemma csem_cpi phi Gamma l a a' b b' : csem_tm_eq phi Gamma a a' (TU l) ->
  csem_tm_eq phi (TEl a :: Gamma) b b' (TU l) -> csem_kan phi Gamma l (cpi a b) -> csem_kan phi Gamma l (cpi a' b') ->
  csem_tm_eq phi Gamma (cpi a b) (cpi a' b') (TU l).
Proof.
  intros Ha Hb K K'; pose proof (proj1 (proj1 Ha)) as HG.
  apply (csem_code_lvl _ _ _ _ _ (TPi (TEl a) (TEl b)) (TPi (TEl a') (TEl b')) HG);
    [intros tau n rho delta; reflexivity | intros tau n rho delta; reflexivity | | | exact K | exact K'].
  - pose proof (csem_ty_lvl_pi _ _ _ _ _ _ _ _ HG (csem_el_lvl _ _ _ _ _ Ha) (csem_el_lvl _ _ _ _ _ Hb)) as H.
    rewrite Nat.max_id in H; exact H.
  - intros delta tau rho tau' rho' Hs G G' E; cbn [tm_subst].
    apply urb_rel_cpi; [exact G | exact G' | | exact (urb_family _ _ _ _ _ _ _ Ha Hb _ _ _ _ _ Hs G G' E)].
    pose proof (proj2 Ha _ _ _ _ _ Hs G G' E) as U; apply cper_univ_iff in U; exact (proj1 (proj2 U)).
Qed.

Lemma csem_csigma phi Gamma l a a' b b' : csem_tm_eq phi Gamma a a' (TU l) ->
  csem_tm_eq phi (TEl a :: Gamma) b b' (TU l) -> csem_kan phi Gamma l (csigma a b) -> csem_kan phi Gamma l (csigma a' b') ->
  csem_tm_eq phi Gamma (csigma a b) (csigma a' b') (TU l).
Proof.
  intros Ha Hb K K'; pose proof (proj1 (proj1 Ha)) as HG.
  apply (csem_code_lvl _ _ _ _ _ (TSigma (TEl a) (TEl b)) (TSigma (TEl a') (TEl b')) HG);
    [intros tau n rho delta; reflexivity | intros tau n rho delta; reflexivity | | | exact K | exact K'].
  - pose proof (csem_ty_lvl_sigma _ _ _ _ _ _ _ _ HG (csem_el_lvl _ _ _ _ _ Ha) (csem_el_lvl _ _ _ _ _ Hb)) as H.
    rewrite Nat.max_id in H; exact H.
  - intros delta tau rho tau' rho' Hs G G' E; cbn [tm_subst].
    apply urb_rel_csigma; [exact G | exact G' | | exact (urb_family _ _ _ _ _ _ _ Ha Hb _ _ _ _ _ Hs G G' E)].
    pose proof (proj2 Ha _ _ _ _ _ Hs G G' E) as U; apply cper_univ_iff in U; exact (proj1 (proj2 U)).
Qed.

(** * Examples *)

(** In the empty context, the code of [bool → bool] has the type
    [TU 0], given the Kan clauses of the codes, and so its decoding is
    [bool → bool]. *)
Example csem_cpi_bool : (forall Gamma, csem_kan [] Gamma 0 (cbool 0)) -> csem_kan [] [] 0 (cpi (cbool 0) (cbool 0)) -> csem_has_ty [] [] (cpi (cbool 0) (cbool 0)) (TU 0) /\
  csem_ty_eq [] [] (TEl (cpi (cbool 0) (cbool 0))) (TPi (TEl (cbool 0)) (TEl (cbool 0))).
Proof.
  intros K0 K; assert (H : csem_has_ty [] [] (cpi (cbool 0) (cbool 0)) (TU 0)).
  { assert (Hb : csem_has_ty [] [] (cbool 0) (TU 0)) by (apply csem_cbool; [exact I | exact (K0 _)]).
    apply csem_cpi; [exact Hb | | exact K | exact K].
    apply csem_cbool; [apply csem_ctx_cons; [exact I | apply (csem_wf_el _ _ _ 0), Hb] | exact (K0 _)]. }
  split; [exact H | apply (csem_el_pi _ _ _ _ 0), H].
Qed.
