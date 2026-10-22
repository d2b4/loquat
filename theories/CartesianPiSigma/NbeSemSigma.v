(** The semantic rules of [Σ] in C1c's completeness model: congruence
    of pairing and of the projections, their computation rules and η
    (NbeSemJudg.v states the judgments, NbeSemForm.v the rule of [Σ]
    formation).

    Source: Written here, following Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.5 (p. 47), where semantic typing justifies the typing
    and equality rules. Departures:
    - Evaluation takes a fuel, so a projection of an evaluated term and
      the projection of its evaluation are related through the cofinal
      order, as a redex and its reduct are.
    - The rule of the second projection asks the family's validity, as
      the rule of application does (NbeSemPi.v).
    - A pair never reads as a neutral, so [cper]'s clause for neutral
      readings at [Σ] holds of it vacuously.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeSemPi, CartesianPiSigma.SubstLaws,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianPiSigma Require Export NbeSemPi.
From Loquat.CartesianPiSigma Require Import SubstLaws.
Import ListNotations.

(** * Projections of evaluated terms *)

Lemma ccof_eval_fst t rho delta : cereg rho ->
  ccof (ceval (fst t) rho delta) (cfst (ceval t rho delta)).
Proof.
  intros G; split; intros m.
  - exists m; intros sigma; destruct m as [| k]; [exact I |].
    apply rle_fst, eval_le; [lia | apply env_le_refl].
  - exists (S m); intros sigma; apply rle_fst, eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

Lemma ccof_eval_snd t rho delta : cereg rho ->
  ccof (ceval (snd t) rho delta) (csnd (ceval t rho delta)).
Proof.
  intros G; split; intros m.
  - exists m; intros sigma; destruct m as [| k]; [exact I |].
    apply rle_snd; [apply eval_le; [lia | apply env_le_refl] |].
    intros s; apply rle_fst, eval_le; [lia | apply env_le_refl].
  - exists (S m); intros sigma.
    apply rle_snd; [apply eval_le; [lia | apply cat_le; [exact G | lia]] |].
    intros s; apply rle_fst, eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

(** A computation that reads nothing at fuel [0] and, at each later
    fuel, what [u] evaluates to with one fuel less. *)
Lemma ccof_later c u rho delta : cereg rho -> (forall sigma, c 0 sigma = RBot) ->
  (forall m sigma, c (S m) sigma = eval m u (cat rho (S m)) delta sigma) ->
  ccof c (ceval u rho delta).
Proof.
  intros G H0 HS; split; intros m.
  - exists m; intros sigma; destruct m as [| k]; [rewrite H0; exact I |].
    rewrite HS; apply eval_le; [lia | apply env_le_refl].
  - exists (S m); intros sigma; rewrite HS; apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

Lemma ccof_fst_pair u v rho delta : cereg rho ->
  ccof (cfst (ceval (pair u v) rho delta)) (ceval u rho delta).
Proof. intros G; apply ccof_later; [exact G | reflexivity | reflexivity]. Qed.

Lemma ccof_snd_pair u v rho delta : cereg rho ->
  ccof (csnd (ceval (pair u v) rho delta)) (ceval v rho delta).
Proof. intros G; apply ccof_later; [exact G | reflexivity | reflexivity]. Qed.

(** An evaluated pair reads no neutral. *)
Lemma ceval_pair_ne u v rho delta m sigma A rho1 delta1 e :
  ceval (pair u v) rho delta m sigma <> RNe A rho1 delta1 e.
Proof. destruct m; discriminate. Qed.

(** * Congruence *)

Theorem csem_pair phi Gamma A B u u' v v' :
  csem_wf_ty phi Gamma A -> csem_wf_ty phi (A :: Gamma) B ->
  csem_tm_eq phi Gamma u u' A -> csem_tm_eq phi Gamma v v' (ty_subst1 u B) ->
  csem_tm_eq phi Gamma (pair u v) (pair u' v') (TSigma A B).
Proof.
  intros HA HB Hu Hv.
  pose proof (csem_tm_trans _ _ _ _ _ _ Hu (csem_tm_sym _ _ _ _ _ Hu)) as Huu.
  split; [exact (csem_ty_sigma _ _ _ _ _ _ HA HB) |].
  intros delta tau rho tau' rho' Hs G G' E; cbn [tm_subst ty_subst].
  set (c := ceval (pair (tm_subst tau u) (tm_subst tau v)) rho delta).
  set (c' := ceval (pair (tm_subst tau' u') (tm_subst tau' v')) rho' delta).
  assert (Rc : creg c) by apply creg_eval, G.
  assert (Rc' : creg c') by apply creg_eval, G'.
  pose proof (proj2 Hu _ _ _ _ _ Hs G G' E) as Pu.
  pose proof (proj2 Hv _ _ _ _ _ Hs G G' E) as Pv.
  destruct (cper_reg _ _ _ _ _ Pu) as (Ru & Ru').
  split; [exact Rc | split; [exact Rc' |]].
  split; [| split].
  - exact (cper_cle _ _ _ _ _ _ _ _ G G (cenv_cof_refl _)
             (ccof_sym _ _ (ccof_fst_pair _ _ _ _ G)) (ccof_sym _ _ (ccof_fst_pair _ _ _ _ G'))
             (creg_fst _ Rc) (creg_fst _ Rc') Pu).
  - pose proof (csem_family_at _ _ _ _ _ _ _ _ _ _ HB Huu Hs G G' E) as T.
    apply (cper_teq _ _ _ _ _ _ _ _ T) in Pv.
    refine (cper_cle _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ru G) (cereg_ccons _ _ (creg_fst _ Rc) G)
              (cenv_cof_ccons _ _ _ _ Ru (creg_fst _ Rc) G G
                 (ccof_sym _ _ (ccof_fst_pair _ _ _ _ G)) (cenv_cof_refl _))
              (ccof_sym _ _ (ccof_snd_pair _ _ _ _ G)) (ccof_sym _ _ (ccof_snd_pair _ _ _ _ G'))
              (creg_snd _ Rc) (creg_snd _ Rc') Pv).
  - intros d xi sigma m A1 B1 rho1 delta1 e [-> | ->] Hd;
      exfalso; exact (ceval_pair_ne _ _ _ _ _ _ _ _ _ _ Hd).
Qed.

Theorem csem_fst phi Gamma A B t t' :
  csem_tm_eq phi Gamma t t' (TSigma A B) -> csem_tm_eq phi Gamma (fst t) (fst t') A.
Proof.
  intros ((HG & HS) & H); split.
  - split; [exact HG |]; intros delta tau rho tau' rho' Hs G G' E.
    exact (proj1 (HS _ _ _ _ _ Hs G G' E)).
  - intros delta tau rho tau' rho' Hs G G' E; cbn [tm_subst].
    pose proof (H _ _ _ _ _ Hs G G' E) as (Rc & Rc' & P & _).
    exact (cper_cle _ _ _ _ _ _ _ _ G G (cenv_cof_refl _)
             (ccof_sym _ _ (ccof_eval_fst _ _ _ G)) (ccof_sym _ _ (ccof_eval_fst _ _ _ G'))
             (creg_eval _ _ _ G) (creg_eval _ _ _ G') P).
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
  pose proof (proj2 Ht _ _ _ _ _ Hs G G' E) as (Rc & Rc' & _ & P & _).
  apply (cper_teq _ _ _ _ _ _ _ _ (csem_family_at _ _ _ _ _ _ _ _ _ _ HB Hf Hs G G' E)).
  cbn [tm_subst].
  exact (cper_cle _ _ _ _ _ _ _ _ (cereg_ccons _ _ (creg_fst _ Rc) G)
           (cereg_ccons _ _ (creg_eval _ _ _ G) G)
           (cenv_cof_ccons _ _ _ _ (creg_fst _ Rc) (creg_eval _ _ _ G) G G
              (ccof_sym _ _ (ccof_eval_fst _ _ _ G)) (cenv_cof_refl _))
           (ccof_sym _ _ (ccof_eval_snd _ _ _ G)) (ccof_sym _ _ (ccof_eval_snd _ _ _ G'))
           (creg_eval _ _ _ G) (creg_eval _ _ _ G') P).
Qed.

(** * Computation rules and η *)

Theorem csem_fst_beta phi Gamma A B u v :
  csem_wf_ty phi Gamma A -> csem_wf_ty phi (A :: Gamma) B ->
  csem_has_ty phi Gamma u A -> csem_has_ty phi Gamma v (ty_subst1 u B) ->
  csem_tm_eq phi Gamma (fst (pair u v)) u A.
Proof.
  intros _ _ (HA & H) _; split; [exact HA |]; intros delta tau rho tau' rho' Hs G G' E.
  cbn [tm_subst].
  exact (cper_cle _ _ _ _ _ _ _ _ G G (cenv_cof_refl _)
           (ccof_sym _ _ (ccof_trans _ _ _ (ccof_eval_fst _ _ _ G) (ccof_fst_pair _ _ _ _ G)))
           (ccof_refl _) (creg_eval _ _ _ G) (creg_eval _ _ _ G') (H _ _ _ _ _ Hs G G' E)).
Qed.

Theorem csem_snd_beta phi Gamma A B u v :
  csem_wf_ty phi Gamma A -> csem_wf_ty phi (A :: Gamma) B ->
  csem_has_ty phi Gamma u A -> csem_has_ty phi Gamma v (ty_subst1 u B) ->
  csem_tm_eq phi Gamma (snd (pair u v)) v (ty_subst1 u B).
Proof.
  intros _ _ _ (HB & H); split; [exact HB |]; intros delta tau rho tau' rho' Hs G G' E.
  cbn [tm_subst].
  exact (cper_cle _ _ _ _ _ _ _ _ G G (cenv_cof_refl _)
           (ccof_sym _ _ (ccof_trans _ _ _ (ccof_eval_snd _ _ _ G) (ccof_snd_pair _ _ _ _ G)))
           (ccof_refl _) (creg_eval _ _ _ G) (creg_eval _ _ _ G') (H _ _ _ _ _ Hs G G' E)).
Qed.

Theorem csem_pair_eta phi Gamma A B t :
  csem_has_ty phi Gamma t (TSigma A B) ->
  csem_tm_eq phi Gamma t (pair (fst t) (snd t)) (TSigma A B).
Proof.
  intros (HS & H); split; [exact HS |]; intros delta tau rho tau' rho' Hs G G' E.
  pose proof (H _ _ _ _ _ Hs G G' E) as (Rc & Rc' & P1 & P2 & P3); cbn [ty_subst tm_subst] in *.
  set (c := ceval (tm_subst tau t) rho delta) in *.
  set (c' := ceval (tm_subst tau' t) rho' delta) in *.
  set (d := ceval (pair (fst (tm_subst tau' t)) (snd (tm_subst tau' t))) rho' delta).
  assert (Rd : creg d) by apply creg_eval, G'.
  split; [exact Rc | split; [exact Rd |]].
  split; [| split].
  - exact (cper_cle _ _ _ _ _ _ _ _ G G (cenv_cof_refl _) (ccof_refl _)
             (ccof_sym _ _ (ccof_trans _ _ _ (ccof_fst_pair _ _ _ _ G') (ccof_eval_fst _ _ _ G')))
             (creg_fst _ Rc) (creg_fst _ Rd) P1).
  - destruct (cper_reg _ _ _ _ _ P1) as (Rf & _).
    exact (cper_cle _ _ _ _ _ _ _ _ (cereg_ccons _ _ Rf G) (cereg_ccons _ _ Rf G) (cenv_cof_refl _)
             (ccof_refl _)
             (ccof_sym _ _ (ccof_trans _ _ _ (ccof_snd_pair _ _ _ _ G') (ccof_eval_snd _ _ _ G')))
             (creg_snd _ Rc) (creg_snd _ Rd) P2).
  - intros d0 xi sigma m A1 B1 rho1 delta1 e [-> | ->] Hd.
    + exact (P3 c xi sigma m A1 B1 rho1 delta1 e (or_introl eq_refl) Hd).
    + exfalso; exact (ceval_pair_ne _ _ _ _ _ _ _ _ _ _ Hd).
Qed.

(** * Examples *)

(** The pair of [true] and [false] is a pair of booleans. *)
Example csem_pair_bool : csem_has_ty nil nil (pair ttrue tfalse) (TSigma TBool TBool).
Proof.
  pose proof (csem_bool _ _ (csem_ctx_nil [])) as Hb.
  apply csem_pair; [exact Hb | | apply csem_true, csem_ctx_nil | apply csem_false, csem_ctx_nil].
  apply csem_bool, csem_ctx_cons; [apply csem_ctx_nil | exact Hb].
Qed.
