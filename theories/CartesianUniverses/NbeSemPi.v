(** The semantic rules of [Π] in C4's completeness model (C4's Norm,
    part (n3d8d2b), docs/plans/c4-norm.md): congruence of λ and of
    application, β and η (NbeSemJudg.v states the judgments,
    NbeSemForm.v the rule of [Π] formation).

    Source: Written here, following C3's NbeSemPi.v (CartesianCircle),
    its rules named above. C3's file follows Abel, Normalization by
    Evaluation: Dependent Types and Impredicativity, habilitation
    thesis, LMU München, end of §4.4 (p. 47), through C2's and C1c's.
    Departures: C3's relation at [Π] is a clause of [cper]; C4's is
    the relation of a derivation by [teq_pi] (NbePer.v), so the clause
    is read from any derivation at the [Π] type, the relations at its
    parts moved to [cper] by [cper_iff] ([cper_pi_iff]), and
    application reads the family's relation at the identity renaming
    and stage ([teq_pi_id] of NbeNeApp.v). The family at an argument
    is related at a level its judgment chose (NbeSemMotive.v). C3's
    laws of [cper] at cofinal computations and equal environments are
    C4's [cper_ccof] and [cper_ext], for one environment.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Instances, CartesianUniverses.NbeBeta,
    CartesianUniverses.NbeSemMotive,
    CartesianUniverses.NbeNeApp, CartesianUniverses.NbePerLaws,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.EvalSimilar,
    CartesianUniverses.Similarity, CartesianUniverses.SubstLaws,
    CartesianUniverses.SyntaxLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianUniverses Require Export NbeBeta NbeSemMotive.
From Loquat.CartesianUniverses Require Import NbeNeApp NbePerLaws NbeShiftLaws EvalSimilar
  Similarity SubstLaws SyntaxLaws.
Import ListNotations.

(** * The relation at a [Π] type *)

(** The relation at a [Π] type, read from any derivation from it to
    itself, is the clause of C3's [cper] at [Π]. *)
Lemma cper_pi_iff l A B rho delta R c c' : cereg rho ->
  teq l (TPi A B) rho delta (TPi A B) rho delta R ->
  cper (TPi A B) rho delta c c' <-> creg c /\ creg c' /\
    forall xi sigma a a', cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a' ->
      cper B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
        (capp (cren xi (comp_shift sigma c)) a) (capp (cren xi (comp_shift sigma c')) a').
Proof.
  intros G D; rewrite (cper_iff _ _ _ _ _ _ _ _ c c' G G D).
  inversion D as [| | | ? ? ? ? ? ? ? ? RA RB ? HA HB HR | | | | | | | | ]; subst.
  rewrite (HR c c').
  assert (IA : forall xi sigma a a',
    cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a' <-> RA xi sigma a a')
    by (intros xi sigma a a'; apply (cper_iff _ _ _ _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ G))
          (cereg_ren _ _ (cereg_shift _ _ G)) (HA xi sigma))).
  assert (IB : forall xi sigma a a' x y, RA xi sigma a a' ->
    cper B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) x y <-> RB xi sigma a a' x y).
  { intros xi sigma a a' x y Ha; destruct (cper_reg _ _ _ _ _ (proj2 (IA _ _ _ _) Ha)) as (Ra & Ra').
    apply (cper_iff _ _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra (cereg_ren _ _ (cereg_shift _ _ G)))
             (cereg_ccons _ _ Ra' (cereg_ren _ _ (cereg_shift _ _ G))) (HB xi sigma a a' Ha)). }
  split; intros (Rc & Rc' & P); (split; [exact Rc | split; [exact Rc' |]]); intros xi sigma a a' Ha.
  - apply (IB _ _ _ _ _ _ (proj1 (IA _ _ _ _) Ha)), P, IA, Ha.
  - apply (IB _ _ _ _ _ _ Ha), P, IA, Ha.
Qed.

(** Related functions applied to related arguments are related at the
    family's instance. *)
Lemma cper_pi_app A B rho delta f g b b' : cereg rho ->
  cper (TPi A B) rho delta f g -> cper A rho delta b b' ->
  cper B (ccons b rho) delta (capp f b) (capp g b').
Proof.
  intros G P Hb; destruct (cper_reg _ _ _ _ _ P) as (Rf & Rg); destruct (cper_reg _ _ _ _ _ Hb) as (Rb & Rb').
  destruct P as (l & R & D & Hfg).
  assert (Gi : cereg (cenv_ren (fun n => n) rho)) by (apply cereg_ren, G).
  destruct (teq_pi_id l (uels l) (fun j _ => uels_creg l j) (fun j Hj => proj2 (uels_laws l j Hj))
              _ _ _ _ _ _ _ _ _ (fun n => n) G G D) as (RA & DA & HB).
  assert (DA' : teq l A rho delta A rho delta RA)
    by (apply (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ DA Gi Gi)); first [exact G | apply seq_refl
          | apply ceenv_ren_id]).
  destruct (HB b b' (proj1 (cper_iff _ _ _ _ _ _ _ _ _ _ G G DA') Hb)) as (RB & DB & HR).
  assert (Gb : cereg (ccons b rho)) by (apply cereg_ccons; assumption).
  assert (Gb' : cereg (ccons b' rho)) by (apply cereg_ccons; assumption).
  assert (DB' : teq l B (ccons b rho) delta B (ccons b' rho) delta RB).
  { apply (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ DB (cereg_ccons _ _ Rb Gi) (cereg_ccons _ _ Rb' Gi)));
      first [assumption | apply seq_refl
            | apply ceenv_ccons; [apply comp_eq_refl | apply ceenv_ren_id]]. }
  exists l, RB; split; [exact (teq_refl_lvl _ _ _ _ _ _ _ _ Gb Gb' DB') |].
  apply (proj2 (teq_ext_lvl _ _ _ _ _ _ _ _ DB' Gb Gb') _ _ _ _ (HR _ _ Hfg));
    [apply comp_eq_app; [exact (ceenv_ren_id (fun _ => f) 0) | apply comp_eq_refl]
    | apply comp_eq_app; [exact (ceenv_ren_id (fun _ => g) 0) | apply comp_eq_refl]
    | apply creg_app; assumption | apply creg_app; assumption].
Qed.

(** * The family at an argument *)

Lemma csem_wf_subst1 phi Gamma A B u :
  csem_wf_ty phi (A :: Gamma) B -> csem_has_ty phi Gamma u A ->
  csem_wf_ty phi Gamma (ty_subst1 u B).
Proof.
  intros HB Hu; destruct (csem_motive_scons _ _ _ _ _ HB) as (l & H).
  split; [exact (proj1 (proj1 Hu)) |]; exists l; intros delta tau rho tau' rho' Hs G G' E.
  rewrite !ty_subst_subst1, !ty_subst1_up.
  exact (H _ _ _ _ _ _ _ Hs G G' E (proj2 Hu _ _ _ _ _ Hs G G' E)).
Qed.

(** The family under the evaluated argument consed to the environment
    is its instance at the argument. *)
Lemma csem_family_at phi Gamma A B u delta tau rho tau' rho' :
  csem_wf_ty phi (A :: Gamma) B -> csem_has_ty phi Gamma u A ->
  Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  exists l, cteq l (ty_subst (up tau) B) (ccons (ceval (tm_subst tau u) rho delta) rho) delta
    (ty_subst tau (ty_subst1 u B)) rho delta.
Proof.
  intros HB Hu Hs G G' E; destruct (csem_motive _ _ _ _ _ HB) as (l & H); exists l.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ (proj1 (proj1 Hu)) Hs) G G' E) as El.
  rewrite ty_subst_subst1, ty_subst1_up.
  exact (H _ _ _ _ _ _ _ Hs G G El (proj2 Hu _ _ _ _ _ Hs G G El)).
Qed.

(** * Congruence *)

Theorem csem_lam phi Gamma A B t t' :
  csem_wf_ty phi Gamma A -> csem_tm_eq phi (A :: Gamma) t t' B ->
  csem_tm_eq phi Gamma (lam t) (lam t') (TPi A B).
Proof.
  intros HA (HB & H); pose proof (csem_ty_pi _ _ _ _ _ _ HA HB) as HP; split; [exact HP |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (proj1 HA) as HG.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hs) G G' E) as El.
  destruct HP as (_ & l & HP); destruct (HP _ _ _ _ _ Hs G G El) as (R & D); cbn [ty_subst] in D.
  cbn [tm_subst ty_subst]; apply (proj2 (cper_pi_iff _ _ _ _ _ _ _ _ G D)).
  split; [apply creg_eval, G | split; [apply creg_eval, G' |]].
  intros xi sigma a a' Ha.
  destruct (csem_kripke _ _ _ _ _ _ _ xi sigma HG Hs G G' E) as (Hs1 & G1 & G1' & E1).
  destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
  assert (Ga : cereg (ccons a (cenv_ren xi (cenv_shift sigma rho)))) by (apply cereg_ccons; assumption).
  assert (Ga' : cereg (ccons a' (cenv_ren xi (cenv_shift sigma rho')))) by (apply cereg_ccons; assumption).
  pose proof (H _ _ _ _ _ Hs1 Ga Ga' (csub_per_up _ _ _ _ _ _ _ _ _ G1 G1' E1 Ha)) as P.
  refine (cper_ext _ _ _ _ _ _ _ Ga
            (comp_eq_app _ _ _ _ (comp_eq_sym _ _ (comp_eq_eval_kripke _ xi sigma rho delta G))
               (comp_eq_refl a))
            (comp_eq_app _ _ _ _ (comp_eq_sym _ _ (comp_eq_eval_kripke _ xi sigma rho' delta G'))
               (comp_eq_refl a'))
            (creg_app _ _ (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G))) Ra)
            (creg_app _ _ (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G'))) Ra') _).
  exact (cper_ccof _ _ _ _ _ _ _ Ga (creg_app _ _ (creg_eval _ _ _ G1) Ra)
           (creg_app _ _ (creg_eval _ _ _ G1') Ra')
           (ccof_sym _ _ (ccof_app_lam _ _ _ _ G1 Ra)) (ccof_sym _ _ (ccof_app_lam _ _ _ _ G1' Ra')) P).
Qed.

Theorem csem_app phi Gamma A B t t' u u' :
  csem_wf_ty phi (A :: Gamma) B ->
  csem_tm_eq phi Gamma t t' (TPi A B) -> csem_tm_eq phi Gamma u u' A ->
  csem_tm_eq phi Gamma (app t u) (app t' u') (ty_subst1 u B).
Proof.
  intros HB Ht Hu.
  pose proof (csem_tm_trans _ _ _ _ _ _ Hu (csem_tm_sym _ _ _ _ _ Hu)) as Huu.
  split; [exact (csem_wf_subst1 _ _ _ _ _ HB Huu) |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (proj2 Ht _ _ _ _ _ Hs G G' E) as Pf; cbn [ty_subst] in Pf.
  pose proof (proj2 Hu _ _ _ _ _ Hs G G' E) as Pa.
  destruct (cper_reg _ _ _ _ _ Pa) as (Ra & _).
  assert (Ga : cereg (ccons (ceval (tm_subst tau u) rho delta) rho)) by (apply cereg_ccons; assumption).
  pose proof (cper_pi_app _ _ _ _ _ _ _ _ G Pf Pa) as P.
  destruct (csem_family_at _ _ _ _ _ _ _ _ _ _ HB Huu Hs G G' E) as (l & T).
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Ga G T)); cbn [tm_subst].
  exact (cper_ccof _ _ _ _ _ _ _ Ga (creg_eval _ _ _ G) (creg_eval _ _ _ G')
           (ccof_sym _ _ (ccof_eval_app _ _ _ _ G)) (ccof_sym _ _ (ccof_eval_app _ _ _ _ G')) P).
Qed.

(** * β and η *)

Theorem csem_app_beta phi Gamma A B t u :
  csem_wf_ty phi Gamma A -> csem_has_ty phi (A :: Gamma) t B -> csem_has_ty phi Gamma u A ->
  csem_tm_eq phi Gamma (app (lam t) u) (tm_subst1 u t) (ty_subst1 u B).
Proof.
  intros _ Ht Hu; split; [exact (csem_wf_subst1 _ _ _ _ _ (proj1 Ht) Hu) |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (proj2 Hu _ _ _ _ _ Hs G G' E) as Pa; destruct (cper_reg _ _ _ _ _ Pa) as (Ra & _).
  assert (Ga : cereg (ccons (ceval (tm_subst tau u) rho delta) rho)) by (apply cereg_ccons; assumption).
  pose proof (proj2 Ht _ _ _ _ _ Hs Ga G' (csub_per_up_l _ _ _ _ _ _ _ _ _ G G' E Pa)) as P.
  destruct (csem_family_at _ _ _ _ _ _ _ _ _ _ (proj1 Ht) Hu Hs G G' E) as (l & T).
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Ga G T)).
  cbn [tm_subst]; rewrite tm_subst_subst1, tm_subst1_up.
  exact (cper_l_ccof _ _ _ _ _ _ Ga (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_eval_beta _ _ _ _ G)) P).
Qed.

Theorem csem_lam_eta phi Gamma A B t :
  csem_has_ty phi Gamma t (TPi A B) ->
  csem_tm_eq phi Gamma t (lam (app (tm_ren S t) (var 0))) (TPi A B).
Proof.
  intros (HP & H); split; [exact HP |]; intros delta tau rho tau' rho' Hs G G' E.
  pose proof (H _ _ _ _ _ Hs G G' E) as P0; cbn [ty_subst] in P0 |- *.
  pose proof P0 as (l & R & D & _).
  apply (cper_pi_iff _ _ _ _ _ _ _ _ G D) in P0 as (Rf & _ & P).
  apply (cper_pi_iff _ _ _ _ _ _ _ _ G D).
  cbn [tm_subst]; rewrite tm_subst_ren; change (fun n => up tau' (S n)) with (fun n => tm_ren S (tau' n)).
  rewrite <- tm_ren_subst; cbn [up scons].
  split; [exact Rf | split; [apply creg_eval, G' |]].
  intros xi sigma a a' Ha.
  set (r := tm_subst tau' t); set (rho1 := cenv_ren xi (cenv_shift sigma rho')).
  assert (G1 : cereg rho1) by (apply cereg_ren, cereg_shift, G').
  assert (Ra' : creg a') by apply (cper_reg _ _ _ _ _ Ha).
  assert (Ga : cereg (ccons a' rho1)) by (apply cereg_ccons; assumption).
  pose proof (P xi sigma a a' Ha) as Q.
  set (rhoL := ccons a (cenv_ren xi (cenv_shift sigma rho))).
  assert (GL : cereg rhoL)
    by (apply cereg_ccons; [apply (cper_reg _ _ _ _ _ Ha) | apply cereg_ren, cereg_shift, G]).
  set (w := app (tm_ren S r) (var 0)).
  assert (RF : creg (ceval (tm_ren S r) (ccons a' rho1) (dcomp sigma delta)))
    by (apply creg_eval, Ga).
  (* The right side: from the shifted λ to the λ under the shifted
     environment, its body, the application of the renamed function to
     the argument, and the function under the shifted environment. *)
  refine (cper_r_eq _ _ _ _ (capp (ceval (lam w) rho1 (dcomp sigma delta)) a') _ GL _
            (comp_eq_app _ _ _ _ (comp_eq_sym _ _ (comp_eq_eval_kripke _ xi sigma rho' delta G'))
               (comp_eq_refl a')) _).
  { apply creg_app; [apply creg_ren, creg_shift, creg_eval, G' | exact Ra']. }
  refine (cper_r_ccof _ _ _ _ (capp (ceval (tm_ren S r) (ccons a' rho1) (dcomp sigma delta)) a')
            _ GL (creg_app _ _ (creg_eval _ _ _ G1) Ra') _ _).
  { eapply ccof_trans;
      [exact (ccof_app _ _ _ _ RF RF Ra' (creg_eval (var 0) _ (dcomp sigma delta) Ga) (ccof_refl _)
                (ccof_sym _ _ (ccof_var 0 _ _ Ga))) |].
    eapply ccof_trans; [exact (ccof_sym _ _ (ccof_eval_app _ _ _ _ Ga)) |].
    exact (ccof_sym _ _ (ccof_app_lam _ _ _ _ G1 Ra')). }
  refine (cper_r_sim _ _ _ _ _ _ GL (creg_app _ _ RF Ra') _ _).
  { intros m s; apply (proj1 (proj2 (proj2 (proj2 (eval_sim m))))); [apply eval_ren_sim | apply vsim_refl]. }
  exact (cper_r_eq _ _ _ _ _ _ GL (creg_app _ _ (creg_eval _ _ _ G1) Ra')
           (comp_eq_app _ _ _ _ (comp_eq_eval_kripke _ xi sigma rho' delta G') (comp_eq_refl a')) Q).
Qed.

(** * Examples *)

(** The identity on [bool] is a function from [bool] to [bool]. *)
Example csem_lam_id : csem_has_ty nil nil (lam (var 0)) (TPi TBool TBool).
Proof.
  apply csem_lam; [apply csem_bool, csem_ctx_nil |].
  apply csem_var; [apply csem_ctx_cons; [apply csem_ctx_nil | apply csem_bool, csem_ctx_nil] | constructor].
Qed.
