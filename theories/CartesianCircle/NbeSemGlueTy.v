(** The semantic rules of Glue types in C3's completeness model:
    formation and its congruence ([TE_glue], with [W_glue] as a
    corollary), and a Glue type where its cofibration holds
    ([TE_glue_face]) (NbeSemJudg.v states the judgments). Off the
    cofibration, the relation of Glue closures (NbePerGlue.v's [gteq])
    is built at each later stage from the premises, those under the
    cofibration giving the parts at [T] and the equivalences' functions
    where it holds, and NbeUnglueCross.v the interchange of [unglue]s;
    the equivalences, related at equal [equiv T B]s, read back alike
    there by reification (NbeReify.v's [crb_rel]).

    Source: Written here, following C2's NbeSemGlueTy.v (CartesianGlue),
    unchanged; C2's file was written for C2 following C1c's NbeSemForm.v
    (CartesianPiSigma), whose rules of [Π] and [Σ] formation build the
    relation of closures from the premises at every later stage; C1c's
    file follows Abel, Normalization by Evaluation: Dependent Types and
    Impredicativity, habilitation thesis, LMU München, §4.4 (p. 46).
    Departures:
    - The premises under the cofibration, at [a :: φ], are used at the
      later stages where [a] holds, which satisfy [a :: φ].
    - The rule of congruence does not ask Typing.v's premise that the
      left Glue type be well formed, and asks the two [equiv T B] equal
      under the cofibration, which its callers have from the validity
      of the parts (NbeSemEquiv.v's [csv_equiv]).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianInterval.Decision,
    CartesianInterval.Instances, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, CartesianCircle.NbeUnglueCross,
    CartesianCircle.NbeSemMotive, CartesianCircle.ComGlueLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Instances InstanceLaws StageDecisions.
From Loquat.CartesianCircle Require Export NbeUnglueCross NbeSemMotive.
From Loquat.CartesianCircle Require Import ComGlueLaws.
Import ListNotations.

(** * A Glue closure where its cofibration holds *)

Lemma cteq_glue_on_l a T f B rho delta A' rho' delta' : decide [] (csubst delta a) = true ->
  cteq T rho delta A' rho' delta' -> cteq (TGlue a T f B) rho delta A' rho' delta'.
Proof. intros E; simpl; destruct (ty_head A' delta'); rewrite E; exact (fun H => H). Qed.

(** * The function of related equivalences *)

Lemma cper_equiv_app T B rho delta F F' x x' : cereg rho ->
  cper (equiv T B) rho delta F F' -> cper T rho delta x x' ->
  cper B rho delta (capp (cfst F) x) (capp (cfst F') x').
Proof.
  intros G P Px.
  destruct P as (_ & _ & P1 & _); destruct (cper_reg _ _ _ _ _ Px) as (Rx & Rx').
  destruct (cper_reg _ _ _ _ _ P1) as (Rf & Rf').
  assert (Gi : cereg (cenv_ren (fun n => n) rho)) by cregs.
  pose proof (cper_ext _ _ _ _ _ _ _ _ _ G Gi (ceenv_sym _ _ (ceenv_ren_id rho)) (seq_refl _)
                (comp_eq_refl _) (comp_eq_refl _) Rx Rx' Px) as Px1.
  pose proof (cper_pi_app _ _ _ _ _ _ (fun n => n) _ _ G P1 Px1) as Q.
  assert (Gx : cereg (ccons x (cenv_ren (fun n => n) rho))) by cregs.
  apply (proj1 (cper_ty_ren B S _ _ _ _ Gx)) in Q.
  refine (cper_ext _ _ _ _ _ _ _ _ _ _ G _ (seq_refl _) _ _
            (creg_app _ _ Rf Rx) (creg_app _ _ Rf' Rx') Q); [cregs | | |].
  - intros k; apply ceenv_ren_id.
  - apply comp_eq_app; [exact (ceenv_ren_id (fun _ => cfst F) 0) | apply comp_eq_refl].
  - apply comp_eq_app; [exact (ceenv_ren_id (fun _ => cfst F') 0) | apply comp_eq_refl].
Qed.

(** * Glue formation and its congruence *)

Section Formation.

Variables (phi : list cof) (Gamma : list ty) (a a' : cof) (T T' : ty) (f f' : tm) (B B' : ty).

Hypotheses (Ha : entails (a :: phi) a') (Ha' : entails (a' :: phi) a)
  (HT : csem_ty_eq (a :: phi) Gamma T T') (Hf : csem_tm_eq (a :: phi) Gamma f f' (equiv T B))
  (HB : csem_ty_eq phi Gamma B B')
  (HE : csem_ty_eq (a :: phi) Gamma (equiv T B) (equiv T' B')).

(** At a stage satisfying [φ], under related substitutions, the
    cofibrations hold at the same later stages, the parts at [T] and the
    functions of the equivalences relate where they hold, and so the
    [unglue]s interchange. *)
Lemma csem_glue_stage delta tau rho tau' rho' :
  Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                 = decide [] (csubst (dcomp sigma delta) a')) /\
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     cteq (ty_subst tau T) (cenv_shift sigma rho) (dcomp sigma delta)
       (ty_subst tau' T') (cenv_shift sigma rho') (dcomp sigma delta)) /\
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true -> forall x x',
     cper (ty_subst tau T) (cenv_shift sigma rho) (dcomp sigma delta) x x' ->
     cper (ty_subst tau B) (cenv_shift sigma rho) (dcomp sigma delta)
       (capp (cfst (ceval (tm_subst tau f) (cenv_shift sigma rho) (dcomp sigma delta))) x)
       (capp (cfst (ceval (tm_subst tau' f') (cenv_shift sigma rho') (dcomp sigma delta))) x')) /\
  ich (cper (ty_subst tau B) rho delta) (ctper a (ty_subst tau T) rho delta)
    (cung a (tm_subst tau f) rho delta) (cung a' (tm_subst tau' f') rho' delta).
Proof.
  intros Hs G G' E.
  assert (Hss : forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
    Instances.sat (dcomp sigma delta) (a :: phi)).
  { intros sigma Ed; apply sat_cons; [apply (sat_comp _ sigma _ Hs) | apply decide_sound, Ed]. }
  assert (Es : forall sigma, csub_per Gamma (dcomp sigma delta) tau (cenv_shift sigma rho)
                               tau' (cenv_shift sigma rho'))
    by (intros sigma; apply csub_per_shift; assumption).
  assert (D : forall sigma, decide [] (csubst (dcomp sigma delta) a)
                            = decide [] (csubst (dcomp sigma delta) a'))
    by (intros sigma; apply (decide_entails_iff phi);
        [apply (sat_comp _ sigma _ Hs) | exact Ha | exact Ha']).
  assert (HTs : forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
    cteq (ty_subst tau T) (cenv_shift sigma rho) (dcomp sigma delta)
      (ty_subst tau' T') (cenv_shift sigma rho') (dcomp sigma delta))
    by (intros sigma Ed; apply (proj2 HT);
        [apply Hss, Ed | apply cereg_shift, G | apply cereg_shift, G' | apply Es]).
  assert (FF : forall sigma, decide [] (csubst (dcomp sigma delta) a) = true -> forall x x',
     cper (ty_subst tau T) (cenv_shift sigma rho) (dcomp sigma delta) x x' ->
     cper (ty_subst tau B) (cenv_shift sigma rho) (dcomp sigma delta)
       (capp (cfst (ceval (tm_subst tau f) (cenv_shift sigma rho) (dcomp sigma delta))) x)
       (capp (cfst (ceval (tm_subst tau' f') (cenv_shift sigma rho') (dcomp sigma delta))) x')).
  { intros sigma Ed x x' Px;
      apply (cper_equiv_app (ty_subst tau T)); [apply cereg_shift, G | | exact Px].
    rewrite <- ty_subst_equiv.
    apply (proj2 Hf); [apply Hss, Ed | apply cereg_shift, G | apply cereg_shift, G' | apply Es]. }
  split; [exact D | split; [exact HTs | split; [exact FF |]]].
  refine (ich_cung _ _ _ _ (ty_subst tau T) _ _ _ _ _ _ _ _ G G' (proj2 HB _ _ _ _ _ Hs G G' E) D
            _ FF).
  intros sigma Ed; exact (cteq_refl _ _ _ _ _ _ (HTs sigma Ed)).
Qed.

Theorem csem_ty_glue : csem_ty_eq phi Gamma (TGlue a T f B) (TGlue a' T' f' B').
Proof.
  split; [exact (proj1 HB) |].
  intros delta tau rho tau' rho' Hs G G' E; cbn [ty_subst].
  destruct (decide [] (csubst delta a)) eqn:Ed.
  - assert (Ed' : decide [] (csubst delta a') = true)
      by (rewrite <- (decide_entails_iff phi a a' delta Hs Ha Ha'); exact Ed).
    apply cteq_glue_on_l; [exact Ed |].
    apply cteq_sym, cteq_glue_on_l; [exact Ed' |]; apply cteq_sym.
    apply (proj2 HT);
      [apply sat_cons; [exact Hs | apply decide_sound, Ed] | exact G | exact G' | exact E].
  - assert (Ed' : decide [] (csubst delta a') = false)
      by (rewrite <- (decide_entails_iff phi a a' delta Hs Ha Ha'); exact Ed).
    apply (proj2 (cteq_glue_off _ _ _ _ _ _ _ _ _ _ _ _ Ed Ed')).
    destruct (csem_glue_stage _ _ _ _ _ Hs G G' E) as (D & HTs & FF & I).
    pose proof (proj2 HB _ _ _ _ _ Hs G G' E) as BB.
    split; [exact D | split; [exact BB |]].
    split; [intros sigma; apply cteq_shift; assumption |].
    split; [exact HTs |].
    split.
    { intros sigma s Es.
      destruct (csem_glue_stage _ _ _ _ _ (sat_comp _ sigma _ Hs) (cereg_shift sigma _ G)
                  (cereg_shift sigma _ G') (csub_per_shift _ _ _ _ _ _ sigma G G' E))
        as (_ & HTs' & _); exact (HTs' s Es). }
    split; [exact FF | split; [exact I | split]].
    { intros sigma _.
      exact (proj2 (proj2 (proj2 (csem_glue_stage _ _ _ _ _ (sat_comp _ sigma _ Hs)
        (cereg_shift sigma _ G) (cereg_shift sigma _ G') (csub_per_shift _ _ _ _ _ _ sigma G G' E))))). }
    (* The equivalences read back alike where the cofibration holds,
       related at equal types by [Hf] and [HE]. *)
    intros xi sigma Es.
    pose proof (csub_per_kripke _ _ _ _ _ _ xi sigma G G' E) as Ek.
    pose proof (cereg_ren xi _ (cereg_shift sigma _ G)) as Gk.
    pose proof (cereg_ren xi _ (cereg_shift sigma _ G')) as Gk'.
    assert (Hk : Instances.sat (dcomp sigma delta) (a :: phi))
      by (apply sat_cons; [apply (sat_comp _ sigma _ Hs) | apply decide_sound, Es]).
    pose proof (proj2 Hf _ _ _ _ _ Hk Gk Gk' Ek) as P.
    pose proof (proj2 HE _ _ _ _ _ Hk Gk Gk' Ek) as Q.
    rewrite !ty_subst_equiv in P, Q.
    destruct (crb_rel _ _ _ _ _ _ _ _ Gk Gk' Q P) as (t & R & R').
    rewrite ?ty_subst_equiv in R'.
    exists t; split; [exact (crbe_crb _ _ _ _ _ Gk (creg_eval _ _ _ Gk) R)
                     | exact (crbe_crb _ _ _ _ _ Gk' (creg_eval _ _ _ Gk') R')].
Qed.

End Formation.

Corollary csem_wf_glue phi Gamma a T f B :
  csem_wf_ty phi Gamma B -> csem_wf_ty (a :: phi) Gamma T ->
  csem_has_ty (a :: phi) Gamma f (equiv T B) -> csem_wf_ty phi Gamma (TGlue a T f B).
Proof. intros HB HT Hf; apply csem_ty_glue; first [apply entails_head | exact (proj1 Hf) | assumption]. Qed.

(** * A Glue type where its cofibration holds *)

Theorem csem_ty_glue_face phi Gamma a T f B :
  csem_wf_ty phi Gamma (TGlue a T f B) -> entails phi a ->
  csem_ty_eq phi Gamma (TGlue a T f B) T.
Proof.
  intros (HG & HW) Ha; split; [exact HG |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (HW _ _ _ _ _ Hs G G' E) as W; cbn [ty_subst] in W |- *.
  assert (Ed : decide [] (csubst delta a) = true) by apply decide_complete, (sat_entails _ _ _ Hs Ha).
  apply cteq_glue_on_l; [exact Ed |].
  pose proof (cteq_glue_on _ _ _ _ _ _ _ _ _ Ed W) as W1.
  exact (cteq_sym _ _ _ _ _ _ (cteq_glue_on _ _ _ _ _ _ _ _ _ Ed (cteq_sym _ _ _ _ _ _ W1))).
Qed.

(** * Examples *)

(** A Glue type along [0 = 1], which never holds, is well formed with
    any equivalence: its parts under the cofibration are absurd. *)
Example csem_wf_glue_never :
  csem_wf_ty [] [] (TGlue (ceq d0 d1) TBool abort TBool).
Proof.
  assert (Hb : entails [ceq d0 d1] cbot)
    by (apply (entails_bot01 _ d0); [apply Entailment.E_refl | apply entails_head]).
  apply csem_wf_glue; [apply csem_bool, csem_ctx_nil | apply csem_ty_absurd | apply csem_tm_absurd];
    first [exact Hb | intros delta _; exact I].
Qed.
