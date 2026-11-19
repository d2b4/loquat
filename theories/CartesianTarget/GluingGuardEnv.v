(** What a guarded glued substitution of C5 (GluingGuard.v's [ggenv])
    gives, as GluingEnv.v's [genv_cteq], [genv_tm_cper], [genv_ty_rel]
    and [genv_tm_tie] give it for every glued substitution: closures and
    evaluations related by the completeness model's guarded judgments
    (NbeSemGuard.v), and an instance of a type related to its closure,
    or of a term tied to its evaluation, where the type's or term's
    guarded judgment holds at every substitution of dimensions (for
    terms, NbeSemGuardDc.v's [cgv_eq]), read at the instance context,
    whose substitutions the guard's instances guard ([cguard_head],
    [cguard_dctx]); and a term's instance glued at its type's instance
    ([ggsem_tm_inst]). The guarded rules of [idJ_pair]'s parts read
    their model facts, their types' relations and their endpoints' ties
    off these. Part (n5d5e4c3a) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingEnv.v and
    GluingSemantic.v, restated over guarded substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingGuard NbeSemGuardDc.
From Loquat.CartesianTarget Require Import NbeElPrem NbeSimClo NbeRenLaws NbeSemComplete NbeKanLeftSubst.
Import ListNotations.

(** * The model *)

(** A guarded substitution's closures, related at a level chosen before
    the substitution. *)
Lemma ggenv_cteq_lvl phi Gamma P a k A B : cgsem_ty_eq phi Gamma P a k A B ->
  exists l, forall Delta tau rho delta, ggenv phi Gamma P a k Delta tau rho delta ->
    cteq l A rho delta B rho delta.
Proof.
  intros (_ & l & H); exists l; intros Delta tau rho delta Hg.
  pose proof Hg as ((Hs & _ & _ & Gr & _) & _).
  pose proof (H _ _ _ _ _ Hs Gr Gr (ggenv_cgsub _ _ _ _ _ _ _ _ _ Hg)) as C.
  rewrite !ty_subst_id in C; exact C.
Qed.

Lemma ggenv_cteq phi Gamma P a k Delta tau rho delta A B : cgsem_ty_eq phi Gamma P a k A B ->
  ggenv phi Gamma P a k Delta tau rho delta -> exists l, cteq l A rho delta B rho delta.
Proof.
  intros H Hg; destruct (ggenv_cteq_lvl _ _ _ _ _ _ _ H) as (l & Hl); exists l; exact (Hl _ _ _ _ Hg).
Qed.

Lemma ggenv_tm_cper phi Gamma P a k Delta tau rho delta t u A : cgsem_tm_eq phi Gamma P a k t u A ->
  ggenv phi Gamma P a k Delta tau rho delta -> cper A rho delta (ceval t rho delta) (ceval u rho delta).
Proof.
  intros (_ & H) Hg; pose proof Hg as ((Hs & _ & _ & Gr & _) & _).
  pose proof (H _ _ _ _ _ Hs Gr Gr (ggenv_cgsub _ _ _ _ _ _ _ _ _ Hg)) as C.
  rewrite ty_subst_id, !tm_subst_id in C; exact C.
Qed.

(** * At the instance context *)

(** Related substitutions at a stage [s ∘ ζ], at [ζ]'s instance of the
    context at [s]. *)
Lemma csub_per_dctx zeta s rho rho2 : cereg rho -> cereg rho2 -> forall Gamma tau1 tau2,
  csub_per Gamma (dcomp s zeta) tau1 rho tau2 rho2 ->
  csub_per (dctx zeta Gamma) s (fun n => tm_dsubst zeta (tau1 n)) rho (fun n => tm_dsubst zeta (tau2 n)) rho2.
Proof.
  intros G G2 Gamma; induction Gamma as [| A Gamma IH]; intros tau1 tau2 H; [exact I |].
  destruct H as (H1 & H2); split; [exact (IH _ _ H1) |].
  change (stl (fun n => tm_dsubst zeta (tau1 n))) with (fun n => tm_dsubst zeta (stl tau1 n)).
  rewrite <- ty_dsubst_subst.
  apply (proj2 (cper_ty_dsubst _ _ _ _ _ _ G)).
  exact (cper_csim _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G2)
    (csim_dsubst_at _ _ _ _) (csim_dsubst_at _ _ _ _) H2).
Qed.

(** A guarded environment, at the instance of the guard. *)
Lemma cguard_dctx Gamma P a k delta rho : cereg rho -> cguard Gamma P a k delta var rho ->
  cguard (dctx delta Gamma) (ty_dsubst delta P) (csubst delta a) (tm_dsubst delta k) dvar var rho.
Proof.
  intros G K s Hs.
  assert (Ha : csat (dcomp s delta) [a]).
  { intros c [<- | []]; apply (proj1 (CartesianInterval_Conj.Semantics.sat_csubst _ _ _)), Hs; left; reflexivity. }
  pose proof (cereg_shift s _ G) as Gs.
  pose proof (csub_per_dctx delta s _ _ Gs Gs (P :: Gamma) _ _ (K s Ha)) as H.
  refine (csub_per_sext _ _ _ _ _ _ _ _ _ _ H); intros [| n]; try reflexivity.
  change (stl var) with (fun n => var (S n)); cbn [scons]; rewrite !tm_subst_var_ren, tm_dsubst_ren; reflexivity.
Qed.

(** A guarded glued substitution's terms, under the identity environment
    of their context, are guarded at the instance of the guard: its
    head's equation with [k] ([ghead]) holds in the model where [a]'s
    instance does. *)
Lemma cguard_head psi phi Gamma P a k Delta tau rho delta :
  csem_ctx psi (dctx delta Gamma) -> csat dvar psi -> ggenv phi Gamma P a k Delta tau rho delta ->
  cguard (dctx delta Gamma) (ty_dsubst delta P) (csubst delta a) (tm_dsubst delta k) dvar tau (cenv_id Delta).
Proof.
  intros HG Hs (Hg & _ & Hh) s Hsa; pose proof Hg as (_ & _ & HD & Gr & _).
  pose proof (genv_csub _ _ _ _ _ _ Hg) as (Et & _).
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as GE.
  pose proof (cereg_shift s _ GE) as GEs.
  pose proof (csem_ctx_of _ _ HD) as HD'.
  split.
  - exact (csem_shift _ _ _ _ _ _ _ s HG Hs GE GE (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hs) GE Gr Et)).
  - pose proof (proj2 (csem_tm_eq_of _ _ _ _ _ Hh) (dcomp s dvar) var _ var _ Hsa GEs GEs
      (csem_shift [] Delta dvar var _ var _ s HD' (csat_nil _) GE GE
        (csub_per_env _ (csem_ctx_csctx _ _ _ HD' (csat_nil _))))) as H.
    rewrite ty_subst_id, !tm_subst_id in H.
    rewrite tm_dsubst_ren, ty_dsubst_ren, tm_subst_ren, ty_subst_ren in H; exact H.
Qed.

(** * Ties *)

(** An instance of a term, judged in the guarded judgments at every
    substitution of dimensions, is related to its evaluation. *)
Theorem ggenv_tm_tie phi Gamma P a k Delta tau rho delta t A :
  cgv_eq phi Gamma P a k t t A -> ggenv phi Gamma P a k Delta tau rho delta ->
  gtie Delta (ty_subst tau (ty_dsubst delta A)) (tm_subst tau (tm_dsubst delta t)) (ceval t rho delta).
Proof.
  intros Ht Hg sg xi Theta Hxi HT.
  pose proof (ggenv_later _ _ _ _ _ _ _ _ _ _ _ _ Hg Hxi HT) as Hg'.
  pose proof Hg' as ((Hs & _ & _ & Gr' & _) & K & _).
  destruct (Ht (dcomp sg delta)) as (HJ & Hj).
  pose proof (cereg_cenv_ctx Theta (fun k => k)) as GE.
  assert (Hs0 : csat dvar (map (csubst (dcomp sg delta)) phi))
    by (apply csat_map_csubst, (csat_seq _ _ _ (seq_sym _ _ (dcomp_id_l _)) Hs)).
  pose proof (genv_csub _ _ _ _ _ _ (proj1 Hg')) as E.
  pose proof (Hj dvar _ _ var _ Hs0 GE Gr' (Logic.conj E (Logic.conj
    (cguard_head _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 HJ)) Hs0 Hg') (cguard_dctx _ _ _ _ _ _ Gr' K)))) as P'.
  rewrite tm_subst_id, <- ty_later, <- tm_later in P'.
  destruct Hg as ((_ & _ & _ & Gr & _) & _).
  pose proof (creg_eval t _ delta Gr) as Rc.
  refine (cper_r_eq _ _ _ _ _ _ GE (creg_ren _ _ (creg_shift _ _ Rc)) _
    (cper_csim_r _ _ _ _ _ _ (ceval t (cenv_ren xi (cenv_shift sg rho)) (dcomp sg delta)) GE (proj1 (cper_reg _ _ _ _ _ P'))
      (creg_eval _ _ _ Gr') (csim_refl _) (csim_dsubst _ _ _) P')).
  refine (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_ren _ _ _ (comp_eq_shift_eval _ _ _ _ Gr)) (comp_eq_ren_eval _ _ _ _))).
Qed.

(** An instance of a type, judged in the guarded judgments at every
    substitution of dimensions, is related to its closure. *)
Theorem ggenv_ty_rel phi Gamma P a k Delta tau rho delta A :
  (forall zeta, cgsem_ty_eq (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta P) (csubst zeta a)
     (tm_dsubst zeta k) (ty_dsubst zeta A) (ty_dsubst zeta A)) ->
  ggenv phi Gamma P a k Delta tau rho delta -> gty_rel Delta (ty_subst tau (ty_dsubst delta A)) A rho delta.
Proof.
  intros HA Hg sg xi Theta Hxi HT.
  pose proof (ggenv_later _ _ _ _ _ _ _ _ _ _ _ _ Hg Hxi HT) as Hg'.
  pose proof Hg' as ((Hs & _ & _ & Gr' & _) & K & _).
  destruct (HA (dcomp sg delta)) as (HG & l & Hl).
  pose proof (cereg_cenv_ctx Theta (fun k => k)) as GE.
  assert (Hs0 : csat dvar (map (csubst (dcomp sg delta)) phi))
    by (apply csat_map_csubst, (csat_seq _ _ _ (seq_sym _ _ (dcomp_id_l _)) Hs)).
  pose proof (genv_csub _ _ _ _ _ _ (proj1 Hg')) as E.
  pose proof (Hl dvar _ _ var _ Hs0 GE Gr' (Logic.conj E (Logic.conj
    (cguard_head _ _ _ _ _ _ _ _ _ _ (proj1 HG) Hs0 Hg') (cguard_dctx _ _ _ _ _ _ Gr' K)))) as C.
  rewrite ty_subst_id, <- ty_later in C.
  exists l; rewrite <- (ty_dsubst_id (ty_ren xi _)) in C.
  pose proof (proj1 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ GE Gr') C) as C1.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GE Gr' GE Gr' (ceenv_refl _) (dcomp_id_l _) (ceenv_refl _) (dcomp_id_l _) C1).
Qed.

(** * A term's instance at its type's *)

Theorem ggsem_tm_inst phi Gamma P a k t A : ggsem_ty phi Gamma P a k A -> ggsem_tm phi Gamma P a k t A ->
  forall Delta tau rho delta, ggenv phi Gamma P a k Delta tau rho delta ->
  exists l, gl l A rho delta Delta (ty_subst tau (ty_dsubst delta A))
    (tm_subst tau (tm_dsubst delta t)) (ceval t rho delta).
Proof.
  intros (la & IA) It Delta tau rho delta Hg.
  pose proof Hg as ((_ & _ & _ & Gr & _) & _).
  destruct (It _ _ _ _ Hg) as (l & T & G).
  exists l; exact (gl_at_type _ _ _ _ _ _ _ _ _ _ Gr (IA _ _ _ _ Hg) G).
Qed.

(** * Examples *)

(** Under the guard [true] where [⊤] holds, [true]'s instance is tied to
    its evaluation. *)
Example ggenv_true_tie Delta tau rho delta : ggenv [] [] TBool ctop ttrue Delta tau rho delta ->
  gtie Delta TBool ttrue (ceval ttrue rho delta).
Proof.
  intros Hg.
  assert (H : cgv_eq [] [] TBool ctop ttrue ttrue ttrue TBool).
  { intros zeta; apply cgsem_tm_of; cbn.
    assert (H0 : csem_ctx [] []) by apply csem_ctx_nil.
    assert (H1 : csem_ctx [] [TBool]) by exact (csem_ctx_cons _ _ _ H0 (csem_bool _ _ H0)).
    exact (csem_true _ _ H1). }
  exact (ggenv_tm_tie _ _ _ _ _ _ _ _ _ _ _ H Hg).
Qed.
