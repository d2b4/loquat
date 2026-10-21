(** Completeness of C1b-SNe's normalization function: judgmentally
    equal terms have the same normal form, and so do judgmentally equal
    types, by the fundamental lemma of the model of Model.v and the
    environment of reflected variables.

    Source: Written here, following Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023, §6.4,
    Theorems 6.7 (fundamental) and 6.8 (completeness), p. 29.
    Departure: the fundamental lemma is stated for one environment at a
    time, since C1b-SNe's rules bind no term variable; the paper
    relates two environments.

    System: CartesianPaths_SNe. Layer: algorithms.
    Dependencies: CartesianPaths_SNe.ModelRules, CartesianPaths_SNe.WellShaped.

    License: MIT. *)

From Loquat.CartesianPaths_SNe Require Export ModelRules WellShaped.

(** * Semantic judgments *)

Definition sem_wf_ty Gamma A : Prop :=
  forall rho delta, good Gamma rho delta -> wf (shape_of A) (evalty A rho delta).

Definition sem_has_ty Gamma t A : Prop :=
  forall rho delta, good Gamma rho delta ->
  typed (shape_of A) (evalty A rho delta) (eval t rho delta).

Definition sem_ty_eq Gamma A B : Prop :=
  forall rho delta, good Gamma rho delta ->
  wf (shape_of A) (evalty A rho delta) /\ wf (shape_of B) (evalty B rho delta) /\
  forall sigma, rteq (evalty A rho delta sigma) (evalty B rho delta sigma).

Definition sem_tm_eq Gamma t u A : Prop :=
  forall rho delta, good Gamma rho delta ->
  typed (shape_of A) (evalty A rho delta) (eval t rho delta) /\
  typed (shape_of A) (evalty A rho delta) (eval u rho delta) /\
  forall sigma, req (eval t rho delta sigma) (eval u rho delta sigma).

(** An endpoint typed at [A⟨0/x⟩] is typed at the line's value at [0]. *)
Lemma typed_endpoint A a r rho delta sigma :
  erel rho rho ->
  typed (shape_of (ty_dsubst1 r A)) (evalty (ty_dsubst1 r A) rho delta) (eval a rho delta) ->
  rtyped (shape_of A)
    (evalty A (venv sigma rho) (dscons (dsubst sigma (dsubst delta r)) (dcomp sigma delta)) dvar)
    (eval a rho delta sigma).
Proof.
  intros He H; rewrite <- (shape_of_dsubst1 r).
  eapply rtyped_rteq; [apply H | apply evalty_dsubst1, He].
Qed.

(** * The fundamental lemma *)

Theorem fundamental_model :
  (forall Gamma, wf_ctx Gamma -> True) /\
  (forall Gamma A, wf_ty Gamma A -> sem_wf_ty Gamma A) /\
  (forall Gamma t A, has_ty Gamma t A -> sem_has_ty Gamma t A) /\
  (forall Gamma A B, ty_eq Gamma A B -> sem_ty_eq Gamma A B) /\
  (forall Gamma t u A, tm_eq Gamma t u A -> sem_tm_eq Gamma t u A).
Proof.
  apply judg_mut; unfold sem_wf_ty, sem_has_ty, sem_ty_eq, sem_tm_eq; auto.
  - (* W_bool *) intros Gamma _ _ rho delta _ sigma; exact I.
  - (* W_path *)
    intros Gamma A a0 a1 _ IHA _ IH0 _ IH1 rho delta Hg sigma; simpl.
    split; [intros r; apply (IHA _ _ (good_dshift _ _ _ sigma r Hg)) |].
    split; [apply (typed_endpoint A a0 d0) | apply (typed_endpoint A a1 d1)]; auto; apply Hg.
  - (* T_var *) intros Gamma n A _ _ Hin rho delta [_ Hg]; exact (Hg _ _ Hin).
  - (* T_true *) intros Gamma _ _ rho delta _ sigma; exact I.
  - (* T_false *) intros Gamma _ _ rho delta _ sigma; exact I.
  - (* T_if *)
    intros Gamma C u v1 v2 _ IHC _ IHu _ IH1 _ IH2 rho delta Hg.
    apply sem_if; [apply Hg | apply IHC, Hg | apply IHu, Hg | apply IH1, Hg | apply IH2, Hg].
  - (* T_plam *)
    intros Gamma A t a0 a1 _ IHt _ IH0 _ IH1 rho delta Hg.
    apply sem_plam; [apply Hg | | apply (IH0 _ _ Hg) | apply (IH1 _ _ Hg)].
    intros sigma r; apply (IHt _ _ (good_dshift _ _ _ sigma r Hg)).
  - (* T_papp *)
    intros Gamma A a0 a1 t r _ IHt rho delta Hg; eapply sem_papp; [apply Hg | apply IHt, Hg].
  - (* T_conv *)
    intros Gamma t A B _ IHt HAB IHAB rho delta Hg.
    rewrite <- (ty_eq_shape_of _ _ _ HAB).
    eapply typed_conv; [apply IHt, Hg | apply (IHAB _ _ Hg)].
  - (* TE_refl *)
    intros Gamma A _ IHA rho delta Hg; split; [| split]; auto; intros; apply rteq_refl.
  - (* TE_sym *)
    intros Gamma A B _ IH rho delta Hg; destruct (IH _ _ Hg) as (H1 & H2 & H3).
    split; [| split]; auto; intros; apply rteq_sym; auto.
  - (* TE_trans *)
    intros Gamma A B C _ IH1 _ IH2 rho delta Hg.
    destruct (IH1 _ _ Hg) as (H1 & _ & H3), (IH2 _ _ Hg) as (_ & H2 & H4).
    split; [| split]; auto; intros; eapply rteq_trans; eauto.
  - (* TE_path *)
    intros Gamma A A' a0 a0' a1 a1' HA IHA _ IH0 _ IH1 rho delta Hg.
    pose proof (proj1 Hg) as He.
    destruct (IH0 _ _ Hg) as (T0 & T0' & E0), (IH1 _ _ Hg) as (T1 & T1' & E1).
    pose proof (fun sigma r => IHA _ _ (good_dshift _ _ _ sigma r Hg)) as HL.
    simpl; rewrite <- (ty_eq_shape_of _ _ _ HA).
    split; [| split]; intros sigma; simpl.
    + split; [intros r; apply HL |].
      split; [apply (typed_endpoint A a0 d0) | apply (typed_endpoint A a1 d1)]; auto.
    + split; [intros r; rewrite (ty_eq_shape_of _ _ _ HA); apply HL |].
      split; (eapply rtyped_rteq; [| apply HL]);
        [apply (typed_endpoint A a0' d0) | apply (typed_endpoint A a1' d1)]; auto.
    + split; [intros r; apply HL | split; [apply E0 | apply E1]].
  - (* E_refl *)
    intros Gamma t A _ IH rho delta Hg; split; [| split]; auto; intros; apply req_refl.
  - (* E_sym *)
    intros Gamma t u A _ IH rho delta Hg; destruct (IH _ _ Hg) as (H1 & H2 & H3).
    split; [| split]; auto; intros; apply req_sym; auto.
  - (* E_trans *)
    intros Gamma t u v A _ IH1 _ IH2 rho delta Hg.
    destruct (IH1 _ _ Hg) as (H1 & _ & H3), (IH2 _ _ Hg) as (_ & H2 & H4).
    split; [| split]; auto; intros; eapply req_trans; eauto.
  - (* E_conv *)
    intros Gamma t u A B _ IH HAB IHAB rho delta Hg.
    rewrite <- (ty_eq_shape_of _ _ _ HAB).
    destruct (IH _ _ Hg) as (H1 & H2 & H3), (IHAB _ _ Hg) as (_ & _ & HT).
    split; [| split]; auto; eapply typed_conv; eauto.
  - (* E_if *)
    intros Gamma C C' u u' v1 v1' v2 v2' HC IHC _ IHu _ IH1 _ IH2 rho delta Hg.
    pose proof (proj1 Hg) as He; pose proof (ty_eq_shape_of _ _ _ HC) as SC.
    destruct (IHC _ _ Hg) as (WC & WC' & EC), (IHu _ _ Hg) as (Tu & Tu' & Eu),
      (IH1 _ _ Hg) as (T1 & T1' & E1), (IH2 _ _ Hg) as (T2 & T2' & E2).
    split; [| split].
    + apply sem_if; auto.
    + eapply typed_conv; [| intros sigma; apply rteq_sym, EC].
      rewrite SC; apply sem_if; auto; rewrite <- SC; eapply typed_conv; eauto.
    + intros sigma; rewrite !eval_if; cbv zeta; rewrite !shape_of_ren, SC.
      apply if_req0; [| apply vrel_pointwise; [exact Eu | apply eval_ext; auto using seq_refl]
        | apply vrel_pointwise; [exact E1 | apply eval_ext; auto using seq_refl]
        | apply vrel_pointwise; [exact E2 | apply eval_ext; auto using seq_refl]
        | apply seq_refl].
      apply trel_pointwise; [| apply evalty_ext; auto using erel_econs, vrel_dummy, seq_refl].
      intros k; eapply rteq_trans; [apply evalty_motive, He |].
      eapply rteq_trans; [apply EC | apply rteq_sym, evalty_motive, He].
  - (* E_plam *)
    intros Gamma A t t' a0 a1 _ IHt _ IH0 _ IH1 rho delta Hg.
    pose proof (proj1 Hg) as He.
    pose proof (fun sigma r => IHt _ _ (good_dshift _ _ _ sigma r Hg)) as HL.
    assert (Hend : forall r a,
      (forall sigma, req (eval (tm_dsubst1 r t) rho delta sigma) (eval a rho delta sigma)) ->
      forall sigma, req (eval (tm_dsubst1 r t') rho delta sigma) (eval a rho delta sigma)).
    { intros r a H sigma; eapply req_trans; [apply eval_dsubst1, He |].
      eapply req_trans; [apply req_sym, HL |].
      eapply req_trans; [apply req_sym, eval_dsubst1, He | apply H]. }
    split; [| split].
    + apply sem_plam; [exact He | intros sigma r; apply HL | apply (IH0 _ _ Hg)
        | apply (IH1 _ _ Hg)].
    + apply sem_plam; [exact He | intros sigma r; apply HL | apply Hend, (IH0 _ _ Hg)
        | apply Hend, (IH1 _ _ Hg)].
    + intros sigma; simpl; intros r; apply HL.
  - (* E_papp *)
    intros Gamma A a0 a1 t t' r _ IH rho delta Hg.
    destruct (IH _ _ Hg) as (H1 & H2 & H3).
    split; [| split]; [eapply sem_papp; [apply Hg | eauto] .. |].
    intros sigma; simpl; apply rapp_req, H3.
  - (* E_if_true *)
    intros Gamma C v1 v2 _ IHC _ IH1 _ IH2 rho delta Hg.
    split; [| split];
      [apply sem_if; [apply Hg | apply IHC, Hg | intros ?; exact I | apply IH1, Hg
        | apply IH2, Hg] | auto |].
    intros sigma; apply req_refl.
  - (* E_if_false *)
    intros Gamma C v1 v2 _ IHC _ IH1 _ IH2 rho delta Hg.
    split; [| split];
      [apply sem_if; [apply Hg | apply IHC, Hg | intros ?; exact I | apply IH1, Hg
        | apply IH2, Hg] | auto |].
    intros sigma; apply req_refl.
  - (* E_path_beta *)
    intros Gamma A a0 a1 t r _ IHp rho delta Hg.
    assert (E : forall sigma, req (eval (papp (plam t) r) rho delta sigma)
                  (eval (tm_dsubst1 r t) rho delta sigma))
      by (intros sigma; apply req_sym, eval_dsubst1, Hg).
    pose proof (sem_papp _ _ _ _ r _ _ (proj1 Hg) (IHp _ _ Hg)) as T.
    split; [| split]; [exact T | eapply typed_req; eauto | exact E].
  - (* E_path_eta *)
    intros Gamma A a0 a1 t _ IHt rho delta Hg.
    pose proof (IHt _ _ Hg) as T.
    assert (E := fun sigma => sem_eta _ _ _ _ _ _ sigma (proj1 Hg) T).
    split; [| split]; [exact T | eapply typed_req; eauto | exact E].
  - (* E_papp0 *)
    intros Gamma A a0 a1 t _ IHt rho delta Hg.
    pose proof (IHt _ _ Hg) as T.
    assert (E : forall sigma, req (eval (papp t d0) rho delta sigma) (eval a0 rho delta sigma)).
    { intros sigma; specialize (T sigma); simpl in T |- *.
      destruct (eval t rho delta sigma) as [| f]; [contradiction | apply T]. }
    pose proof (sem_papp _ _ _ _ d0 _ _ (proj1 Hg) T) as T0.
    split; [| split]; [exact T0 | eapply typed_req; eauto | exact E].
  - (* E_papp1 *)
    intros Gamma A a0 a1 t _ IHt rho delta Hg.
    pose proof (IHt _ _ Hg) as T.
    assert (E : forall sigma, req (eval (papp t d1) rho delta sigma) (eval a1 rho delta sigma)).
    { intros sigma; specialize (T sigma); simpl in T |- *.
      destruct (eval t rho delta sigma) as [| f]; [contradiction | apply T]. }
    pose proof (sem_papp _ _ _ _ d1 _ _ (proj1 Hg) T) as T1.
    split; [| split]; [exact T1 | eapply typed_req; eauto | exact E].
Qed.

Corollary has_ty_typed Gamma t A rho delta :
  has_ty Gamma t A -> good Gamma rho delta ->
  typed (shape_of A) (evalty A rho delta) (eval t rho delta).
Proof. intros H; apply fundamental_model, H. Qed.

Corollary wf_ty_wf Gamma A rho delta :
  wf_ty Gamma A -> good Gamma rho delta -> wf (shape_of A) (evalty A rho delta).
Proof. intros H; apply fundamental_model, H. Qed.

(** * The environment of a context *)

Lemma env_good Gamma : wf_ctx Gamma -> forall xi, good Gamma (env Gamma xi) dvar.
Proof.
  induction 1 as [| Gamma A HG IH HA]; intros xi; split; try apply env_ext.
  - intros n A Hin; inversion Hin.
  - intros n B Hin sigma; inversion Hin as [? ? | ? ? ? m Hm]; subst;
      rewrite shape_of_ren; eapply rtyped_rteq;
      [| apply rteq_sym, (evalty_ren _ S _ dvar (env_ext _ _)), seq_refl
       | | apply rteq_sym, (evalty_ren _ S _ dvar (env_ext _ _)), seq_refl].
    + apply rreflect_typed, (wf_ty_wf _ _ _ _ HA (IH _)).
    + apply (proj2 (IH (fun n => xi (S n))) _ _ Hm).
Qed.

Lemma judg_wf_ctx :
  (forall Gamma, wf_ctx Gamma -> wf_ctx Gamma) /\
  (forall Gamma A, wf_ty Gamma A -> wf_ctx Gamma) /\
  (forall Gamma t A, has_ty Gamma t A -> wf_ctx Gamma) /\
  (forall Gamma A B, ty_eq Gamma A B -> wf_ctx Gamma) /\
  (forall Gamma t u A, tm_eq Gamma t u A -> wf_ctx Gamma).
Proof. apply judg_mut; intros; auto using C_nil, C_cons. Qed.

(** * Completeness *)

Theorem completeness Gamma t u A : tm_eq Gamma t u A -> norm Gamma A t = norm Gamma A u.
Proof.
  intros H; apply readback_ext; intros sigma.
  apply (proj2 (proj2 (proj2 (proj2 fundamental_model))) _ _ _ _ H),
    env_good, (proj2 (proj2 (proj2 (proj2 judg_wf_ctx))) _ _ _ _ H).
Qed.

Theorem completeness_ty Gamma A B : ty_eq Gamma A B -> normty Gamma A = normty Gamma B.
Proof.
  intros H; unfold normty; rewrite (ty_eq_shape_of _ _ _ H); apply readback_ty_ext; intros sigma.
  apply (proj1 (proj2 (proj2 (proj2 fundamental_model))) _ _ _ H),
    env_good, (proj1 (proj2 (proj2 (proj2 judg_wf_ctx))) _ _ _ H).
Qed.
