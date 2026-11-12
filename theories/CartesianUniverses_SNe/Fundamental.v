(** The fundamental lemma of C4-SNe's model: every judgment holds in
    the model of Model.v, at every environment that fits its context,
    with the universe's rules among the cases.

    Source: Written here, following CartesianPaths_SNe.Completeness
    (C1b-SNe), which follows Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §6.4,
    Theorem 6.7 (fundamental), p. 29, with the cases of the universe,
    its codes and their decoding.

    Departure from the paper: Theorem 6.7 also states [⊨ Γ ≈ Γ'],
    [Γ ⊨ σ : Δ] and [Γ ⊨ σ ≈ σ' : Δ], judgments this syntax does not
    have, and its clause for contexts is [⊨ Γ], where the one here is
    trivial.

    System: CartesianUniverses_SNe. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianUniverses_SNe Require Export ModelRules.

(** * Semantic judgments *)

Definition sem_wf_ty Gamma A : Prop :=
  forall rho delta, good Gamma rho delta -> wf (evalty A rho delta).

Definition sem_has_ty Gamma t A : Prop :=
  forall rho delta, good Gamma rho delta ->
  typed (evalty A rho delta) (eval t rho delta).

Definition sem_ty_eq Gamma A B : Prop :=
  forall rho delta, good Gamma rho delta ->
  wf (evalty A rho delta) /\ wf (evalty B rho delta) /\
  forall sigma, rteq (evalty A rho delta sigma) (evalty B rho delta sigma).

Definition sem_tm_eq Gamma t u A : Prop :=
  forall rho delta, good Gamma rho delta ->
  typed (evalty A rho delta) (eval t rho delta) /\
  typed (evalty A rho delta) (eval u rho delta) /\
  forall sigma, req (eval t rho delta sigma) (eval u rho delta sigma).

(** An endpoint typed at [A⟨0/x⟩] is typed at the line's value at [0]. *)
Lemma typed_endpoint A a r rho delta sigma :
  erel rho rho ->
  typed (evalty (ty_dsubst1 r A) rho delta) (eval a rho delta) ->
  rtyped
    (evalty A (venv sigma rho) (dscons (dsubst sigma (dsubst delta r)) (dcomp sigma delta)) dvar)
    (eval a rho delta sigma).
Proof. intros He H; eapply rtyped_rteq'; [apply H | apply evalty_dsubst1, He]. Qed.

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
  - (* W_U *) intros Gamma _ _ rho delta _ sigma; exact I.
  - (* W_El *)
    intros Gamma a _ IHa rho delta Hg sigma; simpl.
    apply rwf0_rwf, rtyped_U_decode, (IHa _ _ Hg sigma).
  - (* T_var *) intros Gamma n A _ _ Hin rho delta (_ & _ & Hg); exact (Hg _ _ Hin).
  - (* T_true *) intros Gamma _ _ rho delta _ sigma; now left.
  - (* T_false *) intros Gamma _ _ rho delta _ sigma; now right; left.
  - (* T_if *)
    intros Gamma C u v1 v2 _ IHC _ IHu _ IH1 _ IH2 rho delta Hg.
    apply sem_if; [apply Hg | apply (proj1 (proj2 Hg)) | apply IHC, Hg | apply IHu, Hg | apply IH1, Hg | apply IH2, Hg].
  - (* T_plam *)
    intros Gamma A t a0 a1 _ IHt _ IH0 _ IH1 rho delta Hg.
    apply sem_plam; [apply Hg | | apply (IH0 _ _ Hg) | apply (IH1 _ _ Hg)].
    intros sigma r; apply (IHt _ _ (good_dshift _ _ _ sigma r Hg)).
  - (* T_papp *)
    intros Gamma A a0 a1 t r _ IHt rho delta Hg; eapply sem_papp; [apply Hg | apply IHt, Hg].
  - (* T_cbool *) intros Gamma _ _ rho delta _ sigma; exact I.
  - (* T_cpath *)
    intros Gamma a a0 a1 _ IHa _ IH0 _ IH1 rho delta Hg.
    apply sem_cpath; [apply Hg | | apply IH0, Hg | apply IH1, Hg].
    intros sigma r; apply (IHa _ _ (good_dshift _ _ _ sigma r Hg)).
  - (* T_conv *)
    intros Gamma t A B _ IHt HAB IHAB rho delta Hg.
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
    simpl.
    split; [| split]; intros sigma; simpl.
    + split; [intros r; apply HL |].
      split; [apply (typed_endpoint A a0 d0) | apply (typed_endpoint A a1 d1)]; auto.
    + split; [intros r; apply HL |].
      split; (eapply rtyped_rteq'; [| apply HL]);
        [apply (typed_endpoint A a0' d0) | apply (typed_endpoint A a1' d1)]; auto.
    + split; [intros r; apply HL | split; [apply E0 | apply E1]].
  - (* TE_El *)
    intros Gamma a a' _ IH rho delta Hg; destruct (IH _ _ Hg) as (H1 & H2 & H3).
    split; [| split]; intros sigma; simpl;
      [apply rwf0_rwf, rtyped_U_decode, H1 | apply rwf0_rwf, rtyped_U_decode, H2
      | apply decode_req, H3].
  - (* TE_El_bool *) intros Gamma _ _ rho delta _; split; [| split]; intros sigma; exact I.
  - (* TE_El_path *)
    intros Gamma a a0 a1 _ IHa _ IH0 _ IH1 rho delta Hg.
    assert (IH : typed (fun _ => RTU) (eval (cpath a a0 a1) rho delta)).
    { apply sem_cpath; [apply Hg | | apply IH0, Hg | apply IH1, Hg].
      intros sigma r; apply (IHa _ _ (good_dshift _ _ _ sigma r Hg)). }
    split; [| split]; intros sigma; [apply rwf0_rwf, (IH sigma) ..
      | apply rteq_refl].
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
    destruct (IH _ _ Hg) as (H1 & H2 & H3), (IHAB _ _ Hg) as (_ & _ & HT).
    split; [| split]; auto; eapply typed_conv; eauto.
  - (* E_if *)
    intros Gamma C C' u u' v1 v1' v2 v2' HC IHC _ IHu _ IH1 _ IH2 rho delta Hg.
    pose proof (proj1 Hg) as He; pose proof (proj1 (proj2 Hg)) as Hr.
    destruct (IHC _ _ Hg) as (WC & WC' & EC), (IHu _ _ Hg) as (Tu & Tu' & Eu),
      (IH1 _ _ Hg) as (T1 & T1' & E1), (IH2 _ _ Hg) as (T2 & T2' & E2).
    split; [| split].
    + apply sem_if; auto.
    + eapply typed_conv; [| intros sigma; apply rteq_sym, EC].
      apply sem_if; auto; eapply typed_conv; eauto.
    + intros sigma; simpl.
      apply rif_req; [apply Eu | apply E1 | apply E2 |]; intros e.
      apply ifneu_req; [| apply vrel_pointwise; [exact E1 | apply eval_ext; auto using seq_refl]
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
  - (* E_cpath *)
    intros Gamma a a' a0 a0' a1 a1' _ IHa _ IH0 _ IH1 rho delta Hg.
    pose proof (proj1 Hg) as He.
    pose proof (fun sigma r => IHa _ _ (good_dshift _ _ _ sigma r Hg)) as HL.
    assert (Hend : forall r sigma, rteq (evalty (TEl (tm_dsubst1 r a)) rho delta sigma)
                     (evalty (TEl (tm_dsubst1 r a')) rho delta sigma)).
    { intros r sigma; simpl; apply decode_req.
      eapply req_trans; [apply eval_dsubst1, He |].
      eapply req_trans; [apply HL | apply req_sym, eval_dsubst1, He]. }
    destruct (IH0 _ _ Hg) as (T0 & T0' & E0), (IH1 _ _ Hg) as (T1 & T1' & E1).
    split; [| split].
    + apply sem_cpath; [exact He | intros sigma r; apply HL | exact T0 | exact T1].
    + apply sem_cpath; [exact He | intros sigma r; apply HL
        | eapply typed_conv; [exact T0' | apply Hend]
        | eapply typed_conv; [exact T1' | apply Hend]].
    + intros sigma; simpl; split; [intros r; apply decode_req, HL | split; [apply E0 | apply E1]].
  - (* E_if_true *)
    intros Gamma C v1 v2 _ IHC _ IH1 _ IH2 rho delta Hg.
    split; [| split];
      [apply sem_if; [apply Hg | apply (proj1 (proj2 Hg)) | apply IHC, Hg | intros ?; now left
        | apply IH1, Hg
        | apply IH2, Hg] | auto |].
    intros sigma; apply req_refl.
  - (* E_if_false *)
    intros Gamma C v1 v2 _ IHC _ IH1 _ IH2 rho delta Hg.
    split; [| split];
      [apply sem_if; [apply Hg | apply (proj1 (proj2 Hg)) | apply IHC, Hg | intros ?; now right; left
        | apply IH1, Hg
        | apply IH2, Hg] | auto |].
    intros sigma; apply req_refl.
  - (* E_path_beta *)
    intros Gamma A a0 a1 t r _ IHp _ _ rho delta Hg.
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
      destruct (eval t rho delta sigma) as [| f |]; [destruct T | apply T | destruct T]. }
    pose proof (sem_papp _ _ _ _ d0 _ _ (proj1 Hg) T) as T0.
    split; [| split]; [exact T0 | eapply typed_req; eauto | exact E].
  - (* E_papp1 *)
    intros Gamma A a0 a1 t _ IHt rho delta Hg.
    pose proof (IHt _ _ Hg) as T.
    assert (E : forall sigma, req (eval (papp t d1) rho delta sigma) (eval a1 rho delta sigma)).
    { intros sigma; specialize (T sigma); simpl in T |- *.
      destruct (eval t rho delta sigma) as [| f |]; [destruct T | apply T | destruct T]. }
    pose proof (sem_papp _ _ _ _ d1 _ _ (proj1 Hg) T) as T1.
    split; [| split]; [exact T1 | eapply typed_req; eauto | exact E].
Qed.

Corollary has_ty_typed Gamma t A rho delta :
  has_ty Gamma t A -> good Gamma rho delta ->
  typed (evalty A rho delta) (eval t rho delta).
Proof. intros H; apply fundamental_model, H. Qed.

Corollary wf_ty_wf Gamma A rho delta :
  wf_ty Gamma A -> good Gamma rho delta -> wf (evalty A rho delta).
Proof. intros H; apply fundamental_model, H. Qed.
