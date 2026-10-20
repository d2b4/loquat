(** The rules of C1b-SNe's judgments that hold in the model of
    Model.v: [if], path abstraction and path application are well
    typed, and well-typedness is stable under equal readings and equal
    types.

    Source: Written here, following Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023, §6.4
    (semantic judgments, p. 28), for C1b-SNe's rules (Typing.v).

    System: CartesianPaths_SNe. Layer: algorithms.
    Dependencies: CartesianPaths_SNe.Model.

    License: MIT. *)

From Loquat.CartesianPaths_SNe Require Export Model.

(** * Stability *)

Lemma typed_req s T v w : typed s T v -> (forall sigma, req (v sigma) (w sigma)) -> typed s T w.
Proof. intros H Hvw sigma; eapply rtyped_req; [apply H | apply Hvw]. Qed.

Lemma typed_conv s T T' v :
  typed s T v -> (forall sigma, rteq (T sigma) (T' sigma)) -> typed s T' v.
Proof. intros H HT sigma; eapply rtyped_rteq; [apply H | apply HT]. Qed.

Lemma wf_conv s T T' : wf s T -> (forall sigma, rteq (T sigma) (T' sigma)) -> wf s T'.
Proof. intros H HT sigma; eapply rwf_rteq; [apply H | apply HT]. Qed.

Lemma vrel_pointwise v w : (forall sigma, req (v sigma) (w sigma)) -> vrel w w -> vrel v w.
Proof. intros H Hw s s' Hs; eapply req_trans; [apply H | apply Hw, Hs]. Qed.

Lemma trel_pointwise T T' :
  (forall sigma, rteq (T sigma) (T' sigma)) -> trel T' T' -> trel T T'.
Proof. intros H Hw s s' Hs; eapply rteq_trans; [apply H | apply Hw, Hs]. Qed.

(** The motive of an [if], weakened past the variable it binds. *)
Lemma evalty_motive C rho delta sigma :
  erel rho rho ->
  rteq (evalty (ty_ren S C) (vcons vdummy rho) delta sigma) (evalty C rho delta sigma).
Proof.
  intros He; apply (evalty_ren C S _ delta (erel_vcons _ _ _ _ vrel_dummy He)), seq_refl.
Qed.

(** * The rules *)

Lemma sem_if C u v1 v2 rho delta :
  erel rho rho -> wf (shape_of C) (evalty C rho delta) ->
  typed SBool (fun _ => RTBool) (eval u rho delta) ->
  typed (shape_of C) (evalty C rho delta) (eval v1 rho delta) ->
  typed (shape_of C) (evalty C rho delta) (eval v2 rho delta) ->
  typed (shape_of C) (evalty C rho delta) (eval (tif (ty_ren S C) u v1 v2) rho delta).
Proof.
  intros He HC Hu H1 H2 sigma; specialize (Hu sigma); rewrite eval_if; cbv zeta.
  destruct (eval u rho delta sigma) as [b | f]; [| contradiction].
  destruct b; simpl; auto.
  all: eapply rtyped_rteq; [apply rreflect_typed; eapply rwf_rteq;
         [apply HC | apply rteq_sym, evalty_motive, He] | apply evalty_motive, He].
Qed.

Lemma sem_papp A a0 a1 t r rho delta :
  erel rho rho ->
  typed (SPath (shape_of A)) (evalty (TPath A a0 a1) rho delta) (eval t rho delta) ->
  typed (shape_of (ty_dsubst1 r A)) (evalty (ty_dsubst1 r A) rho delta)
    (eval (papp t r) rho delta).
Proof.
  intros He Ht sigma; specialize (Ht sigma).
  unfold ty_dsubst1 at 1; rewrite shape_of_dsubst; simpl in *.
  destruct (eval t rho delta sigma) as [| f]; [contradiction |].
  destruct Ht as (_ & _ & Hl); simpl.
  eapply rtyped_rteq; [apply Hl | apply rteq_sym, evalty_dsubst1, He].
Qed.

Lemma sem_plam A a0 a1 t rho delta :
  erel rho rho ->
  (forall sigma r,
     rtyped (shape_of A) (evalty A (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)
       (eval t (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)) ->
  (forall sigma, req (eval (tm_dsubst1 d0 t) rho delta sigma) (eval a0 rho delta sigma)) ->
  (forall sigma, req (eval (tm_dsubst1 d1 t) rho delta sigma) (eval a1 rho delta sigma)) ->
  typed (SPath (shape_of A)) (evalty (TPath A a0 a1) rho delta) (eval (plam t) rho delta).
Proof.
  intros He Hl H0 H1 sigma; simpl; split; [| split; [| apply Hl]].
  - eapply req_trans; [apply req_sym, (eval_dsubst1 t d0), He | apply H0].
  - eapply req_trans; [apply req_sym, (eval_dsubst1 t d1), He | apply H1].
Qed.

(** η for a well-typed value of a path type. *)
Lemma sem_eta A a0 a1 t rho delta sigma :
  erel rho rho ->
  typed (SPath (shape_of A)) (evalty (TPath A a0 a1) rho delta) (eval t rho delta) ->
  req (eval t rho delta sigma) (eval (plam (papp (tm_dshift t) (dvar 0))) rho delta sigma).
Proof.
  intros He Ht; specialize (Ht sigma).
  assert (Hs : forall r, req (eval t rho delta sigma)
    (eval (tm_dshift t) (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)).
  { intros r; eapply req_trans; [apply eval_stage, He |].
    apply req_sym; eapply req_trans;
      [apply (eval_dsubst t _ _ _ (erel_venv _ _ _ _ He (seq_refl _))), seq_refl |].
    apply eval_ext; [apply erel_venv; auto using seq_refl | apply dshift_seq | apply seq_refl]. }
  simpl; destruct (rtyped_path _ _ _ Ht) as [f Ef]; rewrite Ef in *; simpl; intros r.
  rewrite dsubst_id; specialize (Hs r).
  destruct (eval (tm_dshift t) (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)
    as [| g]; simpl in Hs |- *; [contradiction | apply Hs].
Qed.
