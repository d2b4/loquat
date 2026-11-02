(** The semantic counterparts of C4-SNe's rules that the fundamental
    lemma of the model (Completeness.v) uses: stability of well-typed
    values under equal readings, [if], path abstraction, application
    and η, and the code of a path type.

    Source: Written here, following CartesianPaths_SNe.ModelRules
    (C1b-SNe), which follows Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §6.3 (the
    semantic rules), with the code of a path type, which decodes to a
    small type when its line and endpoints are well typed, and [if] on
    a neutral, whose motive and branches read back normal
    (ReadbackNormal.v).

    System: CartesianUniverses_SNe. Layer: algorithms.
    Dependencies: CartesianUniverses_SNe.ReadbackNormal, Stdlib.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianUniverses_SNe Require Export ReadbackNormal.

(** * Stability *)

Lemma rtyped_rteq' A B a : rtyped A a -> rteq A B -> rtyped B a.
Proof. apply rtyped_rteq. Qed.

Lemma rtyped_req' A a b : rtyped A a -> req a b -> rtyped A b.
Proof. apply rtyped_req, closed_rwf0. Qed.

Lemma rwf_rteq' A B : rwf A -> rteq A B -> rwf B.
Proof. apply rwf_rteq, closed_rwf0. Qed.

Lemma rreflect_typed' A e : ne e -> rwf A -> rtyped A (rreflect A e).
Proof. apply rreflect_typed. Qed.

Lemma typed_req T v w : typed T v -> (forall sigma, req (v sigma) (w sigma)) -> typed T w.
Proof. intros H Hvw sigma; eapply rtyped_req'; [apply H | apply Hvw]. Qed.

Lemma typed_conv T T' v :
  typed T v -> (forall sigma, rteq (T sigma) (T' sigma)) -> typed T' v.
Proof. intros H HT sigma; eapply rtyped_rteq'; [apply H | apply HT]. Qed.

Lemma wf_conv T T' : wf T -> (forall sigma, rteq (T sigma) (T' sigma)) -> wf T'.
Proof. intros H HT sigma; eapply rwf_rteq'; [apply H | apply HT]. Qed.

Lemma vrel_pointwise v w : (forall sigma, req (v sigma) (w sigma)) -> vrel w w -> vrel v w.
Proof. intros H Hw s s' Hs; eapply req_trans; [apply H | apply Hw, Hs]. Qed.

Lemma trel_pointwise T T' :
  (forall sigma, rteq (T sigma) (T' sigma)) -> trel T' T' -> trel T T'.
Proof. intros H Hw s s' Hs; eapply rteq_trans; [apply H | apply Hw, Hs]. Qed.

(** The motive of an [if], weakened past the variable it binds. *)
Lemma evalty_motive C rho delta sigma :
  erel rho rho ->
  rteq (evalty (ty_ren S C) (econs vdummy rho) delta sigma) (evalty C rho delta sigma).
Proof.
  intros He; apply (evalty_ren C S _ delta (erel_econs _ _ _ _ vrel_dummy He)), seq_refl.
Qed.

(** * The rules *)

(** [if] on a neutral reading is the neutral case. *)
Lemma rif_ne e a1 a2 neu : ne e -> rif (RNf e) a1 a2 neu = neu e.
Proof. destruct 1; reflexivity. Qed.

Lemma sem_if C u v1 v2 rho delta :
  erel rho rho -> eren dvar rho rho -> wf (evalty C rho delta) ->
  typed (fun _ => RTBool) (eval u rho delta) ->
  typed (evalty C rho delta) (eval v1 rho delta) ->
  typed (evalty C rho delta) (eval v2 rho delta) ->
  typed (evalty C rho delta) (eval (tif (ty_ren S C) u v1 v2) rho delta).
Proof.
  intros He Hr HC Hu H1 H2 sigma; specialize (Hu sigma); simpl.
  destruct (eval u rho delta sigma) as [b | f | B]; [| destruct Hu ..].
  unfold rtyped in Hu; simpl in Hu.
  destruct Hu as [-> | [-> | Hb]]; [simpl; auto | simpl; auto |].
  rewrite rif_ne by exact Hb.
  set (T := evalty (ty_ren S C) (econs vdummy rho) delta).
  assert (HT : trel T T) by (apply evalty_ext; auto using erel_econs, vrel_dummy, seq_refl).
  assert (HTr : tren dvar T T) by (apply evalty_rren, eren_econs; auto using vren_dummy).
  assert (HTC : forall s, rteq (T s) (evalty C rho delta s)) by
    (intros s; apply evalty_motive, He).
  assert (HW : wf T) by (eapply wf_conv; [apply HC | intros s; apply rteq_sym, HTC]).
  assert (Ht1 : typed T (eval v1 rho delta)) by
    (eapply typed_conv; [apply H1 | intros s; apply rteq_sym, HTC]).
  assert (Ht2 : typed T (eval v2 rho delta)) by
    (eapply typed_conv; [apply H2 | intros s; apply rteq_sym, HTC]).
  (* The neutral [if] has a normal motive and normal branches. *)
  unfold ifneu; eapply rtyped_rteq'; [| apply HTC].
  apply rreflect_typed'; [| apply HW].
  apply ne_if; [apply readback_ty_nfty_shift; auto; lia | exact Hb | |];
    apply readback_nf_shift; auto using eval_rren; try lia;
    apply eval_ext; auto using seq_refl.
Qed.

Lemma sem_papp A a0 a1 t r rho delta :
  erel rho rho ->
  typed (evalty (TPath A a0 a1) rho delta) (eval t rho delta) ->
  typed (evalty (ty_dsubst1 r A) rho delta) (eval (papp t r) rho delta).
Proof.
  intros He Ht sigma; specialize (Ht sigma); simpl in *.
  destruct (eval t rho delta sigma) as [| f |]; [destruct Ht | | destruct Ht].
  destruct Ht as (_ & _ & Hl); simpl.
  eapply rtyped_rteq'; [apply Hl | apply rteq_sym, evalty_dsubst1, He].
Qed.

Lemma sem_plam A a0 a1 t rho delta :
  erel rho rho ->
  (forall sigma r,
     rtyped (evalty A (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)
       (eval t (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)) ->
  (forall sigma, req (eval (tm_dsubst1 d0 t) rho delta sigma) (eval a0 rho delta sigma)) ->
  (forall sigma, req (eval (tm_dsubst1 d1 t) rho delta sigma) (eval a1 rho delta sigma)) ->
  typed (evalty (TPath A a0 a1) rho delta) (eval (plam t) rho delta).
Proof.
  intros He Hl H0 H1 sigma; simpl; split; [| split; [| apply Hl]].
  - eapply req_trans; [apply req_sym, (eval_dsubst1 t d0), He | apply H0].
  - eapply req_trans; [apply req_sym, (eval_dsubst1 t d1), He | apply H1].
Qed.

(** η for a well-typed value of a path type. *)
Lemma sem_eta A a0 a1 t rho delta sigma :
  erel rho rho ->
  typed (evalty (TPath A a0 a1) rho delta) (eval t rho delta) ->
  req (eval t rho delta sigma) (eval (plam (papp (tm_dshift t) (dvar 0))) rho delta sigma).
Proof.
  intros He Ht; specialize (Ht sigma).
  assert (Hs : forall r, req (eval t rho delta sigma)
    (eval (tm_dshift t) (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)).
  { intros r; eapply req_trans; [apply eval_stage, He |].
    apply req_sym; eapply req_trans;
      [apply (eval_dsubst t _ _ _ (erel_venv _ _ _ _ He (seq_refl _))), seq_refl |].
    apply eval_ext; [apply erel_venv; auto using seq_refl | apply dshift_seq | apply seq_refl]. }
  simpl; destruct (rtyped_path _ _ _ Ht (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ eq_refl))))
    as [f Ef]; rewrite Ef in *; simpl; intros r.
  rewrite dsubst_id; specialize (Hs r).
  destruct (eval (tm_dshift t) (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)
    as [| g |]; simpl in Hs |- *; [destruct Hs | apply Hs | destruct Hs].
Qed.

(** The code of a path type, whose line is a well-typed value of the
    universe at every stage and whose endpoints are well typed at the
    line's decodings at [0] and [1]. *)
Lemma sem_cpath a a0 a1 rho delta :
  erel rho rho ->
  (forall sigma r,
     rtyped RTU (eval a (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)) ->
  typed (evalty (TEl (tm_dsubst1 d0 a)) rho delta) (eval a0 rho delta) ->
  typed (evalty (TEl (tm_dsubst1 d1 a)) rho delta) (eval a1 rho delta) ->
  typed (fun _ => RTU) (eval (cpath a a0 a1) rho delta).
Proof.
  intros He Ha H0 H1 sigma; simpl; split; [| split].
  - intros r; apply rtyped_U_decode, Ha.
  - eapply rtyped_small; [apply rtyped_U_decode, Ha |].
    eapply rtyped_rteq'; [apply H0 |].
    apply decode_req, (eval_dsubst1 a d0), He.
  - eapply rtyped_small; [apply rtyped_U_decode, Ha |].
    eapply rtyped_rteq'; [apply H1 |].
    apply decode_req, (eval_dsubst1 a d1), He.
Qed.
