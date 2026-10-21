(** The last rules of C1b's model (NbeModel.v): congruence of Kan
    composition, whose cofibrations need only be equivalent under the
    hypotheses, and the equation of composition at a path type.

    Source: Written here, extending NbeCom.v; no source. Equivalent
    cofibrations have the same canonical faces (CartesianInterval's
    Faces.v, [faces_equiv]), so a stuck composition reads its tube at
    the same stages under either.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.NbeCom, CartesianPaths.NbeNatural,
    CartesianPaths.Fundamental, CartesianInterval.Decision,
    CartesianInterval.Faces, CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Faces Semantics.
From Loquat.CartesianPaths Require Export NbeCom.
From Loquat.CartesianPaths Require Import NbeNatural Fundamental.
Import ListNotations.

(** * Equivalent cofibrations *)

Lemma decide_iff a a' :
  (forall rho, Semantics.sat rho a <-> Semantics.sat rho a') -> decide [] a = decide [] a'.
Proof.
  intros H. destruct (decide [] a) eqn:Ea, (decide [] a') eqn:Ea'; auto.
  - apply decide_nil, H, decide_nil in Ea; congruence.
  - apply decide_nil, H, decide_nil in Ea'; congruence.
Qed.

Lemma faces_iff a a' :
  (forall rho, Semantics.sat rho a <-> Semantics.sat rho a') -> faces a = faces a'.
Proof.
  intros H; apply faces_equiv; apply entails_complete; intros rho Hr;
    apply H, Hr; left; reflexivity.
Qed.

(** [vcom] reads equivalent cofibrations alike. *)
Lemma vcom_cof s T r r' a a' t b :
  (forall rho, Semantics.sat rho a <-> Semantics.sat rho a') ->
  req (vcom s T r r' a t b) (vcom s T r r' a' t b).
Proof.
  revert T a a' t b; induction s as [| s IH]; intros T a a' t b H; simpl.
  - rewrite (decide_iff _ _ H). destruct (dim_eqb r r'); [apply req_refl |].
    destruct (decide [] a'); [apply req_refl |].
    unfold rstuck; rewrite (faces_iff _ _ H); apply req_refl.
  - intros x. eapply req_trans; [apply IH | apply vcom_ext].
    + intros rho; specialize (H rho); simpl; tauto.
    + intros tau; apply rteq_refl.
    + intros tau _; cbv zeta.
      rewrite (decide_iff (csubst tau (cshift a)) (csubst tau (cshift a')));
        [apply req_refl |].
      intros rho; unfold cshift; rewrite !sat_csubst; apply H.
    + intros tau; apply req_refl.
Qed.

(** Cofibrations equivalent under [φ] are equivalent at a stage that
    satisfies [φ]. *)
Lemma stage_iff phi D a a' :
  sat D phi -> entails (a :: phi) a' -> entails (a' :: phi) a ->
  forall rho, Semantics.sat rho (csubst D a) <-> Semantics.sat rho (csubst D a').
Proof.
  intros Hs H1 H2 rho.
  assert (Hp : forall c, In c phi -> Semantics.sat (fun n => dsubst rho (D n)) c).
  { intros c Hc; apply sat_csubst, (entails_sound _ _ (Hs c Hc)); intros _ []. }
  rewrite !sat_csubst; split; intros Ha;
    [apply (entails_sound _ _ H1) | apply (entails_sound _ _ H2)];
    intros c [<- | Hc]; auto.
Qed.

(** * Congruence *)

(** The rule of the model for [E_com]. *)
Lemma sem_com_cong phi delta A A' r r1 r' r1' a a' t t' b b' rho sigma :
  erel rho rho -> shape_of A = shape_of A' ->
  (forall tau, sat (dcomp tau (dup (dcomp sigma delta))) (cshift_ctx phi) ->
     rteq (evalty A (venv dshift (venv sigma rho)) (dup (dcomp sigma delta)) tau)
       (evalty A' (venv dshift (venv sigma rho)) (dup (dcomp sigma delta)) tau)) ->
  entails phi (ceq r r1) -> entails phi (ceq r' r1') ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  (forall tau, sat (dcomp tau (dup (dcomp sigma delta))) (cshift a :: cshift_ctx phi) ->
     req (eval t (venv dshift (venv sigma rho)) (dup (dcomp sigma delta)) tau)
       (eval t' (venv dshift (venv sigma rho)) (dup (dcomp sigma delta)) tau)) ->
  (forall sigma, sat (dcomp sigma delta) phi ->
     req (eval b rho delta sigma) (eval b' rho delta sigma)) ->
  sat (dcomp sigma delta) phi ->
  req (eval (com A r r' a t b) rho delta sigma) (eval (com A' r1 r1' a' t' b') rho delta sigma).
Proof.
  intros He ES HA Hr Hr' Ha Ha' Ht Hb Hs. cbn [eval]. rewrite <- ES.
  rewrite (stage_dim_eq _ _ _ _ _ Hs Hr), (stage_dim_eq _ _ _ _ _ Hs Hr').
  assert (Hphi : forall tau, sat (dcomp tau (dup (dcomp sigma delta))) (cshift_ctx phi))
    by (intros tau; exact (sat_comp _ tau _ (sat_up _ _ Hs))).
  eapply req_trans; [apply vcom_ext | apply vcom_cof, (stage_iff phi); assumption].
  - intros tau; apply HA, Hphi.
  - intros tau Hd; apply Ht, sat_cons; [apply Hphi |].
    rewrite <- csubst_up_shift, csubst_comp in Hd. exact (decide_sound _ _ Hd).
  - intros tau; apply Hb, sat_refine, Hs.
Qed.

(** * Composition at a path type *)

Lemma venv_id_erel rho : erel rho rho -> erel (venv dvar rho) rho.
Proof.
  intros H n k k' Hk; unfold venv, vshift. apply H.
  intros m; rewrite <- Hk; apply dcomp_id_r.
Qed.

(** The rule of the model for [E_com_path]: [vcom]'s case for paths
    is the evaluation of [com_path], at every stage. *)
Lemma sem_com_path delta A a0 a1 r r' a t b rho sigma :
  erel rho rho ->
  req (eval (com (TPath A a0 a1) r r' a t b) rho delta sigma)
    (eval (com_path A a0 a1 r r' a t b) rho delta sigma).
Proof.
  intros He. cbn [eval com_path shape_of vcom]. intros x. cbv zeta.
  rewrite shape_of_dsubst. set (D := dcomp sigma delta).
  assert (ER : forall s, dsubst dvar (dsubst (dscons x D) (dshift_dim s))
                         = dsubst sigma (dsubst delta s))
    by (intros s; unfold dshift_dim; rewrite dsubst_id, dscons_dshift; apply dsubst_dcomp).
  assert (EC : csubst (dcomp dvar (dscons x D))
                 (cor (cshift a) (cor (ceq (dvar 0) d0) (ceq (dvar 0) d1)))
               = cor (csubst D a) (cor (ceq x d0) (ceq x d1))).
  { cbn [csubst]. unfold cshift; rewrite csubst_comp.
    unfold dcomp at 2 3; cbn [dsubst dscons]; rewrite dsubst_id. f_equal.
    - apply csubst_ext; intros n; unfold dcomp; cbn. apply dsubst_id.
    - unfold dcomp; cbn; rewrite dsubst_id; reflexivity. }
  rewrite !ER, EC.
  set (D2 := dup (dcomp dvar (dscons x D))).
  assert (He1 : erel (venv sigma rho) (venv sigma rho)) by (apply erel_venv; auto using seq_refl).
  assert (HR : erel (venv dshift (venv dvar (venv sigma rho))) (venv dshift (venv sigma rho)))
    by (apply erel_venv; [apply venv_id_erel, He1 | apply seq_refl]).
  assert (HR2 : erel (venv dshift (venv dvar (venv sigma rho)))
                  (venv dshift (venv dvar (venv sigma rho))))
    by (apply erel_venv; [apply erel_venv; [exact He1 | apply seq_refl] | apply seq_refl]).
  assert (E1 : dsubst D2 (dvar 1) = dshift_dim x)
    by (unfold D2, dup, dcomp; cbn; now rewrite dsubst_id).
  assert (S1 : seq (dcomp D2 dins1) (dup D)).
  { intros [| n]; [reflexivity |]. unfold D2, dup, dcomp; cbn. now rewrite dsubst_id. }
  assert (EA : forall tau, csubst (dcomp tau D2) (cshift (cshift a))
                           = csubst tau (cshift (csubst D a))).
  { intros tau; unfold cshift; rewrite !csubst_comp; apply csubst_ext; intros n.
    unfold D2, dup, dcomp; cbn. rewrite dsubst_id, dsubst_comp; now apply dsubst_ext. }
  assert (E0 : forall tau, csubst (dcomp tau D2) (ceq (dvar 1) d0)
                           = csubst tau (ceq (dshift_dim x) d0)).
  { intros tau; cbn [csubst]. unfold dcomp at 1. cbn [dsubst].
    change (D2 1) with (dsubst D2 (dvar 1)). now rewrite E1. }
  apply vcom_ext; [intros tau | intros tau Hd | intros tau].
  - (* The line of types. *)
    cbn [evalty rline]. apply rteq_sym.
    eapply rteq_trans; [apply (evalty_dsubst A _ _ dswap HR2), seq_refl |].
    eapply rteq_trans; [apply evalty_stage, HR2 |].
    apply (evalty_ext A _ _ _ _ (erel_venv _ _ _ _ HR (seq_refl tau))); [| apply seq_refl].
    intros [| [| n]]; unfold D2, dup, dcomp; cbn; rewrite ?dsubst_id; reflexivity.
  - (* The tube, with the endpoints on the faces of [x]. *)
    rewrite EA, E0, E1. cbn [evalty rend0 rend1].
    destruct (decide [] (csubst tau (cshift (csubst D a)))).
    + apply rapp_req, req_sym.
      eapply req_trans; [apply (eval_dsubst _ _ _ _ HR2), seq_refl |].
      apply (eval_ext _ _ _ _ _ HR S1), seq_refl.
    + destruct (decide [] (csubst tau (ceq (dshift_dim x) d0))); apply req_sym;
        (eapply req_trans; [apply (eval_dsubst _ _ _ _ HR2), seq_refl |
                            apply (eval_ext _ _ _ _ _ HR S1), seq_refl]).
  - (* The base. *)
    unfold vshift; cbn [dsubst dscons]. rewrite dsubst_dcomp, dsubst_id. apply rapp_req.
    eapply req_trans;
      [apply (eval_nat b rho delta sigma He tau (dcomp tau dvar)); apply seq_sym, dcomp_id_r |].
    apply req_sym; eapply req_trans; [apply (eval_dsubst b _ _ dshift He1), seq_refl |].
    apply (eval_ext b _ _ _ _ He1 (dshift_seq x D)), seq_refl.
Qed.
