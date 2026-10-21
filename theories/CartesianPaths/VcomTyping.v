(** Kan composition on the readings of C1b's model (NbeModel.v): a
    composition whose line of types is well formed, whose tube is well
    typed where its cofibration holds, and whose base is well typed and
    agrees with the tube at the source, is well typed at the target and
    equals the tube there where the cofibration holds; along a trivial
    direction it is its base; at [bool], with tube and base the same
    canonical boolean, it is that boolean; and at a path type, the
    tube of the line at [x] is an endpoint of the type on the faces of
    [x].

    Source: Written here, for Evaluation.v's [vcom]; no source. At a
    path type the proof follows [vcom], which reads composition as the
    equation of Typing.v's [com_path] does: pointwise, with the
    endpoints added to the tube on the faces [x = 0] and [x = 1].

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.NbeModel, CartesianInterval.Decision,
    CartesianInterval.Faces, CartesianInterval.Semantics,
    CartesianInterval.Unify, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Faces Semantics Unify.
From Loquat.CartesianPaths Require Export NbeModel.
Import ListNotations.

(** * Decisions without hypotheses *)

Lemma decide_nil a : decide [] a = true <-> Semantics.sat dvar a.
Proof.
  split; [| apply sat_dvar_decide].
  intros H; exact (entails_sound _ _ (decide_sound _ _ H) dvar ltac:(intros c [])).
Qed.

Lemma decide_nil_eq r s : decide [] (ceq r s) = true -> r = s.
Proof. intros H; apply decide_nil in H; simpl in H; now rewrite !dsubst_id in H. Qed.

Lemma decide_nil_or a b :
  decide [] (cor a b) = true -> decide [] a = true \/ decide [] b = true.
Proof. rewrite !decide_nil; simpl; tauto. Qed.

Lemma decide_nil_or_l a b : decide [] a = true -> decide [] (cor a b) = true.
Proof. rewrite !decide_nil; simpl; tauto. Qed.

Lemma decide_nil_or_r a b : decide [] b = true -> decide [] (cor a b) = true.
Proof. rewrite !decide_nil; simpl; tauto. Qed.

Lemma decide_csubst k a : decide [] (csubst k a) = true <-> Semantics.sat k a.
Proof.
  rewrite decide_nil, sat_csubst. apply sat_ext; intros n; apply dsubst_id.
Qed.

Lemma decide_refine k k' a :
  decide [] (csubst k a) = true -> decide [] (csubst (dcomp k' k) a) = true.
Proof. rewrite !decide_csubst; apply sat_mono. Qed.

(** * Stages of the direction of composition *)

(** A reading at the direction [R], of a line or tube over the
    current stage [D], is a reading at the stage [R] and [D]. *)
Lemma com_stage_seq R D : seq (dcomp (dscons R dvar) (dup D)) (dscons R D).
Proof.
  intros [| n]; [reflexivity |]. unfold dcomp, dup; cbn [dscons].
  now rewrite dscons_dshift, dsubst_id.
Qed.

(** * Composition on readings *)

(** [vcom] reads its line [T] at stages whose index [0] is the
    direction of composition, its tube [t] where [a] holds, and its
    base [b] at the current stage. *)
Lemma vcom_typed s T r r' a t b :
  (forall tau, rwf s (T tau)) ->
  (forall tau, decide [] (csubst tau (cshift a)) = true -> rtyped s (T tau) (t tau)) ->
  rtyped s (T (dscons r dvar)) (b dvar) ->
  (decide [] a = true -> req (t (dscons r dvar)) (b dvar)) ->
  rtyped s (T (dscons r' dvar)) (vcom s T r r' a t b) /\
  (decide [] a = true -> req (vcom s T r r' a t b) (t (dscons r' dvar))).
Proof.
revert T a t b; induction s as [| s IH]; intros T a t b HT Ht Hb Hab.
- simpl. destruct (dim_eqb r r') eqn:Er.
  + apply dim_eqb_spec in Er; subst r'. split; [exact Hb | intros Ha; apply req_sym, Hab, Ha].
  + destruct (decide [] a) eqn:Ha.
    * split; [apply Ht; now rewrite csubst_dscons_cshift | intros _; apply req_refl].
    * split; [| discriminate]. unfold rstuck; cbv zeta. destruct (andb _ _); exact I.
- assert (Hd : forall r0 x, dsubst (dscons r0 dvar) (dshift_dim x) = x)
    by (intros r0 x; unfold dshift_dim; now rewrite dscons_dshift, dsubst_id).
  assert (Hx : forall x,
    rtyped s (rline (T (dscons r' dvar)) x) (rapp (vcom (SPath s) T r r' a t b) x) /\
    (decide [] (cor a (cor (ceq x d0) (ceq x d1))) = true ->
     req (rapp (vcom (SPath s) T r r' a t b) x)
       (if decide [] a then rapp (t (dscons r' dvar)) x
        else if decide [] (ceq x d0) then rend0 (T (dscons r' dvar))
        else rend1 (T (dscons r' dvar))))).
  { intros x; cbn [rapp vcom]; cbv zeta.
    match goal with |- rtyped _ _ (vcom s ?T0 _ _ ?a0 ?t0 ?b0) /\ _ =>
      destruct (IH T0 a0 t0 b0) as [H1 H2] end; cycle 4.
    { cbv beta in H1, H2. rewrite Hd in H1. split; [exact H1 |].
      intros Hc; eapply req_trans; [apply H2, Hc |]. rewrite csubst_dscons_cshift.
      cbn [csubst]. rewrite Hd; cbn [dsubst]. apply req_refl. }
    all: cbv beta.
    - intros tau; specialize (HT tau); destruct (T tau); simpl in HT; [contradiction | apply HT].
    - intros tau Hc. destruct (decide [] (csubst tau (cshift a))) eqn:Ha.
      + specialize (Ht tau Ha); destruct (T tau), (t tau); simpl in Ht; try contradiction; apply Ht.
      + specialize (HT tau). cbn [csubst dsubst] in *.
        destruct (decide [] (ceq _ d0)) eqn:H0.
        * apply decide_nil_eq in H0; rewrite H0. destruct (T tau); simpl in HT; [contradiction | apply HT].
        * change (decide [] (cor (csubst tau (cshift a)) (cor (ceq (dsubst tau (dshift_dim x)) d0)
            (ceq (dsubst tau (dshift_dim x)) d1))) = true) in Hc.
          apply decide_nil_or in Hc as [Hc | Hc]; [congruence |].
          apply decide_nil_or in Hc as [Hc | Hc]; [congruence |].
          apply decide_nil_eq in Hc; rewrite Hc. destruct (T tau); simpl in HT; [contradiction | apply HT].
    - rewrite Hd, dsubst_id. destruct (T (dscons r dvar)), (b dvar); simpl in Hb; try contradiction; apply Hb.
    - intros Hc. rewrite csubst_dscons_cshift. cbn [csubst dsubst]. rewrite Hd, dsubst_id.
      destruct (decide [] a) eqn:Ha; [apply rapp_req, Hab; reflexivity |].
      pose proof (HT (dscons r dvar)) as HTr.
      destruct (T (dscons r dvar)), (b dvar); simpl in Hb, HTr; try contradiction.
      destruct Hb as (Hb0 & Hb1 & _); simpl.
      destruct (decide [] (ceq x d0)) eqn:H0; [apply decide_nil_eq in H0; subst x; apply req_sym, Hb0 |].
      apply decide_nil_or in Hc as [Hc | Hc]; [congruence |].
      apply decide_nil_or in Hc as [Hc | Hc]; [congruence |].
      apply decide_nil_eq in Hc; subst x; apply req_sym, Hb1. }
  assert (Ht' : decide [] a = true -> rtyped (SPath s) (T (dscons r' dvar)) (t (dscons r' dvar)))
    by (intros Ha; apply Ht; now rewrite csubst_dscons_cshift).
  set (V := vcom (SPath s) T r r' a t b) in *.
  assert (HV : V = RPath (fun x => rapp V x)) by reflexivity.
  clearbody V; rewrite HV.
  specialize (HT (dscons r' dvar)).
  destruct (T (dscons r' dvar)) as [| L e0 e1]; [contradiction |].
  destruct HT as (HL & H0 & H1). cbn [rline rend0 rend1] in Hx.
  simpl; split; [split; [| split] |].
  + destruct (Hx d0) as [_ Hx0].
    eapply req_trans; [apply Hx0, decide_nil_or_r, decide_nil_or_l, decide_nil; reflexivity |].
    rewrite (proj2 (decide_nil (ceq d0 d0)) eq_refl).
    destruct (decide [] a) eqn:Ha; [| apply req_refl].
    specialize (Ht' eq_refl); destruct (t (dscons r' dvar)); [contradiction |].
    apply Ht'.
  + destruct (Hx d1) as [_ Hx1].
    eapply req_trans; [apply Hx1, decide_nil_or_r, decide_nil_or_r, decide_nil; reflexivity |].
    destruct (decide [] (ceq d1 d0)) eqn:E10; [apply decide_nil_eq in E10; discriminate |].
    destruct (decide [] a) eqn:Ha; [| apply req_refl].
    specialize (Ht' eq_refl); destruct (t (dscons r' dvar)); [contradiction |].
    apply Ht'.
  + intros x; apply Hx.
  + intros Ha; specialize (Ht' Ha); destruct (t (dscons r' dvar)) as [| h]; [contradiction |].
    intros x; destruct (Hx x) as [_ Hx']. rewrite Ha in Hx'.
    apply Hx', decide_nil_or_l, Ha.
Qed.

(** A composition along a trivial direction is its base. *)
Lemma vcom_refl s A T r a t b : rtyped s A (b dvar) -> req (vcom s T r r a t b) (b dvar).
Proof.
  revert A T a t b; induction s as [| s IH]; intros A T a t b Hb; simpl.
  - rewrite (proj2 (dim_eqb_spec r r) eq_refl). apply req_refl.
  - destruct (b dvar) as [| g] eqn:Eb; [contradiction |]. intros x.
    eapply req_trans; [apply (IH (rline A x)); cbv beta; rewrite Eb, dsubst_id; apply Hb |].
    cbv beta; rewrite Eb, dsubst_id; apply req_refl.
Qed.

(** At [bool], a composition whose tube and base are the same
    canonical boolean is that boolean, stuck or not. *)
Lemma vcom_canon T r r' a t b c :
  (c = ttrue \/ c = tfalse) ->
  (forall tau, decide [] (csubst tau (cshift a)) = true -> req (t tau) (RNf c)) ->
  req (b dvar) (RNf c) -> req (vcom SBool T r r' a t b) (RNf c).
Proof.
  intros Hc Ht Hb; simpl. destruct (dim_eqb r r'); [exact Hb |].
  destruct (decide [] a) eqn:Ha; [apply Ht; now rewrite csubst_dscons_cshift |].
  unfold rstuck; cbv zeta. rewrite (rnf_req _ _ Hb); simpl rnf.
  assert (Hcc : bool_eqb c c = true) by (destruct Hc; subst; reflexivity).
  rewrite Hcc, (proj2 (forallb_forall _ _)); [apply req_refl |].
  intros e He; rewrite (rnf_req _ _ (Ht _ (face_tube _ _ He))); exact Hcc.
Qed.

(** * The tube of a composition at a path type *)

(** [vcom]'s tube for the line at [x]: the tube applied to [x] where
    [a] holds, and the endpoints of the type on the faces of [x]. *)
Definition vtube (T : tval) (a : cof) (t : val) (x : dim) : val :=
  fun k => if decide [] (csubst k (cshift a)) then rapp (t k) (dsubst k (dshift_dim x))
           else if decide [] (csubst k (ceq (dshift_dim x) d0)) then rend0 (T k)
           else rend1 (T k).

Lemma vtube_end s T a t x k :
  (decide [] (csubst k (cshift a)) = true -> rtyped (SPath s) (T k) (t k)) ->
  (dsubst k (dshift_dim x) = d0 -> req (vtube T a t x k) (rend0 (T k))) /\
  (dsubst k (dshift_dim x) = d1 -> req (vtube T a t x k) (rend1 (T k))).
Proof.
  intros Htk; unfold vtube. destruct (decide [] (csubst k (cshift a))).
  - specialize (Htk eq_refl). destruct (t k) as [| f]; [contradiction |].
    destruct Htk as (H0 & H1 & _). split; intros E; rewrite E; assumption.
  - cbn [csubst dsubst]. split; intros E; rewrite E;
    [rewrite (proj2 (decide_nil (ceq d0 d0)) eq_refl); apply req_refl |].
    destruct (decide [] (ceq d1 d0)) eqn:E10; [| apply req_refl].
    apply decide_nil_eq in E10; discriminate.
Qed.

(** Where its cofibration holds but [a] does not, [x] is an endpoint. *)
Lemma vtube_face a x k :
  decide [] (csubst k (cshift (cor a (cor (ceq x d0) (ceq x d1))))) = true ->
  decide [] (csubst k (cshift a)) = false ->
  dsubst k (dshift_dim x) = d0 \/ dsubst k (dshift_dim x) = d1.
Proof.
  intros Hd Ha.
  change (decide [] (cor (csubst k (cshift a)) (cor (ceq (dsubst k (dshift_dim x)) d0)
    (ceq (dsubst k (dshift_dim x)) d1))) = true) in Hd.
  apply decide_nil_or in Hd as [Hd | Hd]; [congruence |].
  apply decide_nil_or in Hd as [Hd | Hd]; apply decide_nil_eq in Hd; auto.
Qed.
