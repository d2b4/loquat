(** Naturality of Kan composition on the readings of C1b's model
    (NbeModel.v, NbeNatural.v): a composition read at a stage refines
    to its reading at any later stage, when its line of types, its
    tube and its base are natural, well typed and agree as in
    VcomTyping.v, at every stage. A stuck composition at [bool] that
    reads a canonical boolean reads it on every face of its
    cofibration, and a later stage that satisfies the cofibration
    factors through the unifier of one of its faces.

    Source: Written here, extending VcomTyping.v and NbeTypeNatural.v;
    no source.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.VcomTyping, CartesianPaths.NbeTypeNatural,
    CartesianInterval.Decision, CartesianInterval.Faces,
    CartesianInterval.Semantics, CartesianInterval.Unify, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool Arith.
From Loquat.CartesianInterval Require Import Decision Faces Semantics Unify.
From Loquat.CartesianPaths Require Export VcomTyping NbeTypeNatural.
Import ListNotations.

(** * Faces and later stages *)

(** A stage that satisfies a proper equation factors through its
    unifier. *)
Lemma face_mgu_factor e tau :
  proper e = true -> Semantics.sat tau (eqc e) ->
  forall n, dsubst tau (face_mgu e n) = tau n.
Proof.
  intros He Hs n. destruct (face_mgu_dassign e He) as (m & w & _ & Ee & Hu).
  rewrite Hu; unfold dassign. destruct (Nat.eqb_spec n m) as [-> | _]; [| reflexivity].
  destruct Ee as [-> | ->]; unfold eqc in Hs; simpl in Hs; congruence.
Qed.

(** A stage that satisfies a cofibration that does not hold
    satisfies one of its faces. *)
Lemma faces_hit a tau :
  decide [] a = false -> Semantics.sat tau a ->
  exists e, In e (faces a) /\ Semantics.sat tau (eqc e).
Proof.
  intros Ha Hs. apply sat_disj.
  apply (entails_sound _ _ (faces_cover a Ha)); intros c [<- | []]; exact Hs.
Qed.

(** So a tube natural on the faces of [a], and canonical there, is
    canonical at every stage that satisfies [a]. *)
Lemma tube_canon_hit a t c tau :
  vrel t t -> (c = ttrue \/ c = tfalse) ->
  (forall k k', decide [] (csubst k (cshift a)) = true ->
     rnat SBool k' (t k) (t (dcomp k' k))) ->
  decide [] a = false ->
  (forall e, In e (faces a) -> t (dup (face_mgu e)) = RNf c) ->
  Semantics.sat (fun n => tau (S n)) a -> t tau = RNf c.
Proof.
  intros Hv Hc Hn Ha Hf Hs.
  destruct (faces_hit _ _ Ha Hs) as (e & He & Hse).
  assert (E : seq (dcomp tau (dup (face_mgu e))) tau).
  { intros [| n]; [reflexivity |]. unfold dcomp, dup; cbn [dscons].
    unfold dshift; rewrite dsubst_comp; cbn [dsubst].
    exact (face_mgu_factor e _ (faces_proper _ _ He) Hse n). }
  specialize (Hn _ tau (face_tube _ _ He) c Hc (Hf e He)).
  assert (Hq := Hv _ _ E); rewrite Hn in Hq.
  destruct (t tau); simpl in Hq; [now subst | contradiction].
Qed.

(** * Canonical booleans at later stages *)

Lemma bool_eqb_canon c u : (c = ttrue \/ c = tfalse) -> bool_eqb c u = true -> u = c.
Proof. intros [-> | ->]; destruct u; simpl; congruence. Qed.

Lemma nat_canon v k k' k'' c :
  vrel v v -> (c = ttrue \/ c = tfalse) -> rnat SBool k' (v k) (v (dcomp k' k)) ->
  v k = RNf c -> seq (dcomp k' k) k'' -> v k'' = RNf c.
Proof.
  intros Hv Hc Hn E Hs. specialize (Hn c Hc E). assert (Hq := Hv _ _ Hs).
  rewrite Hn in Hq. destruct (v k''); simpl in Hq; [now subst | contradiction].
Qed.

Lemma seq_dvar_l k : seq (dcomp dvar k) k.
Proof. intros n; apply dsubst_id. Qed.

(** * Naturality of composition *)

Lemma vcom_nat s T r r' a t b tau :
  trel T T -> vrel t t -> vrel b b ->
  (forall k, rwf s (T k)) ->
  (forall k k', tnat s k' (T k) (T (dcomp k' k))) ->
  (forall k, decide [] (csubst k (cshift a)) = true -> rtyped s (T k) (t k)) ->
  (forall k k', decide [] (csubst k (cshift a)) = true ->
     rnat s k' (t k) (t (dcomp k' k))) ->
  (forall k, rtyped s (T (dscons (dsubst k r) k)) (b k)) ->
  (forall k k', rnat s k' (b k) (b (dcomp k' k))) ->
  (forall k, decide [] (csubst k a) = true -> req (t (dscons (dsubst k r) k)) (b k)) ->
  rnat s tau (vcom s T r r' a t b)
    (vcom s (tshift (dup tau) T) (dsubst tau r) (dsubst tau r') (csubst tau a)
       (vshift (dup tau) t) (vshift tau b)).
Proof.
  revert T a t b tau; induction s as [| s IH];
    intros T a t b tau HT Ht Hb HTw HTn Htt Htn Hbt Hbn Hab.
  - intros c Hc E. cbn [vcom] in E |- *. unfold vshift.
    assert (Sd : seq (dcomp tau dvar) (dcomp dvar tau))
      by (intros n; symmetry; apply dsubst_id).
    destruct (dim_eqb r r') eqn:Er.
    + apply dim_eqb_spec in Er; subst r'. rewrite (proj2 (dim_eqb_spec _ _) eq_refl).
      exact (nat_canon b _ _ _ c Hb Hc (Hbn dvar tau) E Sd).
    + destruct (decide [] a) eqn:Ha.
      * assert (Ha' : decide [] (csubst tau a) = true)
          by (apply decide_csubst; apply decide_nil in Ha; exact (sat_mono _ tau _ Ha)).
        assert (Ht0 : rnat SBool tau (t (dscons r' dvar)) (t (dcomp tau (dscons r' dvar))))
          by (apply Htn; now rewrite csubst_dscons_cshift).
        destruct (dim_eqb (dsubst tau r) (dsubst tau r')) eqn:Er'.
        -- apply dim_eqb_spec in Er'.
           assert (E1 : t (dscons (dsubst tau r) tau) = RNf c).
           { apply (nat_canon t _ _ _ c Ht Hc Ht0 E).
             intros [| n]; [exact (eq_sym Er') | reflexivity]. }
           assert (E2 := Hab tau Ha'); rewrite E1 in E2.
           assert (E3 : b tau = RNf c)
             by (destruct (b tau); simpl in E2; [now subst | contradiction]).
           assert (Hq := Hb _ _ (seq_dvar_l tau)); rewrite E3 in Hq.
           destruct (b (dcomp dvar tau)); simpl in Hq; [now subst | contradiction].
        -- rewrite Ha'. apply (nat_canon t _ _ _ c Ht Hc Ht0 E).
           intros n; rewrite (com_stage_seq _ tau n). destruct n; reflexivity.
      * revert E; unfold rstuck; cbv zeta.
        destruct (andb _ _) eqn:Eq; intros E;
          [| injection E as E; destruct Hc; subst; discriminate].
        injection E as E. apply andb_true_iff in Eq as [_ Eq].
        rewrite forallb_forall in Eq.
        assert (Eb : b dvar = RNf c).
        { specialize (Hbt dvar); destruct (b dvar); simpl in *; [now subst | contradiction]. }
        assert (Hf : forall e, In e (faces a) -> t (dup (face_mgu e)) = RNf c).
        { intros e He. specialize (Eq e He). specialize (Htt _ (face_tube _ _ He)).
          rewrite E in Eq. destruct (t (dup (face_mgu e))); simpl in Htt; [| contradiction].
          simpl in Eq. now rewrite (bool_eqb_canon _ _ Hc Eq). }
        assert (Eb' : b (dcomp dvar tau) = RNf c)
          by exact (nat_canon b _ _ _ c Hb Hc (Hbn dvar tau) Eb Sd).
        destruct (dim_eqb (dsubst tau r) (dsubst tau r')); [exact Eb' |].
        destruct (decide [] (csubst tau a)) eqn:Ha'.
        -- apply (tube_canon_hit a t c _ Ht Hc Htn Ha Hf).
           apply decide_csubst in Ha'. revert Ha'; apply sat_ext; intros n.
           unfold dcomp, dup; cbn [dscons]. now rewrite dscons_dshift, dsubst_id.
        -- unfold rstuck; cbv zeta. rewrite Eb'; simpl rnf.
           rewrite (proj2 (forallb_forall _ _)).
           ++ destruct Hc; subst; reflexivity.
           ++ intros e' He'. rewrite (tube_canon_hit a t c _ Ht Hc Htn Ha Hf).
              ** destruct Hc; subst; reflexivity.
              ** assert (Hs' := face_mgu_sat_cof _ _ He'). apply sat_csubst in Hs'.
                 apply (sat_mono _ dshift) in Hs'. revert Hs'; apply sat_ext; intros n.
                 unfold dcomp, dup; cbn [dscons]. apply dsubst_up_shift.
  - cbn [vcom rnat]. intros x. cbv zeta.
    change (fun k => if decide [] (csubst k (cshift a)) then rapp (t k) (dsubst k (dshift_dim x))
      else if decide [] (csubst k (ceq (dshift_dim x) d0)) then rend0 (T k) else rend1 (T k))
      with (vtube T a t x).
    assert (Ex : forall R k, dsubst (dscons R k) (dshift_dim x) = dsubst k x)
      by (intros R k; apply dscons_dshift).
    assert (Ea : forall R k, csubst (dscons R k) (cshift a) = csubst k a)
      by (intros R k; unfold cshift; rewrite csubst_comp; now apply csubst_ext).
    assert (Hend : forall k, (dsubst k (dshift_dim x) = d0 -> req (vtube T a t x k) (rend0 (T k))) /\
                             (dsubst k (dshift_dim x) = d1 -> req (vtube T a t x k) (rend1 (T k))))
      by (intros k; apply (vtube_end s), Htt).
    match goal with |- rnat _ _ (vcom s ?T1 _ _ ?a1 ?t1 ?b1) _ =>
      eapply rnat_req; [apply (IH T1 a1 t1 b1 tau) | apply req_refl | apply vcom_ext] end.
    + intros k k' Hk; cbv beta. rewrite (dsubst_seq _ _ _ Hk). apply rline_rteq, HT, Hk.
    + intros k k' Hk; unfold vtube.
      rewrite (csubst_seq _ _ (cshift a) Hk), (csubst_seq _ _ (ceq _ d0) Hk), (dsubst_seq _ _ _ Hk).
      destruct (decide [] _); [apply rapp_req, Ht, Hk |].
      destruct (decide [] _); [apply rend0_rteq, HT, Hk | apply rend1_rteq, HT, Hk].
    + intros k k' Hk; cbv beta. rewrite (dsubst_seq _ _ x Hk). apply rapp_req, Hb, Hk.
    + intros k; specialize (HTw k); destruct (T k); simpl in HTw; [contradiction | apply HTw].
    + intros k k'; cbv beta. pose proof (HTw k) as H1; pose proof (HTw (dcomp k' k)) as H2.
      pose proof (HTn k k') as H3.
      destruct (T k), (T (dcomp k' k)); simpl in H1, H2, H3; try contradiction.
      simpl; rewrite dsubst_dcomp. apply H3.
    + intros k Hd. destruct (decide [] (csubst k (cshift a))) eqn:Ha.
      * unfold vtube; rewrite Ha. specialize (Htt k Ha).
        destruct (T k), (t k); simpl in Htt; try contradiction; apply Htt.
      * specialize (HTw k). destruct (vtube_face _ _ _ Hd Ha) as [E | E].
        -- eapply rtyped_req; [| apply req_sym, (proj1 (Hend k)), E].
           rewrite E. destruct (T k); simpl in HTw; [contradiction | apply HTw].
        -- eapply rtyped_req; [| apply req_sym, (proj2 (Hend k)), E].
           rewrite E. destruct (T k); simpl in HTw; [contradiction | apply HTw].
    + intros k k' Hd.
      assert (Hk' : forall c, dsubst k (dshift_dim x) = c -> (c = d0 \/ c = d1) ->
                dsubst (dcomp k' k) (dshift_dim x) = c)
        by (intros c E [-> | ->]; rewrite dsubst_dcomp, E; reflexivity).
      pose proof (HTw k) as H1; pose proof (HTw (dcomp k' k)) as H2; pose proof (HTn k k') as H3.
      destruct (decide [] (csubst k (cshift a))) eqn:Ha.
      * assert (Ha2 := decide_complete _ _ (entails_nil_comp _ k' k (decide_sound _ _ Ha))). unfold vtube; rewrite Ha, Ha2.
        pose proof (Htt k Ha) as H4; pose proof (Htt _ Ha2) as H5; pose proof (Htn k k' Ha) as H6.
        destruct (t k), (t (dcomp k' k)); simpl in H4, H5; try contradiction.
        simpl; rewrite dsubst_dcomp. apply H6.
      * destruct (vtube_face _ _ _ Hd Ha) as [E | E].
        -- eapply rnat_req; [| apply req_sym, (proj1 (Hend k)), E |
             apply req_sym, (proj1 (Hend _)), (Hk' _ E), or_introl, eq_refl].
           destruct (T k), (T (dcomp k' k)); simpl in H1, H2, H3; try contradiction; apply H3.
        -- eapply rnat_req; [| apply req_sym, (proj2 (Hend k)), E |
             apply req_sym, (proj2 (Hend _)), (Hk' _ E), or_intror, eq_refl].
           destruct (T k), (T (dcomp k' k)); simpl in H1, H2, H3; try contradiction; apply H3.
    + intros k; cbv beta. rewrite Ex. specialize (Hbt k).
      destruct (b k); [contradiction |]. apply Hbt.
    + intros k k'; cbv beta. pose proof (Hbt k) as H1; pose proof (Hbt (dcomp k' k)) as H2.
      pose proof (Hbn k k') as H3.
      destruct (b k), (b (dcomp k' k)); simpl in H1, H2; try contradiction.
      simpl; rewrite dsubst_dcomp. apply H3.
    + intros k Hd. cbv beta. destruct (decide [] (csubst k a)) eqn:Ha.
      * unfold vtube; rewrite Ea, Ha, Ex. apply rapp_req, Hab, Ha.
      * assert (Ha' : decide [] (csubst (dscons (dsubst k r) k) (cshift a)) = false)
          by (now rewrite Ea).
        assert (Hd' : decide [] (csubst (dscons (dsubst k r) k)
                  (cshift (cor a (cor (ceq x d0) (ceq x d1))))) = true).
        { change (decide [] (cor (csubst (dscons (dsubst k r) k) (cshift a))
            (cor (ceq (dsubst (dscons (dsubst k r) k) (dshift_dim x)) d0)
                 (ceq (dsubst (dscons (dsubst k r) k) (dshift_dim x)) d1))) = true).
          rewrite Ea, !Ex. exact Hd. }
        specialize (Hbt k). destruct (b k) as [| g]; [contradiction |].
        destruct Hbt as (Hb0 & Hb1 & _).
        destruct (vtube_face _ _ _ Hd' Ha') as [E | E];
          assert (E' := E); rewrite Ex in E'; rewrite E'; simpl rapp.
        -- eapply req_trans; [apply (proj1 (Hend _)), E | apply req_sym, Hb0].
        -- eapply req_trans; [apply (proj2 (Hend _)), E | apply req_sym, Hb1].
    + intros k; unfold tshift; cbv beta. rewrite dsubst_dcomp, dsubst_up_shift. apply rteq_refl.
    + intros k _. unfold vtube, vshift, tshift.
      assert (EA : csubst (dcomp k (dup tau)) (cshift a) = csubst k (cshift (csubst tau a)))
        by (rewrite <- csubst_up_shift, csubst_comp; reflexivity).
      assert (EX : dsubst (dcomp k (dup tau)) (dshift_dim x) = dsubst k (dshift_dim (dsubst tau x)))
        by (rewrite dsubst_dcomp, dsubst_up_shift; reflexivity).
      cbn [csubst]. rewrite EA, EX. apply req_refl.
    + intros k; unfold vshift; cbv beta. rewrite dsubst_dcomp. apply req_refl.
Qed.
