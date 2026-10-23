(** The laws at [bool] of C3's completeness model: a regular
    computation reads the same normal form at pointwise equal stages;
    readings that are normal forms ([rnfs] of NbePer.v) are closed
    downwards in the fuel order and along [rrel]; and the behaviour at
    [bool] ([cbool] of NbePer.v) holds under shifting and along equal
    normal forms.

    Source: Written here, following C2's NbeBoolLaws.v (CartesianGlue),
    unchanged, and through it C1c's NbeBoolLaws.v (CartesianPiSigma),
    unchanged but for the readings of Glue types and of the circle's
    stuck composition, which are not normal forms. C1c's file follows its StageLaws.v,
    whose [rrel] gives the same normal form at pointwise equal stages,
    lifted to the computations of Computations.v.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeRegular.

    License: MIT. *)

From Loquat.CartesianCircle Require Export NbeRegular.

Lemma cnf_seq c sigma sigma' t : creg c -> seq sigma sigma' -> cnf c sigma t -> cnf c sigma' t.
Proof.
  intros (_ & Hc) Hs (m & Hm); exists m; intros m' Hl.
  rewrite <- (Hm m' Hl); symmetry; apply rnfo_rrel, Hc, Hs.
Qed.

Lemma rnfs_le a b : rle a b -> rnfs b -> rnfs a.
Proof.
  intros H [-> | (t & ->)]; destruct a; simpl in H; try contradiction; try discriminate;
    first [left; reflexivity | right; eexists; reflexivity].
Qed.

Lemma rnfs_rrel a b : rrel a b -> rnfs b -> rnfs a.
Proof.
  intros H [-> | (t & ->)]; destruct a; simpl in H; try contradiction; try discriminate;
    first [left; reflexivity | right; eexists; reflexivity].
Qed.

Lemma cbool_shift tau c : creg c -> cbool c -> cbool (comp_shift tau c).
Proof.
  intros R (B & S); split; [intros m sigma; apply B |].
  intros sigma s t Ht H.
  exact (cnf_seq _ _ _ _ R (seq_sym _ _ (dcomp_assoc s sigma tau)) (S _ s _ Ht H)).
Qed.

(** Computations that read the same normal forms behave alike at
    [bool], when both read only normal forms. *)
Lemma cbool_cnf c d : (forall sigma t, cnf c sigma t -> cnf d sigma t) ->
  (forall sigma t, cnf d sigma t -> cnf c sigma t) -> (forall m sigma, rnfs (d m sigma)) ->
  cbool c -> cbool d.
Proof.
  intros H1 H2 B (_ & S); split; [exact B |].
  intros sigma s t Ht H; apply H1, S, H2, H; exact Ht.
Qed.

(** A computation that reads only normal forms, at each stage those of
    one that behaves as a boolean, behaves as one. *)
Lemma cbool_same c d : (forall sigma, exists t, cnf c sigma t /\ cnf d sigma t) ->
  (forall m sigma, rnfs (c m sigma)) -> cbool d -> cbool c.
Proof.
  intros H B (_ & S); split; [exact B |]; intros sigma s t Ht Hc.
  destruct (H sigma) as (t1 & H1 & H1'). rewrite <- (cnf_unique _ _ _ _ Hc H1) in H1'.
  destruct (H (dcomp s sigma)) as (t2 & H2 & H2').
  rewrite (cnf_unique _ _ _ _ (S _ s _ Ht H1') H2'); exact H2.
Qed.
