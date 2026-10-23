(** The readings of C3's [if] at a normal form of [bool]: at [true]
    or [false], what the branch reads; at any other normal form, the
    reflection of the neutral [if] of the readbacks of its motive,
    under a fresh variable, and of its branches, under [true] and
    [false].

    Source: Written here, following C2's IfReadings.v (CartesianGlue),
    with the circle among the readings and types. C2's file is written
    here, following C1c's IfReadings.v (CartesianPiSigma), unchanged but
    for its imports, since C2's Evaluation.v repeats C1c's [vif]. C1c's
    file follows C1c's Evaluation.v ([vif]) and C1b's [rif_cases]
    (CartesianPaths, ReadingLaws.v).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.Evaluation.

    License: MIT. *)

From Loquat.CartesianCircle Require Export Evaluation.

Lemma vif_true n C rho delta b w1 w2 :
  b dvar = RNf ttrue -> vif (S n) C rho delta b w1 w2 = w1 dvar.
Proof. intros E; simpl; rewrite E; reflexivity. Qed.

Lemma vif_false n C rho delta b w1 w2 :
  b dvar = RNf tfalse -> vif (S n) C rho delta b w1 w2 = w2 dvar.
Proof. intros E; simpl; rewrite E; reflexivity. Qed.

Lemma vif_ne n C rho delta b w1 w2 e TC t1 t2 : ~ (e = ttrue \/ e = tfalse) ->
  b dvar = RNf e ->
  readback_ty n C (econs vvar0 (renv S rho)) delta = Some TC ->
  readback n C (econs vtrue rho) delta w1 = Some t1 ->
  readback n C (econs vfalse rho) delta w2 = Some t2 ->
  vif (S n) C rho delta b w1 w2 = rreflect C (econs b rho) delta (tif TC e t1 t2).
Proof.
  intros He E E1 E2 E3; simpl; rewrite E, E1, E2, E3.
  destruct e; try reflexivity; exfalso; tauto.
Qed.

(** The three cases at once, with the readbacks not yet resolved. *)
Lemma vif_nf m C rho delta b w1 w2 c :
  b dvar = RNf c ->
  (c = ttrue /\ vif (S m) C rho delta b w1 w2 = w1 dvar) \/
  (c = tfalse /\ vif (S m) C rho delta b w1 w2 = w2 dvar) \/
  vif (S m) C rho delta b w1 w2 =
    match readback_ty m C (econs vvar0 (renv S rho)) delta,
          readback m C (econs vtrue rho) delta w1,
          readback m C (econs vfalse rho) delta w2 with
    | Some C', Some v1, Some v2 => rreflect C (econs b rho) delta (tif C' c v1 v2)
    | _, _, _ => RBot
    end.
Proof. intros E; cbn [vif]; rewrite E; destruct c; auto. Qed.
