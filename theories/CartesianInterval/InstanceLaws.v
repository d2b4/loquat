(** Laws of decisions without hypotheses and of the instances that
    satisfy a list of cofibrations, which mention no term or type: a
    cofibration is decided true without hypotheses exactly where the
    generic point satisfies it; an instance satisfies a list up to
    pointwise equality, along later stages, after a binder of a
    dimension, and without its head; a cofibration shifted past
    dimensions holds at a stage extended by them where it holds at the
    stage; no instance satisfies hypotheses
    that entail [0 = 1], one makes dimensions equal that the hypotheses
    equate and cofibrations equivalent that they make equivalent, and
    at one that satisfies hypotheses entailing [a ∨ b],
    either [a] is decided true or it is decided false and [b] holds;
    decisions along later stages and under a dimension binder.
    The NbE models of C1b to C4 read their splits and compositions
    through these laws.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §4, the substitutions [σ : Γ ⇒ I] for a
    context of dimension names before Theorem 4.3 (pp. 16–17), as
    Instances.v does. Moved from C1b's NbeRules.v, NbeCom.v,
    NbeModel.v, NbeSemCom.v, NbeSemPaths.v, NbeComEq.v, VcomTyping.v, NbeNatural.v
    and GluingComBool.v (CartesianPaths) and C1c's NbeSemForm.v, NbeSemPath.v, NbeSplit.v,
    NbeSemSplit.v, NbeKanPathLaws.v and NbeKanLine.v (CartesianPiSigma), and the
    decisions along stages and lines that C2, C2-Plain, C3 and C4
    restated alike, so that each law is stated once. The name [sat] is also that of satisfaction in the cube model
    (Semantics.v), which this file qualifies.

    System: CartesianInterval. Layer: algorithms.
    Dependencies: CartesianInterval.Instances, CartesianInterval.Faces,
    CartesianInterval.Stages, CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces Stages.
From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianInterval Require Import Instances.
Import ListNotations.

(** * Decisions without hypotheses *)

Lemma decide_nil a : decide [] a = true <-> Semantics.sat dvar a.
Proof.
  split; [| apply sat_dvar_decide].
  intros H; exact (Semantics.entails_sound _ _ (decide_sound _ _ H) dvar ltac:(intros c [])).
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
  rewrite decide_nil, Semantics.sat_csubst. apply Semantics.sat_ext; intros n; apply dsubst_id.
Qed.

Lemma sat_entails_nil theta a : Semantics.sat theta a -> entails [] (csubst theta a).
Proof. intros H; apply entails_complete; intros sigma _; apply Semantics.sat_csubst, Semantics.sat_mono, H. Qed.

(** Cofibrations true at the same points are decided alike. *)
Lemma decide_iff a a' :
  (forall rho, Semantics.sat rho a <-> Semantics.sat rho a') -> decide [] a = decide [] a'.
Proof.
  intros H. destruct (decide [] a) eqn:Ea, (decide [] a') eqn:Ea'; auto.
  - apply decide_nil, H, decide_nil in Ea; congruence.
  - apply decide_nil, H, decide_nil in Ea'; congruence.
Qed.

(** A cofibration that holds at a stage holds at every later one. *)
Lemma entails_nil_comp a sigma delta : entails [] (csubst delta a) ->
  entails [] (csubst (dcomp sigma delta) a).
Proof. intros H; unfold dcomp; rewrite <- csubst_comp; exact (entails_subst _ _ H sigma). Qed.

(** * Stages that satisfy hypotheses *)

Lemma sat_tl rho c phi : sat rho (c :: phi) -> sat rho phi.
Proof. intros H c' Hc; apply H; right; exact Hc. Qed.

(** A stage that satisfies hypotheses satisfies what they entail. *)
Lemma sat_cof_le rho psi phi : cof_le psi phi -> sat rho psi -> sat rho phi.
Proof. intros H Hs c Hc; exact (sat_entails _ _ _ Hs (H c Hc)). Qed.

Lemma sat_seq rho rho' phi : seq rho rho' -> sat rho phi -> sat rho' phi.
Proof. intros E H c Hc. rewrite <- (csubst_seq _ _ c E). apply H, Hc. Qed.

Lemma sat_refine phi delta sigma tau :
  sat (dcomp sigma delta) phi -> sat (dcomp (dcomp tau sigma) delta) phi.
Proof.
  intros H; eapply sat_seq; [apply seq_sym, dcomp_assoc |].
  exact (sat_comp _ _ _ H).
Qed.

Lemma sat_unshift rho r phi :
  sat (dscons r rho) (cshift_ctx phi) -> sat rho phi.
Proof.
  intros H c Hc. assert (Hc' : In (cshift c) (cshift_ctx phi))
    by (apply in_map, Hc).
  specialize (H _ Hc'). unfold cshift in H; rewrite csubst_comp in H.
  rewrite (csubst_ext _ rho) in H; [exact H | reflexivity].
Qed.

(** Cofibrations hold after a substitution of dimensions where they
    hold at the stage that reads it. *)
Lemma sat_map_csubst D zeta phi : sat (dcomp D zeta) phi -> sat D (map (csubst zeta) phi).
Proof.
  intros H c Hc; apply in_map_iff in Hc; destruct Hc as (c0 & <- & Hc0).
  rewrite csubst_comp; exact (H c0 Hc0).
Qed.

(** The stage [dvar] after [dup δ] satisfies the hypotheses shifted
    past the direction, when [δ] satisfies them. *)
Lemma sat_dup phi D : sat D phi -> sat (dcomp dvar (dup D)) (cshift_ctx phi).
Proof. intros H; eapply sat_seq; [apply seq_sym, dcomp_id_l | apply sat_up, H]. Qed.

Lemma sat_line phi sigma delta r :
  sat (dcomp sigma delta) phi ->
  sat (dcomp dvar (dscons r (dcomp sigma delta))) (cshift_ctx phi).
Proof. intros H; eapply sat_seq; [apply seq_sym, dcomp_id_l | apply sat_shift, H]. Qed.

(** Hypotheses that hold at every stage of a line hold at every stage
    of a step [σ] of it. *)
Lemma sat_line_comp phi delta sigma :
  (forall s x, sat (dscons x (dcomp s delta)) phi) ->
  forall s x, sat (dscons x (dcomp s (dcomp sigma delta))) phi.
Proof.
  intros Hs s x.
  exact (sat_seq _ _ _ (dscons_seq _ _ _ (dcomp_assoc s sigma delta)) (Hs (dcomp s sigma) x)).
Qed.

(** A cofibration shifted past one or two dimensions holds at a stage
    extended by them exactly where it holds at the stage. *)
Lemma sat_line_stage sigma tau y D c :
  Semantics.sat (dcomp sigma (dscons y (dcomp tau D))) (cshift c) <->
  Semantics.sat (dcomp (dcomp sigma tau) D) c.
Proof.
  rewrite Semantics.sat_cshift; apply Semantics.sat_ext; intros n; unfold dcomp; cbn.
  apply dsubst_comp.
Qed.

Lemma sat_tube_stage sigma tau z w D c :
  Semantics.sat (dcomp sigma (dscons z (dscons w (dcomp tau D)))) (cshift (cshift c)) <->
  Semantics.sat (dcomp (dcomp sigma tau) D) c.
Proof.
  rewrite !Semantics.sat_cshift; apply Semantics.sat_ext; intros n; unfold dcomp; cbn.
  apply dsubst_comp.
Qed.

(** Cofibrations equivalent under [φ] are equivalent at a stage that
    satisfies [φ]. *)
Lemma stage_iff phi D a a' :
  sat D phi -> entails (a :: phi) a' -> entails (a' :: phi) a ->
  forall rho, Semantics.sat rho (csubst D a) <-> Semantics.sat rho (csubst D a').
Proof.
  intros Hs H1 H2 rho.
  assert (Hp : forall c, In c phi -> Semantics.sat (fun n => dsubst rho (D n)) c).
  { intros c Hc; apply Semantics.sat_csubst, (Semantics.entails_sound _ _ (Hs c Hc)); intros _ []. }
  rewrite !Semantics.sat_csubst; split; intros Ha;
    [apply (Semantics.entails_sound _ _ H1) | apply (Semantics.entails_sound _ _ H2)];
    intros c [<- | Hc]; auto.
Qed.

(** No stage satisfies hypotheses that entail [0 = 1]. *)
Lemma sat_absurd rho phi : sat rho phi -> entails phi cbot -> False.
Proof. intros Hs H. exact (Semantics.consistent (sat_entails _ _ _ Hs H)). Qed.

(** Dimensions equal under the hypotheses are equal at a stage that
    satisfies them. *)
Lemma sat_entails_eq rho phi r r' : sat rho phi -> entails phi (ceq r r') ->
  dsubst rho r = dsubst rho r'.
Proof. intros Hs He; apply decide_nil_eq, decide_complete, (sat_entails _ _ _ Hs He). Qed.

(** At a stage where [a ∨ b] holds, [a] is decided true there and
    holds, or it is decided false and [b] holds. *)
Lemma split_stage rho phi a b :
  sat rho phi -> entails phi (cor a b) ->
  (decide [] (csubst rho a) = true /\ sat rho (a :: phi)) \/
  (decide [] (csubst rho a) = false /\ sat rho (b :: phi)).
Proof.
  intros Hs Hab. destruct (decide [] (csubst rho a)) eqn:E.
  - left. split; [reflexivity |].
    apply sat_cons; [exact Hs | apply decide_sound, E].
  - right. split; [reflexivity |]. apply sat_cons; [exact Hs |].
    destruct (entails_nil_or _ _ (sat_entails _ _ _ Hs Hab)) as [Ha | Hb];
      [| exact Hb].
    rewrite (decide_complete [] (csubst rho a) Ha) in E. discriminate.
Qed.

(** * Decisions along stages *)

Lemma decide_dsubst sigma c : decide [] c = true -> decide [] (csubst sigma c) = true.
Proof.
  intros H; apply decide_complete.
  exact (entails_subst _ _ (decide_sound _ _ H) sigma).
Qed.

Lemma decide_dcomp a tau delta :
  decide [] (csubst delta a) = true -> decide [] (csubst (dcomp tau delta) a) = true.
Proof.
  intros H; apply decide_complete.
  change (csubst (dcomp tau delta) a) with (csubst (fun n => dsubst tau (delta n)) a).
  rewrite <- csubst_comp; exact (entails_subst [] _ (decide_sound _ _ H) tau).
Qed.

Lemma decide_assoc a sigma tau delta :
  decide [] (csubst (dcomp sigma (dcomp tau delta)) a) = decide [] (csubst (dcomp (dcomp sigma tau) delta) a).
Proof. f_equal; apply csubst_seq, seq_sym, dcomp_assoc. Qed.

Lemma decide_comp_on a tau s delta : decide [] (csubst (dcomp tau (dcomp s delta)) a) = true ->
  decide [] (csubst (dcomp (dcomp tau s) delta) a) = true.
Proof. rewrite decide_assoc; exact (fun H => H). Qed.

Lemma decide_sim a tau delta delta' :
  seq (dcomp delta tau) delta' -> decide [] (csubst delta (csubst tau a)) = decide [] (csubst delta' a).
Proof. intros S; rewrite csubst_comp; f_equal; apply csubst_seq, S. Qed.

Lemma dec_shift a a' delta delta' :
  (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                 = decide [] (csubst (dcomp sigma delta') a')) ->
  forall sigma s, decide [] (csubst (dcomp s (dcomp sigma delta)) a)
                  = decide [] (csubst (dcomp s (dcomp sigma delta')) a').
Proof.
  intros D sigma s.
  rewrite <- (csubst_seq _ _ a (dcomp_assoc s sigma delta)),
    <- (csubst_seq _ _ a' (dcomp_assoc s sigma delta')).
  apply D.
Qed.

Lemma decide_entails_iff phi a a' delta : sat delta phi ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  decide [] (csubst delta a) = decide [] (csubst delta a').
Proof.
  intros Hs H H'.
  destruct (decide [] (csubst delta a)) eqn:E, (decide [] (csubst delta a')) eqn:E';
    try reflexivity; exfalso.
  - rewrite (decide_complete _ _ (sat_entails _ _ _ (sat_cons _ _ _ Hs (decide_sound _ _ E)) H))
      in E'; discriminate.
  - rewrite (decide_complete _ _ (sat_entails _ _ _ (sat_cons _ _ _ Hs (decide_sound _ _ E')) H'))
      in E; discriminate.
Qed.

Lemma entails_nil_sat k e : entails [] (csubst k e) -> Semantics.sat k e.
Proof. intros He; apply decide_csubst, decide_complete, He. Qed.

Lemma sat_later_iff sigma s delta a :
  Semantics.sat (dcomp sigma (dcomp s delta)) a <-> Semantics.sat (dcomp (dcomp sigma s) delta) a.
Proof. apply Semantics.sat_ext; intros n; symmetry; apply dcomp_assoc. Qed.

(** * Decisions of a cofibration under a dimension binder *)

Lemma decide_call_at c delta sigma x : decide [] (csubst delta (call c)) = true ->
  decide [] (csubst (dscons x (dcomp sigma delta)) c) = true.
Proof.
  intros H; apply (decide_dcomp _ sigma) in H; apply decide_sound in H; cbn [csubst] in H.
  apply (E_all_elim _ _ x) in H; apply decide_complete; unfold csubst1 in H.
  rewrite csubst_comp in H; erewrite csubst_ext; [exact H |].
  intros [| n]; [reflexivity |]; cbn; now rewrite dsubst_comp, dsubst_id.
Qed.

Lemma decide_call_generic c delta :
  decide [] (csubst delta (call c)) = decide [] (csubst (dscons (dvar 0) (dcomp dshift delta)) c).
Proof.
  destruct (decide [] (csubst delta (call c))) eqn:H.
  - symmetry; exact (decide_call_at _ _ dshift (dvar 0) H).
  - destruct (decide [] (csubst (dscons (dvar 0) (dcomp dshift delta)) c)) eqn:Hd; [| reflexivity].
    rewrite <- H; apply decide_complete; cbn [csubst].
    apply E_all_intro; exact (decide_sound _ _ Hd).
Qed.

Lemma decide_call_point c delta x : decide [] (csubst delta (call c)) = true ->
  decide [] (csubst (dscons x delta) c) = true.
Proof.
  intros H; pose proof (decide_call_at _ _ dvar x H) as H'.
  rewrite <- H'; f_equal; apply csubst_ext.
  intros [| n]; [reflexivity |]; cbn; unfold dcomp; now rewrite dsubst_id.
Qed.

Lemma decide_call_entails phi a delta :
  (forall sigma x, sat (dscons x (dcomp sigma delta)) phi) -> entails phi a ->
  decide [] (csubst delta (call a)) = true.
Proof.
  intros Hs Ha; rewrite decide_call_generic; apply decide_complete.
  exact (sat_entails _ _ _ (Hs dshift (dvar 0)) Ha).
Qed.

(** At the instances along a line that satisfy hypotheses entailing
    [a ∨ b], [a] holds along the whole line or [b] does. *)
Lemma line_split phi a b delta : entails phi (cor a b) ->
  (forall sigma x, sat (dscons x (dcomp sigma delta)) phi) ->
  (forall sigma x, sat (dscons x (dcomp sigma delta)) (a :: phi)) \/
  (forall sigma x, sat (dscons x (dcomp sigma delta)) (b :: phi)).
Proof.
  intros Hab Hs.
  assert (L : forall c, entails [] (csubst (dscons (dvar 0) (dcomp dshift delta)) c) ->
    forall sigma x, sat (dscons x (dcomp sigma delta)) (c :: phi)).
  { intros c Hc sigma x; apply sat_cons; [exact (Hs sigma x) |].
    apply decide_sound, decide_call_at; rewrite decide_call_generic; exact (decide_complete _ _ Hc). }
  destruct (entails_nil_or _ _ (sat_entails _ _ _ (Hs dshift (dvar 0)) Hab)) as [Ha | Hb];
    [left | right]; apply L; assumption.
Qed.
