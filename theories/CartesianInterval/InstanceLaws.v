(** Laws of decisions without hypotheses and of the instances that
    satisfy a list of cofibrations, which mention no term or type: a
    cofibration is decided true without hypotheses exactly where the
    generic point satisfies it, and its instance at [r] is decided at
    a stage as it is at the stage that reads [r]; an instance
    satisfies a list up to pointwise equality, along later stages, after a binder of a
    dimension, and without its head; a cofibration shifted past
    dimensions holds at a stage extended by them where it holds at the
    stage; no instance satisfies hypotheses
    that entail [0 = 1], one makes dimensions equal that the hypotheses
    equate and cofibrations equivalent that they make equivalent, and
    at one that satisfies hypotheses entailing [a ∨ b],
    either [a] is decided true or it is decided false and [b] holds.
    The NbE models of C1b to C4 read their splits and compositions
    through these laws.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §4, the forced substitutions [I ⊩ σ : Γ]
    at a context of dimension names [I] (p. 16), of which an instance here
    keeps the assignment of dimensions and the condition [φσ = 1] at each
    cofibration, there being no term variables to substitute, as
    Instances.v does. Moved from C1b's NbeRules.v, NbeCom.v, NbeModel.v,
    NbeSemCom.v, NbeSemPaths.v, NbeComEq.v, VcomTyping.v, NbeNatural.v and
    GluingComBool.v (CartesianPaths) and C1c's NbeSemForm.v, NbeSemPath.v,
    NbeSplit.v, NbeSemSplit.v, NbeKanPathLaws.v and NbeKanLine.v
    (CartesianPiSigma), and the NbeKanIcomW.v of C2, C3 and C4
    (CartesianGlue, CartesianCircle, CartesianUniverses), so that each law
    is stated once; StageDecisions.v continues it. The name [sat] is also
    that of satisfaction in the cube model (Semantics.v), which this file
    qualifies.

    System: CartesianInterval. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Stdlib Require Bool.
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

(** The decision at a stage of a cofibration's instance at [r] is the
    decision at the stage that reads [r]. *)
Lemma decide_csubst1 D r e :
  decide [] (csubst D (csubst1 r e)) = decide [] (csubst (dscons (dsubst D r) D) e).
Proof. apply Bool.eq_true_iff_eq; rewrite !decide_csubst; apply Semantics.sat_csubst1. Qed.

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
