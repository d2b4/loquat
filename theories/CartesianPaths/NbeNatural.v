(** Naturality of the values of C1b's model (NbeModel.v): read at a
    later stage, a canonical boolean is still itself, and a path's
    value at [r] refines to its value at [r]'s instance; the rules of
    C1b's judgments that keep it, but [if] and composition; and the
    rule of the model for the dependent [if], whose motive is read at
    the scrutinee's value and so needs that value natural.

    Source: Written here, extending NbeModel.v and NbeRules.v; no
    source. A value of the model is a function of stages that need not
    commute with dimension substitution, as an element of a cubical set
    does; [natural] asks for as much of that as the rule for [if] uses.
    C1b-SNe's model (CartesianPaths_SNe's ModelRules.v) needs no such
    condition, since its [if] is not dependent.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.NbeRules, CartesianPaths.EvalTmSubst,
    CartesianPaths.Fundamental, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianPaths Require Export NbeRules.
From Loquat.CartesianPaths Require Import EvalTmSubst Fundamental.
Import ListNotations.

(** * Refinement of readings *)

(** [rnat s τ a b]: [b], read at a stage after [τ], refines [a]. *)
Fixpoint rnat (s : shape) (tau : stage) (a b : rd) : Prop :=
  match s with
  | SBool => forall c, (c = ttrue \/ c = tfalse) -> a = RNf c -> b = RNf c
  | SPath s =>
      match a, b with
      | RPath f, RPath g => forall r, rnat s tau (f r) (g (dsubst tau r))
      | _, _ => True
      end
  end.

Lemma rnat_req s tau a a' b b' :
  rnat s tau a b -> req a a' -> req b b' -> rnat s tau a' b'.
Proof.
  revert tau a a' b b'; induction s as [| s IH]; intros tau a a' b b'.
  - intros H Ha Hb c Hc ->. destruct a as [t | f]; simpl in Ha; [| contradiction].
    subst t; rewrite (H c Hc eq_refl) in Hb.
    destruct b' as [t | g]; simpl in Hb; [now subst | contradiction].
  - destruct a as [t | f], a' as [t' | f'], b as [u | g], b' as [u' | g'];
      simpl; try tauto.
    intros H Hf Hg r. eapply IH; [apply H | apply Hf | apply Hg].
Qed.

(** * Natural values *)

(** [natural φ δ s v]: at every stage over [δ] that satisfies [φ], [v]
    refines to its readings at later stages. *)
Definition natural (phi : list cof) (delta : stage) (s : shape) (v : val)
  : Prop :=
  forall sigma tau, sat (dcomp sigma delta) phi ->
    rnat s tau (v sigma) (v (dcomp tau sigma)).

Definition nbe_natural (phi : list cof) (Gamma : list ty) (rho : nat -> val)
  (delta : stage) : Prop :=
  forall n A, in_ctx Gamma n A -> natural phi delta (shape_of A) (rho n).

Lemma sat_refine phi delta sigma tau :
  sat (dcomp sigma delta) phi -> sat (dcomp (dcomp tau sigma) delta) phi.
Proof.
  intros H; eapply sat_seq; [apply seq_sym, dcomp_assoc |].
  exact (sat_comp _ _ _ H).
Qed.

Lemma natural_vrel phi delta s v w :
  natural phi delta s v -> vrel v w -> natural phi delta s w.
Proof.
  intros H Hv sigma tau Hs.
  eapply rnat_req; [apply H, Hs | apply Hv, seq_refl | apply Hv, seq_refl].
Qed.

Lemma natural_req phi delta s v w :
  natural phi delta s v ->
  (forall sigma, sat (dcomp sigma delta) phi -> req (v sigma) (w sigma)) ->
  natural phi delta s w.
Proof.
  intros H Hvw sigma tau Hs.
  eapply rnat_req; [apply H, Hs | apply Hvw, Hs | apply Hvw, sat_refine, Hs].
Qed.

(** * The rules *)

Lemma nat_const phi delta c : natural phi delta SBool (fun _ => RNf c).
Proof. intros sigma tau _ c' _ E; exact E. Qed.

Lemma nat_absurd phi delta s v : entails phi cbot -> natural phi delta s v.
Proof. intros H sigma tau Hs. exfalso. exact (sat_absurd _ _ Hs H). Qed.

Lemma nat_var phi Gamma rho delta n A :
  nbe_natural phi Gamma rho delta -> in_ctx Gamma n A ->
  natural phi delta (shape_of A) (eval (var n) rho delta).
Proof. intros H HA; exact (H n A HA). Qed.

(** An environment natural over [δ] is natural under a binder of a
    dimension, at every stage after [δ]. *)
Lemma nbe_natural_dshift phi Gamma rho delta sigma r :
  erel rho rho -> nbe_natural phi Gamma rho delta ->
  nbe_natural (cshift_ctx phi) (dshift_ctx Gamma) (venv sigma rho)
    (dscons r (dcomp sigma delta)).
Proof.
  intros He Hn n B HB k tau Hk.
  destruct (in_ctx_dshift_inv _ _ _ HB) as (A & HA & ->).
  unfold ty_dshift; rewrite shape_of_dsubst.
  assert (Hk' : sat (dcomp (dcomp k sigma) delta) phi).
  { apply (sat_unshift _ (dsubst k r)). eapply sat_seq; [| exact Hk].
    intros [| m]; [reflexivity |]. symmetry; apply dsubst_dcomp. }
  eapply rnat_req; [apply (Hn _ _ HA _ tau Hk') | apply req_refl |].
  apply He; intros m. symmetry; apply dcomp_assoc.
Qed.

Lemma nat_split phi delta s a t b u rho :
  entails phi (cor a b) ->
  natural (a :: phi) delta s (eval t rho delta) ->
  natural (b :: phi) delta s (eval u rho delta) ->
  (forall sigma, sat (dcomp sigma delta) (b :: a :: phi) ->
     req (eval t rho delta sigma) (eval u rho delta sigma)) ->
  natural phi delta s (eval (tsplit a t b u) rho delta).
Proof.
  intros Hab Ht Hu Htu sigma tau Hs.
  pose proof (sat_refine _ _ _ tau Hs) as Hs'. simpl.
  destruct (split_stage _ _ _ _ Hs Hab) as [[E Ha] | [E Hb]]; rewrite E.
  - pose proof (sat_refine _ _ _ tau Ha) as Ha'.
    rewrite (decide_complete [] _ (Ha' a (or_introl eq_refl))).
    apply Ht, Ha.
  - pose proof (sat_refine _ _ _ tau Hb) as Hb'.
    destruct (decide [] (csubst (dcomp (dcomp tau sigma) delta) a)) eqn:E';
      [| apply Hu, Hb].
    eapply rnat_req; [apply Hu, Hb | apply req_refl |].
    apply req_sym, Htu. apply sat_cons; [apply sat_cons; [exact Hs' |] |].
    + apply decide_sound, E'.
    + exact (Hb' b (or_introl eq_refl)).
Qed.

Lemma nat_papp phi delta s T t r rho :
  typed phi delta (SPath s) T (eval t rho delta) ->
  natural phi delta (SPath s) (eval t rho delta) ->
  natural phi delta s (eval (papp t r) rho delta).
Proof.
  intros Ht Hn sigma tau Hs. simpl.
  pose proof (Ht _ Hs) as H1; pose proof (Ht _ (sat_refine _ _ _ tau Hs)) as H2.
  specialize (Hn sigma tau Hs).
  destruct (eval t rho delta sigma) as [| f]; [contradiction |].
  destruct (eval t rho delta (dcomp tau sigma)) as [| g]; [contradiction |].
  simpl. rewrite dsubst_dcomp. apply Hn.
Qed.

Lemma nat_plam phi delta s t rho :
  erel rho rho ->
  (forall sigma r tau, sat (dcomp sigma delta) phi ->
     rnat s tau
       (eval t (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)
       (eval t (venv sigma rho) (dscons r (dcomp sigma delta)) tau)) ->
  natural phi delta (SPath s) (eval (plam t) rho delta).
Proof.
  intros He Hl sigma tau Hs r; simpl.
  eapply rnat_req; [apply (Hl sigma r tau Hs) | apply req_refl |].
  eapply req_trans; [apply eval_stage, erel_venv; auto using seq_refl |].
  apply eval_ext; [| | apply seq_refl].
  - intros n; apply vrel_sym, vshift_comp, He.
  - intros [| m]; [reflexivity |]. unfold dcomp; simpl.
    symmetry; apply dsubst_dcomp.
Qed.

(** * The dependent [if] *)

(** The motive read where the scrutinee is a canonical boolean [c] at
    every stage after [σ] is the motive read at [c]. *)
Lemma evalty_econs_canon C rho delta sigma b c :
  erel rho rho -> vrel b b ->
  (forall tau, b (dcomp tau sigma) = RNf c) ->
  rteq (evalty C (econs b rho) delta sigma)
    (evalty C (econs (fun _ => RNf c) rho) delta sigma).
Proof.
  intros He Hb Hc.
  eapply rteq_trans; [apply evalty_stage, erel_econs; auto |].
  apply rteq_sym; eapply rteq_trans;
    [apply evalty_stage, erel_econs; [intros ? ? _; apply req_refl | exact He] |].
  apply rteq_sym, evalty_ext; [| apply seq_refl | apply seq_refl].
  intros [| n]; [| apply vrel_shift; [apply He | apply seq_refl]].
  intros k k' _; cbn. rewrite Hc. apply req_refl.
Qed.

Lemma sem_if phi delta C u v1 v2 rho :
  erel rho rho ->
  wf phi delta (shape_of C) (evalty C (econs (eval u rho delta) rho) delta) ->
  typed phi delta SBool (fun _ => RTBool) (eval u rho delta) ->
  natural phi delta SBool (eval u rho delta) ->
  typed phi delta (shape_of (ty_subst1 ttrue C))
    (evalty (ty_subst1 ttrue C) rho delta) (eval v1 rho delta) ->
  typed phi delta (shape_of (ty_subst1 tfalse C))
    (evalty (ty_subst1 tfalse C) rho delta) (eval v2 rho delta) ->
  typed phi delta (shape_of (ty_subst1 u C)) (evalty (ty_subst1 u C) rho delta)
    (eval (tif C u v1 v2) rho delta).
Proof.
  intros He HC Hu Hn H1 H2 sigma Hs.
  unfold ty_subst1 in *; rewrite shape_of_subst in *.
  assert (Hc : forall c, (c = ttrue \/ c = tfalse) ->
    eval u rho delta sigma = RNf c ->
    rteq (evalty (ty_subst (scons c var) C) rho delta sigma)
      (evalty (ty_subst (scons u var) C) rho delta sigma)).
  { intros c Hc' E.
    eapply rteq_trans; [apply (evalty_subst1 C c rho delta He), seq_refl |].
    apply rteq_sym; eapply rteq_trans;
      [apply (evalty_subst1 C u rho delta He), seq_refl |].
    assert (Hb : vrel (eval u rho delta) (eval u rho delta))
      by (apply eval_ext; [exact He | apply seq_refl]).
    assert (Hk : forall tau, eval u rho delta (dcomp tau sigma) = RNf c)
      by (intros tau; exact (Hn sigma tau Hs c Hc' E)).
    destruct Hc' as [-> | ->];
      exact (evalty_econs_canon C rho delta sigma _ _ He Hb Hk). }
  specialize (Hu sigma Hs); simpl.
  destruct (eval u rho delta sigma) as [e | f] eqn:E; [| contradiction].
  destruct e; simpl;
    try (eapply rtyped_rteq; [apply rreflect_typed, HC, Hs |];
         apply rteq_sym, (evalty_subst1 C u rho delta He), seq_refl; fail).
  - eapply rtyped_rteq; [apply H1, Hs | apply Hc; auto].
  - eapply rtyped_rteq; [apply H2, Hs | apply Hc; auto].
Qed.
