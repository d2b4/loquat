(** Naturality of the readings of types in C1b's model, of reflected
    neutrals, and of the dependent [if]: read at a later stage, the
    line of a path type at [r] refines to its line at [r]'s instance,
    and its endpoints refine; a neutral reflected at a natural type
    refines to every reading well typed at the type's later reading;
    so a stuck [if] refines to what it reads later, which may be a
    branch.

    Source: Written here, extending NbeNatural.v; no source.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.NbeNatural, CartesianPaths.EvalTmSubst,
    CartesianPaths.Fundamental, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export NbeNatural.
From Loquat.CartesianPaths Require Import EvalTmSubst Fundamental.
Import ListNotations.

(** * Refinement of readings of types *)

Fixpoint tnat (s : shape) (tau : stage) (A B : rty) : Prop :=
  match s with
  | SBool => True
  | SPath s =>
      match A, B with
      | RTPath L e0 e1, RTPath L' e0' e1' =>
          (forall r, tnat s tau (L r) (L' (dsubst tau r))) /\
          rnat s tau e0 e0' /\ rnat s tau e1 e1'
      | _, _ => True
      end
  end.

Lemma tnat_rteq s tau A A' B B' :
  tnat s tau A B -> rteq A A' -> rteq B B' -> tnat s tau A' B'.
Proof.
  revert tau A A' B B'; induction s as [| s IH]; intros tau A A' B B';
    [simpl; tauto |].
  destruct A as [| L e0 e1], A' as [| L1 e01 e11],
    B as [| M f0 f1], B' as [| M1 f01 f11]; simpl; try tauto.
  intros (HL & H0 & H1) (HA & HA0 & HA1) (HB & HB0 & HB1); split; [| split].
  - intros r; eapply IH; [apply HL | apply HA | apply HB].
  - exact (rnat_req _ _ _ _ _ _ H0 HA0 HB0).
  - exact (rnat_req _ _ _ _ _ _ H1 HA1 HB1).
Qed.

Definition tnatural (phi : list cof) (delta : stage) (s : shape) (T : tval)
  : Prop :=
  forall sigma tau, sat (dcomp sigma delta) phi ->
    tnat s tau (T sigma) (T (dcomp tau sigma)).

Lemma tnatural_conv phi delta s T T' :
  tnatural phi delta s T ->
  (forall sigma, sat (dcomp sigma delta) phi -> rteq (T sigma) (T' sigma)) ->
  tnatural phi delta s T'.
Proof.
  intros H HT sigma tau Hs.
  eapply tnat_rteq; [apply H, Hs | apply HT, Hs | apply HT, sat_refine, Hs].
Qed.

(** * Reflection *)

Definition noncanon (e : tm) : Prop := e <> ttrue /\ e <> tfalse.

(** A neutral reflected at [A] refines to any reading well typed at a
    refinement [B] of [A]. *)
Lemma rreflect_nat s tau A B e b :
  noncanon e -> tnat s tau A B -> rwf s B -> rtyped s B b ->
  rnat s tau (rreflect A e) b.
Proof.
  revert tau A B e b; induction s as [| s IH];
    intros tau A B e b He HAB HB Hb.
  - intros c Hc E. destruct A; simpl in E; [| discriminate].
    injection E as ->. destruct He, Hc; contradiction.
  - destruct A as [| L e0 e1]; simpl; [trivial |].
    destruct B as [| M f0 f1]; simpl in HB; [contradiction |].
    destruct b as [t | g]; simpl in Hb; [contradiction |].
    destruct HAB as (HL & H0 & H1), HB as (HM & _ & _), Hb as (Hg0 & Hg1 & Hg).
    intros [| | j]; simpl.
    + exact (rnat_req _ _ _ _ _ _ H0 (req_refl _) (req_sym _ _ Hg0)).
    + exact (rnat_req _ _ _ _ _ _ H1 (req_refl _) (req_sym _ _ Hg1)).
    + apply (IH _ _ (M (tau j)));
        [split; discriminate | apply (HL (dvar j)) | apply HM | apply Hg].
Qed.

(** * The rules for types *)

Lemma tnat_bool phi delta T : tnatural phi delta SBool T.
Proof. intros sigma tau _; exact I. Qed.

Lemma tnat_path phi A a0 a1 rho delta :
  erel rho rho ->
  (forall sigma r tau, sat (dcomp sigma delta) phi ->
     tnat (shape_of A) tau
       (evalty A (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)
       (evalty A (venv sigma rho) (dscons r (dcomp sigma delta)) tau)) ->
  natural phi delta (shape_of A) (eval a0 rho delta) ->
  natural phi delta (shape_of A) (eval a1 rho delta) ->
  tnatural phi delta (SPath (shape_of A)) (evalty (TPath A a0 a1) rho delta).
Proof.
  intros He HL H0 H1 sigma tau Hs; simpl; split; [| split].
  - intros r. eapply tnat_rteq; [apply (HL sigma r tau Hs) | apply rteq_refl |].
    eapply rteq_trans; [apply evalty_stage, erel_venv; auto using seq_refl |].
    apply evalty_ext; [| | apply seq_refl].
    + intros n; apply vrel_sym, vshift_comp, He.
    + intros [| m]; [reflexivity |]. unfold dcomp; simpl.
      symmetry; apply dsubst_dcomp.
  - apply H0, Hs.
  - apply H1, Hs.
Qed.

(** * The dependent [if] *)

Lemma eval_if C u v1 v2 rho delta sigma :
  eval (tif C u v1 v2) rho delta sigma =
  rif (eval u rho delta sigma) (eval v1 rho delta sigma)
    (eval v2 rho delta sigma) (fun e =>
      rreflect (evalty C (econs (eval u rho delta) rho) delta sigma)
        (tif (readback_ty (shape_of C)
                (tshift sigma (evalty C (econs vvar0 (fun n => vren S (rho n))) delta)))
           e
           (readback (shape_of C) (vshift sigma (eval v1 rho delta)))
           (readback (shape_of C) (vshift sigma (eval v2 rho delta))))).
Proof. reflexivity. Qed.

Lemma nat_if phi delta C u v1 v2 rho :
  erel rho rho ->
  wf phi delta (shape_of C) (evalty C (econs (eval u rho delta) rho) delta) ->
  tnatural phi delta (shape_of C)
    (evalty C (econs (eval u rho delta) rho) delta) ->
  typed phi delta SBool (fun _ => RTBool) (eval u rho delta) ->
  natural phi delta SBool (eval u rho delta) ->
  typed phi delta (shape_of (ty_subst1 ttrue C))
    (evalty (ty_subst1 ttrue C) rho delta) (eval v1 rho delta) ->
  typed phi delta (shape_of (ty_subst1 tfalse C))
    (evalty (ty_subst1 tfalse C) rho delta) (eval v2 rho delta) ->
  natural phi delta (shape_of (ty_subst1 ttrue C)) (eval v1 rho delta) ->
  natural phi delta (shape_of (ty_subst1 tfalse C)) (eval v2 rho delta) ->
  natural phi delta (shape_of (ty_subst1 u C)) (eval (tif C u v1 v2) rho delta).
Proof.
  intros He HC HCn Hu Hn H1 H2 H1n H2n sigma tau Hs.
  pose proof (sat_refine _ _ _ tau Hs) as Hs'.
  pose proof (sem_if _ _ _ _ _ _ _ He HC Hu Hn H1 H2 _ Hs') as Hx.
  unfold ty_subst1 in *; rewrite shape_of_subst in *.
  specialize (Hu sigma Hs). rewrite !eval_if in *.
  set (T := evalty C (econs (eval u rho delta) rho) delta).
  destruct (eval u rho delta sigma) as [e | f] eqn:E; [| contradiction].
  destruct e; cbn [rif];
    try (apply (rreflect_nat _ _ _ (T (dcomp tau sigma)));
           [split; discriminate | apply HCn, Hs | apply HC, Hs' |];
         eapply rtyped_rteq; [exact Hx |];
         apply (evalty_subst1 C u rho delta He), seq_refl; fail).
  - rewrite (Hn sigma tau Hs ttrue (or_introl eq_refl) E). apply H1n, Hs.
  - rewrite (Hn sigma tau Hs tfalse (or_intror eq_refl) E). apply H2n, Hs.
Qed.
