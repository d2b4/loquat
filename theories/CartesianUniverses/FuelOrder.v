(** An order on C4's readings in which the out-of-fuel reading
    [RBot] is least, and the monotonicity in it of renaming, of the
    lift of a code and of C1b's stuck composition at [bool], with a
    code [RCode] ordered as a closure and the circle's stuck
    composition [RHcom] by its tube and base.

    Source: Written here, following C3's FuelOrder.v (CartesianCircle),
    and through it C2's and C1c's, after Abel, Normalization by
    Evaluation: Dependent Types and Impredicativity, habilitation
    thesis, LMU München, §3.2 (p. 21), whose partial evaluation,
    defined by its graph, the fuel of Evaluation.v approximates; a
    reading is below another when it is the same but for some [RBot].
    Environments, closures, stages, and the tube and base of [RHcom],
    are compared pointwise, since readings hold Coq functions and no
    function extensionality is assumed. C3's departures stay. Departure
    for the universes: reflection and the projections are C4's by fuel
    (Evaluation.v), so their monotonicity, C3's here, joins Fuel.v's.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.Domain, CartesianInterval.Faces,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.CartesianUniverses Require Export Domain.
Import ListNotations.

(** * The order *)

(** [rle a b]: [b] is [a] with some of its [RBot] readings defined,
    and stages compared pointwise. *)
Fixpoint rle (a b : rd) {struct a} : Prop :=
  match a with
  | RBot => True
  | RNf t => b = RNf t
  | RNe A rho delta e =>
      match b with
      | RNe A' rho' delta' e' =>
          A = A' /\ (forall i, delta i = delta' i) /\ e = e' /\ forall k sigma, rle (rho k sigma) (rho' k sigma)
      | _ => False
      end
  | RLam t rho delta =>
      match b with
      | RLam t' rho' delta' =>
          t = t' /\ (forall i, delta i = delta' i) /\ forall k sigma, rle (rho k sigma) (rho' k sigma)
      | _ => False
      end
  | RPair a1 a2 => match b with RPair b1 b2 => rle a1 b1 /\ rle a2 b2 | _ => False end
  | RPath f => match b with RPath g => forall r, rle (f r) (g r) | _ => False end
  | RGlue a1 => match b with RGlue b1 => rle a1 b1 | _ => False end
  | RHcom r r' a t u =>
      match b with
      | RHcom r2 r2' a2 t2 u2 =>
          r = r2 /\ r' = r2' /\ a = a2 /\ (forall sigma, rle (t sigma) (t2 sigma)) /\
          forall sigma, rle (u sigma) (u2 sigma)
      | _ => False
      end
  | RCode A rho delta =>
      match b with
      | RCode A' rho' delta' =>
          A = A' /\ (forall i, delta i = delta' i) /\ forall k sigma, rle (rho k sigma) (rho' k sigma)
      | _ => False
      end
  end.

Definition vle (v v' : val) : Prop := forall sigma, rle (v sigma) (v' sigma).
Definition env_le (rho rho' : nat -> val) : Prop := forall k, vle (rho k) (rho' k).

Lemma rle_refl a : rle a a.
Proof. induction a; simpl; auto. Qed.

Lemma vle_refl v : vle v v.
Proof. intros sigma; apply rle_refl. Qed.

Lemma env_le_refl rho : env_le rho rho.
Proof. intros k; apply vle_refl. Qed.

Lemma vle_shift tau v v' : vle v v' -> vle (vshift tau v) (vshift tau v').
Proof. intros H sigma; apply H. Qed.

Lemma vle_vtube t t' : vle t t' -> vle (vtube t) (vtube t').
Proof. intros H s; cbn; intros s'; apply H. Qed.

Lemma env_le_venv tau rho rho' : env_le rho rho' -> env_le (venv tau rho) (venv tau rho').
Proof. intros H k sigma; apply H. Qed.

Lemma env_le_econs v v' rho rho' :
  vle v v' -> env_le rho rho' -> env_le (econs v rho) (econs v' rho').
Proof. intros Hv H [|k]; simpl; auto. Qed.

(** A neutral, or a closure, read alike under environments and stages
    below each other. *)
Lemma rle_ne A rho rho' delta delta' e :
  env_le rho rho' -> seq delta delta' -> rle (RNe A rho delta e) (RNe A rho' delta' e).
Proof. intros H Hd; simpl; repeat split; [exact Hd | apply H]. Qed.

Lemma rle_ren xi a b : rle a b -> rle (rd_ren xi a) (rd_ren xi b).
Proof.
  revert b;
    induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH
                   | r r' a t IHt u IHu | A rho IH delta |];
    intros b' Hle; simpl in *.
  - subst; reflexivity.
  - destruct b'; try contradiction; destruct Hle as (-> & Hd & -> & Hle); simpl; auto.
  - destruct b'; try contradiction; destruct Hle as (-> & Hd & Hle); simpl; auto.
  - destruct b'; try contradiction; destruct Hle; simpl; auto.
  - destruct b'; try contradiction; simpl; auto.
  - destruct b'; try contradiction; simpl; auto.
  - destruct b'; try contradiction; destruct Hle as (-> & -> & -> & Ht & Hu); simpl.
    repeat split; intros sigma; [apply IHt, Ht | apply IHu, Hu].
  - destruct b'; try contradiction; destruct Hle as (-> & Hd & Hle); simpl; auto.
  - exact I.
Qed.

Lemma env_le_renv xi rho rho' : env_le rho rho' -> env_le (renv xi rho) (renv xi rho').
Proof. intros H k sigma; apply rle_ren, H. Qed.

(** * Codes *)

Lemma rle_lift a b : rle a b -> rle (rlift a) (rlift b).
Proof.
  destruct a; simpl; intros H; try (subst; simpl; reflexivity); auto;
    destruct b; try contradiction; simpl; auto.
  destruct H as (-> & H); split; [reflexivity | exact H].
Qed.

Lemma vle_code A rho rho' delta delta' :
  env_le rho rho' -> seq delta delta' -> vle (vcode A rho delta) (vcode A rho' delta').
Proof.
  intros H Hd sigma; simpl; repeat split;
    [exact (dcomp_seq _ _ _ _ (seq_refl _) Hd) | apply env_le_venv, H].
Qed.

(** * Normal forms *)

Lemma rnfo_le a b x : rle a b -> rnfo a = Some x -> rnfo b = Some x.
Proof.
  destruct a; simpl; intros H E; try discriminate.
  - subst; exact E.
  - destruct b; try contradiction; exact E.
  - destruct b; try contradiction; exact E.
  - destruct b; try contradiction; exact E.
  - destruct b; try contradiction; exact E.
  - destruct b; try contradiction; exact E.
  - destruct b; try contradiction; exact E.
  - destruct b; try contradiction; exact E.
Qed.

(** * Composition at [bool] *)

Lemma rsys_le F f f' T :
  (forall e x, f e = Some x -> f' e = Some x) -> rsys F f = Some T -> rsys F f' = Some T.
Proof.
  intros H; revert T; induction F as [|e F IH]; intros T E; simpl in *; [exact E |].
  destruct (f e) eqn:E1; [| discriminate]; destruct (rsys F f) eqn:E2; [| discriminate].
  rewrite (H _ _ E1), (IH _ eq_refl); exact E.
Qed.

Lemma rsys_some F f T : rsys F f = Some T -> forall e, In e F -> f e <> None.
Proof.
  revert T; induction F as [|e F IH]; intros T E e' Hin; simpl in *; [contradiction |].
  destruct (f e) eqn:E1; [| discriminate]; destruct (rsys F f) eqn:E2; [| discriminate].
  destruct Hin as [<- | Hin]; [congruence | exact (IH _ eq_refl _ Hin)].
Qed.

Lemma rle_stuck r r' a t t' b b' :
  vle t t' -> rle b b' -> rle (rstuck r r' a t b) (rstuck r r' a t' b').
Proof.
  intros Ht Hb; unfold rstuck.
  destruct (rnfo b) as [bn |] eqn:Eb; [| exact I].
  destruct (rsys _ _) as [T |] eqn:ET; [| exact I].
  assert (Hf : forall e x, rnfo (t (dup (face_mgu e))) = Some x ->
                 rnfo (t' (dup (face_mgu e))) = Some x)
    by (intros e x; apply rnfo_le, Ht).
  rewrite (rnfo_le _ _ _ Hb Eb), (rsys_le _ _ _ _ Hf ET).
  erewrite forallb_in_ext; [apply rle_refl |].
  intros e Hin; pose proof (rsys_some _ _ _ ET e Hin) as Hn.
  destruct (rnfo (t (dup (face_mgu e)))) eqn:E; [| contradiction].
  now rewrite (Hf _ _ E).
Qed.
