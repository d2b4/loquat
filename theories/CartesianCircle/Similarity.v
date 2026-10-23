(** Similarity of C3's readings: readings equal but for the terms of
    their closures and the types of their reflected neutrals, which may
    differ by a renaming of term variables and a substitution of
    dimensions that the environments and stages of the closures undo,
    and whose stuck compositions in the circle hold similar tubes and
    bases; its reflexivity, and its preservation by renaming of
    readings, reflection, the projections, [unglue] off the cofibration,
    C1b's stuck composition at [bool] and the tube read as a path.

    Source: Written here, following C2's Similarity.v (CartesianGlue),
    with [RHcom], whose tube and base are values, so similar at every
    stage, and through it C1c's Similarity.v (CartesianPiSigma) and
    C1b's EvalSubst.v (CartesianPaths), whose evaluation under renaming
    and substitution of dimensions holds up to C1b's pointwise equality
    of readings. C3's closures, as C2's and C1c's, hold
    terms, so the closure of a renamed [lam] is not the closure of the
    [lam] under the renamed environment. Abel, Normalization by
    Evaluation: Dependent Types and Impredicativity, habilitation thesis,
    LMU München, §3.5 (p. 26, footnote 8), notes that such closures are
    extensionally equal and that substitution as an operation could be
    justified, but switches to explicit substitutions; similarity is a
    step of that justification, for renamings and substitutions of
    dimensions. Like the order of FuelOrder.v, it relates [RBot] only
    to itself, so that readback of similar values is equal. C3's
    reflection recurs on the type, so its similarity is by induction on
    the type.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.FuelOrder, CartesianCircle.SyntaxLaws,
    CartesianCircle.ContextLaws, CartesianCircle.RenLaws,
    CartesianInterval.Faces, CartesianInterval.Decision,
    LibRen.Renamings, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.LibRen Require Import Renamings.
From Loquat.CartesianCircle Require Export FuelOrder.
From Loquat.CartesianCircle Require Import SyntaxLaws ContextLaws RenLaws.

(** * The relation *)

(** [rsim a b]: [a] is [b] but that a closure [RLam t ρ δ] of [a] may
    hold [t] renamed by [up_ren ξ] and substituted by [τ], where [b]'s
    closure holds [t] under the environment [ρ ∘ ξ] and the stage
    [δ ∘ τ]; and so for the type of a reflected neutral, by [ξ]. A
    stuck composition in the circle is similar to one with the same
    dimensions and cofibration, tube and base similar at every stage. *)
Fixpoint rsim (a b : rd) {struct a} : Prop :=
  match a with
  | RBot => b = RBot
  | RNf t => b = RNf t
  | RNe A rho delta e =>
      match b with
      | RNe A' rho' delta' e' =>
          e = e' /\ exists xi tau, A = ty_ren xi (ty_dsubst tau A') /\
            seq (dcomp delta tau) delta' /\
            forall k sigma, rsim (rho (xi k) sigma) (rho' k sigma)
      | _ => False
      end
  | RLam t rho delta =>
      match b with
      | RLam t' rho' delta' =>
          exists xi tau, t = tm_ren (up_ren xi) (tm_dsubst tau t') /\
            seq (dcomp delta tau) delta' /\
            forall k sigma, rsim (rho (xi k) sigma) (rho' k sigma)
      | _ => False
      end
  | RPair a1 a2 => match b with RPair b1 b2 => rsim a1 b1 /\ rsim a2 b2 | _ => False end
  | RPath f => match b with RPath g => forall r, rsim (f r) (g r) | _ => False end
  | RGlue a1 => match b with RGlue b1 => rsim a1 b1 | _ => False end
  | RHcom r r' c t u =>
      match b with
      | RHcom r2 r2' c2 t2 u2 =>
          r = r2 /\ r' = r2' /\ c = c2 /\ (forall sigma, rsim (t sigma) (t2 sigma)) /\
            forall sigma, rsim (u sigma) (u2 sigma)
      | _ => False
      end
  end.

Definition vsim (v v' : val) : Prop := forall sigma, rsim (v sigma) (v' sigma).

(** [env_sim xi rho rho']: the environment [rho] read through [xi]. *)
Definition env_sim (xi : nat -> nat) (rho rho' : nat -> val) : Prop :=
  forall k, vsim (rho (xi k)) (rho' k).

(** * Reflexivity *)

Lemma rsim_refl a : rsim a a.
Proof.
  induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' c t IHt u IHu |]; simpl; auto.
  - split; [reflexivity |]; exists (fun n => n), dvar; split; [| split].
    + now rewrite ty_dsubst_id, ty_ren_id.
    + intros i; reflexivity.
    + exact IH.
  - exists (fun n => n), dvar; split; [| split].
    + rewrite tm_dsubst_id, (tm_ren_ext t (up_ren (fun n => n)) (fun n => n)), tm_ren_id;
        [reflexivity | intros [|n]; reflexivity].
    + intros i; reflexivity.
    + exact IH.
Qed.

Lemma vsim_refl v : vsim v v.
Proof. intros sigma; apply rsim_refl. Qed.

Lemma env_sim_refl rho : env_sim (fun n => n) rho rho.
Proof. intros k; apply vsim_refl. Qed.

(** * Environments *)

Lemma env_sim_venv xi tau rho rho' :
  env_sim xi rho rho' -> env_sim xi (venv tau rho) (venv tau rho').
Proof. intros H k sigma; apply H. Qed.

Lemma env_sim_econs xi v v' rho rho' :
  vsim v v' -> env_sim xi rho rho' -> env_sim (up_ren xi) (econs v rho) (econs v' rho').
Proof. intros Hv H [| k]; simpl; [exact Hv | apply H]. Qed.

Lemma rsim_ren zeta a b : rsim a b -> rsim (rd_ren zeta a) (rd_ren zeta b).
Proof.
  revert b; induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' c t IHt u IHu |];
    intros b' H; simpl in *.
  - subst; reflexivity.
  - destruct b' as [| A' rho' delta' e' | | | | | |]; try contradiction; simpl.
    destruct H as (-> & xi & tau & HA & Hd & Hr); split; [reflexivity |].
    exists xi, tau; split; [| split]; [exact HA | exact Hd |].
    intros k sigma; apply IH, Hr.
  - destruct b' as [| | t' rho' delta' | | | | |]; try contradiction; simpl.
    destruct H as (xi & tau & Ht & Hd & Hr); exists xi, tau; split; [| split];
      [exact Ht | exact Hd |].
    intros k sigma; apply IH, Hr.
  - destruct b'; try contradiction; destruct H; split; auto.
  - destruct b'; try contradiction; intros s; apply IH, H.
  - destruct b'; try contradiction; apply IH, H.
  - destruct b'; try contradiction; destruct H as (-> & -> & -> & Ht & Hu).
    repeat split; intros s; [apply IHt, Ht | apply IHu, Hu].
  - subst; reflexivity.
Qed.

Lemma env_sim_renv xi zeta rho rho' :
  env_sim xi rho rho' -> env_sim xi (renv zeta rho) (renv zeta rho').
Proof. intros H k sigma; apply rsim_ren, H. Qed.

(** * Reflection and projections *)

Lemma rsim_reflect xi tau A rho rho' delta delta' e :
  env_sim xi rho rho' -> seq (dcomp delta tau) delta' ->
  rsim (rreflect (ty_ren xi (ty_dsubst tau A)) rho delta e) (rreflect A rho' delta' e).
Proof.
  intros Hr Hd; induction A; simpl; try reflexivity;
    try (split; [reflexivity |]; exists xi, tau; split; [reflexivity | split; [exact Hd | apply Hr]]).
  rewrite (csubst_sim _ _ _ c Hd); destruct (decide _ _); [exact IHA1 |].
  split; [reflexivity |]; exists xi, tau; split; [reflexivity | split; [exact Hd | apply Hr]].
Qed.

Lemma vsim_reflect xi tau A rho rho' delta delta' e :
  env_sim xi rho rho' -> seq (dcomp delta tau) delta' ->
  vsim (vreflect (ty_ren xi (ty_dsubst tau A)) rho delta e) (vreflect A rho' delta' e).
Proof.
  intros Hr Hd sigma; apply rsim_reflect; [apply env_sim_venv, Hr | apply seq_sim_comp, Hd].
Qed.

(** A reflected neutral's type, with the renaming and the substitution
    of the similarity. *)
Lemma rsim_ne_inv A rho delta e b :
  rsim (RNe A rho delta e) b ->
  exists A' rho' delta' xi tau, b = RNe A' rho' delta' e /\
    A = ty_ren xi (ty_dsubst tau A') /\ env_sim xi rho rho' /\ seq (dcomp delta tau) delta'.
Proof.
  destruct b as [| A' rho' delta' e' | | | | | |]; simpl; try contradiction.
  intros (-> & xi & tau & HA & Hd & Hr); exists A', rho', delta', xi, tau; auto.
Qed.

Lemma rsim_fst a b : rsim a b -> rsim (vfst a) (vfst b).
Proof.
  intros H; destruct a as [t | A rho delta e | t rho delta | a1 a2 | f | c | r r' c t u |]; simpl in H.
  - subst; apply rsim_refl.
  - destruct (rsim_ne_inv _ _ _ _ _ H) as (A' & rho' & delta' & xi & tau & -> & -> & Hr & Hd).
    destruct A'; simpl; try reflexivity; apply rsim_reflect; assumption.
  - destruct b; try contradiction; reflexivity.
  - destruct b; try contradiction; apply H.
  - destruct b; try contradiction; reflexivity.
  - destruct b; try contradiction; reflexivity.
  - destruct b; try contradiction; reflexivity.
  - subst; reflexivity.
Qed.

Lemma rsim_snd a b x y : rsim a b -> vsim x y -> rsim (vsnd a x) (vsnd b y).
Proof.
  intros H Hx; destruct a as [t | A rho delta e | t rho delta | a1 a2 | f | c | r r' c t u |]; simpl in H.
  - subst; apply rsim_refl.
  - destruct (rsim_ne_inv _ _ _ _ _ H) as (A' & rho' & delta' & xi & tau & -> & -> & Hr & Hd).
    destruct A'; simpl; try reflexivity.
    apply rsim_reflect; [apply env_sim_econs |]; assumption.
  - destruct b; try contradiction; reflexivity.
  - destruct b; try contradiction; apply H.
  - destruct b; try contradiction; reflexivity.
  - destruct b; try contradiction; reflexivity.
  - destruct b; try contradiction; reflexivity.
  - subst; reflexivity.
Qed.

Lemma rsim_unglue a b : rsim a b -> rsim (vunglue a) (vunglue b).
Proof.
  intros H; destruct a as [t | A rho delta e | t rho delta | a1 a2 | f | c | r r' c t u |]; simpl in H.
  - subst; apply rsim_refl.
  - destruct (rsim_ne_inv _ _ _ _ _ H) as (A' & rho' & delta' & xi & tau & -> & -> & Hr & Hd).
    destruct A'; simpl; try reflexivity.
    rewrite (csubst_sim _ _ _ c Hd); apply rsim_reflect; assumption.
  - destruct b; try contradiction; reflexivity.
  - destruct b; try contradiction; reflexivity.
  - destruct b; try contradiction; reflexivity.
  - destruct b; try contradiction; apply H.
  - destruct b; try contradiction; reflexivity.
  - subst; reflexivity.
Qed.

(** * Normal forms and composition at [bool] *)

Lemma rnfo_sim a b : rsim a b -> rnfo a = rnfo b.
Proof.
  intros H; destruct a; simpl in H; try (subst; reflexivity);
    destruct b; try contradiction; reflexivity.
Qed.

Lemma rsim_stuck r r' a t t' b b' :
  vsim t t' -> rsim b b' -> rsim (rstuck r r' a t b) (rstuck r r' a t' b').
Proof.
  intros Ht Hb.
  replace (rstuck r r' a t b) with (rstuck r r' a t' b'); [apply rsim_refl |].
  apply rstuck_ext; [symmetry; apply rnfo_sim, Hb | intros e _; symmetry; apply rnfo_sim, Ht].
Qed.

(** * The tube *)

Lemma vsim_tube t t' : vsim t t' -> vsim (vtube t) (vtube t').
Proof. intros H sigma s; apply H. Qed.
