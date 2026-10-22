(** Laws of C4's contexts that mention no judgment: contexts under a
    substitution of dimension terms, and renamings between contexts,
    with the laws of types and terms they use.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.3 (dimension substitution, p. 436) and §2.6
    (contexts and renamings, p. 441); C3's [ContextLaws.v]
    (CartesianCircle), C2's and C1c's, after C1b's [SyntaxDimLaws.v],
    the part on contexts, over C4's types.

    System: CartesianUniverses. Layer: syntax.
    Dependencies: CartesianUniverses.SubstLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export SubstLaws.
Import ListNotations.

(** A context after a substitution of dimensions. *)
Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

Lemma ty_dsubst_dscons_dshift r rho A :
  ty_dsubst (dscons r rho) (ty_dshift A) = ty_dsubst rho A.
Proof. unfold ty_dshift; rewrite ty_dsubst_comp; now apply ty_dsubst_ext. Qed.

Lemma tm_dsubst_dscons_dshift r rho t :
  tm_dsubst (dscons r rho) (tm_dsubst dshift t) = tm_dsubst rho t.
Proof. rewrite tm_dsubst_comp; now apply tm_dsubst_ext. Qed.

Lemma ty_dsubst_dup_dscons rho rho' r B :
  ty_dsubst (dscons r rho') (ty_dsubst (dup rho) B)
  = ty_dsubst (dscons r (fun m => dsubst rho' (rho m))) B.
Proof. rewrite ty_dsubst_comp; apply ty_dsubst_ext, dup_dscons. Qed.

Lemma ty_dsubst1_dup r rho B :
  ty_dsubst1 r (ty_dsubst (dup rho) B) = ty_dsubst (dscons r rho) B.
Proof.
  unfold ty_dsubst1; rewrite ty_dsubst_dup_dscons; apply ty_dsubst_ext.
  intros [|n]; cbn; [reflexivity | apply dsubst_id].
Qed.

Lemma tm_dsubst1_dup r rho t :
  tm_dsubst1 r (tm_dsubst (dup rho) t) = tm_dsubst (dscons r rho) t.
Proof.
  unfold tm_dsubst1; rewrite tm_dsubst_comp; apply tm_dsubst_ext; intros n.
  rewrite dup_dscons; destruct n as [|m]; cbn; [reflexivity | apply dsubst_id].
Qed.

(** A line of a path type under a substitution of terms, read at [r]. *)
Lemma ty_line_inst r tau delta A :
  ty_dsubst1 r (ty_subst (dlift tau) (ty_dsubst (dup delta) A))
  = ty_subst tau (ty_dsubst (dscons r delta) A).
Proof. now rewrite <- ty_subst_dsubst1, ty_dsubst1_dup. Qed.

Lemma tm_line_inst r tau delta t :
  tm_dsubst1 r (tm_subst (dlift tau) (tm_dsubst (dup delta) t))
  = tm_subst tau (tm_dsubst (dscons r delta) t).
Proof. now rewrite <- tm_subst_dsubst1, tm_dsubst1_dup. Qed.

(** A substitution after another, on a line: the line's variable goes
    to the image of its dimension term. *)
Lemma ty_dsubst_dscons_comp delta r rho B :
  ty_dsubst delta (ty_dsubst (dscons r rho) B)
  = ty_dsubst (dscons (dsubst delta r) (fun m => dsubst delta (rho m))) B.
Proof. rewrite ty_dsubst_comp; apply ty_dsubst_ext; intros [|n]; reflexivity. Qed.

Lemma ty_dsubst_dscons_shift B : ty_dsubst (dscons (dvar 0) dshift) B = B.
Proof.
  rewrite <- (ty_dsubst_id B) at 2; apply ty_dsubst_ext; intros [|n]; reflexivity.
Qed.

(** * Contexts under a substitution of dimensions *)

Lemma dctx_comp sigma tau Gamma :
  dctx tau (dctx sigma Gamma) = dctx (fun n => dsubst tau (sigma n)) Gamma.
Proof. rewrite map_map; apply map_ext; intros A; apply ty_dsubst_comp. Qed.

Lemma dctx_id Gamma : dctx dvar Gamma = Gamma.
Proof. rewrite <- (map_id Gamma) at 2; apply map_ext, ty_dsubst_id. Qed.

Lemma dctx_dscons_dshift r rho Gamma :
  dctx (dscons r rho) (dshift_ctx Gamma) = dctx rho Gamma.
Proof.
  unfold dshift_ctx; rewrite map_map; apply map_ext; intros A.
  apply ty_dsubst_dscons_dshift.
Qed.

Lemma dctx_dshift Gamma : dctx dshift Gamma = dshift_ctx Gamma.
Proof. reflexivity. Qed.

Lemma in_ctx_dsubst sigma Gamma n A :
  in_ctx Gamma n A -> in_ctx (map (ty_dsubst sigma) Gamma) n (ty_dsubst sigma A).
Proof. induction 1; simpl; rewrite ty_dsubst_ren; now constructor. Qed.

Lemma in_ctx_dshift_inv Gamma n B :
  in_ctx (dshift_ctx Gamma) n B ->
  exists A, in_ctx Gamma n A /\ B = ty_dshift A.
Proof.
  revert n B; induction Gamma as [|C Gamma IH]; intros n B H;
    inversion H; subst.
  - exists (ty_ren S C); split; [constructor | apply ty_ren_dshift].
  - destruct (IH _ _ H4) as [A' [HA ->]].
    exists (ty_ren S A'); split; [now constructor | apply ty_ren_dshift].
Qed.

Lemma dshift_ctx_dsubst sigma Gamma :
  dshift_ctx (map (ty_dsubst sigma) Gamma)
  = map (ty_dsubst (dup sigma)) (dshift_ctx Gamma).
Proof.
  unfold dshift_ctx; rewrite !map_map; apply map_ext; intros A.
  symmetry; apply ty_dsubst_up_shift.
Qed.

Lemma dshift_ctx_dsubst1 r Gamma :
  map (ty_dsubst (dscons r dvar)) (dshift_ctx Gamma) = Gamma.
Proof.
  unfold dshift_ctx; rewrite map_map.
  rewrite <- (map_id Gamma) at 2; apply map_ext, ty_dsubst1_shift.
Qed.

(** * Renamings between contexts *)

(** [ren_ok ξ Γ Δ]: [ξ] maps each variable of [Γ] to one of [Δ] of the
    renamed type. *)
Definition ren_ok (xi : nat -> nat) (Gamma Delta : list ty) : Prop :=
  forall n A, in_ctx Gamma n A -> in_ctx Delta (xi n) (ty_ren xi A).

Lemma ren_ok_in xi Gamma Delta n A :
  ren_ok xi Gamma Delta -> in_ctx Gamma n A -> in_ctx Delta (xi n) (ty_ren xi A).
Proof. intros H; apply H. Qed.

Lemma ren_ok_dshift xi Gamma Delta :
  ren_ok xi Gamma Delta -> ren_ok xi (dshift_ctx Gamma) (dshift_ctx Delta).
Proof.
  intros H n B Hn; apply in_ctx_dshift_inv in Hn; destruct Hn as [A [HA ->]].
  rewrite ty_ren_dshift; apply (in_ctx_dsubst dshift), H, HA.
Qed.

Lemma ren_ok_shift Gamma B : ren_ok S Gamma (B :: Gamma).
Proof. intros n A H; now constructor. Qed.

Lemma ty_ren_id A : ty_ren (fun n => n) A = A.
Proof. rewrite <- (ty_subst_id (ty_ren _ A)), ty_subst_ren; apply ty_subst_id. Qed.

Lemma tm_ren_id u : tm_ren (fun n => n) u = u.
Proof. rewrite <- (tm_subst_id (tm_ren _ u)), tm_subst_ren; apply tm_subst_id. Qed.

Lemma ty_ren_up_id B : ty_ren (up_ren (fun n => n)) B = B.
Proof.
  rewrite <- (ty_ren_id B) at 2; apply ty_ren_ext; intros [| n]; reflexivity.
Qed.

Lemma ty_ren_up_comp xi zeta B :
  ty_ren (up_ren zeta) (ty_ren (up_ren xi) B) = ty_ren (up_ren (fun n => zeta (xi n))) B.
Proof. rewrite ty_ren_comp; apply ty_ren_ext; intros n; apply up_ren_comp. Qed.

Lemma ren_ok_id Gamma : ren_ok (fun n => n) Gamma Gamma.
Proof. intros n A H; now rewrite ty_ren_id. Qed.

Lemma ren_ok_comp xi zeta Gamma Delta Theta :
  ren_ok xi Gamma Delta -> ren_ok zeta Delta Theta ->
  ren_ok (fun n => zeta (xi n)) Gamma Theta.
Proof. intros H H' n A HA; rewrite <- ty_ren_comp; now apply H', H. Qed.

Lemma in_ctx_dsubst_inv sigma Gamma n B :
  in_ctx (dctx sigma Gamma) n B ->
  exists A, in_ctx Gamma n A /\ B = ty_dsubst sigma A.
Proof.
  revert n B; induction Gamma as [|C Gamma IH]; intros n B H;
    inversion H; subst.
  - exists (ty_ren S C); split; [constructor | symmetry; apply ty_dsubst_ren].
  - destruct (IH _ _ H4) as [A' [HA ->]].
    exists (ty_ren S A'); split; [now constructor | symmetry; apply ty_dsubst_ren].
Qed.

Lemma ren_ok_dsubst sigma xi Gamma Delta :
  ren_ok xi Gamma Delta -> ren_ok xi (dctx sigma Gamma) (dctx sigma Delta).
Proof.
  intros H n B Hn; apply in_ctx_dsubst_inv in Hn; destruct Hn as [A [HA ->]].
  rewrite <- ty_dsubst_ren; apply in_ctx_dsubst, H, HA.
Qed.

(** A type weakened past a bound variable, then renamed under it. *)
Lemma ty_ren_up_shift xi C :
  ty_ren (up_ren xi) (ty_ren S C) = ty_ren S (ty_ren xi C).
Proof. rewrite !ty_ren_comp; now apply ty_ren_ext. Qed.
