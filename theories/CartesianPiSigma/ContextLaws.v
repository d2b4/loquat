(** Laws of C1c's contexts that mention no judgment: contexts under a
    substitution of dimension terms, and renamings between contexts.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.3 (dimension substitution, p. 436) and §2.6
    (contexts and renamings, p. 441); C1b's [SyntaxDimLaws.v], the part
    on contexts.

    System: CartesianPiSigma. Layer: syntax.
    Dependencies: CartesianPiSigma.SyntaxLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export SyntaxLaws.
Import ListNotations.

(** A context after a substitution of dimensions. *)
Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

Lemma dup_0 sigma : dup sigma 0 = dvar 0.
Proof. reflexivity. Qed.

Lemma ty_dsubst_dscons_dshift r rho A :
  ty_dsubst (dscons r rho) (ty_dshift A) = ty_dsubst rho A.
Proof. unfold ty_dshift; rewrite ty_dsubst_comp; now apply ty_dsubst_ext. Qed.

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

(** A type weakened past a bound variable, then renamed under it. *)
Lemma ty_ren_up_shift xi C :
  ty_ren (up_ren xi) (ty_ren S C) = ty_ren S (ty_ren xi C).
Proof. rewrite !ty_ren_comp; now apply ty_ren_ext. Qed.
