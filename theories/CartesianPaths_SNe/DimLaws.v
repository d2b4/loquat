(** The size of a type of C1b-SNe, which the computability predicates
    recur on, and the laws of substitution of dimensions in types,
    terms and contexts that they use.

    Source: Written here, following CartesianPaths.Computability (C1b),
    whose size and laws these restate for the fragment's contexts,
    which have no cofibrations.

    System: CartesianPaths_SNe. Layer: semantic metatheory.
    Dependencies: CartesianPaths_SNe.Inversion, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Wf_nat.
From Loquat.CartesianPaths_SNe Require Export Inversion.
Import ListNotations.

(** A context after a substitution of dimensions. *)
Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** * The size of a type *)

(** The number of path types nested in a type, plus one. *)
Fixpoint ty_size (A : ty) : nat :=
  match A with
  | TBool => 1
  | TPath A _ _ => S (ty_size A)
  end.

Lemma ty_size_dsubst sigma A : ty_size (ty_dsubst sigma A) = ty_size A.
Proof. revert sigma; induction A; intros sigma; simpl; auto. Qed.

Lemma ty_size_ren xi A : ty_size (ty_ren xi A) = ty_size A.
Proof. induction A; simpl; auto. Qed.

Lemma size_ind (P : ty -> Prop) :
  (forall A, (forall B, ty_size B < ty_size A -> P B) -> P A) ->
  forall A, P A.
Proof. intros H; apply (induction_ltof1 _ ty_size P); intros A IH; apply H, IH. Qed.

(** * Laws of substitution of dimensions *)

Lemma dup_dscons rho rho' r n :
  dsubst (dscons r rho') (dup rho n) = dscons r (fun m => dsubst rho' (rho m)) n.
Proof.
  destruct n as [|n]; simpl; [reflexivity |].
  rewrite dsubst_comp; apply dsubst_ext; reflexivity.
Qed.

Lemma ty_dsubst_dup_dscons rho rho' r B :
  ty_dsubst (dscons r rho') (ty_dsubst (dup rho) B)
  = ty_dsubst (dscons r (fun m => dsubst rho' (rho m))) B.
Proof. rewrite ty_dsubst_comp; apply ty_dsubst_ext, dup_dscons. Qed.

Lemma tm_dsubst_dup_dscons rho rho' r t :
  tm_dsubst (dscons r rho') (tm_dsubst (dup rho) t)
  = tm_dsubst (dscons r (fun m => dsubst rho' (rho m))) t.
Proof. rewrite tm_dsubst_comp; apply tm_dsubst_ext, dup_dscons. Qed.

Lemma ty_dsubst1_dup r rho B :
  ty_dsubst1 r (ty_dsubst (dup rho) B) = ty_dsubst (dscons r rho) B.
Proof.
  unfold ty_dsubst1; rewrite ty_dsubst_dup_dscons.
  apply ty_dsubst_ext; intros [|n]; simpl; [reflexivity | apply dsubst_id].
Qed.

Lemma tm_dsubst1_dup r rho t :
  tm_dsubst1 r (tm_dsubst (dup rho) t) = tm_dsubst (dscons r rho) t.
Proof.
  unfold tm_dsubst1; rewrite tm_dsubst_dup_dscons.
  apply tm_dsubst_ext; intros [|n]; simpl; [reflexivity | apply dsubst_id].
Qed.

(** A substitution after another, on a line: the line's variable goes
    to the image of its dimension term. *)
Lemma ty_dsubst_dscons_comp delta r rho B :
  ty_dsubst delta (ty_dsubst (dscons r rho) B)
  = ty_dsubst (dscons (dsubst delta r) (fun m => dsubst delta (rho m))) B.
Proof.
  rewrite ty_dsubst_comp; apply ty_dsubst_ext; intros [|n]; reflexivity.
Qed.

Lemma ty_dsubst_dscons_shift B : ty_dsubst (dscons (dvar 0) dshift) B = B.
Proof.
  rewrite <- (ty_dsubst_id B) at 2; apply ty_dsubst_ext; intros [|n]; reflexivity.
Qed.

Lemma ty_dsubst_dscons_dshift r rho A :
  ty_dsubst (dscons r rho) (ty_dshift A) = ty_dsubst rho A.
Proof. unfold ty_dshift; rewrite ty_dsubst_comp; now apply ty_dsubst_ext. Qed.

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
