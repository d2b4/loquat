(** Laws of C1b's syntax that mention no judgment, shared by C1b and
    C1b-SNe: the lookup of a variable in a context, contexts under a
    substitution of dimension terms, the size of a type and its
    induction principle, the laws of substitution of dimensions that the
    computability predicates use, and renamings between contexts.

    Source: Written here, following the composition laws of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.3 (dimension
    substitution and its composition law, p. 436), and §2.6 (the
    weakening and exchange of term variables, p. 441) for the renamings
    between contexts they use, of which the paper states no law;
    gathered from C1b's Typing.v, Computability.v, DimLaws.v,
    Induction.v, DimStability.v, Renaming.v and Checker.v and C1b-SNe's
    copies of them.

    System: CartesianPaths. Layer: syntax.

    License: MIT. *)

From Stdlib Require Import List Arith Wf_nat.
From Loquat.CartesianPaths Require Export SyntaxLaws.
Import ListNotations.

(** * Contexts *)

(** [in_ctx Γ n A]: variable [n] has type [A] in [Γ], weakened past the
    entries after it. *)
Inductive in_ctx : list ty -> nat -> ty -> Prop :=
| in_here Gamma A : in_ctx (A :: Gamma) 0 (ty_ren S A)
| in_there Gamma A B n :
    in_ctx Gamma n A -> in_ctx (B :: Gamma) (S n) (ty_ren S A).

(** The type of variable [n] in [Γ], as [in_ctx] gives it, for the
    checkers of C1b and C1b-SNe. *)
Fixpoint lookup (Gamma : list ty) (n : nat) : option ty :=
  match Gamma, n with
  | A :: _, 0 => Some (ty_ren S A)
  | _ :: Gamma, S m => option_map (ty_ren S) (lookup Gamma m)
  | [], _ => None
  end.

Lemma lookup_in_ctx Gamma n A : lookup Gamma n = Some A <-> in_ctx Gamma n A.
Proof.
  revert n A; induction Gamma as [| B Gamma IH]; intros [| n] A; simpl; split; intros H;
    try discriminate; try (inversion H; fail).
  - injection H as <-; constructor.
  - inversion H; subst; reflexivity.
  - destruct (lookup Gamma n) as [C |] eqn:E; [| discriminate].
    injection H as <-; constructor; now apply IH.
  - inversion H; subst; apply IH in H4; now rewrite H4.
Qed.

(** Weaken the types of a context by one dimension variable, to go
    under a binder of a dimension. *)
Definition dshift_ctx (Gamma : list ty) : list ty := map ty_dshift Gamma.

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

Lemma tm_dsubst_dscons_dshift r rho t :
  tm_dsubst (dscons r rho) (tm_dshift t) = tm_dsubst rho t.
Proof. unfold tm_dshift; rewrite tm_dsubst_comp; now apply tm_dsubst_ext. Qed.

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

Lemma in_ctx_dsubst_inv sigma Gamma n B :
  in_ctx (dctx sigma Gamma) n B ->
  exists A, in_ctx Gamma n A /\ B = ty_dsubst sigma A.
Proof.
  revert n B; induction Gamma as [|C Gamma IH]; intros n B H;
    inversion H; subst.
  - exists (ty_ren S C); split; [apply in_here | symmetry; apply ty_dsubst_ren].
  - destruct (IH _ _ H4) as (A' & HA' & ->).
    exists (ty_ren S A'); split; [now constructor | symmetry; apply ty_dsubst_ren].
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

Lemma ren_ok_dctx xi Gamma Delta sigma :
  ren_ok xi Gamma Delta -> ren_ok xi (dctx sigma Gamma) (dctx sigma Delta).
Proof.
  intros H n B Hn; destruct (in_ctx_dsubst_inv _ _ _ _ Hn) as [A [HA ->]].
  rewrite <- ty_dsubst_ren; apply (in_ctx_dsubst sigma), H, HA.
Qed.

Lemma ren_ok_shift Gamma B : ren_ok S Gamma (B :: Gamma).
Proof. intros n A H; now constructor. Qed.

(** A type weakened past a bound variable, then renamed under it. *)
Lemma ty_ren_up_shift xi C :
  ty_ren (up_ren xi) (ty_ren S C) = ty_ren S (ty_ren xi C).
Proof. rewrite !ty_ren_comp; now apply ty_ren_ext. Qed.
