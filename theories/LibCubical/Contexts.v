(** Laws of the contexts of the cubical rows that mention no judgment,
    generic over the terms: contexts under a substitution of dimension
    terms, and renamings between contexts, with the laws of types and
    terms they use. A row's membership [in_ctx] is an argument, given
    by its constructors and its induction principle. As in
    [TermSubst.v], each lemma takes the row's operations and laws, and
    those of C1a's dimension terms, as arguments, every one of them in
    the order of the section below, so that a row takes a lemma as
    [Definition x := gen x] with a notation [gen] that supplies them;
    the lemma then has the row's own statement, which rewrites the
    row's goals.

    Source: Written here, for the shared cubical library; the laws and
    their proofs are those of C1c's to C4's [ContextLaws.v]
    (CartesianPiSigma, CartesianGlue, CartesianCircle,
    CartesianUniverses), which follow Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science 31,
    2021, published version, §2.3 (dimension substitution, p. 436) and
    §2.6 (the weakening and exchange of term variables, p. 441, whose
    renamings between contexts these laws serve; the paper states no law
    of contexts), with the row's definitions unfolded by equations given
    as arguments, and its inversions of [in_ctx] replaced by one
    induction.

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibRen Require Import Renamings.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section Contexts.

  (** C1a's dimension terms and their operations, and the row's syntax,
      operations, membership in a context, weakening of a context by a
      dimension and renamings between contexts. *)
  Variables (dim : Type) (dvar : nat -> dim)
    (dsubst : (nat -> dim) -> dim -> dim)
    (dscons : dim -> (nat -> dim) -> nat -> dim) (dshift : nat -> dim)
    (dup : (nat -> dim) -> nat -> dim)
    (ty tm : Type)
    (ty_ren : (nat -> nat) -> ty -> ty) (tm_ren : (nat -> nat) -> tm -> tm)
    (ty_subst : (nat -> tm) -> ty -> ty) (tm_subst : (nat -> tm) -> tm -> tm)
    (ty_dsubst : (nat -> dim) -> ty -> ty) (tm_dsubst : (nat -> dim) -> tm -> tm)
    (var : nat -> tm) (dlift : (nat -> tm) -> nat -> tm)
    (ty_dshift : ty -> ty)
    (ty_dsubst1 : dim -> ty -> ty) (tm_dsubst1 : dim -> tm -> tm)
    (in_ctx : list ty -> nat -> ty -> Prop)
    (dshift_ctx : list ty -> list ty)
    (ren_ok : (nat -> nat) -> list ty -> list ty -> Prop).

  (** C1a's computations, which the row proves by [eq_refl], and its
      laws. *)
  Hypotheses
    (dscons_0 : forall r rho, dscons r rho 0 = r)
    (dscons_S : forall r rho n, dscons r rho (S n) = rho n)
    (dsubst_dvar : forall sigma n, dsubst sigma (dvar n) = sigma n)
    (dshift_def : forall n, dshift n = dvar (S n))
    (dsubst_id : forall r, dsubst dvar r = r)
    (dup_dscons : forall rho rho' r n,
      dsubst (dscons r rho') (dup rho n)
      = dscons r (fun m => dsubst rho' (rho m)) n).

  (** The row's definitions, which it proves by [eq_refl], and the
      constructors and induction principle of its [in_ctx]. *)
  Hypotheses
    (ty_dshift_def : forall A, ty_dshift A = ty_dsubst dshift A)
    (ty_dsubst1_def : forall r A, ty_dsubst1 r A = ty_dsubst (dscons r dvar) A)
    (tm_dsubst1_def : forall r t, tm_dsubst1 r t = tm_dsubst (dscons r dvar) t)
    (dshift_ctx_def : forall Gamma, dshift_ctx Gamma = map ty_dshift Gamma)
    (ren_ok_def : forall xi Gamma Delta, ren_ok xi Gamma Delta =
      forall n A, in_ctx Gamma n A -> in_ctx Delta (xi n) (ty_ren xi A))
    (in_here : forall Gamma A, in_ctx (A :: Gamma) 0 (ty_ren S A))
    (in_there : forall Gamma A B n,
      in_ctx Gamma n A -> in_ctx (B :: Gamma) (S n) (ty_ren S A))
    (in_ctx_ind : forall P : list ty -> nat -> ty -> Prop,
      (forall Gamma A, P (A :: Gamma) 0 (ty_ren S A)) ->
      (forall Gamma A B n, in_ctx Gamma n A -> P Gamma n A ->
         P (B :: Gamma) (S n) (ty_ren S A)) ->
      forall Gamma n A, in_ctx Gamma n A -> P Gamma n A).

  (** The laws the row's inductions prove, and those it derives. *)
  Hypotheses
    (ty_dsubst_ext : forall A sigma tau,
      (forall n, sigma n = tau n) -> ty_dsubst sigma A = ty_dsubst tau A)
    (tm_dsubst_ext : forall t sigma tau,
      (forall n, sigma n = tau n) -> tm_dsubst sigma t = tm_dsubst tau t)
    (ty_dsubst_id : forall A, ty_dsubst dvar A = A)
    (ty_dsubst_comp : forall A sigma tau, ty_dsubst sigma (ty_dsubst tau A)
      = ty_dsubst (fun n => dsubst sigma (tau n)) A)
    (tm_dsubst_comp : forall t sigma tau, tm_dsubst sigma (tm_dsubst tau t)
      = tm_dsubst (fun n => dsubst sigma (tau n)) t)
    (ty_dsubst_ren : forall A sigma xi,
      ty_dsubst sigma (ty_ren xi A) = ty_ren xi (ty_dsubst sigma A))
    (ty_ren_ext : forall A xi zeta,
      (forall n, xi n = zeta n) -> ty_ren xi A = ty_ren zeta A)
    (ty_ren_comp : forall A xi zeta,
      ty_ren xi (ty_ren zeta A) = ty_ren (fun n => xi (zeta n)) A)
    (ty_subst_ren : forall A tau xi,
      ty_subst tau (ty_ren xi A) = ty_subst (fun n => tau (xi n)) A)
    (tm_subst_ren : forall t tau xi,
      tm_subst tau (tm_ren xi t) = tm_subst (fun n => tau (xi n)) t)
    (ty_subst_id : forall A, ty_subst var A = A)
    (tm_subst_id : forall t, tm_subst var t = t)
    (ty_ren_dshift : forall xi A, ty_ren xi (ty_dshift A) = ty_dshift (ty_ren xi A))
    (ty_dsubst_up_shift : forall sigma A,
      ty_dsubst (dup sigma) (ty_dshift A) = ty_dshift (ty_dsubst sigma A))
    (ty_dsubst1_shift : forall r A, ty_dsubst1 r (ty_dshift A) = A)
    (ty_subst_dsubst1 : forall tau r A,
      ty_subst tau (ty_dsubst1 r A) = ty_dsubst1 r (ty_subst (dlift tau) A))
    (tm_subst_dsubst1 : forall tau r t,
      tm_subst tau (tm_dsubst1 r t) = tm_dsubst1 r (tm_subst (dlift tau) t)).

  (** C1a's computations at variables and at [dscons]. *)
  Local Ltac dnorm :=
    repeat progress rewrite ?dscons_0, ?dscons_S, ?dsubst_dvar, ?dshift_def.

  Lemma ty_dsubst_dscons_dshift r rho A :
    ty_dsubst (dscons r rho) (ty_dshift A) = ty_dsubst rho A.
  Proof.
    rewrite ty_dshift_def, ty_dsubst_comp; apply ty_dsubst_ext; intros; now dnorm.
  Qed.

  Lemma tm_dsubst_dscons_dshift r rho t :
    tm_dsubst (dscons r rho) (tm_dsubst dshift t) = tm_dsubst rho t.
  Proof. rewrite tm_dsubst_comp; apply tm_dsubst_ext; intros; now dnorm. Qed.

  Lemma ty_dsubst_dup_dscons rho rho' r B :
    ty_dsubst (dscons r rho') (ty_dsubst (dup rho) B)
    = ty_dsubst (dscons r (fun m => dsubst rho' (rho m))) B.
  Proof. rewrite ty_dsubst_comp; apply ty_dsubst_ext, dup_dscons. Qed.

  Lemma ty_dsubst1_dup r rho B :
    ty_dsubst1 r (ty_dsubst (dup rho) B) = ty_dsubst (dscons r rho) B.
  Proof.
    rewrite ty_dsubst1_def, ty_dsubst_dup_dscons; apply ty_dsubst_ext.
    intros [|n]; dnorm; [reflexivity | apply dsubst_id].
  Qed.

  Lemma tm_dsubst1_dup r rho t :
    tm_dsubst1 r (tm_dsubst (dup rho) t) = tm_dsubst (dscons r rho) t.
  Proof.
    rewrite tm_dsubst1_def, tm_dsubst_comp; apply tm_dsubst_ext; intros n.
    rewrite dup_dscons; destruct n as [|m]; dnorm; [reflexivity | apply dsubst_id].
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
  Proof. rewrite ty_dsubst_comp; apply ty_dsubst_ext; intros [|n]; now dnorm. Qed.

  Lemma ty_dsubst_dscons_shift B : ty_dsubst (dscons (dvar 0) dshift) B = B.
  Proof.
    rewrite <- (ty_dsubst_id B) at 2; apply ty_dsubst_ext; intros [|n]; now dnorm.
  Qed.

  (** * Contexts under a substitution of dimensions *)

  Lemma dctx_comp sigma tau Gamma :
    map (ty_dsubst tau) (map (ty_dsubst sigma) Gamma)
    = map (ty_dsubst (fun n => dsubst tau (sigma n))) Gamma.
  Proof. rewrite map_map; apply map_ext; intros A; apply ty_dsubst_comp. Qed.

  Lemma dctx_id Gamma : map (ty_dsubst dvar) Gamma = Gamma.
  Proof. rewrite <- (map_id Gamma) at 2; apply map_ext, ty_dsubst_id. Qed.

  Lemma dctx_dscons_dshift r rho Gamma :
    map (ty_dsubst (dscons r rho)) (dshift_ctx Gamma) = map (ty_dsubst rho) Gamma.
  Proof.
    rewrite dshift_ctx_def, map_map; apply map_ext; intros A.
    apply ty_dsubst_dscons_dshift.
  Qed.

  Lemma dctx_dshift Gamma : map (ty_dsubst dshift) Gamma = dshift_ctx Gamma.
  Proof. rewrite dshift_ctx_def; apply map_ext; intros A; now rewrite ty_dshift_def. Qed.

  Lemma in_ctx_dsubst sigma Gamma n A :
    in_ctx Gamma n A -> in_ctx (map (ty_dsubst sigma) Gamma) n (ty_dsubst sigma A).
  Proof.
    induction 1 using in_ctx_ind; simpl; rewrite ty_dsubst_ren;
      [apply in_here | now apply in_there].
  Qed.

  (** A variable of a context [map f Δ], at the image of its type in [Δ]. *)
  Local Lemma in_ctx_map_inv f
    (Hf : forall A, f (ty_ren S A) = ty_ren S (f A)) Delta n B :
    in_ctx (map f Delta) n B -> exists A, in_ctx Delta n A /\ B = f A.
  Proof.
    remember (map f Delta) as Gamma eqn:E; intros H; revert Delta E.
    induction H as [Gamma A | Gamma A B' n H IH] using in_ctx_ind;
      intros [|C Delta] E; inversion E; subst.
    - exists (ty_ren S C); split; [apply in_here | symmetry; apply Hf].
    - destruct (IH Delta eq_refl) as [A' [HA ->]].
      exists (ty_ren S A'); split; [now apply in_there | symmetry; apply Hf].
  Qed.

  Lemma in_ctx_dshift_inv Gamma n B :
    in_ctx (dshift_ctx Gamma) n B ->
    exists A, in_ctx Gamma n A /\ B = ty_dshift A.
  Proof.
    rewrite dshift_ctx_def; apply in_ctx_map_inv; intros.
    symmetry; apply ty_ren_dshift.
  Qed.

  Lemma dshift_ctx_dsubst sigma Gamma :
    dshift_ctx (map (ty_dsubst sigma) Gamma)
    = map (ty_dsubst (dup sigma)) (dshift_ctx Gamma).
  Proof.
    rewrite !dshift_ctx_def, !map_map; apply map_ext; intros A.
    symmetry; apply ty_dsubst_up_shift.
  Qed.

  Lemma dshift_ctx_dsubst1 r Gamma :
    map (ty_dsubst (dscons r dvar)) (dshift_ctx Gamma) = Gamma.
  Proof.
    rewrite dshift_ctx_def, map_map.
    rewrite <- (map_id Gamma) at 2; apply map_ext; intros A.
    rewrite <- ty_dsubst1_def; apply ty_dsubst1_shift.
  Qed.

  (** * Renamings between contexts *)

  Lemma ren_ok_in xi Gamma Delta n A :
    ren_ok xi Gamma Delta -> in_ctx Gamma n A -> in_ctx Delta (xi n) (ty_ren xi A).
  Proof. rewrite ren_ok_def; intros H; apply H. Qed.

  Lemma ren_ok_dshift xi Gamma Delta :
    ren_ok xi Gamma Delta -> ren_ok xi (dshift_ctx Gamma) (dshift_ctx Delta).
  Proof.
    rewrite !ren_ok_def; intros H n B Hn.
    apply in_ctx_dshift_inv in Hn; destruct Hn as [A [HA ->]].
    rewrite ty_ren_dshift, ty_dshift_def, <- dctx_dshift.
    apply in_ctx_dsubst, H, HA.
  Qed.

  Lemma ren_ok_shift Gamma B : ren_ok S Gamma (B :: Gamma).
  Proof. rewrite ren_ok_def; intros n A H; now apply in_there. Qed.

  Lemma ty_ren_id A : ty_ren (fun n => n) A = A.
  Proof. rewrite <- (ty_subst_id (ty_ren _ A)), ty_subst_ren; apply ty_subst_id. Qed.

  Lemma tm_ren_id u : tm_ren (fun n => n) u = u.
  Proof. rewrite <- (tm_subst_id (tm_ren _ u)), tm_subst_ren; apply tm_subst_id. Qed.

  Lemma ty_ren_up_id B : ty_ren (up_ren (fun n => n)) B = B.
  Proof.
    rewrite <- (ty_ren_id B) at 2; apply ty_ren_ext; intros [| n]; reflexivity.
  Qed.

  Lemma ty_ren_up_comp xi zeta B :
    ty_ren (up_ren zeta) (ty_ren (up_ren xi) B)
    = ty_ren (up_ren (fun n => zeta (xi n))) B.
  Proof. rewrite ty_ren_comp; apply ty_ren_ext; intros n; apply up_ren_comp. Qed.

  Lemma ren_ok_id Gamma : ren_ok (fun n => n) Gamma Gamma.
  Proof. rewrite ren_ok_def; intros n A H; now rewrite ty_ren_id. Qed.

  Lemma ren_ok_comp xi zeta Gamma Delta Theta :
    ren_ok xi Gamma Delta -> ren_ok zeta Delta Theta ->
    ren_ok (fun n => zeta (xi n)) Gamma Theta.
  Proof.
    rewrite !ren_ok_def; intros H H' n A HA; rewrite <- ty_ren_comp; now apply H', H.
  Qed.

  Lemma in_ctx_dsubst_inv sigma Gamma n B :
    in_ctx (map (ty_dsubst sigma) Gamma) n B ->
    exists A, in_ctx Gamma n A /\ B = ty_dsubst sigma A.
  Proof. apply in_ctx_map_inv; intros; apply ty_dsubst_ren. Qed.

  Lemma ren_ok_dsubst sigma xi Gamma Delta :
    ren_ok xi Gamma Delta ->
    ren_ok xi (map (ty_dsubst sigma) Gamma) (map (ty_dsubst sigma) Delta).
  Proof.
    rewrite !ren_ok_def; intros H n B Hn.
    apply in_ctx_dsubst_inv in Hn; destruct Hn as [A [HA ->]].
    rewrite <- ty_dsubst_ren; apply in_ctx_dsubst, H, HA.
  Qed.

  (** A type weakened past a bound variable, then renamed under it. *)
  Lemma ty_ren_up_shift xi C :
    ty_ren (up_ren xi) (ty_ren S C) = ty_ren S (ty_ren xi C).
  Proof. rewrite !ty_ren_comp; now apply ty_ren_ext. Qed.

End Contexts.
