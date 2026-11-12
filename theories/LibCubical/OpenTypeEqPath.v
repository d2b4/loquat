(** The formation of path types and their equality in the cubical
    rows' fundamental lemma of open terms, generic over the terms, the
    judgments and the computability: the line of a computable path type
    is computable under the dimension's binder, and two path types
    equal by their rule's premises, whose lines pass computability and
    whose endpoints are computable, pass it both ways. As in
    [OpenInstances.v], each lemma takes C1a's dimensions and instances,
    the row's syntax, judgments and computability, and the rules and
    lemmas its proof uses as arguments, every one of them in the order
    of the section below, so that a row takes a lemma as [gen x] with a
    notation [gen] that supplies them. C1a's computations of [dscons]
    and of [dsubst] at the endpoints, the row's [osub], [ofund_ty] and
    [ofund_tm], and its computations of substitution through path
    types, are hypotheses that it proves by [eq_refl].

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of the path types of C2's and C3's
    [OpenTypeEqGlue.v] (CartesianGlue, CartesianCircle), written beside
    Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2,
    Theorem 4.3 (Soundness, p. 17), whose [Γ ⊨ a : A] includes the
    computability of [A] (Remark 4.2 (5), p. 17), as [ofund_tm] does.
    Theorem 4.3's [Γ ⊨ J] (Definition 4.1, p. 16) relates the images
    under two substitutions forced equal; the clauses here are unary,
    at one computable substitution.

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section OpenTypeEqPath.

(** C1a's dimension terms and substitutions, cofibrations and the
    instances that satisfy them. *)
Variables (dim cof : Type) (dvar : nat -> dim) (d0 d1 : dim)
  (dsubst : (nat -> dim) -> dim -> dim)
  (dscons : dim -> (nat -> dim) -> nat -> dim) (dup : (nat -> dim) -> nat -> dim)
  (cshift_ctx : list cof -> list cof) (sat : (nat -> dim) -> list cof -> Prop).

(** The row's syntax, operations, judgments, computability and
    definitions. *)
Variables (ty tm : Type) (TPath : ty -> tm -> tm -> ty)
  (ty_dsubst : (nat -> dim) -> ty -> ty) (tm_dsubst : (nat -> dim) -> tm -> tm)
  (ty_subst : (nat -> tm) -> ty -> ty) (tm_subst : (nat -> tm) -> tm -> tm)
  (ty_dsubst1 : dim -> ty -> ty) (dshift_ctx : list ty -> list ty)
  (dlift : (nat -> tm) -> nat -> tm)
  (in_ctx : list ty -> nat -> ty -> Prop)
  (wf_ctx : list cof -> list ty -> Prop)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (ty_eq : list cof -> list ty -> ty -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop)
  (subst_ok : list cof -> (nat -> tm) -> list ty -> list ty -> Prop)
  (ocompty : list ty -> ty -> Prop) (ocomp : list ty -> ty -> tm -> Prop)
  (osub : (nat -> tm) -> list ty -> list ty -> Prop)
  (ofund_ty : list cof -> list ty -> ty -> Prop)
  (ofund_tm : list cof -> list ty -> tm -> ty -> Prop).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** C1a's and the row's definitions and computations, which the row
    proves by [eq_refl]. *)
Hypotheses
  (dscons_0 : forall r rho, dscons r rho 0 = r)
  (dscons_S : forall r rho n, dscons r rho (S n) = rho n)
  (dsubst_d0 : forall sigma, dsubst sigma d0 = d0)
  (dsubst_d1 : forall sigma, dsubst sigma d1 = d1)
  (ty_dsubst_path : forall sigma A a0 a1,
    ty_dsubst sigma (TPath A a0 a1)
    = TPath (ty_dsubst (dup sigma) A) (tm_dsubst sigma a0) (tm_dsubst sigma a1))
  (ty_subst_path : forall tau A a0 a1,
    ty_subst tau (TPath A a0 a1)
    = TPath (ty_subst (dlift tau) A) (tm_subst tau a0) (tm_subst tau a1))
  (osub_def : forall tau Gamma Delta, osub tau Gamma Delta =
    (wf_ctx [] Delta /\
     forall n A, in_ctx Gamma n A -> ocomp Delta (ty_subst tau A) (tau n)))
  (ofund_ty_def : forall phi Gamma A, ofund_ty phi Gamma A =
    forall rho tau Delta, sat rho phi -> osub tau (dctx rho Gamma) Delta ->
    ocompty Delta (ty_subst tau (ty_dsubst rho A)))
  (ofund_tm_def : forall phi Gamma t A, ofund_tm phi Gamma t A =
    forall rho tau Delta, sat rho phi -> osub tau (dctx rho Gamma) Delta ->
    ocompty Delta (ty_subst tau (ty_dsubst rho A)) /\
    ocomp Delta (ty_subst tau (ty_dsubst rho A)) (tm_subst tau (tm_dsubst rho t))).

(** C1a's laws of substitutions and instances. *)
Hypotheses
  (dsubst_id : forall r, dsubst dvar r = r)
  (sat_unshift : forall rho r phi, sat (dscons r rho) (cshift_ctx phi) -> sat rho phi)
  (sat_seq : forall rho rho' phi, (forall n, rho n = rho' n) -> sat rho phi -> sat rho' phi).

(** The row's laws of contexts and substitutions. *)
Hypotheses
  (dctx_id : forall Gamma, dctx dvar Gamma = Gamma)
  (dctx_dscons_dshift : forall r rho Gamma,
    dctx (dscons r rho) (dshift_ctx Gamma) = dctx rho Gamma)
  (ty_dsubst_ext : forall A sigma tau,
    (forall n, sigma n = tau n) -> ty_dsubst sigma A = ty_dsubst tau A)
  (tm_dsubst_id : forall t, tm_dsubst dvar t = t)
  (ty_subst_ext : forall A tau rho, (forall n, tau n = rho n) -> ty_subst tau A = ty_subst rho A)
  (ty_dsubst_dsubst1 : forall sigma r A,
    ty_dsubst sigma (ty_dsubst1 r A) = ty_dsubst1 (dsubst sigma r) (ty_dsubst (dup sigma) A))
  (ty_subst_dsubst1 : forall tau r A,
    ty_subst tau (ty_dsubst1 r A) = ty_dsubst1 r (ty_subst (dlift tau) A))
  (ty_binder_inst : forall r rho' tau rho A,
    ty_dsubst (dscons r rho') (ty_subst (dlift tau) (ty_dsubst (dup rho) A))
    = ty_subst (fun n => tm_dsubst rho' (tau n))
        (ty_dsubst (dscons r (fun m => dsubst rho' (rho m))) A)).

(** The row's rules and the lemmas of its judgments and computability
    that the proofs use. *)
Hypotheses
  (TE_sym : forall phi Gamma A B, ty_eq phi Gamma A B -> ty_eq phi Gamma B A)
  (TE_trans : forall phi Gamma A B C,
    ty_eq phi Gamma A B -> ty_eq phi Gamma B C -> ty_eq phi Gamma A C)
  (TE_path : forall phi Gamma A A' a0 a0' a1 a1',
    ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
    tm_eq phi Gamma a0 a0' (ty_dsubst1 d0 A) -> tm_eq phi Gamma a1 a1' (ty_dsubst1 d1 A) ->
    ty_eq phi Gamma (TPath A a0 a1) (TPath A' a0' a1'))
  (ty_eq_wf_ty : forall phi Gamma A B,
    ty_eq phi Gamma A B -> wf_ty phi Gamma A /\ wf_ty phi Gamma B)
  (ty_eq_dsubst1 : forall phi Gamma A B r,
    ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A B ->
    ty_eq phi Gamma (ty_dsubst1 r A) (ty_dsubst1 r B))
  (ocompty_path : forall Gamma B a0 a1, ocompty Gamma (TPath B a0 a1) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TPath B a0 a1) /\
    (forall rho r, ocompty (dctx rho Gamma) (ty_dsubst (dscons r rho) B)) /\
    ocomp Gamma (ty_dsubst1 d0 B) a0 /\ ocomp Gamma (ty_dsubst1 d1 B) a1)
  (ocomp_conv : forall Gamma A B u,
    wf_ctx [] Gamma -> ty_eq [] Gamma A B -> ocomp Gamma A u -> ocomp Gamma B u)
  (osub_ok : forall tau Gamma Delta, osub tau Gamma Delta -> subst_ok [] tau Gamma Delta)
  (binder_inst : forall phi Gamma rho tau Delta rho' r,
    sat rho phi -> osub tau (dctx rho Gamma) Delta ->
    sat (dscons r (fun m => dsubst rho' (rho m))) (cshift_ctx phi) /\
    osub (fun n => tm_dsubst rho' (tau n))
      (dctx (dscons r (fun m => dsubst rho' (rho m))) (dshift_ctx Gamma)) (dctx rho' Delta))
  (wf_ty_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall A, wf_ty phi Gamma A -> wf_ty [] Delta (ty_subst tau (ty_dsubst rho A)))
  (ty_eq_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall A B, ty_eq phi Gamma A B ->
    ty_eq [] Delta (ty_subst tau (ty_dsubst rho A)) (ty_subst tau (ty_dsubst rho B))).

(** * Path types *)

(** The line of a computable path type is computable under the
    dimension's binder. *)
Lemma ofund_ty_path_line phi Gamma A a0 a1 :
  ofund_ty phi Gamma (TPath A a0 a1) -> ofund_ty (cshift_ctx phi) (dshift_ctx Gamma) A.
Proof.
  rewrite !ofund_ty_def; intros H rho tau Delta Hs Hos.
  set (rho' := fun n => rho (S n)).
  assert (E : forall n, dscons (rho 0) rho' n = rho n)
    by (intros [|n]; [exact (dscons_0 _ _) | exact (dscons_S _ _ n)]).
  assert (EG : dctx rho (dshift_ctx Gamma) = dctx rho' Gamma).
  { rewrite <- (dctx_dscons_dshift (rho 0) rho').
    apply map_ext; intros B; symmetry; apply ty_dsubst_ext, E. }
  assert (Hs' : sat rho' phi).
  { apply (sat_unshift _ (rho 0)), (sat_seq rho); [intros n; symmetry; apply E | exact Hs]. }
  rewrite EG in Hos.
  pose proof (H rho' tau Delta Hs' Hos) as HP; rewrite ty_dsubst_path, ty_subst_path in HP.
  apply ocompty_path in HP; destruct HP as (_ & _ & HL & _).
  specialize (HL dvar (rho 0)); rewrite ty_binder_inst, dctx_id in HL.
  erewrite ty_subst_ext, ty_dsubst_ext in HL; [exact HL | |].
  - intros [|n]; [exact (dscons_0 _ _) | rewrite dscons_S; exact (dsubst_id _)].
  - intros n; apply tm_dsubst_id.
Qed.

(** Computability passes from a path type to an equal one whose line
    it passes to, with endpoints computable at types equal to its. *)
Lemma ofund_ty_path_conv phi Gamma A A' a0 a0' a1 a1' X0 X1 :
  ty_eq phi Gamma (TPath A a0 a1) (TPath A' a0' a1') ->
  (ofund_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
   ofund_ty (cshift_ctx phi) (dshift_ctx Gamma) A') ->
  ofund_tm phi Gamma a0' X0 -> ty_eq phi Gamma X0 (ty_dsubst1 d0 A') ->
  ofund_tm phi Gamma a1' X1 -> ty_eq phi Gamma X1 (ty_dsubst1 d1 A') ->
  ofund_ty phi Gamma (TPath A a0 a1) -> ofund_ty phi Gamma (TPath A' a0' a1').
Proof.
  intros EP IA H0 E0 H1 E1 HP; rewrite ofund_ty_def; intros rho tau Delta Hs Hos.
  pose proof Hos as HD; rewrite osub_def in HD; apply proj1 in HD.
  pose proof (proj2 (ty_eq_wf_ty _ _ _ _ EP)) as HwP.
  pose proof (osub_ok _ _ _ Hos) as Hok.
  pose proof (wf_ty_os _ _ _ _ _ Hs Hok HD _ HwP) as Hw.
  (* An endpoint, converted to the second line's. *)
  assert (Hconv : forall r a X, ofund_tm phi Gamma a X -> ty_eq phi Gamma X (ty_dsubst1 r A') ->
    ocomp Delta (ty_dsubst1 (dsubst rho r) (ty_subst (dlift tau) (ty_dsubst (dup rho) A')))
      (tm_subst tau (tm_dsubst rho a))).
  { intros r a X Ha Er; rewrite ofund_tm_def in Ha.
    pose proof (proj2 (Ha rho tau Delta Hs Hos)) as K.
    apply (ty_eq_os _ _ _ _ _ Hs Hok HD) in Er.
    rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in Er.
    exact (ocomp_conv _ _ _ _ HD Er K). }
  pose proof (Hconv _ _ _ H0 E0) as K0; pose proof (Hconv _ _ _ H1 E1) as K1.
  rewrite dsubst_d0 in K0; rewrite dsubst_d1 in K1.
  rewrite ty_dsubst_path, ty_subst_path in Hw |- *; apply ocompty_path.
  split; [exact HD | split; [exact Hw | split; [| split; [exact K0 | exact K1]]]].
  intros rho' r; rewrite ty_binder_inst.
  destruct (binder_inst phi Gamma rho tau Delta rho' r Hs Hos) as [Hs' Hos'].
  pose proof (IA (ofund_ty_path_line _ _ _ _ _ HP)) as K; rewrite ofund_ty_def in K.
  exact (K _ _ _ Hs' Hos').
Qed.

(** Two path types equal by [TE_path]'s premises, whose lines pass
    computability both ways and whose endpoints are computable, pass
    it both ways. *)
Theorem ofund_ty_path_eq phi Gamma A A' a0 a0' a1 a1' :
  ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  tm_eq phi Gamma a0 a0' (ty_dsubst1 d0 A) -> tm_eq phi Gamma a1 a1' (ty_dsubst1 d1 A) ->
  (ofund_ty (cshift_ctx phi) (dshift_ctx Gamma) A <->
   ofund_ty (cshift_ctx phi) (dshift_ctx Gamma) A') ->
  ofund_tm phi Gamma a0 (ty_dsubst1 d0 A) -> ofund_tm phi Gamma a0' (ty_dsubst1 d0 A) ->
  ofund_tm phi Gamma a1 (ty_dsubst1 d1 A) -> ofund_tm phi Gamma a1' (ty_dsubst1 d1 A) ->
  ofund_ty phi Gamma (TPath A a0 a1) <-> ofund_ty phi Gamma (TPath A' a0' a1').
Proof.
  intros EA E0 E1 IA H0 H0' H1 H1'.
  pose proof (TE_path _ _ _ _ _ _ _ _ EA E0 E1) as EP.
  assert (Er : forall r, ty_eq phi Gamma (ty_dsubst1 r A) (ty_dsubst1 r A'))
    by (intros r; exact (ty_eq_dsubst1 _ _ _ _ r EA)).
  assert (Err : forall r, ty_eq phi Gamma (ty_dsubst1 r A) (ty_dsubst1 r A))
    by (intros r; exact (TE_trans _ _ _ _ _ (Er r) (TE_sym _ _ _ _ (Er r)))).
  split.
  - exact (ofund_ty_path_conv _ _ _ _ _ _ _ _ _ _ EP (proj1 IA) H0' (Er d0) H1' (Er d1)).
  - exact (ofund_ty_path_conv _ _ _ _ _ _ _ _ _ _ (TE_sym _ _ _ _ EP) (proj2 IA)
      H0 (Err d0) H1 (Err d1)).
Qed.

End OpenTypeEqPath.
