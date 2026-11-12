(** The term clause of the cubical rows' fundamental lemma of open terms
    for the rules of booleans, generic over the terms, the judgments and
    the computability of the rows: computability at every instance and
    computable substitution ([ofund_tm], [ofund_ty]) of the conclusion
    from that of the premises, for the formation of [bool], [true],
    [false] and [if]. As in [OpenInstances.v], each lemma takes C1a's
    dimensions and instances, the row's syntax, judgments and
    computability, and the rules and lemmas its proof uses as arguments,
    every one of them in the order of the section below, so that a row
    takes a lemma as [gen x] with a notation [gen] that supplies them.
    The row's definitions of [osub], [ofund_ty], [ofund_tm] and [up],
    and its computations of substitution through booleans, variables
    and [if], are hypotheses that it proves by [eq_refl].

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's and C3's [OpenTerms.v] (CartesianGlue,
    CartesianCircle), written after C1c's [OpenFundamental.v]
    (CartesianPiSigma), and through it Huber, Canonicity for Cubical
    Type Theory, arXiv 1607.04156v2, Theorem 4.3 (Soundness, p. 17),
    whose [Γ ⊨ a : A] includes the computability of [A] (Remark 4.2
    (5), p. 17).
    Theorem 4.3's [Γ ⊨ J] (Definition 4.1, p. 16) relates the images
    under two substitutions forced equal; the clause here is unary, at
    one computable substitution.

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section OpenTermsBool.

(** C1a's dimension terms and substitutions, cofibrations and the
    instances that satisfy them. *)
Variables (dim cof : Type) (dsubst : (nat -> dim) -> dim -> dim)
  (sat : (nat -> dim) -> list cof -> Prop).

(** The row's syntax, operations, judgments, computability and
    definitions; [nf_bool] is the row's normal forms at [bool]. *)
Variables (ty tm : Type) (var : nat -> tm) (TBool : ty) (ttrue tfalse : tm)
  (tif : ty -> tm -> tm -> tm -> tm)
  (ty_dsubst : (nat -> dim) -> ty -> ty) (tm_dsubst : (nat -> dim) -> tm -> tm)
  (tm_ren : (nat -> nat) -> tm -> tm)
  (ty_subst : (nat -> tm) -> ty -> ty) (tm_subst : (nat -> tm) -> tm -> tm)
  (ty_subst1 : tm -> ty -> ty) (up : (nat -> tm) -> nat -> tm)
  (scons : tm -> (nat -> tm) -> nat -> tm) (nf_bool : tm -> Prop)
  (in_ctx : list ty -> nat -> ty -> Prop)
  (wf_ctx : list cof -> list ty -> Prop)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop)
  (subst_ok : list cof -> (nat -> tm) -> list ty -> list ty -> Prop)
  (ocompty : list ty -> ty -> Prop) (ocomp : list ty -> ty -> tm -> Prop)
  (osub : (nat -> tm) -> list ty -> list ty -> Prop)
  (ofund_ty : list cof -> list ty -> ty -> Prop)
  (ofund_tm : list cof -> list ty -> tm -> ty -> Prop).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** The row's definitions and computations, which the row proves by
    [eq_refl]. *)
Hypotheses
  (ty_dsubst_bool : forall sigma, ty_dsubst sigma TBool = TBool)
  (ty_subst_bool : forall tau, ty_subst tau TBool = TBool)
  (tm_dsubst_true : forall sigma, tm_dsubst sigma ttrue = ttrue)
  (tm_subst_true : forall tau, tm_subst tau ttrue = ttrue)
  (tm_dsubst_false : forall sigma, tm_dsubst sigma tfalse = tfalse)
  (tm_subst_false : forall tau, tm_subst tau tfalse = tfalse)
  (tm_dsubst_var : forall sigma n, tm_dsubst sigma (var n) = var n)
  (tm_dsubst_if : forall sigma C u v1 v2,
    tm_dsubst sigma (tif C u v1 v2)
    = tif (ty_dsubst sigma C) (tm_dsubst sigma u) (tm_dsubst sigma v1) (tm_dsubst sigma v2))
  (tm_subst_if : forall tau C u v1 v2,
    tm_subst tau (tif C u v1 v2)
    = tif (ty_subst (up tau) C) (tm_subst tau u) (tm_subst tau v1) (tm_subst tau v2))
  (up_0 : forall tau, up tau 0 = var 0)
  (up_S : forall tau n, up tau (S n) = tm_ren S (tau n))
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

(** C1a's law of instances and the row's laws of substitution. *)
Hypotheses
  (sat_comp : forall rho sigma phi, sat rho phi -> sat (fun n => dsubst sigma (rho n)) phi)
  (dctx_comp : forall sigma tau Gamma,
    dctx tau (dctx sigma Gamma) = dctx (fun n => dsubst tau (sigma n)) Gamma)
  (ty_dsubst_comp : forall A sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A)
  (ty_dsubst_subst : forall A sigma tau,
    ty_dsubst sigma (ty_subst tau A) = ty_subst (fun n => tm_dsubst sigma (tau n)) (ty_dsubst sigma A))
  (ty_subst_ext : forall A tau rho, (forall n, tau n = rho n) -> ty_subst tau A = ty_subst rho A)
  (tm_dsubst_ren : forall t sigma xi, tm_dsubst sigma (tm_ren xi t) = tm_ren xi (tm_dsubst sigma t))
  (ty_dsubst_subst1 : forall sigma u C,
    ty_dsubst sigma (ty_subst1 u C) = ty_subst1 (tm_dsubst sigma u) (ty_dsubst sigma C))
  (ty_subst_subst1 : forall tau u C,
    ty_subst tau (ty_subst1 u C) = ty_subst1 (tm_subst tau u) (ty_subst (up tau) C))
  (ty_subst1_up : forall v sigma X, ty_subst1 v (ty_subst (up sigma) X) = ty_subst (scons v sigma) X).

(** The row's rules, the lemmas of its judgments under computable
    substitutions, and its computability at booleans and the lemmas of
    it that the proofs use. *)
Hypotheses
  (nf_true : nf_bool ttrue) (nf_false : nf_bool tfalse)
  (T_true : forall phi Gamma, wf_ctx phi Gamma -> has_ty phi Gamma ttrue TBool)
  (T_false : forall phi Gamma, wf_ctx phi Gamma -> has_ty phi Gamma tfalse TBool)
  (E_refl : forall phi Gamma t A, has_ty phi Gamma t A -> tm_eq phi Gamma t t A)
  (wf_ctx_dsubst : forall sigma Gamma, wf_ctx [] Gamma -> wf_ctx [] (dctx sigma Gamma))
  (wf_ty_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall A, wf_ty phi Gamma A -> wf_ty [] Delta (ty_subst tau (ty_dsubst rho A)))
  (osub_ok : forall tau Gamma Delta, osub tau Gamma Delta -> subst_ok [] tau Gamma Delta)
  (osub_up : forall tau Gamma Delta B,
    osub tau Gamma Delta -> ocompty Delta (ty_subst tau B) ->
    osub (up tau) (B :: Gamma) (ty_subst tau B :: Delta))
  (osub_scons : forall tau Gamma Delta B u,
    osub tau Gamma Delta -> ocomp Delta (ty_subst tau B) u -> osub (scons u tau) (B :: Gamma) Delta)
  (osub_dsubst : forall sigma tau Gamma Delta,
    osub tau Gamma Delta ->
    osub (fun n => tm_dsubst sigma (tau n)) (dctx sigma Gamma) (dctx sigma Delta))
  (ocompty_bool_wf : forall Delta, wf_ctx [] Delta -> ocompty Delta TBool)
  (ocomp_bool : forall Gamma u, ocomp Gamma TBool u <->
    has_ty [] Gamma u TBool /\
    (forall rho, exists v, nf_bool v /\ tm_eq [] (dctx rho Gamma) (tm_dsubst rho u) v TBool))
  (ocomp_if : forall Delta C u v1 v2,
    wf_ctx [] Delta -> wf_ty [] (TBool :: Delta) C ->
    (forall delta, ocompty (TBool :: dctx delta Delta) (ty_dsubst delta C)) ->
    ocompty Delta (ty_subst1 u C) -> ocompty Delta (ty_subst1 ttrue C) ->
    ocompty Delta (ty_subst1 tfalse C) -> ocomp Delta TBool u ->
    ocomp Delta (ty_subst1 ttrue C) v1 -> ocomp Delta (ty_subst1 tfalse C) v2 ->
    ocomp Delta (ty_subst1 u C) (tif C u v1 v2)).

(** A computable substitution's target is well formed. *)
Local Lemma osub_wf tau Gamma Delta : osub tau Gamma Delta -> wf_ctx [] Delta.
Proof. rewrite osub_def; exact (@proj1 _ _). Qed.

(** A computable substitution extends under a boolean variable. *)
Local Lemma osub_up_bool tau Gamma Delta :
  osub tau Gamma Delta -> osub (up tau) (TBool :: Gamma) (TBool :: Delta).
Proof.
  intros Hos; pose proof (osub_up _ _ _ TBool Hos) as H; rewrite ty_subst_bool in H.
  apply H, ocompty_bool_wf, (osub_wf _ _ _ Hos).
Qed.

(** * Formation *)

Lemma ofund_ty_bool phi Gamma : ofund_ty phi Gamma TBool.
Proof.
  rewrite ofund_ty_def; intros rho tau Delta _ Hos; rewrite ty_dsubst_bool, ty_subst_bool.
  exact (ocompty_bool_wf _ (osub_wf _ _ _ Hos)).
Qed.

(** * Booleans *)

Lemma ofund_tm_true phi Gamma : ofund_tm phi Gamma ttrue TBool.
Proof.
  rewrite ofund_tm_def; intros rho tau Delta _ Hos; pose proof (osub_wf _ _ _ Hos) as HD.
  rewrite ty_dsubst_bool, ty_subst_bool, tm_dsubst_true, tm_subst_true.
  split; [exact (ocompty_bool_wf _ HD) |].
  apply ocomp_bool; split; [apply T_true, HD |]; intros delta; exists ttrue;
    split; [exact nf_true |].
  rewrite tm_dsubst_true; apply E_refl, T_true, wf_ctx_dsubst, HD.
Qed.

Lemma ofund_tm_false phi Gamma : ofund_tm phi Gamma tfalse TBool.
Proof.
  rewrite ofund_tm_def; intros rho tau Delta _ Hos; pose proof (osub_wf _ _ _ Hos) as HD.
  rewrite ty_dsubst_bool, ty_subst_bool, tm_dsubst_false, tm_subst_false.
  split; [exact (ocompty_bool_wf _ HD) |].
  apply ocomp_bool; split; [apply T_false, HD |]; intros delta; exists tfalse;
    split; [exact nf_false |].
  rewrite tm_dsubst_false; apply E_refl, T_false, wf_ctx_dsubst, HD.
Qed.

Lemma ofund_tm_if phi Gamma C u v1 v2 :
  wf_ty phi (TBool :: Gamma) C -> ofund_ty phi (TBool :: Gamma) C ->
  ofund_tm phi Gamma u TBool -> ofund_tm phi Gamma v1 (ty_subst1 ttrue C) ->
  ofund_tm phi Gamma v2 (ty_subst1 tfalse C) ->
  ofund_tm phi Gamma (tif C u v1 v2) (ty_subst1 u C).
Proof.
  rewrite ofund_ty_def, !ofund_tm_def; intros HC IHC IHu IHv1 IHv2 rho tau Delta Hs Hos.
  pose proof (osub_wf _ _ _ Hos) as HD.
  assert (Hup : osub (up tau) (dctx rho (TBool :: Gamma)) (TBool :: Delta))
    by (cbn [map]; rewrite ty_dsubst_bool; exact (osub_up_bool _ _ _ Hos)).
  pose proof (proj2 (IHu rho tau Delta Hs Hos)) as Hu'; rewrite ty_dsubst_bool, ty_subst_bool in Hu'.
  pose proof (IHv1 rho tau Delta Hs Hos) as [HT1 H1].
  pose proof (IHv2 rho tau Delta Hs Hos) as [HT2 H2].
  rewrite ty_dsubst_subst1, ty_subst_subst1, tm_dsubst_true, tm_subst_true in HT1, H1.
  rewrite ty_dsubst_subst1, ty_subst_subst1, tm_dsubst_false, tm_subst_false in HT2, H2.
  rewrite tm_dsubst_if, tm_subst_if, ty_dsubst_subst1, ty_subst_subst1.
  assert (HCu : ocompty Delta (ty_subst1 (tm_subst tau (tm_dsubst rho u))
                                 (ty_subst (up tau) (ty_dsubst rho C)))).
  { rewrite ty_subst1_up; apply (IHC rho _ _ Hs); cbn [map]; rewrite ty_dsubst_bool.
    apply osub_scons; [exact Hos | rewrite ty_subst_bool; exact Hu']. }
  split; [exact HCu |].
  apply ocomp_if; [exact HD | exact (wf_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hup) (osub_wf _ _ _ Hup) _ HC) | |
    exact HCu | exact HT1 | exact HT2 | exact Hu' | exact H1 | exact H2].
  (* The motive at each stage, with its variable reflected. *)
  intros delta.
  assert (Hd : osub (up (fun n => tm_dsubst delta (tau n)))
                 (dctx (fun m => dsubst delta (rho m)) (TBool :: Gamma))
                 (TBool :: dctx delta Delta)).
  { rewrite <- dctx_comp; cbn [map]; rewrite !ty_dsubst_bool.
    exact (osub_up_bool _ _ _ (osub_dsubst _ _ _ _ Hos)). }
  pose proof (IHC _ _ _ (sat_comp _ _ _ Hs) Hd) as H.
  rewrite ty_dsubst_subst, ty_dsubst_comp; erewrite ty_subst_ext; [exact H |].
  intros [|n]; cbv beta; rewrite ?up_0, ?up_S, ?tm_dsubst_var; [reflexivity | apply tm_dsubst_ren].
Qed.

End OpenTermsBool.
