(** The term clause of the cubical rows' fundamental lemma of open terms
    for the rules of Π and Σ types, generic over the terms, the
    judgments and the computability of the rows: computability at every
    instance and computable substitution ([ofund_tm]) of the conclusion
    from that of the premises, for λ, application, pairs and the
    projections. [OpenTermsPathCom.v] has the rules of paths and [com].
    As in [OpenInstances.v], each lemma takes C1a's dimensions and
    instances, the row's syntax, judgments and computability, and the
    rules and lemmas its proof uses as arguments, every one of them in
    the order of the section below, so that a row takes a lemma as
    [gen x] with a notation [gen] that supplies them. The row's
    definitions of [osub], [ofund_ty] and [ofund_tm], and its
    computations of substitution and renaming through Π and Σ types and
    their terms, are hypotheses that it proves by [eq_refl].

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's and C3's [OpenTermsPiSigma.v]
    (CartesianGlue, CartesianCircle), written after C1c's
    [OpenFundamental.v] (CartesianPiSigma), and through it Huber,
    Canonicity for Cubical Type Theory, arXiv 1607.04156v2, Theorem 4.3
    (Soundness, p. 17).
    Theorem 4.3's [Γ ⊨ J] (Definition 4.1, p. 16) relates the images
    under two substitutions forced equal; the clause here is unary, at
    one computable substitution.

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibRen Require Import Renamings.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section OpenTermsPiSigma.

(** C1a's dimension terms and substitutions, cofibrations and the
    instances that satisfy them. *)
Variables (dim cof : Type) (dsubst : (nat -> dim) -> dim -> dim)
  (sat : (nat -> dim) -> list cof -> Prop).

(** The row's syntax, operations, judgments, computability and
    definitions. *)
Variables (ty tm : Type) (TPi TSigma : ty -> ty -> ty) (lam : tm -> tm)
  (app pair : tm -> tm -> tm) (fst snd : tm -> tm)
  (ty_dsubst : (nat -> dim) -> ty -> ty) (tm_dsubst : (nat -> dim) -> tm -> tm)
  (ty_ren : (nat -> nat) -> ty -> ty) (tm_ren : (nat -> nat) -> tm -> tm)
  (ty_subst : (nat -> tm) -> ty -> ty) (tm_subst : (nat -> tm) -> tm -> tm)
  (ty_subst1 : tm -> ty -> ty) (tm_subst1 : tm -> tm -> tm)
  (up : (nat -> tm) -> nat -> tm) (scons : tm -> (nat -> tm) -> nat -> tm)
  (in_ctx : list ty -> nat -> ty -> Prop)
  (wf_ctx : list cof -> list ty -> Prop)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop)
  (subst_ok : list cof -> (nat -> tm) -> list ty -> list ty -> Prop)
  (ren_ok : (nat -> nat) -> list ty -> list ty -> Prop)
  (ocompty : list ty -> ty -> Prop) (ocomp : list ty -> ty -> tm -> Prop)
  (osub : (nat -> tm) -> list ty -> list ty -> Prop)
  (ocompfam : list ty -> ty -> ty -> Prop)
  (ofund_ty : list cof -> list ty -> ty -> Prop)
  (ofund_tm : list cof -> list ty -> tm -> ty -> Prop).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** The row's definitions and computations, which the row proves by
    [eq_refl]. *)
Hypotheses
  (ty_dsubst_pi : forall sigma A B,
    ty_dsubst sigma (TPi A B) = TPi (ty_dsubst sigma A) (ty_dsubst sigma B))
  (ty_subst_pi : forall tau A B, ty_subst tau (TPi A B) = TPi (ty_subst tau A) (ty_subst (up tau) B))
  (ty_dsubst_sigma : forall sigma A B,
    ty_dsubst sigma (TSigma A B) = TSigma (ty_dsubst sigma A) (ty_dsubst sigma B))
  (ty_subst_sigma : forall tau A B,
    ty_subst tau (TSigma A B) = TSigma (ty_subst tau A) (ty_subst (up tau) B))
  (tm_dsubst_lam : forall sigma t, tm_dsubst sigma (lam t) = lam (tm_dsubst sigma t))
  (tm_subst_lam : forall tau t, tm_subst tau (lam t) = lam (tm_subst (up tau) t))
  (tm_ren_lam : forall xi t, tm_ren xi (lam t) = lam (tm_ren (up_ren xi) t))
  (tm_dsubst_app : forall sigma t u,
    tm_dsubst sigma (app t u) = app (tm_dsubst sigma t) (tm_dsubst sigma u))
  (tm_subst_app : forall tau t u, tm_subst tau (app t u) = app (tm_subst tau t) (tm_subst tau u))
  (tm_dsubst_pair : forall sigma u v,
    tm_dsubst sigma (pair u v) = pair (tm_dsubst sigma u) (tm_dsubst sigma v))
  (tm_subst_pair : forall tau u v, tm_subst tau (pair u v) = pair (tm_subst tau u) (tm_subst tau v))
  (tm_dsubst_fst : forall sigma t, tm_dsubst sigma (fst t) = fst (tm_dsubst sigma t))
  (tm_subst_fst : forall tau t, tm_subst tau (fst t) = fst (tm_subst tau t))
  (tm_dsubst_snd : forall sigma t, tm_dsubst sigma (snd t) = snd (tm_dsubst sigma t))
  (tm_subst_snd : forall tau t, tm_subst tau (snd t) = snd (tm_subst tau t))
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

(** C1a's law of instances and the row's laws of substitution at a
    stage. *)
Hypotheses
  (sat_comp : forall rho sigma phi, sat rho phi -> sat (fun n => dsubst sigma (rho n)) phi)
  (ty_stage : forall xi rho' tau rho A,
    ty_ren xi (ty_dsubst rho' (ty_subst tau (ty_dsubst rho A)))
    = ty_subst (fun n => tm_ren xi (tm_dsubst rho' (tau n)))
        (ty_dsubst (fun m => dsubst rho' (rho m)) A))
  (ty_stage_up : forall xi rho' tau rho B,
    ty_ren (up_ren xi) (ty_dsubst rho' (ty_subst (up tau) (ty_dsubst rho B)))
    = ty_subst (up (fun n => tm_ren xi (tm_dsubst rho' (tau n))))
        (ty_dsubst (fun m => dsubst rho' (rho m)) B))
  (tm_stage_up : forall xi rho' tau rho t,
    tm_ren (up_ren xi) (tm_dsubst rho' (tm_subst (up tau) (tm_dsubst rho t)))
    = tm_subst (up (fun n => tm_ren xi (tm_dsubst rho' (tau n))))
        (tm_dsubst (fun m => dsubst rho' (rho m)) t))
  (ty_subst1_up : forall v sigma X, ty_subst1 v (ty_subst (up sigma) X) = ty_subst (scons v sigma) X)
  (tm_subst1_up : forall v sigma t, tm_subst1 v (tm_subst (up sigma) t) = tm_subst (scons v sigma) t)
  (ty_dsubst_subst1 : forall sigma u C,
    ty_dsubst sigma (ty_subst1 u C) = ty_subst1 (tm_dsubst sigma u) (ty_dsubst sigma C))
  (ty_subst_subst1 : forall tau u C,
    ty_subst tau (ty_subst1 u C) = ty_subst1 (tm_subst tau u) (ty_subst (up tau) C)).

(** The row's rules, the lemmas of its judgments under computable
    substitutions, and its computability at Π and Σ types and the
    lemmas of it that the proofs use. *)
Hypotheses
  (T_lam : forall phi Gamma A B t,
    wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B -> has_ty phi Gamma (lam t) (TPi A B))
  (T_pair : forall phi Gamma A B u v,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi Gamma u A ->
    has_ty phi Gamma v (ty_subst1 u B) -> has_ty phi Gamma (pair u v) (TSigma A B))
  (C_cons : forall phi Gamma A, wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ctx phi (A :: Gamma))
  (E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A)
  (E_app_beta : forall phi Gamma A B t u,
    wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B -> has_ty phi Gamma u A ->
    tm_eq phi Gamma (app (lam t) u) (tm_subst1 u t) (ty_subst1 u B))
  (tm_eq_has_ty : forall phi Gamma t u A,
    tm_eq phi Gamma t u A -> has_ty phi Gamma t A /\ has_ty phi Gamma u A)
  (has_ty_wf_ty : forall phi Gamma t A, has_ty phi Gamma t A -> wf_ty phi Gamma A)
  (wf_ty_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall A, wf_ty phi Gamma A -> wf_ty [] Delta (ty_subst tau (ty_dsubst rho A)))
  (has_ty_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall t A, has_ty phi Gamma t A ->
    has_ty [] Delta (tm_subst tau (tm_dsubst rho t)) (ty_subst tau (ty_dsubst rho A)))
  (subst_ok_up : forall phi tau Gamma Delta B,
    subst_ok phi tau Gamma Delta -> wf_ctx phi (ty_subst tau B :: Delta) ->
    subst_ok phi (up tau) (B :: Gamma) (ty_subst tau B :: Delta))
  (osub_ok : forall tau Gamma Delta, osub tau Gamma Delta -> subst_ok [] tau Gamma Delta)
  (osub_stage : forall rho tau Gamma Delta rho' xi Delta',
    osub tau (dctx rho Gamma) Delta -> ren_ok xi (dctx rho' Delta) Delta' -> wf_ctx [] Delta' ->
    osub (fun n => tm_ren xi (tm_dsubst rho' (tau n)))
      (dctx (fun m => dsubst rho' (rho m)) Gamma) Delta')
  (osub_scons : forall tau Gamma Delta B u,
    osub tau Gamma Delta -> ocomp Delta (ty_subst tau B) u -> osub (scons u tau) (B :: Gamma) Delta)
  (ocompfam_inst : forall phi Gamma A B rho tau Delta,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    ofund_ty phi Gamma A -> ofund_ty phi (A :: Gamma) B ->
    sat rho phi -> osub tau (dctx rho Gamma) Delta ->
    ocompfam Delta (ty_subst tau (ty_dsubst rho A)) (ty_subst (up tau) (ty_dsubst rho B)))
  (ocompfam_here : forall Gamma A B, ocompfam Gamma A B -> wf_ctx [] Gamma ->
    ocompty Gamma A /\ (forall a, ocomp Gamma A a -> ocompty Gamma (ty_subst1 a B)))
  (ocompty_pi : forall Gamma A B, ocompty Gamma (TPi A B) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TPi A B) /\ ocompfam Gamma A B)
  (ocomp_pi : forall Gamma A B u, ocomp Gamma (TPi A B) u <->
    has_ty [] Gamma u (TPi A B) /\
    (forall rho xi Delta, ren_ok xi (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
     forall a, ocomp Delta (ty_ren xi (ty_dsubst rho A)) a ->
     ocomp Delta (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst rho B)))
       (app (tm_ren xi (tm_dsubst rho u)) a)))
  (ocompty_sigma : forall Gamma A B, ocompty Gamma (TSigma A B) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TSigma A B) /\ ocompfam Gamma A B)
  (ocomp_pair : forall Delta A B u v,
    ocompty Delta (TSigma A B) -> ocomp Delta A u -> ocomp Delta (ty_subst1 u B) v ->
    ocomp Delta (TSigma A B) (pair u v))
  (ocomp_proj : forall Gamma A B u, ocomp Gamma (TSigma A B) u ->
    ocomp Gamma A (fst u) /\ ocomp Gamma (ty_subst1 (fst u) B) (snd u))
  (ocomp_app_here : forall Gamma A B u a,
    wf_ctx [] Gamma -> ocomp Gamma (TPi A B) u -> ocomp Gamma A a ->
    ocomp Gamma (ty_subst1 a B) (app u a))
  (ocomp_typed : forall Gamma A u, ocomp Gamma A u -> has_ty [] Gamma u A)
  (ocomp_tm_eq : forall Gamma A u v,
    ocompty Gamma A -> ocomp Gamma A u -> tm_eq [] Gamma u v A -> has_ty [] Gamma v A ->
    ocomp Gamma A v).

(** A computable substitution's target is well formed. *)
Local Lemma osub_wf tau Gamma Delta : osub tau Gamma Delta -> wf_ctx [] Delta.
Proof. rewrite osub_def; exact (@proj1 _ _). Qed.

(** * Π *)

Lemma ofund_tm_lam phi Gamma A B t :
  wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B ->
  ofund_ty phi Gamma A -> ofund_tm phi (A :: Gamma) t B ->
  ofund_tm phi Gamma (lam t) (TPi A B).
Proof.
  intros HA Ht IHA IHt; rewrite ofund_tm_def in IHt |- *.
  intros rho tau Delta Hs Hos; pose proof (osub_wf _ _ _ Hos) as HD.
  pose proof (has_ty_wf_ty _ _ _ _ Ht) as HB.
  pose proof (has_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) HD _ _ (T_lam _ _ _ _ _ HA Ht)) as Hl.
  rewrite tm_dsubst_lam, tm_subst_lam, ty_dsubst_pi, ty_subst_pi in Hl |- *.
  split.
  { apply ocompty_pi; split; [exact HD | split; [exact (has_ty_wf_ty _ _ _ _ Hl) |]].
    apply (ocompfam_inst _ _ _ _ _ _ _ HA HB IHA); [| exact Hs | exact Hos].
    rewrite ofund_ty_def; intros rho0 tau0 Delta0 Hs0 Hos0.
    exact (proj1 (IHt rho0 tau0 Delta0 Hs0 Hos0)). }
  apply ocomp_pi; split; [exact Hl |]; intros rho' xi Delta' Hxi HD' a Ha.
  pose proof (osub_stage _ _ _ _ _ _ _ Hos Hxi HD') as Hos'.
  pose proof (sat_comp _ rho' _ Hs) as Hs'.
  rewrite tm_dsubst_lam, tm_ren_lam, ty_stage_up, tm_stage_up, ty_subst1_up.
  rewrite ty_stage in Ha.
  destruct (IHt _ _ _ Hs' (osub_scons _ _ _ _ _ Hos' Ha)) as [HT Hb].
  pose proof (wf_ty_os _ _ _ _ _ Hs' (osub_ok _ _ _ Hos') HD' _ HA) as HA'.
  pose proof (has_ty_os phi (A :: Gamma) _ _ _ Hs' (subst_ok_up _ _ _ _ _ (osub_ok _ _ _ Hos')
                (C_cons _ _ _ HD' HA')) (C_cons _ _ _ HD' HA') _ _ Ht) as Ht'.
  pose proof (E_app_beta _ _ _ _ _ _ HA' Ht' (ocomp_typed _ _ _ Ha)) as Hbeta.
  rewrite tm_subst1_up, ty_subst1_up in Hbeta.
  apply ocomp_tm_eq with (tm_subst (scons a (fun n => tm_ren xi (tm_dsubst rho' (tau n))))
                            (tm_dsubst (fun m => dsubst rho' (rho m)) t));
    [exact HT | exact Hb | apply E_sym, Hbeta | exact (proj1 (tm_eq_has_ty _ _ _ _ _ Hbeta))].
Qed.

Lemma ofund_tm_app phi Gamma A B t u :
  ofund_tm phi Gamma t (TPi A B) -> ofund_tm phi Gamma u A ->
  ofund_tm phi Gamma (app t u) (ty_subst1 u B).
Proof.
  rewrite !ofund_tm_def; intros IHt IHu rho tau Delta Hs Hos; pose proof (osub_wf _ _ _ Hos) as HD.
  destruct (IHt rho tau Delta Hs Hos) as [HT Ht']; destruct (IHu rho tau Delta Hs Hos) as [_ Hu'].
  rewrite ty_dsubst_pi, ty_subst_pi in HT, Ht'; rewrite tm_dsubst_app, tm_subst_app.
  rewrite ty_dsubst_subst1, ty_subst_subst1.
  apply ocompty_pi in HT as (_ & _ & Hf).
  destruct (ocompfam_here _ _ _ Hf HD) as [_ Hf'].
  split; [exact (Hf' _ Hu') | exact (ocomp_app_here _ _ _ _ _ HD Ht' Hu')].
Qed.

(** * Σ *)

Lemma ofund_tm_pair phi Gamma A B u v :
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
  has_ty phi Gamma u A -> has_ty phi Gamma v (ty_subst1 u B) ->
  ofund_ty phi Gamma A -> ofund_ty phi (A :: Gamma) B ->
  ofund_tm phi Gamma u A -> ofund_tm phi Gamma v (ty_subst1 u B) ->
  ofund_tm phi Gamma (pair u v) (TSigma A B).
Proof.
  intros HA HB Hu Hv IHA IHB IHu IHv; rewrite ofund_tm_def in IHu, IHv |- *.
  intros rho tau Delta Hs Hos; pose proof (osub_wf _ _ _ Hos) as HD.
  pose proof (has_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) HD _ _
                (T_pair _ _ _ _ _ _ HA HB Hu Hv)) as Hp.
  pose proof (ocompfam_inst _ _ _ _ _ _ _ HA HB IHA IHB Hs Hos) as Hf.
  pose proof (proj2 (IHu rho tau Delta Hs Hos)) as Hu'.
  pose proof (proj2 (IHv rho tau Delta Hs Hos)) as Hv'.
  rewrite ty_dsubst_subst1, ty_subst_subst1 in Hv'.
  rewrite tm_dsubst_pair, tm_subst_pair, ty_dsubst_sigma, ty_subst_sigma in Hp |- *.
  assert (HT : ocompty Delta (TSigma (ty_subst tau (ty_dsubst rho A))
                                (ty_subst (up tau) (ty_dsubst rho B)))).
  { apply ocompty_sigma; split; [exact HD | split; [exact (has_ty_wf_ty _ _ _ _ Hp) | exact Hf]]. }
  split; [exact HT | exact (ocomp_pair _ _ _ _ _ HT Hu' Hv')].
Qed.

Lemma ofund_tm_fst phi Gamma A B t :
  ofund_tm phi Gamma t (TSigma A B) -> ofund_tm phi Gamma (fst t) A.
Proof.
  rewrite !ofund_tm_def; intros IHt rho tau Delta Hs Hos; pose proof (osub_wf _ _ _ Hos) as HD.
  destruct (IHt rho tau Delta Hs Hos) as [HT Ht'].
  rewrite ty_dsubst_sigma, ty_subst_sigma in HT, Ht'; rewrite tm_dsubst_fst, tm_subst_fst.
  apply ocompty_sigma in HT as (_ & _ & Hf).
  split; [exact (proj1 (ocompfam_here _ _ _ Hf HD)) | exact (proj1 (ocomp_proj _ _ _ _ Ht'))].
Qed.

Lemma ofund_tm_snd phi Gamma A B t :
  ofund_tm phi Gamma t (TSigma A B) -> ofund_tm phi Gamma (snd t) (ty_subst1 (fst t) B).
Proof.
  rewrite !ofund_tm_def; intros IHt rho tau Delta Hs Hos; pose proof (osub_wf _ _ _ Hos) as HD.
  destruct (IHt rho tau Delta Hs Hos) as [HT Ht'].
  rewrite ty_dsubst_sigma, ty_subst_sigma in HT, Ht'; rewrite tm_dsubst_snd, tm_subst_snd.
  rewrite ty_dsubst_subst1, ty_subst_subst1, tm_dsubst_fst, tm_subst_fst.
  apply ocompty_sigma in HT as (_ & _ & Hf).
  destruct (ocomp_proj _ _ _ _ Ht') as [H1 H2].
  split; [exact (proj2 (ocompfam_here _ _ _ Hf HD) _ H1) | exact H2].
Qed.

End OpenTermsPiSigma.
