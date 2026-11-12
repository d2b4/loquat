(** The term clause of the cubical rows' fundamental lemma of open terms
    for the rules of path types and of [com], generic over the terms,
    the judgments and the computability of the rows: computability at
    every instance and computable substitution ([ofund_tm]) of the
    conclusion from that of the premises, for abstractions of a
    dimension, their application and [com]. As in [OpenInstances.v],
    each lemma takes C1a's dimensions, cofibrations, entailment and
    instances, the row's syntax, judgments and computability, and the
    rules and lemmas its proof uses as arguments, every one of them in
    the order of the section below, so that a row takes a lemma as
    [gen x] with a notation [gen] that supplies them. The row's
    definitions of [kan_ok], [ocomp_on], [osub], [ofund_ty] and
    [ofund_tm], and its computations of substitution through path types,
    their terms and [com], are hypotheses that it proves by [eq_refl];
    the computability of [com] is the row's [ocomp_com].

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
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section OpenTermsPathCom.

(** C1a's dimension terms and substitutions, cofibrations, their
    substitution and entailment, and the instances that satisfy them. *)
Variables (dim cof : Type) (dvar : nat -> dim) (d0 d1 : dim)
  (dsubst : (nat -> dim) -> dim -> dim)
  (dscons : dim -> (nat -> dim) -> nat -> dim) (dup : (nat -> dim) -> nat -> dim)
  (csubst : (nat -> dim) -> cof -> cof) (cshift : cof -> cof)
  (cshift_ctx : list cof -> list cof) (entails : list cof -> cof -> Prop)
  (sat : (nat -> dim) -> list cof -> Prop).

(** The row's syntax, operations, judgments, computability and
    definitions. *)
Variables (ty tm : Type) (TPath : ty -> tm -> tm -> ty) (plam : tm -> tm)
  (papp : tm -> dim -> tm) (com : ty -> dim -> dim -> cof -> tm -> tm -> tm)
  (ty_dsubst : (nat -> dim) -> ty -> ty) (tm_dsubst : (nat -> dim) -> tm -> tm)
  (ty_subst : (nat -> tm) -> ty -> ty) (tm_subst : (nat -> tm) -> tm -> tm)
  (ty_dsubst1 : dim -> ty -> ty) (tm_dsubst1 : dim -> tm -> tm)
  (dshift_ctx : list ty -> list ty) (dlift : (nat -> tm) -> nat -> tm)
  (in_ctx : list ty -> nat -> ty -> Prop)
  (wf_ctx : list cof -> list ty -> Prop)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop)
  (subst_ok : list cof -> (nat -> tm) -> list ty -> list ty -> Prop)
  (kan_ok : list cof -> list ty -> ty -> dim -> dim -> cof -> tm -> tm -> Prop)
  (ocompty : list ty -> ty -> Prop) (ocomp : list ty -> ty -> tm -> Prop)
  (ocomp_on : cof -> list ty -> ty -> tm -> Prop)
  (osub : (nat -> tm) -> list ty -> list ty -> Prop)
  (ofund_ty : list cof -> list ty -> ty -> Prop)
  (ofund_tm : list cof -> list ty -> tm -> ty -> Prop).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** The row's definitions and computations, which the row proves by
    [eq_refl]. *)
Hypotheses
  (ty_dsubst1_def : forall r A, ty_dsubst1 r A = ty_dsubst (dscons r dvar) A)
  (ty_dsubst_path : forall sigma A a0 a1,
    ty_dsubst sigma (TPath A a0 a1)
    = TPath (ty_dsubst (dup sigma) A) (tm_dsubst sigma a0) (tm_dsubst sigma a1))
  (ty_subst_path : forall tau A a0 a1,
    ty_subst tau (TPath A a0 a1)
    = TPath (ty_subst (dlift tau) A) (tm_subst tau a0) (tm_subst tau a1))
  (tm_dsubst_plam : forall sigma t, tm_dsubst sigma (plam t) = plam (tm_dsubst (dup sigma) t))
  (tm_subst_plam : forall tau t, tm_subst tau (plam t) = plam (tm_subst (dlift tau) t))
  (tm_dsubst_papp : forall sigma t r,
    tm_dsubst sigma (papp t r) = papp (tm_dsubst sigma t) (dsubst sigma r))
  (tm_subst_papp : forall tau t r, tm_subst tau (papp t r) = papp (tm_subst tau t) r)
  (tm_dsubst_com : forall sigma A r r' a t b,
    tm_dsubst sigma (com A r r' a t b)
    = com (ty_dsubst (dup sigma) A) (dsubst sigma r) (dsubst sigma r') (csubst sigma a)
        (tm_dsubst (dup sigma) t) (tm_dsubst sigma b))
  (tm_subst_com : forall tau A r r' a t b,
    tm_subst tau (com A r r' a t b)
    = com (ty_subst (dlift tau) A) r r' a (tm_subst (dlift tau) t) (tm_subst tau b))
  (kan_ok_def : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b =
    (wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
     has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
     has_ty phi Gamma b (ty_dsubst1 r A) /\
     tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A)))
  (ocomp_on_def : forall a Gamma A t, ocomp_on a Gamma A t =
    (forall rho, entails [] (csubst rho a) ->
     ocomp (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho t)))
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
  (sat_up : forall rho phi, sat rho phi -> sat (dup rho) (cshift_ctx phi))
  (sat_comp : forall rho sigma phi, sat rho phi -> sat (fun n => dsubst sigma (rho n)) phi)
  (sat_cons : forall rho phi a, sat rho phi -> entails [] (csubst rho a) -> sat rho (a :: phi))
  (csubst_comp : forall sigma tau a,
    csubst sigma (csubst tau a) = csubst (fun n => dsubst sigma (tau n)) a)
  (csubst_up_shift : forall sigma a, csubst (dup sigma) (cshift a) = cshift (csubst sigma a)).

(** The row's laws of substitution and of its instances under a binder
    of a dimension. *)
Hypotheses
  (dctx_id : forall Gamma, dctx dvar Gamma = Gamma)
  (dctx_comp : forall sigma tau Gamma,
    dctx tau (dctx sigma Gamma) = dctx (fun n => dsubst tau (sigma n)) Gamma)
  (dshift_ctx_dsubst : forall sigma Gamma,
    dshift_ctx (dctx sigma Gamma) = dctx (dup sigma) (dshift_ctx Gamma))
  (dshift_ctx_dsubst1 : forall r Gamma, dctx (dscons r dvar) (dshift_ctx Gamma) = Gamma)
  (ty_dsubst_comp : forall A sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A)
  (tm_dsubst_comp : forall t sigma tau,
    tm_dsubst sigma (tm_dsubst tau t) = tm_dsubst (fun n => dsubst sigma (tau n)) t)
  (tm_dsubst_id : forall t, tm_dsubst dvar t = t)
  (ty_dsubst_subst : forall A sigma tau,
    ty_dsubst sigma (ty_subst tau A) = ty_subst (fun n => tm_dsubst sigma (tau n)) (ty_dsubst sigma A))
  (tm_dsubst_subst : forall t sigma tau,
    tm_dsubst sigma (tm_subst tau t) = tm_subst (fun n => tm_dsubst sigma (tau n)) (tm_dsubst sigma t))
  (ty_dsubst_dsubst1 : forall sigma r A,
    ty_dsubst sigma (ty_dsubst1 r A) = ty_dsubst1 (dsubst sigma r) (ty_dsubst (dup sigma) A))
  (ty_subst_dsubst1 : forall tau r A,
    ty_subst tau (ty_dsubst1 r A) = ty_dsubst1 r (ty_subst (dlift tau) A))
  (ty_binder_inst : forall r rho' tau rho A,
    ty_dsubst (dscons r rho') (ty_subst (dlift tau) (ty_dsubst (dup rho) A))
    = ty_subst (fun n => tm_dsubst rho' (tau n))
        (ty_dsubst (dscons r (fun m => dsubst rho' (rho m))) A))
  (tm_binder_inst : forall r rho' tau rho t,
    tm_dsubst (dscons r rho') (tm_subst (dlift tau) (tm_dsubst (dup rho) t))
    = tm_subst (fun n => tm_dsubst rho' (tau n))
        (tm_dsubst (dscons r (fun m => dsubst rho' (rho m))) t))
  (binder_inst : forall phi Gamma rho tau Delta rho' r,
    sat rho phi -> osub tau (dctx rho Gamma) Delta ->
    sat (dscons r (fun m => dsubst rho' (rho m))) (cshift_ctx phi) /\
    osub (fun n => tm_dsubst rho' (tau n))
      (dctx (dscons r (fun m => dsubst rho' (rho m))) (dshift_ctx Gamma)) (dctx rho' Delta)).

(** The row's rules, the lemmas of its judgments under computable
    substitutions, and its computability at path types and of [com] and
    the lemmas of it that the proofs use. *)
Hypotheses
  (T_plam : forall phi Gamma A t a0 a1,
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
    tm_eq phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) ->
    tm_eq phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A) ->
    has_ty phi Gamma (plam t) (TPath A a0 a1))
  (has_ty_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall t A, has_ty phi Gamma t A ->
    has_ty [] Delta (tm_subst tau (tm_dsubst rho t)) (ty_subst tau (ty_dsubst rho A)))
  (osub_ok : forall tau Gamma Delta, osub tau Gamma Delta -> subst_ok [] tau Gamma Delta)
  (osub_dlift : forall tau Gamma Delta,
    osub tau Gamma Delta -> osub (dlift tau) (dshift_ctx Gamma) (dshift_ctx Delta))
  (osub_dsubst : forall sigma tau Gamma Delta,
    osub tau Gamma Delta ->
    osub (fun n => tm_dsubst sigma (tau n)) (dctx sigma Gamma) (dctx sigma Delta))
  (kan_ok_inst_ctx : forall phi Gamma A r r' a t b rho,
    kan_ok phi Gamma A r r' a t b -> sat rho phi ->
    kan_ok [] (dctx rho Gamma) (ty_dsubst (dup rho) A) (dsubst rho r) (dsubst rho r')
      (csubst rho a) (tm_dsubst (dup rho) t) (tm_dsubst rho b))
  (kan_ok_subst : forall Gamma Delta tau A r r' a t b,
    kan_ok [] Gamma A r r' a t b -> subst_ok [] tau Gamma Delta -> wf_ctx [] Delta ->
    kan_ok [] Delta (ty_subst (dlift tau) A) r r' a (tm_subst (dlift tau) t) (tm_subst tau b))
  (ocompty_path : forall Gamma B a0 a1, ocompty Gamma (TPath B a0 a1) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TPath B a0 a1) /\
    (forall rho r, ocompty (dctx rho Gamma) (ty_dsubst (dscons r rho) B)) /\
    ocomp Gamma (ty_dsubst1 d0 B) a0 /\ ocomp Gamma (ty_dsubst1 d1 B) a1)
  (ocomp_path : forall Gamma B a0 a1 u, ocomp Gamma (TPath B a0 a1) u <->
    has_ty [] Gamma u (TPath B a0 a1) /\
    (forall rho r,
     ocomp (dctx rho Gamma) (ty_dsubst (dscons r rho) B) (papp (tm_dsubst rho u) r)))
  (ocomp_plam : forall Delta A a0 a1 t,
    wf_ctx [] Delta -> has_ty [] Delta (plam t) (TPath A a0 a1) ->
    (forall rho r,
     ocompty (dctx rho Delta) (ty_dsubst (dscons r rho) A) /\
     ocomp (dctx rho Delta) (ty_dsubst (dscons r rho) A) (tm_dsubst (dscons r rho) t)) ->
    ocompty Delta (TPath A a0 a1) /\ ocomp Delta (TPath A a0 a1) (plam t))
  (ocompty_dsubst : forall sigma Gamma A,
    ocompty Gamma A -> ocompty (dctx sigma Gamma) (ty_dsubst sigma A))
  (ocomp_com : forall Gamma A r r' a t b,
    wf_ctx [] Gamma -> kan_ok [] Gamma A r r' a t b -> ocompty (dshift_ctx Gamma) A ->
    ocomp_on (cshift a) (dshift_ctx Gamma) A t -> ocomp Gamma (ty_dsubst1 r A) b ->
    ocomp Gamma (ty_dsubst1 r' A) (com A r r' a t b)).

(** A computable substitution's target is well formed. *)
Local Lemma osub_wf tau Gamma Delta : osub tau Gamma Delta -> wf_ctx [] Delta.
Proof. rewrite osub_def; exact (@proj1 _ _). Qed.

(** * Paths *)

Lemma ofund_tm_plam phi Gamma A t a0 a1 :
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
  tm_eq phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) ->
  tm_eq phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A) ->
  ofund_tm (cshift_ctx phi) (dshift_ctx Gamma) t A ->
  ofund_tm phi Gamma (plam t) (TPath A a0 a1).
Proof.
  rewrite !ofund_tm_def; intros Ht H0 H1 IHt rho tau Delta Hs Hos.
  pose proof (osub_wf _ _ _ Hos) as HD.
  pose proof (has_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) HD _ _
                (T_plam _ _ _ _ _ _ Ht H0 H1)) as Hp.
  rewrite tm_dsubst_plam, tm_subst_plam, ty_dsubst_path, ty_subst_path in Hp |- *.
  apply (ocomp_plam _ _ _ _ _ HD Hp); intros rho' r.
  destruct (binder_inst phi Gamma rho tau Delta rho' r Hs Hos) as [Hs' Hos'].
  destruct (IHt _ _ _ Hs' Hos') as [HT Hb].
  rewrite <- ty_binder_inst in HT, Hb; rewrite <- tm_binder_inst in Hb.
  split; [exact HT | exact Hb].
Qed.

Lemma ofund_tm_papp phi Gamma A a0 a1 t r :
  ofund_tm phi Gamma t (TPath A a0 a1) -> ofund_tm phi Gamma (papp t r) (ty_dsubst1 r A).
Proof.
  rewrite !ofund_tm_def; intros IHt rho tau Delta Hs Hos.
  destruct (IHt rho tau Delta Hs Hos) as [HT Ht']; rewrite ty_dsubst_path, ty_subst_path in HT, Ht'.
  apply ocompty_path in HT as (_ & _ & HL & _); rewrite ocomp_path in Ht'.
  destruct Ht' as [_ Ht']; specialize (Ht' dvar (dsubst rho r)); specialize (HL dvar (dsubst rho r)).
  rewrite dctx_id, tm_dsubst_id in Ht'; rewrite dctx_id in HL.
  rewrite ty_dsubst_dsubst1, ty_subst_dsubst1, tm_dsubst_papp, tm_subst_papp, ty_dsubst1_def.
  split; [exact HL | exact Ht'].
Qed.

(** * Composition *)

Lemma ofund_tm_com phi Gamma A r r' a t b :
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  has_ty phi Gamma b (ty_dsubst1 r A) ->
  tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  ofund_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  ofund_tm (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  ofund_tm phi Gamma b (ty_dsubst1 r A) ->
  ofund_tm phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
Proof.
  rewrite ofund_ty_def, !ofund_tm_def; intros HA Ht Hb Htb IHA IHt IHb rho tau Delta Hs Hos.
  pose proof (osub_wf _ _ _ Hos) as HD.
  assert (HK0 : kan_ok phi Gamma A r r' a t b)
    by (rewrite kan_ok_def; exact (conj HA (conj Ht (conj Hb Htb)))).
  pose proof (kan_ok_subst _ _ _ _ _ _ _ _ _ (kan_ok_inst_ctx _ _ _ _ _ _ _ _ rho HK0 Hs)
    (osub_ok _ _ _ Hos) HD) as HK.
  pose proof (osub_dlift _ _ _ Hos) as Hos'; rewrite dshift_ctx_dsubst in Hos'.
  pose proof (IHA _ _ _ (sat_up _ _ Hs) Hos') as HL.
  rewrite tm_dsubst_com, tm_subst_com, ty_dsubst_dsubst1, ty_subst_dsubst1.
  split.
  { pose proof (ocompty_dsubst (dscons (dsubst rho r') dvar) _ _ HL) as H.
    rewrite dshift_ctx_dsubst1 in H; rewrite ty_dsubst1_def; exact H. }
  apply ocomp_com; [exact HD | exact HK | exact HL | | ].
  - rewrite ocomp_on_def; intros theta Hth.
    rewrite ty_dsubst_subst, ty_dsubst_comp, tm_dsubst_subst, tm_dsubst_comp.
    refine (proj2 (IHt _ _ _ _ _)).
    + apply sat_cons; [exact (sat_comp _ _ _ (sat_up _ _ Hs)) |].
      rewrite <- csubst_comp, csubst_up_shift; exact Hth.
    + rewrite <- dctx_comp; exact (osub_dsubst theta _ _ _ Hos').
  - pose proof (proj2 (IHb rho tau Delta Hs Hos)) as H.
    rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in H; exact H.
Qed.

End OpenTermsPathCom.
