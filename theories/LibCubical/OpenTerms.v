(** The term clause of the cubical rows' fundamental lemma of open terms,
    rule by rule, for the formation of path types, variables,
    conversion and systems, generic over the terms, the judgments and
    the computability of the rows: computability at every instance and
    computable substitution ([ofund_tm], [ofund_ty]) of the conclusion
    from that of the premises; and the closure of [ofund_tm] under
    equality of terms, which gives the clause for an equality of terms
    from either side. [OpenTermsBool.v] has the rules of booleans. As
    in [OpenInstances.v], each lemma takes C1a's dimensions and
    cofibrations, the row's syntax, judgments and computability, and the
    rules and lemmas its proof uses as arguments, every one of them in
    the order of the section below, so that a row takes a lemma as
    [gen x] with a notation [gen] that supplies them. The row's
    definitions of [osub], [ofund_ty] and [ofund_tm], and its
    computations of substitution through path types, variables and
    systems, are hypotheses that it proves by [eq_refl].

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

Section OpenTerms.

(** C1a's dimension terms and substitutions, cofibrations, their
    substitution and entailment, and the instances that satisfy them. *)
Variables (dim cof : Type) (d0 d1 : dim)
  (dsubst : (nat -> dim) -> dim -> dim)
  (dscons : dim -> (nat -> dim) -> nat -> dim) (dup : (nat -> dim) -> nat -> dim)
  (csubst : (nat -> dim) -> cof -> cof) (cshift_ctx : list cof -> list cof)
  (cbot : cof) (cor : cof -> cof -> cof) (entails : list cof -> cof -> Prop)
  (sat : (nat -> dim) -> list cof -> Prop).

(** The row's syntax, operations, judgments, computability and
    definitions. *)
Variables (ty tm : Type) (var : nat -> tm) (tsplit : cof -> tm -> cof -> tm -> tm)
  (TPath : ty -> tm -> tm -> ty)
  (ty_dsubst : (nat -> dim) -> ty -> ty) (tm_dsubst : (nat -> dim) -> tm -> tm)
  (ty_subst : (nat -> tm) -> ty -> ty) (tm_subst : (nat -> tm) -> tm -> tm)
  (ty_dsubst1 : dim -> ty -> ty) (dshift_ctx : list ty -> list ty)
  (dlift : (nat -> tm) -> nat -> tm)
  (in_ctx : list ty -> nat -> ty -> Prop)
  (wf_ctx : list cof -> list ty -> Prop)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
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
  (dsubst_d0 : forall sigma, dsubst sigma d0 = d0)
  (dsubst_d1 : forall sigma, dsubst sigma d1 = d1)
  (csubst_cbot : forall sigma, csubst sigma cbot = cbot)
  (csubst_cor : forall sigma a b, csubst sigma (cor a b) = cor (csubst sigma a) (csubst sigma b))
  (ty_dsubst_path : forall sigma A a0 a1,
    ty_dsubst sigma (TPath A a0 a1)
    = TPath (ty_dsubst (dup sigma) A) (tm_dsubst sigma a0) (tm_dsubst sigma a1))
  (ty_subst_path : forall tau A a0 a1,
    ty_subst tau (TPath A a0 a1)
    = TPath (ty_subst (dlift tau) A) (tm_subst tau a0) (tm_subst tau a1))
  (tm_dsubst_var : forall sigma n, tm_dsubst sigma (var n) = var n)
  (tm_subst_var : forall tau n, tm_subst tau (var n) = tau n)
  (tm_dsubst_split : forall sigma a t b u,
    tm_dsubst sigma (tsplit a t b u)
    = tsplit (csubst sigma a) (tm_dsubst sigma t) (csubst sigma b) (tm_dsubst sigma u))
  (tm_subst_split : forall tau a t b u,
    tm_subst tau (tsplit a t b u) = tsplit a (tm_subst tau t) b (tm_subst tau u))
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

(** C1a's laws of entailment and instances. *)
Hypotheses
  (consistent : ~ entails [] cbot)
  (entails_nil_or : forall a b, entails [] (cor a b) -> entails [] a \/ entails [] b)
  (sat_entails : forall rho phi a, sat rho phi -> entails phi a -> entails [] (csubst rho a))
  (sat_cons : forall rho phi a, sat rho phi -> entails [] (csubst rho a) -> sat rho (a :: phi)).

(** The row's laws of substitution and of its instances under a
    binder of a dimension. *)
Hypotheses
  (ty_dsubst_dsubst1 : forall sigma r A,
    ty_dsubst sigma (ty_dsubst1 r A) = ty_dsubst1 (dsubst sigma r) (ty_dsubst (dup sigma) A))
  (ty_subst_dsubst1 : forall tau r A,
    ty_subst tau (ty_dsubst1 r A) = ty_dsubst1 r (ty_subst (dlift tau) A))
  (ty_binder_inst : forall r rho' tau rho A,
    ty_dsubst (dscons r rho') (ty_subst (dlift tau) (ty_dsubst (dup rho) A))
    = ty_subst (fun n => tm_dsubst rho' (tau n))
        (ty_dsubst (dscons r (fun m => dsubst rho' (rho m))) A))
  (binder_inst : forall phi Gamma rho tau Delta rho' r,
    sat rho phi -> osub tau (dctx rho Gamma) Delta ->
    sat (dscons r (fun m => dsubst rho' (rho m))) (cshift_ctx phi) /\
    osub (fun n => tm_dsubst rho' (tau n))
      (dctx (dscons r (fun m => dsubst rho' (rho m))) (dshift_ctx Gamma)) (dctx rho' Delta))
  (in_ctx_dsubst : forall sigma Gamma n A,
    in_ctx Gamma n A -> in_ctx (dctx sigma Gamma) n (ty_dsubst sigma A)).

(** The row's rules, the lemmas of its judgments under computable
    substitutions, and the lemmas of its computability that the proofs
    use. *)
Hypotheses
  (W_path : forall phi Gamma A a0 a1,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty phi Gamma a0 (ty_dsubst1 d0 A) -> has_ty phi Gamma a1 (ty_dsubst1 d1 A) ->
    wf_ty phi Gamma (TPath A a0 a1))
  (E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A)
  (E_split_l : forall phi Gamma A a t b u,
    has_ty phi Gamma (tsplit a t b u) A -> entails phi a -> tm_eq phi Gamma (tsplit a t b u) t A)
  (E_split_r : forall phi Gamma A a t b u,
    has_ty phi Gamma (tsplit a t b u) A -> entails phi b -> tm_eq phi Gamma (tsplit a t b u) u A)
  (tm_eq_has_ty : forall phi Gamma t u A,
    tm_eq phi Gamma t u A -> has_ty phi Gamma t A /\ has_ty phi Gamma u A)
  (wf_ty_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall A, wf_ty phi Gamma A -> wf_ty [] Delta (ty_subst tau (ty_dsubst rho A)))
  (ty_eq_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall A B, ty_eq phi Gamma A B ->
    ty_eq [] Delta (ty_subst tau (ty_dsubst rho A)) (ty_subst tau (ty_dsubst rho B)))
  (tm_eq_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall t u A, tm_eq phi Gamma t u A ->
    tm_eq [] Delta (tm_subst tau (tm_dsubst rho t)) (tm_subst tau (tm_dsubst rho u))
      (ty_subst tau (ty_dsubst rho A)))
  (has_ty_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall t A, has_ty phi Gamma t A ->
    has_ty [] Delta (tm_subst tau (tm_dsubst rho t)) (ty_subst tau (ty_dsubst rho A)))
  (osub_ok : forall tau Gamma Delta, osub tau Gamma Delta -> subst_ok [] tau Gamma Delta)
  (ocompty_path : forall Gamma B a0 a1, ocompty Gamma (TPath B a0 a1) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TPath B a0 a1) /\
    (forall rho r, ocompty (dctx rho Gamma) (ty_dsubst (dscons r rho) B)) /\
    ocomp Gamma (ty_dsubst1 d0 B) a0 /\ ocomp Gamma (ty_dsubst1 d1 B) a1)
  (ocomp_conv : forall Gamma A B u,
    wf_ctx [] Gamma -> ty_eq [] Gamma A B -> ocomp Gamma A u -> ocomp Gamma B u)
  (ocomp_tm_eq : forall Gamma A u v,
    ocompty Gamma A -> ocomp Gamma A u -> tm_eq [] Gamma u v A -> has_ty [] Gamma v A ->
    ocomp Gamma A v).

(** A computable substitution's target is well formed. *)
Local Lemma osub_wf tau Gamma Delta : osub tau Gamma Delta -> wf_ctx [] Delta.
Proof. rewrite osub_def; exact (@proj1 _ _). Qed.

(** * Formation *)

Lemma ofund_ty_path phi Gamma A a0 a1 :
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  has_ty phi Gamma a0 (ty_dsubst1 d0 A) -> has_ty phi Gamma a1 (ty_dsubst1 d1 A) ->
  ofund_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  ofund_tm phi Gamma a0 (ty_dsubst1 d0 A) -> ofund_tm phi Gamma a1 (ty_dsubst1 d1 A) ->
  ofund_ty phi Gamma (TPath A a0 a1).
Proof.
  intros HA Ha0 Ha1 IHA IHa0 IHa1; rewrite ofund_ty_def in IHA |- *.
  rewrite ofund_tm_def in IHa0, IHa1; intros rho tau Delta Hs Hos.
  pose proof (osub_wf _ _ _ Hos) as HD.
  pose proof (wf_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) HD _
                (W_path _ _ _ _ _ HA Ha0 Ha1)) as Hw.
  pose proof (proj2 (IHa0 rho tau Delta Hs Hos)) as H0.
  pose proof (proj2 (IHa1 rho tau Delta Hs Hos)) as H1.
  rewrite ty_dsubst_dsubst1, ty_subst_dsubst1, dsubst_d0 in H0.
  rewrite ty_dsubst_dsubst1, ty_subst_dsubst1, dsubst_d1 in H1.
  rewrite ty_dsubst_path, ty_subst_path in Hw |- *; apply ocompty_path.
  split; [exact HD | split; [exact Hw | split; [| split; [exact H0 | exact H1]]]].
  intros rho' r; rewrite ty_binder_inst.
  destruct (binder_inst phi Gamma rho tau Delta rho' r Hs Hos) as [Hs' Hos'].
  exact (IHA _ _ _ Hs' Hos').
Qed.

(** * Variables and conversion *)

Lemma ofund_tm_var phi Gamma n A :
  in_ctx Gamma n A -> ofund_ty phi Gamma A -> ofund_tm phi Gamma (var n) A.
Proof.
  rewrite ofund_ty_def, ofund_tm_def; intros Hn IHA rho tau Delta Hs Hos.
  rewrite tm_dsubst_var, tm_subst_var.
  split; [exact (IHA _ _ _ Hs Hos) |].
  rewrite osub_def in Hos; exact (proj2 Hos n _ (in_ctx_dsubst _ _ _ _ Hn)).
Qed.

Lemma ofund_tm_conv phi Gamma t A B :
  ty_eq phi Gamma A B -> ofund_ty phi Gamma B -> ofund_tm phi Gamma t A -> ofund_tm phi Gamma t B.
Proof.
  rewrite ofund_ty_def, !ofund_tm_def; intros HAB IHB IHt rho tau Delta Hs Hos.
  pose proof (osub_wf _ _ _ Hos) as HD.
  pose proof (ty_eq_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) HD _ _ HAB) as HAB'.
  split; [exact (IHB _ _ _ Hs Hos) |].
  exact (ocomp_conv _ _ _ _ HD HAB' (proj2 (IHt _ _ _ Hs Hos))).
Qed.

(** The term clause passes along an equality of terms. *)
Lemma ofund_tm_eq phi Gamma t u A :
  tm_eq phi Gamma t u A -> ofund_tm phi Gamma t A -> ofund_tm phi Gamma u A.
Proof.
  rewrite !ofund_tm_def; intros E IHt rho tau Delta Hs Hos.
  pose proof (osub_wf _ _ _ Hos) as HD.
  destruct (IHt _ _ _ Hs Hos) as [HT Ht].
  split; [exact HT |].
  apply (ocomp_tm_eq _ _ _ _ HT Ht);
    [exact (tm_eq_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) HD _ _ _ E) |].
  exact (has_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) HD _ _
           (proj2 (tm_eq_has_ty _ _ _ _ _ E))).
Qed.

(** * Cofibrations *)

(** Where the empty cofibration holds, every term is computable; the
    rows state it for [abort]. *)
Lemma ofund_tm_abort phi Gamma t A : entails phi cbot -> ofund_tm phi Gamma t A.
Proof.
  rewrite ofund_tm_def; intros Hbot rho tau Delta Hs _; exfalso.
  pose proof (sat_entails _ _ _ Hs Hbot) as H; rewrite csubst_cbot in H.
  exact (consistent H).
Qed.

Lemma ofund_tm_split phi Gamma A a t b u :
  entails phi (cor a b) -> has_ty phi Gamma (tsplit a t b u) A ->
  ofund_ty phi Gamma A -> ofund_tm (a :: phi) Gamma t A -> ofund_tm (b :: phi) Gamma u A ->
  ofund_tm phi Gamma (tsplit a t b u) A.
Proof.
  rewrite ofund_ty_def, !ofund_tm_def; intros Hab Hsp IHA IHt IHu rho tau Delta Hs Hos.
  pose proof (osub_wf _ _ _ Hos) as HD.
  pose proof (has_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) HD _ _ Hsp) as Hsp'.
  pose proof (IHA rho tau Delta Hs Hos) as HT.
  split; [exact HT |].
  rewrite tm_dsubst_split, tm_subst_split in Hsp' |- *.
  pose proof (sat_entails _ _ _ Hs Hab) as Hor; rewrite csubst_cor in Hor.
  destruct (entails_nil_or _ _ Hor) as [Ha | Hb].
  - apply ocomp_tm_eq with (tm_subst tau (tm_dsubst rho t));
      [exact HT | exact (proj2 (IHt _ _ _ (sat_cons _ _ _ Hs Ha) Hos)) | | exact Hsp'].
    apply E_sym, E_split_l; [exact Hsp' | exact Ha].
  - apply ocomp_tm_eq with (tm_subst tau (tm_dsubst rho u));
      [exact HT | exact (proj2 (IHu _ _ _ (sat_cons _ _ _ Hs Hb) Hos)) | | exact Hsp'].
    apply E_sym, E_split_r; [exact Hsp' | exact Hb].
Qed.

End OpenTerms.
