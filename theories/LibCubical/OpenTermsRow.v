(** The term clause of the cubical rows' fundamental lemma of open
    terms, rule by rule, for the formation of booleans and path types,
    variables, booleans, conversion and systems, generic over the terms,
    the judgments and the computability: computability at every instance
    and computable substitution ([ofund_tm], [ofund_ty]) of the
    conclusion from that of the premises; and the closure of [ofund_tm]
    under equality of terms, which gives the clause for an equality of
    terms from either side. A module type [OpenTermsJudgments] holds
    C1a's dimensions, cofibrations and instances, the row's syntax,
    judgments, computability and definitions, its computations of
    substitution through path types, variables, systems, booleans and
    [if], as laws, and the laws, rules and lemmas the proofs use; a
    functor [Make] over it proves the theorems. A rung's
    `RowOpenTerms.v` gives the fields, and its `OpenTerms.v` includes
    [Make] at that row.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's and C3's [OpenTerms.v] (CartesianGlue,
    CartesianCircle), written after C1c's [OpenFundamental.v]
    (CartesianPiSigma), and through it Huber, Canonicity for Cubical
    Type Theory, arXiv 1607.04156v2, Theorem 4.3 (Soundness, p. 17),
    whose [Γ ⊨ a : A] includes the computability of [A] (Remark 4.2
    (5), p. 17).
    Theorem 4.3's [Γ ⊨ J] (Definition 4.1, p. 16) relates the images
    under two substitutions forced equal; the clause here is unary, at
    one computable substitution. Folded from two section files of the
    shared library, `OpenTerms.v` and `OpenTermsBool.v`, into this
    functor on 2026-11-13 (owner decision of that day, decisions.md);
    the module type and functor follow the reuse pilot
    (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** C1a's dimensions, cofibrations and instances, the row's syntax,
    judgments, computability and definitions, and the laws, rules and
    lemmas the proofs of [Make] use. *)
Module Type OpenTermsJudgments.
  (** C1a's dimension terms and substitutions, cofibrations, their
      substitution and entailment, and the instances that satisfy them. *)
  Parameter Inline dim cof : Type.
  Parameter Inline d0 d1 : dim.
  Parameter Inline dsubst : (nat -> dim) -> dim -> dim.
  Parameter Inline dscons : dim -> (nat -> dim) -> nat -> dim.
  Parameter Inline dup : (nat -> dim) -> nat -> dim.
  Parameter Inline csubst : (nat -> dim) -> cof -> cof.
  Parameter Inline cshift_ctx : list cof -> list cof.
  Parameter Inline cbot : cof.
  Parameter Inline cor : cof -> cof -> cof.
  Parameter Inline entails : list cof -> cof -> Prop.
  Parameter Inline sat : (nat -> dim) -> list cof -> Prop.

  (** The row's syntax, operations, judgments, computability and
      definitions. *)
  Parameter Inline ty tm : Type.
  Parameter Inline var : nat -> tm.
  Parameter Inline tsplit : cof -> tm -> cof -> tm -> tm.
  Parameter Inline TPath : ty -> tm -> tm -> ty.
  Parameter Inline ty_dsubst : (nat -> dim) -> ty -> ty.
  Parameter Inline tm_dsubst : (nat -> dim) -> tm -> tm.
  Parameter Inline ty_subst : (nat -> tm) -> ty -> ty.
  Parameter Inline tm_subst : (nat -> tm) -> tm -> tm.
  Parameter Inline ty_dsubst1 : dim -> ty -> ty.
  Parameter Inline dshift_ctx : list ty -> list ty.
  Parameter Inline dlift : (nat -> tm) -> nat -> tm.
  Parameter Inline in_ctx : list ty -> nat -> ty -> Prop.
  Parameter Inline wf_ctx : list cof -> list ty -> Prop.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline ty_eq : list cof -> list ty -> ty -> ty -> Prop.
  Parameter Inline tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop.
  Parameter Inline subst_ok : list cof -> (nat -> tm) -> list ty -> list ty -> Prop.
  Parameter Inline ocompty : list ty -> ty -> Prop.
  Parameter Inline ocomp : list ty -> ty -> tm -> Prop.
  Parameter Inline osub : (nat -> tm) -> list ty -> list ty -> Prop.
  Parameter Inline ofund_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline ofund_tm : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline TBool : ty.
  Parameter Inline ttrue tfalse : tm.
  Parameter Inline tif : ty -> tm -> tm -> tm -> tm.
  Parameter Inline tm_ren : (nat -> nat) -> tm -> tm.
  Parameter Inline ty_subst1 : tm -> ty -> ty.
  Parameter Inline up : (nat -> tm) -> nat -> tm.
  Parameter Inline scons : tm -> (nat -> tm) -> nat -> tm.
  Parameter Inline nf_bool : tm -> Prop.

  (** The row's contexts under a substitution of dimensions. *)
  Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

  (** C1a's and the row's definitions and computations, which the row
      proves by [eq_refl]. *)
  Parameter Inline dsubst_d0 : forall sigma, dsubst sigma d0 = d0.
  Parameter Inline dsubst_d1 : forall sigma, dsubst sigma d1 = d1.
  Parameter Inline csubst_cbot : forall sigma, csubst sigma cbot = cbot.
  Parameter Inline csubst_cor : forall sigma a b,
    csubst sigma (cor a b) = cor (csubst sigma a) (csubst sigma b).
  Parameter Inline ty_dsubst_path : forall sigma A a0 a1,
    ty_dsubst sigma (TPath A a0 a1)
    = TPath (ty_dsubst (dup sigma) A) (tm_dsubst sigma a0) (tm_dsubst sigma a1).
  Parameter Inline ty_subst_path : forall tau A a0 a1,
    ty_subst tau (TPath A a0 a1)
    = TPath (ty_subst (dlift tau) A) (tm_subst tau a0) (tm_subst tau a1).
  Parameter Inline tm_dsubst_var : forall sigma n, tm_dsubst sigma (var n) = var n.
  Parameter Inline tm_subst_var : forall tau n, tm_subst tau (var n) = tau n.
  Parameter Inline tm_dsubst_split : forall sigma a t b u,
    tm_dsubst sigma (tsplit a t b u)
    = tsplit (csubst sigma a) (tm_dsubst sigma t) (csubst sigma b) (tm_dsubst sigma u).
  Parameter Inline tm_subst_split : forall tau a t b u,
    tm_subst tau (tsplit a t b u) = tsplit a (tm_subst tau t) b (tm_subst tau u).
  Parameter Inline osub_def : forall tau Gamma Delta, osub tau Gamma Delta =
    (wf_ctx [] Delta /\
     forall n A, in_ctx Gamma n A -> ocomp Delta (ty_subst tau A) (tau n)).
  Parameter Inline ofund_ty_def : forall phi Gamma A, ofund_ty phi Gamma A =
    forall rho tau Delta, sat rho phi -> osub tau (dctx rho Gamma) Delta ->
    ocompty Delta (ty_subst tau (ty_dsubst rho A)).
  Parameter Inline ofund_tm_def : forall phi Gamma t A, ofund_tm phi Gamma t A =
    forall rho tau Delta, sat rho phi -> osub tau (dctx rho Gamma) Delta ->
    ocompty Delta (ty_subst tau (ty_dsubst rho A)) /\
    ocomp Delta (ty_subst tau (ty_dsubst rho A)) (tm_subst tau (tm_dsubst rho t)).
  Parameter Inline ty_dsubst_bool : forall sigma, ty_dsubst sigma TBool = TBool.
  Parameter Inline ty_subst_bool : forall tau, ty_subst tau TBool = TBool.
  Parameter Inline tm_dsubst_true : forall sigma, tm_dsubst sigma ttrue = ttrue.
  Parameter Inline tm_subst_true : forall tau, tm_subst tau ttrue = ttrue.
  Parameter Inline tm_dsubst_false : forall sigma, tm_dsubst sigma tfalse = tfalse.
  Parameter Inline tm_subst_false : forall tau, tm_subst tau tfalse = tfalse.
  Parameter Inline tm_dsubst_if : forall sigma C u v1 v2,
    tm_dsubst sigma (tif C u v1 v2)
    = tif (ty_dsubst sigma C) (tm_dsubst sigma u) (tm_dsubst sigma v1) (tm_dsubst sigma v2).
  Parameter Inline tm_subst_if : forall tau C u v1 v2,
    tm_subst tau (tif C u v1 v2)
    = tif (ty_subst (up tau) C) (tm_subst tau u) (tm_subst tau v1) (tm_subst tau v2).
  Parameter Inline up_0 : forall tau, up tau 0 = var 0.
  Parameter Inline up_S : forall tau n, up tau (S n) = tm_ren S (tau n).

  (** C1a's laws of entailment and instances. *)
  Parameter Inline consistent : ~ entails [] cbot.
  Parameter Inline entails_nil_or : forall a b,
    entails [] (cor a b) -> entails [] a \/ entails [] b.
  Parameter Inline sat_entails : forall rho phi a,
    sat rho phi -> entails phi a -> entails [] (csubst rho a).
  Parameter Inline sat_cons : forall rho phi a,
    sat rho phi -> entails [] (csubst rho a) -> sat rho (a :: phi).
  Parameter Inline sat_comp : forall rho sigma phi,
    sat rho phi -> sat (fun n => dsubst sigma (rho n)) phi.

  (** The row's laws of substitution and of its instances under a
      binder of a dimension. *)
  Parameter Inline ty_dsubst_dsubst1 : forall sigma r A,
    ty_dsubst sigma (ty_dsubst1 r A) = ty_dsubst1 (dsubst sigma r) (ty_dsubst (dup sigma) A).
  Parameter Inline ty_subst_dsubst1 : forall tau r A,
    ty_subst tau (ty_dsubst1 r A) = ty_dsubst1 r (ty_subst (dlift tau) A).
  Parameter Inline ty_binder_inst : forall r rho' tau rho A,
    ty_dsubst (dscons r rho') (ty_subst (dlift tau) (ty_dsubst (dup rho) A))
    = ty_subst (fun n => tm_dsubst rho' (tau n))
        (ty_dsubst (dscons r (fun m => dsubst rho' (rho m))) A).
  Parameter Inline binder_inst : forall phi Gamma rho tau Delta rho' r,
    sat rho phi -> osub tau (dctx rho Gamma) Delta ->
    sat (dscons r (fun m => dsubst rho' (rho m))) (cshift_ctx phi) /\
    osub (fun n => tm_dsubst rho' (tau n))
      (dctx (dscons r (fun m => dsubst rho' (rho m))) (dshift_ctx Gamma)) (dctx rho' Delta).
  Parameter Inline in_ctx_dsubst : forall sigma Gamma n A,
    in_ctx Gamma n A -> in_ctx (dctx sigma Gamma) n (ty_dsubst sigma A).
  Parameter Inline dctx_comp : forall sigma tau Gamma,
    dctx tau (dctx sigma Gamma) = dctx (fun n => dsubst tau (sigma n)) Gamma.
  Parameter Inline ty_dsubst_comp : forall A sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A.
  Parameter Inline ty_dsubst_subst : forall A sigma tau,
    ty_dsubst sigma (ty_subst tau A) =
    ty_subst (fun n => tm_dsubst sigma (tau n)) (ty_dsubst sigma A).
  Parameter Inline ty_subst_ext : forall A tau rho,
    (forall n, tau n = rho n) -> ty_subst tau A = ty_subst rho A.
  Parameter Inline tm_dsubst_ren : forall t sigma xi,
    tm_dsubst sigma (tm_ren xi t) = tm_ren xi (tm_dsubst sigma t).
  Parameter Inline ty_dsubst_subst1 : forall sigma u C,
    ty_dsubst sigma (ty_subst1 u C) = ty_subst1 (tm_dsubst sigma u) (ty_dsubst sigma C).
  Parameter Inline ty_subst_subst1 : forall tau u C,
    ty_subst tau (ty_subst1 u C) = ty_subst1 (tm_subst tau u) (ty_subst (up tau) C).
  Parameter Inline ty_subst1_up : forall v sigma X,
    ty_subst1 v (ty_subst (up sigma) X) = ty_subst (scons v sigma) X.

  (** The row's rules, the lemmas of its judgments under computable
      substitutions, and the lemmas of its computability that the proofs
      use. *)
  Parameter Inline W_path : forall phi Gamma A a0 a1,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty phi Gamma a0 (ty_dsubst1 d0 A) -> has_ty phi Gamma a1 (ty_dsubst1 d1 A) ->
    wf_ty phi Gamma (TPath A a0 a1).
  Parameter Inline E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A.
  Parameter Inline E_split_l : forall phi Gamma A a t b u,
    has_ty phi Gamma (tsplit a t b u) A -> entails phi a -> tm_eq phi Gamma (tsplit a t b u) t A.
  Parameter Inline E_split_r : forall phi Gamma A a t b u,
    has_ty phi Gamma (tsplit a t b u) A -> entails phi b -> tm_eq phi Gamma (tsplit a t b u) u A.
  Parameter Inline tm_eq_has_ty : forall phi Gamma t u A,
    tm_eq phi Gamma t u A -> has_ty phi Gamma t A /\ has_ty phi Gamma u A.
  Parameter Inline wf_ty_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall A, wf_ty phi Gamma A -> wf_ty [] Delta (ty_subst tau (ty_dsubst rho A)).
  Parameter Inline ty_eq_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall A B, ty_eq phi Gamma A B ->
    ty_eq [] Delta (ty_subst tau (ty_dsubst rho A)) (ty_subst tau (ty_dsubst rho B)).
  Parameter Inline tm_eq_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall t u A, tm_eq phi Gamma t u A ->
    tm_eq [] Delta (tm_subst tau (tm_dsubst rho t)) (tm_subst tau (tm_dsubst rho u))
      (ty_subst tau (ty_dsubst rho A)).
  Parameter Inline has_ty_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall t A, has_ty phi Gamma t A ->
    has_ty [] Delta (tm_subst tau (tm_dsubst rho t)) (ty_subst tau (ty_dsubst rho A)).
  Parameter Inline osub_ok : forall tau Gamma Delta,
    osub tau Gamma Delta -> subst_ok [] tau Gamma Delta.
  Parameter Inline ocompty_path : forall Gamma B a0 a1, ocompty Gamma (TPath B a0 a1) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TPath B a0 a1) /\
    (forall rho r, ocompty (dctx rho Gamma) (ty_dsubst (dscons r rho) B)) /\
    ocomp Gamma (ty_dsubst1 d0 B) a0 /\ ocomp Gamma (ty_dsubst1 d1 B) a1.
  Parameter Inline ocomp_conv : forall Gamma A B u,
    wf_ctx [] Gamma -> ty_eq [] Gamma A B -> ocomp Gamma A u -> ocomp Gamma B u.
  Parameter Inline ocomp_tm_eq : forall Gamma A u v,
    ocompty Gamma A -> ocomp Gamma A u -> tm_eq [] Gamma u v A -> has_ty [] Gamma v A ->
    ocomp Gamma A v.
  Parameter Inline nf_true : nf_bool ttrue.
  Parameter Inline nf_false : nf_bool tfalse.
  Parameter Inline T_true : forall phi Gamma, wf_ctx phi Gamma -> has_ty phi Gamma ttrue TBool.
  Parameter Inline T_false : forall phi Gamma, wf_ctx phi Gamma -> has_ty phi Gamma tfalse TBool.
  Parameter Inline E_refl : forall phi Gamma t A, has_ty phi Gamma t A -> tm_eq phi Gamma t t A.
  Parameter Inline wf_ctx_dsubst : forall sigma Gamma,
    wf_ctx [] Gamma -> wf_ctx [] (dctx sigma Gamma).
  Parameter Inline osub_up : forall tau Gamma Delta B,
    osub tau Gamma Delta -> ocompty Delta (ty_subst tau B) ->
    osub (up tau) (B :: Gamma) (ty_subst tau B :: Delta).
  Parameter Inline osub_scons : forall tau Gamma Delta B u,
    osub tau Gamma Delta -> ocomp Delta (ty_subst tau B) u -> osub (scons u tau) (B :: Gamma) Delta.
  Parameter Inline osub_dsubst : forall sigma tau Gamma Delta,
    osub tau Gamma Delta ->
    osub (fun n => tm_dsubst sigma (tau n)) (dctx sigma Gamma) (dctx sigma Delta).
  Parameter Inline ocompty_bool_wf : forall Delta, wf_ctx [] Delta -> ocompty Delta TBool.
  Parameter Inline ocomp_bool : forall Gamma u, ocomp Gamma TBool u <->
    has_ty [] Gamma u TBool /\
    (forall rho, exists v, nf_bool v /\ tm_eq [] (dctx rho Gamma) (tm_dsubst rho u) v TBool).
  Parameter Inline ocomp_if : forall Delta C u v1 v2,
    wf_ctx [] Delta -> wf_ty [] (TBool :: Delta) C ->
    (forall delta, ocompty (TBool :: dctx delta Delta) (ty_dsubst delta C)) ->
    ocompty Delta (ty_subst1 u C) -> ocompty Delta (ty_subst1 ttrue C) ->
    ocompty Delta (ty_subst1 tfalse C) -> ocomp Delta TBool u ->
    ocomp Delta (ty_subst1 ttrue C) v1 -> ocomp Delta (ty_subst1 tfalse C) v2 ->
    ocomp Delta (ty_subst1 u C) (tif C u v1 v2).
End OpenTermsJudgments.

Module Make (Import R : OpenTermsJudgments).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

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

End Make.
