(** The formation of path and Glue types and their equality in the
    cubical rows' fundamental lemma of open terms, generic over the
    terms, the judgments and the computability: the computability of
    open terms ([ofund_tm]); the line of a computable path type is
    computable under the dimension's binder, and two path types equal by
    their rule's premises, whose lines pass computability and whose
    endpoints are computable, pass it both ways; a computable Glue
    type's base and partial type are computable, and two Glue types
    equal by their rule's premises pass it both ways, as do a Glue type
    whose cofibration holds and its partial type. A module type
    [OpenTypeEqGlueJudgments] holds C1a's instances, the row's syntax,
    judgments, computability and definitions, its computations of
    substitution through path and Glue types, as laws, and the laws,
    rules and lemmas the proofs use; a functor [Make] over it defines
    [ofund_tm] and proves the theorems. A rung's `RowOpenTypeEqGlue.v`
    gives the fields, and its `OpenTypeEqGlue.v` includes [Make] at that
    row.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's and C3's [OpenTypeEqGlue.v]
    (CartesianGlue, CartesianCircle), written beside Huber, Canonicity
    for Cubical Type Theory, arXiv 1607.04156v2, Theorem 4.3 (Soundness,
    p. 17), whose [Γ ⊨ a : A] includes the computability of [A]
    (Remark 4.2 (5), p. 17), as [ofund_tm] does.
    Theorem 4.3's [Γ ⊨ J] (Definition 4.1, p. 16) relates the images
    under two substitutions forced equal; the clauses here are unary,
    at one computable substitution. Folded from two section files of
    the shared library, `OpenTypeEqPath.v` and `OpenTypeEqGlue.v`, into
    this functor on 2026-11-13 (owner decision of that day,
    decisions.md); the module type and functor follow the reuse pilot
    (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** C1a's instances, the row's syntax, judgments, computability and
    definitions, and the laws, rules and lemmas the proofs of [Make]
    use. *)
Module Type OpenTypeEqGlueJudgments.
  (** C1a's dimension terms and substitutions, cofibrations, their
      entailment and order, and the instances that satisfy them. *)
  Parameter Inline dim cof : Type.
  Parameter Inline dvar : nat -> dim.
  Parameter Inline d0 d1 : dim.
  Parameter Inline dsubst : (nat -> dim) -> dim -> dim.
  Parameter Inline dscons : dim -> (nat -> dim) -> nat -> dim.
  Parameter Inline dup : (nat -> dim) -> nat -> dim.
  Parameter Inline cshift_ctx : list cof -> list cof.
  Parameter Inline sat : (nat -> dim) -> list cof -> Prop.
  Parameter Inline csubst : (nat -> dim) -> cof -> cof.
  Parameter Inline entails : list cof -> cof -> Prop.
  Parameter Inline cof_le : list cof -> list cof -> Prop.

  (** The row's syntax, operations, judgments, computability and
      definitions. *)
  Parameter Inline ty tm : Type.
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
  Parameter Inline ty_eq : list cof -> list ty -> ty -> ty -> Prop.
  Parameter Inline tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop.
  Parameter Inline subst_ok : list cof -> (nat -> tm) -> list ty -> list ty -> Prop.
  Parameter Inline ocompty : list ty -> ty -> Prop.
  Parameter Inline ocomp : list ty -> ty -> tm -> Prop.
  Parameter Inline osub : (nat -> tm) -> list ty -> list ty -> Prop.
  Parameter Inline ofund_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline TGlue : cof -> ty -> tm -> ty -> ty.
  Parameter Inline equiv : ty -> ty -> ty.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.

  (** The row's contexts under a substitution of dimensions. *)
  Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

  (** C1a's and the row's definitions and computations, which the row
      proves by [eq_refl]. *)
  Parameter Inline dscons_0 : forall r rho, dscons r rho 0 = r.
  Parameter Inline dscons_S : forall r rho n, dscons r rho (S n) = rho n.
  Parameter Inline dsubst_d0 : forall sigma, dsubst sigma d0 = d0.
  Parameter Inline dsubst_d1 : forall sigma, dsubst sigma d1 = d1.
  Parameter Inline ty_dsubst_path : forall sigma A a0 a1,
    ty_dsubst sigma (TPath A a0 a1)
    = TPath (ty_dsubst (dup sigma) A) (tm_dsubst sigma a0) (tm_dsubst sigma a1).
  Parameter Inline ty_subst_path : forall tau A a0 a1,
    ty_subst tau (TPath A a0 a1)
    = TPath (ty_subst (dlift tau) A) (tm_subst tau a0) (tm_subst tau a1).
  Parameter Inline osub_def : forall tau Gamma Delta, osub tau Gamma Delta =
    (wf_ctx [] Delta /\
     forall n A, in_ctx Gamma n A -> ocomp Delta (ty_subst tau A) (tau n)).
  Parameter Inline ofund_ty_def : forall phi Gamma A, ofund_ty phi Gamma A =
    forall rho tau Delta, sat rho phi -> osub tau (dctx rho Gamma) Delta ->
    ocompty Delta (ty_subst tau (ty_dsubst rho A)).
  Parameter Inline ty_dsubst_glue : forall sigma a T f B,
    ty_dsubst sigma (TGlue a T f B)
    = TGlue (csubst sigma a) (ty_dsubst sigma T) (tm_dsubst sigma f) (ty_dsubst sigma B).
  Parameter Inline ty_subst_glue : forall tau a T f B,
    ty_subst tau (TGlue a T f B) = TGlue a (ty_subst tau T) (tm_subst tau f) (ty_subst tau B).

  (** C1a's laws of substitutions, instances and the order of
      cofibrations. *)
  Parameter Inline dsubst_id : forall r, dsubst dvar r = r.
  Parameter Inline sat_unshift : forall rho r phi,
    sat (dscons r rho) (cshift_ctx phi) -> sat rho phi.
  Parameter Inline sat_seq : forall rho rho' phi,
    (forall n, rho n = rho' n) -> sat rho phi -> sat rho' phi.
  Parameter Inline csubst_id : forall a, csubst dvar a = a.
  Parameter Inline csubst_comp : forall sigma tau a,
    csubst sigma (csubst tau a) = csubst (fun n => dsubst sigma (tau n)) a.
  Parameter Inline sat_hd : forall rho a phi, sat rho (a :: phi) -> entails [] (csubst rho a).
  Parameter Inline sat_tl : forall rho a phi, sat rho (a :: phi) -> sat rho phi.
  Parameter Inline sat_cons : forall rho phi a,
    sat rho phi -> entails [] (csubst rho a) -> sat rho (a :: phi).
  Parameter Inline sat_entails : forall rho phi a,
    sat rho phi -> entails phi a -> entails [] (csubst rho a).
  Parameter Inline sat_comp : forall rho sigma phi,
    sat rho phi -> sat (fun n => dsubst sigma (rho n)) phi.
  Parameter Inline cof_le_tl : forall phi a, cof_le (a :: phi) phi.

  (** The row's laws of contexts and substitutions. *)
  Parameter Inline dctx_id : forall Gamma, dctx dvar Gamma = Gamma.
  Parameter Inline dctx_dscons_dshift : forall r rho Gamma,
    dctx (dscons r rho) (dshift_ctx Gamma) = dctx rho Gamma.
  Parameter Inline ty_dsubst_ext : forall A sigma tau,
    (forall n, sigma n = tau n) -> ty_dsubst sigma A = ty_dsubst tau A.
  Parameter Inline tm_dsubst_id : forall t, tm_dsubst dvar t = t.
  Parameter Inline ty_subst_ext : forall A tau rho,
    (forall n, tau n = rho n) -> ty_subst tau A = ty_subst rho A.
  Parameter Inline ty_dsubst_dsubst1 : forall sigma r A,
    ty_dsubst sigma (ty_dsubst1 r A) = ty_dsubst1 (dsubst sigma r) (ty_dsubst (dup sigma) A).
  Parameter Inline ty_subst_dsubst1 : forall tau r A,
    ty_subst tau (ty_dsubst1 r A) = ty_dsubst1 r (ty_subst (dlift tau) A).
  Parameter Inline ty_binder_inst : forall r rho' tau rho A,
    ty_dsubst (dscons r rho') (ty_subst (dlift tau) (ty_dsubst (dup rho) A))
    = ty_subst (fun n => tm_dsubst rho' (tau n))
        (ty_dsubst (dscons r (fun m => dsubst rho' (rho m))) A).
  Parameter Inline dctx_comp : forall sigma tau Gamma,
    dctx tau (dctx sigma Gamma) = dctx (fun n => dsubst tau (sigma n)) Gamma.
  Parameter Inline ty_dsubst_id : forall A, ty_dsubst dvar A = A.
  Parameter Inline ty_dsubst_comp : forall A sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A.
  Parameter Inline tm_dsubst_comp : forall t sigma tau,
    tm_dsubst sigma (tm_dsubst tau t) = tm_dsubst (fun n => dsubst sigma (tau n)) t.
  Parameter Inline ty_dsubst_subst : forall A sigma tau,
    ty_dsubst sigma (ty_subst tau A) =
    ty_subst (fun n => tm_dsubst sigma (tau n)) (ty_dsubst sigma A).
  Parameter Inline tm_dsubst_subst : forall t sigma tau,
    tm_dsubst sigma (tm_subst tau t) =
    tm_subst (fun n => tm_dsubst sigma (tau n)) (tm_dsubst sigma t).
  Parameter Inline ty_dsubst_equiv : forall sigma T B,
    ty_dsubst sigma (equiv T B) = equiv (ty_dsubst sigma T) (ty_dsubst sigma B).
  Parameter Inline ty_subst_equiv : forall tau T B,
    ty_subst tau (equiv T B) = equiv (ty_subst tau T) (ty_subst tau B).

  (** The row's rules and the lemmas of its judgments and computability
      that the proofs use. *)
  Parameter Inline TE_sym : forall phi Gamma A B, ty_eq phi Gamma A B -> ty_eq phi Gamma B A.
  Parameter Inline TE_trans : forall phi Gamma A B C,
    ty_eq phi Gamma A B -> ty_eq phi Gamma B C -> ty_eq phi Gamma A C.
  Parameter Inline TE_path : forall phi Gamma A A' a0 a0' a1 a1',
    ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
    tm_eq phi Gamma a0 a0' (ty_dsubst1 d0 A) -> tm_eq phi Gamma a1 a1' (ty_dsubst1 d1 A) ->
    ty_eq phi Gamma (TPath A a0 a1) (TPath A' a0' a1').
  Parameter Inline ty_eq_wf_ty : forall phi Gamma A B,
    ty_eq phi Gamma A B -> wf_ty phi Gamma A /\ wf_ty phi Gamma B.
  Parameter Inline ty_eq_dsubst1 : forall phi Gamma A B r,
    ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A B ->
    ty_eq phi Gamma (ty_dsubst1 r A) (ty_dsubst1 r B).
  Parameter Inline ocompty_path : forall Gamma B a0 a1, ocompty Gamma (TPath B a0 a1) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TPath B a0 a1) /\
    (forall rho r, ocompty (dctx rho Gamma) (ty_dsubst (dscons r rho) B)) /\
    ocomp Gamma (ty_dsubst1 d0 B) a0 /\ ocomp Gamma (ty_dsubst1 d1 B) a1.
  Parameter Inline ocomp_conv : forall Gamma A B u,
    wf_ctx [] Gamma -> ty_eq [] Gamma A B -> ocomp Gamma A u -> ocomp Gamma B u.
  Parameter Inline osub_ok : forall tau Gamma Delta,
    osub tau Gamma Delta -> subst_ok [] tau Gamma Delta.
  Parameter Inline binder_inst : forall phi Gamma rho tau Delta rho' r,
    sat rho phi -> osub tau (dctx rho Gamma) Delta ->
    sat (dscons r (fun m => dsubst rho' (rho m))) (cshift_ctx phi) /\
    osub (fun n => tm_dsubst rho' (tau n))
      (dctx (dscons r (fun m => dsubst rho' (rho m))) (dshift_ctx Gamma)) (dctx rho' Delta).
  Parameter Inline wf_ty_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall A, wf_ty phi Gamma A -> wf_ty [] Delta (ty_subst tau (ty_dsubst rho A)).
  Parameter Inline ty_eq_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall A B, ty_eq phi Gamma A B ->
    ty_eq [] Delta (ty_subst tau (ty_dsubst rho A)) (ty_subst tau (ty_dsubst rho B)).
  Parameter Inline TE_glue : forall phi Gamma a a' T T' f f' B B',
    wf_ty phi Gamma (TGlue a T f B) ->
    entails (a :: phi) a' -> entails (a' :: phi) a ->
    ty_eq (a :: phi) Gamma T T' -> tm_eq (a :: phi) Gamma f f' (equiv T B) ->
    ty_eq phi Gamma B B' -> ty_eq phi Gamma (TGlue a T f B) (TGlue a' T' f' B').
  Parameter Inline wf_glue_inv : forall phi Gamma a T f B,
    wf_ty phi Gamma (TGlue a T f B) ->
    wf_ty phi Gamma B /\ wf_ty (a :: phi) Gamma T /\ has_ty (a :: phi) Gamma f (equiv T B).
  Parameter Inline wf_ty_cof_cons : forall phi a Gamma A,
    wf_ty phi Gamma A -> wf_ty (a :: phi) Gamma A.
  Parameter Inline ty_eq_cof_le : forall phi Gamma A B, ty_eq phi Gamma A B ->
    forall psi, cof_le psi phi -> ty_eq psi Gamma A B.
  Parameter Inline equiv_eq : forall phi Gamma T T' B B',
    wf_ty phi Gamma T -> wf_ty phi Gamma B -> ty_eq phi Gamma T T' -> ty_eq phi Gamma B B' ->
    ty_eq phi Gamma (equiv T B) (equiv T' B').
  Parameter Inline ocompty_glue : forall Gamma a T f B, ocompty Gamma (TGlue a T f B) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TGlue a T f B) /\
    (forall rho, ocompty (dctx rho Gamma) (ty_dsubst rho B)) /\
    (forall rho, entails [] (csubst rho a) ->
       ocompty (dctx rho Gamma) (ty_dsubst rho T) /\
       ocomp (dctx rho Gamma) (equiv (ty_dsubst rho T) (ty_dsubst rho B)) (tm_dsubst rho f)).
  Parameter Inline ocompty_dsubst : forall sigma Gamma A,
    ocompty Gamma A -> ocompty (dctx sigma Gamma) (ty_dsubst sigma A).
  Parameter Inline osub_dsubst : forall sigma tau Gamma Delta,
    osub tau Gamma Delta ->
    osub (fun n => tm_dsubst sigma (tau n)) (dctx sigma Gamma) (dctx sigma Delta).
End OpenTypeEqGlueJudgments.

Module Make (Import R : OpenTypeEqGlueJudgments).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** * The term clause *)

(** [ofund_tm φ Γ t A]: at every instance satisfying [φ] and every
    computable substitution, the type is computable and the term is
    computable in it. *)
Definition ofund_tm (phi : list cof) (Gamma : list ty) (t : tm) (A : ty) : Prop :=
  forall rho tau Delta, sat rho phi -> osub tau (dctx rho Gamma) Delta ->
  ocompty Delta (ty_subst tau (ty_dsubst rho A)) /\
  ocomp Delta (ty_subst tau (ty_dsubst rho A)) (tm_subst tau (tm_dsubst rho t)).

Local Lemma ofund_tm_def phi Gamma t A : ofund_tm phi Gamma t A =
  forall rho tau Delta, sat rho phi -> osub tau (dctx rho Gamma) Delta ->
  ocompty Delta (ty_subst tau (ty_dsubst rho A)) /\
  ocomp Delta (ty_subst tau (ty_dsubst rho A)) (tm_subst tau (tm_dsubst rho t)).
Proof. reflexivity. Qed.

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

(** * Glue types *)

(** A computable Glue type's base and partial type are computable. *)
Lemma ofund_ty_glue_parts phi Gamma a T f B :
  ofund_ty phi Gamma (TGlue a T f B) ->
  ofund_ty phi Gamma B /\ ofund_ty (a :: phi) Gamma T.
Proof.
  rewrite !ofund_ty_def; intros H; split; intros rho tau Delta Hs Hos.
  - pose proof (H rho tau Delta Hs Hos) as HG; rewrite ty_dsubst_glue, ty_subst_glue in HG.
    destruct (proj1 (ocompty_glue _ _ _ _ _) HG) as (_ & _ & HB & _).
    specialize (HB dvar); rewrite dctx_id, ty_dsubst_id in HB; exact HB.
  - pose proof (H rho tau Delta (sat_tl _ _ _ Hs) Hos) as HG.
    rewrite ty_dsubst_glue, ty_subst_glue in HG.
    destruct (proj1 (ocompty_glue _ _ _ _ _) HG) as (_ & _ & _ & HT).
    destruct (HT dvar) as [HT' _]; [rewrite csubst_id; exact (sat_hd _ _ _ Hs) |].
    rewrite dctx_id, ty_dsubst_id in HT'; exact HT'.
Qed.

(** An instance and a computable substitution followed by [ρ'], as the
    instance [ρ'∘ρ] and a computable substitution. *)
Lemma osub_dstage rho tau Gamma Delta rho' :
  osub tau (dctx rho Gamma) Delta ->
  osub (fun n => tm_dsubst rho' (tau n)) (dctx (fun m => dsubst rho' (rho m)) Gamma)
    (dctx rho' Delta).
Proof. intros Hos; rewrite <- dctx_comp; now apply osub_dsubst. Qed.

Lemma ofund_ty_stage phi Gamma A rho tau Delta rho' :
  ofund_ty phi Gamma A -> sat (fun m => dsubst rho' (rho m)) phi ->
  osub tau (dctx rho Gamma) Delta ->
  ocompty (dctx rho' Delta) (ty_dsubst rho' (ty_subst tau (ty_dsubst rho A))).
Proof.
  rewrite ofund_ty_def; intros H Hs Hos; rewrite ty_dsubst_subst, ty_dsubst_comp.
  exact (H _ _ _ Hs (osub_dstage _ _ _ _ rho' Hos)).
Qed.

Lemma ofund_ty_glue_conv phi Gamma a a' T T' f f' B B' :
  ty_eq phi Gamma (TGlue a T f B) (TGlue a' T' f' B') ->
  entails (a' :: phi) a -> ty_eq (a :: phi) Gamma T T' -> ty_eq phi Gamma B B' ->
  (ofund_ty (a :: phi) Gamma T -> ofund_ty (a :: phi) Gamma T') ->
  (ofund_ty phi Gamma B -> ofund_ty phi Gamma B') ->
  ofund_tm (a :: phi) Gamma f' (equiv T B) ->
  ofund_ty phi Gamma (TGlue a T f B) -> ofund_ty phi Gamma (TGlue a' T' f' B').
Proof.
  intros EG Ha ET EB IT IB Hf HG; rewrite ofund_tm_def in Hf.
  destruct (ty_eq_wf_ty _ _ _ _ EG) as [HwG HwG'].
  destruct (wf_glue_inv _ _ _ _ _ _ HwG) as (HwB & HwT & _).
  destruct (ofund_ty_glue_parts _ _ _ _ _ _ HG) as [HB HT].
  rewrite ofund_ty_def; intros rho tau Delta Hs Hos.
  pose proof Hos as HD; rewrite osub_def in HD; apply proj1 in HD.
  pose proof (wf_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) HD _ HwG') as Hw.
  rewrite ty_dsubst_glue, ty_subst_glue in Hw |- *; apply ocompty_glue.
  split; [exact HD | split; [exact Hw | split]].
  - intros rho'; apply ocompty_dsubst.
    pose proof (IB HB) as K; rewrite ofund_ty_def in K; exact (K rho tau Delta Hs Hos).
  - (* At a stage where [a'] holds, so does [a]. *)
    intros rho' Ha'.
    set (rho'' := fun m => dsubst rho' (rho m)).
    assert (Hs'' : sat rho'' phi) by exact (sat_comp _ _ _ Hs).
    assert (Hs' : sat rho'' (a :: phi)).
    { apply sat_cons; [exact Hs'' |]. apply (sat_entails _ (a' :: phi)); [| exact Ha].
      apply sat_cons; [exact Hs'' |]. unfold rho''; rewrite <- csubst_comp; exact Ha'. }
    split; [exact (ofund_ty_stage _ _ _ _ _ _ _ (IT HT) Hs' Hos) |].
    pose proof (osub_dstage _ _ _ _ rho' Hos) as Hos'.
    pose proof Hos' as HD'; rewrite osub_def in HD'; apply proj1 in HD'.
    destruct (Hf _ _ _ Hs' Hos') as [_ K].
    assert (EE : ty_eq (a :: phi) Gamma (equiv T B) (equiv T' B')).
    { apply equiv_eq; [exact HwT | exact (wf_ty_cof_cons _ _ _ _ HwB) | exact ET |
        exact (ty_eq_cof_le _ _ _ _ EB _ (cof_le_tl _ _))]. }
    pose proof (ty_eq_os _ _ _ _ _ Hs' (osub_ok _ _ _ Hos') HD' _ _ EE) as E'.
    pose proof (ocomp_conv _ _ _ _ HD' E' K) as K'.
    rewrite !ty_dsubst_subst, !ty_dsubst_comp, tm_dsubst_subst, tm_dsubst_comp.
    rewrite ty_dsubst_equiv, ty_subst_equiv in K'; exact K'.
Qed.

(** Two Glue types equal by [TE_glue]'s premises, the first computable,
    whose parts pass computability and whose second equivalence is
    computable, pass it both ways. *)
Theorem ofund_ty_glue_eq phi Gamma a a' T T' f f' B B' :
  wf_ty phi Gamma (TGlue a T f B) ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  ty_eq (a :: phi) Gamma T T' -> tm_eq (a :: phi) Gamma f f' (equiv T B) ->
  ty_eq phi Gamma B B' ->
  (ofund_ty (a :: phi) Gamma T <-> ofund_ty (a :: phi) Gamma T') ->
  (ofund_ty phi Gamma B <-> ofund_ty phi Gamma B') ->
  ofund_tm (a :: phi) Gamma f' (equiv T B) ->
  ofund_ty phi Gamma (TGlue a T f B) ->
  ofund_ty phi Gamma (TGlue a T f B) <-> ofund_ty phi Gamma (TGlue a' T' f' B').
Proof.
  intros Hw Ha Ha' ET Ef EB IT IB Hf HG; split; [intros _ | intros _; exact HG].
  exact (ofund_ty_glue_conv _ _ _ _ _ _ _ _ _ _
    (TE_glue _ _ _ _ _ _ _ _ _ _ Hw Ha Ha' ET Ef EB) Ha' ET EB (proj1 IT) (proj1 IB) Hf HG).
Qed.

(** A computable Glue type whose cofibration holds and its partial
    type pass computability both ways. *)
Theorem ofund_ty_glue_face phi Gamma a T f B :
  entails phi a -> ofund_ty phi Gamma (TGlue a T f B) ->
  ofund_ty phi Gamma (TGlue a T f B) <-> ofund_ty phi Gamma T.
Proof.
  intros Ha HG; split; [intros _ | intros _; exact HG].
  pose proof (proj2 (ofund_ty_glue_parts _ _ _ _ _ _ HG)) as HT; rewrite ofund_ty_def in HT |- *.
  intros rho tau Delta Hs Hos.
  apply (HT _ _ _); [| exact Hos].
  exact (sat_cons _ _ _ Hs (sat_entails _ _ _ Hs Ha)).
Qed.

End Make.
