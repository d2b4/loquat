(** The formation of Glue types and their equality in the cubical
    rows' fundamental lemma of open terms, generic over the terms, the
    judgments and the computability: a computable Glue type's base and
    partial type are computable; two Glue types equal by their rule's
    premises, whose parts pass computability, pass it both ways; and a
    computable Glue type whose cofibration holds and its partial type
    pass it both ways. As in [OpenInstances.v], each lemma takes C1a's
    dimensions, cofibrations, entailment and instances, the row's
    syntax, judgments and computability, and the rules and lemmas its
    proof uses as arguments, every one of them in the order of the
    section below, so that a row takes a lemma as [gen x] with a
    notation [gen] that supplies them. The row's [osub], [ofund_ty] and
    [ofund_tm], and its computations of substitution through Glue
    types, are hypotheses that it proves by [eq_refl], and the head of a
    satisfied context one that it proves by [sat]'s definition.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of the Glue types of C2's and C3's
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

Section OpenTypeEqGlue.

(** C1a's dimension terms and substitutions, cofibrations, their
    entailment and order, and the instances that satisfy them. *)
Variables (dim cof : Type) (dvar : nat -> dim) (dsubst : (nat -> dim) -> dim -> dim)
  (csubst : (nat -> dim) -> cof -> cof)
  (entails : list cof -> cof -> Prop) (cof_le : list cof -> list cof -> Prop)
  (sat : (nat -> dim) -> list cof -> Prop).

(** The row's syntax, operations, judgments, computability and
    definitions. *)
Variables (ty tm : Type) (TGlue : cof -> ty -> tm -> ty -> ty) (equiv : ty -> ty -> ty)
  (ty_dsubst : (nat -> dim) -> ty -> ty) (tm_dsubst : (nat -> dim) -> tm -> tm)
  (ty_subst : (nat -> tm) -> ty -> ty) (tm_subst : (nat -> tm) -> tm -> tm)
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

(** The row's definitions and computations, which it proves by
    [eq_refl]. *)
Hypotheses
  (ty_dsubst_glue : forall sigma a T f B,
    ty_dsubst sigma (TGlue a T f B)
    = TGlue (csubst sigma a) (ty_dsubst sigma T) (tm_dsubst sigma f) (ty_dsubst sigma B))
  (ty_subst_glue : forall tau a T f B,
    ty_subst tau (TGlue a T f B) = TGlue a (ty_subst tau T) (tm_subst tau f) (ty_subst tau B))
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

(** C1a's laws of substitutions, instances and the order of
    cofibrations. *)
Hypotheses
  (csubst_id : forall a, csubst dvar a = a)
  (csubst_comp : forall sigma tau a,
    csubst sigma (csubst tau a) = csubst (fun n => dsubst sigma (tau n)) a)
  (sat_hd : forall rho a phi, sat rho (a :: phi) -> entails [] (csubst rho a))
  (sat_tl : forall rho a phi, sat rho (a :: phi) -> sat rho phi)
  (sat_cons : forall rho phi a,
    sat rho phi -> entails [] (csubst rho a) -> sat rho (a :: phi))
  (sat_entails : forall rho phi a, sat rho phi -> entails phi a -> entails [] (csubst rho a))
  (sat_comp : forall rho sigma phi, sat rho phi -> sat (fun n => dsubst sigma (rho n)) phi)
  (cof_le_tl : forall phi a, cof_le (a :: phi) phi).

(** The row's laws of contexts and substitutions. *)
Hypotheses
  (dctx_id : forall Gamma, dctx dvar Gamma = Gamma)
  (dctx_comp : forall sigma tau Gamma,
    dctx tau (dctx sigma Gamma) = dctx (fun n => dsubst tau (sigma n)) Gamma)
  (ty_dsubst_id : forall A, ty_dsubst dvar A = A)
  (ty_dsubst_comp : forall A sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A)
  (tm_dsubst_comp : forall t sigma tau,
    tm_dsubst sigma (tm_dsubst tau t) = tm_dsubst (fun n => dsubst sigma (tau n)) t)
  (ty_dsubst_subst : forall A sigma tau,
    ty_dsubst sigma (ty_subst tau A) =
    ty_subst (fun n => tm_dsubst sigma (tau n)) (ty_dsubst sigma A))
  (tm_dsubst_subst : forall t sigma tau,
    tm_dsubst sigma (tm_subst tau t) =
    tm_subst (fun n => tm_dsubst sigma (tau n)) (tm_dsubst sigma t))
  (ty_dsubst_equiv : forall sigma T B,
    ty_dsubst sigma (equiv T B) = equiv (ty_dsubst sigma T) (ty_dsubst sigma B))
  (ty_subst_equiv : forall tau T B,
    ty_subst tau (equiv T B) = equiv (ty_subst tau T) (ty_subst tau B)).

(** The row's rules and the lemmas of its judgments and computability
    that the proofs use. *)
Hypotheses
  (TE_glue : forall phi Gamma a a' T T' f f' B B',
    wf_ty phi Gamma (TGlue a T f B) ->
    entails (a :: phi) a' -> entails (a' :: phi) a ->
    ty_eq (a :: phi) Gamma T T' -> tm_eq (a :: phi) Gamma f f' (equiv T B) ->
    ty_eq phi Gamma B B' -> ty_eq phi Gamma (TGlue a T f B) (TGlue a' T' f' B'))
  (ty_eq_wf_ty : forall phi Gamma A B,
    ty_eq phi Gamma A B -> wf_ty phi Gamma A /\ wf_ty phi Gamma B)
  (wf_glue_inv : forall phi Gamma a T f B,
    wf_ty phi Gamma (TGlue a T f B) ->
    wf_ty phi Gamma B /\ wf_ty (a :: phi) Gamma T /\ has_ty (a :: phi) Gamma f (equiv T B))
  (wf_ty_cof_cons : forall phi a Gamma A, wf_ty phi Gamma A -> wf_ty (a :: phi) Gamma A)
  (ty_eq_cof_le : forall phi psi Gamma A B,
    ty_eq phi Gamma A B -> cof_le psi phi -> ty_eq psi Gamma A B)
  (equiv_eq : forall phi Gamma T T' B B',
    wf_ty phi Gamma T -> wf_ty phi Gamma B -> ty_eq phi Gamma T T' -> ty_eq phi Gamma B B' ->
    ty_eq phi Gamma (equiv T B) (equiv T' B'))
  (ocompty_glue : forall Gamma a T f B, ocompty Gamma (TGlue a T f B) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TGlue a T f B) /\
    (forall rho, ocompty (dctx rho Gamma) (ty_dsubst rho B)) /\
    (forall rho, entails [] (csubst rho a) ->
       ocompty (dctx rho Gamma) (ty_dsubst rho T) /\
       ocomp (dctx rho Gamma) (equiv (ty_dsubst rho T) (ty_dsubst rho B)) (tm_dsubst rho f)))
  (ocompty_dsubst : forall sigma Gamma A,
    ocompty Gamma A -> ocompty (dctx sigma Gamma) (ty_dsubst sigma A))
  (ocomp_conv : forall Gamma A B u,
    wf_ctx [] Gamma -> ty_eq [] Gamma A B -> ocomp Gamma A u -> ocomp Gamma B u)
  (osub_ok : forall tau Gamma Delta, osub tau Gamma Delta -> subst_ok [] tau Gamma Delta)
  (osub_dsubst : forall sigma tau Gamma Delta,
    osub tau Gamma Delta ->
    osub (fun n => tm_dsubst sigma (tau n)) (dctx sigma Gamma) (dctx sigma Delta))
  (wf_ty_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall A, wf_ty phi Gamma A -> wf_ty [] Delta (ty_subst tau (ty_dsubst rho A)))
  (ty_eq_os : forall phi Gamma rho tau Delta,
    sat rho phi -> subst_ok [] tau (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    forall A B, ty_eq phi Gamma A B ->
    ty_eq [] Delta (ty_subst tau (ty_dsubst rho A)) (ty_subst tau (ty_dsubst rho B))).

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
        exact (ty_eq_cof_le _ _ _ _ _ EB (cof_le_tl _ _))]. }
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

End OpenTypeEqGlue.
