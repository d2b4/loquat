(** Computability of the Kan operation at Glue types for open terms,
    given it at smaller types, generic over the terms, the judgments and
    the computability of the cubical rows with Glue types: the premises
    of [com] without a hypothesis that holds; the filler of the line
    [T], computable in the Glue type where [∀z.α] holds; and [com] at a
    Glue type, which is [com_glue], the incoherent composition of a
    tube widened by [∀z.α] ([OpenIcomGlue.v]). As in
    [OpenInstances.v], each lemma takes C1a's cofibrations and their
    entailment, the row's syntax, judgments and computability, and the
    rules and lemmas its proof uses as arguments, every one of them in
    the order of the section below, so that a row takes a lemma as
    [gen x] with a notation [gen] that supplies them. The row's
    definitions of the premises of [com], of computability on a
    cofibration, of the computability of [com] at a type, of [com_glue]
    and of the substitutions of one dimension, and its computations
    through Glue types, are hypotheses that it proves by [eq_refl].

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's and C3's [OpenKanGlue.v]
    (CartesianGlue, CartesianCircle), written for the equation of [com]
    in Glue types of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia)
    and Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.11 (p. 449), through its [adjust_com] (§2.7, p. 443),
    with the computability predicates of Huber, Canonicity for Cubical
    Type Theory, arXiv 1607.04156v2, §3.

    System: LibCubical. Layer: semantic metatheory.
    Dependencies: Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section OpenKanGlue.

(** C1a's dimension terms and substitutions, cofibrations, their
    substitutions, entailment and order. *)
Variables (dim cof : Type) (dvar : nat -> dim) (dsubst : (nat -> dim) -> dim -> dim)
  (dscons : dim -> (nat -> dim) -> nat -> dim) (dshift : nat -> dim)
  (dup : (nat -> dim) -> nat -> dim) (cor : cof -> cof -> cof) (call : cof -> cof)
  (csubst : (nat -> dim) -> cof -> cof) (csubst1 : dim -> cof -> cof) (cshift : cof -> cof)
  (cshift_ctx : list cof -> list cof)
  (entails : list cof -> cof -> Prop) (cof_le : list cof -> list cof -> Prop).

(** The row's syntax, operations, judgments, computability and
    definitions. *)
Variables (ty tm : Type) (TGlue : cof -> ty -> tm -> ty -> ty)
  (com : ty -> dim -> dim -> cof -> tm -> tm -> tm) (tsplit : cof -> tm -> cof -> tm -> tm)
  (fill : ty -> dim -> cof -> tm -> tm -> tm) (equiv : ty -> ty -> ty)
  (icom_glue com_glue : cof -> ty -> tm -> ty -> dim -> dim -> cof -> tm -> tm -> tm)
  (ty_dsubst : (nat -> dim) -> ty -> ty) (tm_dsubst : (nat -> dim) -> tm -> tm)
  (ty_dsubst1 : dim -> ty -> ty) (tm_dsubst1 : dim -> tm -> tm)
  (dshift_ctx : list ty -> list ty) (ty_size : ty -> nat)
  (wf_ctx : list cof -> list ty -> Prop)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (ty_eq : list cof -> list ty -> ty -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop)
  (kan_ok : list cof -> list ty -> ty -> dim -> dim -> cof -> tm -> tm -> Prop)
  (ocompty : list ty -> ty -> Prop) (ocomp : list ty -> ty -> tm -> Prop)
  (ocomp_on : cof -> list ty -> ty -> tm -> Prop) (kan_comp : ty -> Prop).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** The row's definitions and computations, which it proves by
    [eq_refl]. *)
Hypotheses
  (cshift_def : forall a, cshift a = csubst dshift a)
  (cshift_ctx_def : forall phi, cshift_ctx phi = map cshift phi)
  (kan_ok_def : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b =
    (wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
     has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
     has_ty phi Gamma b (ty_dsubst1 r A) /\
     tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A)))
  (ocomp_on_def : forall a Gamma A t, ocomp_on a Gamma A t =
    (forall rho, entails [] (csubst rho a) ->
     ocomp (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho t)))
  (kan_comp_def : forall A, kan_comp A =
    (forall Gamma r r' a t b,
     wf_ctx [] Gamma -> kan_ok [] Gamma A r r' a t b -> ocompty (dshift_ctx Gamma) A ->
     ocomp_on (cshift a) (dshift_ctx Gamma) A t -> ocomp Gamma (ty_dsubst1 r A) b ->
     ocomp Gamma (ty_dsubst1 r' A) (com A r r' a t b)))
  (com_glue_def : forall a T f B r r' c t b, com_glue a T f B r r' c t b =
    icom_glue a T f B r r' (cor c (call a))
      (tsplit (cshift c) t (cshift (call a)) (fill T r c t b)) b)
  (cshift_cor : forall a b, cshift (cor a b) = cor (cshift a) (cshift b))
  (ty_dsubst1_def : forall r A, ty_dsubst1 r A = ty_dsubst (dscons r dvar) A)
  (tm_dsubst1_def : forall r t, tm_dsubst1 r t = tm_dsubst (dscons r dvar) t)
  (ty_dsubst_glue : forall sigma a T f B, ty_dsubst sigma (TGlue a T f B)
    = TGlue (csubst sigma a) (ty_dsubst sigma T) (tm_dsubst sigma f) (ty_dsubst sigma B))
  (ty_dsubst1_glue : forall r a T f B, ty_dsubst1 r (TGlue a T f B)
    = TGlue (csubst1 r a) (ty_dsubst1 r T) (tm_dsubst1 r f) (ty_dsubst1 r B))
  (ty_size_glue : forall a T f B, ty_size (TGlue a T f B) = S (ty_size T + ty_size B)).

(** C1a's laws of cofibrations and substitutions. *)
Hypotheses
  (csubst_comp : forall sigma tau a,
    csubst sigma (csubst tau a) = csubst (fun n => dsubst sigma (tau n)) a)
  (csubst_up_shift : forall sigma a, csubst (dup sigma) (cshift a) = cshift (csubst sigma a))
  (entails_subst : forall phi a, entails phi a -> forall sigma,
    entails (map (csubst sigma) phi) (csubst sigma a))
  (E_all_elim : forall phi a r, entails phi (call a) -> entails phi (csubst1 r a))
  (cof_le_cut : forall phi a, entails phi a -> cof_le phi (a :: phi))
  (dsubst_dup_split : forall theta n,
    theta n = dsubst (dscons (dsubst theta (dvar 0)) dvar) (dup (fun m => dsubst theta (dshift m)) n))
  (csubst_dup_split : forall theta a, csubst theta a
    = csubst1 (dsubst theta (dvar 0)) (csubst (dup (fun n => dsubst theta (dshift n))) a))
  (csubst_cshift_call : forall theta a,
    csubst theta (cshift (call a)) = call (csubst (dup (fun n => dsubst theta (dshift n))) a))
  (entails_all_nil : forall a, entails [] (call a) -> entails [] a)
  (cof_le_add_nil : forall y z, entails [] z -> cof_le [y] [y; z]).

(** The row's laws of substitution and size. *)
Hypotheses
  (dctx_id : forall Gamma, dctx dvar Gamma = Gamma)
  (dctx_comp : forall sigma tau Gamma,
    dctx tau (dctx sigma Gamma) = dctx (fun n => dsubst tau (sigma n)) Gamma)
  (dctx_dshift : forall Gamma, dctx dshift Gamma = dshift_ctx Gamma)
  (dctx_dscons_dshift : forall r rho Gamma, dctx (dscons r rho) (dshift_ctx Gamma) = dctx rho Gamma)
  (dshift_ctx_dsubst : forall sigma Gamma,
    dshift_ctx (dctx sigma Gamma) = dctx (dup sigma) (dshift_ctx Gamma))
  (ty_dsubst_comp : forall A sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A)
  (tm_dsubst_comp : forall t sigma tau,
    tm_dsubst sigma (tm_dsubst tau t) = tm_dsubst (fun n => dsubst sigma (tau n)) t)
  (ty_dsubst_ext : forall A sigma tau,
    (forall n, sigma n = tau n) -> ty_dsubst sigma A = ty_dsubst tau A)
  (tm_dsubst_ext : forall t sigma tau,
    (forall n, sigma n = tau n) -> tm_dsubst sigma t = tm_dsubst tau t)
  (ty_dsubst_dsubst1 : forall sigma r A,
    ty_dsubst sigma (ty_dsubst1 r A) = ty_dsubst1 (dsubst sigma r) (ty_dsubst (dup sigma) A))
  (tm_dsubst_fill : forall sigma A r a t b,
    tm_dsubst (dup sigma) (fill A r a t b)
    = fill (ty_dsubst (dup sigma) A) (dsubst sigma r) (csubst sigma a)
        (tm_dsubst (dup sigma) t) (tm_dsubst sigma b))
  (fill_dsubst1 : forall A r a t b s, tm_dsubst1 s (fill A r a t b) = com A r s a t b)
  (ty_size_pos : forall A, 0 < ty_size A)
  (ty_size_dsubst : forall sigma A, ty_size (ty_dsubst sigma A) = ty_size A).

(** The row's rules and the lemmas of its judgments that the proofs
    use. *)
Hypotheses
  (TE_sym : forall phi Gamma A B, ty_eq phi Gamma A B -> ty_eq phi Gamma B A)
  (TE_glue_face : forall phi Gamma a T f B,
    wf_ty phi Gamma (TGlue a T f B) -> entails phi a -> ty_eq phi Gamma (TGlue a T f B) T)
  (E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A)
  (E_com_glue : forall phi Gamma a T f B r r' c t b,
    has_ty phi Gamma (com (TGlue a T f B) r r' c t b) (ty_dsubst1 r' (TGlue a T f B)) ->
    tm_eq phi Gamma (com (TGlue a T f B) r r' c t b)
      (com_glue a T f B r r' c t b) (ty_dsubst1 r' (TGlue a T f B)))
  (wf_ty_cof_le : forall phi Gamma A, wf_ty phi Gamma A ->
    forall psi, cof_le psi phi -> wf_ty psi Gamma A)
  (has_ty_cof_le : forall phi Gamma t A, has_ty phi Gamma t A ->
    forall psi, cof_le psi phi -> has_ty psi Gamma t A)
  (tm_eq_cof_le : forall phi Gamma t u A, tm_eq phi Gamma t u A ->
    forall psi, cof_le psi phi -> tm_eq psi Gamma t u A)
  (has_ty_cof_cut : forall phi a Gamma t A,
    entails phi a -> has_ty (a :: phi) Gamma t A -> has_ty phi Gamma t A)
  (wf_ty_wf_ctx : forall phi Gamma A, wf_ty phi Gamma A -> wf_ctx phi Gamma)
  (wf_ctx_dsubst : forall sigma Gamma, wf_ctx [] Gamma -> wf_ctx [] (dctx sigma Gamma))
  (kan_ok_dsubst : forall sigma phi Gamma A r r' a t b,
    kan_ok phi Gamma A r r' a t b ->
    kan_ok (map (csubst sigma) phi) (dctx sigma Gamma)
      (ty_dsubst (dup sigma) A) (dsubst sigma r) (dsubst sigma r')
      (csubst sigma a) (tm_dsubst (dup sigma) t) (tm_dsubst sigma b))
  (kan_ok_glue_line : forall phi Gamma a T f B r r' c t b,
    kan_ok phi Gamma (TGlue a T f B) r r' c t b -> kan_ok (call a :: phi) Gamma T r r' c t b)
  (kan_ok_com_glue : forall phi Gamma a T f B r r' c t b,
    kan_ok phi Gamma (TGlue a T f B) r r' c t b ->
    kan_ok phi Gamma (TGlue a T f B) r r' (cor c (call a))
      (tsplit (cshift c) t (cshift (call a)) (fill T r c t b)) b)
  (has_ty_kan : forall phi Gamma A r r' a t b,
    kan_ok phi Gamma A r r' a t b -> has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A)).

(** The row's computability at Glue types and the lemmas of it that
    the proofs use. *)
Hypotheses
  (ocompty_glue : forall Gamma a T f B, ocompty Gamma (TGlue a T f B) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TGlue a T f B) /\
    (forall rho, ocompty (dctx rho Gamma) (ty_dsubst rho B)) /\
    (forall rho, entails [] (csubst rho a) ->
       ocompty (dctx rho Gamma) (ty_dsubst rho T) /\
       ocomp (dctx rho Gamma) (equiv (ty_dsubst rho T) (ty_dsubst rho B)) (tm_dsubst rho f)))
  (ocompty_wf : forall Gamma A, ocompty Gamma A -> wf_ctx [] Gamma /\ wf_ty [] Gamma A)
  (ocompty_dsubst : forall sigma Gamma A,
    ocompty Gamma A -> ocompty (dctx sigma Gamma) (ty_dsubst sigma A))
  (ocomp_dsubst : forall sigma Gamma A u,
    ocomp Gamma A u -> ocomp (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma u))
  (ocomp_on_dsubst : forall a Gamma A t sigma,
    ocomp_on a Gamma A t ->
    ocomp_on (csubst sigma a) (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma t))
  (ocomp_conv : forall Gamma A B u,
    wf_ctx [] Gamma -> ty_eq [] Gamma A B -> ocomp Gamma A u -> ocomp Gamma B u)
  (ocomp_tm_eq : forall Gamma A u v,
    ocompty Gamma A -> ocomp Gamma A u -> tm_eq [] Gamma u v A -> has_ty [] Gamma v A ->
    ocomp Gamma A v)
  (ocomp_glue_face : forall Gamma a T f B u,
    ocomp Gamma (TGlue a T f B) u -> entails [] a -> ocomp Gamma T u)
  (ocomp_on_split : forall Gamma A a t b u,
    ocompty Gamma A -> has_ty [cor a b] Gamma (tsplit a t b u) A ->
    ocomp_on a Gamma A t -> ocomp_on b Gamma A u ->
    ocomp_on (cor a b) Gamma A (tsplit a t b u))
  (ocomp_icom_glue : forall Gamma a T f B r r' c t b,
    (forall C, ty_size C < ty_size (TGlue a T f B) -> kan_comp C) ->
    wf_ctx [] Gamma -> kan_ok [] Gamma (TGlue a T f B) r r' c t b ->
    ocompty (dshift_ctx Gamma) (TGlue a T f B) ->
    ocomp_on (cshift c) (dshift_ctx Gamma) (TGlue a T f B) t ->
    ocomp Gamma (ty_dsubst1 r (TGlue a T f B)) b ->
    ocomp Gamma (ty_dsubst1 r' (TGlue a T f B)) (icom_glue a T f B r r' c t b)).

(** * The filler of the line [T] *)

(** The premises of [com] without a hypothesis that holds. *)
Lemma kan_ok_cut x Gamma A r r' a t b :
  entails [] x -> kan_ok [x] Gamma A r r' a t b -> kan_ok [] Gamma A r r' a t b.
Proof.
  rewrite !kan_ok_def, !cshift_ctx_def; cbn [map]; intros Hx (HA & Ht & Hb & Htb).
  pose proof (entails_subst _ _ Hx dshift) as Hx'; cbn [map] in Hx'; rewrite <- cshift_def in Hx'.
  split; [exact (wf_ty_cof_le _ _ _ HA _ (cof_le_cut _ _ Hx')) |].
  split; [exact (has_ty_cof_le _ _ _ _ Ht _ (cof_le_add_nil _ _ Hx')) |].
  split; [exact (has_ty_cof_cut _ _ _ _ _ Hx Hb) |].
  exact (tm_eq_cof_le _ _ _ _ _ Htb _ (cof_le_add_nil _ _ Hx)).
Qed.

(** Where [∀z.α] holds at a stage, the filler of [T] is computable in
    the Glue type: there it is a [com] in an instance of the line [T],
    from [r] to the stage's fresh dimension, and the Glue type is [T]. *)
Lemma ocomp_on_glue_fill Gamma a T f B r r' c t b :
  (forall sigma, kan_comp (ty_dsubst sigma T)) -> wf_ctx [] Gamma ->
  kan_ok [] Gamma (TGlue a T f B) r r' c t b ->
  ocompty (dshift_ctx Gamma) (TGlue a T f B) ->
  ocomp_on (cshift c) (dshift_ctx Gamma) (TGlue a T f B) t ->
  ocomp Gamma (ty_dsubst1 r (TGlue a T f B)) b ->
  ocomp_on (cshift (call a)) (dshift_ctx Gamma) (TGlue a T f B) (fill T r c t b).
Proof.
  intros HK HG Hk HA Ht Hb; rewrite ocomp_on_def; intros theta Hth.
  set (nu := fun n => dsubst theta (dshift n)); set (s := dsubst theta (dvar 0)).
  assert (Hth0 : entails [] (csubst nu (call a)))
    by (rewrite cshift_def, csubst_comp in Hth; exact Hth).
  rewrite csubst_cshift_call in Hth; fold nu in Hth.
  assert (Hall : forall q, entails [] (csubst1 q (csubst (dup nu) a)))
    by (intros q; exact (E_all_elim _ _ q Hth)).
  pose proof (entails_all_nil _ Hth) as Hdup.
  assert (Eth : forall X, ty_dsubst theta X = ty_dsubst1 s (ty_dsubst (dup nu) X))
    by (intros X; rewrite ty_dsubst1_def, ty_dsubst_comp; apply ty_dsubst_ext, dsubst_dup_split).
  assert (Etm : forall x, tm_dsubst theta x = tm_dsubst1 s (tm_dsubst (dup nu) x))
    by (intros x; rewrite tm_dsubst1_def, tm_dsubst_comp; apply tm_dsubst_ext, dsubst_dup_split).
  assert (Ha : entails [] (csubst theta a)) by (rewrite csubst_dup_split; apply Hall).
  destruct (proj1 (ocompty_glue _ _ _ _ _) HA) as (_ & _ & _ & HT).
  pose proof (proj2 (ocompty_wf _ _ (ocompty_dsubst theta _ _ HA))) as HwG.
  rewrite ty_dsubst_glue in HwG |- *.
  apply ocomp_conv with (ty_dsubst theta T);
    [exact (wf_ty_wf_ctx _ _ _ HwG) | exact (TE_sym _ _ _ _ (TE_glue_face _ _ _ _ _ _ HwG Ha)) |].
  rewrite <- dctx_dshift, dctx_comp; fold nu.
  rewrite Eth, Etm, tm_dsubst_fill, fill_dsubst1.
  pose proof (kan_ok_dsubst nu _ _ _ _ _ _ _ _ (kan_ok_glue_line _ _ _ _ _ _ _ _ _ _ _ Hk)) as Hkn.
  cbn [map] in Hkn; apply (kan_ok_cut _ _ _ _ _ _ _ _ Hth0) in Hkn.
  rewrite kan_ok_def, <- (kan_ok_def _ _ _ _ s) in Hkn.
  pose proof (HK (dup nu)) as HKn; rewrite kan_comp_def in HKn.
  apply (HKn _ _ s _ _ _ (wf_ctx_dsubst nu _ HG) Hkn).
  - pose proof (proj1 (HT (dup nu) Hdup)) as H; now rewrite <- dshift_ctx_dsubst in H.
  - pose proof (ocomp_on_dsubst _ _ _ _ (dup nu) Ht) as H.
    rewrite csubst_up_shift, <- dshift_ctx_dsubst in H.
    rewrite ocomp_on_def in H |- *; intros rho Hr; specialize (H rho Hr).
    rewrite !ty_dsubst_glue in H.
    apply (ocomp_glue_face _ _ _ _ _ _ H).
    pose proof (entails_subst _ _ Hdup rho) as H'; cbn [map] in H'; exact H'.
  - pose proof (ocomp_dsubst nu _ _ _ Hb) as H.
    rewrite ty_dsubst_dsubst1, ty_dsubst_glue, ty_dsubst1_glue in H.
    exact (ocomp_glue_face _ _ _ _ _ _ H (Hall _)).
Qed.

(** * [com] at a Glue type *)

Theorem kan_comp_glue a T f B :
  (forall C, ty_size C < ty_size (TGlue a T f B) -> kan_comp C) -> kan_comp (TGlue a T f B).
Proof.
  intros IH; rewrite kan_comp_def; intros Gamma r r' c t b HG Hk HA Ht Hb.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ Hk) as Hcom.
  pose proof (ocompty_dsubst (dscons r' dvar) _ _ HA) as HA'.
  rewrite dctx_dscons_dshift, dctx_id, <- ty_dsubst1_def in HA'.
  apply ocomp_tm_eq with (com_glue a T f B r r' c t b);
    [exact HA' | | apply E_sym, E_com_glue; exact Hcom | exact Hcom].
  pose proof (kan_ok_com_glue _ _ _ _ _ _ _ _ _ _ _ Hk) as Hk'.
  rewrite com_glue_def; apply (ocomp_icom_glue _ _ _ _ _ _ _ _ _ _ IH HG Hk' HA); [| exact Hb].
  rewrite cshift_cor.
  apply ocomp_on_split; [exact HA | | exact Ht |].
  { rewrite kan_ok_def, cshift_ctx_def, cshift_cor in Hk'; exact (proj1 (proj2 Hk')). }
  pose proof (ty_size_pos B).
  apply (ocomp_on_glue_fill _ _ _ _ _ _ r'); [| assumption ..].
  intros sigma; apply IH; rewrite ty_size_dsubst, ty_size_glue; lia.
Qed.

End OpenKanGlue.
