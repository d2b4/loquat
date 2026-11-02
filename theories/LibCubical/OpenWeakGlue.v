(** Computability of weak glue for open terms, generic over the terms,
    the judgments and the computability of the cubical rows with Glue
    types: [unglue] of a term computable where a cofibration holds is
    computable there; a path computable where [a] holds, applied to the
    fresh dimension of the weakened line, is computable where [a]
    holds in that line; and [wglue] of computable parts, whose base in
    [B] is a [com] of the fiber's paths and the [unglue]s, is
    computable in the Glue type. As in [OpenInstances.v], each lemma
    takes C1a's dimensions and cofibrations, the row's syntax,
    judgments and computability, and the rules and lemmas its proof
    uses as arguments, every one of them in the order of the section
    below, so that a row takes a lemma as [gen x] with a notation [gen]
    that supplies them. The row's definitions of [hfiber], [wglue],
    [ocomp_on], [kan_comp] and its shifts, and its computations of
    dimension substitution through Glue types, [unglue], path
    application and the projections, are hypotheses that it proves by
    [eq_refl].

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's and C3's [OpenWeakGlue.v]
    (CartesianGlue, CartesianCircle), written for the definitions of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, Mathematical Structures
    in Computer Science 31, 2021, published version, §2.11 ([wglue],
    p. 448), with the computability predicates of Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, §3.

    System: LibCubical. Layer: semantic metatheory.
    Dependencies: Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section OpenWeakGlue.

(** C1a's dimension terms and substitutions, cofibrations, their
    substitution and entailment. *)
Variables (dim cof : Type) (dvar : nat -> dim) (d0 d1 : dim)
  (dsubst : (nat -> dim) -> dim -> dim)
  (dscons : dim -> (nat -> dim) -> nat -> dim) (dshift : nat -> dim)
  (cor : cof -> cof -> cof) (csubst : (nat -> dim) -> cof -> cof) (cshift : cof -> cof)
  (entails : list cof -> cof -> Prop).

(** The row's syntax, operations, judgments, computability and
    definitions. *)
Variables (ty tm : Type) (TSigma : ty -> ty -> ty) (TPath : ty -> tm -> tm -> ty)
  (TGlue : cof -> ty -> tm -> ty -> ty) (var : nat -> tm) (app : tm -> tm -> tm)
  (fst snd : tm -> tm) (papp : tm -> dim -> tm)
  (com : ty -> dim -> dim -> cof -> tm -> tm -> tm) (glue : cof -> tm -> tm -> tm)
  (unglue : cof -> tm -> tm -> tm) (tsplit : cof -> tm -> cof -> tm -> tm)
  (equiv : ty -> ty -> ty) (equiv_fun : tm -> tm) (hfiber : ty -> ty -> tm -> tm -> ty)
  (glue_to_fiber : cof -> tm -> tm -> tm)
  (wglue : cof -> tm -> ty -> tm -> tm -> cof -> tm -> tm)
  (ty_dsubst : (nat -> dim) -> ty -> ty) (tm_dsubst : (nat -> dim) -> tm -> tm)
  (ty_ren : (nat -> nat) -> ty -> ty) (tm_ren : (nat -> nat) -> tm -> tm)
  (ty_subst1 : tm -> ty -> ty) (ty_dsubst1 : dim -> ty -> ty)
  (ty_dshift : ty -> ty) (tm_dshift : tm -> tm) (dshift_ctx : list ty -> list ty)
  (wf_ctx : list cof -> list ty -> Prop)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop)
  (kan_ok : list cof -> list ty -> ty -> dim -> dim -> cof -> tm -> tm -> Prop)
  (ocompty : list ty -> ty -> Prop) (ocomp : list ty -> ty -> tm -> Prop)
  (ocomp_on : cof -> list ty -> ty -> tm -> Prop) (kan_comp : ty -> Prop).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** The second component of the fiber of [F] over [v], under the
    binder of the first. *)
Local Notation fpath B F v :=
  (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v)).

(** The tube of the [com] in [B] that [wglue] glues. *)
Local Notation wtube a f h c g :=
  (tsplit (cshift a) (papp (tm_dshift (snd h)) (dvar 0)) (cshift c) (tm_dshift (unglue a f g))).

(** The row's definitions and computations, which it proves by
    [eq_refl]. *)
Hypotheses
  (hfiber_def : forall T B f b, hfiber T B f b = TSigma T (fpath B f b))
  (wglue_def : forall a f B h b c g,
    wglue a f B h b c g = glue a (fst h) (com (ty_dshift B) d1 d0 (cor a c) (wtube a f h c g) b))
  (ty_dshift_def : forall A, ty_dshift A = ty_dsubst dshift A)
  (tm_dshift_def : forall t, tm_dshift t = tm_dsubst dshift t)
  (cshift_def : forall a, cshift a = csubst dshift a)
  (csubst_cor : forall sigma a b, csubst sigma (cor a b) = cor (csubst sigma a) (csubst sigma b))
  (ty_dsubst_glue : forall sigma a T f B,
    ty_dsubst sigma (TGlue a T f B)
    = TGlue (csubst sigma a) (ty_dsubst sigma T) (tm_dsubst sigma f) (ty_dsubst sigma B))
  (tm_dsubst_unglue : forall sigma a f g,
    tm_dsubst sigma (unglue a f g)
    = unglue (csubst sigma a) (tm_dsubst sigma f) (tm_dsubst sigma g))
  (tm_dsubst_papp : forall sigma t r,
    tm_dsubst sigma (papp t r) = papp (tm_dsubst sigma t) (dsubst sigma r))
  (tm_dsubst_fst : forall sigma t, tm_dsubst sigma (fst t) = fst (tm_dsubst sigma t))
  (tm_dsubst_snd : forall sigma t, tm_dsubst sigma (snd t) = snd (tm_dsubst sigma t))
  (ocomp_on_def : forall a Gamma A t, ocomp_on a Gamma A t =
    (forall rho, entails [] (csubst rho a) ->
     ocomp (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho t)))
  (kan_comp_def : forall A, kan_comp A =
    (forall Gamma r r' a t b,
     wf_ctx [] Gamma -> kan_ok [] Gamma A r r' a t b -> ocompty (dshift_ctx Gamma) A ->
     ocomp_on (cshift a) (dshift_ctx Gamma) A t -> ocomp Gamma (ty_dsubst1 r A) b ->
     ocomp Gamma (ty_dsubst1 r' A) (com A r r' a t b))).

(** C1a's laws, and the row's laws of substitution. *)
Hypotheses
  (csubst_comp : forall sigma tau a,
    csubst sigma (csubst tau a) = csubst (fun n => dsubst sigma (tau n)) a)
  (dctx_id : forall Gamma, dctx dvar Gamma = Gamma)
  (dctx_comp : forall sigma tau Gamma,
    dctx tau (dctx sigma Gamma) = dctx (fun n => dsubst tau (sigma n)) Gamma)
  (dctx_dshift : forall Gamma, dctx dshift Gamma = dshift_ctx Gamma)
  (ty_dsubst_id : forall A, ty_dsubst dvar A = A)
  (tm_dsubst_id : forall t, tm_dsubst dvar t = t)
  (ty_dsubst_comp : forall A sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A)
  (tm_dsubst_comp : forall t sigma tau,
    tm_dsubst sigma (tm_dsubst tau t) = tm_dsubst (fun n => dsubst sigma (tau n)) t)
  (ty_dsubst_equiv : forall sigma T B,
    ty_dsubst sigma (equiv T B) = equiv (ty_dsubst sigma T) (ty_dsubst sigma B))
  (ty_dsubst1_shift : forall r A, ty_dsubst1 r (ty_dshift A) = A)
  (ty_dsubst_dscons_dshift : forall r rho A, ty_dsubst (dscons r rho) (ty_dshift A) = ty_dsubst rho A)
  (ty_dsubst_hfiber : forall sigma T B f b,
    ty_dsubst sigma (hfiber T B f b)
    = hfiber (ty_dsubst sigma T) (ty_dsubst sigma B) (tm_dsubst sigma f) (tm_dsubst sigma b))
  (hfiber_path_ty : forall B F v g, ty_subst1 g (fpath B F v) = TPath (ty_dshift B) (app F g) v).

(** The row's rules and the lemmas of its judgments that the proofs
    use, at the empty cofibration context where the proofs need no
    other; [kan_ok_tube] is the second component of [kan_ok]. *)
Hypotheses
  (T_fst : forall phi Gamma A B t, has_ty phi Gamma t (TSigma A B) -> has_ty phi Gamma (fst t) A)
  (has_ty_dsubst_cof : forall phi Gamma t A, has_ty phi Gamma t A -> forall sigma,
    has_ty (map (csubst sigma) phi) (dctx sigma Gamma) (tm_dsubst sigma t) (ty_dsubst sigma A))
  (wf_glue_inv : forall Gamma a T f B, wf_ty [] Gamma (TGlue a T f B) ->
    wf_ty [] Gamma B /\ wf_ty [a] Gamma T /\ has_ty [a] Gamma f (equiv T B))
  (kan_ok_tube : forall Gamma A r r' a t b,
    kan_ok [] Gamma A r r' a t b -> has_ty [cshift a] (dshift_ctx Gamma) t A)
  (kan_ok_wglue : forall Gamma a T f B h b c g,
    wf_ty [] Gamma (TGlue a T f B) -> has_ty [a] Gamma h (hfiber T B (equiv_fun f) b) ->
    has_ty [] Gamma b B -> has_ty [c] Gamma g (TGlue a T f B) ->
    tm_eq [c] Gamma (unglue a f g) b B ->
    tm_eq [c; a] Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) b) ->
    kan_ok [] Gamma (ty_dshift B) d1 d0 (cor a c) (wtube a f h c g) b)
  (wglue_fun_eq : forall Gamma a T f B h b c g,
    wf_ty [] Gamma (TGlue a T f B) -> has_ty [a] Gamma h (hfiber T B (equiv_fun f) b) ->
    has_ty [] Gamma b B -> has_ty [c] Gamma g (TGlue a T f B) ->
    tm_eq [c] Gamma (unglue a f g) b B ->
    tm_eq [c; a] Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) b) ->
    tm_eq [a] Gamma (app (equiv_fun f) (fst h))
      (com (ty_dshift B) d1 d0 (cor a c) (wtube a f h c g) b) B).

(** The row's computability and the lemmas of it that the proofs use. *)
Hypotheses
  (ocompty_wf : forall Gamma A, ocompty Gamma A -> wf_ctx [] Gamma /\ wf_ty [] Gamma A)
  (ocompty_dsubst : forall sigma Gamma A,
    ocompty Gamma A -> ocompty (dctx sigma Gamma) (ty_dsubst sigma A))
  (ocompty_glue : forall Gamma a T f B, ocompty Gamma (TGlue a T f B) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TGlue a T f B) /\
    (forall rho, ocompty (dctx rho Gamma) (ty_dsubst rho B)) /\
    (forall rho, entails [] (csubst rho a) ->
       ocompty (dctx rho Gamma) (ty_dsubst rho T) /\
       ocomp (dctx rho Gamma) (equiv (ty_dsubst rho T) (ty_dsubst rho B)) (tm_dsubst rho f)))
  (ocomp_proj : forall Gamma A B u, ocomp Gamma (TSigma A B) u ->
    ocomp Gamma A (fst u) /\ ocomp Gamma (ty_subst1 (fst u) B) (snd u))
  (ocomp_path : forall Gamma B a0 a1 u, ocomp Gamma (TPath B a0 a1) u <->
    has_ty [] Gamma u (TPath B a0 a1) /\
    (forall rho r,
     ocomp (dctx rho Gamma) (ty_dsubst (dscons r rho) B) (papp (tm_dsubst rho u) r)))
  (ocomp_glue_intro : forall Gamma a T f B t b,
    ocompty Gamma (TGlue a T f B) -> has_ty [a] Gamma t T ->
    tm_eq [a] Gamma (app (equiv_fun f) t) b B ->
    (forall rho, entails [] (csubst rho a) ->
     ocomp (dctx rho Gamma) (ty_dsubst rho T) (tm_dsubst rho t)) ->
    ocomp Gamma B b -> ocomp Gamma (TGlue a T f B) (glue a t b))
  (ocomp_unglue_any : forall Gamma a T f B u,
    ocompty Gamma (TGlue a T f B) -> ocomp Gamma (TGlue a T f B) u ->
    has_ty [a] Gamma f (equiv T B) -> ocomp Gamma B (unglue a f u))
  (ocomp_on_split : forall Gamma A a t b u,
    ocompty Gamma A -> has_ty [cor a b] Gamma (tsplit a t b u) A ->
    ocomp_on a Gamma A t -> ocomp_on b Gamma A u ->
    ocomp_on (cor a b) Gamma A (tsplit a t b u))
  (ocomp_on_dsubst : forall a Gamma A t sigma,
    ocomp_on a Gamma A t ->
    ocomp_on (csubst sigma a) (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma t)).

(** * Two systems of a weakened line *)

(** [unglue] of a term computable where [c] holds. *)
Lemma ocomp_on_unglue c Gamma a T f B g :
  ocompty Gamma (TGlue a T f B) -> ocomp_on c Gamma (TGlue a T f B) g ->
  ocomp_on c Gamma B (unglue a f g).
Proof.
  rewrite !ocomp_on_def; intros HA Hg rho Hr; destruct (ocompty_wf _ _ HA) as [_ Hw].
  destruct (wf_glue_inv _ _ _ _ _ Hw) as (_ & _ & Hf).
  pose proof (ocompty_dsubst rho _ _ HA) as HAr; rewrite ty_dsubst_glue in HAr.
  pose proof (has_ty_dsubst_cof _ _ _ _ Hf rho) as Hfr.
  cbn [map] in Hfr; rewrite ty_dsubst_equiv in Hfr.
  specialize (Hg rho Hr); rewrite ty_dsubst_glue in Hg; rewrite tm_dsubst_unglue.
  exact (ocomp_unglue_any _ _ _ _ _ _ HAr Hg Hfr).
Qed.

(** A path computable where [a] holds, applied to the fresh dimension
    of the weakened line. *)
Lemma ocomp_on_papp_shift a Gamma A p :
  (forall rho, entails [] (csubst rho a) -> exists x y,
     ocomp (dctx rho Gamma) (TPath (ty_dshift (ty_dsubst rho A)) x y) (tm_dsubst rho p)) ->
  ocomp_on (cshift a) (dshift_ctx Gamma) (ty_dshift A) (papp (tm_dshift p) (dvar 0)).
Proof.
  rewrite ocomp_on_def; intros H theta Hth; set (nu := fun n => dsubst theta (dshift n)).
  rewrite cshift_def, csubst_comp in Hth; fold nu in Hth.
  destruct (H nu Hth) as (x & y & Hp).
  apply ocomp_path in Hp as [_ Hp]; specialize (Hp dvar (dsubst theta (dvar 0))).
  rewrite dctx_id, tm_dsubst_id, ty_dsubst_dscons_dshift, ty_dsubst_id in Hp.
  rewrite <- dctx_dshift, dctx_comp, ty_dshift_def, ty_dsubst_comp; fold nu.
  rewrite tm_dsubst_papp, tm_dshift_def, tm_dsubst_comp; fold nu; exact Hp.
Qed.

(** * Weak glue *)

Theorem ocomp_wglue Gamma a T f B h b c g :
  kan_comp (ty_dshift B) -> ocompty Gamma (TGlue a T f B) ->
  has_ty [a] Gamma h (hfiber T B (equiv_fun f) b) -> has_ty [] Gamma b B ->
  has_ty [c] Gamma g (TGlue a T f B) -> tm_eq [c] Gamma (unglue a f g) b B ->
  tm_eq [c; a] Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) b) ->
  ocomp_on a Gamma (hfiber T B (equiv_fun f) b) h -> ocomp Gamma B b ->
  ocomp_on c Gamma (TGlue a T f B) g ->
  ocomp Gamma (TGlue a T f B) (wglue a f B h b c g).
Proof.
  intros HK HA Hh Hb Hg Ev Eh Hhc Hbc Hgc.
  destruct (proj1 (ocompty_glue _ _ _ _ _) HA) as (HG & Hw & HBc & _).
  pose proof (kan_ok_wglue _ _ _ _ _ _ _ _ _ Hw Hh Hb Hg Ev Eh) as Hk.
  pose proof (HBc dvar) as HB0; rewrite dctx_id, ty_dsubst_id in HB0.
  assert (HBs : ocompty (dshift_ctx Gamma) (ty_dshift B))
    by (rewrite <- dctx_dshift, ty_dshift_def; exact (ocompty_dsubst dshift _ _ HB0)).
  rewrite wglue_def; apply ocomp_glue_intro;
    [exact HA | rewrite hfiber_def in Hh; exact (T_fst _ _ _ _ _ Hh)
      | exact (wglue_fun_eq _ _ _ _ _ _ _ _ _ Hw Hh Hb Hg Ev Eh) | |].
  - (* Where [α] holds, the fiber's first component. *)
    rewrite ocomp_on_def in Hhc; intros rho Ha; specialize (Hhc rho Ha).
    rewrite ty_dsubst_hfiber, hfiber_def in Hhc.
    rewrite tm_dsubst_fst; exact (proj1 (ocomp_proj _ _ _ _ Hhc)).
  - (* The [com] in [B]: on [α] the fiber's path, on [β] the [unglue]. *)
    rewrite kan_comp_def in HK; pose proof (HK Gamma d1 d0 _ _ _ HG Hk) as H.
    rewrite !ty_dsubst1_shift in H; apply H; clear H; [exact HBs | | exact Hbc].
    pose proof (kan_ok_tube _ _ _ _ _ _ _ Hk) as Ht.
    rewrite (cshift_def (cor a c)), csubst_cor, <- !cshift_def in Ht |- *.
    apply ocomp_on_split; [exact HBs | exact Ht | |].
    + apply ocomp_on_papp_shift; intros rho Ha.
      rewrite ocomp_on_def in Hhc; specialize (Hhc rho Ha).
      rewrite ty_dsubst_hfiber, hfiber_def in Hhc.
      apply ocomp_proj in Hhc as [_ Hs]; rewrite hfiber_path_ty in Hs.
      rewrite tm_dsubst_snd; eexists; eexists; exact Hs.
    + rewrite cshift_def, <- dctx_dshift, ty_dshift_def, tm_dshift_def.
      exact (ocomp_on_dsubst _ _ _ _ dshift (ocomp_on_unglue _ _ _ _ _ _ _ HA Hgc)).
Qed.

End OpenWeakGlue.
