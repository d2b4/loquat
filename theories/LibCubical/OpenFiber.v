(** Computability of the homotopy fiber for open terms, generic over
    the terms, the judgments and the computability of the cubical rows
    with Glue types: the fiber of a computable function over a
    computable element is a computable type, [com] in it is computable
    when it is in the fiber's components, and, where the cofibration
    holds, [glue_to_fiber] of a computable element of a Glue type is
    computable in the fiber over its [unglue]. As in [OpenInstances.v],
    each lemma takes C1a's dimensions and cofibrations, the row's
    syntax, judgments and computability, and the rules and lemmas its
    proof uses as arguments, every one of them in the order of the
    section below, so that a row takes a lemma as [gen x] with a
    notation [gen] that supplies them. The row's definitions of
    [hfiber], [glue_to_fiber], [ocompfam] and its shifts, and its
    computations of substitution and renaming through Σ and Π types and
    of size at path types, are hypotheses that it proves by [eq_refl].

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's and C3's [OpenFiber.v] (CartesianGlue,
    CartesianCircle), written for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.7 ([HFiber], p. 443) and
    §2.11 ([glue_to_fiber], p. 448), with the computability predicates
    of Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2,
    §3 (Cases Si-C and Pa-C, pp. 7–8).

    System: LibCubical. Layer: semantic metatheory.
    Dependencies: LibRen.Renamings, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.LibRen Require Import Renamings.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section OpenFiber.

(** C1a's dimension terms and substitutions, cofibrations, their
    substitution and entailment. *)
Variables (dim cof : Type) (dvar : nat -> dim) (d0 d1 : dim)
  (dsubst : (nat -> dim) -> dim -> dim)
  (dscons : dim -> (nat -> dim) -> nat -> dim) (dshift : nat -> dim)
  (csubst : (nat -> dim) -> cof -> cof) (entails : list cof -> cof -> Prop).

(** The row's syntax, operations, judgments, computability and
    definitions. *)
Variables (ty tm : Type) (TPi TSigma : ty -> ty -> ty) (TPath : ty -> tm -> tm -> ty)
  (TGlue : cof -> ty -> tm -> ty -> ty) (var : nat -> tm) (app pair : tm -> tm -> tm)
  (plam : tm -> tm) (unglue : cof -> tm -> tm -> tm)
  (equiv : ty -> ty -> ty) (equiv_fun : tm -> tm) (hfiber : ty -> ty -> tm -> tm -> ty)
  (glue_to_fiber : cof -> tm -> tm -> tm)
  (ty_dsubst : (nat -> dim) -> ty -> ty) (tm_dsubst : (nat -> dim) -> tm -> tm)
  (ty_ren : (nat -> nat) -> ty -> ty) (tm_ren : (nat -> nat) -> tm -> tm)
  (ty_subst1 : tm -> ty -> ty) (ty_dsubst1 : dim -> ty -> ty)
  (ty_dshift : ty -> ty) (tm_dshift : tm -> tm) (ty_size : ty -> nat)
  (wf_ctx : list cof -> list ty -> Prop)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (ty_eq : list cof -> list ty -> ty -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop)
  (ren_ok : (nat -> nat) -> list ty -> list ty -> Prop)
  (ocompty : list ty -> ty -> Prop) (ocomp : list ty -> ty -> tm -> Prop)
  (ocompfam : list ty -> ty -> ty -> Prop) (kan_comp : ty -> Prop).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** The second component of the fiber of [F] over [v], under the
    binder of the first. *)
Local Notation fpath B F v :=
  (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v)).

(** The row's definitions and computations, which it proves by
    [eq_refl]. *)
Hypotheses
  (hfiber_def : forall T B f b, hfiber T B f b = TSigma T (fpath B f b))
  (glue_to_fiber_def : forall a f g,
    glue_to_fiber a f g = pair g (plam (tm_dshift (unglue a f g))))
  (ty_dshift_def : forall A, ty_dshift A = ty_dsubst dshift A)
  (tm_dshift_def : forall t, tm_dshift t = tm_dsubst dshift t)
  (ty_dsubst_pi : forall sigma A B,
    ty_dsubst sigma (TPi A B) = TPi (ty_dsubst sigma A) (ty_dsubst sigma B))
  (ty_dsubst_sigma : forall sigma A B,
    ty_dsubst sigma (TSigma A B) = TSigma (ty_dsubst sigma A) (ty_dsubst sigma B))
  (ty_ren_pi : forall xi A B, ty_ren xi (TPi A B) = TPi (ty_ren xi A) (ty_ren (up_ren xi) B))
  (ty_size_path : forall A a0 a1, ty_size (TPath A a0 a1) = S (ty_size A))
  (ocompfam_def : forall Gamma A B, ocompfam Gamma A B =
    forall rho xi Delta, ren_ok xi (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
    ocompty Delta (ty_ren xi (ty_dsubst rho A)) /\
    (forall a, ocomp Delta (ty_ren xi (ty_dsubst rho A)) a ->
       ocompty Delta (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst rho B)))) /\
    (forall a a', ocomp Delta (ty_ren xi (ty_dsubst rho A)) a ->
       ocomp Delta (ty_ren xi (ty_dsubst rho A)) a' ->
       tm_eq [] Delta a a' (ty_ren xi (ty_dsubst rho A)) ->
       ty_eq [] Delta (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst rho B)))
         (ty_subst1 a' (ty_ren (up_ren xi) (ty_dsubst rho B))))).

(** C1a's laws, and the row's laws of substitution, renaming and size;
    the row proves [ty_dsubst_fpath] and [ty_ren_fpath] from the second
    component of its laws of [hfiber]. *)
Hypotheses
  (csubst_id : forall a, csubst dvar a = a)
  (dctx_id : forall Gamma, dctx dvar Gamma = Gamma)
  (ty_dsubst_id : forall A, ty_dsubst dvar A = A)
  (tm_dsubst_id : forall t, tm_dsubst dvar t = t)
  (ty_dsubst_ren : forall A sigma xi, ty_dsubst sigma (ty_ren xi A) = ty_ren xi (ty_dsubst sigma A))
  (ty_ren_up_shift : forall xi C, ty_ren (up_ren xi) (ty_ren S C) = ty_ren S (ty_ren xi C))
  (ty_subst1_shift : forall v B, ty_subst1 v (ty_ren S B) = B)
  (ty_dsubst1_shift : forall r A, ty_dsubst1 r (ty_dshift A) = A)
  (ty_dsubst_dscons_dshift : forall r rho A, ty_dsubst (dscons r rho) (ty_dshift A) = ty_dsubst rho A)
  (tm_dsubst_dscons_dshift : forall r rho t,
    tm_dsubst (dscons r rho) (tm_dsubst dshift t) = tm_dsubst rho t)
  (hfiber_path_ty : forall B F v g, ty_subst1 g (fpath B F v) = TPath (ty_dshift B) (app F g) v)
  (ty_dsubst_fpath : forall sigma B F v,
    ty_dsubst sigma (fpath B F v) = fpath (ty_dsubst sigma B) (tm_dsubst sigma F) (tm_dsubst sigma v))
  (ty_ren_fpath : forall xi B F v,
    ty_ren (up_ren xi) (fpath B F v) = fpath (ty_ren xi B) (tm_ren xi F) (tm_ren xi v))
  (ty_size_pos : forall A, 0 < ty_size A)
  (ty_size_dsubst : forall sigma A, ty_size (ty_dsubst sigma A) = ty_size A)
  (ty_size_ren : forall xi A, ty_size (ty_ren xi A) = ty_size A).

(** The row's rules and the lemmas of its judgments that the proofs
    use, at the empty cofibration context where the proofs need no
    other. *)
Hypotheses
  (W_path : forall Gamma A a0 a1,
    wf_ty [] (dctx dshift Gamma) A -> has_ty [] Gamma a0 (ty_dsubst1 d0 A) ->
    has_ty [] Gamma a1 (ty_dsubst1 d1 A) -> wf_ty [] Gamma (TPath A a0 a1))
  (wf_ty_dshift : forall Gamma A, wf_ty [] Gamma A -> wf_ty [] (dctx dshift Gamma) (ty_dshift A))
  (hfiber_wf : forall Gamma T B f b,
    wf_ty [] Gamma T -> wf_ty [] Gamma B -> has_ty [] Gamma f (TPi T (ty_ren S B)) ->
    has_ty [] Gamma b B -> wf_ty [] Gamma (hfiber T B f b))
  (wf_sigma_inv : forall Gamma A B,
    wf_ty [] Gamma (TSigma A B) -> wf_ty [] Gamma A /\ wf_ty [] (A :: Gamma) B)
  (ty_eq_subst1_arg : forall Gamma C u u' B,
    wf_ctx [] Gamma -> wf_ty [] (B :: Gamma) C -> has_ty [] Gamma u B ->
    tm_eq [] Gamma u u' B -> ty_eq [] Gamma (ty_subst1 u C) (ty_subst1 u' C))
  (wf_glue_inv : forall Gamma a T f B, wf_ty [] Gamma (TGlue a T f B) ->
    wf_ty [] Gamma B /\ wf_ty [a] Gamma T /\ has_ty [a] Gamma f (equiv T B))
  (glue_to_fiber_parts : forall Gamma a T f B g v,
    wf_ty [] Gamma (TGlue a T f B) -> entails [] a -> has_ty [] Gamma g (TGlue a T f B) ->
    has_ty [] Gamma v B -> tm_eq [] Gamma (unglue a f g) v B ->
    wf_ty [] Gamma T /\ wf_ty [] (T :: Gamma) (fpath B (equiv_fun f) v) /\
    has_ty [] Gamma g T /\
    has_ty [] Gamma (plam (tm_dshift (unglue a f g))) (TPath (ty_dshift B) (app (equiv_fun f) g) v)).

(** The row's computability and the lemmas of it that the proofs use;
    [ocomp_equiv_fun] is the first component of a computable pair. *)
Hypotheses
  (ocompty_wf : forall Gamma A, ocompty Gamma A -> wf_ctx [] Gamma /\ wf_ty [] Gamma A)
  (ocomp_typed : forall Gamma A u, ocomp Gamma A u -> has_ty [] Gamma u A)
  (ocompty_path : forall Gamma B a0 a1, ocompty Gamma (TPath B a0 a1) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TPath B a0 a1) /\
    (forall rho r, ocompty (dctx rho Gamma) (ty_dsubst (dscons r rho) B)) /\
    ocomp Gamma (ty_dsubst1 d0 B) a0 /\ ocomp Gamma (ty_dsubst1 d1 B) a1)
  (ocompty_sigma : forall Gamma A B, ocompty Gamma (TSigma A B) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TSigma A B) /\ ocompfam Gamma A B)
  (ocompty_glue : forall Gamma a T f B, ocompty Gamma (TGlue a T f B) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TGlue a T f B) /\
    (forall rho, ocompty (dctx rho Gamma) (ty_dsubst rho B)) /\
    (forall rho, entails [] (csubst rho a) ->
       ocompty (dctx rho Gamma) (ty_dsubst rho T) /\
       ocomp (dctx rho Gamma) (equiv (ty_dsubst rho T) (ty_dsubst rho B)) (tm_dsubst rho f)))
  (ocompty_dsubst : forall sigma Gamma A,
    ocompty Gamma A -> ocompty (dctx sigma Gamma) (ty_dsubst sigma A))
  (ocomp_dsubst : forall sigma Gamma A u,
    ocomp Gamma A u -> ocomp (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma u))
  (ocompty_ren : forall xi Gamma Delta A,
    ren_ok xi Gamma Delta -> wf_ctx [] Delta -> ocompty Gamma A -> ocompty Delta (ty_ren xi A))
  (ocomp_ren : forall xi Gamma Delta A u,
    ren_ok xi Gamma Delta -> wf_ctx [] Delta -> ocomp Gamma A u ->
    ocomp Delta (ty_ren xi A) (tm_ren xi u))
  (ocomp_app_here : forall Gamma A B u a,
    wf_ctx [] Gamma -> ocomp Gamma (TPi A B) u -> ocomp Gamma A a ->
    ocomp Gamma (ty_subst1 a B) (app u a))
  (ocomp_pair : forall Delta A B u v,
    ocompty Delta (TSigma A B) -> ocomp Delta A u -> ocomp Delta (ty_subst1 u B) v ->
    ocomp Delta (TSigma A B) (pair u v))
  (ocomp_plam : forall Delta A a0 a1 t,
    wf_ctx [] Delta -> has_ty [] Delta (plam t) (TPath A a0 a1) ->
    (forall rho r,
     ocompty (dctx rho Delta) (ty_dsubst (dscons r rho) A) /\
     ocomp (dctx rho Delta) (ty_dsubst (dscons r rho) A) (tm_dsubst (dscons r rho) t)) ->
    ocompty Delta (TPath A a0 a1) /\ ocomp Delta (TPath A a0 a1) (plam t))
  (ocomp_equiv_fun : forall Gamma T B f,
    ocomp Gamma (equiv T B) f -> ocomp Gamma (TPi T (ty_ren S B)) (equiv_fun f))
  (ocomp_glue_face : forall Gamma a T f B u,
    ocomp Gamma (TGlue a T f B) u -> entails [] a -> ocomp Gamma T u)
  (ocomp_unglue_any : forall Gamma a T f B u,
    ocompty Gamma (TGlue a T f B) -> ocomp Gamma (TGlue a T f B) u ->
    has_ty [a] Gamma f (equiv T B) -> ocomp Gamma B (unglue a f u))
  (kan_comp_sigma_parts : forall A B,
    (forall C, ty_size C <= ty_size A -> kan_comp C) ->
    (forall C, ty_size C <= ty_size B -> kan_comp C) -> kan_comp (TSigma A B)).

(** * The fiber type *)

(** The path component of the fiber at a computable element. *)
Lemma ocompty_fiber_path Delta T B F a v :
  ocompty Delta B -> ocomp Delta (TPi T (ty_ren S B)) F -> ocomp Delta T a ->
  ocomp Delta B v -> ocompty Delta (TPath (ty_dshift B) (app F a) v).
Proof.
  intros HB HF Ha Hv; destruct (ocompty_wf _ _ HB) as [HD HwB].
  pose proof (ocomp_app_here _ _ _ _ _ HD HF Ha) as HFa; rewrite ty_subst1_shift in HFa.
  apply ocompty_path; split; [exact HD | split; [| split]].
  - apply W_path; [exact (wf_ty_dshift _ _ HwB) | |];
      rewrite ty_dsubst1_shift; [exact (ocomp_typed _ _ _ HFa) | exact (ocomp_typed _ _ _ Hv)].
  - intros rho r; rewrite ty_dsubst_dscons_dshift; exact (ocompty_dsubst rho _ _ HB).
  - rewrite !ty_dsubst1_shift; split; assumption.
Qed.

(** The family of the fiber at the stage itself. *)
Lemma hfiber_fam_here Delta T B F v :
  ocompty Delta T -> ocompty Delta B -> ocomp Delta (TPi T (ty_ren S B)) F ->
  ocomp Delta B v ->
  ocompty Delta T /\
  (forall a, ocomp Delta T a -> ocompty Delta (ty_subst1 a (fpath B F v))) /\
  (forall a a', ocomp Delta T a -> ocomp Delta T a' -> tm_eq [] Delta a a' T ->
     ty_eq [] Delta (ty_subst1 a (fpath B F v)) (ty_subst1 a' (fpath B F v))).
Proof.
  intros HT HB HF Hv; destruct (ocompty_wf _ _ HT) as [HD HwT].
  pose proof (hfiber_wf Delta T B F v HwT (proj2 (ocompty_wf _ _ HB))
    (ocomp_typed _ _ _ HF) (ocomp_typed _ _ _ Hv)) as Hw.
  rewrite hfiber_def in Hw; apply wf_sigma_inv in Hw as [_ HP].
  split; [exact HT | split].
  - intros a Ha; rewrite hfiber_path_ty; exact (ocompty_fiber_path _ _ _ _ _ _ HB HF Ha Hv).
  - intros a a' Ha _ Haa; exact (ty_eq_subst1_arg _ _ _ _ _ HD HP (ocomp_typed _ _ _ Ha) Haa).
Qed.

(** The fiber of a computable function over a computable element is a
    computable type. *)
Theorem ocompty_hfiber Delta T B F v :
  ocompty Delta T -> ocompty Delta B -> ocomp Delta (TPi T (ty_ren S B)) F ->
  ocomp Delta B v -> ocompty Delta (hfiber T B F v).
Proof.
  intros HT HB HF Hv; destruct (ocompty_wf _ _ HT) as [HD HwT].
  pose proof (hfiber_wf Delta T B F v HwT (proj2 (ocompty_wf _ _ HB))
    (ocomp_typed _ _ _ HF) (ocomp_typed _ _ _ Hv)) as Hw.
  rewrite hfiber_def in Hw |- *.
  apply ocompty_sigma; split; [exact HD | split; [exact Hw |]].
  rewrite ocompfam_def; intros rho xi Delta' Hxi HD'.
  rewrite ty_dsubst_fpath, ty_ren_fpath.
  pose proof (ocomp_ren _ _ _ _ _ Hxi HD' (ocomp_dsubst rho _ _ _ HF)) as HF'.
  rewrite ty_dsubst_pi, ty_ren_pi, ty_dsubst_ren, ty_ren_up_shift in HF'.
  exact (hfiber_fam_here _ _ _ _ _ (ocompty_ren _ _ _ _ Hxi HD' (ocompty_dsubst rho _ _ HT))
    (ocompty_ren _ _ _ _ Hxi HD' (ocompty_dsubst rho _ _ HB)) HF'
    (ocomp_ren _ _ _ _ _ Hxi HD' (ocomp_dsubst rho _ _ _ Hv))).
Qed.

(** [com] in the fiber, constant along the line, from [com] at the
    types no larger than its components. *)
Theorem kan_comp_hfiber T B F v :
  (forall C, ty_size C <= ty_size T + ty_size B -> kan_comp C) ->
  kan_comp (ty_dshift (hfiber T B F v)).
Proof.
  intros IH; rewrite ty_dshift_def, hfiber_def, ty_dsubst_sigma, ty_dsubst_fpath.
  pose proof (ty_size_pos T).
  apply kan_comp_sigma_parts; intros C HC; apply IH;
    rewrite ?ty_size_path, ?ty_dshift_def, ?ty_size_dsubst, ?ty_size_ren, ?ty_size_dsubst in HC;
    lia.
Qed.

(** * The fiber of an element of a Glue type *)

(** Where the cofibration holds, [glue_to_fiber a f g] of a computable
    [g] whose [unglue] is [v] is computable in the fiber over [v]. *)
Theorem ocomp_glue_to_fiber Gamma a T f B g v :
  ocompty Gamma (TGlue a T f B) -> entails [] a -> ocomp Gamma (TGlue a T f B) g ->
  ocomp Gamma B v -> tm_eq [] Gamma (unglue a f g) v B ->
  ocomp Gamma (hfiber T B (equiv_fun f) v) (glue_to_fiber a f g).
Proof.
  intros HA Ha Hg Hv Ev.
  destruct (proj1 (ocompty_glue _ _ _ _ _) HA) as (HG & Hw & HB & HT).
  pose proof (HB dvar) as HB0; specialize (HT dvar).
  rewrite dctx_id, ty_dsubst_id in HB0; rewrite dctx_id, csubst_id, !ty_dsubst_id, tm_dsubst_id in HT.
  destruct (HT Ha) as [HTc Hfc].
  pose proof (ocomp_equiv_fun _ _ _ _ Hfc) as Hfun.
  destruct (glue_to_fiber_parts Gamma a T f B g v Hw Ha (ocomp_typed _ _ _ Hg)
    (ocomp_typed _ _ _ Hv) Ev) as (_ & _ & _ & Hp).
  destruct (wf_glue_inv _ _ _ _ _ Hw) as (_ & _ & Hf).
  pose proof (ocompty_hfiber _ _ _ _ _ HTc HB0 Hfun Hv) as HH.
  rewrite hfiber_def in HH |- *; rewrite glue_to_fiber_def.
  apply ocomp_pair; [exact HH | exact (ocomp_glue_face _ _ _ _ _ _ Hg Ha) |].
  rewrite hfiber_path_ty.
  apply (ocomp_plam _ _ _ _ _ HG Hp); intros rho r.
  rewrite ty_dsubst_dscons_dshift, tm_dshift_def, tm_dsubst_dscons_dshift.
  split; [exact (HB rho) |].
  exact (ocomp_dsubst rho _ _ _ (ocomp_unglue_any _ _ _ _ _ _ HA Hg Hf)).
Qed.

End OpenFiber.
