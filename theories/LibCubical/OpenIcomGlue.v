(** Computability of the incoherent composition in a Glue type for
    open terms, generic over the terms, the judgments and the
    computability of the cubical rows with Glue types: [icom_glue] of
    computable parts is computable, given [com] at the types smaller
    than the Glue type. As in [OpenInstances.v], the theorem takes
    C1a's dimensions, cofibrations and instances, the row's syntax,
    judgments and computability, and the rules and lemmas its proof
    uses as arguments, every one of them in the order of the section
    below, so that a row takes it as [gen x] with a notation [gen] that
    supplies them. The row's definitions of [icom_glue], [ocomp_on],
    [kan_comp], its shifts and its substitutions of one dimension, and
    its computations of dimension substitution through [ceq], [dscons],
    [unglue], application, the second projection and an equivalence's
    function and of size at Glue types, are hypotheses that it proves
    by [eq_refl].

    Source: Written here, for the shared cubical library; the statement
    and proof are those of C2's and C3's [OpenWeakGlue.v]
    (CartesianGlue, CartesianCircle), written for the definitions of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, Mathematical Structures
    in Computer Science 31, 2021, published version, §2.11 ([icom],
    p. 449), with the computability predicates of Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, §3.

    System: LibCubical. Layer: semantic metatheory.
    Dependencies: Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

(** An inclusion of explicit lists of cofibrations. *)
Local Ltac inc := intros ? ?; simpl in *; tauto.

Section OpenIcomGlue.

(** C1a's dimension terms and substitutions, cofibrations, their
    substitutions and entailment, and the instances that satisfy
    them. *)
Variables (dim cof : Type) (dvar : nat -> dim) (dsubst : (nat -> dim) -> dim -> dim)
  (dscons : dim -> (nat -> dim) -> nat -> dim) (dshift : nat -> dim)
  (ceq : dim -> dim -> cof) (cor : cof -> cof -> cof)
  (csubst : (nat -> dim) -> cof -> cof) (csubst1 : dim -> cof -> cof) (cshift : cof -> cof)
  (entails : list cof -> cof -> Prop) (sat : (nat -> dim) -> list cof -> Prop).

(** The row's syntax, operations, judgments, computability and
    definitions. *)
Variables (ty tm : Type) (TPi : ty -> ty -> ty) (TGlue : cof -> ty -> tm -> ty -> ty)
  (app : tm -> tm -> tm) (snd : tm -> tm)
  (com : ty -> dim -> dim -> cof -> tm -> tm -> tm)
  (unglue : cof -> tm -> tm -> tm) (tsplit : cof -> tm -> cof -> tm -> tm)
  (contractible : ty -> ty) (equiv : ty -> ty -> ty) (equiv_fun : tm -> tm)
  (hfiber : ty -> ty -> tm -> tm -> ty) (glue_to_fiber : cof -> tm -> tm -> tm)
  (contr_extend : ty -> tm -> cof -> tm -> tm)
  (wglue : cof -> tm -> ty -> tm -> tm -> cof -> tm -> tm)
  (icom_glue : cof -> ty -> tm -> ty -> dim -> dim -> cof -> tm -> tm -> tm)
  (ty_dsubst : (nat -> dim) -> ty -> ty) (tm_dsubst : (nat -> dim) -> tm -> tm)
  (ty_ren : (nat -> nat) -> ty -> ty)
  (ty_dsubst1 : dim -> ty -> ty) (tm_dsubst1 : dim -> tm -> tm)
  (ty_dshift : ty -> ty) (dshift_ctx : list ty -> list ty) (ty_size : ty -> nat)
  (wf_ctx : list cof -> list ty -> Prop)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop)
  (kan_ok : list cof -> list ty -> ty -> dim -> dim -> cof -> tm -> tm -> Prop)
  (ocompty : list ty -> ty -> Prop) (ocomp : list ty -> ty -> tm -> Prop)
  (ocomp_on : cof -> list ty -> ty -> tm -> Prop) (kan_comp : ty -> Prop).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** The parts of [icom_glue a T f B r r' c t b]: the [com] in [B] of
    the [unglue]s, and the tube at [r'] or the base. *)
Local Notation icom_base a f B r r' c t b :=
  (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)).
Local Notation icom_tube r r' c t b := (tsplit c (tm_dsubst1 r' t) (ceq r r') b).

(** The row's definitions and computations, which it proves by
    [eq_refl]. *)
Hypotheses
  (icom_glue_def : forall a T f B r r' c t b, icom_glue a T f B r r' c t b =
    wglue (csubst1 r' a) (tm_dsubst1 r' f) (ty_dsubst1 r' B)
      (contr_extend
         (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f))
            (icom_base a f B r r' c t b))
         (app (snd (tm_dsubst1 r' f)) (icom_base a f B r r' c t b)) (cor c (ceq r r'))
         (glue_to_fiber (csubst1 r' a) (tm_dsubst1 r' f) (icom_tube r r' c t b)))
      (icom_base a f B r r' c t b) (cor c (ceq r r')) (icom_tube r r' c t b))
  (csubst1_def : forall r a, csubst1 r a = csubst (dscons r dvar) a)
  (ty_dsubst1_def : forall r A, ty_dsubst1 r A = ty_dsubst (dscons r dvar) A)
  (tm_dsubst1_def : forall r t, tm_dsubst1 r t = tm_dsubst (dscons r dvar) t)
  (ty_dsubst1_glue : forall r a T f B, ty_dsubst1 r (TGlue a T f B)
    = TGlue (csubst1 r a) (ty_dsubst1 r T) (tm_dsubst1 r f) (ty_dsubst1 r B))
  (ty_dshift_def : forall A, ty_dshift A = ty_dsubst dshift A)
  (csubst_ceq : forall sigma r s, csubst sigma (ceq r s) = ceq (dsubst sigma r) (dsubst sigma s))
  (dscons_0 : forall r sigma, dscons r sigma 0 = r)
  (dscons_S : forall r sigma n, dscons r sigma (S n) = sigma n)
  (tm_dsubst_unglue : forall sigma a f g,
    tm_dsubst sigma (unglue a f g)
    = unglue (csubst sigma a) (tm_dsubst sigma f) (tm_dsubst sigma g))
  (tm_dsubst_app : forall sigma t u, tm_dsubst sigma (app t u) = app (tm_dsubst sigma t) (tm_dsubst sigma u))
  (tm_dsubst_snd : forall sigma t, tm_dsubst sigma (snd t) = snd (tm_dsubst sigma t))
  (tm_dsubst_equiv_fun : forall sigma f, tm_dsubst sigma (equiv_fun f) = equiv_fun (tm_dsubst sigma f))
  (ty_size_glue : forall a T f B, ty_size (TGlue a T f B) = S (ty_size T + ty_size B))
  (ocomp_on_def : forall a Gamma A t, ocomp_on a Gamma A t =
    (forall rho, entails [] (csubst rho a) ->
     ocomp (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho t)))
  (kan_comp_def : forall A, kan_comp A =
    (forall Gamma r r' a t b,
     wf_ctx [] Gamma -> kan_ok [] Gamma A r r' a t b -> ocompty (dshift_ctx Gamma) A ->
     ocomp_on (cshift a) (dshift_ctx Gamma) A t -> ocomp Gamma (ty_dsubst1 r A) b ->
     ocomp Gamma (ty_dsubst1 r' A) (com A r r' a t b))).

(** C1a's laws of cofibrations, entailment and instances. *)
Hypotheses
  (csubst_comp : forall sigma tau a,
    csubst sigma (csubst tau a) = csubst (fun n => dsubst sigma (tau n)) a)
  (csubst1_shift : forall r a, csubst1 r (cshift a) = a)
  (E_hyp : forall phi a, In a phi -> entails phi a)
  (entails_nil_eq : forall r s, entails [] (ceq r s) -> r = s)
  (entails_weaken : forall phi a, entails phi a -> forall psi, incl phi psi -> entails psi a)
  (entails_subst : forall phi a, entails phi a -> forall sigma,
    entails (map (csubst sigma) phi) (csubst sigma a))
  (sat_nil : forall rho, sat rho [])
  (sat_cons : forall rho phi a, sat rho phi -> entails [] (csubst rho a) -> sat rho (a :: phi)).

(** The row's laws of substitution and size. *)
Hypotheses
  (dctx_id : forall Gamma, dctx dvar Gamma = Gamma)
  (dctx_comp : forall sigma tau Gamma,
    dctx tau (dctx sigma Gamma) = dctx (fun n => dsubst tau (sigma n)) Gamma)
  (dctx_dscons_dshift : forall r rho Gamma, dctx (dscons r rho) (dshift_ctx Gamma) = dctx rho Gamma)
  (ty_dsubst_id : forall A, ty_dsubst dvar A = A)
  (ty_dsubst_comp : forall A sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A)
  (tm_dsubst_comp : forall t sigma tau,
    tm_dsubst sigma (tm_dsubst tau t) = tm_dsubst (fun n => dsubst sigma (tau n)) t)
  (ty_dsubst_ext : forall A sigma tau, (forall n, sigma n = tau n) -> ty_dsubst sigma A = ty_dsubst tau A)
  (ty_size_dsubst : forall sigma A, ty_size (ty_dsubst sigma A) = ty_size A)
  (ty_dsubst_glue : forall sigma a T f B,
    ty_dsubst sigma (TGlue a T f B)
    = TGlue (csubst sigma a) (ty_dsubst sigma T) (tm_dsubst sigma f) (ty_dsubst sigma B))
  (ty_dsubst_hfiber : forall sigma T B f b,
    ty_dsubst sigma (hfiber T B f b)
    = hfiber (ty_dsubst sigma T) (ty_dsubst sigma B) (tm_dsubst sigma f) (tm_dsubst sigma b))
  (tm_dsubst_glue_to_fiber : forall sigma a f g,
    tm_dsubst sigma (glue_to_fiber a f g)
    = glue_to_fiber (csubst sigma a) (tm_dsubst sigma f) (tm_dsubst sigma g))
  (tm_dsubst_contr_extend : forall sigma A c b x,
    tm_dsubst sigma (contr_extend A c b x)
    = contr_extend (ty_dsubst sigma A) (tm_dsubst sigma c) (csubst sigma b) (tm_dsubst sigma x)).

(** The lemmas of the row's judgments that the proof uses;
    [has_ty_equiv_fun] is the typing of a pair's first component. *)
Hypotheses
  (icom_glue_parts : forall Gamma a T f B r r' c t b,
    kan_ok [] Gamma (TGlue a T f B) r r' c t b ->
    kan_ok [] Gamma B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b) /\
    has_ty [cor c (ceq r r')] Gamma (icom_tube r r' c t b)
      (TGlue (csubst1 r' a) (ty_dsubst1 r' T) (tm_dsubst1 r' f) (ty_dsubst1 r' B)) /\
    tm_eq [cor c (ceq r r')] Gamma
      (unglue (csubst1 r' a) (tm_dsubst1 r' f) (icom_tube r r' c t b))
      (icom_base a f B r r' c t b) (ty_dsubst1 r' B) /\
    has_ty [cor c (ceq r r'); csubst1 r' a] Gamma
      (glue_to_fiber (csubst1 r' a) (tm_dsubst1 r' f) (icom_tube r r' c t b))
      (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f))
         (icom_base a f B r r' c t b)))
  (has_ty_kan : forall Gamma A r r' a t b,
    kan_ok [] Gamma A r r' a t b -> has_ty [] Gamma (com A r r' a t b) (ty_dsubst1 r' A))
  (wf_glue_inv : forall Gamma a T f B, wf_ty [] Gamma (TGlue a T f B) ->
    wf_ty [] Gamma B /\ wf_ty [a] Gamma T /\ has_ty [a] Gamma f (equiv T B))
  (hfiber_wf : forall phi Gamma T B f b,
    wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) ->
    has_ty phi Gamma b B -> wf_ty phi Gamma (hfiber T B f b))
  (wf_ty_incl : forall phi psi Gamma A, wf_ty phi Gamma A -> incl phi psi -> wf_ty psi Gamma A)
  (has_ty_incl : forall phi psi Gamma t A,
    has_ty phi Gamma t A -> incl phi psi -> has_ty psi Gamma t A)
  (has_ty_equiv_fun : forall phi Gamma T B f,
    has_ty phi Gamma f (equiv T B) -> has_ty phi Gamma (equiv_fun f) (TPi T (ty_ren S B)))
  (has_ty_contr_extend : forall phi Gamma A c b x,
    wf_ty phi Gamma A -> has_ty phi Gamma c (contractible A) -> has_ty (b :: phi) Gamma x A ->
    has_ty phi Gamma (contr_extend A c b x) A /\ tm_eq (b :: phi) Gamma (contr_extend A c b x) x A)
  (has_ty_equiv_contr : forall phi Gamma T B f v,
    has_ty phi Gamma f (equiv T B) -> has_ty phi Gamma v B ->
    has_ty phi Gamma (app (snd f) v) (contractible (hfiber T B (equiv_fun f) v)))
  (has_ty_dsubst_cof : forall phi Gamma t A, has_ty phi Gamma t A -> forall sigma,
    has_ty (map (csubst sigma) phi) (dctx sigma Gamma) (tm_dsubst sigma t) (ty_dsubst sigma A))
  (has_ty_cof_le : forall phi Gamma t A, has_ty phi Gamma t A ->
    forall psi, (forall e, In e phi -> entails psi e) -> has_ty psi Gamma t A)
  (tm_eq_inst : forall phi Gamma t u A rho, tm_eq phi Gamma t u A -> sat rho phi ->
    tm_eq [] (dctx rho Gamma) (tm_dsubst rho t) (tm_dsubst rho u) (ty_dsubst rho A))
  (wf_ctx_dsubst : forall sigma Gamma, wf_ctx [] Gamma -> wf_ctx [] (dctx sigma Gamma)).

(** The row's computability and the lemmas of it that the proof uses;
    [ocomp_equiv_fun] is the first component of a computable pair. *)
Hypotheses
  (ocompty_wf : forall Gamma A, ocompty Gamma A -> wf_ctx [] Gamma /\ wf_ty [] Gamma A)
  (ocompty_dsubst : forall sigma Gamma A,
    ocompty Gamma A -> ocompty (dctx sigma Gamma) (ty_dsubst sigma A))
  (ocomp_dsubst : forall sigma Gamma A u,
    ocomp Gamma A u -> ocomp (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma u))
  (ocompty_glue : forall Gamma a T f B, ocompty Gamma (TGlue a T f B) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TGlue a T f B) /\
    (forall rho, ocompty (dctx rho Gamma) (ty_dsubst rho B)) /\
    (forall rho, entails [] (csubst rho a) ->
       ocompty (dctx rho Gamma) (ty_dsubst rho T) /\
       ocomp (dctx rho Gamma) (equiv (ty_dsubst rho T) (ty_dsubst rho B)) (tm_dsubst rho f)))
  (ocomp_unglue_any : forall Gamma a T f B u,
    ocompty Gamma (TGlue a T f B) -> ocomp Gamma (TGlue a T f B) u ->
    has_ty [a] Gamma f (equiv T B) -> ocomp Gamma B (unglue a f u))
  (ocomp_equiv_fun : forall Gamma T B f,
    ocomp Gamma (equiv T B) f -> ocomp Gamma (TPi T (ty_ren S B)) (equiv_fun f))
  (ocomp_on_split : forall Gamma A a t b u,
    ocompty Gamma A -> has_ty [cor a b] Gamma (tsplit a t b u) A ->
    ocomp_on a Gamma A t -> ocomp_on b Gamma A u ->
    ocomp_on (cor a b) Gamma A (tsplit a t b u))
  (ocomp_on_dsubst : forall a Gamma A t sigma,
    ocomp_on a Gamma A t ->
    ocomp_on (csubst sigma a) (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma t))
  (ocomp_on_unglue : forall c Gamma a T f B g,
    ocompty Gamma (TGlue a T f B) -> ocomp_on c Gamma (TGlue a T f B) g ->
    ocomp_on c Gamma B (unglue a f g))
  (ocompty_hfiber : forall Delta T B F v,
    ocompty Delta T -> ocompty Delta B -> ocomp Delta (TPi T (ty_ren S B)) F ->
    ocomp Delta B v -> ocompty Delta (hfiber T B F v))
  (kan_comp_hfiber : forall T B F v,
    (forall C, ty_size C <= ty_size T + ty_size B -> kan_comp C) ->
    kan_comp (ty_dshift (hfiber T B F v)))
  (ocomp_equiv_contr : forall Delta T B f v,
    wf_ctx [] Delta -> ocomp Delta (equiv T B) f -> ocomp Delta B v ->
    ocomp Delta (contractible (hfiber T B (equiv_fun f) v)) (app (snd f) v))
  (ocomp_contr_extend : forall Gamma A c b x,
    kan_comp (ty_dshift A) -> ocompty Gamma A -> ocomp Gamma (contractible A) c ->
    has_ty [b] Gamma x A -> ocomp_on b Gamma A x -> ocomp Gamma A (contr_extend A c b x))
  (ocomp_glue_to_fiber : forall Gamma a T f B g v,
    ocompty Gamma (TGlue a T f B) -> entails [] a -> ocomp Gamma (TGlue a T f B) g ->
    ocomp Gamma B v -> tm_eq [] Gamma (unglue a f g) v B ->
    ocomp Gamma (hfiber T B (equiv_fun f) v) (glue_to_fiber a f g))
  (ocomp_wglue : forall Gamma a T f B h b c g,
    kan_comp (ty_dshift B) -> ocompty Gamma (TGlue a T f B) ->
    has_ty [a] Gamma h (hfiber T B (equiv_fun f) b) -> has_ty [] Gamma b B ->
    has_ty [c] Gamma g (TGlue a T f B) -> tm_eq [c] Gamma (unglue a f g) b B ->
    tm_eq [c; a] Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) b) ->
    ocomp_on a Gamma (hfiber T B (equiv_fun f) b) h -> ocomp Gamma B b ->
    ocomp_on c Gamma (TGlue a T f B) g ->
    ocomp Gamma (TGlue a T f B) (wglue a f B h b c g)).

(** * The incoherent composition *)

(** By [ocomp_wglue]: the [com] [b'] of the [unglue]s is a [com] in
    [B]; the tube [g] is the tube at [r'] or the base; where [α] holds
    at [r'], [g]'s fiber is computable, and so is its extension by the
    contraction that the equivalence at [r'] gives, by [com] in the
    fiber. *)
Theorem ocomp_icom_glue Gamma a T f B r r' c t b :
  (forall C, ty_size C < ty_size (TGlue a T f B) -> kan_comp C) ->
  wf_ctx [] Gamma -> kan_ok [] Gamma (TGlue a T f B) r r' c t b ->
  ocompty (dshift_ctx Gamma) (TGlue a T f B) ->
  ocomp_on (cshift c) (dshift_ctx Gamma) (TGlue a T f B) t ->
  ocomp Gamma (ty_dsubst1 r (TGlue a T f B)) b ->
  ocomp Gamma (ty_dsubst1 r' (TGlue a T f B)) (icom_glue a T f B r r' c t b).
Proof.
  intros IH HG Hk HA Ht Hb.
  destruct (icom_glue_parts _ _ _ _ _ _ _ _ _ _ Hk) as (HkB & Hg & Eu & Hx).
  assert (Hst : forall s, ocompty Gamma (ty_dsubst1 s (TGlue a T f B))).
  { intros s; pose proof (ocompty_dsubst (dscons s dvar) _ _ HA) as H.
    rewrite dctx_dscons_dshift, dctx_id in H; rewrite ty_dsubst1_def; exact H. }
  pose proof (Hst r') as HA'; pose proof (Hst r) as HAr; clear Hst.
  (* the base, at the instances where [r] and [r'] agree *)
  assert (Hbr : forall rho, dsubst rho r = dsubst rho r' ->
    ocomp (dctx rho Gamma) (ty_dsubst rho (ty_dsubst1 r' (TGlue a T f B))) (tm_dsubst rho b)).
  { intros rho Hr.
    replace (ty_dsubst rho (ty_dsubst1 r' (TGlue a T f B)))
      with (ty_dsubst rho (ty_dsubst1 r (TGlue a T f B))).
    - exact (ocomp_dsubst rho _ _ _ Hb).
    - rewrite !ty_dsubst1_def, !ty_dsubst_comp; apply ty_dsubst_ext.
      intros [|n]; rewrite ?dscons_0, ?dscons_S; [exact Hr | reflexivity]. }
  rewrite ty_dsubst1_glue in HAr, Hb, HA', Hbr |- *.
  pose proof (proj2 (ocompty_wf _ _ HAr)) as Hwr.
  rewrite icom_glue_def.
  set (a' := csubst1 r' a) in *; set (f' := tm_dsubst1 r' f) in *;
    set (B' := ty_dsubst1 r' B) in *; set (T' := ty_dsubst1 r' T) in *.
  set (b' := icom_base a f B r r' c t b) in *.
  set (d := cor c (ceq r r')) in *; set (g := icom_tube r r' c t b) in *.
  set (A := hfiber T' B' (equiv_fun f') b') in *.
  destruct (proj1 (ocompty_glue _ _ _ _ _) HA) as (_ & _ & HBc & _).
  destruct (proj1 (ocompty_glue _ _ _ _ _) HA') as (_ & Hw' & HBc' & HTc').
  destruct (wf_glue_inv _ _ _ _ _ Hw') as (HB' & HT' & Hf').
  destruct (wf_glue_inv _ _ _ _ _ Hwr) as (_ & _ & Hfr).
  pose proof (has_ty_kan _ _ _ _ _ _ _ HkB) as Hb'.
  (* the composition [b'] of the [unglue]s, in [B] *)
  assert (Hb'c : ocomp Gamma B' b').
  { pose proof (HBc dvar) as HB0; rewrite dctx_id, ty_dsubst_id in HB0.
    pose proof (IH B ltac:(rewrite ty_size_glue; lia)) as K; rewrite kan_comp_def in K.
    apply (K _ _ _ _ _ _ HG HkB HB0).
    - exact (ocomp_on_unglue _ _ _ _ _ _ _ HA Ht).
    - exact (ocomp_unglue_any _ _ _ _ _ _ HAr Hb Hfr). }
  (* the tube [g], in the Glue type at [r'] *)
  assert (Hgc : ocomp_on d Gamma (TGlue a' T' f' B') g).
  { apply ocomp_on_split; [exact HA' | exact Hg | |].
    - pose proof (ocomp_on_dsubst _ _ _ _ (dscons r' dvar) Ht) as H.
      rewrite <- csubst1_def, csubst1_shift, dctx_dscons_dshift, dctx_id, <- ty_dsubst1_def,
        <- tm_dsubst1_def, ty_dsubst1_glue in H.
      exact H.
    - rewrite ocomp_on_def; intros rho Hr; rewrite csubst_ceq in Hr; apply entails_nil_eq in Hr.
      exact (Hbr rho Hr). }
  rewrite ocomp_on_def in Hgc.
  (* the fiber of [g], where [a'] and [d] hold *)
  assert (Hxs : forall sigma, entails [] (csubst sigma a') -> entails [] (csubst sigma d) ->
    ocomp (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma (glue_to_fiber a' f' g))).
  { intros sigma Ha Hd; unfold A; rewrite ty_dsubst_hfiber, tm_dsubst_glue_to_fiber.
    rewrite tm_dsubst_equiv_fun.
    pose proof (ocompty_dsubst sigma _ _ HA') as HAs; rewrite ty_dsubst_glue in HAs.
    pose proof (Hgc sigma Hd) as Hgs; rewrite ty_dsubst_glue in Hgs.
    apply (ocomp_glue_to_fiber _ _ _ _ _ _ _ HAs Ha Hgs (ocomp_dsubst sigma _ _ _ Hb'c)).
    pose proof (tm_eq_inst _ _ _ _ _ sigma Eu (sat_cons _ _ _ (sat_nil _) Hd)) as H.
    rewrite tm_dsubst_unglue in H; exact H. }
  (* its extension, where [a'] holds *)
  assert (HwA : wf_ty [a'] Gamma A)
    by (apply hfiber_wf; [exact HT' | eapply wf_ty_incl; [exact HB' | inc] |
        exact (has_ty_equiv_fun _ _ _ _ _ Hf') | eapply has_ty_incl; [exact Hb' | inc]]).
  destruct (has_ty_contr_extend _ _ _ _ _ _ HwA
    (has_ty_equiv_contr _ _ _ _ _ _ Hf' (has_ty_incl [] [a'] _ _ _ Hb' ltac:(inc))) Hx)
    as [Hh Eh].
  apply ocomp_wglue; [| exact HA' | exact Hh | exact Hb' | exact Hg | exact Eu | exact Eh | |
    exact Hb'c | rewrite ocomp_on_def; exact Hgc].
  - apply IH; unfold B'; rewrite ty_dshift_def, ty_dsubst1_def, !ty_size_dsubst, ty_size_glue; lia.
  - rewrite ocomp_on_def; intros rho Ha; rewrite tm_dsubst_contr_extend.
    destruct (HTc' rho Ha) as [HTr Hfr'].
    apply ocomp_contr_extend.
    + unfold A; rewrite ty_dsubst_hfiber; apply kan_comp_hfiber; intros C HC; apply IH.
      unfold T', B' in HC; rewrite !ty_dsubst1_def, !ty_size_dsubst in HC.
      rewrite ty_size_glue; lia.
    + unfold A; rewrite ty_dsubst_hfiber, tm_dsubst_equiv_fun.
      apply ocompty_hfiber; [exact HTr | exact (HBc' rho) | exact (ocomp_equiv_fun _ _ _ _ Hfr') |
        exact (ocomp_dsubst rho _ _ _ Hb'c)].
    + unfold A; rewrite ty_dsubst_hfiber, tm_dsubst_app, tm_dsubst_snd, tm_dsubst_equiv_fun.
      exact (ocomp_equiv_contr _ _ _ _ _ (wf_ctx_dsubst rho _ HG) Hfr'
        (ocomp_dsubst rho _ _ _ Hb'c)).
    + pose proof (has_ty_dsubst_cof _ _ _ _ Hx rho) as Hxr; cbn [map] in Hxr.
      apply (has_ty_cof_le _ _ _ _ Hxr).
      intros e [<- | [<- | []]]; [apply E_hyp; now left |].
      apply (entails_weaken _ _ Ha); intros ? [].
    + rewrite ocomp_on_def; intros theta Hth; rewrite dctx_comp, ty_dsubst_comp, tm_dsubst_comp.
      rewrite csubst_comp in Hth; apply Hxs; [| exact Hth].
      pose proof (entails_subst _ _ Ha theta) as H; cbn [map] in H; now rewrite csubst_comp in H.
Qed.

End OpenIcomGlue.
