(** Computability of the introduction and elimination of Glue types
    for open terms, generic over the terms, the judgments and the
    computability of the cubical rows with Glue types: [unglue] of a
    computable element of a computable Glue type is computable, through
    the function of the type's equivalence where the cofibration holds;
    and [glue] of computable parts is computable, its [unglue] reducing
    to the part in the base. As in [OpenInstances.v], each lemma takes
    C1a's cofibrations and their entailment, the row's syntax,
    judgments and computability, and the rules and lemmas its proof
    uses as arguments, every one of them in the order of the section
    below, so that a row takes a lemma as [gen x] with a notation [gen]
    that supplies them. The row's computations of substitution and
    renaming through Glue types, [glue], [unglue] and the application
    of an equivalence's function are hypotheses that it proves by
    [eq_refl].

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's and C3's [OpenGlueRules.v]
    (CartesianGlue, CartesianCircle), written for Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, Lemma 4.16 (3) and (5)
    (pp. 21–22), of which they prove computability only: (3)'s first
    conclusion at the type's own equivalence, without its boundary
    [φ ↦ w.1 u] or its second conclusion, and (5)(a) at one [glue]
    term, without (5)(b) and (5)(c), which the rows' judgmental rules
    state.

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section OpenGlueRules.

(** C1a's dimension terms, cofibrations, their substitution and
    entailment. *)
Variables (dim cof : Type) (dvar : nat -> dim) (csubst : (nat -> dim) -> cof -> cof)
  (entails : list cof -> cof -> Prop).

(** The row's syntax, operations, judgments and computability. *)
Variables (ty tm : Type) (TGlue : cof -> ty -> tm -> ty -> ty) (equiv : ty -> ty -> ty)
  (app : tm -> tm -> tm) (equiv_fun : tm -> tm)
  (glue : cof -> tm -> tm -> tm) (unglue : cof -> tm -> tm -> tm)
  (ty_dsubst : (nat -> dim) -> ty -> ty) (tm_dsubst : (nat -> dim) -> tm -> tm)
  (ty_ren : (nat -> nat) -> ty -> ty) (tm_ren : (nat -> nat) -> tm -> tm)
  (ren_ok : (nat -> nat) -> list ty -> list ty -> Prop)
  (wf_ctx : list cof -> list ty -> Prop)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (ty_eq : list cof -> list ty -> ty -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop)
  (ocompty : list ty -> ty -> Prop) (ocomp : list ty -> ty -> tm -> Prop)
  (neutral_at : list ty -> ty -> tm -> Prop).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** The row's computations, which it proves by [eq_refl]. *)
Hypotheses
  (ty_dsubst_glue : forall sigma a T f B,
    ty_dsubst sigma (TGlue a T f B)
    = TGlue (csubst sigma a) (ty_dsubst sigma T) (tm_dsubst sigma f) (ty_dsubst sigma B))
  (tm_dsubst_glue : forall sigma a t b,
    tm_dsubst sigma (glue a t b) = glue (csubst sigma a) (tm_dsubst sigma t) (tm_dsubst sigma b))
  (tm_dsubst_unglue : forall sigma a f u,
    tm_dsubst sigma (unglue a f u)
    = unglue (csubst sigma a) (tm_dsubst sigma f) (tm_dsubst sigma u))
  (tm_dsubst_app_fun : forall sigma f t,
    tm_dsubst sigma (app (equiv_fun f) t)
    = app (equiv_fun (tm_dsubst sigma f)) (tm_dsubst sigma t))
  (ty_ren_glue : forall xi a T f B,
    ty_ren xi (TGlue a T f B) = TGlue a (ty_ren xi T) (tm_ren xi f) (ty_ren xi B))
  (tm_ren_glue : forall xi a t b, tm_ren xi (glue a t b) = glue a (tm_ren xi t) (tm_ren xi b))
  (tm_ren_app_fun : forall xi f t,
    tm_ren xi (app (equiv_fun f) t) = app (equiv_fun (tm_ren xi f)) (tm_ren xi t)).

(** C1a's laws of cofibrations, and the row's laws of substitutions. *)
Hypotheses
  (entails_dec : forall phi a, {entails phi a} + {~ entails phi a})
  (dctx_id : forall Gamma, dctx dvar Gamma = Gamma)
  (ty_dsubst_id : forall A, ty_dsubst dvar A = A)
  (ty_dsubst_equiv : forall sigma T B,
    ty_dsubst sigma (equiv T B) = equiv (ty_dsubst sigma T) (ty_dsubst sigma B)).

(** The row's rules. *)
Hypotheses
  (T_conv : forall phi Gamma t A B,
    has_ty phi Gamma t A -> ty_eq phi Gamma A B -> has_ty phi Gamma t B)
  (T_glue : forall phi Gamma a T f B t u,
    wf_ty phi Gamma (TGlue a T f B) -> has_ty phi Gamma u B -> has_ty (a :: phi) Gamma t T ->
    tm_eq (a :: phi) Gamma (app (equiv_fun f) t) u B ->
    has_ty phi Gamma (glue a t u) (TGlue a T f B))
  (T_unglue : forall phi Gamma a T f B g,
    has_ty (a :: phi) Gamma f (equiv T B) -> has_ty phi Gamma g (TGlue a T f B) ->
    has_ty phi Gamma (unglue a f g) B)
  (TE_glue_face : forall phi Gamma a T f B,
    wf_ty phi Gamma (TGlue a T f B) -> entails phi a -> ty_eq phi Gamma (TGlue a T f B) T)
  (E_refl : forall phi Gamma t A, has_ty phi Gamma t A -> tm_eq phi Gamma t t A)
  (E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A)
  (E_trans : forall phi Gamma t u v A,
    tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A -> tm_eq phi Gamma t v A)
  (E_conv : forall phi Gamma t u A B,
    tm_eq phi Gamma t u A -> ty_eq phi Gamma A B -> tm_eq phi Gamma t u B)
  (E_glue_face : forall phi Gamma a T f B t u,
    has_ty phi Gamma (glue a t u) (TGlue a T f B) -> entails phi a ->
    tm_eq phi Gamma (glue a t u) t (TGlue a T f B))
  (E_unglue : forall phi Gamma a a' T f f' B g g',
    has_ty phi Gamma g (TGlue a T f B) -> entails (a :: phi) a' -> entails (a' :: phi) a ->
    tm_eq (a :: phi) Gamma f f' (equiv T B) -> tm_eq phi Gamma g g' (TGlue a T f B) ->
    tm_eq phi Gamma (unglue a f g) (unglue a' f' g') B)
  (E_unglue_face : forall phi Gamma a T f B g,
    has_ty phi Gamma g (TGlue a T f B) -> entails phi a ->
    tm_eq phi Gamma (unglue a f g) (app (equiv_fun f) g) B)
  (E_unglue_beta : forall phi Gamma a T f B t u,
    wf_ty phi Gamma (TGlue a T f B) -> has_ty phi Gamma u B -> has_ty (a :: phi) Gamma t T ->
    tm_eq (a :: phi) Gamma (app (equiv_fun f) t) u B ->
    tm_eq phi Gamma (unglue a f (glue a t u)) u B).

(** The lemmas of the row's judgments that the proofs use. *)
Hypotheses
  (wf_ctx_cof_weaken : forall phi a Delta, wf_ctx phi Delta -> wf_ctx (a :: phi) Delta)
  (wf_ctx_dsubst : forall sigma Gamma, wf_ctx [] Gamma -> wf_ctx [] (dctx sigma Gamma))
  (wf_ty_dsubst : forall sigma Gamma A,
    wf_ty [] Gamma A -> wf_ty [] (dctx sigma Gamma) (ty_dsubst sigma A))
  (has_ty_dsubst : forall sigma Gamma t A,
    has_ty [] Gamma t A -> has_ty [] (dctx sigma Gamma) (tm_dsubst sigma t) (ty_dsubst sigma A))
  (has_ty_dsubst_cof : forall phi Gamma t A, has_ty phi Gamma t A -> forall sigma,
    has_ty (map (csubst sigma) phi) (dctx sigma Gamma) (tm_dsubst sigma t) (ty_dsubst sigma A))
  (tm_eq_dsubst_cof : forall phi Gamma t u A, tm_eq phi Gamma t u A -> forall sigma,
    tm_eq (map (csubst sigma) phi) (dctx sigma Gamma) (tm_dsubst sigma t) (tm_dsubst sigma u)
      (ty_dsubst sigma A))
  (wf_ty_ren : forall phi Gamma Delta xi A,
    ren_ok xi Gamma Delta -> wf_ctx phi Delta -> wf_ty phi Gamma A ->
    wf_ty phi Delta (ty_ren xi A))
  (has_ty_ren : forall phi Gamma Delta xi t A,
    ren_ok xi Gamma Delta -> wf_ctx phi Delta -> has_ty phi Gamma t A ->
    has_ty phi Delta (tm_ren xi t) (ty_ren xi A))
  (tm_eq_ren : forall phi Gamma Delta xi t u A,
    ren_ok xi Gamma Delta -> wf_ctx phi Delta -> tm_eq phi Gamma t u A ->
    tm_eq phi Delta (tm_ren xi t) (tm_ren xi u) (ty_ren xi A)).

(** The row's computability at Glue types and the lemmas of it that
    the proofs use; [reflect]'s third premise is the row's [stagewise],
    and the annotations of [ocomp_glue] and [has_ty_unglue_ann] its
    [glue_ann], unfolded. *)
Hypotheses
  (ocompty_glue : forall Gamma a T f B, ocompty Gamma (TGlue a T f B) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TGlue a T f B) /\
    (forall rho, ocompty (dctx rho Gamma) (ty_dsubst rho B)) /\
    (forall rho, entails [] (csubst rho a) ->
       ocompty (dctx rho Gamma) (ty_dsubst rho T) /\
       ocomp (dctx rho Gamma) (equiv (ty_dsubst rho T) (ty_dsubst rho B)) (tm_dsubst rho f)))
  (ocomp_glue : forall Gamma a T f B u, ocomp Gamma (TGlue a T f B) u <->
    has_ty [] Gamma u (TGlue a T f B) /\
    (forall rho, entails [] (csubst rho a) ->
       ocomp (dctx rho Gamma) (ty_dsubst rho T) (tm_dsubst rho u)) /\
    (forall rho xi Delta, ren_ok xi (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
       ~ entails [] (csubst rho a) ->
       forall a' f',
       entails [csubst rho a] a' /\ entails [a'] (csubst rho a) /\
       tm_eq [csubst rho a] Delta (tm_ren xi (tm_dsubst rho f)) f'
         (equiv (ty_ren xi (ty_dsubst rho T)) (ty_ren xi (ty_dsubst rho B))) /\
       has_ty [a'] Delta f' (equiv (ty_ren xi (ty_dsubst rho T)) (ty_ren xi (ty_dsubst rho B))) ->
       ocomp Delta (ty_ren xi (ty_dsubst rho B)) (unglue a' f' (tm_ren xi (tm_dsubst rho u)))))
  (reflect : forall Gamma A e, ocompty Gamma A -> has_ty [] Gamma e A ->
    (forall rho, ocomp (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho e) \/
       neutral_at (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho e)) ->
    ocomp Gamma A e)
  (ocomp_typed : forall Gamma A u, ocomp Gamma A u -> has_ty [] Gamma u A)
  (ocomp_dsubst : forall sigma Gamma A u,
    ocomp Gamma A u -> ocomp (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma u))
  (ocompty_ren : forall xi Gamma Delta A,
    ren_ok xi Gamma Delta -> wf_ctx [] Delta -> ocompty Gamma A -> ocompty Delta (ty_ren xi A))
  (ocomp_ren : forall xi Gamma Delta A u,
    ren_ok xi Gamma Delta -> wf_ctx [] Delta -> ocomp Gamma A u ->
    ocomp Delta (ty_ren xi A) (tm_ren xi u))
  (ocomp_tm_eq : forall Gamma A u v,
    ocompty Gamma A -> ocomp Gamma A u -> tm_eq [] Gamma u v A -> has_ty [] Gamma v A ->
    ocomp Gamma A v)
  (ocomp_unglue : forall Gamma a T f B u,
    ocomp Gamma (TGlue a T f B) u -> ~ entails [] a -> wf_ctx [] Gamma ->
    has_ty [a] Gamma f (equiv T B) -> ocomp Gamma B (unglue a f u))
  (ocomp_glue_face : forall Gamma a T f B u,
    ocomp Gamma (TGlue a T f B) u -> entails [] a -> ocomp Gamma T u)
  (ocomp_equiv_app : forall Delta T B F g,
    ocomp Delta (equiv T B) F -> wf_ctx [] Delta -> ocomp Delta T g ->
    ocomp Delta B (app (equiv_fun F) g))
  (has_ty_unglue_ann : forall Delta a T f B a' f' g,
    wf_ty [] Delta (TGlue a T f B) ->
    entails [a] a' /\ entails [a'] a /\ tm_eq [a] Delta f f' (equiv T B) /\
    has_ty [a'] Delta f' (equiv T B) ->
    has_ty [] Delta g (TGlue a T f B) -> has_ty [] Delta (unglue a' f' g) B).

(** * [unglue] *)

(** At a stage where the cofibration holds, [unglue] is the function
    of the equivalence, computable at a computable equivalence; where
    it fails, [unglue] is computable by the clause of [ocomp] at Glue
    types. *)
Theorem ocomp_unglue_any Gamma a T f B u :
  ocompty Gamma (TGlue a T f B) -> ocomp Gamma (TGlue a T f B) u ->
  has_ty [a] Gamma f (equiv T B) -> ocomp Gamma B (unglue a f u).
Proof.
  intros HA Hu Hf; destruct (proj1 (ocompty_glue _ _ _ _ _) HA) as (HG & _ & HB & HT).
  apply reflect.
  - specialize (HB dvar); rewrite dctx_id, ty_dsubst_id in HB; exact HB.
  - exact (T_unglue _ _ _ _ _ _ _ Hf (ocomp_typed _ _ _ Hu)).
  - intros rho; left; rewrite tm_dsubst_unglue.
    pose proof (ocomp_dsubst rho _ _ _ Hu) as Hur; rewrite ty_dsubst_glue in Hur.
    pose proof (wf_ctx_dsubst rho _ HG) as HGr.
    pose proof (has_ty_dsubst_cof _ _ _ _ Hf rho) as Hfr.
    cbn [map] in Hfr; rewrite ty_dsubst_equiv in Hfr.
    destruct (entails_dec [] (csubst rho a)) as [Ha | Ha];
      [| exact (ocomp_unglue _ _ _ _ _ _ Hur Ha HGr Hfr)].
    destruct (HT rho Ha) as [_ Hfc].
    pose proof (ocomp_equiv_app _ _ _ _ _ Hfc HGr (ocomp_glue_face _ _ _ _ _ _ Hur Ha))
      as Happ.
    apply ocomp_tm_eq with (app (equiv_fun (tm_dsubst rho f)) (tm_dsubst rho u));
      [exact (HB rho) | exact Happ | |].
    + apply E_sym, E_unglue_face with (T := ty_dsubst rho T);
        [exact (ocomp_typed _ _ _ Hur) | exact Ha].
    + exact (T_unglue _ _ _ _ _ _ _ Hfr (ocomp_typed _ _ _ Hur)).
Qed.

(** * [glue] *)

(** [glue a t b] is computable when [t] is where [a] holds, [b] is,
    and [f] takes [t] to [b] where [a] holds: where [a] holds it equals
    [t], and its [unglue] at any annotation equals [b]. *)
Theorem ocomp_glue_intro Gamma a T f B t b :
  ocompty Gamma (TGlue a T f B) -> has_ty [a] Gamma t T ->
  tm_eq [a] Gamma (app (equiv_fun f) t) b B ->
  (forall rho, entails [] (csubst rho a) ->
   ocomp (dctx rho Gamma) (ty_dsubst rho T) (tm_dsubst rho t)) ->
  ocomp Gamma B b -> ocomp Gamma (TGlue a T f B) (glue a t b).
Proof.
  intros HA HtT Etb Ht Hb; destruct (proj1 (ocompty_glue _ _ _ _ _) HA) as (HG & Hw & HB & HT).
  pose proof (T_glue _ _ _ _ _ _ _ _ Hw (ocomp_typed _ _ _ Hb) HtT Etb) as Hg.
  assert (Hgr : forall rho, has_ty [] (dctx rho Gamma)
    (glue (csubst rho a) (tm_dsubst rho t) (tm_dsubst rho b))
    (TGlue (csubst rho a) (ty_dsubst rho T) (tm_dsubst rho f) (ty_dsubst rho B))).
  { intros rho; rewrite <- tm_dsubst_glue, <- ty_dsubst_glue; exact (has_ty_dsubst rho _ _ _ Hg). }
  assert (Hwr : forall rho, wf_ty [] (dctx rho Gamma)
    (TGlue (csubst rho a) (ty_dsubst rho T) (tm_dsubst rho f) (ty_dsubst rho B))).
  { intros rho; rewrite <- ty_dsubst_glue; exact (wf_ty_dsubst rho _ _ Hw). }
  apply ocomp_glue; split; [exact Hg | split].
  - intros rho Ha; destruct (HT rho Ha) as [HTr _].
    assert (E : ty_eq [] (dctx rho Gamma) (TGlue (csubst rho a) (ty_dsubst rho T)
                  (tm_dsubst rho f) (ty_dsubst rho B)) (ty_dsubst rho T))
      by exact (TE_glue_face _ _ _ _ _ _ (Hwr rho) Ha).
    rewrite tm_dsubst_glue.
    apply ocomp_tm_eq with (tm_dsubst rho t); [exact HTr | exact (Ht rho Ha) | |].
    + apply E_sym, E_conv with (TGlue (csubst rho a) (ty_dsubst rho T) (tm_dsubst rho f)
        (ty_dsubst rho B)); [exact (E_glue_face _ _ _ _ _ _ _ _ (Hgr rho) Ha) | exact E].
    + exact (T_conv _ _ _ _ _ (Hgr rho) E).
  - intros rho xi Delta Hxi HD Ha a' f' Hann; rewrite tm_dsubst_glue, tm_ren_glue.
    pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD (Hgr rho)) as Hgx.
    rewrite ty_ren_glue, tm_ren_glue in Hgx.
    pose proof (wf_ty_ren _ _ _ _ _ Hxi HD (Hwr rho)) as Hwx; rewrite ty_ren_glue in Hwx.
    pose proof (has_ty_dsubst_cof _ _ _ _ HtT rho) as HtTr; cbn [map] in HtTr.
    pose proof (tm_eq_dsubst_cof _ _ _ _ _ Etb rho) as Etbr; cbn [map] in Etbr.
    rewrite tm_dsubst_app_fun in Etbr.
    destruct Hann as (H1 & H2 & H3 & H4).
    apply ocomp_tm_eq with (tm_ren xi (tm_dsubst rho b)).
    + exact (ocompty_ren _ _ _ _ Hxi HD (HB rho)).
    + exact (ocomp_ren _ _ _ _ _ Hxi HD (ocomp_dsubst rho _ _ _ Hb)).
    + apply E_sym, E_trans with (unglue (csubst rho a) (tm_ren xi (tm_dsubst rho f))
        (glue (csubst rho a) (tm_ren xi (tm_dsubst rho t)) (tm_ren xi (tm_dsubst rho b)))).
      * apply E_sym; eapply E_unglue; [exact Hgx | exact H1 | exact H2 | exact H3 |].
        now apply E_refl.
      * pose proof (wf_ctx_cof_weaken _ (csubst rho a) _ HD) as HDa.
        pose proof (tm_eq_ren _ _ _ _ _ _ _ Hxi HDa Etbr) as Etbx.
        rewrite tm_ren_app_fun in Etbx.
        exact (E_unglue_beta _ _ _ _ _ _ _ _ Hwx
          (has_ty_ren _ _ _ _ _ _ Hxi HD (has_ty_dsubst rho _ _ _ (ocomp_typed _ _ _ Hb)))
          (has_ty_ren _ _ _ _ _ _ Hxi HDa HtTr) Etbx).
    + exact (has_ty_unglue_ann _ _ _ _ _ _ _ _ Hwx (conj H1 (conj H2 (conj H3 H4))) Hgx).
Qed.

End OpenGlueRules.
