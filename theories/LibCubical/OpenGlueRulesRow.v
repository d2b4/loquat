(** Computability of the introduction and elimination of Glue types
    for open terms, over the judgments and the computability of any
    cubical rung with Glue types: [unglue] of a computable element of a
    computable Glue type is computable, through the function of the
    type's equivalence where the cofibration holds; and [glue] of
    computable parts is computable, its [unglue] reducing to the part in
    the base. A module type [OpenGlueRulesJudgments] holds C1a's
    cofibrations and their entailment, the row's syntax, judgments and
    computability, and the computations, rules and lemmas the proofs
    use, and a functor [Make] over it proves the two theorems. A rung's
    `RowOpenGlueRules.v` gives the fields, and its `OpenGlueRules.v`
    includes [Make] at that row. The substitution of dimensions in a
    judgment with no cofibrations is the field [has_ty_dsubst_nil], and
    [wf_ty_dsubst] is taken at any cofibrations, as the rows give them.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's and C3's [OpenGlueRules.v]
    (CartesianGlue, CartesianCircle), written for Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, Lemma 4.16 (3) and (5)
    (pp. 21–22), of which they prove computability only: (3)'s first
    conclusion at the type's own equivalence, without its boundary
    [φ ↦ w.1 u] or its second conclusion, and (5)(a) at one [glue]
    term, without (5)(b) and (5)(c), which the rows' judgmental rules
    state. Folded from a section file of the shared library into this
    functor on 2026-11-13 (owner decision of that day, decisions.md);
    the module type and functor follow the reuse pilot
    (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** C1a's cofibrations, the row's syntax, judgments and computability,
    and the computations, laws, rules and lemmas the proofs of [Make]
    use. *)
Module Type OpenGlueRulesJudgments.
  (** C1a's dimension terms, cofibrations, their substitution and
      entailment. *)
  Parameter Inline dim cof : Type.
  Parameter Inline dvar : nat -> dim.
  Parameter Inline csubst : (nat -> dim) -> cof -> cof.
  Parameter Inline entails : list cof -> cof -> Prop.
  (** The row's syntax, operations, judgments and computability. *)
  Parameter Inline ty tm : Type.
  Parameter Inline TGlue : cof -> ty -> tm -> ty -> ty.
  Parameter Inline equiv : ty -> ty -> ty.
  Parameter Inline app : tm -> tm -> tm.
  Parameter Inline equiv_fun : tm -> tm.
  Parameter Inline glue : cof -> tm -> tm -> tm.
  Parameter Inline unglue : cof -> tm -> tm -> tm.
  Parameter Inline ty_dsubst : (nat -> dim) -> ty -> ty.
  Parameter Inline tm_dsubst : (nat -> dim) -> tm -> tm.
  Parameter Inline ty_ren : (nat -> nat) -> ty -> ty.
  Parameter Inline tm_ren : (nat -> nat) -> tm -> tm.
  Parameter Inline ren_ok : (nat -> nat) -> list ty -> list ty -> Prop.
  Parameter Inline wf_ctx : list cof -> list ty -> Prop.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline ty_eq : list cof -> list ty -> ty -> ty -> Prop.
  Parameter Inline tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop.
  Parameter Inline ocompty : list ty -> ty -> Prop.
  Parameter Inline ocomp : list ty -> ty -> tm -> Prop.
  Parameter Inline neutral_at : list ty -> ty -> tm -> Prop.
  (** The row's contexts under a substitution of dimensions. *)
  Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).
  (** The row's computations, which it proves by [eq_refl]. *)
  Parameter Inline ty_dsubst_glue : forall sigma a T f B,
    ty_dsubst sigma (TGlue a T f B)
    = TGlue (csubst sigma a) (ty_dsubst sigma T) (tm_dsubst sigma f) (ty_dsubst sigma B).
  Parameter Inline tm_dsubst_glue : forall sigma a t b,
    tm_dsubst sigma (glue a t b) = glue (csubst sigma a) (tm_dsubst sigma t) (tm_dsubst sigma b).
  Parameter Inline tm_dsubst_unglue : forall sigma a f u,
    tm_dsubst sigma (unglue a f u)
    = unglue (csubst sigma a) (tm_dsubst sigma f) (tm_dsubst sigma u).
  Parameter Inline tm_dsubst_app_fun : forall sigma f t,
    tm_dsubst sigma (app (equiv_fun f) t)
    = app (equiv_fun (tm_dsubst sigma f)) (tm_dsubst sigma t).
  Parameter Inline ty_ren_glue : forall xi a T f B,
    ty_ren xi (TGlue a T f B) = TGlue a (ty_ren xi T) (tm_ren xi f) (ty_ren xi B).
  Parameter Inline tm_ren_glue : forall xi a t b, tm_ren xi (glue a t b) = glue a (tm_ren xi t) (tm_ren xi b).
  Parameter Inline tm_ren_app_fun : forall xi f t,
    tm_ren xi (app (equiv_fun f) t) = app (equiv_fun (tm_ren xi f)) (tm_ren xi t).
  (** C1a's laws of cofibrations, and the row's laws of substitutions. *)
  Parameter Inline entails_dec : forall phi a, {entails phi a} + {~ entails phi a}.
  Parameter Inline dctx_id : forall Gamma, dctx dvar Gamma = Gamma.
  Parameter Inline ty_dsubst_id : forall A, ty_dsubst dvar A = A.
  Parameter Inline ty_dsubst_equiv : forall sigma T B,
    ty_dsubst sigma (equiv T B) = equiv (ty_dsubst sigma T) (ty_dsubst sigma B).
  (** The row's rules. *)
  Parameter Inline T_conv : forall phi Gamma t A B,
    has_ty phi Gamma t A -> ty_eq phi Gamma A B -> has_ty phi Gamma t B.
  Parameter Inline T_glue : forall phi Gamma a T f B t u,
    wf_ty phi Gamma (TGlue a T f B) -> has_ty phi Gamma u B -> has_ty (a :: phi) Gamma t T ->
    tm_eq (a :: phi) Gamma (app (equiv_fun f) t) u B ->
    has_ty phi Gamma (glue a t u) (TGlue a T f B).
  Parameter Inline T_unglue : forall phi Gamma a T f B g,
    has_ty (a :: phi) Gamma f (equiv T B) -> has_ty phi Gamma g (TGlue a T f B) ->
    has_ty phi Gamma (unglue a f g) B.
  Parameter Inline TE_glue_face : forall phi Gamma a T f B,
    wf_ty phi Gamma (TGlue a T f B) -> entails phi a -> ty_eq phi Gamma (TGlue a T f B) T.
  Parameter Inline E_refl : forall phi Gamma t A, has_ty phi Gamma t A -> tm_eq phi Gamma t t A.
  Parameter Inline E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A.
  Parameter Inline E_trans : forall phi Gamma t u v A,
    tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A -> tm_eq phi Gamma t v A.
  Parameter Inline E_conv : forall phi Gamma t u A B,
    tm_eq phi Gamma t u A -> ty_eq phi Gamma A B -> tm_eq phi Gamma t u B.
  Parameter Inline E_glue_face : forall phi Gamma a T f B t u,
    has_ty phi Gamma (glue a t u) (TGlue a T f B) -> entails phi a ->
    tm_eq phi Gamma (glue a t u) t (TGlue a T f B).
  Parameter Inline E_unglue : forall phi Gamma a a' T f f' B g g',
    has_ty phi Gamma g (TGlue a T f B) -> entails (a :: phi) a' -> entails (a' :: phi) a ->
    tm_eq (a :: phi) Gamma f f' (equiv T B) -> tm_eq phi Gamma g g' (TGlue a T f B) ->
    tm_eq phi Gamma (unglue a f g) (unglue a' f' g') B.
  Parameter Inline E_unglue_face : forall phi Gamma a T f B g,
    has_ty phi Gamma g (TGlue a T f B) -> entails phi a ->
    tm_eq phi Gamma (unglue a f g) (app (equiv_fun f) g) B.
  Parameter Inline E_unglue_beta : forall phi Gamma a T f B t u,
    wf_ty phi Gamma (TGlue a T f B) -> has_ty phi Gamma u B -> has_ty (a :: phi) Gamma t T ->
    tm_eq (a :: phi) Gamma (app (equiv_fun f) t) u B ->
    tm_eq phi Gamma (unglue a f (glue a t u)) u B.
  (** The lemmas of the row's judgments that the proofs use. *)
  Parameter Inline wf_ctx_cof_weaken : forall phi a Delta, wf_ctx phi Delta -> wf_ctx (a :: phi) Delta.
  Parameter Inline wf_ctx_dsubst : forall sigma Gamma, wf_ctx [] Gamma -> wf_ctx [] (dctx sigma Gamma).
  Parameter Inline wf_ty_dsubst : forall phi Gamma A, wf_ty phi Gamma A -> forall sigma,
    wf_ty (map (csubst sigma) phi) (dctx sigma Gamma) (ty_dsubst sigma A).
  Parameter Inline has_ty_dsubst_nil : forall sigma Gamma t A,
    has_ty [] Gamma t A -> has_ty [] (dctx sigma Gamma) (tm_dsubst sigma t) (ty_dsubst sigma A).
  Parameter Inline has_ty_dsubst : forall phi Gamma t A, has_ty phi Gamma t A -> forall sigma,
    has_ty (map (csubst sigma) phi) (dctx sigma Gamma) (tm_dsubst sigma t) (ty_dsubst sigma A).
  Parameter Inline tm_eq_dsubst : forall phi Gamma t u A, tm_eq phi Gamma t u A -> forall sigma,
    tm_eq (map (csubst sigma) phi) (dctx sigma Gamma) (tm_dsubst sigma t) (tm_dsubst sigma u)
      (ty_dsubst sigma A).
  Parameter Inline wf_ty_ren : forall phi Gamma Delta xi A,
    ren_ok xi Gamma Delta -> wf_ctx phi Delta -> wf_ty phi Gamma A ->
    wf_ty phi Delta (ty_ren xi A).
  Parameter Inline has_ty_ren : forall phi Gamma Delta xi t A,
    ren_ok xi Gamma Delta -> wf_ctx phi Delta -> has_ty phi Gamma t A ->
    has_ty phi Delta (tm_ren xi t) (ty_ren xi A).
  Parameter Inline tm_eq_ren : forall phi Gamma Delta xi t u A,
    ren_ok xi Gamma Delta -> wf_ctx phi Delta -> tm_eq phi Gamma t u A ->
    tm_eq phi Delta (tm_ren xi t) (tm_ren xi u) (ty_ren xi A).
  (** The row's computability at Glue types and the lemmas of it that
      the proofs use; [reflect]'s third premise is the row's [stagewise],
      and the annotations of [ocomp_glue] and [has_ty_unglue_ann] its
      [glue_ann], unfolded. *)
  Parameter Inline ocompty_glue : forall Gamma a T f B, ocompty Gamma (TGlue a T f B) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TGlue a T f B) /\
    (forall rho, ocompty (dctx rho Gamma) (ty_dsubst rho B)) /\
    (forall rho, entails [] (csubst rho a) ->
       ocompty (dctx rho Gamma) (ty_dsubst rho T) /\
       ocomp (dctx rho Gamma) (equiv (ty_dsubst rho T) (ty_dsubst rho B)) (tm_dsubst rho f)).
  Parameter Inline ocomp_glue : forall Gamma a T f B u, ocomp Gamma (TGlue a T f B) u <->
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
       ocomp Delta (ty_ren xi (ty_dsubst rho B)) (unglue a' f' (tm_ren xi (tm_dsubst rho u)))).
  Parameter Inline reflect : forall Gamma A e, ocompty Gamma A -> has_ty [] Gamma e A ->
    (forall rho, ocomp (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho e) \/
       neutral_at (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho e)) ->
    ocomp Gamma A e.
  Parameter Inline ocomp_typed : forall Gamma A u, ocomp Gamma A u -> has_ty [] Gamma u A.
  Parameter Inline ocomp_dsubst : forall sigma Gamma A u,
    ocomp Gamma A u -> ocomp (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma u).
  Parameter Inline ocompty_ren : forall xi Gamma Delta A,
    ren_ok xi Gamma Delta -> wf_ctx [] Delta -> ocompty Gamma A -> ocompty Delta (ty_ren xi A).
  Parameter Inline ocomp_ren : forall xi Gamma Delta A u,
    ren_ok xi Gamma Delta -> wf_ctx [] Delta -> ocomp Gamma A u ->
    ocomp Delta (ty_ren xi A) (tm_ren xi u).
  Parameter Inline ocomp_tm_eq : forall Gamma A u v,
    ocompty Gamma A -> ocomp Gamma A u -> tm_eq [] Gamma u v A -> has_ty [] Gamma v A ->
    ocomp Gamma A v.
  Parameter Inline ocomp_unglue : forall Gamma a T f B u,
    ocomp Gamma (TGlue a T f B) u -> ~ entails [] a -> wf_ctx [] Gamma ->
    has_ty [a] Gamma f (equiv T B) -> ocomp Gamma B (unglue a f u).
  Parameter Inline ocomp_glue_face : forall Gamma a T f B u,
    ocomp Gamma (TGlue a T f B) u -> entails [] a -> ocomp Gamma T u.
  Parameter Inline ocomp_equiv_app : forall Delta T B F g,
    ocomp Delta (equiv T B) F -> wf_ctx [] Delta -> ocomp Delta T g ->
    ocomp Delta B (app (equiv_fun F) g).
  Parameter Inline has_ty_unglue_ann : forall Delta a T f B a' f' g,
    wf_ty [] Delta (TGlue a T f B) ->
    entails [a] a' /\ entails [a'] a /\ tm_eq [a] Delta f f' (equiv T B) /\
    has_ty [a'] Delta f' (equiv T B) ->
    has_ty [] Delta g (TGlue a T f B) -> has_ty [] Delta (unglue a' f' g) B.
End OpenGlueRulesJudgments.

Module Make (Import R : OpenGlueRulesJudgments).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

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
    pose proof (has_ty_dsubst _ _ _ _ Hf rho) as Hfr.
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
  { intros rho; rewrite <- tm_dsubst_glue, <- ty_dsubst_glue; exact (has_ty_dsubst_nil rho _ _ _ Hg). }
  assert (Hwr : forall rho, wf_ty [] (dctx rho Gamma)
    (TGlue (csubst rho a) (ty_dsubst rho T) (tm_dsubst rho f) (ty_dsubst rho B))).
  { intros rho; rewrite <- ty_dsubst_glue; exact (wf_ty_dsubst _ _ _ Hw rho). }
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
    pose proof (has_ty_dsubst _ _ _ _ HtT rho) as HtTr; cbn [map] in HtTr.
    pose proof (tm_eq_dsubst _ _ _ _ _ Etb rho) as Etbr; cbn [map] in Etbr.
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
          (has_ty_ren _ _ _ _ _ _ Hxi HD (has_ty_dsubst_nil rho _ _ _ (ocomp_typed _ _ _ Hb)))
          (has_ty_ren _ _ _ _ _ _ Hxi HDa HtTr) Etbx).
    + exact (has_ty_unglue_ann _ _ _ _ _ _ _ _ Hwx (conj H1 (conj H2 (conj H3 H4))) Hgx).
Qed.

End Make.
