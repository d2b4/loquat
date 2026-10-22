(** Computability of the introduction and elimination of C3's Glue
    types, for open terms: [unglue] of a computable element of a
    computable Glue type is computable, through the function of the
    type's equivalence where the cofibration holds; and [glue] of
    computable parts is computable, its [unglue] reducing to the part
    in the base.

    Source: Written here, following C2's OpenGlueRules.v
    (CartesianGlue), whose statements and proofs hold unchanged over
    C3's judgments, for Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Lemma 4.16 (3) and (5) (pp. 21–22),
    stated for C3's computability of open terms (OpenComputability.v),
    and proved stage by stage with Reflection.v's [reflect].

    System: CartesianCircle. Layer: semantic metatheory.
    Dependencies: CartesianCircle.Reflection, CartesianInterval.Decision,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianCircle Require Export Reflection.
Import ListNotations.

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
  - intros rho; left; cbn [tm_dsubst].
    pose proof (ocomp_dsubst rho _ _ _ Hu) as Hur; cbn [ty_dsubst] in Hur.
    pose proof (wf_ctx_dsubst rho _ HG) as HGr.
    pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Hf rho) as Hfr.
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
  pose proof (fun rho => has_ty_dsubst rho _ _ _ Hg) as Hgr.
  pose proof (fun rho => proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ HtT rho) as HtTr.
  pose proof (fun rho => proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ Etb rho) as Etbr.
  pose proof (fun rho => wf_ty_dsubst rho _ _ Hw) as Hwr.
  cbn [ty_dsubst tm_dsubst] in Hgr, Hwr.
  apply ocomp_glue; split; [exact Hg | split].
  - intros rho Ha; destruct (HT rho Ha) as [HTr _].
    assert (E : ty_eq [] (dctx rho Gamma) (TGlue (csubst rho a) (ty_dsubst rho T)
                  (tm_dsubst rho f) (ty_dsubst rho B)) (ty_dsubst rho T))
      by exact (TE_glue_face _ _ _ _ _ _ (Hwr rho) Ha).
    cbn [tm_dsubst]; apply ocomp_tm_eq with (tm_dsubst rho t); [exact HTr | exact (Ht rho Ha) | |].
    + apply E_sym, E_conv with (TGlue (csubst rho a) (ty_dsubst rho T) (tm_dsubst rho f)
        (ty_dsubst rho B)); [exact (E_glue_face _ _ _ _ _ _ _ _ (Hgr rho) Ha) | exact E].
    + exact (T_conv _ _ _ _ _ (Hgr rho) E).
  - intros rho xi Delta Hxi HD Ha a' f' Hann; cbn [tm_dsubst tm_ren].
    pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD (Hgr rho)) as Hgx; cbn [ty_ren tm_ren] in Hgx.
    pose proof (wf_ty_ren _ _ _ _ _ Hxi HD (Hwr rho)) as Hwx; cbn [ty_ren] in Hwx.
    destruct Hann as (H1 & H2 & H3 & H4).
    apply ocomp_tm_eq with (tm_ren xi (tm_dsubst rho b)).
    + exact (ocompty_ren _ _ _ _ Hxi HD (HB rho)).
    + exact (ocomp_ren _ _ _ _ _ Hxi HD (ocomp_dsubst rho _ _ _ Hb)).
    + apply E_sym, E_trans with (unglue (csubst rho a) (tm_ren xi (tm_dsubst rho f))
        (glue (csubst rho a) (tm_ren xi (tm_dsubst rho t)) (tm_ren xi (tm_dsubst rho b)))).
      * apply E_sym; eapply E_unglue; [exact Hgx | exact H1 | exact H2 | exact H3 |].
        now apply Typing.E_refl.
      * pose proof (wf_ctx_cof_weaken _ (csubst rho a) _ HD) as HDa.
        exact (E_unglue_beta _ _ _ _ _ _ _ _ Hwx
          (has_ty_ren _ _ _ _ _ _ Hxi HD (has_ty_dsubst rho _ _ _ (ocomp_typed _ _ _ Hb)))
          (has_ty_ren _ _ _ _ _ _ Hxi HDa (HtTr rho)) (tm_eq_ren _ _ _ _ _ _ _ Hxi HDa (Etbr rho))).
    + exact (has_ty_unglue_ann _ _ _ _ _ _ _ _ Hwx (conj H1 (conj H2 (conj H3 H4))) Hgx).
Qed.
