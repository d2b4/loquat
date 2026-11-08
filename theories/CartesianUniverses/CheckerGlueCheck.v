(** The case of [glue] in C4's checker on closures under absurd
    hypotheses, where the parts are checked at the booleans
    ([check_glue_absurd]), and the inversion of a [glue] under none at a
    Glue type when neither cofibration holds: the two Glue types agree
    (InjectivityGlue.v's [glue_inj]), so the cofibrations are
    equivalent, the parts are typed at the type's base and fiber, and
    the type's function applied to the one is equal to the other
    ([glue_check_inv]), which needs that equal equivalences have equal
    functions ([equiv_fun_eq]). The case under none is the one under
    pointed hypotheses at the empty face, whose unifier is the identity
    (CheckerGlueCheckPointed.v's [check_glue_nil]). Part (e3d3d3d3a) of
    C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, following C3's CheckerGlue.v
    (CartesianCircle), its [glue_check_inv] and [check_glue], for
    closures, as CheckerPlamPointed.v's [check_plam_pointed].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import Presupposition TermInversion Restriction InjectivityGlue
  CheckerCtxCof CheckerSyn CheckerCases CheckerBool CheckerShift.
Import ListNotations.

(** * Inversion at a Glue type *)

(** The functions of equal equivalences applied to one term are equal. *)
Lemma equiv_fun_eq phi Gamma T B f f' t :
  tm_eq phi Gamma f f' (equiv T B) -> has_ty phi Gamma t T ->
  tm_eq phi Gamma (app (equiv_fun f) t) (app (equiv_fun f') t) B.
Proof.
  intros Ef Ht; pose proof (E_app _ _ _ _ _ _ _ _ (E_fst _ _ _ _ _ _ Ef) (Typing.E_refl _ _ _ _ Ht)) as H.
  now rewrite ty_subst1_shift in H.
Qed.

(** Under no hypotheses, a [glue] whose cofibration does not hold, typed
    at a type equal to a Glue type whose cofibration does not hold, has
    a cofibration equivalent to the type's, its parts typed at the
    type's base and fiber, and the type's function applied to the one
    equal to the other. *)
Lemma glue_check_inv Gamma a t u T c X f B : ~ entails [] a -> ~ entails [] c ->
  ty_eq [] Gamma T (TGlue c X f B) -> has_ty [] Gamma (glue a t u) T ->
  entails [a] c /\ entails [c] a /\ has_ty [] Gamma u B /\ has_ty [a] Gamma t X /\
  tm_eq [a] Gamma (app (equiv_fun f) t) u B.
Proof.
  intros Na Nc E H; destruct (has_ty_inv _ _ _ _ H) as (Y & (T0 & f0 & B0 & -> & _ & Hu & Ht & Ef) & EY).
  destruct (glue_inj _ _ _ _ _ _ _ _ _ Na Nc (TE_trans _ _ _ _ _ EY E)) as (Ha & Ha' & EB & ET & _ & Eff).
  split; [exact Ha | split; [exact Ha' | split; [exact (T_conv _ _ _ _ _ Hu EB) |]]].
  split; [exact (T_conv _ _ _ _ _ Ht ET) |].
  apply (E_conv _ _ _ _ B0); [| exact (ty_eq_cof_le _ _ _ _ _ EB (cof_le_tl _ a))].
  apply (E_trans _ _ _ (app (equiv_fun f0) t)); [apply E_sym; exact (equiv_fun_eq _ _ _ _ _ _ _ Eff Ht) | exact Ef].
Qed.

(** * Under absurd hypotheses *)

(** The parts at the booleans, and the type that of the booleans glued
    to themselves by [abort]. *)
Definition check_glue_absurd phi a t u : entails phi cbot -> checks (a :: phi) t -> checks phi u ->
  checks phi (glue a t u).
Proof.
  intros Hb ct cu D C Ex; pose proof (entails_bot_cons _ a Hb) as Hb'.
  pose (L := fun Gamma (HG : ctx_of phi D Gamma) => ctx_of_le _ _ _ _ (cof_le_tl phi a) HG).
  pose (WB := fun Gamma (HG : ctx_of phi D Gamma) => W_bool _ _ (proj1 HG)).
  pose (WB' := fun Gamma (HG : ctx_of phi D Gamma) => W_bool _ _ (proj1 (L _ HG))).
  assert (Exu : exists Gamma A, ctx_of phi D Gamma /\ ty_of phi Gamma (syn_clo D TBool) A)
    by (destruct Ex as (Gamma & _ & HG & _); exists Gamma, TBool; exact (conj HG (ty_of_syn _ _ _ _ HG (WB _ HG)))).
  assert (Ext : exists Gamma A, ctx_of (a :: phi) D Gamma /\ ty_of (a :: phi) Gamma (syn_clo D TBool) A)
    by (destruct Ex as (Gamma & _ & HG & _); exists Gamma, TBool;
        exact (conj (L _ HG) (ty_of_syn _ _ _ _ (L _ HG) (WB' _ HG)))).
  destruct (cu _ _ Exu) as [Hu | Nu];
    [| right; intros Gamma T HG _ (Y & (T0 & f0 & B0 & -> & W0 & Hu0 & _) & _)%has_ty_inv;
       apply (Nu _ _ HG (ty_of_syn _ _ _ _ HG (WB _ HG)));
       exact (T_conv _ _ _ _ _ Hu0 (TE_absurd _ _ _ _ Hb (proj1 (wf_glue_inv _ _ _ _ _ _ W0)) (WB _ HG)))].
  destruct (ct _ _ Ext) as [Ht | Nt];
    [| right; intros Gamma T HG _ (Y & (T0 & f0 & B0 & -> & W0 & _ & Ht0 & _) & _)%has_ty_inv;
       apply (Nt _ _ (L _ HG) (ty_of_syn _ _ _ _ (L _ HG) (WB' _ HG)));
       exact (T_conv _ _ _ _ _ Ht0 (TE_absurd _ _ _ _ Hb' (proj1 (proj2 (wf_glue_inv _ _ _ _ _ _ W0))) (WB' _ HG)))].
  left; intros Gamma T HG (WT & _).
  pose proof (Hu _ _ HG (ty_of_syn _ _ _ _ HG (WB _ HG))) as Hu0.
  pose proof (Ht _ _ (L _ HG) (ty_of_syn _ _ _ _ (L _ HG) (WB' _ HG))) as Ht0.
  pose proof (T_abort _ _ _ Hb' (equiv_wf _ _ _ _ (WB' _ HG) (WB' _ HG))) as Hf.
  pose proof (W_glue _ _ _ _ _ _ (WB _ HG) (WB' _ HG) Hf) as HW.
  refine (T_conv _ _ _ _ _ (T_glue _ _ _ _ _ _ _ _ HW Hu0 Ht0 _) (TE_absurd _ _ _ _ Hb HW WT)).
  exact (E_trans _ _ _ abort _ _ (Typing.E_absurd _ _ _ _ Hb' (has_ty_equiv_app _ _ _ _ _ _ Hf Ht0))
    (E_sym _ _ _ _ _ (Typing.E_absurd _ _ _ _ Hb' (has_ty_cof_weaken _ _ _ _ _ Hu0)))).
Defined. (* computes: a decider, run by reduction *)
