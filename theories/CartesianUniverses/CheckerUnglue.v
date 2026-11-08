(** The case of [unglue] in C4's checker on closures under absurd
    hypotheses, where the equivalence is checked at the booleans' and
    the booleans are inferred ([infer_unglue_absurd]), and the inversion
    of an [unglue] under none whose argument's principal type is equal to
    a Glue type when neither cofibration holds: the two Glue types agree
    (InjectivityGlue.v's [glue_inj]), so the cofibrations are
    equivalent, the equivalence is typed at the type's equivalence type
    and equal there to the type's, and the type's base is the
    [unglue]'s type ([unglue_infer_inv]). Under no hypotheses, when they
    do not entail its cofibration, [unglue] is inferred as under pointed
    ones at the empty face, whose unifier is the identity
    (CheckerUngluePointed.v's [infer_unglue_pointed], here
    [infer_unglue_nil]). Part (e3d3d3d3b) of C4's Dec
    (docs/plans/c4-dec.md).

    Source: Written here, following C3's CheckerGlue.v
    (CartesianCircle), its [unglue_infer_inv] and [infer_unglue], for
    closures, as CheckerGlueCheckPointed.v's [check_glue_pointed].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import Presupposition TermInversion Restriction InjectivityGlue CheckerCtx
  CheckerCtxCof CheckerSyn CheckerCases CheckerBool CheckerShift CheckerElim CheckerGlueHead CheckerGlueParts
  CheckerGlueEquiv CheckerGlueEquivEq CheckerUngluePointed.
Import ListNotations.

(** * Inversion at a Glue type *)

(** Under no hypotheses, an [unglue] whose cofibration does not hold,
    whose argument's principal type is equal to a Glue type whose
    cofibration does not hold, has a cofibration equivalent to the
    type's, its equivalence typed at the type's equivalence type and
    equal there to the type's equivalence, and the type's base as its
    type. *)
Lemma unglue_infer_inv Gamma a f g P c X h B Z : ~ entails [] a -> ~ entails [] c ->
  ty_eq [] Gamma (TGlue c X h B) P -> (forall Y, has_ty [] Gamma g Y -> ty_eq [] Gamma P Y) ->
  has_ty [] Gamma (unglue a f g) Z ->
  entails [a] c /\ entails [c] a /\ has_ty [a] Gamma f (equiv X B) /\ tm_eq [a] Gamma h f (equiv X B) /\
  ty_eq [] Gamma B Z.
Proof.
  intros Na Nc E Hp H; destruct (has_ty_inv _ _ _ _ H) as (Y & (T0 & _ & Hf & Hg) & EZ).
  destruct (glue_inj _ _ _ _ _ _ _ _ _ Nc Na (TE_trans _ _ _ _ _ E (Hp _ Hg))) as (Hc & Ha & EB & _ & EE & Eh).
  assert (Le : cof_le [a] [c]) by (intros x [<- | []]; exact Ha).
  split; [exact Ha | split; [exact Hc | split]].
  - exact (T_conv _ _ _ _ _ Hf (TE_sym _ _ _ _ (ty_eq_cof_le _ _ _ _ _ EE Le))).
  - exact (conj (tm_eq_cof_le _ _ _ _ _ _ Eh Le) (TE_trans _ _ _ _ _ EB EZ)).
Qed.

(** * Under no hypotheses *)

(** As under pointed ones: no hypotheses entail the equations of the
    empty face, whose unifier is the identity. *)
Definition infer_unglue_nil a f g : ~ entails [] a -> checks [a] f -> infers [] g -> infers [] (unglue a f g) :=
  infer_unglue_pointed [] [] dvar a f g (or_introl eq_refl) eq_refl (fun e H => match H with end).

(** * Under absurd hypotheses *)

(** The equivalence checked at the booleans' equivalence type, and the
    booleans inferred. *)
Definition infer_unglue_absurd phi a f g : entails phi cbot -> checks (a :: phi) f -> infers phi g ->
  infers phi (unglue a f g).
Proof.
  intros Hb cf ig D Ex; pose proof (entails_bot_cons _ a Hb) as Hb'.
  pose (L := fun Gamma (HG : ctx_of phi D Gamma) => ctx_of_le _ _ _ _ (cof_le_tl phi a) HG).
  pose (WB := fun Gamma (HG : ctx_of phi D Gamma) => W_bool _ _ (proj1 HG)).
  pose (WB' := fun Gamma (HG : ctx_of phi D Gamma) => W_bool _ _ (proj1 (L _ HG))).
  pose (WE := fun Gamma (HG : ctx_of phi D Gamma) => equiv_wf _ _ _ _ (WB' _ HG) (WB' _ HG)).
  assert (Exf : exists Gamma Q, ctx_of (a :: phi) D Gamma /\ ty_of (a :: phi) Gamma (syn_clo D (equiv TBool TBool)) Q)
    by (destruct Ex as (Gamma & HG); exists Gamma, (equiv TBool TBool);
        exact (conj (L _ HG) (ty_of_syn _ _ _ _ (L _ HG) (WE _ HG)))).
  destruct (cf _ _ Exf) as [Hf | Nf];
    [| right; intros Gamma HG Z (Y & (T0 & _ & Hf0 & _) & _)%has_ty_inv;
       apply (Nf _ _ (L _ HG) (ty_of_syn _ _ _ _ (L _ HG) (WE _ HG)));
       exact (T_conv _ _ _ _ _ Hf0 (TE_absurd _ _ _ _ Hb' (has_ty_wf_ty _ _ _ _ Hf0) (WE _ HG)))].
  destruct (ig _ Ex) as [[C HC] | N];
    [| right; intros Gamma HG Z (Y & (T0 & _ & _ & Hg) & _)%has_ty_inv; exact (N _ HG _ Hg)].
  left; exists (syn_clo D TBool); intros Gamma HG; exists TBool.
  destruct (HC _ HG) as (P & (HP & _) & _).
  pose proof (Hf _ _ (L _ HG) (ty_of_syn _ _ _ _ (L _ HG) (WE _ HG))) as Hf0.
  pose proof (W_glue _ _ _ _ _ _ (WB _ HG) (WB' _ HG) Hf0) as HW.
  split; [split |].
  - exact (T_unglue _ _ _ _ _ _ _ HW Hf0 (T_conv _ _ _ _ _ HP (TE_absurd _ _ _ _ Hb (has_ty_wf_ty _ _ _ _ HP) HW))).
  - intros X HX; exact (TE_absurd _ _ _ _ Hb (WB _ HG) (has_ty_wf_ty _ _ _ _ HX)).
  - exact (proj2 (ty_of_syn _ _ _ _ HG (WB _ HG))).
Defined. (* computes: a decider, run by reduction *)
