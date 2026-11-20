(** The judgments of the feature pilot's product of booleans and binary
    sums with their codes in the universes, without Π, over C1a-Conj's
    interval: its well-formed contexts, types and terms and judgmental
    equality of types and of terms, at the rules of these formers, and
    its rows of the base's and of each former's module type of typing;
    an example derivation by sums' lemma over the module types.

    Source: Written here, following C5's [Typing.v] (CartesianTarget),
    whose rules at these formers these are, with [E_com_U] left out with
    the universe's composition. Part (p4) of the reuse plan, version
    (ii): one module type per former.

    System: FeaturePilot_Modules. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical.Features Require Import SumTyping.
From Loquat.FeaturePilot_Modules Require Import Intervals BoolSumU.Syntax BoolSumU.Operations.
Import ListNotations.

Module BoolSumU.
Import C1aConj Syntax.BoolSumU Operations.BoolSumU ID BD KD.

(** The types of [sumrec]'s branches. *)
Module Import SD := SumDefs C1aConj ID BaseRow BD SumRow.

(** * The judgments *)

Inductive wf_ctx : list cof -> list ty -> Prop :=
| C_nil phi : wf_ctx phi []
| C_cons phi Gamma A : wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ctx phi (A :: Gamma)
with wf_ty : list cof -> list ty -> ty -> Prop :=
| W_bool phi Gamma : wf_ctx phi Gamma -> wf_ty phi Gamma TBool
| W_U phi Gamma l : wf_ctx phi Gamma -> wf_ty phi Gamma (TU l)
| W_El phi Gamma l a : has_ty phi Gamma a (TU l) -> wf_ty phi Gamma (TEl a)
| W_sum phi Gamma A B :
    wf_ty phi Gamma A -> wf_ty phi Gamma B -> wf_ty phi Gamma (TSum A B)
with has_ty : list cof -> list ty -> tm -> ty -> Prop :=
| T_var phi Gamma n A :
    wf_ctx phi Gamma -> in_ctx Gamma n A -> has_ty phi Gamma (var n) A
| T_true phi Gamma : wf_ctx phi Gamma -> has_ty phi Gamma ttrue TBool
| T_false phi Gamma : wf_ctx phi Gamma -> has_ty phi Gamma tfalse TBool
| T_if phi Gamma C u v1 v2 :
    wf_ty phi (TBool :: Gamma) C ->
    has_ty phi Gamma u TBool ->
    has_ty phi Gamma v1 (ty_subst1 ttrue C) ->
    has_ty phi Gamma v2 (ty_subst1 tfalse C) ->
    has_ty phi Gamma (tif C u v1 v2) (ty_subst1 u C)
| T_com phi Gamma A r r' a t b :
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
    has_ty phi Gamma b (ty_dsubst1 r A) ->
    tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A)
| T_abort phi Gamma A :
    entails phi cbot -> wf_ty phi Gamma A -> has_ty phi Gamma abort A
| T_split phi Gamma A a t b u :
    entails phi (cor a b) -> wf_ty phi Gamma A ->
    has_ty (a :: phi) Gamma t A -> has_ty (b :: phi) Gamma u A ->
    tm_eq (b :: a :: phi) Gamma t u A ->
    has_ty phi Gamma (tsplit a t b u) A
| T_conv phi Gamma t A B :
    has_ty phi Gamma t A -> ty_eq phi Gamma A B -> has_ty phi Gamma t B
| T_cU phi Gamma l j : wf_ctx phi Gamma -> j < l -> has_ty phi Gamma (cU l j) (TU l)
| T_cbool phi Gamma l : wf_ctx phi Gamma -> has_ty phi Gamma (cbool l) (TU l)
| T_clift phi Gamma l a :
    has_ty phi Gamma a (TU l) -> has_ty phi Gamma (clift a) (TU (S l))
| T_inl phi Gamma A B t :
    wf_ty phi Gamma A -> wf_ty phi Gamma B -> has_ty phi Gamma t A ->
    has_ty phi Gamma (tinl t) (TSum A B)
| T_inr phi Gamma A B t :
    wf_ty phi Gamma A -> wf_ty phi Gamma B -> has_ty phi Gamma t B ->
    has_ty phi Gamma (tinr t) (TSum A B)
| T_sumrec phi Gamma A B C l r s :
    wf_ty phi (TSum A B :: Gamma) C ->
    wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    has_ty phi (A :: Gamma) l (sumrec_inl_ty C) ->
    has_ty phi (B :: Gamma) r (sumrec_inr_ty C) ->
    has_ty phi Gamma s (TSum A B) ->
    has_ty phi Gamma (sumrec C l r s) (ty_subst1 s C)
| T_csum phi Gamma l a b :
    has_ty phi Gamma a (TU l) -> has_ty phi Gamma b (TU l) ->
    has_ty phi Gamma (csum a b) (TU l)
with ty_eq : list cof -> list ty -> ty -> ty -> Prop :=
| TE_refl phi Gamma A : wf_ty phi Gamma A -> ty_eq phi Gamma A A
| TE_sym phi Gamma A B : ty_eq phi Gamma A B -> ty_eq phi Gamma B A
| TE_trans phi Gamma A B C :
    ty_eq phi Gamma A B -> ty_eq phi Gamma B C -> ty_eq phi Gamma A C
| TE_absurd phi Gamma A B :
    entails phi cbot -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    ty_eq phi Gamma A B
| TE_split phi Gamma A B a b :
    entails phi (cor a b) -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    ty_eq (a :: phi) Gamma A B -> ty_eq (b :: phi) Gamma A B ->
    ty_eq phi Gamma A B
| TE_El phi Gamma l a a' :
    tm_eq phi Gamma a a' (TU l) -> ty_eq phi Gamma (TEl a) (TEl a')
| TE_El_U phi Gamma l j :
    wf_ctx phi Gamma -> j < l -> ty_eq phi Gamma (TEl (cU l j)) (TU j)
| TE_El_bool phi Gamma l : wf_ctx phi Gamma -> ty_eq phi Gamma (TEl (cbool l)) TBool
| TE_El_lift phi Gamma l a :
    has_ty phi Gamma a (TU l) -> ty_eq phi Gamma (TEl (clift a)) (TEl a)
| TE_sum phi Gamma A A' B B' :
    ty_eq phi Gamma A A' -> ty_eq phi Gamma B B' ->
    ty_eq phi Gamma (TSum A B) (TSum A' B')
| TE_El_sum phi Gamma l a b :
    has_ty phi Gamma (csum a b) (TU l) ->
    ty_eq phi Gamma (TEl (csum a b)) (TSum (TEl a) (TEl b))
with tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop :=
| E_refl phi Gamma t A : has_ty phi Gamma t A -> tm_eq phi Gamma t t A
| E_sym phi Gamma t u A : tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A
| E_trans phi Gamma t u v A :
    tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A -> tm_eq phi Gamma t v A
| E_conv phi Gamma t u A B :
    tm_eq phi Gamma t u A -> ty_eq phi Gamma A B -> tm_eq phi Gamma t u B
| E_if phi Gamma C C' u u' v1 v1' v2 v2' :
    ty_eq phi (TBool :: Gamma) C C' ->
    tm_eq phi Gamma u u' TBool ->
    tm_eq phi Gamma v1 v1' (ty_subst1 ttrue C) ->
    tm_eq phi Gamma v2 v2' (ty_subst1 tfalse C) ->
    tm_eq phi Gamma (tif C u v1 v2) (tif C' u' v1' v2') (ty_subst1 u C)
| E_com phi Gamma A A' r r1 r' r1' a a' t t' b b' :
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
    entails phi (ceq r r1) -> entails phi (ceq r' r1') ->
    entails (a :: phi) a' -> entails (a' :: phi) a ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t t' A ->
    tm_eq phi Gamma b b' (ty_dsubst1 r A) ->
    tm_eq phi Gamma (com A r r' a t b) (com A' r1 r1' a' t' b')
      (ty_dsubst1 r' A)
| E_split phi Gamma A a a' t t' b b' u u' :
    has_ty phi Gamma (tsplit a t b u) A ->
    entails (a :: phi) a' -> entails (a' :: phi) a ->
    entails (b :: phi) b' -> entails (b' :: phi) b ->
    tm_eq (a :: phi) Gamma t t' A -> tm_eq (b :: phi) Gamma u u' A ->
    tm_eq phi Gamma (tsplit a t b u) (tsplit a' t' b' u') A
| E_clift phi Gamma l a a' :
    tm_eq phi Gamma a a' (TU l) -> tm_eq phi Gamma (clift a) (clift a') (TU (S l))
| E_inl phi Gamma A B t t' :
    wf_ty phi Gamma A -> wf_ty phi Gamma B -> tm_eq phi Gamma t t' A ->
    tm_eq phi Gamma (tinl t) (tinl t') (TSum A B)
| E_inr phi Gamma A B t t' :
    wf_ty phi Gamma A -> wf_ty phi Gamma B -> tm_eq phi Gamma t t' B ->
    tm_eq phi Gamma (tinr t) (tinr t') (TSum A B)
| E_sumrec phi Gamma A B C C' l l' r r' s s' :
    ty_eq phi (TSum A B :: Gamma) C C' ->
    wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    tm_eq phi (A :: Gamma) l l' (sumrec_inl_ty C) ->
    tm_eq phi (B :: Gamma) r r' (sumrec_inr_ty C) ->
    tm_eq phi Gamma s s' (TSum A B) ->
    tm_eq phi Gamma (sumrec C l r s) (sumrec C' l' r' s') (ty_subst1 s C)
| E_csum phi Gamma l a a' b b' :
    tm_eq phi Gamma a a' (TU l) -> tm_eq phi Gamma b b' (TU l) ->
    tm_eq phi Gamma (csum a b) (csum a' b') (TU l)
| E_if_true phi Gamma C v1 v2 :
    has_ty phi Gamma (tif C ttrue v1 v2) (ty_subst1 ttrue C) ->
    tm_eq phi Gamma (tif C ttrue v1 v2) v1 (ty_subst1 ttrue C)
| E_if_false phi Gamma C v1 v2 :
    has_ty phi Gamma (tif C tfalse v1 v2) (ty_subst1 tfalse C) ->
    tm_eq phi Gamma (tif C tfalse v1 v2) v2 (ty_subst1 tfalse C)
| E_sumrec_inl phi Gamma A B C l r t :
    wf_ty phi (TSum A B :: Gamma) C ->
    wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    has_ty phi (A :: Gamma) l (sumrec_inl_ty C) ->
    has_ty phi (B :: Gamma) r (sumrec_inr_ty C) ->
    has_ty phi Gamma t A ->
    tm_eq phi Gamma (sumrec C l r (tinl t)) (tm_subst1 t l) (ty_subst1 (tinl t) C)
| E_sumrec_inr phi Gamma A B C l r t :
    wf_ty phi (TSum A B :: Gamma) C ->
    wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    has_ty phi (A :: Gamma) l (sumrec_inl_ty C) ->
    has_ty phi (B :: Gamma) r (sumrec_inr_ty C) ->
    has_ty phi Gamma t B ->
    tm_eq phi Gamma (sumrec C l r (tinr t)) (tm_subst1 t r) (ty_subst1 (tinr t) C)
| E_com_refl phi Gamma A r r' a t b :
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    entails phi (ceq r r') ->
    tm_eq phi Gamma (com A r r' a t b) b (ty_dsubst1 r' A)
| E_com_tube phi Gamma A r r' a t b :
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    entails phi a ->
    tm_eq phi Gamma (com A r r' a t b) (tm_dsubst1 r' t) (ty_dsubst1 r' A)
| E_com_true phi Gamma r r' a t b :
    has_ty phi Gamma (com TBool r r' a t b) TBool ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t ttrue TBool ->
    tm_eq phi Gamma b ttrue TBool ->
    tm_eq phi Gamma (com TBool r r' a t b) ttrue TBool
| E_com_false phi Gamma r r' a t b :
    has_ty phi Gamma (com TBool r r' a t b) TBool ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t tfalse TBool ->
    tm_eq phi Gamma b tfalse TBool ->
    tm_eq phi Gamma (com TBool r r' a t b) tfalse TBool
| E_com_inl phi Gamma A B r r' a t b t' b' :
    has_ty phi Gamma (com (TSum A B) r r' a t b) (ty_dsubst1 r' (TSum A B)) ->
    has_ty phi Gamma (com A r r' a t' b') (ty_dsubst1 r' A) ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (tinl t') (TSum A B) ->
    tm_eq phi Gamma b (tinl b') (ty_dsubst1 r (TSum A B)) ->
    tm_eq phi Gamma (com (TSum A B) r r' a t b) (tinl (com A r r' a t' b'))
      (ty_dsubst1 r' (TSum A B))
| E_com_inr phi Gamma A B r r' a t b t' b' :
    has_ty phi Gamma (com (TSum A B) r r' a t b) (ty_dsubst1 r' (TSum A B)) ->
    has_ty phi Gamma (com B r r' a t' b') (ty_dsubst1 r' B) ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (tinr t') (TSum A B) ->
    tm_eq phi Gamma b (tinr b') (ty_dsubst1 r (TSum A B)) ->
    tm_eq phi Gamma (com (TSum A B) r r' a t b) (tinr (com B r r' a t' b'))
      (ty_dsubst1 r' (TSum A B))
| E_lift_U phi Gamma l j :
    wf_ctx phi Gamma -> j < l ->
    tm_eq phi Gamma (clift (cU l j)) (cU (S l) j) (TU (S l))
| E_lift_bool phi Gamma l :
    wf_ctx phi Gamma -> tm_eq phi Gamma (clift (cbool l)) (cbool (S l)) (TU (S l))
| E_lift_sum phi Gamma l a b :
    has_ty phi Gamma a (TU l) -> has_ty phi Gamma b (TU l) ->
    tm_eq phi Gamma (clift (csum a b)) (csum (clift a) (clift b)) (TU (S l))
| E_absurd phi Gamma t A :
    entails phi cbot -> has_ty phi Gamma t A -> tm_eq phi Gamma t abort A
| E_split_l phi Gamma A a t b u :
    has_ty phi Gamma (tsplit a t b u) A -> entails phi a ->
    tm_eq phi Gamma (tsplit a t b u) t A
| E_split_r phi Gamma A a t b u :
    has_ty phi Gamma (tsplit a t b u) A -> entails phi b ->
    tm_eq phi Gamma (tsplit a t b u) u A
| E_split_eta phi Gamma A a t b :
    has_ty phi Gamma t A -> entails phi (cor a b) ->
    tm_eq phi Gamma t (tsplit a t b t) A.

(** * Rows

    Each rule is a constructor. *)

Module BaseJ <: BaseTyping C1aConj ID BaseRow BD.
  Definition wf_ctx := wf_ctx.
  Definition wf_ty := wf_ty.
  Definition has_ty := has_ty.
  Definition ty_eq := ty_eq.
  Definition tm_eq := tm_eq.
  Definition C_nil := C_nil.
  Definition C_cons := C_cons.
  Definition T_var := T_var.
  Definition T_conv := T_conv.
  Definition TE_refl := TE_refl.
  Definition TE_sym := TE_sym.
  Definition TE_trans := TE_trans.
  Definition E_refl := E_refl.
  Definition E_sym := E_sym.
  Definition E_trans := E_trans.
  Definition E_conv := E_conv.
End BaseJ.

Module KanJ <: KanTyping C1aConj ID BaseRow BD BaseJ KanRow.
  Definition T_com := T_com.
  Definition T_abort := T_abort.
  Definition T_split := T_split.
  Definition TE_absurd := TE_absurd.
  Definition TE_split := TE_split.
  Definition E_com := E_com.
  Definition E_split := E_split.
  Definition E_com_refl := E_com_refl.
  Definition E_com_tube := E_com_tube.
  Definition E_absurd := E_absurd.
  Definition E_split_l := E_split_l.
  Definition E_split_r := E_split_r.
  Definition E_split_eta := E_split_eta.
End KanJ.

Module BoolJ <: BoolTyping C1aConj ID BaseRow BD BaseJ BoolRow.
  Definition W_bool := W_bool.
  Definition T_true := T_true.
  Definition T_false := T_false.
  Definition T_if := T_if.
  Definition E_if := E_if.
  Definition E_if_true := E_if_true.
  Definition E_if_false := E_if_false.
End BoolJ.

Module SumJ <: SumTyping C1aConj ID BaseRow BD BaseJ SumRow SD.
  Definition W_sum := W_sum.
  Definition T_inl := T_inl.
  Definition T_inr := T_inr.
  Definition T_sumrec := T_sumrec.
  Definition TE_sum := TE_sum.
  Definition E_inl := E_inl.
  Definition E_inr := E_inr.
  Definition E_sumrec := E_sumrec.
  Definition E_sumrec_inl := E_sumrec_inl.
  Definition E_sumrec_inr := E_sumrec_inr.
End SumJ.

Module UnivJ <: UnivTyping C1aConj ID BaseRow BD BaseJ UnivRow.
  Definition W_U := W_U.
  Definition W_El := W_El.
  Definition T_cU := T_cU.
  Definition T_clift := T_clift.
  Definition TE_El := TE_El.
  Definition TE_El_U := TE_El_U.
  Definition TE_El_lift := TE_El_lift.
  Definition E_clift := E_clift.
  Definition E_lift_U := E_lift_U.
End UnivJ.

Module BoolCodeJ <: BoolCodeTyping C1aConj ID BaseRow BD BaseJ BoolRow UnivRow BoolCodeRow.
  Definition T_cbool := T_cbool.
  Definition TE_El_bool := TE_El_bool.
  Definition E_lift_bool := E_lift_bool.
End BoolCodeJ.

Module SumCodeJ <: SumCodeTyping C1aConj ID BaseRow BD BaseJ SumRow UnivRow SumCodeRow.
  Definition T_csum := T_csum.
  Definition TE_El_sum := TE_El_sum.
  Definition E_csum := E_csum.
  Definition E_lift_sum := E_lift_sum.
End SumCodeJ.

Module KanBoolJ <: KanBoolTyping C1aConj ID BaseRow BD BaseJ KanRow BoolRow.
  Definition E_com_true := E_com_true.
  Definition E_com_false := E_com_false.
End KanBoolJ.

Module KanSumJ <: KanSumTyping C1aConj ID BaseRow BD BaseJ KanRow SumRow.
  Definition E_com_inl := E_com_inl.
  Definition E_com_inr := E_com_inr.
End KanSumJ.

Module Import SF := SumTypingFacts C1aConj ID BaseRow BD BaseJ SumRow SD SumJ.

(** The left injection of a variable of the universe, by sums' lemma
    over the module types. *)
Example inl_var : has_ty [] [TU 0] (tinl (var 0)) (TSum (TU 0) (TU 0)).
Proof.
  change (TSum (TU 0) (TU 0)) with (TSum (ty_ren S (TU 0)) (TU 0)).
  apply inl_var_typed; repeat first [apply C_cons | apply C_nil | apply W_U].
Qed.

End BoolSumU.
