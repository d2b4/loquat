(** The judgments of the feature pilot at stage 1: the five judgments
    of C5, well-formed contexts, types and terms and judgmental equality
    of types and of terms, each under a context of cofibrations and a
    context of types; the base's rules (contexts, variables, conversion
    and the laws of an equivalence), and the rules of each former: Kan
    composition with the empty and split systems, the booleans, Π,
    binary sums, the universes, the codes of the booleans, of Π and of
    sums, and composition at the booleans, at a sum and at Π.
    One mutual inductive family at every feature set, each optional
    former's rules taking its guards, the guards of the formers their
    conclusion and premises name; the types of [sumrec]'s branches; and
    Π's typing of the identity and sums' of an injection, proved once at
    every feature set with Π, and with sums.

    Source: Written here, following C5's [Typing.v] (CartesianTarget),
    whose rules at these formers and whose [sumrec_inl_ty] and
    [sumrec_inr_ty] these are, with [E_com_U] left out with the
    universe's composition; C5's sums are D5's, and its composition at a
    sum Cohen, Coquand, Huber and Mörtberg's (arXiv 1611.02108v1, §4.5,
    p. 11), as its header says; and Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.1 (the judgments, p. 435), §2.5 and §2.6
    (judgmental equality and the structural rules, pp. 440–441), §2.7
    (Kan operation, p. 441), §2.9 (Π types, p. 445), §2.12 (universes,
    p. 449) and §2.13 (strict booleans, p. 451).
    Part (p4) of the reuse plan, version (iii): one syntax indexed by a
    feature record.

    System: LibCubical. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical.FeatureIndexed Require Export Syntax.
Import ListNotations Ops.

(** The types of the branches of [sumrec C l r s], [C[inl(x)/u]] and
    [C[inr(x)/u]] in the context extended by [x], index 0, at every
    feature set with sums. *)
Section SumOps.
Context {F : Features}.

Definition sumrec_inl_ty (g : On (has_sum F)) (C : ty F) : ty F :=
  ty_subst (scons (tinl F g (var F 0)) (fun n => var F (S n))) C.
Definition sumrec_inr_ty (g : On (has_sum F)) (C : ty F) : ty F :=
  ty_subst (scons (tinr F g (var F 0)) (fun n => var F (S n))) C.
End SumOps.

Section Typing.
Context (F : Features).
Local Notation dim := (fdim F).
Local Notation cof := (fcof F).
Local Notation ty := (ty F).
Local Notation tm := (tm F).
Local Notation Bool := (On (has_bool F)).
Local Notation Pi := (On (has_pi F)).
Local Notation Sum := (On (has_sum F)).
Local Notation Univ := (On (has_univ F)).
Local Notation TBool := (TBool F).
Local Notation TPi := (TPi F).
Local Notation TSum := (TSum F).
Local Notation TU := (TU F).
Local Notation TEl := (TEl F).
Local Notation var := (var F).
Local Notation com := (com F).
Local Notation abort := (abort F).
Local Notation tsplit := (tsplit F).
Local Notation ttrue := (ttrue F).
Local Notation tfalse := (tfalse F).
Local Notation tif := (tif F).
Local Notation lam := (lam F).
Local Notation app := (app F).
Local Notation tinl := (tinl F).
Local Notation tinr := (tinr F).
Local Notation sumrec := (sumrec F).
Local Notation cU := (cU F).
Local Notation clift := (clift F).
Local Notation cbool := (cbool F).
Local Notation cpi := (cpi F).
Local Notation csum := (csum F).
Local Notation com_pi := (com_pi (F := F)).

(** The rules in C5's order: the base's, Kan composition's and each
    former's are interleaved within each judgment. *)

Inductive wf_ctx : list cof -> list ty -> Prop :=
| C_nil phi : wf_ctx phi []
| C_cons phi Gamma A : wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ctx phi (A :: Gamma)
with wf_ty : list cof -> list ty -> ty -> Prop :=
| W_bool (gb : Bool) phi Gamma : wf_ctx phi Gamma -> wf_ty phi Gamma (TBool gb)
| W_pi (gp : Pi) phi Gamma A B :
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    wf_ty phi Gamma (TPi gp A B)
| W_U (gu : Univ) phi Gamma l : wf_ctx phi Gamma -> wf_ty phi Gamma (TU gu l)
| W_El (gu : Univ) phi Gamma l a :
    has_ty phi Gamma a (TU gu l) -> wf_ty phi Gamma (TEl gu a)
| W_sum (gs : Sum) phi Gamma A B :
    wf_ty phi Gamma A -> wf_ty phi Gamma B -> wf_ty phi Gamma (TSum gs A B)
with has_ty : list cof -> list ty -> tm -> ty -> Prop :=
| T_var phi Gamma n A :
    wf_ctx phi Gamma -> in_ctx Gamma n A -> has_ty phi Gamma (var n) A
| T_true (gb : Bool) phi Gamma :
    wf_ctx phi Gamma -> has_ty phi Gamma (ttrue gb) (TBool gb)
| T_false (gb : Bool) phi Gamma :
    wf_ctx phi Gamma -> has_ty phi Gamma (tfalse gb) (TBool gb)
| T_if (gb : Bool) phi Gamma C u v1 v2 :
    wf_ty phi (TBool gb :: Gamma) C ->
    has_ty phi Gamma u (TBool gb) ->
    has_ty phi Gamma v1 (ty_subst1 (ttrue gb) C) ->
    has_ty phi Gamma v2 (ty_subst1 (tfalse gb) C) ->
    has_ty phi Gamma (tif gb C u v1 v2) (ty_subst1 u C)
| T_lam (gp : Pi) phi Gamma A B t :
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi (A :: Gamma) t B ->
    has_ty phi Gamma (lam gp t) (TPi gp A B)
| T_app (gp : Pi) phi Gamma A B t u :
    has_ty phi Gamma t (TPi gp A B) -> has_ty phi Gamma u A ->
    has_ty phi Gamma (app gp t u) (ty_subst1 u B)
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
| T_cU (gu : Univ) phi Gamma l j :
    wf_ctx phi Gamma -> j < l -> has_ty phi Gamma (cU gu l j) (TU gu l)
| T_cbool (gb : Bool) (gu : Univ) phi Gamma l :
    wf_ctx phi Gamma -> has_ty phi Gamma (cbool gb gu l) (TU gu l)
| T_cpi (gp : Pi) (gu : Univ) phi Gamma l a b :
    has_ty phi Gamma a (TU gu l) -> has_ty phi (TEl gu a :: Gamma) b (TU gu l) ->
    has_ty phi Gamma (cpi gp gu a b) (TU gu l)
| T_clift (gu : Univ) phi Gamma l a :
    has_ty phi Gamma a (TU gu l) -> has_ty phi Gamma (clift gu a) (TU gu (S l))
| T_inl (gs : Sum) phi Gamma A B t :
    wf_ty phi Gamma A -> wf_ty phi Gamma B -> has_ty phi Gamma t A ->
    has_ty phi Gamma (tinl gs t) (TSum gs A B)
| T_inr (gs : Sum) phi Gamma A B t :
    wf_ty phi Gamma A -> wf_ty phi Gamma B -> has_ty phi Gamma t B ->
    has_ty phi Gamma (tinr gs t) (TSum gs A B)
| T_sumrec (gs : Sum) phi Gamma A B C l r s :
    wf_ty phi (TSum gs A B :: Gamma) C ->
    wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    has_ty phi (A :: Gamma) l (sumrec_inl_ty gs C) ->
    has_ty phi (B :: Gamma) r (sumrec_inr_ty gs C) ->
    has_ty phi Gamma s (TSum gs A B) ->
    has_ty phi Gamma (sumrec gs C l r s) (ty_subst1 s C)
| T_csum (gs : Sum) (gu : Univ) phi Gamma l a b :
    has_ty phi Gamma a (TU gu l) -> has_ty phi Gamma b (TU gu l) ->
    has_ty phi Gamma (csum gs gu a b) (TU gu l)
with ty_eq : list cof -> list ty -> ty -> ty -> Prop :=
| TE_refl phi Gamma A : wf_ty phi Gamma A -> ty_eq phi Gamma A A
| TE_sym phi Gamma A B : ty_eq phi Gamma A B -> ty_eq phi Gamma B A
| TE_trans phi Gamma A B C :
    ty_eq phi Gamma A B -> ty_eq phi Gamma B C -> ty_eq phi Gamma A C
| TE_pi (gp : Pi) phi Gamma A A' B B' :
    wf_ty phi Gamma A -> ty_eq phi Gamma A A' -> ty_eq phi (A :: Gamma) B B' ->
    ty_eq phi Gamma (TPi gp A B) (TPi gp A' B')
| TE_absurd phi Gamma A B :
    entails phi cbot -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    ty_eq phi Gamma A B
| TE_split phi Gamma A B a b :
    entails phi (cor a b) -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    ty_eq (a :: phi) Gamma A B -> ty_eq (b :: phi) Gamma A B ->
    ty_eq phi Gamma A B
| TE_El (gu : Univ) phi Gamma l a a' :
    tm_eq phi Gamma a a' (TU gu l) -> ty_eq phi Gamma (TEl gu a) (TEl gu a')
| TE_El_U (gu : Univ) phi Gamma l j :
    wf_ctx phi Gamma -> j < l -> ty_eq phi Gamma (TEl gu (cU gu l j)) (TU gu j)
| TE_El_bool (gb : Bool) (gu : Univ) phi Gamma l :
    wf_ctx phi Gamma -> ty_eq phi Gamma (TEl gu (cbool gb gu l)) (TBool gb)
| TE_El_pi (gp : Pi) (gu : Univ) phi Gamma l a b :
    has_ty phi Gamma (cpi gp gu a b) (TU gu l) ->
    ty_eq phi Gamma (TEl gu (cpi gp gu a b)) (TPi gp (TEl gu a) (TEl gu b))
| TE_El_lift (gu : Univ) phi Gamma l a :
    has_ty phi Gamma a (TU gu l) -> ty_eq phi Gamma (TEl gu (clift gu a)) (TEl gu a)
| TE_sum (gs : Sum) phi Gamma A A' B B' :
    ty_eq phi Gamma A A' -> ty_eq phi Gamma B B' ->
    ty_eq phi Gamma (TSum gs A B) (TSum gs A' B')
| TE_El_sum (gs : Sum) (gu : Univ) phi Gamma l a b :
    has_ty phi Gamma (csum gs gu a b) (TU gu l) ->
    ty_eq phi Gamma (TEl gu (csum gs gu a b)) (TSum gs (TEl gu a) (TEl gu b))
with tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop :=
| E_refl phi Gamma t A : has_ty phi Gamma t A -> tm_eq phi Gamma t t A
| E_sym phi Gamma t u A : tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A
| E_trans phi Gamma t u v A :
    tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A -> tm_eq phi Gamma t v A
| E_conv phi Gamma t u A B :
    tm_eq phi Gamma t u A -> ty_eq phi Gamma A B -> tm_eq phi Gamma t u B
| E_if (gb : Bool) phi Gamma C C' u u' v1 v1' v2 v2' :
    ty_eq phi (TBool gb :: Gamma) C C' ->
    tm_eq phi Gamma u u' (TBool gb) ->
    tm_eq phi Gamma v1 v1' (ty_subst1 (ttrue gb) C) ->
    tm_eq phi Gamma v2 v2' (ty_subst1 (tfalse gb) C) ->
    tm_eq phi Gamma (tif gb C u v1 v2) (tif gb C' u' v1' v2') (ty_subst1 u C)
| E_lam (gp : Pi) phi Gamma A B t t' :
    wf_ty phi Gamma A -> tm_eq phi (A :: Gamma) t t' B ->
    tm_eq phi Gamma (lam gp t) (lam gp t') (TPi gp A B)
| E_app (gp : Pi) phi Gamma A B t t' u u' :
    tm_eq phi Gamma t t' (TPi gp A B) -> tm_eq phi Gamma u u' A ->
    tm_eq phi Gamma (app gp t u) (app gp t' u') (ty_subst1 u B)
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
| E_cpi (gp : Pi) (gu : Univ) phi Gamma l a a' b b' :
    has_ty phi Gamma a (TU gu l) -> tm_eq phi Gamma a a' (TU gu l) ->
    tm_eq phi (TEl gu a :: Gamma) b b' (TU gu l) ->
    tm_eq phi Gamma (cpi gp gu a b) (cpi gp gu a' b') (TU gu l)
| E_clift (gu : Univ) phi Gamma l a a' :
    tm_eq phi Gamma a a' (TU gu l) ->
    tm_eq phi Gamma (clift gu a) (clift gu a') (TU gu (S l))
| E_inl (gs : Sum) phi Gamma A B t t' :
    wf_ty phi Gamma A -> wf_ty phi Gamma B -> tm_eq phi Gamma t t' A ->
    tm_eq phi Gamma (tinl gs t) (tinl gs t') (TSum gs A B)
| E_inr (gs : Sum) phi Gamma A B t t' :
    wf_ty phi Gamma A -> wf_ty phi Gamma B -> tm_eq phi Gamma t t' B ->
    tm_eq phi Gamma (tinr gs t) (tinr gs t') (TSum gs A B)
| E_sumrec (gs : Sum) phi Gamma A B C C' l l' r r' s s' :
    ty_eq phi (TSum gs A B :: Gamma) C C' ->
    wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    tm_eq phi (A :: Gamma) l l' (sumrec_inl_ty gs C) ->
    tm_eq phi (B :: Gamma) r r' (sumrec_inr_ty gs C) ->
    tm_eq phi Gamma s s' (TSum gs A B) ->
    tm_eq phi Gamma (sumrec gs C l r s) (sumrec gs C' l' r' s') (ty_subst1 s C)
| E_csum (gs : Sum) (gu : Univ) phi Gamma l a a' b b' :
    tm_eq phi Gamma a a' (TU gu l) -> tm_eq phi Gamma b b' (TU gu l) ->
    tm_eq phi Gamma (csum gs gu a b) (csum gs gu a' b') (TU gu l)
| E_if_true (gb : Bool) phi Gamma C v1 v2 :
    has_ty phi Gamma (tif gb C (ttrue gb) v1 v2) (ty_subst1 (ttrue gb) C) ->
    tm_eq phi Gamma (tif gb C (ttrue gb) v1 v2) v1 (ty_subst1 (ttrue gb) C)
| E_if_false (gb : Bool) phi Gamma C v1 v2 :
    has_ty phi Gamma (tif gb C (tfalse gb) v1 v2) (ty_subst1 (tfalse gb) C) ->
    tm_eq phi Gamma (tif gb C (tfalse gb) v1 v2) v2 (ty_subst1 (tfalse gb) C)
| E_sumrec_inl (gs : Sum) phi Gamma A B C l r t :
    wf_ty phi (TSum gs A B :: Gamma) C ->
    wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    has_ty phi (A :: Gamma) l (sumrec_inl_ty gs C) ->
    has_ty phi (B :: Gamma) r (sumrec_inr_ty gs C) ->
    has_ty phi Gamma t A ->
    tm_eq phi Gamma (sumrec gs C l r (tinl gs t)) (tm_subst1 t l) (ty_subst1 (tinl gs t) C)
| E_sumrec_inr (gs : Sum) phi Gamma A B C l r t :
    wf_ty phi (TSum gs A B :: Gamma) C ->
    wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    has_ty phi (A :: Gamma) l (sumrec_inl_ty gs C) ->
    has_ty phi (B :: Gamma) r (sumrec_inr_ty gs C) ->
    has_ty phi Gamma t B ->
    tm_eq phi Gamma (sumrec gs C l r (tinr gs t)) (tm_subst1 t r) (ty_subst1 (tinr gs t) C)
| E_app_beta (gp : Pi) phi Gamma A B t u :
    wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B -> has_ty phi Gamma u A ->
    tm_eq phi Gamma (app gp (lam gp t) u) (tm_subst1 u t) (ty_subst1 u B)
| E_lam_eta (gp : Pi) phi Gamma A B t :
    has_ty phi Gamma t (TPi gp A B) ->
    tm_eq phi Gamma t (lam gp (app gp (tm_ren S t) (var 0))) (TPi gp A B)
| E_com_refl phi Gamma A r r' a t b :
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    entails phi (ceq r r') ->
    tm_eq phi Gamma (com A r r' a t b) b (ty_dsubst1 r' A)
| E_com_tube phi Gamma A r r' a t b :
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    entails phi a ->
    tm_eq phi Gamma (com A r r' a t b) (tm_dsubst1 r' t) (ty_dsubst1 r' A)
| E_com_true (gb : Bool) phi Gamma r r' a t b :
    has_ty phi Gamma (com (TBool gb) r r' a t b) (TBool gb) ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (ttrue gb) (TBool gb) ->
    tm_eq phi Gamma b (ttrue gb) (TBool gb) ->
    tm_eq phi Gamma (com (TBool gb) r r' a t b) (ttrue gb) (TBool gb)
| E_com_false (gb : Bool) phi Gamma r r' a t b :
    has_ty phi Gamma (com (TBool gb) r r' a t b) (TBool gb) ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (tfalse gb) (TBool gb) ->
    tm_eq phi Gamma b (tfalse gb) (TBool gb) ->
    tm_eq phi Gamma (com (TBool gb) r r' a t b) (tfalse gb) (TBool gb)
| E_com_inl (gs : Sum) phi Gamma A B r r' a t b t' b' :
    has_ty phi Gamma (com (TSum gs A B) r r' a t b) (ty_dsubst1 r' (TSum gs A B)) ->
    has_ty phi Gamma (com A r r' a t' b') (ty_dsubst1 r' A) ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (tinl gs t') (TSum gs A B) ->
    tm_eq phi Gamma b (tinl gs b') (ty_dsubst1 r (TSum gs A B)) ->
    tm_eq phi Gamma (com (TSum gs A B) r r' a t b) (tinl gs (com A r r' a t' b'))
      (ty_dsubst1 r' (TSum gs A B))
| E_com_inr (gs : Sum) phi Gamma A B r r' a t b t' b' :
    has_ty phi Gamma (com (TSum gs A B) r r' a t b) (ty_dsubst1 r' (TSum gs A B)) ->
    has_ty phi Gamma (com B r r' a t' b') (ty_dsubst1 r' B) ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (tinr gs t') (TSum gs A B) ->
    tm_eq phi Gamma b (tinr gs b') (ty_dsubst1 r (TSum gs A B)) ->
    tm_eq phi Gamma (com (TSum gs A B) r r' a t b) (tinr gs (com B r r' a t' b'))
      (ty_dsubst1 r' (TSum gs A B))
| E_com_pi (gp : Pi) phi Gamma A B r r' a t b :
    has_ty phi Gamma (com (TPi gp A B) r r' a t b)
      (ty_dsubst1 r' (TPi gp A B)) ->
    tm_eq phi Gamma (com (TPi gp A B) r r' a t b)
      (com_pi gp A B r r' a t b) (ty_dsubst1 r' (TPi gp A B))
| E_lift_U (gu : Univ) phi Gamma l j :
    wf_ctx phi Gamma -> j < l ->
    tm_eq phi Gamma (clift gu (cU gu l j)) (cU gu (S l) j) (TU gu (S l))
| E_lift_bool (gb : Bool) (gu : Univ) phi Gamma l :
    wf_ctx phi Gamma ->
    tm_eq phi Gamma (clift gu (cbool gb gu l)) (cbool gb gu (S l)) (TU gu (S l))
| E_lift_pi (gp : Pi) (gu : Univ) phi Gamma l a b :
    has_ty phi Gamma a (TU gu l) -> has_ty phi (TEl gu a :: Gamma) b (TU gu l) ->
    tm_eq phi Gamma (clift gu (cpi gp gu a b)) (cpi gp gu (clift gu a) (clift gu b)) (TU gu (S l))
| E_lift_sum (gs : Sum) (gu : Univ) phi Gamma l a b :
    has_ty phi Gamma a (TU gu l) -> has_ty phi Gamma b (TU gu l) ->
    tm_eq phi Gamma (clift gu (csum gs gu a b)) (csum gs gu (clift gu a) (clift gu b)) (TU gu (S l))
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

End Typing.

(** Π's typing of the identity, from its rules and the base's, at every
    feature set with Π, and sums' typing of an injection. In a module of
    its own, since version (i)'s classes, in the same library, prove a
    lemma of the same name as Π's. *)
Module TypingFacts.
Lemma lam_id_typed F (gp : On (has_pi F)) phi Gamma A :
  wf_ctx F phi Gamma -> wf_ty F phi Gamma A -> wf_ty F phi (A :: Gamma) (ty_ren S A) ->
  has_ty F phi Gamma (lam F gp (var F 0)) (TPi F gp A (ty_ren S A)).
Proof.
  intros HG HA HA'; apply T_lam; [exact HA | exact HA' |].
  apply T_var; [apply C_cons; assumption | apply in_here].
Qed.

(** The left injection of a variable, at every feature set with sums. *)
Lemma inl_var_typed F (gs : On (has_sum F)) phi Gamma A B :
  wf_ctx F phi Gamma -> wf_ty F phi Gamma A -> wf_ty F phi (A :: Gamma) (ty_ren S A) ->
  wf_ty F phi (A :: Gamma) B ->
  has_ty F phi (A :: Gamma) (tinl F gs (var F 0)) (TSum F gs (ty_ren S A) B).
Proof.
  intros HG HA HA' HB; apply T_inl; [exact HA' | exact HB |].
  apply T_var; [apply C_cons; assumption | apply in_here].
Qed.
End TypingFacts.
