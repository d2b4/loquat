(** Equality under a system's cofibration from the instances at its
    faces, generic over the terms and the judgments: two terms typed
    under cofibration hypotheses that entail the disjunction of a
    system's faces, and judgmentally equal at the instance of each face
    by its unifier, are judgmentally equal ([tm_eq_faces]); types
    likewise ([ty_eq_faces]). A module type [SysFacesJudgments] holds
    C1a's faces, their disjunction and unifiers, the row's definition of
    a system's laws ([sys_ok]), with [disj], [entails_unifier] and
    [sys_ok] read through laws the row proves by [eq_refl], and the
    rules and lemmas the proofs use; a functor [Make] over it proves the
    lemmas. A rung's `RowSysFaces.v` gives the fields, and its
    `SysFaces.v` includes [Make] at that row.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's to C4's [SysFaces.v] (CartesianGlue,
    CartesianCircle, CartesianUniverses), whose source is C2's
    FaceDecision.v, with each step by computation on the interval's
    definitions a law of the module type. The module type and functor
    follow the reuse pilot (`docs/experiments/cubical-reuse.md`,
    "Variant (b)").

    System: LibCubical. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** C1a's dimensions, cofibrations, faces and entailment, the row's
    syntax, judgments and definition of [sys_ok], and the laws, rules
    and lemmas of `SysFaces.v`'s proofs. *)
Module Type SysFacesJudgments.
  Parameter Inline dim cof eqn : Type.
  Parameter Inline dvar : nat -> dim.
  Parameter Inline ceq : dim -> dim -> cof.
  Parameter Inline cbot : cof.
  Parameter Inline cor : cof -> cof -> cof.
  Parameter Inline eqc : eqn -> cof.
  Parameter Inline disj : list eqn -> cof.
  Parameter Inline proper : eqn -> bool.
  Parameter Inline face_mgu : eqn -> nat -> dim.
  Parameter Inline entails : list cof -> cof -> Prop.
  Parameter Inline sat : (nat -> dim) -> list cof -> Prop.
  Parameter Inline entails_unifier : list cof -> (nat -> dim) -> Prop.
  Parameter Inline sys_ok : (cof -> cof) -> (eqn -> nat -> dim) -> Prop.
  Parameter Inline ty tm : Type.
  Parameter Inline TBool : ty.
  Parameter Inline ttrue tfalse abort : tm.
  Parameter Inline ty_dsubst : (nat -> dim) -> ty -> ty.
  Parameter Inline tm_dsubst : (nat -> dim) -> tm -> tm.
  Parameter Inline wf_ctx : list cof -> list ty -> Prop.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline ty_eq : list cof -> list ty -> ty -> ty -> Prop.
  Parameter Inline tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop.

  (** ** C1a's definitions, and the row's of [sys_ok], which it proves
      by [eq_refl] *)
  Parameter Inline disj_nil : disj [] = cbot.
  Parameter Inline disj_cons : forall e es, disj (e :: es) = cor (eqc e) (disj es).
  Parameter Inline entails_unifier_def : forall phi theta,
    entails_unifier phi theta = forall n, entails phi (ceq (dvar n) (theta n)).
  Parameter Inline sys_ok_def : forall k u, sys_ok k u =
    ((forall e, proper e = true ->
        entails_unifier [k (eqc e)] (u e) /\ sat (u e) [k (eqc e)]) /\
     (forall e es, In e es -> entails [k (eqc e)] (k (disj es)))).

  (** ** C1a's laws of entailment *)
  Parameter Inline entails_head : forall phi a, entails (a :: phi) a.
  Parameter Inline entails_weaken : forall phi a,
    entails phi a -> forall psi, incl phi psi -> entails psi a.

  (** ** The row's rules and lemmas *)
  Parameter Inline sys_ok_glue : sys_ok (fun c => c) face_mgu.
  Parameter Inline C_nil : forall phi, wf_ctx phi [].
  Parameter Inline T_true : forall phi Gamma, wf_ctx phi Gamma -> has_ty phi Gamma ttrue TBool.
  Parameter Inline T_false : forall phi Gamma,
    wf_ctx phi Gamma -> has_ty phi Gamma tfalse TBool.
  Parameter Inline E_conv : forall phi Gamma t u A B,
    tm_eq phi Gamma t u A -> ty_eq phi Gamma A B -> tm_eq phi Gamma t u B.
  Parameter Inline E_sym : forall phi Gamma t u A,
    tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A.
  Parameter Inline E_trans : forall phi Gamma t u v A,
    tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A -> tm_eq phi Gamma t v A.
  Parameter Inline E_absurd : forall phi Gamma t A,
    entails phi cbot -> has_ty phi Gamma t A -> tm_eq phi Gamma t abort A.
  Parameter Inline TE_sym : forall phi Gamma A B, ty_eq phi Gamma A B -> ty_eq phi Gamma B A.
  Parameter Inline TE_trans : forall phi Gamma A B C,
    ty_eq phi Gamma A B -> ty_eq phi Gamma B C -> ty_eq phi Gamma A C.
  Parameter Inline TE_absurd : forall phi Gamma A B,
    entails phi cbot -> wf_ty phi Gamma A -> wf_ty phi Gamma B -> ty_eq phi Gamma A B.
  Parameter Inline TE_split : forall phi Gamma A B a b,
    entails phi (cor a b) -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    ty_eq (a :: phi) Gamma A B -> ty_eq (b :: phi) Gamma A B -> ty_eq phi Gamma A B.
  Parameter Inline tm_eq_or : forall phi Gamma a b t u A,
    entails phi (cor a b) -> wf_ty phi Gamma A ->
    has_ty phi Gamma t A -> has_ty phi Gamma u A ->
    tm_eq (a :: phi) Gamma t u A -> tm_eq (b :: phi) Gamma t u A -> tm_eq phi Gamma t u A.
  Parameter Inline has_ty_wf_ty : forall phi Gamma t A, has_ty phi Gamma t A -> wf_ty phi Gamma A.
  Parameter Inline has_ty_wf_ctx : forall phi Gamma t A,
    has_ty phi Gamma t A -> wf_ctx phi Gamma.
  Parameter Inline wf_ty_wf_ctx : forall phi Gamma A, wf_ty phi Gamma A -> wf_ctx phi Gamma.
  Parameter Inline has_ty_cof_weaken : forall phi a Gamma t A,
    has_ty phi Gamma t A -> has_ty (a :: phi) Gamma t A.
  Parameter Inline wf_ty_cof_cons : forall phi a Gamma A,
    wf_ty phi Gamma A -> wf_ty (a :: phi) Gamma A.
  Parameter Inline tm_eq_unifier : forall psi theta Gamma t u A,
    entails_unifier psi theta -> wf_ctx psi Gamma ->
    tm_eq [] (map (ty_dsubst theta) Gamma) t u A -> tm_eq psi Gamma t u A.
  Parameter Inline ty_eq_unifier : forall psi theta Gamma A B,
    entails_unifier psi theta -> wf_ctx psi Gamma ->
    ty_eq [] (map (ty_dsubst theta) Gamma) A B -> ty_eq psi Gamma A B.
  Parameter Inline ty_eq_dsubst_conv : forall phi Gamma A sigma, wf_ty phi Gamma A ->
    entails_unifier phi sigma -> ty_eq phi Gamma A (ty_dsubst sigma A).
  Parameter Inline tm_eq_dsubst_conv : forall phi Gamma t A sigma, has_ty phi Gamma t A ->
    entails_unifier phi sigma -> tm_eq phi Gamma t (tm_dsubst sigma t) A.
End SysFacesJudgments.

Module Make (Import R : SysFacesJudgments).

Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** A face's unifier, entailed by the face, is entailed by the face
    added to any hypotheses. *)
Local Lemma unifier_head k u e phi : sys_ok k u -> proper e = true ->
  entails_unifier (k (eqc e) :: phi) (u e).
Proof.
  rewrite sys_ok_def, !entails_unifier_def; intros Hok Hp n.
  destruct (proj1 Hok e Hp) as [Hu _]; rewrite entails_unifier_def in Hu.
  apply (entails_weaken _ _ (Hu n)); intros x [<- | []]; now left.
Qed.

(** * Equality from the instances at the faces *)

(** Two terms equal at the instance of each face of a system are equal
    under its cofibration. *)
Lemma tm_eq_faces k th es : forall phi Gamma t t' T,
  sys_ok k th -> (forall e, In e es -> proper e = true) ->
  (forall e es, k (disj (e :: es)) = cor (k (eqc e)) (k (disj es))) -> k cbot = cbot ->
  (forall e, In e es ->
     tm_eq [] (dctx (th e) Gamma) (tm_dsubst (th e) t) (tm_dsubst (th e) t') (ty_dsubst (th e) T)) ->
  entails phi (k (disj es)) -> has_ty phi Gamma t T -> has_ty phi Gamma t' T ->
  tm_eq phi Gamma t t' T.
Proof.
  induction es as [| e es IH]; intros phi Gamma t t' T Hok Hp Hk Hk0 Hi Hc Ht Ht'.
  - rewrite disj_nil, Hk0 in Hc.
    exact (E_trans _ _ _ _ _ _ (E_absurd _ _ _ _ Hc Ht) (E_sym _ _ _ _ _ (E_absurd _ _ _ _ Hc Ht'))).
  - rewrite Hk in Hc.
    apply (tm_eq_or _ _ _ _ _ _ _ Hc (has_ty_wf_ty _ _ _ _ Ht) Ht Ht').
    2: { apply IH; auto.
         - intros e' He'; apply Hp; now right.
         - intros e' He'; apply Hi; now right.
         - apply entails_head.
         - now apply has_ty_cof_weaken.
         - now apply has_ty_cof_weaken. }
    set (psi := k (eqc e) :: phi).
    assert (Hun : entails_unifier psi (th e))
      by exact (unifier_head _ _ _ _ Hok (Hp e (or_introl eq_refl))).
    assert (Hpt : has_ty psi Gamma t T) by now apply has_ty_cof_weaken.
    assert (Hpt' : has_ty psi Gamma t' T) by now apply has_ty_cof_weaken.
    pose proof (has_ty_wf_ctx _ _ _ _ Hpt) as HG.
    pose proof (tm_eq_unifier _ _ _ _ _ _ Hun HG (Hi e (or_introl eq_refl))) as E.
    pose proof (ty_eq_dsubst_conv _ _ _ _ (has_ty_wf_ty _ _ _ _ Hpt) Hun) as ET.
    apply (E_trans _ _ _ (tm_dsubst (th e) t)); [exact (tm_eq_dsubst_conv _ _ _ _ _ Hpt Hun) |].
    apply (E_trans _ _ _ (tm_dsubst (th e) t'));
      [exact (E_conv _ _ _ _ _ _ E (TE_sym _ _ _ _ ET)) |].
    exact (E_sym _ _ _ _ _ (tm_eq_dsubst_conv _ _ _ _ _ Hpt' Hun)).
Qed.

(** Two types equal at the instance of each face of a Glue type's
    system are equal under its cofibration. *)
Lemma ty_eq_faces es : forall phi Gamma A A',
  (forall e, In e es -> proper e = true) ->
  (forall e, In e es ->
     ty_eq [] (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) A) (ty_dsubst (face_mgu e) A')) ->
  entails phi (disj es) -> wf_ty phi Gamma A -> wf_ty phi Gamma A' ->
  ty_eq phi Gamma A A'.
Proof.
  induction es as [| e es IH]; intros phi Gamma A A' Hp Hi Hc HA HA';
    [rewrite disj_nil in Hc | rewrite disj_cons in Hc].
  - exact (TE_absurd _ _ _ _ Hc HA HA').
  - apply (TE_split _ _ _ _ _ _ Hc HA HA').
    2: { apply IH; auto.
         - intros e' He'; apply Hp; now right.
         - intros e' He'; apply Hi; now right.
         - apply entails_head.
         - now apply wf_ty_cof_cons.
         - now apply wf_ty_cof_cons. }
    set (psi := eqc e :: phi).
    assert (Hun : entails_unifier psi (face_mgu e))
      by exact (unifier_head (fun c => c) _ _ _ sys_ok_glue (Hp e (or_introl eq_refl))).
    assert (HpA : wf_ty psi Gamma A) by now apply wf_ty_cof_cons.
    assert (HpA' : wf_ty psi Gamma A') by now apply wf_ty_cof_cons.
    pose proof (wf_ty_wf_ctx _ _ _ HpA) as HG.
    pose proof (ty_eq_unifier _ _ _ _ _ Hun HG (Hi e (or_introl eq_refl))) as E.
    apply (TE_trans _ _ _ (ty_dsubst (face_mgu e) A)); [exact (ty_eq_dsubst_conv _ _ _ _ HpA Hun) |].
    apply (TE_trans _ _ _ (ty_dsubst (face_mgu e) A')); [exact E |].
    exact (TE_sym _ _ _ _ (ty_eq_dsubst_conv _ _ _ _ HpA' Hun)).
Qed.

(** * Examples *)

(** Under the absurd cofibration, the empty system relates any two
    terms of a type. *)
Example tm_eq_faces_nil : tm_eq [cbot] [] ttrue tfalse TBool.
Proof.
  apply (tm_eq_faces (fun c => c) face_mgu []); try easy.
  - exact sys_ok_glue.
  - intros; apply disj_cons.
  - rewrite disj_nil; apply entails_head.
  - apply T_true, C_nil.
  - apply T_false, C_nil.
Qed.

End Make.
