(** The inversion of C2-Plain's normal forms as a relation (NfOf.v) by
    the head of the normal form: a derivation gives a term or type
    judgmentally equal to the related one, at a type equal to the
    related one, with the premises of the rule of the head ([ne_root],
    [nf_root], [nfty_root]); the conversions the relations are closed
    under collapse into the equalities. Uniqueness (NfOfUnique.v)
    inverts the second derivation so. Unlike C2's, a normal Glue type
    inverts to the premises of [nt_glue], its parts' systems included.
    Part (r2) of the experiment "Uniqueness of (a′)'s normal forms on
    C2-Plain" (docs/experiments/plainness-uniqueness.md).

    Source: Written here, following C2's NfOfInv.v (CartesianGlue) for
    the fragment.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NfOf, CartesianInterval.Faces,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.CartesianGlue_Plain Require Export NfOf.
Import ListNotations.

(** * Inversion by the head of the normal form *)

(** The heads of neutral normal forms. *)
Definition ne_head (x : tm) : Prop :=
  match x with
  | var _ | tif _ _ _ _ | unglue _ _ _ => True
  | _ => False
  end.

Lemma ne_of_head Gamma u e A : ne_of Gamma u e A -> ne_head e.
Proof. induction 1; cbn; easy. Qed.

(** The premises of the rule of a neutral normal form's head, for a
    term [w] of type [A]. *)
Definition ne_root (Gamma : list ty) (w x : tm) (A : ty) : Prop :=
  match x with
  | var n => w = var n /\ has_ty [] Gamma w A
  | tif C' e t1 t2 =>
      exists C u v1 v2, w = tif C u v1 v2 /\ A = ty_subst1 u C /\
        nfty_of (TBool :: Gamma) C C' /\ ne_of Gamma u e TBool /\
        nf_of Gamma (ty_subst1 ttrue C) v1 t1 /\ nf_of Gamma (ty_subst1 tfalse C) v2 t2
  | unglue a f' e =>
      exists c T f g u, f' = abort /\ w = unglue c (qeqv f g) u /\
        ne_of Gamma u e (TGlue c T (qeqv f g) A) /\
        ~ entails [] c /\ entails [c] a /\ entails [a] c
  | _ => False
  end.

Theorem ne_of_inv Gamma w x A :
  ne_of Gamma w x A ->
  exists w0 A0, ne_root Gamma w0 x A0 /\ tm_eq [] Gamma w0 w A0 /\ ty_eq [] Gamma A0 A.
Proof.
  intros H; induction H as [| | | Gamma u u' e A0 A' H (w0 & A1 & Hr & E1 & E2) Euu EAA].
  4: { exists w0, A1; split; [exact Hr | split; [| exact (TE_trans _ _ _ _ _ E2 EAA)]].
       exact (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ Euu (TE_sym _ _ _ _ E2))). }
  all: match goal with
       | |- exists w0 A0, ne_root ?G w0 ?x A0 /\ tm_eq [] _ w0 ?w A0 /\ ty_eq [] _ A0 ?A =>
           assert (Hw : has_ty [] G w A)
             by (apply (ne_of_typed G _ x); econstructor; eassumption)
       end.
  all: eexists _, _; split;
    [| exact (conj (E_refl _ _ _ _ Hw) (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Hw)))]; cbn;
    eauto 12.
Qed.

(** The premises of the rule of a normal form's head, at the type [A]. *)
Definition nf_root (Gamma : list ty) (A : ty) (w x : tm) : Prop :=
  match x with
  | ttrue => A = TBool /\ tm_eq [] Gamma w ttrue TBool
  | tfalse => A = TBool /\ tm_eq [] Gamma w tfalse TBool
  | glue a s b =>
      exists c T f g B es, A = TGlue c T (qeqv f g) B /\ a = disj es /\ has_ty [] Gamma w A /\
        ~ entails [] c /\ entails [c] (disj es) /\ entails [disj es] c /\
        nfsys_of Gamma T w es s /\ nf_of Gamma B (unglue c (qeqv f g) w) b
  | _ => A = TBool /\ ne_of Gamma w x TBool
  end.

Theorem nf_of_inv Gamma A w x :
  nf_of Gamma A w x ->
  exists w0 A0, nf_root Gamma A0 w0 x /\ tm_eq [] Gamma w0 w A0 /\ ty_eq [] Gamma A0 A.
Proof.
  intros H; induction H as [Gamma u e He | | | | Gamma A A' u u' t H (w0 & A1 & Hr & E1 & E2)
    Euu EAA].
  5: { exists w0, A1; split; [exact Hr | split; [| exact (TE_trans _ _ _ _ _ E2 EAA)]].
       exact (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ Euu (TE_sym _ _ _ _ E2))). }
  all: match goal with
       | |- exists w0 A0, nf_root ?G A0 w0 ?x /\ tm_eq [] _ w0 ?w A0 /\ ty_eq [] _ A0 ?A =>
           assert (Hw : has_ty [] G w A)
             by (apply (nf_of_typed G _ _ x); econstructor; eassumption)
       end.
  all: eexists _, _; split;
    [| exact (conj (E_refl _ _ _ _ Hw) (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Hw)))].
  1: pose proof (ne_of_head _ _ _ _ He) as Hh; destruct e; cbn in Hh |- *; easy.
  all: cbn; eauto 12.
  exists c, T, f, g, B, es; tauto.
Qed.

(** The premises of the rule of a normal type's head. *)
Definition nfty_root (Gamma : list ty) (C X : ty) : Prop :=
  match X with
  | TBool => C = TBool /\ wf_ctx [] Gamma
  | TGlue a T' q B' =>
      exists c T f g B es f' g', q = qeqv f' g' /\ C = TGlue c T (qeqv f g) B /\
        a = disj es /\ wf_ty [] Gamma C /\
        ~ entails [] c /\ entails [c] (disj es) /\ entails [disj es] c /\
        nftysys_of Gamma T es T' /\ nfsys_of (T :: Gamma) (ty_ren S B) f es f' /\
        nfsys_of (B :: Gamma) (ty_ren S T) g es g' /\ nfty_of Gamma B B'
  | _ => False
  end.

Theorem nfty_of_inv Gamma C X :
  nfty_of Gamma C X -> exists C0, nfty_root Gamma C0 X /\ ty_eq [] Gamma C0 C.
Proof.
  intros H; induction H as [| | Gamma C C2 C' H (C0 & Hr & E) E'].
  3: exists C0; exact (conj Hr (TE_trans _ _ _ _ _ E E')).
  all: match goal with
       | |- exists C0, nfty_root ?G C0 ?X /\ ty_eq [] _ C0 ?C =>
           assert (HC : wf_ty [] G C) by (apply (nfty_of_wf G _ X); econstructor; eassumption)
       end.
  all: eexists; split; [| exact (TE_refl _ _ _ HC)]; cbn; eauto 12.
  exists c, T, f, g, B, es, f', g'; tauto.
Qed.

(** A neutral normal form at [nf_of], inverted. *)
Lemma nf_of_ne_inv Gamma A w x :
  nf_of Gamma A w x -> ne_head x ->
  exists w0, ne_of Gamma w0 x TBool /\ tm_eq [] Gamma w0 w TBool /\ ty_eq [] Gamma TBool A.
Proof.
  intros H Hx; destruct (nf_of_inv _ _ _ _ H) as (w0 & A0 & Hr & E & EA).
  destruct x; cbn in Hx; try contradiction; destruct Hr as [-> Hr]; now exists w0.
Qed.

(** * Examples *)

(** The normal form [true] inverts to an equality with [true]. *)
Example nf_of_true_inv w :
  nf_of [] TBool w ttrue -> tm_eq [] [] w ttrue TBool.
Proof.
  intros H; destruct (nf_of_inv _ _ _ _ H) as (w0 & A0 & [-> E0] & E & _).
  exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ E) E0).
Qed.
