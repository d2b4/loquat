(** The inversion of C3's normal forms as a relation (NfOf.v) by the
    head of the normal form: a derivation gives a term judgmentally
    equal to the related one, at a type equal to the related one, with
    the premises of the rule of the head ([ne_root], [nf_root],
    [nfty_root]); the conversions the relations are closed under
    collapse into the two equalities. A composition is a neutral at
    [bool] and a normal form at the circle, so the head of a neutral
    is a composition only at [bool]. Part (d6a) of C3's Dec
    (docs/plans/c3-dec.md).

    Source: Written here, following C2's NfOfInv.v (CartesianGlue),
    with the circle's normal forms.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NfOf, CartesianInterval.Faces, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.CartesianCircle Require Export NfOf.
Import ListNotations.

(** * Inversion by the head of the normal form *)

(** The heads of neutral normal forms. *)
Definition ne_head (x : tm) : Prop :=
  match x with
  | var _ | app _ _ | fst _ | snd _ | papp _ _ | tif _ _ _ _ | com TBool _ _ _ _ _
  | unglue _ _ _ | s1ind _ _ _ _ => True
  | _ => False
  end.

Lemma ne_of_head Gamma u e A : ne_of Gamma u e A -> ne_head e.
Proof. induction 1; cbn; easy. Qed.

(** The premises of the rule of a neutral normal form's head, for a
    term [w] of type [A]. *)
Definition ne_root (Gamma : list ty) (w x : tm) (A : ty) : Prop :=
  match x with
  | var n => w = var n /\ has_ty [] Gamma w A
  | app e t =>
      exists u v A1 B1, w = app u v /\ A = ty_subst1 v B1 /\
        ne_of Gamma u e (TPi A1 B1) /\ nf_of Gamma A1 v t
  | fst e => exists u B1, w = fst u /\ ne_of Gamma u e (TSigma A B1)
  | snd e =>
      exists u A1 B1, w = snd u /\ A = ty_subst1 (fst u) B1 /\ ne_of Gamma u e (TSigma A1 B1)
  | papp e r =>
      exists u A1 a0 a1 i, r = dvar i /\ w = papp u (dvar i) /\ A = ty_dsubst1 (dvar i) A1 /\
        ne_of Gamma u e (TPath A1 a0 a1)
  | tif C' e t1 t2 =>
      exists C u v1 v2, w = tif C u v1 v2 /\ A = ty_subst1 u C /\
        nfty_of (TBool :: Gamma) C C' /\ ne_of Gamma u e TBool /\
        nf_of Gamma (ty_subst1 ttrue C) v1 t1 /\ nf_of Gamma (ty_subst1 tfalse C) v2 t2
  | com X r r' a s bn =>
      exists es a0 t b, X = TBool /\ a = disj es /\ w = com TBool r r' a0 t b /\ A = TBool /\
        has_ty [] Gamma w TBool /\ entails [a0] (disj es) /\ entails [disj es] a0 /\
        nfsys_of (dshift_ctx Gamma) TBool t cshift (fun e => dup (face_mgu e)) es s /\
        nf_of Gamma TBool b bn
  | s1ind C' tb tl e =>
      exists C b l u, w = s1ind C b l u /\ A = ty_subst1 u C /\ has_ty [] Gamma w A /\
        nfty_of (TS1 :: Gamma) C C' /\ ne_of Gamma u e TS1 /\
        nf_of Gamma (ty_subst1 tbase C) b tb /\
        nf_of (dshift_ctx Gamma) (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) l tl
  | unglue a f' e =>
      exists c T f u, f' = abort /\ w = unglue c f u /\ ne_of Gamma u e (TGlue c T f A) /\
        ~ entails [] c /\ entails [c] a /\ entails [a] c
  | _ => False
  end.

Theorem ne_of_inv Gamma w x A :
  ne_of Gamma w x A ->
  exists w0 A0, ne_root Gamma w0 x A0 /\ tm_eq [] Gamma w0 w A0 /\ ty_eq [] Gamma A0 A.
Proof.
  intros H; induction H as [| | | | | | | | | Gamma u u' e A0 A' H (w0 & A1 & Hr & E1 & E2) Euu EAA].
  10: { exists w0, A1; split; [exact Hr | split; [| exact (TE_trans _ _ _ _ _ E2 EAA)]].
       exact (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ Euu (TE_sym _ _ _ _ E2))). }
  all: match goal with
       | |- exists w0 A0, ne_root ?G w0 ?x A0 /\ tm_eq [] _ w0 ?w A0 /\ ty_eq [] _ A0 ?A =>
           assert (Hw : has_ty [] G w A)
             by (apply (ne_of_typed G _ x); econstructor; eassumption)
       end.
  all: eexists _, _; split;
    [| exact (conj (E_refl _ _ _ _ Hw) (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Hw)))]; cbn;
    eauto 12.
  exists es, a, t, b; tauto.
Qed.

(** The premises of the rule of a normal form's head, at the type [A]. *)
Definition nf_root (Gamma : list ty) (A : ty) (w x : tm) : Prop :=
  match x with
  | ttrue => A = TBool /\ tm_eq [] Gamma w ttrue TBool
  | tfalse => A = TBool /\ tm_eq [] Gamma w tfalse TBool
  | lam t =>
      exists A1 B1, A = TPi A1 B1 /\ has_ty [] Gamma w A /\
        nf_of (A1 :: Gamma) B1 (app (tm_ren S w) (var 0)) t
  | pair t1 t2 =>
      exists A1 B1, A = TSigma A1 B1 /\ has_ty [] Gamma w A /\ nf_of Gamma A1 (fst w) t1 /\
        nf_of Gamma (ty_subst1 (fst w) B1) (snd w) t2
  | plam t =>
      exists A1 a0 a1, A = TPath A1 a0 a1 /\ has_ty [] Gamma w A /\
        nf_of (dshift_ctx Gamma) A1 (papp (tm_dshift w) (dvar 0)) t
  | glue a s b =>
      exists c T f B es, A = TGlue c T f B /\ a = disj es /\ has_ty [] Gamma w A /\
        ~ entails [] c /\ entails [c] (disj es) /\ entails [disj es] c /\
        nfsys_of Gamma T w (fun c => c) face_mgu es s /\ nf_of Gamma B (unglue c f w) b
  | tbase => A = TS1 /\ tm_eq [] Gamma w tbase TS1
  | tloop r => exists i, r = dvar i /\ A = TS1 /\ tm_eq [] Gamma w (tloop (dvar i)) TS1
  | com TS1 r r' a s bn =>
      exists es a0 t b, a = disj es /\ w = com TS1 r r' a0 t b /\ A = TS1 /\
        has_ty [] Gamma w TS1 /\ entails [a0] (disj es) /\ entails [disj es] a0 /\
        nfsys_of (dshift_ctx Gamma) TS1 t cshift (fun e => dup (face_mgu e)) es s /\
        nf_of Gamma TS1 b bn
  | _ => (A = TBool \/ A = TS1) /\ ne_of Gamma w x A
  end.

Theorem nf_of_inv Gamma A w x :
  nf_of Gamma A w x ->
  exists w0 A0, nf_root Gamma A0 w0 x /\ tm_eq [] Gamma w0 w A0 /\ ty_eq [] Gamma A0 A.
Proof.
  intros H; induction H as [Gamma u e He | | | | | | | Gamma u e He | | | | Gamma A A' u u' t H
    (w0 & A1 & Hr & E1 & E2) Euu EAA].
  12: { exists w0, A1; split; [exact Hr | split; [| exact (TE_trans _ _ _ _ _ E2 EAA)]].
       exact (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ Euu (TE_sym _ _ _ _ E2))). }
  all: match goal with
       | |- exists w0 A0, nf_root ?G A0 w0 ?x /\ tm_eq [] _ w0 ?w A0 /\ ty_eq [] _ A0 ?A =>
           assert (Hw : has_ty [] G w A)
             by (apply (nf_of_typed G _ _ x); econstructor; eassumption)
       end.
  all: eexists _, _; split;
    [| exact (conj (E_refl _ _ _ _ Hw) (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Hw)))].
  1, 8: pose proof (ne_of_head _ _ _ _ He) as Hh; destruct e; cbn in Hh |- *; try contradiction;
    try (split; [auto | exact He]);
    match goal with T : ty |- _ => destruct T end; cbn in Hh |- *; try contradiction;
    split; [auto | exact He].
  all: cbn; eauto 12.
  exists c, T, f, B, es; tauto.
Qed.

(** The premises of the rule of a normal type's head. *)
Definition nfty_root (Gamma : list ty) (C X : ty) : Prop :=
  match X with
  | TBool => C = TBool /\ wf_ctx [] Gamma
  | TS1 => C = TS1 /\ wf_ctx [] Gamma
  | TPi A' B' => exists A B, C = TPi A B /\ nfty_of Gamma A A' /\ nfty_of (A :: Gamma) B B'
  | TSigma A' B' =>
      exists A B, C = TSigma A B /\ nfty_of Gamma A A' /\ nfty_of (A :: Gamma) B B'
  | TPath A' t0 t1 =>
      exists A a0 a1, C = TPath A a0 a1 /\ nfty_of (dshift_ctx Gamma) A A' /\
        nf_of Gamma (ty_dsubst1 d0 A) a0 t0 /\ nf_of Gamma (ty_dsubst1 d1 A) a1 t1
  | TGlue a T' f' B' =>
      exists c T f B es, C = TGlue c T f B /\ a = disj es /\ wf_ty [] Gamma C /\
        ~ entails [] c /\ entails [c] (disj es) /\ entails [disj es] c /\
        nftysys_of Gamma T es T' /\ nfsys_of Gamma (equiv T B) f (fun c => c) face_mgu es f' /\
        nfty_of Gamma B B'
  end.

Theorem nfty_of_inv Gamma C X :
  nfty_of Gamma C X -> exists C0, nfty_root Gamma C0 X /\ ty_eq [] Gamma C0 C.
Proof.
  intros H; induction H as [| | | | | | Gamma C C2 C' H (C0 & Hr & E) E'].
  7: exists C0; exact (conj Hr (TE_trans _ _ _ _ _ E E')).
  all: match goal with
       | |- exists C0, nfty_root ?G C0 ?X /\ ty_eq [] _ C0 ?C =>
           assert (HC : wf_ty [] G C) by (apply (nfty_of_wf G _ X); econstructor; eassumption)
       end.
  all: eexists; split; [| exact (TE_refl _ _ _ HC)]; cbn; eauto 12.
  exists c, T, f, B, es; tauto.
Qed.

(** A neutral normal form at [nf_of], inverted: at [bool] or at the
    circle. *)
Lemma nf_of_ne_inv Gamma A w x :
  nf_of Gamma A w x -> ne_head x ->
  exists w0 A0, (A0 = TBool \/ A0 = TS1) /\ ne_of Gamma w0 x A0 /\ tm_eq [] Gamma w0 w A0 /\
    ty_eq [] Gamma A0 A.
Proof.
  intros H Hx; destruct (nf_of_inv _ _ _ _ H) as (w0 & A0 & Hr & E & EA).
  destruct x; cbn in Hx; try contradiction;
    try (destruct Hr as [HA Hr]; now exists w0, A0).
  destruct t; cbn in Hx; try contradiction; destruct Hr as [HA Hr]; now exists w0, A0.
Qed.
