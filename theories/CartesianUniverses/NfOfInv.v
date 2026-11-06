(** The inversion of C4's normal forms as a relation (NfOf.v) by the
    head of the normal form: a derivation gives a term judgmentally
    equal to the related one, at a type equal to the related one, with
    the premises of the rule of the head ([ne_root], [nf_root],
    [nfty_root]); the conversions the relations are closed under
    collapse into the two equalities. A composition is a neutral at
    [bool] and at the decoding of a code, and a normal form at the
    circle. Part (n4b) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's NfOfInv.v (CartesianCircle),
    with the cases of NfOf.v that C3 lacks.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NfOf,
    CartesianUniverses.Presupposition, CartesianInterval.Faces, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.CartesianUniverses Require Export NfOf.
From Loquat.CartesianUniverses Require Import Presupposition.
Import ListNotations.

(** * Inversion by the head of the normal form *)

(** The heads of neutral normal forms. *)
Definition ne_head (x : tm) : Prop :=
  match x with
  | var _ | app _ _ | fst _ | snd _ | papp _ _ | tif _ _ _ _ | com TBool _ _ _ _ _
  | com (TEl _) _ _ _ _ _ | unglue _ _ _ | s1ind _ _ _ _ => True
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
      exists u v A1 B1 NA NB, w = app u v /\ A = ty_subst1 v B1 /\
        ne_of Gamma u e (TPi A1 B1) /\ nfty_of Gamma A1 NA /\ nfty_of (A1 :: Gamma) B1 NB /\
        nbety Gamma (TPi A1 B1) (TPi NA NB) /\ nf_of Gamma A1 v t
  | fst e =>
      exists u B1 NA NB, w = fst u /\ ne_of Gamma u e (TSigma A B1) /\ nfty_of Gamma A NA /\
        nfty_of (A :: Gamma) B1 NB /\ nbety Gamma (TSigma A B1) (TSigma NA NB)
  | snd e =>
      exists u A1 B1 NA NB, w = snd u /\ A = ty_subst1 (fst u) B1 /\
        ne_of Gamma u e (TSigma A1 B1) /\ nfty_of Gamma A1 NA /\
        nfty_of (A1 :: Gamma) B1 NB /\ nbety Gamma (TSigma A1 B1) (TSigma NA NB)
  | papp e r =>
      exists u A1 a0 a1 i NA t0 t1, r = dvar i /\ w = papp u (dvar i) /\
        A = ty_dsubst1 (dvar i) A1 /\ ne_of Gamma u e (TPath A1 a0 a1) /\
        nfty_of (dshift_ctx Gamma) A1 NA /\ nbety Gamma (TPath A1 a0 a1) (TPath NA t0 t1)
  | tif C' e t1 t2 =>
      exists C u v1 v2, w = tif C u v1 v2 /\ A = ty_subst1 u C /\
        nfty_of (TBool :: Gamma) C C' /\ ne_of Gamma u e TBool /\
        nf_of Gamma (ty_subst1 ttrue C) v1 t1 /\ nf_of Gamma (ty_subst1 tfalse C) v2 t2
  | com X r r' a s bn =>
      (exists es a0 t b, X = TBool /\ a = disj es /\ w = com TBool r r' a0 t b /\ A = TBool /\
         has_ty [] Gamma w TBool /\ entails [a0] (disj es) /\ entails [disj es] a0 /\
         nfsys_of (dshift_ctx Gamma) TBool t cshift (fun e => dup (face_mgu e)) es s /\
         nf_of Gamma TBool b bn) \/
      (exists B e es a0 t b, X = TEl e /\ a = disj es /\ w = com B r r' a0 t b /\
         A = ty_dsubst1 r' B /\ has_ty [] Gamma w A /\ nfty_of (dshift_ctx Gamma) B (TEl e) /\
         entails [a0] (disj es) /\ entails [disj es] a0 /\
         nfsys_of (dshift_ctx Gamma) B t cshift (fun e => dup (face_mgu e)) es s /\
         nf_of Gamma (ty_dsubst1 r B) b bn)
  | s1ind C' tb tl e =>
      exists C b l u, w = s1ind C b l u /\ A = ty_subst1 u C /\ has_ty [] Gamma w A /\
        nfty_of (TS1 :: Gamma) C C' /\ ne_of Gamma u e TS1 /\
        nf_of Gamma (ty_subst1 tbase C) b tb /\
        nf_of (dshift_ctx Gamma) (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) l tl
  | unglue a f' e =>
      exists c T f u es T' f0 B', f' = abort /\ w = unglue c f u /\
        ne_of Gamma u e (TGlue c T f A) /\ nfglue_of Gamma c T f A es T' f0 B' /\
        nbety Gamma (TGlue c T f A) (TGlue (disj es) T' f0 B') /\
        entails [c] a /\ entails [a] c
  | _ => False
  end.

Theorem ne_of_inv Gamma w x A :
  ne_of Gamma w x A ->
  exists w0 A0, ne_root Gamma w0 x A0 /\ tm_eq [] Gamma w0 w A0 /\ ty_eq [] Gamma A0 A.
Proof.
  intros H; induction H as [| | | | | | | | | | Gamma u u' e A0 A' H (w0 & A1 & Hr & E1 & E2) Euu EAA].
  11: { exists w0, A1; split; [exact Hr | split; [| exact (TE_trans _ _ _ _ _ E2 EAA)]].
       exact (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ Euu (TE_sym _ _ _ _ E2))). }
  all: match goal with
       | |- exists w0 A0, ne_root ?G w0 ?x A0 /\ tm_eq [] _ w0 ?w A0 /\ ty_eq [] _ A0 ?A =>
           assert (Hw : has_ty [] G w A)
             by (apply (ne_of_typed G _ x); econstructor; eassumption)
       end.
  all: eexists _, _; split;
    [| exact (conj (Typing.E_refl _ _ _ _ Hw) (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Hw)))]; cbn.
  - auto.
  - do 6 eexists; eauto 12.
  - do 4 eexists; eauto 12.
  - do 5 eexists; eauto 12.
  - do 8 eexists; eauto 12.
  - do 4 eexists; eauto 12.
  - left; exists es, a, t, b; tauto.
  - right; exists A, e, es, a, t, b; tauto.
  - do 4 eexists; eauto 12.
  - do 8 eexists; eauto 12.
Qed.

(** The premises of the rule of a normal form's head, at the type [A]. *)
Definition nf_root (Gamma : list ty) (A : ty) (w x : tm) : Prop :=
  match x with
  | ttrue => A = TBool /\ tm_eq [] Gamma w ttrue TBool
  | tfalse => A = TBool /\ tm_eq [] Gamma w tfalse TBool
  | lam t =>
      exists A1 B1 NA NB, A = TPi A1 B1 /\ has_ty [] Gamma w A /\ nfty_of Gamma A1 NA /\
        nfty_of (A1 :: Gamma) B1 NB /\ nbety Gamma (TPi A1 B1) (TPi NA NB) /\
        nf_of (A1 :: Gamma) B1 (app (tm_ren S w) (var 0)) t
  | pair t1 t2 =>
      exists A1 B1 NA NB, A = TSigma A1 B1 /\ has_ty [] Gamma w A /\ nfty_of Gamma A1 NA /\
        nfty_of (A1 :: Gamma) B1 NB /\ nbety Gamma (TSigma A1 B1) (TSigma NA NB) /\
        nf_of Gamma A1 (fst w) t1 /\ nf_of Gamma (ty_subst1 (fst w) B1) (snd w) t2
  | plam t =>
      exists A1 a0 a1 NA t0 t1, A = TPath A1 a0 a1 /\ has_ty [] Gamma w A /\
        nfty_of (dshift_ctx Gamma) A1 NA /\ nbety Gamma (TPath A1 a0 a1) (TPath NA t0 t1) /\
        nf_of (dshift_ctx Gamma) A1 (papp (tm_dshift w) (dvar 0)) t
  | glue a s b =>
      exists c T f B es T' f' B', A = TGlue c T f B /\ a = disj es /\ has_ty [] Gamma w A /\
        nfglue_of Gamma c T f B es T' f' B' /\
        nbety Gamma (TGlue c T f B) (TGlue (disj es) T' f' B') /\
        nfsys_of Gamma T w (fun c => c) face_mgu es s /\ nf_of Gamma B (unglue c f w) b
  | tbase => A = TS1 /\ tm_eq [] Gamma w tbase TS1
  | tloop r => exists i, r = dvar i /\ A = TS1 /\ tm_eq [] Gamma w (tloop (dvar i)) TS1
  | com TS1 r r' a s bn =>
      exists es a0 t b, a = disj es /\ w = com TS1 r r' a0 t b /\ A = TS1 /\
        has_ty [] Gamma w TS1 /\ entails [a0] (disj es) /\ entails [disj es] a0 /\
        nfsys_of (dshift_ctx Gamma) TS1 t cshift (fun e => dup (face_mgu e)) es s /\
        nf_of Gamma TS1 b bn
  | cU l j => A = TU l /\ tm_eq [] Gamma w (cU l j) (TU l)
  | cbool l => A = TU l /\ tm_eq [] Gamma w (cbool l) (TU l)
  | cs1 l => A = TU l /\ tm_eq [] Gamma w (cs1 l) (TU l)
  | cpi a' b' =>
      exists l a b, A = TU l /\ tm_eq [] Gamma w (cpi a b) (TU l) /\ nf_of Gamma (TU l) a a' /\
        nf_of (TEl a :: Gamma) (TU l) b b'
  | csigma a' b' =>
      exists l a b, A = TU l /\ tm_eq [] Gamma w (csigma a b) (TU l) /\
        nf_of Gamma (TU l) a a' /\ nf_of (TEl a :: Gamma) (TU l) b b'
  | cpath a' t0 t1 =>
      exists l a a0 a1, A = TU l /\ tm_eq [] Gamma w (cpath a a0 a1) (TU l) /\
        nf_of (dshift_ctx Gamma) (TU l) a a' /\ nf_of Gamma (TEl (tm_dsubst1 d0 a)) a0 t0 /\
        nf_of Gamma (TEl (tm_dsubst1 d1 a)) a1 t1
  | cglue a t' f' b' =>
      exists l c t f b es, A = TU l /\ a = disj es /\ tm_eq [] Gamma w (cglue c t f b) (TU l) /\
        ~ entails [] c /\ entails [c] (disj es) /\ entails [disj es] c /\
        nfsys_of Gamma (TU l) t (fun c => c) face_mgu es t' /\
        nfsys_of Gamma (equiv (TEl t) (TEl b)) f (fun c => c) face_mgu es f' /\
        nf_of Gamma (TU l) b b'
  | clift a' =>
      exists l a, A = TU (S l) /\ tm_eq [] Gamma w (clift a) (TU (S l)) /\
        nf_of Gamma (TU l) a a'
  | _ =>
      (A = TBool \/ A = TS1 \/ (exists l, A = TU l) \/ (exists c, A = TEl c)) /\
      ne_of Gamma w x A
  end.

(** A neutral normal form at a type its clause fixes. *)
Ltac nf_ne_case He e :=
  pose proof (ne_of_head _ _ _ _ He) as Hh; destruct e; cbn in Hh |- *; try contradiction;
  try (split; [eauto 6 | exact He]);
  match type of He with ne_of _ _ (com ?X _ _ _ _ _) _ => destruct X end;
  cbn in Hh |- *; try contradiction; (split; [eauto 6 | exact He]).

Theorem nf_of_inv Gamma A w x :
  nf_of Gamma A w x ->
  exists w0 A0, nf_root Gamma A0 w0 x /\ tm_eq [] Gamma w0 w A0 /\ ty_eq [] Gamma A0 A.
Proof.
  intros H; induction H as [Gamma u e He | | | | | | | Gamma u e He | | | | Gamma l u e He | | | | | | | | |
    Gamma c u e He | Gamma A A' u u' t H (w0 & A1 & Hr & E1 & E2) Euu EAA].
  22: { exists w0, A1; split; [exact Hr | split; [| exact (TE_trans _ _ _ _ _ E2 EAA)]].
       exact (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ Euu (TE_sym _ _ _ _ E2))). }
  all: match goal with
       | |- exists w0 A0, nf_root ?G A0 w0 ?x /\ tm_eq [] _ w0 ?w A0 /\ ty_eq [] _ A0 ?A =>
           assert (Hw : has_ty [] G w A)
             by (apply (nf_of_typed G _ _ x); econstructor; eassumption)
       end.
  all: eexists _, _; split;
    [| exact (conj (Typing.E_refl _ _ _ _ Hw) (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Hw)))].
  1: nf_ne_case He e.
  7: nf_ne_case He e.
  10: nf_ne_case He e.
  18: nf_ne_case He e.
  all: cbn; repeat match goal with |- exists _, _ => eexists end; eauto 20.
Qed.

(** The premises of the rule of a normal type's head. *)
Definition nfty_root (Gamma : list ty) (C X : ty) : Prop :=
  match X with
  | TBool => C = TBool /\ wf_ctx [] Gamma
  | TS1 => C = TS1 /\ wf_ctx [] Gamma
  | TU l => C = TU l /\ wf_ctx [] Gamma
  | TEl e => exists l c, C = TEl c /\ ne_of Gamma c e (TU l)
  | TPi A' B' => exists A B, C = TPi A B /\ nfty_of Gamma A A' /\ nfty_of (A :: Gamma) B B'
  | TSigma A' B' =>
      exists A B, C = TSigma A B /\ nfty_of Gamma A A' /\ nfty_of (A :: Gamma) B B'
  | TPath A' t0 t1 =>
      exists A a0 a1, C = TPath A a0 a1 /\ nfty_of (dshift_ctx Gamma) A A' /\
        nf_of Gamma (ty_dsubst1 d0 A) a0 t0 /\ nf_of Gamma (ty_dsubst1 d1 A) a1 t1
  | TGlue a T' f' B' =>
      exists c T f B es, C = TGlue c T f B /\ a = disj es /\ nfglue_of Gamma c T f B es T' f' B'
  end.

Theorem nfty_of_inv Gamma C X :
  nfty_of Gamma C X -> exists C0, nfty_root Gamma C0 X /\ ty_eq [] Gamma C0 C.
Proof.
  intros H; induction H as [| | | | | | | | Gamma C C2 C' H (C0 & Hr & E) E'].
  9: exists C0; exact (conj Hr (TE_trans _ _ _ _ _ E E')).
  all: match goal with
       | |- exists C0, nfty_root ?G C0 ?X /\ ty_eq [] _ C0 ?C =>
           assert (HC : wf_ty [] G C) by (apply (nfty_of_wf G _ X); econstructor; eassumption)
       end.
  all: eexists; split; [| exact (TE_refl _ _ _ HC)]; cbn; eauto 12.
Qed.

(** A neutral normal form at [nf_of], inverted. *)
Lemma nf_of_ne_inv Gamma A w x :
  nf_of Gamma A w x -> ne_head x ->
  exists w0 A0, ne_of Gamma w0 x A0 /\ tm_eq [] Gamma w0 w A0 /\ ty_eq [] Gamma A0 A.
Proof.
  intros H Hx; destruct (nf_of_inv _ _ _ _ H) as (w0 & A0 & Hr & E & EA).
  destruct x; cbn in Hx; try contradiction;
    try (destruct Hr as [HA Hr]; now exists w0, A0).
  destruct t; cbn in Hx; try contradiction; destruct Hr as [HA Hr]; now exists w0, A0.
Qed.
