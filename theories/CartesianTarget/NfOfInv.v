(** The inversion of C5's normal forms and normal types as relations
    (NfOf.v) by the head of the normal form, after that of neutral
    normal forms (NfOfInvNe.v): a derivation gives a term judgmentally
    equal to the related one, at a type equal to the related one, with
    the premises of the rule of the head ([nf_root], [nfty_root]). A
    composition is a normal form at the circle; a neutral normal form
    is at a type that [ne_type] admits. Part (n5a) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NfOfInv.v (CartesianUniverses),
    with the cases of C5's new types. Departure: a neutral at [nf_of]
    is at a type that [ne_type] admits, where C4 lists the types in a
    disjunction.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NfOfInvNe.
From Loquat.CartesianTarget Require Import Presupposition.
Import ListNotations.

(** * Inversion by the head of the normal form *)

(** The types at which [nf_of] has a neutral clause. *)
Definition ne_type (A : ty) : Prop :=
  match A with
  | TBool | TS1 | TU _ | TEl _ | TNat | TEmpty | TSum _ _ | TId _ _ _ => True
  | _ => False
  end.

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
      exists c T f B Cs T' f' B', A = TGlue c T f B /\ a = dnf Cs /\ has_ty [] Gamma w A /\
        nfglue_of Gamma c T f B Cs T' f' B' /\
        nbety Gamma (TGlue c T f B) (TGlue (dnf Cs) T' f' B') /\
        nfsys_of Gamma T w Cs s /\ nf_of Gamma B (unglue c f w) b
  | tbase => A = TS1 /\ tm_eq [] Gamma w tbase TS1
  | tloop r => exists i, r = dvar i /\ A = TS1 /\ tm_eq [] Gamma w (tloop (dvar i)) TS1
  | com TS1 r r' a s bn =>
      exists a0 t b, w = com TS1 r r' a0 t b /\ A = TS1 /\
        has_ty [] Gamma w TS1 /\ entails [a0] a /\ entails [a] a0 /\
        nfsys_of (dshift_ctx Gamma) TS1 t (CartesianInterval_Conj.Normal.nf (cshift a)) s /\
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
      exists l c t f b Cs, A = TU l /\ a = dnf Cs /\ tm_eq [] Gamma w (cglue c t f b) (TU l) /\
        ~ entails [] c /\ entails [c] (dnf Cs) /\ entails [dnf Cs] c /\
        nfsys_of Gamma (TU l) t Cs t' /\
        nfsys_of Gamma (equiv (TEl t) (TEl b)) f Cs f' /\
        nf_of Gamma (TU l) b b'
  | clift a' =>
      exists l a, A = TU (S l) /\ tm_eq [] Gamma w (clift a) (TU (S l)) /\
        nf_of Gamma (TU l) a a'
  | cnat l => A = TU l /\ tm_eq [] Gamma w (cnat l) (TU l)
  | cempty l => A = TU l /\ tm_eq [] Gamma w (cempty l) (TU l)
  | cunit l => A = TU l /\ tm_eq [] Gamma w (cunit l) (TU l)
  | csum a' b' =>
      exists l a b, A = TU l /\ tm_eq [] Gamma w (csum a b) (TU l) /\
        nf_of Gamma (TU l) a a' /\ nf_of Gamma (TU l) b b'
  | cid a' t0 t1 =>
      exists l a a0 a1, A = TU l /\ tm_eq [] Gamma w (cid a a0 a1) (TU l) /\
        nf_of Gamma (TU l) a a' /\ nf_of Gamma (TEl a) a0 t0 /\ nf_of Gamma (TEl a) a1 t1
  | tzero => A = TNat /\ tm_eq [] Gamma w tzero TNat
  | tsucc t => exists v, A = TNat /\ tm_eq [] Gamma w (tsucc v) TNat /\ nf_of Gamma TNat v t
  | tstar => A = TUnit /\ has_ty [] Gamma w TUnit
  | tinl t =>
      exists A1 B1 v NA NB, A = TSum A1 B1 /\ tm_eq [] Gamma w (tinl v) A /\
        nfty_of Gamma A1 NA /\ nfty_of Gamma B1 NB /\ nbety Gamma (TSum A1 B1) (TSum NA NB) /\
        nf_of Gamma A1 v t
  | tinr t =>
      exists A1 B1 v NA NB, A = TSum A1 B1 /\ tm_eq [] Gamma w (tinr v) A /\
        nfty_of Gamma A1 NA /\ nfty_of Gamma B1 NB /\ nbety Gamma (TSum A1 B1) (TSum NA NB) /\
        nf_of Gamma B1 v t
  | idpair c t =>
      exists A1 a0 a1 p NA t0 t1, A = TId A1 a0 a1 /\ tm_eq [] Gamma w (idpair c p) A /\
        tm_eq [c] Gamma p (plam (tm_dshift a0)) (TPath (ty_dshift A1) a0 a1) /\ nfty_of Gamma A1 NA /\ nbety Gamma (TId A1 a0 a1) (TId NA t0 t1) /\
        nf_of Gamma A1 a0 t0 /\ nf_of Gamma A1 a1 t1 /\
        nf_of Gamma (TPath (ty_dshift A1) a0 a1) p t
  | _ => ne_type A /\ ne_of Gamma w x A
  end.

(** A neutral normal form at a type its clause fixes. *)
Ltac nf_ne_case He e :=
  pose proof (ne_of_head _ _ _ _ He) as Hh; destruct e; cbn in Hh |- *; try contradiction;
  try (split; [exact I | exact He]);
  match type of He with ne_of _ _ (com ?X _ _ _ _ _) _ => destruct X end;
  cbn in Hh |- *; try contradiction; (split; [exact I | exact He]).

Theorem nf_of_inv Gamma A w x :
  nf_of Gamma A w x ->
  exists w0 A0, nf_root Gamma A0 w0 x /\ tm_eq [] Gamma w0 w A0 /\ ty_eq [] Gamma A0 A.
Proof.
  intros H; induction H as [Gamma u e He | | | | | | | Gamma u e He | | | | Gamma l u e He | | | |
    | | | | | | | | | | Gamma c u e He | | | Gamma u e He | Gamma u e He | | | | Gamma A B u e He |
    | Gamma A a0 a1 u e He | Gamma A A' u u' t H (w0 & A1 & Hr & E1 & E2) Euu EAA].
  37: { exists w0, A1; split; [exact Hr | split; [| exact (TE_trans _ _ _ _ _ E2 EAA)]].
       exact (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ Euu (TE_sym _ _ _ _ E2))). }
  all: match goal with
       | |- exists w0 A0, nf_root ?G A0 w0 ?x /\ tm_eq [] _ w0 ?w A0 /\ ty_eq [] _ A0 ?A =>
           assert (Hw : has_ty [] G w A)
             by (apply (nf_of_typed G _ _ x); econstructor; eassumption)
       end.
  all: eexists _, _; split;
    [| exact (Logic.conj (Typing.E_refl _ _ _ _ Hw) (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Hw)))].
  all: try solve [nf_ne_case He e].
  all: cbn; repeat match goal with |- exists _, _ => eexists end; eauto 20.
Qed.

(** The premises of the rule of a normal type's head. *)
Definition nfty_root (Gamma : list ty) (C X : ty) : Prop :=
  match X with
  | TBool => C = TBool /\ wf_ctx [] Gamma
  | TS1 => C = TS1 /\ wf_ctx [] Gamma
  | TU l => C = TU l /\ wf_ctx [] Gamma
  | TNat => C = TNat /\ wf_ctx [] Gamma
  | TEmpty => C = TEmpty /\ wf_ctx [] Gamma
  | TUnit => C = TUnit /\ wf_ctx [] Gamma
  | TEl e => exists l c, C = TEl c /\ ne_of Gamma c e (TU l)
  | TPi A' B' => exists A B, C = TPi A B /\ nfty_of Gamma A A' /\ nfty_of (A :: Gamma) B B'
  | TSigma A' B' =>
      exists A B, C = TSigma A B /\ nfty_of Gamma A A' /\ nfty_of (A :: Gamma) B B'
  | TPath A' t0 t1 =>
      exists A a0 a1, C = TPath A a0 a1 /\ nfty_of (dshift_ctx Gamma) A A' /\
        nf_of Gamma (ty_dsubst1 d0 A) a0 t0 /\ nf_of Gamma (ty_dsubst1 d1 A) a1 t1
  | TGlue a T' f' B' =>
      exists c T f B Cs, C = TGlue c T f B /\ a = dnf Cs /\ nfglue_of Gamma c T f B Cs T' f' B'
  | TSum A' B' => exists A B, C = TSum A B /\ nfty_of Gamma A A' /\ nfty_of Gamma B B'
  | TId A' t0 t1 =>
      exists A a0 a1, C = TId A a0 a1 /\ nfty_of Gamma A A' /\
        nf_of Gamma A a0 t0 /\ nf_of Gamma A a1 t1
  end.

Theorem nfty_of_inv Gamma C X :
  nfty_of Gamma C X -> exists C0, nfty_root Gamma C0 X /\ ty_eq [] Gamma C0 C.
Proof.
  intros H; induction H as [| | | | | | | | | | | | | Gamma C C2 C' H (C0 & Hr & E) E'].
  14: exists C0; exact (Logic.conj Hr (TE_trans _ _ _ _ _ E E')).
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
