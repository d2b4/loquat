(** The inversion of C5's neutral normal forms as a relation (NfOf.v)
    by the head of the normal form: a derivation gives a term
    judgmentally equal to the related one, at a type equal to the
    related one, with the premises of the rule of the head
    ([ne_root]); the conversions the relation is closed under collapse
    into the two equalities. A composition is a neutral at [bool],
    [nat], the empty type, a sum, an identity type and the decoding of
    a code. NfOfInv.v inverts normal forms and normal types. Part (n5a)
    of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following the neutral half of C4's NfOfInv.v
    (CartesianUniverses), with the cases of C5's new types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NfOf.
From Loquat.CartesianTarget Require Import Presupposition.
Import ListNotations.

(** * Inversion by the head of the normal form *)

(** The heads of neutral normal forms. *)
Definition ne_head (x : tm) : Prop :=
  match x with
  | var _ | app _ _ | fst _ | snd _ | papp _ _ | tif _ _ _ _ | com TBool _ _ _ _ _
  | com (TEl _) _ _ _ _ _ | com TNat _ _ _ _ _ | com TEmpty _ _ _ _ _
  | com (TSum _ _) _ _ _ _ _ | com (TId _ _ _) _ _ _ _ _ | unglue _ _ _ | s1ind _ _ _ _
  | natrec _ _ _ _ | emptyrec _ _ | sumrec _ _ _ _ | idJ _ _ _ _ => True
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
      match X with
      | TBool | TNat | TEmpty =>
          exists a0 t b, w = com X r r' a0 t b /\ A = X /\ has_ty [] Gamma w X /\
            entails [a0] a /\ entails [a] a0 /\
            nfsys_of (dshift_ctx Gamma) X t (CartesianInterval_Conj.Normal.nf (cshift a)) s /\
            nf_of Gamma X b bn
      | TEl e =>
          exists B a0 t b, w = com B r r' a0 t b /\ A = ty_dsubst1 r' B /\ has_ty [] Gamma w A /\
            nfty_of (dshift_ctx Gamma) B (TEl e) /\ entails [a0] a /\ entails [a] a0 /\
            nfsys_of (dshift_ctx Gamma) B t (CartesianInterval_Conj.Normal.nf (cshift a)) s /\
            nf_of Gamma (ty_dsubst1 r B) b bn
      | TSum NA NB =>
          exists A1 B1 a0 t b, w = com (TSum A1 B1) r r' a0 t b /\
            A = ty_dsubst1 r' (TSum A1 B1) /\ has_ty [] Gamma w A /\
            nfty_of (dshift_ctx Gamma) A1 NA /\ nfty_of (dshift_ctx Gamma) B1 NB /\
            entails [a0] a /\ entails [a] a0 /\
            nfsys_of (dshift_ctx Gamma) (TSum A1 B1) t
              (CartesianInterval_Conj.Normal.nf (cshift a)) s /\
            nf_of Gamma (ty_dsubst1 r (TSum A1 B1)) b bn
      | TId NA t0 t1 =>
          exists A1 a01 a11 a0 t b, w = com (TId A1 a01 a11) r r' a0 t b /\
            A = ty_dsubst1 r' (TId A1 a01 a11) /\ has_ty [] Gamma w A /\
            nfty_of (dshift_ctx Gamma) A1 NA /\
            nf_of (dshift_ctx Gamma) A1 a01 t0 /\ nf_of (dshift_ctx Gamma) A1 a11 t1 /\
            entails [a0] a /\ entails [a] a0 /\
            nfsys_of (dshift_ctx Gamma) (TId A1 a01 a11) t
              (CartesianInterval_Conj.Normal.nf (cshift a)) s /\
            nf_of Gamma (ty_dsubst1 r (TId A1 a01 a11)) b bn
      | _ => False
      end
  | s1ind C' tb tl e =>
      exists C b l u, w = s1ind C b l u /\ A = ty_subst1 u C /\ has_ty [] Gamma w A /\
        nfty_of (TS1 :: Gamma) C C' /\ ne_of Gamma u e TS1 /\
        nf_of Gamma (ty_subst1 tbase C) b tb /\
        nf_of (dshift_ctx Gamma) (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) l tl
  | unglue a f' e =>
      exists c T f u Cs T' f0 B', f' = abort /\ w = unglue c f u /\
        ne_of Gamma u e (TGlue c T f A) /\ nfglue_of Gamma c T f A Cs T' f0 B' /\
        nbety Gamma (TGlue c T f A) (TGlue (dnf Cs) T' f0 B') /\
        entails [c] a /\ entails [a] c
  | natrec C' tz ts e =>
      exists C z s u, w = natrec C z s u /\ A = ty_subst1 u C /\
        nfty_of (TNat :: Gamma) C C' /\ ne_of Gamma u e TNat /\
        nf_of Gamma (ty_subst1 tzero C) z tz /\ nf_of (C :: TNat :: Gamma) (natrec_step_ty C) s ts
  | emptyrec C' e =>
      exists C u, w = emptyrec C u /\ A = ty_subst1 u C /\
        nfty_of (TEmpty :: Gamma) C C' /\ ne_of Gamma u e TEmpty
  | sumrec C' tl tr e =>
      exists A1 B1 C l r u NA NB, w = sumrec C l r u /\ A = ty_subst1 u C /\
        ne_of Gamma u e (TSum A1 B1) /\ nfty_of Gamma A1 NA /\ nfty_of Gamma B1 NB /\
        nbety Gamma (TSum A1 B1) (TSum NA NB) /\ nfty_of (TSum A1 B1 :: Gamma) C C' /\
        nf_of (A1 :: Gamma) (sumrec_inl_ty C) l tl /\ nf_of (B1 :: Gamma) (sumrec_inr_ty C) r tr
  | idJ NA C' tc e =>
      exists A1 a0 a1 C c p t0 t1, w = idJ A1 C c p /\ A = ty_subst1 (pair a0 p) C /\
        has_ty [] Gamma w A /\ ne_of Gamma p e (TId A1 a0 a1) /\ nfty_of Gamma A1 NA /\
        nbety Gamma (TId A1 a0 a1) (TId NA t0 t1) /\
        nf_of Gamma A1 a0 t0 /\ nf_of Gamma A1 a1 t1 /\
        nfty_of (singleton A1 a1 :: Gamma) C C' /\
        nf_of Gamma (ty_subst1 (pair a1 (trefl a1)) C) c tc
  | _ => False
  end.

Theorem ne_of_inv Gamma w x A :
  ne_of Gamma w x A ->
  exists w0 A0, ne_root Gamma w0 x A0 /\ tm_eq [] Gamma w0 w A0 /\ ty_eq [] Gamma A0 A.
Proof.
  intros H; induction H as [| | | | | | | | | | | | | | | | | |
    Gamma u u' e A0 A' H (w0 & A1 & Hr & E1 & E2) Euu EAA].
  19: { exists w0, A1; split; [exact Hr | split; [| exact (TE_trans _ _ _ _ _ E2 EAA)]].
       exact (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ Euu (TE_sym _ _ _ _ E2))). }
  all: match goal with
       | |- exists w0 A0, ne_root ?G w0 ?x A0 /\ tm_eq [] _ w0 ?w A0 /\ ty_eq [] _ A0 ?A =>
           assert (Hw : has_ty [] G w A)
             by (apply (ne_of_typed G _ x); econstructor; eassumption)
       end.
  all: eexists _, _; split;
    [| exact (Logic.conj (Typing.E_refl _ _ _ _ Hw) (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Hw)))]; cbn.
  all: repeat match goal with |- exists _, _ => eexists end; eauto 20.
Qed.
