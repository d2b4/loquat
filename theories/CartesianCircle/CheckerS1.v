(** The cases of C3's type checker for the circle: its formation,
    [base] and [loop] inferred at the circle, and [s1ind] inferred
    from the decisions about its parts, its loop branch checked under a
    fresh dimension and its endpoints decided equal to the branch at
    [base] by Decision.v. CheckerCases.v, CheckerTypes.v,
    CheckerRules.v, CheckerIntro.v and CheckerGlue.v hold the other
    cases. Part (d8b) of C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's [CheckerCases.v]
    (CartesianGlue), whose [infer_if] [infer_s1ind] follows, for the
    rules of the circle in [Typing.v], which follow Sterling and
    Angiuli, Normalization for cubical type theory, arXiv 2101.11479v2,
    Fig. 11, p. 21.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.CheckerCases,
    CartesianCircle.CircleTyping, CartesianCircle.DimStability,
    CartesianCircle.Plain, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export CheckerCases.
From Loquat.CartesianCircle Require Import CircleTyping DimStability Plain.
Import ListNotations.

(** * Formation, [base] and [loop] *)

Definition form_s1 phi : forms phi TS1 := fun Gamma HG _ => left (W_s1 _ _ HG).

Lemma principal_s1 phi Gamma t :
  wf_ctx phi Gamma -> t = tbase \/ (exists r, t = tloop r) -> principal phi Gamma t TS1.
Proof.
  intros HG [-> | [r ->]]; (split; [now constructor |]);
    intros X (Y & [_ ->] & E)%has_ty_inv; exact E.
Qed.

Definition infer_point phi Gamma t :
  wf_ctx phi Gamma -> t = tbase \/ (exists r, t = tloop r) -> inferred phi Gamma t.
Proof.
  intros HG Ht; left; exists TS1; split; [exact (principal_s1 _ _ _ HG Ht) | exact I].
Defined. (* computes: a decider, run by reduction *)

(** * [s1ind] *)

(** The motive at [loop], under the fresh dimension of the loop
    branch. *)
Lemma wf_motive_loop phi Gamma C :
  wf_ctx phi Gamma -> wf_ty phi (TS1 :: Gamma) C ->
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_subst1 (tloop (dvar 0)) (ty_dshift C)).
Proof.
  intros HG HC; pose proof (wf_ctx_dshift _ _ HG) as HG'.
  exact (wf_ty_subst1 _ _ _ _ _ HG' (proj1 (proj2 judg_dsubst) _ _ _ HC dshift)
    (T_loop _ _ _ HG')).
Qed.

(** The loop branch at an endpoint, typed at the motive at [base]. *)
Lemma has_ty_loop_end phi Gamma C l e :
  wf_ctx phi Gamma -> wf_ty phi (TS1 :: Gamma) C ->
  entails phi (cor (ceq e d0) (ceq e d1)) ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  has_ty phi Gamma (tm_dsubst1 e l) (ty_subst1 tbase C).
Proof.
  intros HG HC He Hl.
  exact (proj1 (tm_eq_has_ty _ _ _ _ _ (tm_eq_loop_end _ _ _ _ _ _ HG HC He (E_refl _ _ _ _ Hl)))).
Qed.

Definition infer_s1ind phi C b l x :
  plain_ty C -> plain_tm b -> plain_tm l -> plain_tm x ->
  forms phi C -> checks phi b -> checks (cshift_ctx phi) l -> checks phi x ->
  infers phi (s1ind C b l x).
Proof.
  intros PC Pb Pl Px fC cb cl cx Gamma HG PG.
  destruct (fC _ (C_cons _ _ _ HG (W_s1 _ _ HG)) (plain_ctx_cons TS1 _ I PG)) as [HC | N];
    [| right; intros X H; apply s1ind_inv in H; tauto].
  pose proof (plain_ty_subst1 tbase C I PC) as PCb.
  pose proof (wf_ty_subst1 _ _ _ _ _ HG HC (T_base _ _ HG)) as HCb.
  destruct (cb _ _ HG PG HCb PCb) as [Hb | N];
    [| right; intros X H; apply s1ind_inv in H; tauto].
  destruct (cl _ _ (wf_ctx_dshift _ _ HG) (plain_ctx_dshift _ PG) (wf_motive_loop _ _ _ HG HC)
    (plain_ty_subst1 (tloop (dvar 0)) _ I (plain_ty_dsubst _ _ PC))) as [Hl | N];
    [| right; intros X H; apply s1ind_inv in H; tauto].
  pose proof (fun e (He : entails phi (cor (ceq e d0) (ceq e d1))) =>
    has_ty_loop_end _ _ _ _ e HG HC He Hl) as Hend.
  destruct (tm_eq_dec_cof phi Gamma (tm_dsubst1 d0 l) b _ PG PCb (plain_tm_dsubst _ _ Pl) Pb HCb
    (Hend d0 (Entailment.E_or_l _ _ _ (Entailment.E_refl _ _))) Hb) as [H0 | N];
    [| right; intros X H; apply s1ind_inv in H; tauto].
  destruct (tm_eq_dec_cof phi Gamma (tm_dsubst1 d1 l) b _ PG PCb (plain_tm_dsubst _ _ Pl) Pb HCb
    (Hend d1 (Entailment.E_or_r _ _ _ (Entailment.E_refl _ _))) Hb) as [H1 | N];
    [| right; intros X H; apply s1ind_inv in H; tauto].
  destruct (cx _ TS1 HG PG (W_s1 _ _ HG) I) as [Hx | N];
    [| right; intros X H; apply s1ind_inv in H; tauto].
  left; exists (ty_subst1 x C); split;
    [split; [now apply T_s1ind |] | exact (plain_ty_subst1 _ _ Px PC)].
  intros X (Y & (_ & _ & _ & _ & _ & _ & ->) & E)%has_ty_inv; exact E.
Defined. (* computes: a decider, run by reduction *)
