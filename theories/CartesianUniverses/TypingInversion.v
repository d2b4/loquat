(** Three syntactic tools for the presupposition of C4's judgments:
    instances of a type or a term at two dimension terms that the
    cofibrations make equal are equal, and of a term also under a
    cofibration of its line; the typing of [if], [com] and
    [split] gives the typing of their parts, through any conversion of
    the type; and a judgment under a binder holds under a binder of an
    equal type.

    Source: Written here, following C3's TypingInversion.v
    (CartesianCircle), and through it C2's (CartesianGlue) and C1c's
    (CartesianPiSigma), whose statements and proofs hold unchanged over
    C4's judgments, for the rules of Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §§2.1–2.11 and 2.13 (pp. 435–451). The first is
    the equality reflection for dimensions of §2.5 (pp. 440–441),
    reached through DimConv.v: at a fresh dimension [x], under [x = r],
    [x] is both [r] and [r'], and substituting [r] for [x] gives the
    equality.

    The last substitutes each variable for itself, the one under the
    binder typed by conversion, as CtxConv.v does.

    System: CartesianUniverses. Layer: syntactic metatheory.
    Dependencies: CartesianUniverses.DimConv, CartesianUniverses.KanTyping,
    CartesianInterval.Unify, CartesianInterval.NormalEquiv, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify NormalEquiv.
From Loquat.CartesianUniverses Require Export DimConv KanTyping.
Import ListNotations.

(** * Equal dimensions *)

Section Fresh.

Variables (phi : list cof) (Gamma : list ty) (r r' : dim).
Hypothesis Hr : entails phi (ceq r r').

(** Under [x = r] at a fresh [x]. *)
Let psi := ceq (dvar 0) (dshift_dim r) :: cshift_ctx phi.

Lemma fresh_unifier s :
  entails psi (ceq (dvar 0) (dshift_dim s)) ->
  entails_unifier psi (dscons (dshift_dim s) dshift).
Proof. intros H [|k]; [exact H | apply Entailment.E_refl]. Qed.

Lemma fresh_r : entails psi (ceq (dvar 0) (dshift_dim r)).
Proof. apply Entailment.E_hyp; now left. Qed.

Lemma fresh_r' : entails psi (ceq (dvar 0) (dshift_dim r')).
Proof.
  apply (dim_conv_trans _ _ (dshift_dim r)); [exact fresh_r |].
  apply (entails_weaken (cshift_ctx phi)); [exact (entails_shift _ _ Hr) |].
  intros c Hc; now right.
Qed.

Lemma ty_dsubst_fresh s A :
  ty_dsubst (dscons (dshift_dim s) dshift) A = ty_dsubst dshift (ty_dsubst1 s A).
Proof.
  unfold ty_dsubst1; rewrite ty_dsubst_comp; apply ty_dsubst_ext; intros [|n]; reflexivity.
Qed.

Lemma tm_dsubst_fresh s t :
  tm_dsubst (dscons (dshift_dim s) dshift) t = tm_dsubst dshift (tm_dsubst1 s t).
Proof.
  unfold tm_dsubst1; rewrite tm_dsubst_comp; apply tm_dsubst_ext; intros [|n]; reflexivity.
Qed.

(** Substituting [r] for [x] takes [x = r] to [r = r], which holds. *)
Lemma psi_at_r : cof_le phi (map (csubst (dscons r dvar)) psi).
Proof.
  intros c [<- | Hc]; [cbn; rewrite dsubst_shift_dim; apply Entailment.E_refl |].
  rewrite cshift_ctx_dsubst1 in Hc; now apply Entailment.E_hyp.
Qed.

Theorem ty_eq_dim A :
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  ty_eq phi Gamma (ty_dsubst1 r A) (ty_dsubst1 r' A).
Proof.
  intros HA; pose proof (proj1 (proj2 judg_cof_le) _ _ _ HA psi (cof_le_tl _ _)) as HA'.
  pose proof (ty_eq_dsubst_conv _ _ _ _ HA' (fresh_unifier _ fresh_r)) as E1.
  pose proof (ty_eq_dsubst_conv _ _ _ _ HA' (fresh_unifier _ fresh_r')) as E2.
  rewrite ty_dsubst_fresh in E1, E2.
  pose proof (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _
    (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ E1) E2) (dscons r dvar)) as E.
  rewrite dshift_ctx_dsubst1, !ty_dsubst_dscons_dshift, !ty_dsubst_id in E.
  exact (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ E _ psi_at_r).
Qed.

End Fresh.

(** [tm_eq_dim] for a term of a line typed under a cofibration [α] of
    the line: under [α⟨r/z⟩] and [r = r'], its instances at [r] and
    [r'] are equal. Under [x = r] at a fresh [x], [α⟨r/z⟩] weakened is
    [α] at [x]. *)
Lemma tm_eq_dim_cof phi Gamma r r' a t A :
  entails phi (ceq r r') ->
  has_ty (a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  tm_eq (csubst1 r a :: phi) Gamma (tm_dsubst1 r t) (tm_dsubst1 r' t) (ty_dsubst1 r A).
Proof.
  intros Hr Ht; set (phi0 := csubst1 r a :: phi).
  assert (Hr0 : entails phi0 (ceq r r')) by (eapply entails_le; [exact Hr | apply cof_le_tl]).
  set (psi := ceq (dvar 0) (dshift_dim r) :: cshift_ctx phi0).
  assert (Ha : entails psi a).
  { rewrite <- (csubst1_var0_up_shift a).
    apply (Entailment.E_transport _ _ (dshift_dim r));
      [apply Entailment.dim_conv_sym, Entailment.E_hyp; now left |].
    apply Entailment.E_hyp; right; left; unfold cshift; now rewrite csubst_csubst1. }
  assert (Ht' : has_ty psi (dshift_ctx Gamma) t A).
  { apply (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht).
    intros x [<- | Hx]; [exact Ha | apply Entailment.E_hyp; right; right; exact Hx]. }
  pose proof (tm_eq_dsubst_conv _ _ _ _ _ Ht' (fresh_unifier _ _ _ (fresh_r phi0 r))) as E1.
  pose proof (tm_eq_dsubst_conv _ _ _ _ _ Ht' (fresh_unifier _ _ _ (fresh_r' _ _ _ Hr0))) as E2.
  rewrite tm_dsubst_fresh in E1, E2.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _
    (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ E1) E2) (dscons r dvar)) as E.
  rewrite dshift_ctx_dsubst1, !tm_dsubst_dscons_dshift, !tm_dsubst_id in E.
  exact (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ E _ (psi_at_r _ _)).
Qed.

(** At the cofibration that always holds. *)
Theorem tm_eq_dim phi Gamma r r' (Hr : entails phi (ceq r r')) t A :
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
  tm_eq phi Gamma (tm_dsubst1 r t) (tm_dsubst1 r' t) (ty_dsubst1 r A).
Proof.
  intros Ht; pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht (ctop :: cshift_ctx phi)
    (cof_le_tl _ _)) as Ht'.
  apply (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ (tm_eq_dim_cof _ _ _ _ _ _ _ Hr Ht')).
  intros c [<- | Hc]; [apply Entailment.E_refl | now apply Entailment.E_hyp].
Qed.

(** * Inversion of typing *)

Lemma if_inv phi Gamma C u v1 v2 X :
  has_ty phi Gamma (tif C u v1 v2) X ->
  wf_ty phi (TBool :: Gamma) C /\ has_ty phi Gamma u TBool /\
  has_ty phi Gamma v1 (ty_subst1 ttrue C) /\ has_ty phi Gamma v2 (ty_subst1 tfalse C).
Proof.
  intros H; remember (tif C u v1 v2) as w eqn:E; induction H; inversion E; subst; auto.
Qed.

Lemma com_inv phi Gamma A r r' a t b X :
  has_ty phi Gamma (com A r r' a t b) X -> kan_ok phi Gamma A r r' a t b.
Proof.
  intros H; remember (com A r r' a t b) as w eqn:E; induction H; inversion E; subst; auto.
  repeat split; assumption.
Qed.

Lemma split_inv phi Gamma a t b u X :
  has_ty phi Gamma (tsplit a t b u) X ->
  entails phi (cor a b) /\ has_ty (a :: phi) Gamma t X /\ has_ty (b :: phi) Gamma u X /\
  tm_eq (b :: a :: phi) Gamma t u X.
Proof.
  intros H; remember (tsplit a t b u) as w eqn:E; induction H; inversion E; subst;
    [now repeat split |].
  destruct (IHhas_ty eq_refl) as (Hab & Ht & Hu & Htu).
  assert (Hle : forall psi, incl phi psi -> ty_eq psi Gamma A B)
    by (intros psi Hi; exact (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ H0 _
                                  (cof_le_incl _ _ Hi))).
  repeat split; [exact Hab | | | ].
  - apply T_conv with A; [exact Ht | apply Hle; intros c Hc; now right].
  - apply T_conv with A; [exact Hu | apply Hle; intros c Hc; now right].
  - apply E_conv with A; [exact Htu | apply Hle; intros c Hc; now right; right].
Qed.

(** * Conversion of a binder *)

Lemma subst_ok_conv phi Gamma A A' :
  wf_ctx phi Gamma -> wf_ty phi Gamma A' -> ty_eq phi Gamma A' A ->
  subst_ok phi var (A :: Gamma) (A' :: Gamma).
Proof.
  intros HG HA' HE n B Hn; pose proof (C_cons _ _ _ HG HA') as HG'.
  rewrite ty_subst_id; inversion Hn as [? ? | ? ? B' m Hm]; subst.
  - apply T_conv with (ty_ren S A'); [apply T_var; [exact HG' | constructor] |].
    exact (ty_eq_ren _ _ _ _ _ _ (ren_ok_shift _ _) HG' HE).
  - apply T_var; [exact HG' | now constructor].
Qed.

Section Binder.

Variables (phi : list cof) (Gamma : list ty) (A A' : ty).
Hypotheses (HG : wf_ctx phi Gamma) (HA' : wf_ty phi Gamma A') (HE : ty_eq phi Gamma A' A).

Corollary wf_ty_binder B : wf_ty phi (A :: Gamma) B -> wf_ty phi (A' :: Gamma) B.
Proof.
  intros H; pose proof (proj1 (proj2 judg_subst) _ _ _ H _ _
    (subst_ok_conv _ _ _ _ HG HA' HE) (C_cons _ _ _ HG HA')) as H'.
  now rewrite ty_subst_id in H'.
Qed.

Corollary has_ty_binder t B : has_ty phi (A :: Gamma) t B -> has_ty phi (A' :: Gamma) t B.
Proof.
  intros H; pose proof (proj1 (proj2 (proj2 judg_subst)) _ _ _ _ H _ _
    (subst_ok_conv _ _ _ _ HG HA' HE) (C_cons _ _ _ HG HA')) as H'.
  now rewrite tm_subst_id, ty_subst_id in H'.
Qed.

End Binder.
