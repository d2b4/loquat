(** Inversion and conversion lemmas for the judgments of C2-Plain: the
    context of a judgment is well formed; the premises of [if], of
    systems and of [glue] from a typing of each; a binder's type and a
    Glue type's cofibration replaced by equal ones; and an equation of
    types under a binder instantiated. Part (q2) of the experiment
    "Soundness of (a′) on C2-Plain"
    (docs/experiments/plainness-soundness.md), toward Presupposition.v.

    Source: Written here, following C2's EquivTyping.v, CtxConv.v,
    TypingInversion.v and GlueTyping.v (CartesianGlue) for the rules
    the fragment keeps, after the rules of Glue types of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.11 (pp. 447–449).

    System: CartesianGlue_Plain. Layer: syntactic metatheory.
    Dependencies: CartesianGlue_Plain.Functionality, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue_Plain Require Export Functionality.
Import ListNotations.

(** * Contexts *)

Lemma judg_wf_ctx :
  (forall phi Gamma, wf_ctx phi Gamma -> wf_ctx phi Gamma) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> wf_ctx phi Gamma) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> wf_ctx phi Gamma) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> wf_ctx phi Gamma) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> wf_ctx phi Gamma).
Proof. apply judg_mut; intros; auto using C_nil, C_cons. Qed.

Corollary wf_ty_wf_ctx phi Gamma A : wf_ty phi Gamma A -> wf_ctx phi Gamma.
Proof. apply judg_wf_ctx. Qed.

Corollary has_ty_wf_ctx phi Gamma t A : has_ty phi Gamma t A -> wf_ctx phi Gamma.
Proof. apply judg_wf_ctx. Qed.

Lemma wf_ty_weaken phi Gamma A B :
  wf_ctx phi (B :: Gamma) -> wf_ty phi Gamma A -> wf_ty phi (B :: Gamma) (ty_ren S A).
Proof. intros HB HA; exact (proj1 (proj2 judg_ren) _ _ _ HA _ _ (ren_ok_shift _ _) HB). Qed.

Lemma ty_eq_weaken phi Gamma A A' B :
  wf_ctx phi (B :: Gamma) -> ty_eq phi Gamma A A' ->
  ty_eq phi (B :: Gamma) (ty_ren S A) (ty_ren S A').
Proof.
  intros HB HA; exact (proj1 (proj2 (proj2 (proj2 judg_ren))) _ _ _ _ HA _ _ (ren_ok_shift _ _) HB).
Qed.

Lemma in_ctx_wf phi Gamma n A : wf_ctx phi Gamma -> in_ctx Gamma n A -> wf_ty phi Gamma A.
Proof.
  intros HG Hn; induction Hn as [Gamma A | Gamma A B n Hn IH];
    inversion HG; subst; apply wf_ty_weaken; auto.
Qed.

(** A type weakened past a binder, at a term for that binder. *)
Lemma ty_subst1_shift u B : ty_subst1 u (ty_ren S B) = B.
Proof.
  unfold ty_subst1; rewrite ty_subst_ren, (ty_subst_ext _ _ var), ty_subst_id;
    reflexivity.
Qed.

(** * Inversion of typing *)

(** The parts of a Glue type, from its formation. *)
Lemma wf_glue_inv phi Gamma a T f g B :
  wf_ty phi Gamma (TGlue a T (qeqv f g) B) ->
  wf_ty phi Gamma B /\ wf_ty (a :: phi) Gamma T /\
  has_ty (a :: phi) (T :: Gamma) f (ty_ren S B) /\
  has_ty (a :: phi) (B :: Gamma) g (ty_ren S T).
Proof. intros H; inversion H; subst; now repeat split. Qed.

Lemma var_inv phi Gamma n X :
  has_ty phi Gamma (var n) X -> exists A, in_ctx Gamma n A /\ ty_eq phi Gamma A X.
Proof.
  intros H; remember (var n) as w eqn:E; induction H; inversion E; subst.
  - exists A; split; [assumption | exact (TE_refl _ _ _ (in_ctx_wf _ _ _ _ H H0))].
  - destruct (IHhas_ty eq_refl) as (A0 & Hn & EA); exists A0.
    exact (conj Hn (TE_trans _ _ _ _ _ EA H0)).
Qed.

Lemma if_inv phi Gamma C u v1 v2 X :
  has_ty phi Gamma (tif C u v1 v2) X ->
  wf_ty phi (TBool :: Gamma) C /\ has_ty phi Gamma u TBool /\
  has_ty phi Gamma v1 (ty_subst1 ttrue C) /\ has_ty phi Gamma v2 (ty_subst1 tfalse C).
Proof.
  intros H; remember (tif C u v1 v2) as w eqn:E; induction H; inversion E; subst; auto.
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

Lemma glue_inv phi Gamma a t u X :
  has_ty phi Gamma (glue a t u) X -> exists T f g B,
    wf_ty phi Gamma (TGlue a T (qeqv f g) B) /\ has_ty (a :: phi) Gamma t T /\
    ty_eq phi Gamma (TGlue a T (qeqv f g) B) X.
Proof.
  intros H; remember (glue a t u) as w eqn:E; induction H; inversion E; subst.
  - exists T, f, g, B; repeat split; [assumption | assumption | now apply TE_refl].
  - destruct (IHhas_ty eq_refl) as (T & f & g & B' & Hw & Ht & HE).
    exists T, f, g, B'; repeat split; [exact Hw | exact Ht | exact (TE_trans _ _ _ _ _ HE H0)].
Qed.

(** * Conversion of a Glue type's cofibration *)

Lemma glue_cof_conv phi Gamma a a' T f g B :
  wf_ty phi Gamma (TGlue a T (qeqv f g) B) -> entails (a :: phi) a' -> entails (a' :: phi) a ->
  wf_ty phi Gamma (TGlue a' T (qeqv f g) B) /\
  ty_eq phi Gamma (TGlue a' T (qeqv f g) B) (TGlue a T (qeqv f g) B).
Proof.
  intros Hw Ha Ha'; inversion Hw as [| ? ? ? ? ? ? ? HB HT Hf Hg]; subst.
  assert (Hle : cof_le (a' :: phi) (a :: phi)) by exact (cof_le_swap _ _ _ Ha').
  assert (Hw' : wf_ty phi Gamma (TGlue a' T (qeqv f g) B)).
  { apply W_glue; [exact HB | exact (proj1 (proj2 judg_cof_le) _ _ _ HT _ Hle)
      | exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hf _ Hle)
      | exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hg _ Hle)]. }
  split; [exact Hw' |]; apply TE_glue; [exact Hw' | exact Ha' | exact Ha | | | |
    now apply TE_refl].
  - apply TE_refl; exact (proj1 (proj2 judg_cof_le) _ _ _ HT _ Hle).
  - apply E_refl; exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hf _ Hle).
  - apply E_refl; exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hg _ Hle).
Qed.

(** * Conversion of a binder *)

Lemma subst_ok_conv phi Gamma A A' :
  wf_ctx phi Gamma -> wf_ty phi Gamma A' -> ty_eq phi Gamma A' A ->
  subst_ok phi var (A :: Gamma) (A' :: Gamma).
Proof.
  intros HG HA' HE n B Hn; pose proof (C_cons _ _ _ HG HA') as HG'.
  rewrite ty_subst_id; inversion Hn as [? ? | ? ? B' m Hm]; subst.
  - apply T_conv with (ty_ren S A'); [apply T_var; [exact HG' | constructor] |].
    exact (ty_eq_weaken _ _ _ _ _ HG' HE).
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

Corollary tm_eq_binder t u B :
  tm_eq phi (A :: Gamma) t u B -> tm_eq phi (A' :: Gamma) t u B.
Proof.
  intros H; pose proof (proj2 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ _ H _ _
    (subst_ok_conv _ _ _ _ HG HA' HE) (C_cons _ _ _ HG HA')) as H'.
  now rewrite !tm_subst_id, ty_subst_id in H'.
Qed.

End Binder.

(** * An equation of types under a binder, instantiated *)

Lemma ty_eq_subst1 phi Gamma C C' u B :
  wf_ctx phi Gamma -> ty_eq phi (B :: Gamma) C C' -> has_ty phi Gamma u B ->
  ty_eq phi Gamma (ty_subst1 u C) (ty_subst1 u C').
Proof.
  intros HG HC Hu.
  exact (proj1 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ HC _ _
    (subst_ok_one _ _ _ _ HG Hu) HG).
Qed.
