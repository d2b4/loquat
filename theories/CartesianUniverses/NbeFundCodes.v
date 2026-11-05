(** The cases of C4's fundamental lemma at the codes of types (C4's Norm,
    part (n3d8h7), docs/plans/c4-norm.md): the motive of each code's
    typing and equality (NbeFundMotive.v) from the motives of the
    premises; NbeFundLift.v has the equations of a lift. A code's relation at its universe
    takes its Kan clause from NbeKanCon.v, NbeKanCodePi.v,
    NbeKanCodePath.v, NbeKanCodeGlue.v and NbeKanCodeLift.v; the rules
    are NbeSemCodes.v's, NbeSemCodesPi.v's, NbeSemCodesPath.v's,
    NbeSemCodesGlue.v's and NbeSemClift.v's. A code's typing keeps its parts in its motive
    ([ccode_coh]).

    Source: Written here, for the universes of C4; C3 (CartesianCircle)
    has none. The rules are those of Typing.v, read in the completeness
    model (NbeSemJudg.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeFundMotive, CartesianUniverses.NbeKanLineEl,
    CartesianUniverses.NbeKanCon,
    CartesianUniverses.NbeKanCodePi, CartesianUniverses.NbeKanCodePath,
    CartesianUniverses.NbeKanCodeGlue, CartesianUniverses.NbeKanCodeLift,
    CartesianUniverses.NbeSemEl, CartesianUniverses.NbeSemCodes,
    CartesianUniverses.NbeSemCodesPi, CartesianUniverses.NbeSemCodesPath,
    CartesianUniverses.NbeSemCodesGlue, CartesianUniverses.NbeSemClift,
    CartesianUniverses.NbeCsemSubst, CartesianUniverses.NbeValidSubst,
    CartesianUniverses.DimStability, CartesianUniverses.SyntaxLaws,
    CartesianUniverses.ContextLaws, CartesianInterval.Entailment,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Stability Entailment.
From Loquat.CartesianUniverses Require Export NbeFundMotive.
From Loquat.CartesianUniverses Require Import NbeKanLineEl NbeKanCon NbeKanCodePi NbeKanCodePath NbeKanCodeGlue
  NbeKanCodeLift NbeSemEl NbeSemCodes NbeSemCodesPi NbeSemCodesPath NbeSemCodesGlue NbeSemClift
  NbeCsemSubst NbeValidSubst DimStability SyntaxLaws ContextLaws.
Import ListNotations.

(** * Decodings *)

Lemma cv_has_cuniv phi Gamma t j : cv_has phi Gamma t (TU j) -> cuniv_tm phi Gamma t.
Proof. intros H; exists j; exact H. Qed.

Lemma cv_ty_el_has phi Gamma t j : cv_has phi Gamma t (TU j) -> cv_ty phi Gamma (TEl t).
Proof.
  intros H; apply cv_ty_el; [| exact (cv_has_cuniv _ _ _ _ H)].
  intros zeta; exact (csem_el _ _ _ _ _ (H zeta)).
Qed.

(** The equality of a decoding with a valid type it equals semantically. *)
Lemma cv_tyeq_el_l phi Gamma t j A : cv_has phi Gamma t (TU j) -> csv phi Gamma (TEl t) A ->
  cv_ty phi Gamma A -> cv_tyeq phi Gamma (TEl t) A.
Proof.
  intros Ht HS KA; split; [exact HS |]; split; [| exact (conj (cv_ty_el_has _ _ _ _ Ht) KA)].
  intros zeta l; exact (ckan_line_el _ _ _ j _ _ (Ht zeta)).
Qed.

Lemma cv_tyeq_el phi Gamma l a a' : cv_eq phi Gamma a a' (TU l) -> cv_tyeq phi Gamma (TEl a) (TEl a').
Proof.
  intros H; apply (cv_tyeq_el_l _ _ _ l); [exact (cv_eq_l _ _ _ _ _ H) | |].
  - intros zeta; exact (csem_el _ _ _ _ _ (H zeta)).
  - exact (cv_ty_el_has _ _ _ _ (cv_eq_l _ _ _ _ _ (cv_eq_sym _ _ _ _ _ H))).
Qed.

(** Context conversion of a term's equality. *)
Lemma csem_tm_ctx_conv phi Gamma A A' t u B : csem_ty_eq phi Gamma A A' ->
  csem_tm_eq phi (A :: Gamma) t u B -> csem_tm_eq phi (A' :: Gamma) t u B.
Proof.
  intros HA H; pose proof (csem_tm_subst _ _ _ _ _ _ _ (csem_subst_conv _ _ _ _ HA) H) as K.
  rewrite !tm_subst_id, ty_subst_id in K; exact K.
Qed.

Lemma cv_eq_ctx_conv phi Gamma A A' t u B : csv phi Gamma A A' ->
  cv_eq phi (A :: Gamma) t u B -> cv_eq phi (A' :: Gamma) t u B.
Proof. intros HA H zeta; exact (csem_tm_ctx_conv _ _ _ _ _ _ _ (HA zeta) (H zeta)). Qed.

(** * Typings of codes *)

(** A typing of a term that is no split, composition or eliminator of
    the circle, with the premises of a code. *)
Lemma cv_typing_code phi Gamma t l : cv_has phi Gamma t (TU l) -> cv_ty phi Gamma (TU l) ->
  (forall a t1 b u, t <> tsplit a t1 b u) -> (forall B r r' a t1 b, t <> com B r r' a t1 b) ->
  (forall C b k x, t <> s1ind C b k x) -> ccode_coh phi Gamma t -> cv_typing phi Gamma t (TU l).
Proof.
  intros H KU Hs Hc Hi Hd; split; [exact H | split; [| split; [| split; [| split; [exact Hd | exact KU]]]]].
  - intros a t1 b u E; destruct (Hs _ _ _ _ E).
  - intros B r r' a t1 b E; destruct (Hc _ _ _ _ _ _ E).
  - intros C b k x E; destruct (Hi _ _ _ _ E).
Qed.

Ltac ccode_typing := apply cv_typing_code; [| | intros * E; discriminate E ..| ].
Ltac ccode_none := split; [intros * [E | E]; discriminate E | split; intros * E; discriminate E].

Lemma cv_ty_univ_of phi Gamma l : cvctx phi Gamma -> cv_ty phi Gamma (TU l).
Proof. intros HG; exact (cv_ty_univ _ _ _ (cvctx_csem _ _ HG)). Qed.

Lemma cv_has_ctx phi Gamma t l : cv_has phi Gamma t (TU l) -> cv_ty phi Gamma (TU l).
Proof.
  intros H; apply cv_ty_univ; intros zeta; exact (proj1 (proj1 (H zeta))).
Qed.

Lemma cfund_cU phi Gamma l j : cvctx phi Gamma -> j < l -> cv_typing phi Gamma (cU l j) (TU l).
Proof.
  intros HG Hj; ccode_typing; [| exact (cv_ty_univ_of _ _ _ HG) | ccode_none ].
  intros zeta; exact (csem_cU _ _ _ _ (cvctx_csem _ _ HG zeta) Hj (csem_kan_cU _ _ _ _)).
Qed.

Lemma cfund_cbool phi Gamma l : cvctx phi Gamma -> cv_typing phi Gamma (cbool l) (TU l).
Proof.
  intros HG; ccode_typing; [| exact (cv_ty_univ_of _ _ _ HG) | ccode_none ].
  intros zeta; exact (csem_cbool _ _ _ (cvctx_csem _ _ HG zeta) (csem_kan_cbool _ _ _)).
Qed.

Lemma cfund_cs1 phi Gamma l : cvctx phi Gamma -> cv_typing phi Gamma (cs1 l) (TU l).
Proof.
  intros HG; ccode_typing; [| exact (cv_ty_univ_of _ _ _ HG) | ccode_none ].
  intros zeta; exact (csem_cs1 _ _ _ (cvctx_csem _ _ HG zeta) (csem_kan_cs1 _ _ _)).
Qed.

(** ** Equalities of codes of Π and Σ *)

Lemma cv_eq_cpi phi Gamma l a a' b b' : cv_eq phi Gamma a a' (TU l) -> cv_eq phi (TEl a :: Gamma) b b' (TU l) ->
  cv_eq phi Gamma (cpi a b) (cpi a' b') (TU l).
Proof.
  intros Ha Hb.
  pose proof (cv_eq_ctx_conv _ _ _ _ _ _ _ (proj1 (cv_tyeq_el _ _ _ _ _ Ha)) Hb) as Hb'.
  intros zeta; apply csem_cpi; [exact (Ha zeta) | exact (Hb zeta) |
    exact (csem_kan_cpi _ _ _ _ _ (cv_eq_l _ _ _ _ _ Ha zeta) (cv_eq_l _ _ _ _ _ Hb zeta)) |
    exact (csem_kan_cpi _ _ _ _ _ (cv_eq_l _ _ _ _ _ (cv_eq_sym _ _ _ _ _ Ha) zeta)
      (cv_eq_l _ _ _ _ _ (cv_eq_sym _ _ _ _ _ Hb') zeta))].
Qed.

Lemma cv_eq_csigma phi Gamma l a a' b b' : cv_eq phi Gamma a a' (TU l) -> cv_eq phi (TEl a :: Gamma) b b' (TU l) ->
  cv_eq phi Gamma (csigma a b) (csigma a' b') (TU l).
Proof.
  intros Ha Hb.
  pose proof (cv_eq_ctx_conv _ _ _ _ _ _ _ (proj1 (cv_tyeq_el _ _ _ _ _ Ha)) Hb) as Hb'.
  intros zeta; apply csem_csigma; [exact (Ha zeta) | exact (Hb zeta) |
    exact (csem_kan_csigma _ _ _ _ _ (cv_eq_l _ _ _ _ _ Ha zeta) (cv_eq_l _ _ _ _ _ Hb zeta)) |
    exact (csem_kan_csigma _ _ _ _ _ (cv_eq_l _ _ _ _ _ (cv_eq_sym _ _ _ _ _ Ha) zeta)
      (cv_eq_l _ _ _ _ _ (cv_eq_sym _ _ _ _ _ Hb') zeta))].
Qed.

Lemma cfund_cpi phi Gamma l a b : cv_typing phi Gamma a (TU l) -> cv_typing phi (TEl a :: Gamma) b (TU l) ->
  cv_typing phi Gamma (cpi a b) (TU l).
Proof.
  intros Ha Hb; ccode_typing; [exact (cv_eq_cpi _ _ _ _ _ _ _ (proj1 Ha) (proj1 Hb)) | exact (cv_has_ctx _ _ _ _ (proj1 Ha)) |].
  split; [| split; intros * E; discriminate E].
  intros a1 b1 [E | E]; [injection E as <- <- | discriminate E].
  exists l; exact (conj (proj1 Ha) (proj1 Hb)).
Qed.

Lemma cfund_csigma phi Gamma l a b : cv_typing phi Gamma a (TU l) -> cv_typing phi (TEl a :: Gamma) b (TU l) ->
  cv_typing phi Gamma (csigma a b) (TU l).
Proof.
  intros Ha Hb; ccode_typing; [exact (cv_eq_csigma _ _ _ _ _ _ _ (proj1 Ha) (proj1 Hb)) | exact (cv_has_ctx _ _ _ _ (proj1 Ha)) |].
  split; [| split; intros * E; discriminate E].
  intros a1 b1 [E | E]; [discriminate E | injection E as <- <-].
  exists l; exact (conj (proj1 Ha) (proj1 Hb)).
Qed.

(** ** Codes of path types *)

Lemma cv_eq_cpath phi Gamma l a a' a0 a0' a1 a1' : cv_eq (cshift_ctx phi) (dshift_ctx Gamma) a a' (TU l) ->
  cv_eq phi Gamma a0 a0' (TEl (tm_dsubst1 d0 a)) -> cv_eq phi Gamma a1 a1' (TEl (tm_dsubst1 d1 a)) ->
  cv_eq phi Gamma (cpath a a0 a1) (cpath a' a0' a1') (TU l).
Proof.
  intros Ha H0 H1 zeta; pose proof (Ha (dup zeta)) as Hz; specialize (H0 zeta); specialize (H1 zeta).
  rewrite <- Stability.cshift_ctx_dsubst, <- dshift_ctx_dsubst in Hz; cbn [ty_dsubst] in H0, H1.
  rewrite !tm_dsubst_dsubst1 in H0, H1.
  pose proof (proj1 (proj1 H0)) as HG; apply csem_cpath; try assumption.
  - exact (csem_kan_cpath _ _ _ _ _ _ HG (csem_tm_l _ _ _ _ _ Hz)).
  - exact (csem_kan_cpath _ _ _ _ _ _ HG (csem_tm_l _ _ _ _ _ (csem_tm_sym _ _ _ _ _ Hz))).
Qed.

Lemma cfund_cpath phi Gamma l a a0 a1 : cv_typing (cshift_ctx phi) (dshift_ctx Gamma) a (TU l) ->
  cv_typing phi Gamma a0 (TEl (tm_dsubst1 d0 a)) -> cv_typing phi Gamma a1 (TEl (tm_dsubst1 d1 a)) ->
  cv_typing phi Gamma (cpath a a0 a1) (TU l).
Proof.
  intros Ha H0 H1; ccode_typing; [exact (cv_eq_cpath _ _ _ _ _ _ _ _ _ (proj1 Ha) (proj1 H0) (proj1 H1)) | |].
  - apply cv_ty_univ; intros zeta; exact (proj1 (proj1 (proj1 H0 zeta))).
  - split; [intros * [E | E]; discriminate E | split; [| intros * E; discriminate E]].
    intros a2 b0 b1 E; injection E as <- <- <-; exists l.
    exact (conj (proj1 Ha) (conj (proj1 H0) (proj1 H1))).
Qed.

(** ** Codes of Glue types *)

Lemma cv_eq_cglue phi Gamma l c c' t t' f f' b b' :
  entails (c :: phi) c' -> entails (c' :: phi) c ->
  cv_eq (c :: phi) Gamma t t' (TU l) -> cv_eq (c :: phi) Gamma f f' (equiv (TEl t) (TEl b)) ->
  cv_eq phi Gamma b b' (TU l) -> cv_eq phi Gamma (cglue c t f b) (cglue c' t' f' b') (TU l).
Proof.
  intros E1 E2 Ht Hf Hb zeta; pose proof (Stability.cof_le_swap _ _ _ E2) as Hsw.
  pose proof (Hf zeta) as Hz; rewrite ty_dsubst_equiv in Hz; cbn [ty_dsubst] in Hz.
  apply csem_cglue; [exact (Stability.entails_subst _ _ E1 zeta) | exact (Stability.entails_subst _ _ E2 zeta) |
    exact (Ht zeta) | exact Hz | exact (Hb zeta) |
    exact (csem_kan_cglue _ _ _ _ _ _ _ (cv_eq_l _ _ _ _ _ Hb zeta) (cv_eq_l _ _ _ _ _ Ht zeta)) |].
  apply csem_kan_cglue; [exact (cv_eq_l _ _ _ _ _ (cv_eq_sym _ _ _ _ _ Hb) zeta) |].
  apply (csem_tm_le _ _ _ _ _ _ (Stability.cof_le_csubst _ _ zeta Hsw)).
  exact (cv_eq_l _ _ _ _ _ (cv_eq_sym _ _ _ _ _ Ht) zeta).
Qed.

Lemma cfund_cglue phi Gamma l c t f b : cv_typing phi Gamma b (TU l) -> cv_typing (c :: phi) Gamma t (TU l) ->
  cv_typing (c :: phi) Gamma f (equiv (TEl t) (TEl b)) -> cv_typing phi Gamma (cglue c t f b) (TU l).
Proof.
  intros Hb Ht Hf; ccode_typing; [| exact (cv_has_ctx _ _ _ _ (proj1 Hb)) |].
  - exact (cv_eq_cglue _ _ _ _ _ _ _ _ _ _ _ (Entailment.entails_head _ _) (Entailment.entails_head _ _)
      (proj1 Ht) (proj1 Hf) (proj1 Hb)).
  - split; [intros * [E | E]; discriminate E | split; [intros * E; discriminate E |]].
    intros c1 t1 f1 b1 E; injection E as <- <- <- <-; exists l.
    exact (conj (proj1 Hb) (conj (proj1 Ht) (proj1 Hf))).
Qed.

Lemma cfund_cglue_face phi Gamma l c t f b : cv_typing phi Gamma b (TU l) -> cv_typing (c :: phi) Gamma t (TU l) ->
  cv_typing (c :: phi) Gamma f (equiv (TEl t) (TEl b)) -> entails phi c ->
  cv_tmeq phi Gamma (cglue c t f b) t (TU l).
Proof.
  intros Hb Ht Hf Hc; split; [| exact (cv_has_ctx _ _ _ _ (proj1 Hb))].
  intros zeta; pose proof (proj1 Hf zeta) as Hz; rewrite ty_dsubst_equiv in Hz; cbn [ty_dsubst] in Hz.
  exact (csem_cglue_face _ _ _ _ _ _ _ (proj1 Hb zeta) (proj1 Ht zeta) Hz (Stability.entails_subst _ _ Hc zeta)).
Qed.

(** ** Lifts *)

Lemma cv_eq_clift phi Gamma l a a' : cv_eq phi Gamma a a' (TU l) ->
  cv_eq phi Gamma (clift a) (clift a') (TU (S l)).
Proof.
  intros Ha zeta; apply (csem_clift _ _ l); [exact (Ha zeta) |
    exact (csem_kan_clift _ _ _ _ (cv_eq_l _ _ _ _ _ Ha zeta)) |
    exact (csem_kan_clift _ _ _ _ (cv_eq_l _ _ _ _ _ (cv_eq_sym _ _ _ _ _ Ha) zeta))].
Qed.

Lemma cfund_clift phi Gamma l a : cv_typing phi Gamma a (TU l) -> cv_typing phi Gamma (clift a) (TU (S l)).
Proof.
  intros Ha; ccode_typing; [exact (cv_eq_clift _ _ _ _ _ (proj1 Ha)) | | ccode_none].
  apply cv_ty_univ; intros zeta; exact (proj1 (proj1 (proj1 Ha zeta))).
Qed.
