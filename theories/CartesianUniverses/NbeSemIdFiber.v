(** The fiber of the identity of a decoding in C4's completeness model
    (C4's Norm, part (n3d8h2c2a), docs/plans/c4-norm.md), for the
    semantic typing of the identity equivalence (NbeSemIdEquiv.v).
    Where [c] is of a universe at every substitution of dimensions
    ([cuniv_tm], NbeKanValid.v), its decoding is valid and Kan along
    every line (NbeKanLineEl.v's [ckan_line_el]), so a composition in
    it takes the Kan predicate along the line as a premise
    ([csem_com_kan] and its boundary rules), not the clause at
    [com_u]'s codes that NbeSemCom.v's [csem_com] takes at every
    level. The identity function is semantically typed, and the
    context of the fiber of the identity over a point is valid at
    every substitution of dimensions ([cfib], IdentitySquare.v's
    [fib_ctx]), since the paths and compositions of the contraction
    take their parts weakened by a dimension.

    Source: Written here, following IdentitySquare.v's [id_fun_typed]
    and [id_fun_beta] and IdentityTyping.v's [fib_ctx_fib], with the
    semantic rules; [csem_com_kan] and its boundary rules restate
    NbeSemCom.v's [csem_com], [csem_com_refl] and [csem_com_tube]
    with the Kan predicate along the line for their hypothesis. For
    the paper's [e'] (Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science
    31, 2021, published version, §2.12, p. 450), read in the
    completeness model of NbeSemJudg.v. C3 (CartesianCircle) has no
    universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSemCom,
    CartesianUniverses.NbeSemEquiv, CartesianUniverses.NbeSemPi,
    CartesianUniverses.NbeSemSigma, CartesianUniverses.NbeSemEl,
    CartesianUniverses.NbeKanLineEl, CartesianUniverses.NbeKanLineEq,
    CartesianUniverses.NbeKanLineGlueAll,
    CartesianUniverses.NbeKanValidDsubst, CartesianUniverses.ContextLaws,
    CartesianUniverses.SyntaxLaws, CartesianUniverses.IdentityTyping,
    CartesianInterval.Instances, CartesianInterval.InstanceLaws,
    CartesianInterval.Stability, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances InstanceLaws Stability.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export NbeSemCom NbeSemEquiv NbeKanLineEq IdentityTyping.
From Loquat.CartesianUniverses Require Import NbeSemPi NbeSemSigma NbeSemEl NbeKanLineEl NbeKanLineGlueAll
  NbeKanValidDsubst ContextLaws SyntaxLaws.
Import ListNotations.

(** * Compositions along a Kan line *)

(** [E_com] and its boundary rules at a line Kan at every substitution
    of dimensions and level, with no hypothesis on [com_u]'s codes. *)
Lemma csem_com_kan phi Gamma A r r' a t b :
  csv (cshift_ctx phi) (dshift_ctx Gamma) A A -> ckanv (cshift_ctx phi) (dshift_ctx Gamma) A A ->
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  csem_has_ty phi Gamma b (ty_dsubst1 r A) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  csem_has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
Proof.
  intros HA K Ht Hb Htb; apply csem_com_cong; try assumption; try apply E_refl.
  all: apply E_hyp; left; reflexivity.
Qed.

Lemma csem_com_kan_refl phi Gamma A r r' a t b :
  csv (cshift_ctx phi) (dshift_ctx Gamma) A A -> ckanv (cshift_ctx phi) (dshift_ctx Gamma) A A ->
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  csem_has_ty phi Gamma b (ty_dsubst1 r A) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  entails phi (ceq r r') ->
  csem_tm_eq phi Gamma (com A r r' a t b) b (ty_dsubst1 r' A).
Proof.
  intros HA K Ht Hb Htb Hr; split; [exact (csv_wf_dsubst1 _ _ _ _ r' HA) |].
  intros delta tau rho tau' rho' Hs G G' E; destruct (csv_id _ _ _ _ HA) as (_ & l & HAl).
  assert (Ha : entails (a :: phi) a) by (apply E_hyp; left; reflexivity).
  refine (proj2 (proj2 (csem_com_at _ _ l _ _ r r r' r' a a _ _ _ _ _ _ _ _ _ HAl
    (ckan_line_dvar _ _ _ _ _ (fun zeta => K zeta l)) (E_refl _ _) (E_refl _ _)
    Ha Ha Ht Hb Htb Hs G G' E)) _).
  exact (InstanceLaws.sat_entails_eq _ _ _ _ Hs Hr).
Qed.

Lemma csem_com_kan_tube phi Gamma A r r' a t b :
  csv (cshift_ctx phi) (dshift_ctx Gamma) A A -> ckanv (cshift_ctx phi) (dshift_ctx Gamma) A A ->
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  csem_has_ty phi Gamma b (ty_dsubst1 r A) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  entails phi a ->
  csem_tm_eq phi Gamma (com A r r' a t b) (tm_dsubst1 r' t) (ty_dsubst1 r' A).
Proof.
  intros HA K Ht Hb Htb Ha; split; [exact (csv_wf_dsubst1 _ _ _ _ r' HA) |].
  intros delta tau rho tau' rho' Hs G G' E; destruct (csv_id _ _ _ _ HA) as (_ & l & HAl).
  assert (Ha' : entails (a :: phi) a) by (apply E_hyp; left; reflexivity).
  refine (proj1 (proj2 (csem_com_at _ _ l _ _ r r r' r' a a _ _ _ _ _ _ _ _ _ HAl
    (ckan_line_dvar _ _ _ _ _ (fun zeta => K zeta l)) (E_refl _ _) (E_refl _ _)
    Ha' Ha' Ht Hb Htb Hs G G' E)) _).
  apply InstanceLaws.decide_csubst, decide_complete, (Instances.sat_entails _ _ _ Hs Ha).
Qed.

(** * Decodings *)

Lemma cuniv_csv phi Gamma c : cuniv_tm phi Gamma c -> csv phi Gamma (TEl c) (TEl c).
Proof. intros (j & H) zeta; exact (csem_wf_el _ _ _ _ (H zeta)). Qed.

Lemma cuniv_ckanv phi Gamma c A' : cuniv_tm phi Gamma c -> ckanv phi Gamma (TEl c) A'.
Proof. intros (j & H) zeta l; exact (ckan_line_el _ _ _ j _ _ (H zeta)). Qed.

Lemma cuniv_ctx phi Gamma c : cuniv_tm phi Gamma c -> csem_ctx phi Gamma.
Proof.
  intros (j & H); pose proof (H dvar) as H0.
  rewrite map_csubst_id, dctx_id in H0; exact (proj1 (proj1 H0)).
Qed.

Lemma cuniv_wf phi Gamma c : cuniv_tm phi Gamma c -> csem_wf_ty phi Gamma (TEl c).
Proof. intros H; exact (csv_id _ _ _ _ (cuniv_csv _ _ _ H)). Qed.

Lemma cuniv_wk phi Gamma A c : csv phi Gamma A A -> cuniv_tm phi Gamma c ->
  cuniv_tm phi (A :: Gamma) (tm_ren S c).
Proof.
  intros HA (j & H); exists j; intros zeta; cbn [map]; rewrite tm_dsubst_ren.
  exact (csem_tm_wk _ _ _ _ _ (TU j) (HA zeta) (H zeta)).
Qed.

Lemma cuniv_dshift phi Gamma c : cuniv_tm phi Gamma c ->
  cuniv_tm (cshift_ctx phi) (dshift_ctx Gamma) (tm_dshift c).
Proof. intros H; pose proof (cuniv_tm_dsubst dshift _ _ _ H) as H1; rewrite dctx_dshift in H1; exact H1. Qed.

(** * The identity function *)

Lemma csem_id_fun phi Gamma c : cuniv_tm phi Gamma c ->
  csem_has_ty phi Gamma id_fun (TPi (TEl c) (ty_ren S (TEl c))).
Proof.
  intros H; pose proof (cuniv_wf _ _ _ H) as W; apply csem_lam; [exact W |].
  apply csem_var; [exact (csem_ctx_cons _ _ _ (cuniv_ctx _ _ _ H) W) | apply in_here].
Qed.

Lemma csem_id_fun_beta phi Gamma c t : cuniv_tm phi Gamma c -> csem_has_ty phi Gamma t (TEl c) ->
  csem_tm_eq phi Gamma (app id_fun t) t (TEl c).
Proof.
  intros H Ht; pose proof (cuniv_wf _ _ _ H) as W.
  pose proof (csem_app_beta _ _ (TEl c) (ty_ren S (TEl c)) (var 0) t W) as B.
  rewrite ty_subst1_shift in B; apply B; [| exact Ht].
  apply csem_var; [exact (csem_ctx_cons _ _ _ (cuniv_ctx _ _ _ H) W) | apply in_here].
Qed.

(** * The fiber of the identity *)

Lemma ty_dsubst_fibX zeta A : ty_dsubst zeta (fibX A) = fibX (ty_dsubst zeta A).
Proof. unfold fibX; rewrite ty_dsubst_hfiber, !ty_dsubst_ren; reflexivity. Qed.

Lemma csem_fibX phi Gamma c : cuniv_tm phi Gamma c -> csem_wf_ty phi (TEl c :: Gamma) (fibX (TEl c)).
Proof.
  intros H; pose proof (cuniv_wk _ _ _ _ (cuniv_csv _ _ _ H) H) as H1.
  apply csem_hfiber; [exact (cuniv_csv _ _ _ H1) | exact (cuniv_csv _ _ _ H1) | exact (csem_id_fun _ _ _ H1) |].
  apply csem_var; [exact (cuniv_ctx _ _ _ H1) | apply in_here].
Qed.

Lemma csv_fibX phi Gamma c : cuniv_tm phi Gamma c -> csv phi (TEl c :: Gamma) (fibX (TEl c)) (fibX (TEl c)).
Proof.
  intros H zeta; cbn [map]; rewrite ty_dsubst_fibX.
  exact (csem_fibX _ _ _ (cuniv_tm_dsubst zeta _ _ _ H)).
Qed.

Lemma cuniv_fib phi Gamma c : cuniv_tm phi Gamma c ->
  cuniv_tm phi (fibX (TEl c) :: TEl c :: Gamma) (tm_ren S (tm_ren S c)).
Proof.
  intros H; apply cuniv_wk; [exact (csv_fibX _ _ _ H) |].
  exact (cuniv_wk _ _ _ _ (cuniv_csv _ _ _ H) H).
Qed.

(** [cfib ψ Δ c]: in [Δ], at every substitution of dimensions, [c] is
    of a universe, the fiber's point [b], index 1, is in its decoding
    [A], and its element [y], index 0, has a first projection in [A]
    and a second from the identity at it to [b]: IdentitySquare.v's
    [fib_ctx]. *)
Definition cfib (psi : list cof) (Delta : list ty) (c : tm) : Prop :=
  cuniv_tm psi Delta c /\
  forall zeta,
  csem_has_ty (map (csubst zeta) psi) (dctx zeta Delta) (var 1) (TEl (tm_dsubst zeta c)) /\
  csem_has_ty (map (csubst zeta) psi) (dctx zeta Delta) (fst (var 0)) (TEl (tm_dsubst zeta c)) /\
  csem_has_ty (map (csubst zeta) psi) (dctx zeta Delta) (snd (var 0))
    (TPath (ty_dshift (TEl (tm_dsubst zeta c))) (app id_fun (fst (var 0))) (var 1)).

Lemma cfib_at phi Gamma c : cuniv_tm phi Gamma c ->
  let Delta := fibX (TEl c) :: TEl c :: Gamma in
  let c2 := tm_ren S (tm_ren S c) in
  csem_has_ty phi Delta (var 1) (TEl c2) /\ csem_has_ty phi Delta (fst (var 0)) (TEl c2) /\
  csem_has_ty phi Delta (snd (var 0)) (TPath (ty_dshift (TEl c2)) (app id_fun (fst (var 0))) (var 1)).
Proof.
  intros H; cbv zeta; pose proof (cuniv_fib _ _ _ H) as H2; pose proof (cuniv_ctx _ _ _ H2) as G2.
  assert (H1 : csem_has_ty phi (fibX (TEl c) :: TEl c :: Gamma) (var 1) (ty_ren S (ty_ren S (TEl c))))
    by (apply csem_var; [exact G2 | apply in_there, in_here]).
  assert (Hy : csem_has_ty phi (fibX (TEl c) :: TEl c :: Gamma) (var 0) (ty_ren S (fibX (TEl c))))
    by (apply csem_var; [exact G2 | apply in_here]).
  rewrite fibX_ren in Hy; unfold fiberTy in Hy.
  split; [exact H1 | split].
  - exact (csem_fst _ _ _ _ _ _ Hy).
  - rewrite <- (fiberTy_subst1 (fst (var 0)) (TEl (tm_ren S (tm_ren S c))) (var 1)).
    apply (csem_snd _ _ (TEl (tm_ren S (tm_ren S c)))); [| exact Hy].
    exact (csem_hfiber_fam _ _ _ _ _ _ id_fun (var 1) (cuniv_csv _ _ _ H2) (cuniv_csv _ _ _ H2)
      (csem_id_fun _ _ _ H2) H1).
Qed.

Lemma cfib_fib phi Gamma c : cuniv_tm phi Gamma c ->
  cfib phi (fibX (TEl c) :: TEl c :: Gamma) (tm_ren S (tm_ren S c)).
Proof.
  intros H; split; [exact (cuniv_fib _ _ _ H) |]; intros zeta.
  cbn [map]; rewrite ty_dsubst_fibX, !tm_dsubst_ren.
  exact (cfib_at _ _ _ (cuniv_tm_dsubst zeta _ _ _ H)).
Qed.

Lemma cfib_dsubst zeta psi Delta c : cfib psi Delta c ->
  cfib (map (csubst zeta) psi) (dctx zeta Delta) (tm_dsubst zeta c).
Proof.
  intros (H & K); split; [exact (cuniv_tm_dsubst _ _ _ _ H) |].
  intros z; rewrite dctx_comp, tm_dsubst_comp, map_map, (map_ext _ _ (Syntax.csubst_comp z zeta)); apply K.
Qed.

Lemma cfib_dshift psi Delta c : cfib psi Delta c -> cfib (cshift_ctx psi) (dshift_ctx Delta) (tm_dshift c).
Proof. intros H; pose proof (cfib_dsubst dshift _ _ _ H) as H1; rewrite dctx_dshift in H1; exact H1. Qed.

Lemma cfib_cof psi a Delta c : cfib psi Delta c -> cfib (a :: psi) Delta c.
Proof.
  intros (H & K); split; [exact (cuniv_tm_le _ _ _ _ (Stability.cof_le_tl _ _) H) |].
  intros zeta; destruct (K zeta) as (K1 & K2 & K3); cbn [map].
  split; [| split]; eapply csem_tm_le; try eassumption; apply Stability.cof_le_tl.
Qed.
