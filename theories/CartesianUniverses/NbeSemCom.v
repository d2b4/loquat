(** The semantic rules of Kan composition at every valid line in C4's
    completeness model (C4's Norm, part (n3d8g7d3),
    docs/plans/c4-norm.md): the typing rule [T_com], its congruence
    [E_com], and its boundary equations [E_com_refl] and [E_com_tube].
    The line is asked to be valid at every substitution of dimensions
    ([ckv], NbeKanValid.v), so that it is Kan at every level
    ([ckan_line_ckv], NbeKanLineAll.v); the congruence asks instead
    that the two lines be semantically equal and Kan against each other
    at every substitution of dimensions and level ([csv], NbeHeadAt.v,
    and [ckanv], NbeKanLineEq.v), the motive of an equality of types.
    The premises of [T_com] give the hypotheses of the Kan predicate at
    the level at which the line's two sides are equal (NbeSemComPrem.v),
    and its conclusions, read at the instance of the line at the
    target, are the rules. The congruence and the equations take the
    left side's agreement of tube and base as a premise. The rules
    other than the congruence take as premises the two hypotheses of
    [ckan_line_ckv]: the Kan clause glues along the stages at every
    level ([ukan_stages], NbePer.v), and the clauses of the [com_u]
    codes hold at every level ([cuhyps_kan], NbeKanUCong.v), which the
    fundamental lemma, part (n3d8h), discharges. Unlike C3's, a shift
    of related substitutions asks the context valid and the hypotheses
    satisfied ([csem_shift], NbeSemDsubst.v).

    Source: Written here, following C3's NbeSemCom.v (CartesianCircle),
    with C4's levels; C3's file follows C2's, written here after C1c's
    NbeSemCom.v (CartesianPiSigma), which follows Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, Theorem 4.19 (1) (p. 23),
    for the composition of Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (pp. 442, 444).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanLineAll,
    CartesianUniverses.NbeSemComPrem, CartesianUniverses.NbeSemPath,
    CartesianUniverses.NbeSemMotive, CartesianUniverses.ContextLaws,
    CartesianUniverses.SubstLaws, CartesianUniverses.EvalSimilar,
    CartesianUniverses.NbeKanValidDsubst, CartesianUniverses.NbeKanLineEq,
    CartesianUniverses.NbeSemEquiv, CartesianUniverses.NbeSimClo,
    CartesianInterval.Semantics, CartesianInterval.Instances,
    CartesianInterval.InstanceLaws, CartesianInterval.Decision,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Semantics Instances InstanceLaws Stability.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export NbeKanLineAll NbeSemComPrem.
From Loquat.CartesianUniverses Require Import NbeSemPath NbeSemMotive ContextLaws SubstLaws EvalSimilar
  NbeKanValidDsubst NbeKanLineEq NbeSemEquiv NbeSimClo.
Import ListNotations.

(** * The line at its instances *)

(** The line's instance at a direction is valid. *)
Lemma csv_wf_dsubst1 phi Gamma A A' r : csv (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  csem_wf_ty phi Gamma (ty_dsubst1 r A).
Proof.
  intros K; pose proof (K (dscons r dvar)) as H.
  rewrite Stability.cshift_ctx_dsubst1, dshift_ctx_dsubst1 in H; exact (csem_ty_wf_l _ _ _ _ H).
Qed.

Lemma ckv_wf_dsubst1 phi Gamma A A' r : ckv (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  csem_wf_ty phi Gamma (ty_dsubst1 r A).
Proof. intros K; exact (csv_wf_dsubst1 _ _ _ _ r (ckv_csv _ _ _ _ K)). Qed.

(** * Compositions at one stage *)

(** The line's hypotheses at the stages after one that satisfies [φ]. *)
Lemma com_line_sat phi delta : Instances.sat delta phi ->
  forall sigma x, Instances.sat (dscons x (dcomp sigma delta)) (cshift_ctx phi).
Proof. intros Hs sigma x; exact (Instances.sat_shift _ x _ (Instances.sat_comp _ sigma _ Hs)). Qed.

Lemma com_line_sub phi Gamma delta tau rho tau' rho' : csem_ctx phi Gamma -> Instances.sat delta phi ->
  cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' -> forall sigma x,
  csub_per (dshift_ctx Gamma) (dscons x (dcomp sigma delta)) (dlift tau)
    (cenv_shift sigma rho) (dlift tau') (cenv_shift sigma rho').
Proof.
  intros HG Hs G G' E sigma x; exact (csub_per_dlift _ _ _ _ _ _ x (cereg_shift _ _ G) (cereg_shift _ _ G')
    (csem_shift _ _ _ _ _ _ _ sigma HG Hs G G' E)).
Qed.

(** Under the premises of [E_com], the hypotheses of the Kan predicate
    hold at every pair of related substitutions. *)
Lemma csem_com_prem phi Gamma l A A' r r1 r' r1' a a' t t' b b' delta tau rho tau' rho' :
  csem_ty_lvl (cshift_ctx phi) (dshift_ctx Gamma) l A A' ->
  entails phi (ceq r r1) -> entails phi (ceq r' r1') ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  csem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t t' A ->
  csem_tm_eq phi Gamma b b' (ty_dsubst1 r A) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  ckan_prem l (ty_subst (dlift tau) A) (ty_subst (dlift tau') A') rho rho' delta r r1 r' r1' a a'
    (tm_subst (dlift tau) t) (tm_subst (dlift tau') t') (tm_subst tau b) (tm_subst tau' b').
Proof.
  intros HA Hr Hr' Ha Ha' Ht Hb Htb Hs G G' E.
  pose proof (proj1 (proj1 Hb)) as HG.
  pose proof (com_line_sat _ _ Hs) as Hl; pose proof (com_line_sub _ _ _ _ _ _ _ HG Hs G G' E) as El.
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - exact (InstanceLaws.sat_entails_eq _ _ _ _ Hs Hr).
  - exact (InstanceLaws.sat_entails_eq _ _ _ _ Hs Hr').
  - intros sigma; pose proof (InstanceLaws.stage_iff _ _ _ _ Hs Ha Ha' sigma) as H.
    rewrite !Semantics.sat_csubst in H; exact H.
  - intros sigma x; exact (HA _ _ _ _ _ (Hl sigma x) (cereg_shift _ _ G)
      (cereg_shift _ _ G') (El sigma x)).
  - exact (cper_dsubst1_line _ _ _ _ _ _ _ _ _ _ _ Hb Hs G G' E).
  - exact (com_tube_rel _ _ _ _ _ _ _ _ _ _ Hs G G' E HG A Ht).
  - exact (com_adj_rel _ _ _ _ _ _ _ _ _ _ _ Hs G G' E HG A Htb).
Qed.

(** Under the premises of [E_com], the compositions are related at
    every pair of related substitutions, and the left one is related to
    the right tube where the cofibration holds and to the right base
    where the directions agree. *)
Lemma csem_com_at phi Gamma l A A' r r1 r' r1' a a' t t' b b' delta tau rho tau' rho' :
  csem_ty_lvl (cshift_ctx phi) (dshift_ctx Gamma) l A A' ->
  ckan_line (cshift_ctx phi) (dshift_ctx Gamma) l A A' ->
  entails phi (ceq r r1) -> entails phi (ceq r' r1') ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  csem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t t' A ->
  csem_tm_eq phi Gamma b b' (ty_dsubst1 r A) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  let c := ceval (tm_subst tau (com A r r' a t b)) rho delta in
  cper (ty_subst tau (ty_dsubst1 r' A)) rho delta c
    (ceval (tm_subst tau' (com A' r1 r1' a' t' b')) rho' delta) /\
  (Semantics.sat delta a -> cper (ty_subst tau (ty_dsubst1 r' A)) rho delta c
     (ceval (tm_subst tau' (tm_dsubst1 r' t')) rho' delta)) /\
  (dsubst delta r = dsubst delta r' -> cper (ty_subst tau (ty_dsubst1 r' A)) rho delta c
     (ceval (tm_subst tau' b') rho' delta)).
Proof.
  intros HA K Hr Hr' Ha Ha' Ht Hb Htb Hs G G' E c; subst c; cbn [tm_subst].
  destruct (csem_com_prem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA Hr Hr' Ha Ha' Ht Hb Htb Hs G G' E)
    as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  destruct (K _ _ _ _ _ G G' (com_line_sat _ _ Hs) (com_line_sub _ _ _ _ _ _ _ (proj1 (proj1 Hb)) Hs G G' E)
    _ _ _ _ _ _ _ _ _ _ E1 E2 E3 E4 E5 E6 E7) as (C1 & C2 & C3).
  pose proof (cper_line_dsubst1 r' A delta tau rho) as L.
  split; [| split]; [| intros H; specialize (C2 H) | intros H; exact (proj1 (L _ _ G) (C3 H))];
    apply (proj1 (L _ _ G)); [exact C1 |].
  rewrite tm_subst_dsubst1; unfold tm_dsubst1.
  destruct (cper_reg _ _ _ _ _ C2) as (R & R').
  refine (cper_csim _ _ _ _ _ _ _ G R (creg_eval _ _ _ G') (csim_refl _)
    (fun m => eval_dsubst_sim m _ _ _ _) _).
  exact (cper_ext _ _ _ _ _ _ _ G (comp_eq_refl _)
    (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_dsubst1 _ r')) R (creg_eval _ _ _ G') C2).
Qed.

(** * The rules *)

(** Congruence, with the left side's agreement of tube and base as a
    premise, at two lines semantically equal and Kan against each other
    at every substitution of dimensions, the motive of an equality of
    types. *)
Theorem csem_com_cong phi Gamma A A' r r1 r' r1' a a' t t' b b' :
  csv (cshift_ctx phi) (dshift_ctx Gamma) A A' -> ckanv (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  entails phi (ceq r r1) -> entails phi (ceq r' r1') ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  csem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t t' A ->
  csem_tm_eq phi Gamma b b' (ty_dsubst1 r A) ->
  csem_tm_eq phi Gamma (com A r r' a t b) (com A' r1 r1' a' t' b') (ty_dsubst1 r' A).
Proof.
  intros HA K Htb Hr Hr' Ha Ha' Ht Hb; split; [exact (csv_wf_dsubst1 _ _ _ _ r' HA) |].
  intros delta tau rho tau' rho' Hs G G' E; destruct (csv_id _ _ _ _ HA) as (_ & l & HAl).
  exact (proj1 (csem_com_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HAl
    (ckan_line_dvar _ _ _ _ _ (fun zeta => K zeta l)) Hr Hr' Ha Ha' Ht Hb Htb Hs G G' E)).
Qed.

Theorem csem_com phi Gamma A r r' a t b : (forall j, ukan_stages (teq j)) ->
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckv (cshift_ctx phi) (dshift_ctx Gamma) A A ->
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  csem_has_ty phi Gamma b (ty_dsubst1 r A) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  csem_has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
Proof.
  intros HS HC K Ht Hb Htb; apply csem_com_cong; try assumption; try apply E_refl;
    [exact (ckv_csv _ _ _ _ K) | exact (ckanv_ckv _ _ _ _ HS HC K) | ..]; apply E_hyp; left; reflexivity.
Qed.

Theorem csem_com_refl phi Gamma A r r' a t b : (forall j, ukan_stages (teq j)) ->
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckv (cshift_ctx phi) (dshift_ctx Gamma) A A ->
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  csem_has_ty phi Gamma b (ty_dsubst1 r A) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  entails phi (ceq r r') ->
  csem_tm_eq phi Gamma (com A r r' a t b) b (ty_dsubst1 r' A).
Proof.
  intros HS HC K Ht Hb Htb Hr; split; [exact (ckv_wf_dsubst1 _ _ _ _ r' K) |].
  intros delta tau rho tau' rho' Hs G G' E; destruct (ckv_eq _ _ _ _ K) as (_ & l & HAl).
  assert (Ha : entails (a :: phi) a) by (apply E_hyp; left; reflexivity).
  refine (proj2 (proj2 (csem_com_at _ _ l _ _ r r r' r' a a _ _ _ _ _ _ _ _ _ HAl
    (ckan_line_ckv HS HC _ _ _ l _ K) (E_refl _ _) (E_refl _ _)
    Ha Ha Ht Hb Htb Hs G G' E)) _).
  exact (InstanceLaws.sat_entails_eq _ _ _ _ Hs Hr).
Qed.

Theorem csem_com_tube phi Gamma A r r' a t b : (forall j, ukan_stages (teq j)) ->
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckv (cshift_ctx phi) (dshift_ctx Gamma) A A ->
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  csem_has_ty phi Gamma b (ty_dsubst1 r A) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  entails phi a ->
  csem_tm_eq phi Gamma (com A r r' a t b) (tm_dsubst1 r' t) (ty_dsubst1 r' A).
Proof.
  intros HS HC K Ht Hb Htb Ha; split; [exact (ckv_wf_dsubst1 _ _ _ _ r' K) |].
  intros delta tau rho tau' rho' Hs G G' E; destruct (ckv_eq _ _ _ _ K) as (_ & l & HAl).
  assert (Ha' : entails (a :: phi) a) by (apply E_hyp; left; reflexivity).
  refine (proj1 (proj2 (csem_com_at _ _ l _ _ r r r' r' a a _ _ _ _ _ _ _ _ _ HAl
    (ckan_line_ckv HS HC _ _ _ l _ K) (E_refl _ _) (E_refl _ _)
    Ha' Ha' Ht Hb Htb Hs G G' E)) _).
  apply InstanceLaws.decide_csubst, decide_complete, (Instances.sat_entails _ _ _ Hs Ha).
Qed.
