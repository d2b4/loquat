(** The Kan predicate of C4's completeness model along a line that is a
    decoding (C4's Norm, parts (n3d8g7c5b3b1) and (n3d8h1c3),
    docs/plans/c4-norm.md): a decoding [TEl t] of a term of type
    [TU j] is Kan along every valid line, at every level, against every
    right side ([ckan_line_el]). The relation at [TU j] asks the Kan
    clause at the decodings of the codes its computations read
    ([ukel], [urel]), which at the line's code line at every stage
    gives the predicate at the abstraction of each code's decoding,
    and so the decoding's against every right side at [j]
    (NbeKanElNe.v's [ckan_at_el_any]; [ckan_at_el_ucl]); the line's
    closures are equal to themselves at [j], by the rule of the
    decoding ([teq_decode_urel]), so lowering moves the right side's
    equality from the line's level to [j] ([ckan_at_lower], by
    NbePerLower.v's [teq_lower]; the decision of 2026-11-05 on the
    levels of the decodings' case). So the decodings of the tubes
    related at [TU j] are Kan ([cuniv_all_el]), as NbeKanLineUniv.v's
    [ckan_line_univ] asks. The validity of a decoding asks its term of
    a universe at every substitution of dimensions ([ckv],
    NbeKanValid.v; part (n3d8g7c5b3b2)), so a decoding valid with a
    type is Kan along every valid line ([ckan_line_ckv_el]). By the
    symmetry of the predicate, every line is Kan against a decoding of
    a term of a universe ([ckan_line_el_r]), and so against a right
    side whose head is one, which [ckv] asks of a decoding on the right
    (part (n3d8g7c5b3c1); [ckan_line_head_el]). Until part (n3d8h1c3)
    these held where the clause glued along the stages, and the clause
    was about the lines through a computation.

    Source: Written here, for C4's relations; C3 (CartesianCircle) has
    no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanRel,
    CartesianUniverses.NbeKanLineUniv, CartesianUniverses.NbePerLower,
    CartesianUniverses.NbeSemEl, CartesianUniverses.NbeNeApp,
    CartesianUniverses.NbeGlueCodes, CartesianUniverses.NbeKanValid,
    CartesianUniverses.NbeKanSelf, CartesianUniverses.NbeKanElNe,
    CartesianUniverses.NbeComEl, CartesianUniverses.NbeRegular,
    CartesianUniverses.NbePerLaws, CartesianUniverses.NbeKanUHyps,
    CartesianUniverses.NbeKanFiber, CartesianUniverses.NbeSimLevels,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stages.
From Loquat.CartesianUniverses Require Export NbeKanRel NbeKanLineUniv NbePerLower.
From Loquat.CartesianUniverses Require Import NbeSemEl NbeNeApp NbeGlueCodes NbeKanValid NbeKanSelf
  NbeKanElNe NbeComEl NbeRegular NbePerLaws NbeKanUHyps NbeKanFiber NbeSimLevels.
Import ListNotations.

(** * Lowering the level of the predicate *)

(** The Kan predicate at [j] is one at any level where the left lines
    are equal to themselves at [j]: a right side equal at the level is
    equal at [j]. *)
Lemma ckan_at_lower l j A A' rho rho' delta : cereg rho -> cereg rho' ->
  (forall sigma x, tself j A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))) ->
  ckan_at j A A' rho rho' delta -> ckan_at l A A' rho rho' delta.
Proof.
  intros G G' S K r r1 r' r1' a a' t t' b b' Er Er' Ea HA.
  apply (K r r1 r' r1' a a' t t' b b' Er Er' Ea).
  intros sigma x; destruct (HA sigma x) as (R & D); exists R.
  exact (teq_lower _ _ _ _ _ _ _ _ _ D (cereg_shift _ _ G) (cereg_shift _ _ G') (or_introl (S sigma x))).
Qed.

(** * The decodings *)

(** The generic point of a line, at the stage of its direction. *)
Lemma seq_dup_dshift delta : seq (dscons (dvar 0) (dcomp dshift delta)) (dup delta).
Proof. intros [| n]; reflexivity. Qed.

(** A decoding is Kan at [j], against every right side, where the
    clause at the decodings holds of its code line at every stage
    (NbeKanElNe.v's [ckan_at_el_any]). *)
Lemma ckan_at_el_ucl j u A' rho rho' delta : cereg rho -> cereg rho' ->
  (forall sigma, ucl (teq j) (ceval u (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta)))) ->
  ckan_at j (TEl u) A' rho rho' delta.
Proof.
  intros G G' K; apply (ckan_at_el_any _ _ _ _ _ _ G G').
  intros r r1 r' r1' a a' t t' b b' _ sigma A1 delta1 Hc.
  set (X := ceval u (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))) in *.
  assert (GX : cereg (ccode_env X dvar)) by exact (cereg_code _ _ (creg_eval _ _ _ (cereg_shift _ _ (cereg_shift _ _ G)))).
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  assert (Gs' : cereg (cenv_shift sigma rho')) by (apply cereg_shift, G').
  assert (Rb : creg (ceval b (cenv_shift sigma rho) (dcomp sigma delta))) by exact (creg_eval _ _ _ Gs).
  assert (RT : creg (cvtube (ceval t (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta)))))
    by exact (creg_cvtube _ (creg_eval _ _ _ (cereg_shift _ _ Gs))).
  apply (ckan_rel_iff _ _ _ _ _ _ (cereg_abs_env _ _ _ _ Rb RT GX) Gs').
  exact (K sigma A1 delta1 Hc A1 _ delta1 (clsame_eq _ _ _ _ _ GX GX (ceenv_refl _) (seq_refl _))
    _ _ _ _ Rb RT Gs').
Qed.

(** The clause at the decodings of a computation gives it at an equal
    one read at the identity stage. *)
Lemma ucl_of_ukel E c d : creg c -> creg d -> comp_eq c d -> ukel E c -> ucl E d.
Proof.
  intros Cc Cd Q K.
  refine (ucl_ext _ _ _ (creg_ren _ _ (creg_shift _ _ Cc)) Cd _ (K (fun n => n) dvar)).
  refine (comp_eq_trans _ _ _ (comp_eq_ren_id _) _).
  exact (comp_eq_trans _ _ _ (comp_eq_shift_dvar _ Cc) Q).
Qed.

(** A decoding whose code is related at [TU j] at every point of the
    line is Kan at every level: the relation at [TU j] asks the clause
    at the decodings ([ukel]) of the code line at each stage. *)
Lemma ckan_at_el l j u A' rho rho' delta : cereg rho -> cereg rho' ->
  (forall sigma x, exists c', cper (TU j) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     (ceval u (cenv_shift sigma rho) (dscons x (dcomp sigma delta))) c') ->
  ckan_at l (TEl u) A' rho rho' delta.
Proof.
  intros G G' HU.
  assert (Hu : forall sigma x, urel j (teq j) (ceval u (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))
     (ceval u (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))).
  { intros sigma x; destruct (HU sigma x) as (c' & H).
    exact (proj1 (cper_univ_iff _ _ _ _ _) (cper_refl _ _ _ _ _ (cereg_shift _ _ G) H)). }
  apply ckan_at_lower with j; [exact G | exact G' | |].
  - intros sigma x; destruct (teq_decode_urel _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G) (Hu sigma x)) as (R & D).
    exact (tself_of _ _ _ _ _ _ _ _ D (cereg_shift _ _ G) (cereg_shift _ _ G)).
  - apply (ckan_at_el_ucl _ _ _ _ _ _ G G'); intros sigma.
    refine (ucl_of_ukel _ _ _ (creg_eval _ _ _ (cereg_shift _ _ G)) (creg_eval _ _ _ (cereg_shift _ _ (cereg_shift _ _ G)))
      _ (proj1 (proj2 (proj2 (proj2 (proj2 (Hu (dcomp dshift sigma) (dvar 0)))))))).
    apply comp_eq_eval; [exact (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) |].
    intros [| n]; [reflexivity | exact (dcomp_assoc dshift sigma delta n)].
Qed.

(** The decodings of the tubes related at [TU j] are Kan, as
    NbeKanLineUniv.v's [ckan_line_univ] asks: the code line of a tube's
    line, renamed past a consed environment and at a stage, is similar
    to the tube's value at the direction [0] of a later stage, renamed,
    whose clause at the decodings the relation at [TU j] gives. *)
Theorem cuniv_all_el j : cuniv_all j.
Proof.
  intros rho rho' delta G G' a t t' Ht xi sigma x x' Cx Cx' Ha.
  assert (G0 : cereg (ccons x (cenv_ren xi (cenv_shift sigma rho))))
    by (apply cereg_ccons; [exact Cx | apply cereg_ren, cereg_shift, G]).
  assert (G0' : cereg (ccons x' (cenv_ren xi (cenv_shift sigma rho'))))
    by (apply cereg_ccons; [exact Cx' | apply cereg_ren, cereg_shift, G']).
  apply (ckan_at_el_ucl _ _ _ _ _ _ G0 G0'); intros s.
  set (s1 := dcomp (dcomp dshift s) sigma).
  set (D' := dup (dcomp s (dcomp sigma delta))).
  set (E := cenv_shift dshift (cenv_shift s (cenv_ren xi (cenv_shift sigma rho)))).
  assert (GR : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G).
  assert (GE : cereg E) by (apply cereg_shift, cereg_shift, GR).
  assert (Ha1 : Semantics.sat (dcomp s1 delta) a).
  { apply (Semantics.sat_ext _ _ _ (seq_sym _ _ (dcomp_assoc _ _ _))), Semantics.sat_mono, Ha. }
  pose proof (proj1 (cper_univ_iff _ _ _ _ _) (Ht s1 (dvar 0) Ha1)) as U.
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 U))))) as K.
  assert (RT : creg (ctube t rho delta s1 (dvar 0))) by exact (proj1 (proj1 U)).
  assert (Q : seq (dscons (dvar 0) (dcomp s1 delta)) D').
  { intros [| n]; [reflexivity |].
    exact (seq_trans _ _ _ (dcomp_assoc _ _ _) (dcomp_assoc _ _ _) n). }
  (* the tube's value, renamed *)
  assert (K1 : ucl (teq j) (ceval t E D')).
  { refine (ucl_ext _ _ _ (creg_ren _ _ (creg_shift _ _ RT)) (creg_eval _ _ _ GE) _ (K xi dvar)).
    refine (comp_eq_trans _ _ _ (comp_eq_ren _ _ _ (comp_eq_shift_dvar _ RT)) _).
    refine (comp_eq_trans _ _ _ (comp_eq_moved t xi (dcomp dshift s) sigma rho _ _ G Q) _).
    apply comp_eq_eval; [exact (ceenv_sym _ _ (ceenv_shift_comp _ _ _ GR)) | apply seq_refl]. }
  (* the code line, similar to it *)
  assert (GU : cereg (ccons (comp_shift dshift (comp_shift s x)) E))
    by (apply cereg_ccons; [apply creg_shift, creg_shift, Cx | exact GE]).
  refine (ucl_ext _ _ _ (creg_eval _ _ _ GU) (creg_eval _ _ _ (cereg_shift _ _ (cereg_shift _ _ G0))) _
    (ucl_sim _ true _ _ (creg_eval _ _ _ GE) (creg_eval _ _ _ GU) (csim_ren_cons _ _ _ _) K1)).
  apply comp_eq_eval; [intros [| k]; apply comp_eq_refl | apply seq_refl].
Qed.

(** A decoding of a term of type [TU j] is Kan along every valid line,
    at every level and against every right side. *)
Theorem ckan_line_el phi Gamma l j t A' : csem_has_ty phi Gamma t (TU j) ->
  ckan_line phi Gamma l (TEl t) A'.
Proof.
  intros (_ & H) delta tau rho tau' rho' G G' Hp Hs.
  apply (ckan_at_el _ j _ _ _ _ _ G G'); intros sigma x.
  exists (ceval (tm_subst tau' t) (cenv_shift sigma rho') (dscons x (dcomp sigma delta))).
  exact (H _ _ _ _ _ (Hp sigma x) (cereg_shift _ _ G) (cereg_shift _ _ G') (Hs sigma x)).
Qed.

(** A decoding valid with a type is Kan along every valid line, where
    the clause glues along the stages at every level: the validity of
    a decoding asks its term of a universe ([ckv], NbeKanValid.v). *)
Corollary ckan_line_ckv_el phi Gamma l t A' :
  ckv phi Gamma (TEl t) A' -> ckan_line phi Gamma l (TEl t) A'.
Proof.
  intros (_ & j & Ht); apply (ckan_line_el _ _ _ j).
  pose proof (Ht dvar) as H; rewrite map_csubst_id, ContextLaws.dctx_id, SyntaxLaws.tm_dsubst_id in H.
  exact H.
Qed.

(** * A decoding on the right *)

(** Every line is Kan against a decoding of a term of type [TU j], by
    the symmetry of the predicate ([ckan_at_sym], NbeKanSelf.v). *)
Theorem ckan_line_el_r phi Gamma l j A t' : csem_has_ty phi Gamma t' (TU j) ->
  ckan_line phi Gamma l A (TEl t').
Proof.
  intros Ht delta tau rho tau' rho' G G' Hp Hs.
  pose proof (proj1 (proj1 Ht)) as HG.
  apply (ckan_at_sym _ _ _ _ _ _ G' G), (ckan_line_el _ _ _ _ _ _ Ht _ _ _ _ _ G' G Hp).
  intros sigma x; apply (csub_per_sym _ _ (csem_ctx_csctx _ _ _ HG (Hp sigma x)));
    [apply cereg_shift, G | apply cereg_shift, G' | apply Hs].
Qed.

(** A line is Kan against a right side whose head under the hypotheses
    is a decoding of a term of a universe at every substitution of
    dimensions, where the clause glues along the stages at every
    level. *)
Corollary ckan_line_head_el phi Gamma l A A' t' :
  ty_head_at phi A' = TEl t' -> cuniv_tm phi Gamma t' -> ckan_line phi Gamma l A A'.
Proof.
  intros Eh (j & Ht); apply ckan_line_head_r; rewrite Eh; apply (ckan_line_el_r _ _ _ j).
  pose proof (Ht dvar) as H; rewrite map_csubst_id, ContextLaws.dctx_id, SyntaxLaws.tm_dsubst_id in H.
  exact H.
Qed.
