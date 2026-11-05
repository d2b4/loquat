(** The semantic rules of C4's completeness model for the code of Glue
    types (C4's Norm, part (n3d8f4), docs/plans/c4-norm.md): codes whose
    cofibrations entail each other, whose parts are equal at a universe
    under the cofibration with equal equivalences, and whose bases are
    equal at the universe are equal there (Typing.v's [E_cglue]); such
    a code decodes to the Glue type of the decodings ([TE_El_glue]);
    its lift is the code of the lifted part and base ([E_lift_glue]);
    and where its cofibration holds it equals its part ([E_cglue_face],
    part (n3d8g7c4a2b3)) (NbeSemJudg.v states the judgments).
    Since part (n3d8g7c5b2b2b) the rules take the codes' Kan clauses
    as hypotheses ([csem_kan], NbeSemJudg.v).

    Source: Written here. C3 (CartesianCircle) has no universes. Since
    the code evaluates as its part where its cofibration holds
    (Evaluation.v), the congruence is NbeGlueCodes.v's [urel_cglue],
    from the parts' relation there and the Glue type of the decodings
    off it ([csem_ty_lvl_glue], NbeSemGlueTy.v), with the code read
    back at the universe as Evaluation.v reads it: where its
    cofibration holds, as its part, and off it, as its base with the
    cofibration's canonical form and placeholders (part
    (n3d8g7c4a2b2)). The decoding unfolds the Glue type to the part's
    decoding on the cofibration and inverts [teq_] at the code read
    off it; the lift is cofinal with the code of the lifted parts
    ([ccof_clift_cglue]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Decision,
    CartesianInterval.Instances, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, CartesianInterval.FacesCanon,
    CartesianUniverses.NbeSemLiftCodes,
    CartesianUniverses.NbeSemCodesPath, CartesianUniverses.NbeSemGlueTy,
    CartesianUniverses.NbeGlueCodes, CartesianUniverses.NbeReflectU,
    CartesianUniverses.NbeElCof, CartesianUniverses.NbeCofLevels,
    CartesianUniverses.NbeNeApp, CartesianUniverses.NbePerUnfold,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.NbeSemClift,
    CartesianUniverses.Equivalences, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision InstanceLaws StageDecisions.
From Loquat.CartesianInterval Require Instances FacesCanon.
From Loquat.CartesianUniverses Require Export NbeSemLiftCodes.
From Loquat.CartesianUniverses Require Import Equivalences NbeSemCodesPath NbeSemGlueTy NbeGlueCodes
  NbeReflectU NbeElCof NbeCofLevels NbeNeApp NbePerUnfold NbeSubstWk NbeSemClift.
Import ListNotations.

(** * The readback of codes of Glue types *)

Lemma rb_cglue n l c T f B rho delta : readback_code (S n) l (TGlue c T f B) rho delta =
  if decide [] (csubst delta c) then readback_code n l T rho delta
  else
    match readback_code n l B rho delta with
    | Some b => Some (cglue (FacesCanon.ccanon (csubst delta c)) (cbool l) abort b)
    | None => None
    end.
Proof. reflexivity. Qed.

(** On its cofibration, a code of a Glue type reads back as its part
    ([E_cglue_face]), whose value it takes. *)
Lemma urb_cglue_on j c t f b rho delta ta : cereg rho ->
  decide [] (csubst (dcomp dvar delta) c) = true ->
  urb j (ceval t rho delta) ta -> urb j (ceval (cglue c t f b) rho delta) ta.
Proof.
  intros G Ed H; apply (urb_at j (ceval t rho delta)); [exact (creg_mono _ (creg_cglue c t f b rho delta G)) | | exact H].
  intros m; exists (S m); unfold ceval; rewrite eval_cglue; cbv beta; rewrite Ed.
  apply eval_le; [lia |]; intros k; apply (cereg_mono _ G); lia.
Qed.

(** Off its cofibration, a code of a Glue type reads back from its
    base's readback alone, with the cofibration's canonical form and
    placeholders. *)
Lemma urb_cglue_off j c t f b rho delta tb : cereg rho ->
  decide [] (csubst (dcomp dvar delta) c) = false ->
  urb j (ceval b (cenv_shift dvar rho) (dcomp dvar delta)) tb ->
  urb j (ceval (cglue c t f b) rho delta) (cglue (FacesCanon.ccanon (csubst (dcomp dvar delta) c)) (cbool j) abort tb).
Proof.
  intros G Ed (n & Hb); exists (S (S (S n))).
  unfold ceval; rewrite eval_cglue; cbn [readback]; rewrite Ed.
  unfold vcode; rewrite rb_cglue, Ed; cbn [readback_code].
  set (r := venv dvar (cat rho (S (S (S n))))).
  assert (Hr : env_le (venv dvar (cat rho n)) r)
    by (apply env_le_venv; intros i; apply (cereg_mono _ G); lia).
  rewrite (readback_univ_any n j r (dcomp dvar delta) (fun _ => vbot) dvar).
  rewrite (readback_le n n (TU j) _ _ _ _ _ (eval n b r (dcomp dvar delta)) _ ltac:(lia)
             (env_le_refl _) (seq_refl _) (fun s => eval_le n n b _ _ _ s ltac:(lia) Hr) Hb).
  reflexivity.
Qed.

(** Codes of Glue types whose cofibrations entail each other, whose
    parts are equal at a universe under the cofibration, and whose
    bases are equal there read back alike. *)
Lemma urb_cglue phi Gamma l c c' t t' f f' b b' :
  entails (c :: phi) c' -> entails (c' :: phi) c ->
  csem_tm_eq (c :: phi) Gamma t t' (TU l) -> csem_tm_eq phi Gamma b b' (TU l) ->
  forall delta tau rho tau' rho', Instances.sat delta phi -> cereg rho -> cereg rho' ->
    csub_per Gamma delta tau rho tau' rho' -> exists u,
    urb l (ceval (tm_subst tau (cglue c t f b)) rho delta) u /\
    urb l (ceval (tm_subst tau' (cglue c' t' f' b')) rho' delta) u.
Proof.
  intros Hc Hc' (_ & Ht) ((HG & _) & Hb) delta tau rho tau' rho' Hs G G' E.
  pose proof (Instances.sat_comp _ dvar _ Hs) as Hs1.
  pose proof (cereg_shift dvar _ G) as G1; pose proof (cereg_shift dvar _ G') as G1'.
  pose proof (csem_shift _ _ _ _ _ _ _ dvar HG Hs G G' E) as E1.
  pose proof (Hb _ _ _ _ _ Hs1 G1 G1' E1) as U; apply cper_univ_iff in U.
  destruct U as ((C & C' & _) & U & _); destruct (urb_rel_id _ _ _ C C' U) as (tb & Tb & Tb').
  pose proof (decide_entails_iff phi c c' _ Hs1 Hc Hc') as D0.
  cbn [tm_subst]; destruct (decide [] (csubst (dcomp dvar delta) c)) eqn:Ed.
  - assert (Ed0 : decide [] (csubst delta c) = true)
      by (rewrite <- Ed; f_equal; apply csubst_seq, seq_sym, dcomp_id_l).
    pose proof (Ht _ _ _ _ _ (Instances.sat_cons _ _ _ Hs (decide_sound _ _ Ed0)) G G' E) as V.
    apply cper_univ_iff in V; destruct V as ((D & D' & _) & V & _).
    destruct (urb_rel_id _ _ _ D D' V) as (ta & Ta & Ta').
    exists ta; split; apply urb_cglue_on; try assumption.
    exact (eq_trans (eq_sym D0) Ed).
  - exists (cglue (FacesCanon.ccanon (csubst (dcomp dvar delta) c)) (cbool l) abort tb); split;
      [apply urb_cglue_off; assumption |].
    assert (Ds : forall sigma, decide [] (csubst (dcomp sigma (dcomp dvar delta)) c)
                               = decide [] (csubst (dcomp sigma (dcomp dvar delta)) c'))
      by (intros sigma; exact (decide_entails_iff phi c c' _ (Instances.sat_comp _ sigma _ Hs1) Hc Hc')).
    rewrite (FacesCanon.ccanon_agree _ _ _ _ Ds); apply urb_cglue_off; [exact G' | exact (eq_trans (eq_sym D0) Ed) | exact Tb'].
Qed.

(** * The rules *)

Lemma csem_cglue phi Gamma l c c' t t' f f' b b' :
  entails (c :: phi) c' -> entails (c' :: phi) c ->
  csem_tm_eq (c :: phi) Gamma t t' (TU l) ->
  csem_tm_eq (c :: phi) Gamma f f' (equiv (TEl t) (TEl b)) ->
  csem_tm_eq phi Gamma b b' (TU l) -> csem_kan phi Gamma l (cglue c t f b) -> csem_kan phi Gamma l (cglue c' t' f' b') ->
  csem_tm_eq phi Gamma (cglue c t f b) (cglue c' t' f' b') (TU l).
Proof.
  intros Hc Hc' Ht Hf Hb K K'; pose proof (proj1 (proj1 Hb)) as HG.
  pose proof (csem_ty_lvl_glue _ _ _ _ _ _ _ _ _ _ _ _ Hc Hc' HG (csem_el_lvl _ _ _ _ _ Ht) Hf
                (csem_el_lvl _ _ _ _ _ Hb)) as HA.
  rewrite Nat.max_id in HA.
  pose proof (csem_urb_rel _ _ _ _ _ HG (urb_cglue phi Gamma l c c' t t' f f' b b' Hc Hc' Ht Hb)) as HU.
  split; [apply csem_univ, HG |].
  intros delta tau rho tau' rho' Hs G G' E; cbn [ty_subst tm_subst].
  apply (proj2 (cper_univ_iff _ _ _ _ _)).
  apply (urel_cglue l c c' _ _ _ _ _ _ rho rho' delta G G').
  - intros sigma; exact (decide_entails_iff phi c c' _ (Instances.sat_comp _ sigma _ Hs) Hc Hc').
  - intros xi sigma Ds.
    destruct (csem_kripke _ _ _ _ _ _ _ xi sigma HG Hs G G' E) as (Hs' & G3 & G3' & E3).
    exact (proj1 (cper_univ_iff _ _ _ _ _)
             (proj2 Ht _ _ _ _ _ (Instances.sat_cons _ _ _ Hs' (decide_sound _ _ Ds)) G3 G3' E3)).
  - intros xi sigma.
    destruct (csem_kripke _ _ _ _ _ _ _ xi sigma HG Hs G G' E) as (Hs' & G3 & G3' & E3).
    exact (HA _ _ _ _ _ Hs' G3 G3' E3).
  - exact (HU _ _ _ _ _ Hs G G' E).
  - exact (K _ _ _ _ _ Hs G G' E).
  - exact (K' _ _ _ _ _ Hs G' G (csub_per_sym _ _ (csem_ctx_csctx _ _ _ HG Hs) _ _ _ _ G G' E)).
Qed.

(** A code of a Glue type decodes to the Glue type of the decodings:
    on its cofibration, to its part's decoding, which the Glue type
    unfolds to, and off it, to the Glue type it reads. *)
Corollary csem_el_glue phi Gamma l c t f b : csem_has_ty phi Gamma (cglue c t f b) (TU l) ->
  csem_ty_eq phi Gamma (TEl (cglue c t f b)) (TGlue c (TEl t) f (TEl b)).
Proof.
  intros ((HG & _) & H); split; [exact HG |]; exists l.
  intros delta tau rho tau' rho' Hs G G' E; cbn [ty_subst].
  pose proof (proj1 (cper_univ_iff _ _ _ _ _) (H _ _ _ _ _ Hs G G' E)) as U; cbn [tm_subst] in U.
  destruct (teq_decode_urel l _ _ _ _ _ _ G G' U) as (R & D).
  pose proof (creg_cglue c (tm_subst tau' t) (tm_subst tau' f) (tm_subst tau' b) rho' delta G') as CX'.
  destruct (teq_sym_lvl _ _ _ _ _ _ _ _ D (cereg_mono _ G) (cereg_mono _ G')) as (Ds & _).
  exists R; destruct (decide [] (csubst (dcomp dvar delta) c)) eqn:Ed.
  - assert (Ed0 : decide [] (csubst delta c) = true)
      by (rewrite <- Ed; f_equal; apply csubst_seq, seq_sym, dcomp_id_l).
    pose proof (creg_eval (tm_subst tau' t) _ delta G') as CT'.
    assert (F : ccof (ceval (tm_subst tau' t) rho' delta)
                  (ceval (cglue c (tm_subst tau' t) (tm_subst tau' f) (tm_subst tau' b)) rho' delta)).
    { refine (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ CT'))) _).
      refine (ccof_trans _ _ _ (ccof_sym _ _ (ccof_cglue_on c _ _ _ rho' delta G' dvar Ed)) _).
      exact (ccof_comp_eq _ _ (comp_eq_shift_dvar _ CX')). }
    pose proof (teq_el_cof l (uels l) (fun i _ => uels_creg l i) (fun i Hi => proj2 (uels_laws l i Hi))
                  (fun i Hi => uels_cof l i Hi) _ _ _ _ _ _ _ Ds G' G _ _ _ G' F) as D1.
    destruct (teq_sym_lvl _ _ _ _ _ _ _ _ D1 (cereg_mono _ G') (cereg_mono _ G)) as (D2 & _).
    exact (teq_glue_r_any l (uels l) _ _ _ _ _ _ _ D2 (cereg_mono _ G) _ _ _ Ed0).
  - pose proof (teq_el_inv l _ _ _ _ _ _ _ _ _ G' Ds (ccode_cglue_off c _ _ _ rho' delta dvar Ed)) as D1.
    destruct (teq_sym_lvl _ _ _ _ _ _ _ _ D1 (cereg_mono _ (cereg_code _ dvar CX')) (cereg_mono _ G))
      as (D2 & _).
    pose proof (proj1 (teq_cof_lvl _ _ _ _ _ _ _ _ D2 G (cereg_code _ dvar CX')) _ _ G (cereg_shift dvar _ G')
                  (cenv_cof_refl _) (cenv_cof_cglue_off c _ _ _ rho' delta G' dvar Ed)) as D3.
    exact (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D3 G (cereg_shift dvar _ G')) _ _ _ _ G G'
             (ceenv_refl _) (seq_refl _) (ceenv_shift_dvar _ G') (dcomp_id_l delta)).
Qed.

(** The lift of a code of a Glue type is the code of the lifted part
    and base: the lift's relation at the universe above, moved along
    [ccof_clift_cglue]. *)
Lemma csem_lift_glue phi Gamma l c t f b : csem_has_ty phi Gamma b (TU l) ->
  csem_has_ty (c :: phi) Gamma t (TU l) -> csem_has_ty (c :: phi) Gamma f (equiv (TEl t) (TEl b)) ->
  csem_kan phi Gamma l (cglue c t f b) -> csem_kan phi Gamma (S l) (clift (cglue c t f b)) ->
  csem_tm_eq phi Gamma (clift (cglue c t f b)) (cglue c (clift t) f (clift b)) (TU (S l)).
Proof.
  intros Hb Ht Hf K K1.
  assert (H : csem_has_ty phi Gamma (cglue c t f b) (TU l))
    by (apply csem_cglue; first [apply entails_head | assumption]).
  destruct (csem_clift _ _ _ _ _ H K1 K1) as (HU & H1); split; [exact HU |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (H1 _ _ _ _ _ Hs G G' E) as P; cbn [tm_subst] in P |- *.
  refine (cper_ccof _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G') (ccof_refl _) _ P).
  apply ccof_clift_cglue, G'.
Qed.

(** Where its cofibration holds, a code of a Glue type equals its part
    at the universe ([E_cglue_face]): it evaluates as its part at every
    stage, so cofinally with it. *)
Theorem csem_cglue_face phi Gamma l c t f b : csem_has_ty phi Gamma b (TU l) ->
  csem_has_ty (c :: phi) Gamma t (TU l) -> csem_has_ty (c :: phi) Gamma f (equiv (TEl t) (TEl b)) ->
  entails phi c -> csem_tm_eq phi Gamma (cglue c t f b) t (TU l).
Proof.
  intros ((HG & _) & _) (_ & Ht) _ Hc; split; [apply csem_univ, HG |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (Ht _ _ _ _ _ (Instances.sat_cons _ _ _ Hs (Instances.sat_entails _ _ _ Hs Hc)) G G' E) as P.
  cbn [tm_subst ty_subst] in P |- *.
  assert (Ed : decide [] (csubst (dcomp dvar delta) c) = true)
    by exact (decide_complete _ _ (Instances.sat_entails _ _ _ (Instances.sat_comp _ dvar _ Hs) Hc)).
  pose proof (creg_eval (tm_subst tau t) _ delta G) as CT.
  pose proof (creg_cglue c (tm_subst tau t) (tm_subst tau f) (tm_subst tau b) rho delta G) as CX.
  refine (cper_ccof _ _ _ _ _ _ _ G CX (creg_eval _ _ _ G') _ (ccof_refl _) P).
  refine (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ CT))) _).
  refine (ccof_trans _ _ _ (ccof_sym _ _ (ccof_cglue_on c _ _ _ rho delta G dvar Ed)) _).
  exact (ccof_comp_eq _ _ (comp_eq_shift_dvar _ CX)).
Qed.

(** * Examples *)

(** In the empty context, the code of a Glue type at a cofibration
    that never holds, over the code of [bool], has the type [TU 0],
    given the Kan clauses of the codes, and decodes to the Glue type of
    the decodings. *)
Example csem_cglue_never : csem_kan [] [] 0 (cbool 0) -> csem_kan [] [] 0 (cglue (ceq d0 d1) (cbool 0) abort (cbool 0)) ->
  csem_has_ty [] [] (cglue (ceq d0 d1) (cbool 0) abort (cbool 0)) (TU 0) /\
  csem_ty_eq [] [] (TEl (cglue (ceq d0 d1) (cbool 0) abort (cbool 0)))
    (TGlue (ceq d0 d1) (TEl (cbool 0)) abort (TEl (cbool 0))).
Proof.
  intros K0 K; assert (Hb : entails [ceq d0 d1] cbot)
    by (apply (entails_bot01 _ d0); [apply Entailment.E_refl | apply entails_head]).
  assert (H : csem_has_ty [] [] (cglue (ceq d0 d1) (cbool 0) abort (cbool 0)) (TU 0)).
  { apply csem_cglue; first [apply entails_head | exact K | apply csem_cbool; [exact I | exact K0]
                            | apply csem_tm_absurd]; first [exact Hb | apply csem_ctx_nil]. }
  split; [exact H | apply (csem_el_glue _ _ 0), H].
Qed.
