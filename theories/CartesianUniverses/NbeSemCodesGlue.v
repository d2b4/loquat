(** The semantic rules of C4's completeness model for the code of Glue
    types (C4's Norm, part (n3d8f4), docs/plans/c4-norm.md): codes whose
    cofibrations entail each other, whose parts are equal at a universe
    under the cofibration with equal equivalences, and whose bases are
    equal at the universe are equal there (Typing.v's [E_cglue]); such
    a code decodes to the Glue type of the decodings ([TE_El_glue]);
    and its lift is the code of the lifted part and base
    ([E_lift_glue]) (NbeSemJudg.v states the judgments).

    Source: Written here. C3 (CartesianCircle) has no universes. As
    NbeSemCodesPi.v and NbeSemCodesPath.v do for the codes of [Π], [Σ]
    and paths, the congruence is NbeSemCodesPi.v's [csem_code_lvl], at
    the Glue type of the decodings ([csem_ty_lvl_glue], NbeSemGlueTy.v),
    with the code read back at the universe as Evaluation.v reads it:
    its base, and, where its cofibration holds, its part, or else the
    cofibration's canonical form with placeholders. The decoding is
    NbeSemElCodes.v's [csem_el_code], and the lift NbeSemLiftCodes.v's
    [csem_clift_ccon].

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Decision,
    CartesianInterval.Instances, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, CartesianInterval.FacesCanon,
    CartesianUniverses.NbeSemLiftCodes,
    CartesianUniverses.NbeSemCodesPath, CartesianUniverses.NbeSemGlueTy,
    CartesianUniverses.Equivalences, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision InstanceLaws StageDecisions.
From Loquat.CartesianInterval Require Instances FacesCanon.
From Loquat.CartesianUniverses Require Export NbeSemLiftCodes.
From Loquat.CartesianUniverses Require Import Equivalences NbeSemCodesPath NbeSemGlueTy.
Import ListNotations.

(** * The readback of codes of Glue types *)

Lemma eval_cglue n c t f b rho delta :
  eval (S n) (cglue c t f b) rho delta = vcode (TGlue c (TEl t) f (TEl b)) rho delta.
Proof. reflexivity. Qed.

Lemma rb_cglue n l c T f B rho delta : readback_code (S n) l (TGlue c T f B) rho delta =
  match readback_code n l B rho delta with
  | Some b =>
      if decide [] (csubst delta c) then
        match readback_code n l T rho delta with
        | Some t => Some (cglue ctop t abort b)
        | None => None
        end
      else Some (cglue (FacesCanon.ccanon (csubst delta c)) (cbool l) abort b)
  | None => None
  end.
Proof. reflexivity. Qed.

Lemma urb_cglue_on j c t f b rho delta ta tb : cereg rho ->
  decide [] (csubst (dcomp dvar delta) c) = true ->
  urb j (ceval t (cenv_shift dvar rho) (dcomp dvar delta)) ta ->
  urb j (ceval b (cenv_shift dvar rho) (dcomp dvar delta)) tb ->
  urb j (ceval (cglue c t f b) rho delta) (cglue ctop ta abort tb).
Proof.
  intros G Ed (ma & Ha) (mb & Hb); exists (S (S (S (Nat.max ma mb)))).
  set (n := Nat.max ma mb).
  change (readback (S (S (S n))) (TU j) (fun _ => vbot) dvar
            (vcode (TGlue c (TEl t) f (TEl b)) (cat rho (S (S (S n)))) delta) = Some (cglue ctop ta abort tb)).
  cbn [readback]; unfold vcode; rewrite rb_cglue; cbn [readback_code].
  set (r := venv dvar (cat rho (S (S (S n))))).
  assert (Hr : forall m, m <= n -> env_le (venv dvar (cat rho m)) r)
    by (intros m Hm; apply env_le_venv; intros i; apply (cereg_mono _ G); lia).
  rewrite !(readback_univ_any n j r (dcomp dvar delta) (fun _ => vbot) dvar).
  rewrite (readback_le mb n (TU j) _ _ _ _ _ (eval n b r (dcomp dvar delta)) _ ltac:(lia)
             (env_le_refl _) (seq_refl _) (fun s => eval_le mb n b _ _ _ s ltac:(lia) (Hr mb ltac:(lia))) Hb).
  rewrite Ed.
  rewrite (readback_le ma n (TU j) _ _ _ _ _ (eval n t r (dcomp dvar delta)) _ ltac:(lia)
             (env_le_refl _) (seq_refl _) (fun s => eval_le ma n t _ _ _ s ltac:(lia) (Hr ma ltac:(lia))) Ha).
  reflexivity.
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
  change (readback (S (S (S n))) (TU j) (fun _ => vbot) dvar
            (vcode (TGlue c (TEl t) f (TEl b)) (cat rho (S (S (S n)))) delta)
          = Some (cglue (FacesCanon.ccanon (csubst (dcomp dvar delta) c)) (cbool j) abort tb)).
  cbn [readback]; unfold vcode; rewrite rb_cglue; cbn [readback_code].
  set (r := venv dvar (cat rho (S (S (S n))))).
  assert (Hr : env_le (venv dvar (cat rho n)) r)
    by (apply env_le_venv; intros i; apply (cereg_mono _ G); lia).
  rewrite (readback_univ_any n j r (dcomp dvar delta) (fun _ => vbot) dvar).
  rewrite (readback_le n n (TU j) _ _ _ _ _ (eval n b r (dcomp dvar delta)) _ ltac:(lia)
             (env_le_refl _) (seq_refl _) (fun s => eval_le n n b _ _ _ s ltac:(lia) Hr) Hb).
  rewrite Ed; reflexivity.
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
  - pose proof (Ht _ _ _ _ _ (Instances.sat_cons _ _ _ Hs1 (decide_sound _ _ Ed)) G1 G1' E1) as V.
    apply cper_univ_iff in V; destruct V as ((D & D' & _) & V & _).
    destruct (urb_rel_id _ _ _ D D' V) as (ta & Ta & Ta').
    exists (cglue ctop ta abort tb); split; apply urb_cglue_on; try assumption.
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
  csem_tm_eq phi Gamma b b' (TU l) ->
  csem_tm_eq phi Gamma (cglue c t f b) (cglue c' t' f' b') (TU l).
Proof.
  intros Hc Hc' Ht Hf Hb; pose proof (proj1 (proj1 Hb)) as HG.
  apply (csem_code_lvl _ _ _ _ _ (TGlue c (TEl t) f (TEl b)) (TGlue c' (TEl t') f' (TEl b')) HG);
    [intros tau n rho delta; reflexivity | intros tau n rho delta; reflexivity | |].
  - pose proof (csem_ty_lvl_glue _ _ _ _ _ _ _ _ _ _ _ _ Hc Hc' HG (csem_el_lvl _ _ _ _ _ Ht) Hf
                  (csem_el_lvl _ _ _ _ _ Hb)) as H.
    rewrite Nat.max_id in H; exact H.
  - exact (csem_urb_rel _ _ _ _ _ HG (urb_cglue _ _ _ _ _ _ _ _ _ _ _ Hc Hc' Ht Hb)).
Qed.

Corollary csem_el_glue phi Gamma l c t f b : csem_has_ty phi Gamma (cglue c t f b) (TU l) ->
  csem_ty_eq phi Gamma (TEl (cglue c t f b)) (TGlue c (TEl t) f (TEl b)).
Proof. intros H; apply (csem_el_code _ _ _ _ l H); intros tau n rho delta; reflexivity. Qed.

Lemma csem_lift_glue phi Gamma l c t f b : csem_has_ty phi Gamma b (TU l) ->
  csem_has_ty (c :: phi) Gamma t (TU l) -> csem_has_ty (c :: phi) Gamma f (equiv (TEl t) (TEl b)) ->
  csem_tm_eq phi Gamma (clift (cglue c t f b)) (cglue c (clift t) f (clift b)) (TU (S l)).
Proof.
  intros Hb Ht Hf; apply (csem_clift_ccon _ _ _ _ (TGlue c (TEl t) f (TEl b)));
    [apply csem_cglue; first [apply entails_head | assumption]
    | intros tau n rho delta; reflexivity | intros tau n rho delta; reflexivity].
Qed.

(** * Examples *)

(** In the empty context, the code of a Glue type at a cofibration
    that never holds, over the code of [bool], has the type [TU 0],
    and decodes to the Glue type of the decodings. *)
Example csem_cglue_never :
  csem_has_ty [] [] (cglue (ceq d0 d1) (cbool 0) abort (cbool 0)) (TU 0) /\
  csem_ty_eq [] [] (TEl (cglue (ceq d0 d1) (cbool 0) abort (cbool 0)))
    (TGlue (ceq d0 d1) (TEl (cbool 0)) abort (TEl (cbool 0))).
Proof.
  assert (Hb : entails [ceq d0 d1] cbot)
    by (apply (entails_bot01 _ d0); [apply Entailment.E_refl | apply entails_head]).
  assert (H : csem_has_ty [] [] (cglue (ceq d0 d1) (cbool 0) abort (cbool 0)) (TU 0)).
  { apply csem_cglue; first [apply entails_head | apply csem_cbool; exact I | apply csem_tm_absurd];
      first [exact Hb | apply csem_ctx_nil]. }
  split; [exact H | apply (csem_el_glue _ _ 0), H].
Qed.
