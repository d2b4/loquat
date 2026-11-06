(** The semantic rules of C4's gluing family at the universes: the formation
    of a universe and of the decoding of a code, and the codes [cU], [cbool]
    and [cs1], which read, at every stage, a code whose decoding is a type with
    no environment. A term glued at a universe reads a code or a neutral code
    at the identity stage: the decoding of a code is glued by the universe's
    clause, and that of a neutral code is by [glu_ne], which reads it as its
    context's environment does. Part (n4d8a) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C4-SNe's CompRules.v and CompCodes.v
    (CartesianUniverses_SNe), whose [sty_El] and [stm_cbool] these restate.
    Departures: C4 has a hierarchy, so a code's decoding is glued at the
    universe's level, and the universe's own clause at any level above it; and
    C4's readback of a code is by [readback_code] at the universe's level.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingSemantic,
    CartesianUniverses.GluingConvParts, CartesianUniverses.GluingInversion,
    CartesianUniverses.GluingPiParts, CartesianUniverses.GluingS1Rules,
    CartesianUniverses.NbeRbEl,
    CartesianUniverses.NbeSemCodes, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat Lia.
From Loquat.CartesianUniverses Require Export GluingSemantic.
From Loquat.CartesianUniverses Require Import GluingConvParts GluingInversion GluingPiParts GluingS1Rules NbeRbEl NbeSemCodes.
Import ListNotations.

(** * Formation *)

Lemma tyof_U_self j rho delta Delta : wf_ctx [] Delta -> tyof (TU j) rho delta Delta (TU j).
Proof.
  intros HD; exists (TU j); split; [exists 1; reflexivity | split; [apply nt_U, HD | exists 1; reflexivity]].
Qed.

Lemma gsem_W_U phi Gamma j : gsem_ty phi Gamma (TU j).
Proof.
  apply (gsem_ty_intro _ _ _ (S j)); intros Delta tau rho delta (_ & _ & HD & _).
  eexists; eexists; split; [apply glu_univ; [lia | apply gty_same_refl | apply gtm_same_refl] | exact (tyof_U_self _ _ _ _ HD)].
Qed.

(** A computation related to itself at a universe reads a code or a neutral
    code at the identity stage. *)
Lemma cread_cper_univ j rho delta c c' : cper (TU j) rho delta c c' -> cread c dvar.
Proof.
  intros H; destruct (proj1 (cper_univ_iff j rho delta c c') H) as ((_ & _ & Hr) & _).
  destruct (Hr (fun n => n) dvar) as [(e & He & _) | (A & d & _ & _ & _ & Hk & _)].
  - right; exists e; exact He.
  - left; exists A, d; exact Hk.
Qed.

(** A term glued at a universe, at the identity stage, by that universe's clause. *)
Lemma gl_univ l j rho delta Gamma T u c : cereg rho -> creg c -> gl l (TU j) rho delta Gamma T u c ->
  j < l /\ guniv_tm (gels l) j rho delta Gamma T u c.
Proof.
  intros Gr Rc H; destruct (H dvar) as (P & E & D & He).
  rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in He.
  pose proof (glu_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ Gr) Gr (ceenv_shift_dvar _ Gr) (dcomp_id_l _) D) as D1.
  pose proof (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D1 Gr Rc (comp_eq_shift_dvar _ Rc) He) as He'.
  split; [inversion D1; subst; assumption |].
  apply (proj2 (glu_univ_inv _ _ _ _ _ _ _ D1)); exact He'.
Qed.

Theorem gsem_W_El phi Gamma a j : has_ty phi Gamma a (TU j) -> gsem_tm phi Gamma a (TU j) ->
  gsem_ty phi Gamma (TEl a).
Proof.
  intros Ha H; apply (gsem_ty_intro _ _ _ j); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & HD & Gr & _).
  destruct (H _ _ _ _ Hg) as (l & T & Hl).
  pose proof (cread_cper_univ _ _ _ _ _ (genv_tm_cper _ _ _ _ _ _ _ _ Ha Hg)) as Hc.
  destruct (gl_univ _ _ _ _ _ _ _ _ Gr (creg_eval a _ delta Gr) Hl) as (Hj & _ & _ & Hk & Hn).
  cbn [ty_dsubst ty_subst].
  destruct Hc as [(A1 & d1 & Hd) | (e & He)].
  - destruct (proj1 (gels_lt _ _ Hj _ _ _ _ _) (Hk _ _ Hd)) as (P & E & D & Hp).
    exists P, E; split; [eapply glu_el; [exact Hd | exact D] | exact Hp].
  - pose proof (W_El _ _ _ _ Ha) as W.
    pose proof (genv_ty_rel _ _ _ _ _ _ _ W Hg) as Rl.
    pose proof (crbty_ne_of _ _ _ _ Gr He) as Rd.
    do 2 eexists; split; [eapply glu_ne; [exact He | apply gty_same_refl | apply gtm_same_refl] |].
    exists (TEl (unlift e)); split; [exact Rd | split; [exact (Hn _ He) |]].
    exact (gty_rel_nbety _ _ _ _ _ _ Gr HD Rl Rd).
Qed.

(** * The closed codes *)

(** A closed code of a type with no environment, from what its type gives. *)
Lemma gsem_con phi Gamma t A l :
  ccon t A -> (forall tau delta, tm_subst tau (tm_dsubst delta t) = t) ->
  (forall Delta, wf_ctx [] Delta -> has_ty [] Delta t (TU l)) ->
  (forall Delta, wf_ctx [] Delta -> ty_eq [] Delta A (TEl t)) ->
  (forall Delta u, tm_eq [] Delta u t (TU l) -> nf_of Delta (TU l) u t) ->
  (forall rho delta, exists E, glu l A rho delta (tyof A rho delta) E) ->
  (forall rho delta Delta, wf_ctx [] Delta -> tyof A rho delta Delta A) ->
  (forall m r d r' d' n, readback m (TU l) r d (eval m t r' d') = Some n -> n = t) ->
  gsem_tm phi Gamma t (TU l).
Proof.
  intros Hc Hi Ht Hq Hnf Hg Hy Hr.
  apply (gsem_tm_intro _ _ _ _ (S l)); intros Delta tau rho delta Hgv.
  pose proof Hgv as (_ & _ & HD & Gr & _).
  eexists; eexists; split; [apply glu_univ; [lia | apply gty_same_refl | apply gtm_same_refl] |].
  cbn [ty_dsubst ty_subst]; rewrite Hi.
  split; [exact (conj (creg_eval _ _ _ Gr) (conj (Ht _ HD) (tyof_U_self _ _ _ _ HD))) | split; [| split]].
  - intros m n Hb; rewrite (Hr _ _ _ _ _ _ Hb).
    exact (Hnf _ _ (Typing.E_refl _ _ _ _ (Ht _ HD))).
  - intros A' d' Hk; rewrite (ccon_ccode _ _ _ _ _ _ _ Hc Hk).
    apply gels_lt; [lia |].
    destruct (Hg (ccode_env (ceval t rho delta) dvar) d') as (E & D).
    exists (tyof A (ccode_env (ceval t rho delta) dvar) d'), E; split; [exact D |].
    exact (tyof_conv _ _ _ _ _ _ (Hy _ _ _ HD) (Hq _ HD)).
  - intros e He; destruct (ccon_ne _ _ _ _ _ _ Hc He).
Qed.

Theorem gsem_T_cbool phi Gamma l : gsem_tm phi Gamma (cbool l) (TU l).
Proof.
  apply (gsem_con _ _ _ TBool); [apply ccon_cbool | reflexivity | | | | | | ].
  - intros Delta HD; apply T_cbool, HD.
  - intros Delta HD; apply TE_sym, TE_El_bool, HD.
  - intros Delta u Eq; apply nf_cbool, Eq.
  - intros rho delta; eexists; apply glu_bool; [apply gty_same_refl | apply gtm_same_refl].
  - intros rho delta Delta HD; apply tyof_bool_self, HD.
  - intros [| m] r d r' d' n Hb; [discriminate |]; destruct m; [discriminate |]; injection Hb as <-; reflexivity.
Qed.

Theorem gsem_T_cs1 phi Gamma l : gsem_tm phi Gamma (cs1 l) (TU l).
Proof.
  apply (gsem_con _ _ _ TS1); [apply ccon_cs1 | reflexivity | | | | | | ].
  - intros Delta HD; apply T_cs1, HD.
  - intros Delta HD; apply TE_sym, TE_El_s1, HD.
  - intros Delta u Eq; apply nf_cs1, Eq.
  - intros rho delta; eexists; apply glu_s1; [apply gty_same_refl | apply gtm_same_refl].
  - intros rho delta Delta HD; apply tyof_s1_self, HD.
  - intros [| m] r d r' d' n Hb; [discriminate |]; destruct m; [discriminate |]; injection Hb as <-; reflexivity.
Qed.

Theorem gsem_T_cU phi Gamma l j : j < l -> gsem_tm phi Gamma (cU l j) (TU l).
Proof.
  intros Hj; apply (gsem_con _ _ _ (TU j)); [apply ccon_cU | reflexivity | | | | | | ].
  - intros Delta HD; apply T_cU; [exact HD | exact Hj].
  - intros Delta HD; apply TE_sym, TE_El_U; [exact HD | exact Hj].
  - intros Delta u Eq; apply nf_cU, Eq.
  - intros rho delta; eexists; apply glu_univ; [exact Hj | apply gty_same_refl | apply gtm_same_refl].
  - intros rho delta Delta HD; apply tyof_U_self, HD.
  - intros [| m] r d r' d' n Hb; [discriminate |]; destruct m; [discriminate |]; injection Hb as <-; reflexivity.
Qed.

(** * Examples *)

(** The decoding of the code of [bool] is a glued type at the empty context. *)
Example gsem_El_bool : gsem_ty [] [] (TEl (cbool 0)).
Proof. exact (gsem_W_El _ _ _ 0 (T_cbool _ _ _ (C_nil _)) (gsem_T_cbool _ _ _)). Qed.
