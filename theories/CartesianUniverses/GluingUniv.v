(** The semantic rules of C4's gluing family at the universes: the formation
    of a universe and of the decoding of a code, what a code whose decoding is
    a glued type asks ([gsem_code]), and the codes [cU], [cbool] and [cs1]. A term glued at a universe reads a code or a neutral code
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

    License: MIT. *)

From Stdlib Require Import List PeanoNat Lia.
From Loquat.CartesianUniverses Require Export GluingSemantic.
From Loquat.CartesianUniverses Require Import GluingAgreeFamily GluingConv GluingConvParts GluingInversion GluingPiParts GluingS1Rules GluingTeq NbeRbEl NbeSemCodes NbeSemCodesPi NbeSemElCodes
  NbeRegularRead.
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
  intros Gr Rc H; destruct (gl_id _ _ _ _ _ _ _ _ Gr Rc H) as (P & E & D & He).
  split; [inversion D; subst; assumption |].
  apply (proj2 (glu_univ_inv _ _ _ _ _ _ _ D)); exact He.
Qed.

(** The decoding of a code is a type at the code's universe's level. *)
Lemma gsem_el_at phi Gamma a j : has_ty phi Gamma a (TU j) -> gsem_tm phi Gamma a (TU j) ->
  forall Delta tau rho delta, genv phi Gamma Delta tau rho delta ->
    gty j (TEl a) rho delta Delta (ty_subst tau (ty_dsubst delta (TEl a))).
Proof.
  intros Ha H; apply gty_of_at; intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & _ & Gr & _).
  destruct (H _ _ _ _ Hg) as (l & T & Hl).
  pose proof (cread_cper_univ _ _ _ _ _ (genv_tm_cper _ _ _ _ _ _ _ _ Ha Hg)) as Hc.
  destruct (gl_univ _ _ _ _ _ _ _ _ Gr (creg_eval a _ delta Gr) Hl) as (Hj & _ & _ & Hk & Hn).
  cbn [ty_dsubst ty_subst].
  destruct Hc as [(A1 & d1 & Hd) | (e & He)].
  - destruct (proj1 (gels_lt _ _ Hj _ _ _ _ _) (Hk _ _ Hd)) as (P & E & D & Hp).
    exists P, E; split; [eapply glu_el; [exact Hd | exact D] | exact Hp].
  - pose proof (W_El _ _ _ _ Ha) as W.
    pose proof (crbty_ne_of _ _ _ _ Gr He) as Rd.
    do 2 eexists; split; [eapply glu_ne; [exact He | apply gty_same_refl | apply gtm_same_refl] |].
    exists (TEl (unlift e)); split; [exact Rd | split; [exact (Hn _ He) |]].
    exact (genv_nbety _ _ _ _ _ _ _ _ W Hg Rd).
Qed.

Theorem gsem_W_El phi Gamma a j : has_ty phi Gamma a (TU j) -> gsem_tm phi Gamma a (TU j) ->
  gsem_ty phi Gamma (TEl a).
Proof. intros Ha H; exists j; exact (gsem_el_at _ _ _ _ Ha H). Qed.

(** * The codes *)

(** A computation reading one code at the identity stage, whose decoding is a
    glued type there, given that it reads back to a normal form of its term. The
    code's decoding is glued at the universe's level, by the universe's relation
    at it, and agrees with the glued type there. *)
Lemma gcode_univ_at l k c A rho delta Delta u : cereg rho ->
  gbase (TU l) rho delta Delta (TU l) u c -> cper (TU l) rho delta c c ->
  ccode c dvar A (dcomp dvar delta) ->
  (forall A1 d1, ccode c dvar A1 d1 -> A1 = A /\ d1 = dcomp dvar delta) ->
  cenv_cof (ccode_env c dvar) (cenv_shift dvar rho) ->
  gty k A rho delta Delta (TEl u) ->
  (forall m n, readback m (TU l) (cat rho m) delta (c m) = Some n -> nf_of Delta (TU l) u n) ->
  guniv_tm (gels (S l)) l rho delta Delta (TU l) u c.
Proof.
  intros Gr Hb Pc K Hq Hcof Iu Hn; pose proof (proj1 Hb) as Rc.
  split; [exact Hb | split; [exact Hn | split]].
  - intros A' d' Hk; destruct (Hq _ _ Hk) as (-> & ->).
    apply gels_lt; [lia |].
    pose proof (proj1 (cper_univ_iff _ _ _ _ _) Pc) as Hu.
    destruct (urel_code_at _ _ _ _ _ _ Gr (ex_intro _ _ (ex_intro _ _ K)) Hq Hcof Hu) as (A1 & d1 & R & K1 & D).
    destruct (Hq _ _ K1) as (-> & ->).
    assert (Ge : cereg (ccode_env c dvar)) by exact (cereg_code _ _ Rc).
    destruct (glu_of_teq _ _ _ _ _ _ _ _ D Ge Gr) as (P & E & D0).
    destruct (gty_at _ _ _ _ _ _ Gr Iu) as (P1 & E1 & D1 & Hp).
    exists P, E; split; [exact D0 |].
    exact (proj2 (proj1 (glu_agree (max l k) _ _ _ _ _ _ _ _ _ _ _ (teq_cumu_max_l _ k _ _ _ _ _ _ _ D) Ge Gr
      (glu_cumu l _ _ _ _ _ _ (Nat.le_max_l l k) D0) (glu_cumu k _ _ _ _ _ _ (Nat.le_max_r l k) D1)) _ _) Hp).
  - intros e He; destruct (ccne_ccode _ _ _ _ _ (creg_mono _ Rc) He K).
Qed.

(** A code whose decoding is a glued type, given that it reads back to a normal
    form of its instance. *)
Lemma gsem_code phi Gamma t A l :
  ccon t A -> has_ty phi Gamma t (TU l) -> gsem_ty phi Gamma A -> ty_eq phi Gamma A (TEl t) ->
  (forall Delta tau rho delta, genv phi Gamma Delta tau rho delta -> forall m n,
     readback m (TU l) (cat rho m) delta (ceval t rho delta m) = Some n ->
     nf_of Delta (TU l) (tm_subst tau (tm_dsubst delta t)) n) ->
  gsem_tm phi Gamma t (TU l).
Proof.
  intros Hc Ht (k & IA) Ee Hn.
  apply (gsem_tm_intro _ _ _ _ (S l)); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & HD & Gr & _).
  pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ Ht) as Ti; cbn [ty_dsubst ty_subst] in Ti.
  eexists; eexists; split; [apply glu_univ; [lia | apply gty_same_refl | apply gtm_same_refl] |].
  cbn [ty_dsubst ty_subst].
  pose proof (genv_ty_eq _ _ _ _ _ _ Hg _ _ Ee) as Ei; cbn [ty_dsubst ty_subst] in Ei.
  destruct (ccon_read _ _ rho delta dvar Hc) as (A1 & d1 & K).
  destruct (ccon_ccode_eq _ _ _ _ _ _ _ Hc K) as (-> & ->).
  exact (gcode_univ_at _ k _ _ _ _ _ _ Gr (conj (creg_eval _ _ _ Gr) (conj Ti (tyof_U_self _ _ _ _ HD)))
    (genv_tm_cper _ _ _ _ _ _ _ _ Ht Hg) K (fun A1 d1 => ccon_ccode_eq _ _ _ _ _ _ _ Hc)
    (cenv_cof_ccon _ _ _ _ _ Gr Hc) (gty_conv _ _ _ _ _ _ _ Gr (IA _ _ _ _ Hg) Ei) (Hn _ _ _ _ Hg)).
Qed.

(** A code's reading at a closure, and that it is a normal form of its instance. *)
Definition gcode_nf l t rho delta Gamma u : Prop :=
  exists n, urb l (ceval t rho delta) n /\ nf_of Gamma (TU l) u n.

(** A term glued at a universe reads back there, as a normal form of it. *)
Lemma gl_gcode_nf k l t rho delta E D Gamma T u : cereg E -> cereg rho ->
  gl k (TU l) E D Gamma T u (ceval t rho delta) -> cper (TU l) rho delta (ceval t rho delta) (ceval t rho delta) ->
  gcode_nf l t rho delta Gamma u.
Proof.
  intros GE Gr Gl Pc.
  pose proof (proj1 (cper_univ_iff _ _ _ _ _) Pc) as ((C & _ & _) & U & _).
  destruct (urb_rel_id _ _ _ C C U) as (n & (m & Hm) & _).
  destruct (gl_univ _ _ _ _ _ _ _ _ GE (creg_eval _ _ _ Gr) Gl) as (_ & _ & Hr & _ & _).
  exists n; split; [exists m; exact Hm |].
  apply (Hr m); rewrite (readback_univ_any m l (cat E m) D (fun _ => vbot) dvar); exact Hm.
Qed.

Lemma gsem_univ_read phi Gamma t l Delta tau rho delta : has_ty phi Gamma t (TU l) -> gsem_tm phi Gamma t (TU l) ->
  genv phi Gamma Delta tau rho delta ->
  gcode_nf l t rho delta Delta (tm_subst tau (tm_dsubst delta t)).
Proof.
  intros Ht H Hg; pose proof Hg as (_ & _ & _ & Gr & _).
  destruct (H _ _ _ _ Hg) as (k & T & Gl).
  exact (gl_gcode_nf _ _ _ _ _ _ _ _ _ _ Gr Gr Gl (genv_tm_cper _ _ _ _ _ _ _ _ Ht Hg)).
Qed.

(** * The closed codes *)

Theorem gsem_T_cbool phi Gamma l : wf_ctx phi Gamma -> gsem_tm phi Gamma (cbool l) (TU l).
Proof.
  intros HG; apply (gsem_code _ _ _ TBool); [apply ccon_cbool | apply T_cbool, HG | apply gsem_W_bool | apply TE_sym, TE_El_bool, HG |].
  intros Delta tau rho delta (_ & _ & HD & _) [| m] n Hb; [discriminate |]; destruct m; [discriminate |].
  injection Hb as <-; apply nf_cbool, Typing.E_refl, T_cbool, HD.
Qed.

Theorem gsem_T_cs1 phi Gamma l : wf_ctx phi Gamma -> gsem_tm phi Gamma (cs1 l) (TU l).
Proof.
  intros HG; apply (gsem_code _ _ _ TS1); [apply ccon_cs1 | apply T_cs1, HG | apply gsem_W_s1 | apply TE_sym, TE_El_s1, HG |].
  intros Delta tau rho delta (_ & _ & HD & _) [| m] n Hb; [discriminate |]; destruct m; [discriminate |].
  injection Hb as <-; apply nf_cs1, Typing.E_refl, T_cs1, HD.
Qed.

Theorem gsem_T_cU phi Gamma l j : wf_ctx phi Gamma -> j < l -> gsem_tm phi Gamma (cU l j) (TU l).
Proof.
  intros HG Hj; apply (gsem_code _ _ _ (TU j)); [apply ccon_cU | apply T_cU; [exact HG | exact Hj] | apply gsem_W_U |
    apply TE_sym, TE_El_U; [exact HG | exact Hj] |].
  intros Delta tau rho delta (_ & _ & HD & _) [| m] n Hb; [discriminate |]; destruct m; [discriminate |].
  injection Hb as <-; apply nf_cU, Typing.E_refl, T_cU; [exact HD | exact Hj].
Qed.

(** * Examples *)

(** The decoding of the code of [bool] is a glued type at the empty context. *)
Example gsem_El_bool : gsem_ty [] [] (TEl (cbool 0)).
Proof. exact (gsem_W_El _ _ _ 0 (T_cbool _ _ _ (C_nil _)) (gsem_T_cbool _ _ _ (C_nil _))). Qed.

(** The code of the booleans reads as itself at any closure. *)
Example gcode_nf_cbool l rho delta Gamma : wf_ctx [] Gamma -> gcode_nf l (cbool l) rho delta Gamma (cbool l).
Proof.
  intros HG; exists (cbool l); split; [exists 2; reflexivity | apply nf_cbool, Typing.E_refl, T_cbool, HG].
Qed.
