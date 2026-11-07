(** A composition at a universe in C4's gluing family. Given a composition's premises at [TU j], it is
    tied to its value at the closure ([gtie_com_univ], so [gkan_tie_univ]), by GluingKanTie.v, from the
    completeness model's Kan predicate at the universe. Off its cofibration the composition reads as [com_u], whose parts are
    GluingComUGiven.v's [gglue_given_com_u] and whose code GluingCodeGlueGiven.v's [gcode_glue_given] glues,
    the Glue type's relation to its closure coming from the tie ([gcom_univ_off]). So the Kan predicate at a
    universe holds, given it at the level below ([gkan_univ]). Part (n4e6d4) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbeKanUniv.v's [ckan_at_univ], the same case in the completeness
    model, and the paper's composition in the universe by way of [com_u] (ComU.v). C3 (CartesianCircle) has
    no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Import GluingKanTie GluingCodeGlue GluingCoeFunTy GluingComUGiven GluingComUParts GluingFillAt GluingPathConst GluingTieMove NbeKanUGlueOff NbeSemCodesGlue NbeSemComplete NfOfUnique Presupposition.
Import ListNotations.

(** * The tie *)

(** A composition at [TU j] is tied to its value. *)
Theorem gtie_com_univ l j rho delta Delta r r' a t b T B : cereg rho ->
  gcom_prem l (TU j) rho delta Delta (TU j) r r' a t b T B ->
  gtie Delta (TU j) (com (TU j) (dsubst delta r) (dsubst delta r') (csubst delta a) t b)
    (ceval (com (TU j) r r' a T B) rho delta).
Proof.
  intros G H; refine (gtie_com_of_ckan _ _ _ _ _ _ _ _ _ _ _ _ _ G H _); intros tau xi Theta _ _ k.
  pose proof (cereg_cenv_ctx Theta (fun n => n)) as GT.
  pose proof (cereg_ren xi _ (cereg_shift tau _ G)) as Gx.
  exact (ckan_at_univ _ _ _ _ _ GT Gx (cuniv_all_el _ _ _ _ GT Gx) (cuhyps_kan_all _ _ _ _ GT Gx)).
Qed.

(** * The case *)

(** A line glued at a universe equals it. *)
Lemma gty_one_eq_univ l j rho delta Gamma X : wf_ctx [] Gamma -> gty_one l (TU j) rho delta Gamma X -> ty_eq [] Gamma X (TU j).
Proof.
  intros HD (P & E & D & Hp).
  destruct (proj1 (proj1 (glu_univ_inv _ _ _ _ _ _ _ D) _ _) Hp) as (N & ([| m] & Hm) & HN & _); cbn in Hm; try discriminate.
  injection Hm as <-; exact (nfty_of_unique _ _ _ _ HN (nt_U _ _ HD)).
Qed.

(** The tie of a composition at a universe, along any line glued there. *)
Theorem gkan_tie_univ j rho delta : cereg rho -> gkan_tie (TU j) rho delta.
Proof.
  intros G l Delta A' r r' a t b T B H.
  destruct (gcom_line_closed l (TU j) _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ _ HW Hg => gty_one_eq_univ _ _ _ _ _ _ HW Hg) H) as (_ & Q & HK).
  pose proof (gcom_prem_conv _ _ _ _ _ _ _ _ _ _ _ _ _ _ G H Q) as H0.
  exact (gtie_conv _ _ _ _ _ _ (ty_eq_dsubst1 [] _ _ _ _ (TE_sym _ _ _ _ Q)) (kan_ok_com_eq _ _ _ _ _ _ _ _ HK (TE_sym _ _ _ _ Q))
    (gtie_com_univ _ _ _ _ _ _ _ _ _ _ _ _ G H0)).
Qed.

Section Off.
Variables (l j : nat) (rho : cenv) (delta : stage) (Delta : list ty) (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TU j) rho delta Delta (TU j) r r' a t b T B)
  (GK : forall X rho delta, cereg rho -> gkan j X rho delta)
  (Er : dsubst delta r <> dsubst delta r') (Sa : ~ sat delta a).

Local Notation r1 := (dsubst delta r).
Local Notation r2 := (dsubst delta r').
Local Notation a1 := (csubst delta a).
Local Notation Zi := (com_u r1 r2 a1 t b).
Local Notation Zc := (com_u r r' a T B).

Let HK : kan_ok [] Delta (TU j) r1 r2 a1 t b := gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H.
Let Ti : has_ty [] Delta Zi (TU j) := has_ty_com_u _ _ _ _ _ _ _ _ HK.
Let HD : wf_ctx [] Delta := has_ty_wf_ctx _ _ _ _ Ti.
Let Hc : has_ty [] Delta (com (TU j) r1 r2 a1 t b) (TU j) := has_ty_kan _ _ _ _ _ _ _ _ HK.
Let Eq : tm_eq [] Delta (com (TU j) r1 r2 a1 t b) Zi (TU j) := E_com_U _ _ _ _ _ _ _ _ Hc.

Let Cc : ccof (ceval (com (TU j) r r' a T B) rho delta) (ceval Zc rho delta).
Proof. apply ccof_unfold; [exact G | intros n e sigma; reflexivity]. Qed.

Let Yu : gtie Delta (TU j) Zi (ceval Zc rho delta) :=
  gtie_conv _ _ _ _ _ _ (TE_refl _ _ _ (W_U _ _ _ HD)) Eq
    (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ G) Cc (gtie_com_univ _ _ _ _ _ _ _ _ _ _ _ _ G H)).

Let Pz E0 D0 : cper (TU j) E0 D0 (ceval Zc rho delta) (ceval Zc rho delta) :=
  gtie_self_univ _ _ _ _ _ _ HD (creg_eval _ _ _ G) Yu.

Let Hd : decide [] (csubst delta (cor a (ceq r r'))) = false.
Proof.
  destruct (decide [] (csubst delta (cor a (ceq r r')))) eqn:Ed; [| reflexivity].
  destruct (proj1 (decide_csubst _ _) Ed) as [Ha | Hr]; [destruct (Sa Ha) | destruct (Er Hr)].
Qed.

(** The Glue type's relation to its closure, from the tie of its code. *)
Let HR : gty_rel Delta (TGlue (csubst delta (cor a (ceq r r')))
      (TEl (tsplit a1 (tm_dsubst1 r2 t) (ceq r1 r2) b))
      (tsplit a1 (pair (coe_fun t r2 r1) (coe_is_equiv t r1 r2)) (ceq r1 r2) (id_equiv (TEl b))) (TEl b))
    (TGlue (cor a (ceq r r')) (TEl (tsplit a (tm_dsubst1 r' T) (ceq r r') B))
      (tsplit a (pair (coe_fun T r' r) (coe_is_equiv T r r')) (ceq r r') (id_equiv (TEl B))) (TEl B)) rho delta.
Proof.
  refine (gty_rel_conv _ _ _ _ _ _ G (TE_El_glue _ _ _ _ _ _ _ Ti) _).
  refine (gty_rel_move j _ _ _ _ _ _ _ _ G G _ (gty_rel_el _ _ _ _ _ _ G Yu)).
  intros xi sigma.
  pose proof (cereg_ren xi _ (cereg_shift sigma _ G)) as Gx.
  apply (cteq_el_glue _ _ _ _ _ _ _ _ _ Gx Gx).
  refine (cper_r_eq _ _ _ _ _ _ Gx (creg_eval _ _ _ Gx) (comp_eq_later _ _ _ _ _ G) _).
  refine (cper_l_eq _ _ _ _ _ _ Gx (creg_eval _ _ _ Gx) (comp_eq_later _ _ _ _ _ G) _).
  exact (cper_univ_ren _ _ _ _ _ _ _ _ (cereg_shift sigma _ G) Gx (cper_shift _ _ _ _ _ sigma G (Pz rho delta))).
Qed.

(** The composition, glued at the universe, at the target. *)
Theorem gcom_univ_off :
  gl_one l (TU j) rho (dscons r2 delta) Delta (TU j) (com (TU j) r1 r2 a1 t b) (ceval (com (TU j) r r' a T B) rho delta).
Proof.
  pose proof H as [L _ _ _ _ _ _ _ _ _ _].
  destruct (L dvar r2) as (P0 & E0 & D0 & _).
  assert (Hj : j < l) by (inversion D0; subst; assumption).
  pose proof (gcode_glue_given j j (cor a (ceq r r')) (tsplit a (tm_dsubst1 r' T) (ceq r r') B)
    (tsplit a (pair (coe_fun T r' r) (coe_is_equiv T r r')) (ceq r r') (id_equiv (TEl B))) B rho delta Delta
    (tsplit a1 (tm_dsubst1 r2 t) (ceq r1 r2) b) (tsplit a1 (pair (coe_fun t r2 r1) (coe_is_equiv t r1 r2)) (ceq r1 r2) (id_equiv (TEl b))) b G Ti (gglue_given_com_u _ _ _ _ _ _ _ _ _ _ _ _ G H GK)
    (gcode_nf_com_u_base _ _ _ _ _ _ _ _ _ _ _ _ G H) (gcode_nf_com_u_given _ _ _ _ _ _ _ _ _ _ _ _ G H) Hd (Pz _ _)
    (gty_com_u_base _ _ _ _ _ _ _ _ _ _ _ _ G H) HR) as U.
  pose proof (guniv_tm_lvl _ _ l _ _ _ _ _ _ (Nat.lt_succ_diag_r j) Hj U) as U1.
  pose proof (gl_one_conv l (TU j) rho delta Delta (TU j) (TU j) Zi (com (TU j) r1 r2 a1 t b) (ceval Zc rho delta) G
    (ex_intro _ _ (ex_intro _ _ (conj (glu_univ _ _ _ _ _ _ _ Hj (gty_same_refl _) (gtm_same_refl _)) U1)))
    (TE_refl _ _ _ (W_U _ _ _ HD)) (E_sym _ _ _ _ _ Eq)) as O.
  exact (gl_one_univ_any _ _ _ _ _ _ _ _ _ _ _ G G (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) (ccof_sym _ _ Cc) (Pz _ _)) O).
Qed.

End Off.

(** The Kan predicate at a universe, given it at the level below. *)
Theorem gkan_univ l j rho delta : cereg rho -> (forall X rho delta, cereg rho -> gkan j X rho delta) -> gkan l (TU j) rho delta.
Proof.
  intros G GK; apply gkan_of_off; [exact G |]; intros Delta A' r r' a t b T B H Er Sa.
  destruct (gcom_line_closed l (TU j) _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ _ HW Hg => gty_one_eq_univ _ _ _ _ _ _ HW Hg) H) as (_ & Q & HK).
  pose proof (gcom_prem_conv _ _ _ _ _ _ _ _ _ _ _ _ _ _ G H Q) as H0.
  exact (gl_one_conv _ _ _ _ _ _ _ _ _ _ G (gcom_univ_off _ _ _ _ _ _ _ _ _ _ _ _ G H0 GK Er Sa)
    (ty_eq_dsubst1 [] _ _ _ _ (TE_sym _ _ _ _ Q)) (kan_ok_com_eq _ _ _ _ _ _ _ _ HK (TE_sym _ _ _ _ Q))).
Qed.

(** * Examples *)

(** At the universe's successor level. *)
Example gkan_univ_succ j rho delta : cereg rho -> (forall X rho delta, cereg rho -> gkan j X rho delta) ->
  gkan (S j) (TU j) rho delta.
Proof. intros G GK; exact (gkan_univ _ _ _ _ G GK). Qed.

(** A coercion in a universe is tied to its value. *)
Example gcoe_tie_univ l j rho delta Delta A' r r' u U : cereg rho ->
  gcom_prem l (TU j) rho delta Delta A' r r' cbot abort u abort U ->
  gtie Delta (ty_dsubst1 (dsubst delta r') A') (coe A' (dsubst delta r) (dsubst delta r') u) (ceval (coe (TU j) r r' U) rho delta).
Proof. intros G H; exact (gcoe_tie _ _ _ _ _ _ _ _ _ _ (gkan_tie_univ _ _ _ G) H). Qed.
