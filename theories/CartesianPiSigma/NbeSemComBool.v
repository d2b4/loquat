(** The semantic rules of Kan composition at [bool] in C1c's
    completeness model: the typing rule of [com] along the line [bool],
    its congruence, its boundary equations [E_com_refl] and
    [E_com_tube], and its equations at canonical booleans [E_com_true]
    and [E_com_false].

    Source: Written here, following C1b's NbeSemCom.v (CartesianPaths),
    whose rules this file restates for C1c's semantic judgments
    (NbeSemJudg.v), from the composition at [bool] on computations of
    NbeComBool.v and its premises (NbeSemComPrem.v). As for a split
    (NbeSemSplit.v), the congruence and the equations read the premises
    of the composition's typing, which its semantic typing does not
    carry, so each takes them as premises, where C1b's take
    [com_coh]; (r10) carries them from [T_com]. Departure: congruence
    relates the line [bool] to any line equal to it, which is then
    [bool], since equal closures have one shape.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeSemComPrem,
    CartesianPiSigma.NbeSemPath, CartesianPiSigma.NbeSemMotive,
    CartesianPiSigma.SubstLaws, CartesianInterval.Faces,
    CartesianInterval.Semantics, CartesianInterval.Instances,
    CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces Semantics.
From Loquat.CartesianInterval Require Instances InstanceLaws.
From Loquat.CartesianPiSigma Require Export NbeSemComPrem.
From Loquat.CartesianPiSigma Require Import NbeSemPath NbeSemMotive SubstLaws.
Import ListNotations.

(** * The rules *)

Theorem csem_com_bool phi Gamma r r' a t b :
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t TBool ->
  csem_has_ty phi Gamma b (ty_dsubst1 r TBool) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r TBool) ->
  csem_has_ty phi Gamma (com TBool r r' a t b) (ty_dsubst1 r' TBool).
Proof.
  intros Ht Hb Htb; split; [exact (proj1 Hb) |].
  intros delta tau rho tau' rho' Hs G G' E; cbn [tm_subst ty_subst].
  exact (com_bool_rel _ _ _ _ _ _ _ _ _ _ _ _ _ Hs G G' E r' Ht Htb Hb).
Qed.

(** Congruence, with the left side's agreement of tube and base as a
    premise. *)
Theorem csem_com_bool_cong phi Gamma A' r r1 r' r1' a a' t t' b b' :
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r TBool) ->
  csem_has_ty phi Gamma (com TBool r r' a t b) (ty_dsubst1 r' TBool) ->
  csem_ty_eq (cshift_ctx phi) (dshift_ctx Gamma) TBool A' ->
  entails phi (ceq r r1) -> entails phi (ceq r' r1') ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  csem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t t' TBool ->
  csem_tm_eq phi Gamma b b' (ty_dsubst1 r TBool) ->
  csem_tm_eq phi Gamma (com TBool r r' a t b) (com A' r1 r1' a' t' b') (ty_dsubst1 r' TBool).
Proof.
  intros Htb H HA Hr Hr' Ha Ha' Ht Hb; split; [exact (proj1 H) |].
  intros delta tau rho tau' rho' Hs G G' E.
  assert (EA : A' = TBool).
  { pose proof (proj2 HA (dscons d0 delta) (dlift tau) rho (dlift tau') rho'
      (Instances.sat_shift _ d0 _ Hs) G G' (csub_per_dlift _ _ _ _ _ _ d0 G G' E)) as T.
    destruct A'; simpl in T; first [reflexivity | contradiction]. }
  subst A'; cbn [tm_subst ty_subst].
  pose proof (com_bool_rel _ _ _ _ _ _ _ _ _ _ _ _ _ Hs G G' E r' Ht Htb Hb) as P.
  pose proof (com_bool_cof r r' r1 r1' a a' (tm_subst (dlift tau') t') (tm_subst tau' b') rho' delta
    (InstanceLaws.sat_entails_eq _ _ _ _ Hs Hr) (InstanceLaws.sat_entails_eq _ _ _ _ Hs Hr')
    (InstanceLaws.stage_iff _ _ _ _ Hs Ha Ha')) as Ec.
  exact (cper_ext TBool rho rho delta delta _ _ _ _ G G (ceenv_refl _) (seq_refl _)
    (comp_eq_refl _) Ec (creg_eval _ _ _ G) (creg_eval _ _ _ G') P).
Qed.

Theorem csem_com_bool_refl phi Gamma r r' a t b :
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t TBool ->
  csem_has_ty phi Gamma b (ty_dsubst1 r TBool) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r TBool) ->
  entails phi (ceq r r') ->
  csem_tm_eq phi Gamma (com TBool r r' a t b) b (ty_dsubst1 r' TBool).
Proof.
  intros Ht Hb Htb Hr; split; [exact (proj1 Hb) |].
  intros delta tau rho tau' rho' Hs G G' E; cbn [tm_subst ty_subst].
  destruct (com_self _ _ _ _ _ _ _ _ _ _ _ Hs G G' E Ht Hb Htb) as (Sb & St & _).
  apply (cper_bool_move _ _ (ceval (tm_subst tau b) rho delta));
    [apply creg_eval, G | exact (com_rnfs _ _ _ _ _ _ _ G Sb St) | |
     exact (proj2 Hb _ _ _ _ _ Hs G G' E)].
  intros sigma x; symmetry; apply (com_read_refl _ _ _ _ _ _ _ G).
  apply (InstanceLaws.sat_entails_eq _ phi); [apply Instances.sat_comp, Hs | exact Hr].
Qed.

Theorem csem_com_bool_tube phi Gamma r r' a t b :
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t TBool ->
  csem_has_ty phi Gamma b (ty_dsubst1 r TBool) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r TBool) ->
  entails phi a ->
  csem_tm_eq phi Gamma (com TBool r r' a t b) (tm_dsubst1 r' t) (ty_dsubst1 r' TBool).
Proof.
  intros Ht Hb Htb Ha; split; [exact (proj1 Hb) |].
  intros delta tau rho tau' rho' Hs G G' E; cbn [tm_subst ty_subst].
  destruct (com_self _ _ _ _ _ _ _ _ _ _ _ Hs G G' E Ht Hb Htb) as (Sb & St & Sa).
  assert (HaS : forall D, Instances.sat D phi -> Semantics.sat D a)
    by (intros D HD; apply InstanceLaws.decide_csubst, decide_complete,
          (Instances.sat_entails _ _ _ HD Ha)).
  pose proof (com_tube_inst _ _ _ _ _ _ _ _ _ _ Hs G G' E r' Ht (HaS _ Hs)) as P.
  apply (cper_bool_move _ _ (ceval (tm_subst tau (tm_dsubst1 r' t)) rho delta));
    [apply creg_eval, G | exact (com_rnfs _ _ _ _ _ _ _ G Sb St) | | exact P].
  intros sigma x; rewrite tm_subst_dsubst1.
  pose proof (HaS _ (Instances.sat_comp _ sigma _ Hs)) as Ha1.
  transitivity (cnf (ctube (tm_subst (dlift tau) t) rho delta sigma
                       (dsubst (dcomp sigma delta) r')) dvar x); [apply cnf_dsubst1, G |].
  destruct (stage_cases r r' a (dcomp sigma delta)) as [Er | [(Er & Ea) | (Er & Ea)]].
  - symmetry; etransitivity; [apply (com_read_refl _ _ _ _ _ _ _ G _ _ Er) |]; rewrite <- Er.
    destruct (Sa sigma Ha1) as (_ & _ & _ & _ & N); destruct (N dvar) as (y & H1 & H2).
    split; intros H.
    + apply (cnf_seq _ _ _ _ (creg_eval _ _ _ G) (seq_sym _ _ (dcomp_id_l sigma))) in H.
      rewrite (cnf_unique _ _ _ _ H H2); exact H1.
    + rewrite (cnf_unique _ _ _ _ H H1); exact (cnf_unshift _ _ _ (creg_eval _ _ _ G) H2).
  - symmetry; apply (com_read_tube _ _ _ _ _ _ _ G _ _ Er Ea).
  - exfalso; exact (Ea Ha1).
Qed.

(** At [true] and [false], given tube and base. *)
Theorem csem_com_bool_canon phi Gamma r r' a t b x : x = ttrue \/ x = tfalse ->
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t TBool ->
  csem_has_ty phi Gamma b (ty_dsubst1 r TBool) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r TBool) ->
  csem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t x TBool ->
  csem_tm_eq phi Gamma b x TBool ->
  csem_tm_eq phi Gamma (com TBool r r' a t b) x TBool.
Proof.
  intros Hx Ht Hb Htb Htx Hbx; split; [exact (proj1 Hbx) |].
  intros delta tau rho tau' rho' Hs G G' E; cbn [tm_subst ty_subst].
  assert (Sx : forall s, tm_subst s x = x) by (destruct Hx as [-> | ->]; reflexivity).
  destruct (com_self _ _ _ _ _ _ _ _ _ _ _ Hs G G' E Ht Hb Htb) as (Sb & St & _).
  pose proof (csub_per_refl_l _ _ _ _ _ _ (proj1 (proj1 Hb) _ Hs) G G' E) as El.
  assert (Ex : forall c rho0 delta0, cper TBool rho delta c (ceval x rho0 delta0) ->
                 forall sigma, cnf c sigma x).
  { intros c rho0 delta0 (_ & _ & _ & _ & N) sigma; destruct (N sigma) as (y & H1 & H2).
    rewrite (cnf_unique _ _ _ _ H2 (cnf_const _ _ _ _ Hx)) in H1; exact H1. }
  assert (Bx : forall sigma, cnf (ceval (tm_subst tau b) rho delta) sigma x).
  { pose proof (proj2 Hbx _ _ _ _ _ Hs G G El) as P; rewrite Sx in P; exact (Ex _ _ _ P). }
  assert (Tx : forall sigma y, Semantics.sat (dcomp sigma delta) a ->
                 cnf (ctube (tm_subst (dlift tau) t) rho delta sigma y) dvar x).
  { intros sigma y Ha.
    pose proof (com_tube_rel _ _ _ _ _ _ _ _ _ _ Hs G G El Htx sigma y Ha) as P.
    unfold ctube at 2 in P; rewrite Sx in P; exact (Ex _ _ _ P dvar). }
  assert (Hc : forall sigma,
    cnf (ceval (com TBool r r' a (tm_subst (dlift tau) t) (tm_subst tau b)) rho delta) sigma x).
  { intros sigma.
    destruct (stage_cases r r' a (dcomp sigma delta)) as [Er | [(Er & Ea) | (Er & Ea)]].
    - apply (com_read_refl _ _ _ _ _ _ _ G _ _ Er), Bx.
    - apply (com_read_tube _ _ _ _ _ _ _ G _ _ Er Ea), Tx, Ea.
    - exact (com_stuck_back _ _ _ _ _ _ _ G sigma x Er Ea Hx (Bx sigma)
               (fun e He => Tx _ _ (face_stage_sat _ _ _ _ He))). }
  pose proof (cper_bool_const _ x rho delta Hx G (creg_eval _ _ _ G)
    (com_rnfs _ _ _ _ _ _ _ G Sb St) Hc) as P.
  rewrite Sx.
  assert (Ec : comp_eq (ceval x rho delta) (ceval x rho' delta))
    by (intros [| m] s; destruct Hx as [-> | ->]; apply req_refl).
  exact (cper_ext TBool rho rho delta delta _ _ _ _ G G (ceenv_refl _) (seq_refl _)
    (comp_eq_refl _) Ec (creg_eval _ _ _ G) (creg_eval _ _ _ G') P).
Qed.
