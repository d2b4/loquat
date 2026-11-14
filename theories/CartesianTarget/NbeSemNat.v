(** The semantic rules of C5's completeness model for the natural
    numbers, the empty type and unit: their formation, [zero], [succ]
    and its congruence, [star], unit's η rule, their codes, the
    decodings of the codes and their lifts (NbeSemJudg.v states the
    judgments). A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's rules for [bool] (NbeSemForm.v,
    NbeSemCodes.v and NbeSemLiftCon.v). C4 has none of these types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianTarget Require Import NbeKanNat NbeKanUnit.
From Loquat.CartesianTarget Require Export NbeSemLiftCon.
Import ListNotations.

(** * Formation *)

Lemma csem_nat phi Gamma : csem_ctx phi Gamma -> csem_wf_ty phi Gamma TNat.
Proof.
  intros HG; split; [exact HG |]; exists 0; intros.
  exists nat_rel; apply teq_nat_any.
Qed.

Lemma csem_empty phi Gamma : csem_ctx phi Gamma -> csem_wf_ty phi Gamma TEmpty.
Proof.
  intros HG; split; [exact HG |]; exists 0; intros.
  exists empty_rel; apply teq_empty, releq_refl.
Qed.

Lemma csem_unit phi Gamma : csem_ctx phi Gamma -> csem_wf_ty phi Gamma TUnit.
Proof.
  intros HG; split; [exact HG |]; exists 0; intros.
  exists unit_rel; apply teq_unit_any.
Qed.

(** * [zero] and [succ] *)

Lemma csem_zero phi Gamma : csem_ctx phi Gamma -> csem_has_ty phi Gamma tzero TNat.
Proof.
  intros HG; split; [apply csem_nat, HG |].
  intros delta tau rho tau' rho' _ G G' _; cbn [tm_subst].
  apply (cper_nat_iff _ _ _ _ G).
  assert (N : forall rho0 sigma, cnf (ceval tzero rho0 delta) sigma tzero)
    by (intros rho0 sigma; exists 1; intros [| m] Hm; [inversion Hm | reflexivity]).
  assert (S : forall rho0, cnumeric (ceval tzero rho0 delta)).
  { intros rho0; split; [| split].
    - intros [| m] sigma; [left; reflexivity | right; exists tzero; reflexivity].
    - intros sigma s t H; rewrite <- (cnf_unique _ _ _ _ (N rho0 sigma) H).
      exists tzero; split; [apply N | reflexivity].
    - constructor; intros sigma t H; discriminate (cnf_unique _ _ _ _ (N rho0 sigma) H). }
  split; [apply creg_eval, G | split; [apply creg_eval, G' |]].
  split; [apply S | split; [apply S |]].
  intros sigma; exists tzero; split; apply N.
Qed.

(** The successor of a computation, reading by reading. *)
Definition csucc (c : comp) : comp := fun m sigma => rsucc (c m sigma).

Lemma ccof_eval_succ t rho delta : cereg rho ->
  ccof (ceval (tsucc t) rho delta) (csucc (ceval t rho delta)).
Proof.
  intros G; split; intros m.
  - exists m; intros sigma; destruct m as [| k]; [exact I |].
    apply (ord_succ rle_order), eval_le; [lia | apply env_le_refl].
  - exists (S m); intros sigma.
    apply (ord_succ rle_order), eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

Lemma creg_succ c : creg c -> creg (csucc c).
Proof.
  intros (M & V); split.
  - intros m m' Hm sigma; apply (ord_succ rle_order), M, Hm.
  - intros m sigma sigma' E; apply rrel_succ, V, E.
Qed.

Lemma rnfs_succ a : rnfs a -> rnfs (rsucc a).
Proof. intros [-> | (t & ->)]; [left | right; eexists]; reflexivity. Qed.

(** Where [c] reads only normal forms, [csucc c] reads the successor of
    [c]'s normal form, and only that. *)
Lemma cnf_succ c sigma u : (forall m, rnfs (c m sigma)) -> cnf c sigma u ->
  cnf (csucc c) sigma (tsucc u).
Proof.
  intros B (m & H); exists m; intros m' Hm; specialize (H _ Hm); unfold csucc.
  destruct (B m') as [E | (t & E)]; rewrite E in H |- *; [discriminate | injection H as ->; reflexivity].
Qed.

Lemma cnf_succ_inv c sigma t : (forall m, rnfs (c m sigma)) -> cnf (csucc c) sigma t ->
  exists u, t = tsucc u /\ cnf c sigma u.
Proof.
  intros B (m & H).
  assert (P : forall m', m <= m' -> exists u, c m' sigma = RNf u /\ t = tsucc u).
  { intros m' Hm; specialize (H _ Hm); unfold csucc in H.
    destruct (B m') as [E | (u & E)]; rewrite E in H; [discriminate |].
    injection H as <-; exists u; split; [exact E | reflexivity]. }
  destruct (P m (le_n m)) as (u & _ & ->); exists u; split; [reflexivity |].
  exists m; intros m' Hm; destruct (P m' Hm) as (u' & E & Eu).
  injection Eu as ->; rewrite E; reflexivity.
Qed.

Lemma cnumeric_succ c : creg c -> cnumeric c -> cnumeric (csucc c).
Proof.
  intros Rc (B & S & W); split; [intros m sigma; apply rnfs_succ, B | split].
  - intros sigma s t H.
    destruct (cnf_succ_inv _ _ _ (fun m => B m sigma) H) as (u & -> & Hu).
    destruct (S _ s _ Hu) as (u' & Hu' & E).
    exists (tsucc u'); split; [exact (cnf_succ _ _ _ (fun m => B m _) Hu') | exists u'; split; [reflexivity | exact E]].
  - constructor; intros sigma t _.
    apply (nwf_incl _ _ (nwf_shift _ sigma (fun s s' u E H => cnf_seq c s s' u Rc E H) W)).
    intros s u H; destruct (cnf_succ_inv _ _ _ (fun m => B m _) H) as (u' & E & Hu).
    injection E as ->; exact Hu.
Qed.

Lemma nat_rel_succ c c' : nat_rel c c' -> nat_rel (csucc c) (csucc c').
Proof.
  intros (R & R' & N & N' & Q).
  split; [apply creg_succ, R | split; [apply creg_succ, R' |]].
  split; [apply cnumeric_succ; assumption | split; [apply cnumeric_succ; assumption |]].
  intros sigma; destruct (Q sigma) as (t & H & H'); exists (tsucc t).
  split; [exact (cnf_succ _ _ _ (fun m => proj1 N m sigma) H) | exact (cnf_succ _ _ _ (fun m => proj1 N' m sigma) H')].
Qed.

(** Congruence: related numbers have related successors. *)
Lemma csem_succ phi Gamma u u' : csem_tm_eq phi Gamma u u' TNat ->
  csem_tm_eq phi Gamma (tsucc u) (tsucc u') TNat.
Proof.
  intros (HA & H); split; [exact HA |]; intros delta tau rho tau' rho' Hs G G' E; cbn [tm_subst].
  pose proof (proj1 (cper_nat_iff _ _ _ _ G) (H _ _ _ _ _ Hs G G' E)) as N.
  refine (cper_ccof _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G')
            (ccof_sym _ _ (ccof_eval_succ _ _ _ G)) (ccof_sym _ _ (ccof_eval_succ _ _ _ G')) _).
  apply (cper_nat_iff _ _ _ _ G), nat_rel_succ, N.
Qed.

(** * [star] and unit's η rule *)

Lemma cnf_star rho delta sigma : cnf (ceval tstar rho delta) sigma tstar.
Proof. exists 1; intros [| m] Hm; [inversion Hm | reflexivity]. Qed.

Lemma csem_star phi Gamma : csem_ctx phi Gamma -> csem_has_ty phi Gamma tstar TUnit.
Proof.
  intros HG; split; [apply csem_unit, HG |].
  intros delta tau rho tau' rho' _ G G' _; cbn [tm_subst].
  apply (cper_unit_iff _ _ _ _ G).
  split; [apply creg_eval, G | split; [apply creg_eval, G' |]].
  intros sigma; split; apply cnf_star.
Qed.

(** Every element of unit is related to [star]. *)
Lemma csem_unit_eta phi Gamma t : csem_has_ty phi Gamma t TUnit ->
  csem_tm_eq phi Gamma t tstar TUnit.
Proof.
  intros (HA & H); split; [exact HA |]; intros delta tau rho tau' rho' Hs G G' E; cbn [tm_subst].
  destruct (proj1 (cper_unit_iff _ _ _ _ G) (H _ _ _ _ _ Hs G G' E)) as (R & _ & Q).
  apply (cper_unit_iff _ _ _ _ G).
  split; [exact R | split; [apply creg_eval, G' |]].
  intros sigma; split; [apply (Q sigma) | apply cnf_star].
Qed.

(** * Codes, their decodings and lifts *)

Lemma ccon_cnat l : ccon (cnat l) TNat.
Proof. intros n rho delta; reflexivity. Qed.

Lemma ccon_cempty l : ccon (cempty l) TEmpty.
Proof. intros n rho delta; reflexivity. Qed.

Lemma ccon_cunit l : ccon (cunit l) TUnit.
Proof. intros n rho delta; reflexivity. Qed.

Lemma csem_cnat phi Gamma l : csem_ctx phi Gamma -> csem_kan phi Gamma l (cnat l) ->
  csem_has_ty phi Gamma (cnat l) (TU l).
Proof.
  intros HG HK; apply (csem_ccon l TNat nat_rel (fun _ _ _ _ => teq_nat_any _ _ _ _ _) _ _ (cnat l));
    [exact HG | reflexivity | apply ccon_cnat | reflexivity | exact HK].
Qed.

Lemma csem_cempty phi Gamma l : csem_ctx phi Gamma -> csem_kan phi Gamma l (cempty l) ->
  csem_has_ty phi Gamma (cempty l) (TU l).
Proof.
  intros HG HK; apply (csem_ccon l TEmpty empty_rel
    (fun _ _ _ _ => teq_empty _ _ _ _ _ _ _ (releq_refl _)) _ _ (cempty l));
    [exact HG | reflexivity | apply ccon_cempty | reflexivity | exact HK].
Qed.

Lemma csem_cunit phi Gamma l : csem_ctx phi Gamma -> csem_kan phi Gamma l (cunit l) ->
  csem_has_ty phi Gamma (cunit l) (TU l).
Proof.
  intros HG HK; apply (csem_ccon l TUnit unit_rel (fun _ _ _ _ => teq_unit_any _ _ _ _ _) _ _ (cunit l));
    [exact HG | reflexivity | apply ccon_cunit | reflexivity | exact HK].
Qed.

Lemma csem_el_nat phi Gamma l : csem_ctx phi Gamma -> csem_ty_eq phi Gamma (TEl (cnat l)) TNat.
Proof.
  intros HG; apply (csem_el_ccon 0 TNat nat_rel (fun _ _ _ _ => teq_nat_any _ _ _ _ _));
    [exact HG | apply ccon_cnat | reflexivity | reflexivity].
Qed.

Lemma csem_el_empty phi Gamma l : csem_ctx phi Gamma -> csem_ty_eq phi Gamma (TEl (cempty l)) TEmpty.
Proof.
  intros HG; apply (csem_el_ccon 0 TEmpty empty_rel (fun _ _ _ _ => teq_empty _ _ _ _ _ _ _ (releq_refl _)));
    [exact HG | apply ccon_cempty | reflexivity | reflexivity].
Qed.

Lemma csem_el_unit phi Gamma l : csem_ctx phi Gamma -> csem_ty_eq phi Gamma (TEl (cunit l)) TUnit.
Proof.
  intros HG; apply (csem_el_ccon 0 TUnit unit_rel (fun _ _ _ _ => teq_unit_any _ _ _ _ _));
    [exact HG | apply ccon_cunit | reflexivity | reflexivity].
Qed.

Lemma csem_lift_nat phi Gamma l : csem_ctx phi Gamma -> csem_kan phi Gamma (S l) (cnat (S l)) ->
  csem_tm_eq phi Gamma (clift (cnat l)) (cnat (S l)) (TU (S l)).
Proof.
  intros HG HK; apply (csem_lift_ccon _ _ _ _ TNat);
    [apply csem_cnat; [exact HG | exact HK] | intros tau; exact (ccon_cnat l) | intros tau; exact (ccon_cnat (S l))].
Qed.

Lemma csem_lift_empty phi Gamma l : csem_ctx phi Gamma -> csem_kan phi Gamma (S l) (cempty (S l)) ->
  csem_tm_eq phi Gamma (clift (cempty l)) (cempty (S l)) (TU (S l)).
Proof.
  intros HG HK; apply (csem_lift_ccon _ _ _ _ TEmpty);
    [apply csem_cempty; [exact HG | exact HK] | intros tau; exact (ccon_cempty l)
    | intros tau; exact (ccon_cempty (S l))].
Qed.

Lemma csem_lift_unit phi Gamma l : csem_ctx phi Gamma -> csem_kan phi Gamma (S l) (cunit (S l)) ->
  csem_tm_eq phi Gamma (clift (cunit l)) (cunit (S l)) (TU (S l)).
Proof.
  intros HG HK; apply (csem_lift_ccon _ _ _ _ TUnit);
    [apply csem_cunit; [exact HG | exact HK] | intros tau; exact (ccon_cunit l)
    | intros tau; exact (ccon_cunit (S l))].
Qed.

(** * Examples *)

(** At the empty context, one is a natural number. *)
Example csem_one : csem_has_ty [] [] (tsucc tzero) TNat.
Proof. apply csem_succ, csem_zero, csem_ctx_nil. Qed.
