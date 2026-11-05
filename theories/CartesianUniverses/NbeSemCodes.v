(** The semantic rules of C4's completeness model for the codes of
    [bool], the circle and the universes (C4's Norm, part (n3d8e4),
    docs/plans/c4-norm.md): each is related to itself at every universe
    above it by [urel], given its Kan clause ([csem_kan], part
    (n3d8g7c5b2b2b)), and decodes to its type (Typing.v's [T_cbool],
    [T_cs1], [T_cU], [TE_El_bool], [TE_El_s1] and [TE_El_U];
    NbeSemJudg.v states the judgments).

    Source: Written here. C3 (CartesianCircle) has no universes; the
    codes read, at every stage, a code whose decoding is a type with no
    environment, so [urel]'s readback and [unat] hold at once, and the
    decoding is [teq_el_l] (NbePer.v) at that type.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSemEl, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianUniverses Require Export NbeSemEl.
Import ListNotations.

(** * Codes whose decoding is a closed type *)

(** [t] evaluates, at every positive fuel, to the code whose decoding
    is [A]. *)
Definition ccon (t : tm) (A : ty) : Prop :=
  forall n rho delta, eval (S n) t rho delta = vcode A rho delta.

Lemma ccon_ccode t A rho delta sigma A1 delta1 : ccon t A ->
  ccode (ceval t rho delta) sigma A1 delta1 -> A1 = A.
Proof.
  intros H (m & rho1 & E); destruct m; [discriminate |].
  unfold ceval in E; rewrite H in E; injection E as <- _; reflexivity.
Qed.

Lemma ccon_read t A rho delta sigma : ccon t A ->
  exists A1 delta1, ccode (ceval t rho delta) sigma A1 delta1.
Proof.
  intros H; exists A, (dcomp sigma delta), 1, (venv sigma (cat rho 1)).
  unfold ceval; rewrite H; reflexivity.
Qed.

(** Such a decoding is at its head: [t] is the code of a type former
    other than a Glue type, or a Glue code whose cofibration holds at
    no stage. *)
Lemma ccon_chead t A d : ccon t A -> chead A d.
Proof.
  intros H; pose proof (f_equal (fun v => v dvar) (H 0 (fun _ => vbot) d)) as E.
  destruct t; try (match type of H with ccon (cglue ?c _ _ _) _ =>
    cbn [eval] in E; cbv beta zeta in E; destruct (Decision.decide [] (csubst (dcomp dvar d) c)) eqn:Eb;
    unfold vbot, vcode in E; [discriminate E | injection E as <-; cbn [chead];
     rewrite <- (Stages.csubst_seq _ _ _ (dcomp_id_l d)); exact Eb] end).
  all: cbn in E; unfold vcode, vbot, rloop in E; try discriminate E; try (injection E as <-; exact I).
  all: try (match type of E with context [match ?T with _ => _ end] => destruct T end; cbn in E).
  all: repeat match type of E with context [if ?b then _ else _] => destruct b end; try discriminate E.
Qed.

Lemma ccon_cheads t A rho delta : ccon t A -> cheads (ceval t rho delta).
Proof. intros H sigma A1 d1 K; rewrite (ccon_ccode _ _ _ _ _ _ _ H K); exact (ccon_chead _ _ _ H). Qed.

Lemma ccon_ne t A rho delta sigma e : ccon t A -> ~ ccne (ceval t rho delta) sigma e.
Proof. intros H (m & E); destruct m; [discriminate |]; unfold ceval in E; rewrite H in E; discriminate. Qed.

(** The laws of such a code, given the equality of [A] with itself at
    the level [j] at the relation [R], at any environments. *)
Section Con.
  Variables (j : nat) (A : ty) (R : crel).
  Hypothesis HA : forall rho delta rho' delta', teq j A rho delta A rho' delta' R.

  Lemma unat_ccon t rho delta : ccon t A -> unat (teq j) (ceval t rho delta).
  Proof.
    intros H; split; [| split; [| split; [| exact (ccon_cheads _ _ _ _ H)]]].
    - intros sigma A1 d1 _ s; left; exact (ccon_read _ _ _ _ _ H).
    - intros xi sigma s A1 d1 A2 d2 K1 K2.
      rewrite (ccon_ccode _ _ _ _ _ _ _ H K1), (ccon_ccode _ _ _ _ _ _ _ H K2).
      exists R; apply HA.
    - intros xi sigma s A1 d1 e _ He; destruct (ccon_ne _ _ _ _ _ _ H He).
  Qed.

  Lemma univ_ccon t rho delta t' rho' delta' : cereg rho -> cereg rho' ->
    ccon t A -> ccon t' A -> univ_rel (teq j) (ceval t rho delta) (ceval t' rho' delta').
  Proof.
    intros G G' H H'; split; [apply creg_eval, G | split; [apply creg_eval, G' |]].
    intros xi sigma; right.
    destruct (ccon_read t A rho delta sigma H) as (A1 & d1 & K).
    destruct (ccon_read t' A rho' delta' sigma H') as (A1' & d1' & K').
    exists A1, d1, A1', d1', R; split; [exact K | split; [exact K' |]].
    rewrite (ccon_ccode _ _ _ _ _ _ _ H K), (ccon_ccode _ _ _ _ _ _ _ H' K'); apply HA.
  Qed.

  Lemma urb_ccon u t rho delta t' rho' delta' :
    (forall rho delta, readback_code 1 j A rho delta = Some u) ->
    ccon t A -> ccon t' A -> urb_rel j (ceval t rho delta) (ceval t' rho' delta').
  Proof.
    intros Hu H H' xi sigma; exists u; split; exists 2;
      unfold cren, comp_shift, vren, vshift, ceval; [rewrite H | rewrite H']; apply Hu.
  Qed.

  Lemma teq_el_ccon t rho delta rho' delta' : ccon t A ->
    teq j (TEl t) rho delta A rho' delta' R.
  Proof.
    intros H; apply (teq_el_l _ _ _ _ _ _ _ _ (fun _ => R)); [apply ccodes_all; intros sigma; exact (ccon_read _ _ _ _ _ H) | | | | exact (ccon_cheads _ _ _ _ H)].
    - intros A1 d1 K; rewrite (ccon_ccode _ _ _ _ _ _ _ H K); apply HA.
    - intros sigma A1 d1 A2 d2 K1 K2.
      rewrite (ccon_ccode _ _ _ _ _ _ _ H K1), (ccon_ccode _ _ _ _ _ _ _ H K2); apply HA.
    - intros sigma A1 d1 e _ He; destruct (ccon_ne _ _ _ _ _ _ H He).
  Qed.

  Lemma urel_ccon u t rho delta t' rho' delta' : cereg rho -> cereg rho' ->
    (forall rho delta, readback_code 1 j A rho delta = Some u) ->
    ccon t A -> ccon t' A -> ukel (teq j) (ceval t rho delta) -> ukel (teq j) (ceval t' rho' delta') ->
    urel j (teq j) (ceval t rho delta) (ceval t' rho' delta').
  Proof.
    intros G G' Hu H H' K K'; split; [exact (univ_ccon _ _ _ _ _ _ G G' H H') |].
    split; [exact (urb_ccon _ _ _ _ _ _ _ Hu H H') |].
    split; [| split; [| split; assumption]]; apply unat_ccon; assumption.
  Qed.

  (** A code whose decoding is [A], closed under substitution, has the
      type [TU j]. *)
  Lemma csem_ccon phi Gamma u t : csem_ctx phi Gamma ->
    (forall rho delta, readback_code 1 j A rho delta = Some u) ->
    ccon t A -> (forall tau, tm_subst tau t = t) ->
    csem_kan phi Gamma j t -> csem_has_ty phi Gamma t (TU j).
  Proof.
    intros HG Hu H Ht HK; split; [apply csem_univ, HG |].
    intros delta tau rho tau' rho' Hs G G' E; cbn; rewrite !Ht.
    pose proof (HK _ _ _ _ _ Hs G G' E) as K.
    pose proof (HK _ _ _ _ _ Hs G' G (csub_per_sym _ _ (csem_ctx_csctx _ _ _ HG Hs) _ _ _ _ G G' E)) as K'.
    rewrite Ht in K, K'.
    apply (proj2 (cper_univ_iff _ _ _ _ _)), (urel_ccon u); assumption.
  Qed.

  (** Its decoding is [A], when [A] is closed under substitution. *)
  Lemma csem_el_ccon phi Gamma t : csem_ctx phi Gamma -> ccon t A ->
    (forall tau, tm_subst tau t = t) -> (forall tau, ty_subst tau A = A) ->
    csem_ty_eq phi Gamma (TEl t) A.
  Proof.
    intros HG H Ht HT; split; [exact HG |]; exists j.
    intros delta tau rho tau' rho' _ _ _ _; cbn; rewrite Ht, HT.
    exists R; apply teq_el_ccon, H.
  Qed.
End Con.

Lemma ccon_cbool l : ccon (cbool l) TBool.
Proof. intros n rho delta; reflexivity. Qed.

Lemma ccon_cs1 l : ccon (cs1 l) TS1.
Proof. intros n rho delta; reflexivity. Qed.

Lemma ccon_cU l j : ccon (cU l j) (TU j).
Proof. intros n rho delta; reflexivity. Qed.

(** * The rules *)

(** The code of [bool] has every universe as its type. *)
Lemma csem_cbool phi Gamma l : csem_ctx phi Gamma ->
  csem_kan phi Gamma l (cbool l) ->
  csem_has_ty phi Gamma (cbool l) (TU l).
Proof.
  intros HG HK; apply (csem_ccon l TBool bool_rel (fun _ _ _ _ => teq_bool_any _ _ _ _ _) _ _ (cbool l));
    [exact HG | reflexivity | apply ccon_cbool | reflexivity | exact HK].
Qed.

Lemma csem_cs1 phi Gamma l : csem_ctx phi Gamma ->
  csem_kan phi Gamma l (cs1 l) ->
  csem_has_ty phi Gamma (cs1 l) (TU l).
Proof.
  intros HG HK; apply (csem_ccon l TS1 s1_rel (fun _ _ _ _ => teq_s1 _ _ _ _ _ _ _ (releq_refl _)) _ _ (cs1 l));
    [exact HG | reflexivity | apply ccon_cs1 | reflexivity | exact HK].
Qed.

(** The code of [TU j] has the type [TU l] above it. *)
Lemma csem_cU phi Gamma l j : csem_ctx phi Gamma -> j < l ->
  csem_kan phi Gamma l (cU l j) ->
  csem_has_ty phi Gamma (cU l j) (TU l).
Proof.
  intros HG Hj HK; apply (csem_ccon l (TU j) (uels l j)
    (fun _ _ _ _ => teq_univ _ _ _ _ _ _ _ _ Hj (releq_refl _)) _ _ (cU l j));
    [exact HG | reflexivity | apply ccon_cU | reflexivity | exact HK].
Qed.

Lemma csem_el_bool phi Gamma l : csem_ctx phi Gamma -> csem_ty_eq phi Gamma (TEl (cbool l)) TBool.
Proof.
  intros HG; apply (csem_el_ccon 0 TBool bool_rel (fun _ _ _ _ => teq_bool_any _ _ _ _ _));
    [exact HG | apply ccon_cbool | reflexivity | reflexivity].
Qed.

Lemma csem_el_s1 phi Gamma l : csem_ctx phi Gamma -> csem_ty_eq phi Gamma (TEl (cs1 l)) TS1.
Proof.
  intros HG; apply (csem_el_ccon 0 TS1 s1_rel (fun _ _ _ _ => teq_s1 _ _ _ _ _ _ _ (releq_refl _)));
    [exact HG | apply ccon_cs1 | reflexivity | reflexivity].
Qed.

(** The decoding of the code of [TU j] is [TU j], at the level [S j]. *)
Lemma csem_el_U phi Gamma l j : csem_ctx phi Gamma -> csem_ty_eq phi Gamma (TEl (cU l j)) (TU j).
Proof.
  intros HG; apply (csem_el_ccon (S j) (TU j) (uels (S j) j)
    (fun _ _ _ _ => teq_univ _ _ _ _ _ _ _ _ (Nat.lt_succ_diag_r j) (releq_refl _)));
    [exact HG | apply ccon_cU | reflexivity | reflexivity].
Qed.


(** * Examples *)

(** In the empty context, the decoding of the code of [TU 0] in [TU 1]
    is a type, given the code's Kan clause, and equal to [TU 0]. *)
Example csem_el_cU_1_0 : csem_kan [] [] 1 (cU 1 0) ->
  csem_wf_ty [] [] (TEl (cU 1 0)) /\ csem_ty_eq [] [] (TEl (cU 1 0)) (TU 0).
Proof.
  intros HK; split; [apply (csem_wf_el _ _ _ 1), csem_cU; [exact I | lia | exact HK] | apply csem_el_U; exact I].
Qed.
