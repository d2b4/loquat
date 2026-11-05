(** The square [q'] of the contraction of the identity's fibers in
    C4's completeness model (C4's Norm, part (n3d8h2c2a),
    docs/plans/c4-norm.md): in a context of the fiber over a point
    ([cfib], NbeSemIdFiber.v), the composition [sq_at] in the decoding
    is semantically typed, with its sides ([q' i 1 ≡ b], [q' 0 k ≡ b],
    [q' 1 k ≡ p k]), the path [Λk.q' i k] from [q i] to [b], and the
    pair [(q i, Λk.q' i k)] in the fiber. The compositions are Kan by
    the decoding's line ([csem_com_kan]).

    Source: Written here, following IdentitySquare.v's [sq_at_typed],
    [sq_at_k1], [sq_at_i0], [sq_at_i1], [plam_sq_typed] and
    [sq_at_fst] and IdentityTyping.v's [pair_sq_typed], with the
    semantic rules, for the paper's [e'] (Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science
    31, 2021, published version, §2.12, p. 450), read in the
    completeness model of NbeSemJudg.v. C3 (CartesianCircle) has no
    universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSemIdFiber,
    CartesianUniverses.NbeSemSplit, CartesianUniverses.NbeSemPathLam,
    CartesianUniverses.NbeSemPath, CartesianUniverses.NbeSemSigma,
    CartesianUniverses.NbeSemForm, CartesianUniverses.ContextLaws,
    CartesianUniverses.SyntaxLaws, CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Stability.
From Loquat.CartesianUniverses Require Export NbeSemIdFiber.
From Loquat.CartesianUniverses Require Import NbeSemSplit NbeSemPathLam NbeSemPath NbeSemSigma NbeSemForm
  ContextLaws SyntaxLaws.
Import ListNotations.

(** * The square [q'] *)

Lemma csem_tm_at phi Gamma t u A B : csem_tm_eq phi Gamma t u A -> A = B -> csem_tm_eq phi Gamma t u B.
Proof. now intros H <-. Qed.

Lemma cfib_id psi Delta c : cfib psi Delta c ->
  csem_has_ty psi Delta (var 1) (TEl c) /\ csem_has_ty psi Delta (fst (var 0)) (TEl c) /\
  csem_has_ty psi Delta (snd (var 0)) (TPath (ty_dshift (TEl c)) (app id_fun (fst (var 0))) (var 1)).
Proof.
  intros (_ & K); pose proof (K dvar) as H; rewrite map_csubst_id, dctx_id, tm_dsubst_id in H; exact H.
Qed.

Lemma cfib_ctx psi Delta c : cfib psi Delta c -> csem_ctx psi Delta.
Proof. intros H; exact (cuniv_ctx _ _ _ (proj1 H)). Qed.

(** A partial element agrees with its left side when its right side
    does. *)
Lemma csem_split_same psi Gamma a b x y A :
  entails psi (cor a b) -> csem_has_ty (a :: psi) Gamma x A ->
  csem_has_ty psi Gamma (tsplit a x b y) A -> csem_has_ty psi Gamma x A ->
  csem_tm_eq (b :: psi) Gamma y x A ->
  csem_tm_eq psi Gamma (tsplit a x b y) x A.
Proof.
  intros Hab Hax Hs Hx Hy.
  assert (Hyy : csem_has_ty (b :: psi) Gamma y A) by exact (csem_tm_trans _ _ _ _ _ _ Hy (csem_tm_sym _ _ _ _ _ Hy)).
  eapply csem_tm_trans; [| exact (csem_tm_sym _ _ _ _ _ (csem_split_eta _ _ _ a _ b Hx))].
  apply csem_split_cong; try assumption; try apply entails_head.
  apply csem_tm_sym; refine (csem_tm_le _ _ _ _ _ _ _ Hy).
  apply Stability.cof_le_incl; intros z [<- | Hz]; [left; reflexivity | right; right; exact Hz].
Qed.

Lemma csem_papp_y psi Delta c r : cfib psi Delta c -> csem_has_ty psi Delta (papp (snd (var 0)) r) (TEl c).
Proof.
  intros HF; destruct (cfib_id _ _ _ HF) as (_ & _ & Hy).
  pose proof (csem_papp _ _ _ _ _ _ _ r r Hy (Entailment.E_refl _ _)) as H.
  rewrite ty_dsubst1_shift in H; exact H.
Qed.

(** The tube of [q'], at the line [r] of its composition. *)
Lemma csem_tube psi Delta c i r : cfib psi Delta c -> entails psi (cor (ceq i d0) (ceq i d1)) ->
  csem_has_ty psi Delta (tsplit (ceq i d0) (var 1) (ceq i d1) (papp (snd (var 0)) r)) (TEl c).
Proof.
  intros HF Hi; apply csem_split; [exact Hi | exact (cuniv_wf _ _ _ (proj1 HF))
    | exact (proj1 (cfib_id _ _ _ (cfib_cof _ _ _ _ HF))) | exact (csem_papp_y _ _ _ r (cfib_cof _ _ _ _ HF)) |].
  apply csem_tm_absurd; [exact (cfib_ctx _ _ _ (cfib_cof _ _ _ _ (cfib_cof _ _ _ _ HF))) |].
  eapply entails_bot01; apply E_hyp; [right; left; reflexivity | left; reflexivity].
Qed.

Lemma csem_tube_end psi Delta c i : cfib psi Delta c -> entails psi (cor (ceq i d0) (ceq i d1)) ->
  csem_tm_eq psi Delta (tsplit (ceq i d0) (var 1) (ceq i d1) (papp (snd (var 0)) d1)) (var 1) (TEl c).
Proof.
  intros HF Hi; apply csem_split_same; [exact Hi | exact (proj1 (cfib_id _ _ _ (cfib_cof _ _ _ _ HF)))
    | exact (csem_tube _ _ _ _ _ HF Hi) | exact (proj1 (cfib_id _ _ _ HF)) |].
  destruct (cfib_id _ _ _ (cfib_cof _ (ceq i d1) _ _ HF)) as (_ & _ & Hy).
  pose proof (csem_papp_end true _ _ _ _ _ _ Hy) as H; unfold NbePathEnds.dend, NbePathEnds.tend in H.
  rewrite ty_dsubst1_shift in H; exact H.
Qed.

(** The premises of the composition [q'] in the decoding. *)
Lemma csem_sq_prem psi Delta c i :
  cfib psi Delta c ->
  csv (cshift_ctx psi) (dshift_ctx Delta) (ty_dshift (TEl c)) (ty_dshift (TEl c)) /\
  ckanv (cshift_ctx psi) (dshift_ctx Delta) (ty_dshift (TEl c)) (ty_dshift (TEl c)) /\
  csem_has_ty (cshift (cor (ceq i d0) (ceq i d1)) :: cshift_ctx psi) (dshift_ctx Delta)
    (tsplit (ceq (dshift_dim i) d0) (var 1) (ceq (dshift_dim i) d1) (papp (snd (var 0)) (dvar 0)))
    (ty_dshift (TEl c)) /\
  csem_has_ty psi Delta (var 1) (ty_dsubst1 d1 (ty_dshift (TEl c))) /\
  csem_tm_eq (cor (ceq i d0) (ceq i d1) :: psi) Delta
    (tm_dsubst1 d1 (tsplit (ceq (dshift_dim i) d0) (var 1) (ceq (dshift_dim i) d1) (papp (snd (var 0)) (dvar 0))))
    (var 1) (ty_dsubst1 d1 (ty_dshift (TEl c))).
Proof.
  intros HF; pose proof (cfib_dshift _ _ _ HF) as HF'.
  pose proof (cuniv_dshift _ _ _ (proj1 HF)) as Hc'.
  rewrite ty_dsubst1_shift; split; [exact (cuniv_csv _ _ _ Hc') | split; [exact (cuniv_ckanv _ _ _ _ Hc') |]].
  split; [| split; [exact (proj1 (cfib_id _ _ _ HF)) |]].
  - apply (csem_tube _ _ (tm_dshift c)); [exact (cfib_cof _ _ _ _ HF') | apply entails_head].
  - destruct i; cbn; apply csem_tube_end; try exact (cfib_cof _ _ _ _ HF); apply entails_head.
Qed.

Lemma csem_sq_at psi Delta c i k : cfib psi Delta c -> csem_has_ty psi Delta (sq_at (TEl c) i k) (TEl c).
Proof.
  intros HF; destruct (csem_sq_prem _ _ _ i HF) as (HA & K & Ht & Hb & Htb).
  unfold sq_at, hcom; eapply csem_tm_at; [exact (csem_com_kan _ _ _ _ _ _ _ _ HA K Ht Hb Htb) |].
  apply ty_dsubst1_shift.
Qed.

(** Its sides: [q' i 1 ≡ b], [q' 0 k ≡ b] and [q' 1 k ≡ p k]. *)
Lemma csem_sq_at_k1 psi Delta c i : cfib psi Delta c -> csem_tm_eq psi Delta (sq_at (TEl c) i d1) (var 1) (TEl c).
Proof.
  intros HF; destruct (csem_sq_prem _ _ _ i HF) as (HA & K & Ht & Hb & Htb).
  unfold sq_at, hcom; eapply csem_tm_at;
    [exact (csem_com_kan_refl _ _ _ _ _ _ _ _ HA K Ht Hb Htb (Entailment.E_refl _ _)) |].
  apply ty_dsubst1_shift.
Qed.

Lemma csem_sq_at_i0 psi Delta c k : cfib psi Delta c -> csem_tm_eq psi Delta (sq_at (TEl c) d0 k) (var 1) (TEl c).
Proof.
  intros HF; destruct (csem_sq_prem _ _ _ d0 HF) as (HA & K & Ht & Hb & Htb).
  assert (Ha : entails psi (cor (ceq d0 d0) (ceq d0 d1))) by apply E_or_l, Entailment.E_refl.
  unfold sq_at, hcom; eapply csem_tm_trans; [eapply csem_tm_at;
    [exact (csem_com_kan_tube _ _ _ _ _ _ _ _ HA K Ht Hb Htb Ha) | apply ty_dsubst1_shift] |].
  cbn; apply csem_split_l; [exact (csem_tube _ _ _ _ _ HF Ha) | apply Entailment.E_refl].
Qed.

Lemma csem_sq_at_i1 psi Delta c k : cfib psi Delta c ->
  csem_tm_eq psi Delta (sq_at (TEl c) d1 k) (papp (snd (var 0)) k) (TEl c).
Proof.
  intros HF; destruct (csem_sq_prem _ _ _ d1 HF) as (HA & K & Ht & Hb & Htb).
  assert (Ha : entails psi (cor (ceq d1 d0) (ceq d1 d1))) by apply E_or_r, Entailment.E_refl.
  unfold sq_at, hcom; eapply csem_tm_trans; [eapply csem_tm_at;
    [exact (csem_com_kan_tube _ _ _ _ _ _ _ _ HA K Ht Hb Htb Ha) | apply ty_dsubst1_shift] |].
  cbn; apply csem_split_r; [exact (csem_tube _ _ _ _ _ HF Ha) | exact (csem_papp_y _ _ _ k (cfib_cof _ _ _ _ HF))
    | | apply Entailment.E_refl].
  apply csem_tm_absurd; [exact (cfib_ctx _ _ _ (cfib_cof _ _ _ _ (cfib_cof _ _ _ _ HF))) |].
  eapply entails_bot01; apply E_hyp; [right; left; reflexivity | left; reflexivity].
Qed.

(** [Λk.q' i k], a path from [q i] to [b]. *)
Lemma csem_plam_sq psi Delta c i : cfib psi Delta c ->
  csem_has_ty psi Delta (plam (sq_at (ty_dshift (TEl c)) (dshift_dim i) (dvar 0)))
    (TPath (ty_dshift (TEl c)) (app id_fun (sq_at (TEl c) i d0)) (var 1)).
Proof.
  intros HF; apply csem_plam.
  - exact (csem_sq_at _ _ (tm_dshift c) _ _ (cfib_dshift _ _ _ HF)).
  - rewrite tm_dsubst1_sq_at_shift, ty_dsubst1_shift.
    exact (csem_tm_sym _ _ _ _ _ (csem_id_fun_beta _ _ _ _ (proj1 HF) (csem_sq_at _ _ _ _ _ HF))).
  - rewrite tm_dsubst1_sq_at_shift, ty_dsubst1_shift; exact (csem_sq_at_k1 _ _ _ _ HF).
Qed.

(** [q 1 ≡ fst y]. *)
Lemma csem_sq_at_fst psi Delta c : cfib psi Delta c ->
  csem_tm_eq psi Delta (sq_at (TEl c) d1 d0) (fst (var 0)) (TEl c).
Proof.
  intros HF; destruct (cfib_id _ _ _ HF) as (_ & Hf & Hy).
  eapply csem_tm_trans; [exact (csem_sq_at_i1 _ _ _ _ HF) |].
  pose proof (csem_papp_end false _ _ _ _ _ _ Hy) as H; unfold NbePathEnds.dend, NbePathEnds.tend in H.
  rewrite ty_dsubst1_shift in H; eapply csem_tm_trans; [exact H |].
  exact (csem_id_fun_beta _ _ _ _ (proj1 HF) Hf).
Qed.

Lemma csem_fiberTy_fam psi Delta c : cfib psi Delta c ->
  csem_wf_ty psi (TEl c :: Delta) (TPath (ty_dshift (ty_ren S (TEl c))) (app id_fun (var 0)) (tm_ren S (var 1))).
Proof.
  intros HF; exact (csem_hfiber_fam _ _ _ _ _ _ id_fun (var 1) (cuniv_csv _ _ _ (proj1 HF))
    (cuniv_csv _ _ _ (proj1 HF)) (csem_id_fun _ _ _ (proj1 HF)) (proj1 (cfib_id _ _ _ HF))).
Qed.

(** The pair [(q i, Λk.q' i k)], an element of the fiber over [b]. *)
Lemma csem_pair_sq psi Delta c i : cfib psi Delta c ->
  csem_has_ty psi Delta (pair (sq_at (TEl c) i d0) (plam (sq_at (ty_dshift (TEl c)) (dshift_dim i) (dvar 0))))
    (fiberTy (TEl c) (var 1)).
Proof.
  intros HF; unfold fiberTy; apply csem_pair; [exact (cuniv_wf _ _ _ (proj1 HF)) | exact (csem_fiberTy_fam _ _ _ HF)
    | exact (csem_sq_at _ _ _ _ _ HF) |].
  rewrite fiberTy_subst1; exact (csem_plam_sq _ _ _ _ HF).
Qed.
