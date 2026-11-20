(** [unglue] an equivalence that is the given one where the Glue
    type's cofibration holds, in C5 (part (u3b) of
    docs/plans/d4-d5-cons.md): the proof [unglue_is_equiv_ext] of
    [is_equiv] for [unglue_fun] takes at each [v : B] the centre
    [unglue_centre] of UaUnglue.v and the contraction
    [unglue_contr_ext] of UaContrExt.v ([unglue_is_equiv_ext_typed]);
    where [a] holds it is [f]'s second component
    ([unglue_is_equiv_ext_face]), by Π's and Σ's η and the faces of
    UaUnglueFace.v and UaContrExt.v, and so the pair [unglue_equiv_ext]
    of [unglue_fun] and that proof is an equivalence from the Glue type
    to its base ([unglue_equiv_ext_typed]) equal to [f] there
    ([unglue_equiv_ext_face]). UaUnglueEquiv.v's [unglue_equiv] is not
    [f] where [a] holds.

    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1, Theorem 9 (p. 16), the map [unglue] an
    equivalence, given as footnote 11 (p. 32) says so that it extends
    [f.2], whence Corollary 10 (p. 16) needs no proof that [isEquiv] is
    a proposition. The footnote points to a formal proof, not read
    here.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping UaUnglue UaUnglueEquiv UaUnglueFace UaContrExt.
From Loquat.CartesianTarget Require RowWeakGlueTyping Typing Presupposition ComGlueLaws IsEquivTyping
  IdentityEquivTyping.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** ** The proof of [is_equiv] *)

(** UaUnglueEquiv.v's proof at the contraction [unglue_contr_ext]. *)
Definition unglue_is_equiv_ext (a : cof) (T : ty) (f : tm) (B : ty) : tm :=
  unglue_is_equiv_with unglue_contr_ext a T f B.

Lemma unglue_is_equiv_ext_typed phi Gamma a T f B :
  wf_ty phi Gamma (TGlue a T f B) ->
  has_ty phi Gamma (unglue_is_equiv_ext a T f B) (is_equiv (TGlue a T f B) B (unglue_fun a f)).
Proof. exact (unglue_is_equiv_with_typed unglue_contr_ext unglue_contr_ext_typed phi Gamma a T f B). Qed.

(** Where [a] holds, the proof is [f]'s. *)
Lemma unglue_is_equiv_ext_face phi Gamma a T f B :
  wf_ty phi Gamma (TGlue a T f B) -> entails phi a ->
  tm_eq phi Gamma (snd f) (unglue_is_equiv_ext a T f B) (is_equiv T B (equiv_fun f)).
Proof.
  intros HG Ha; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  pose proof (wf_ty_cof_le _ _ _ HT _ (cof_le_cut _ _ Ha)) as HT'.
  pose proof (has_ty_cof_cut _ _ _ _ _ Ha Hf) as Hf'.
  assert (Hs : has_ty phi Gamma (snd f) (is_equiv T B (equiv_fun f))).
  { rewrite equiv_is_equiv in Hf'; pose proof (Typing.T_snd _ _ _ _ _ Hf') as H.
    change (has_ty phi Gamma (snd f) (ty_subst1 (fst f) (is_equiv (ty_ren S T) (ty_ren S B) (var 0)))) in H.
    rewrite is_equiv_subst1 in H; exact H. }
  apply (E_trans _ _ _ _ _ _ (Typing.E_lam_eta _ _ _ _ _ Hs)).
  unfold unglue_is_equiv_ext, unglue_is_equiv_with; apply Typing.E_lam; [exact HB |].
  assert (HC1 : wf_ctx phi (B :: Gamma)) by (apply Typing.C_cons; [exact (wf_ty_wf_ctx _ _ _ HB) | exact HB]).
  assert (HG1 : wf_ty phi (B :: Gamma) (TGlue a (ty_ren S T) (tm_ren S f) (ty_ren S B)))
    by exact (wf_ty_weaken _ _ _ _ HG HC1).
  assert (Hv1 : has_ty phi (B :: Gamma) (var 0) (ty_ren S B)) by (apply Typing.T_var; [exact HC1 | constructor]).
  destruct (wf_glue_inv _ _ _ _ _ _ HG1) as (HB1 & HT1 & Hf1).
  pose proof (has_ty_cof_cut _ _ _ _ _ Ha Hf1) as Hf1'.
  pose proof (has_ty_equiv_contr _ _ _ _ _ _ Hf1' Hv1) as Hk.
  set (k := app (snd (tm_ren S f)) (var 0)) in *.
  set (X := hfiber (ty_ren S T) (ty_ren S B) (equiv_fun (tm_ren S f)) (var 0)) in *.
  change (tm_eq phi (B :: Gamma) k (pair (unglue_centre a (tm_ren S f) (ty_ren S B) (var 0))
       (lam (unglue_contr_ext a (ty_ren S (ty_ren S T)) (tm_ren S (tm_ren S f)) (ty_ren S (ty_ren S B))
         (var 1) (var 0)))) (contractible X)).
  change (has_ty phi (B :: Gamma) k (contractible X)) in Hk.
  pose proof (hfiber_wf _ _ _ _ _ _ (wf_ty_cof_le _ _ _ HT1 _ (cof_le_cut _ _ Ha)) HB1
    (has_ty_equiv_fun _ _ _ _ _ Hf1') Hv1) as HX.
  pose proof (IdentityEquivTyping.contractible_wf _ _ _ HX) as HCX.
  apply (E_trans _ _ _ _ _ _ (Typing.E_pair_eta _ _ _ _ _ Hk)).
  try rewrite contractible_def in HCX, Hk |- *; unfold contractible in HCX, Hk |- *.
  destruct (wf_sigma_inv _ _ _ _ HCX) as [_ HP].
  apply Typing.E_pair; [exact HX | exact HP | apply E_sym, unglue_centre_face; assumption |].
  pose proof (Typing.T_snd _ _ _ _ _ Hk) as Hsk.
  rewrite <- contr_snd_ty in Hsk |- *.
  apply (E_trans _ _ _ _ _ _ (Typing.E_lam_eta _ _ _ _ _ Hsk)); apply Typing.E_lam; [exact HX |].
  assert (HC2 : wf_ctx phi (X :: B :: Gamma)) by (apply Typing.C_cons; [exact HC1 | exact HX]).
  assert (HG2 : wf_ty phi (X :: B :: Gamma)
    (TGlue a (ty_ren S (ty_ren S T)) (tm_ren S (tm_ren S f)) (ty_ren S (ty_ren S B))))
    by exact (wf_ty_weaken _ _ _ _ HG1 HC2).
  assert (Hv2 : has_ty phi (X :: B :: Gamma) (var 1) (ty_ren S (ty_ren S B)))
    by (apply Typing.T_var; [exact HC2 | do 2 constructor]).
  assert (EX : ty_ren S X = hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B))
    (equiv_fun (tm_ren S (tm_ren S f))) (var 1)) by (unfold X; apply ComGlueLaws.ty_ren_hfiber).
  assert (Hx2 : has_ty phi (X :: B :: Gamma) (var 0) (ty_ren S X)) by (apply Typing.T_var; [exact HC2 | constructor]).
  pose proof (unglue_fiber_face _ _ _ _ _ _ _ HG2 Ha Hv2) as EF.
  rewrite <- EX in EF.
  assert (Hy2 : has_ty phi (X :: B :: Gamma) (var 0)
    (hfiber (TGlue a (ty_ren S (ty_ren S T)) (tm_ren S (tm_ren S f)) (ty_ren S (ty_ren S B)))
      (ty_ren S (ty_ren S B)) (unglue_fun a (tm_ren S (tm_ren S f))) (var 1)))
    by exact (Typing.T_conv _ _ _ _ _ Hx2 (Typing.TE_sym _ _ _ _ EF)).
  pose proof (unglue_contr_ext_face _ _ _ _ _ _ _ _ HG2 Ha Hv2 Hy2) as Ec.
  rewrite <- EX in Ec.
  pose proof (has_ty_weaken _ _ _ _ _ Hsk HC2) as HPk.
  set (Cd := TPath (ty_dshift (ty_ren S X)) (tm_ren S (fst k)) (var 0)) in *.
  change (has_ty phi (X :: B :: Gamma) (tm_ren S (snd k)) (TPi (ty_ren S X) (ty_ren (up_ren S) Cd))) in HPk.
  assert (Hx2e : tm_eq phi (X :: B :: Gamma) (var 0) (pair (fst (var 0)) (snd (var 0))) (ty_ren S X)).
  { revert Hx2; rewrite EX; try rewrite !hfiber_def; unfold hfiber; intros Hx2.
    exact (Typing.E_pair_eta _ _ _ _ _ Hx2). }
  pose proof (Typing.E_app _ _ _ _ _ _ _ _ (Typing.E_refl _ _ _ _ HPk) Hx2e) as EA.
  rewrite ty_subst1_var0_shift in EA.
  apply (E_trans _ _ _ _ _ _ EA), E_sym.
  apply (Typing.E_conv _ _ _ _ _ _ Ec).
  pose proof (Presupposition.has_ty_wf_ty _ _ _ _ Hx2) as HX1.
  apply Typing.TE_path; [apply Typing.TE_refl, wf_ty_dshift; exact HX1 | rewrite ty_dsubst1_shift ..].
  - apply Typing.E_refl; exact (has_ty_weaken _ _ _ _ _ (Typing.T_fst _ _ _ _ _ Hk) HC2).
  - apply E_sym; exact Hx2e.
Qed.

(** ** The equivalence *)

(** [unglue] paired with that proof. *)
Definition unglue_equiv_ext (a : cof) (T : ty) (f : tm) (B : ty) : tm :=
  pair (unglue_fun a f) (unglue_is_equiv_ext a T f B).

Theorem unglue_equiv_ext_typed phi Gamma a T f B :
  wf_ty phi Gamma (TGlue a T f B) ->
  has_ty phi Gamma (unglue_equiv_ext a T f B) (equiv (TGlue a T f B) B).
Proof.
  intros HG; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & _ & _).
  apply IsEquivTyping.pair_equiv_typed;
    [exact HG | exact HB | exact (has_ty_unglue_fun _ _ _ _ _ _ HG) | exact (unglue_is_equiv_ext_typed _ _ _ _ _ _ HG)].
Qed.

(** Where [a] holds, the equivalence is [f]. *)
Theorem unglue_equiv_ext_face phi Gamma a T f B :
  wf_ty phi Gamma (TGlue a T f B) -> entails phi a ->
  tm_eq phi Gamma (unglue_equiv_ext a T f B) f (equiv T B).
Proof.
  intros HG Ha; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  pose proof (wf_ty_cof_le _ _ _ HT _ (cof_le_cut _ _ Ha)) as HT'.
  pose proof (has_ty_cof_cut _ _ _ _ _ Ha Hf) as Hf'.
  apply E_sym, (E_trans _ _ _ _ _ _ (Typing.E_pair_eta _ _ _ _ _ Hf')).
  pose proof (has_ty_equiv_fun _ _ _ _ _ Hf') as HF.
  pose proof (equiv_wf _ _ _ _ HT' HB) as HE.
  rewrite equiv_is_equiv in HE.
  change (tm_eq phi Gamma (pair (fst f) (snd f)) (unglue_equiv_ext a T f B)
    (TSigma (TPi T (ty_ren S B)) (is_equiv (ty_ren S T) (ty_ren S B) (var 0)))).
  destruct (wf_sigma_inv _ _ _ _ HE) as [HA HP].
  unfold unglue_equiv_ext; apply Typing.E_pair; [exact HA | exact HP | apply E_sym, unglue_fun_face; assumption |].
  change (tm_eq phi Gamma (snd f) (unglue_is_equiv_ext a T f B)
    (ty_subst1 (equiv_fun f) (is_equiv (ty_ren S T) (ty_ren S B) (var 0)))).
  rewrite is_equiv_subst1; exact (unglue_is_equiv_ext_face _ _ _ _ _ _ HG Ha).
Qed.
