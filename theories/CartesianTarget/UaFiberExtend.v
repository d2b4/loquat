(** Theorem 9's construction with Lemma 7 in C5, at any cofibration
    (part (u2b) of docs/plans/d4-d5-cons.md): a partial element [x] on
    [c] of the fiber of [unglue_fun a f] over [v] extended to a total
    element [fib_extend a T f B v c x] of that fiber, equal to [x] where
    [c] holds ([fib_extend_typed]). Where [a] holds, [x]'s parts are in
    the fiber of [f] ([fib_pair_face]). Any element [h] of [f]'s fiber
    where [a] holds that is [x] where [c] holds also gives one
    ([fib_glue], [fib_glue_typed]): the weak glue [wglue_path] of
    UaWeakGlue.v at [h], whose tube on [c] is [x]'s path. Lemma 7's
    operation, the contraction of [f]'s fiber extended from [x]'s parts
    ([fib_extend_h]), is such an [h]; part (u3a) takes another
    (UaContrExt.v).

    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1, the proof of Theorem 9 (p. 16), its [t]
    and [β] by Lemma 7 (p. 13) and its [b̃] and [α̃], at the paper's [ψ]
    and partial element [(b, α)], here [c] and [x]. Differences: the
    fiber's path goes from [unglue b] to the base, as C5's fibers' do
    (UaWeakGlue.v), and Lemma 7's operation is LibCubical's
    [contr_extend] at the contraction [app (snd f) v].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping UaWeakGlue UaUnglue.
From Loquat.CartesianTarget Require RowWeakGlueTyping Typing.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** Close an inclusion of explicit lists of cofibrations. *)
Local Ltac inc_cof := intros ? ?; rewrite ?cshift_ctx_cons in *; simpl in *; tauto.

(** Lemma 7's operation: the contraction of [f]'s fiber over [v]
    extended from [x], paired again, where [c] holds. *)
Definition fib_extend_h (T : ty) (f : tm) (B : ty) (v : tm) (c : cof) (x : tm) : tm :=
  contr_extend (hfiber T B (equiv_fun f) v) (app (snd f) v) c (pair (fst x) (snd x)).

(** Theorem 9's [(b̃, α̃)] at the partial element [x], from an element
    [h] of [f]'s fiber where [a] holds that extends [x]. *)
Definition fib_glue (a : cof) (f : tm) (B : ty) (h v : tm) (c : cof) (x : tm) : tm :=
  pair (wglue_path a f B h v c (snd x)) (wglue_path_line a f B h v c (snd x)).

(** At Lemma 7's operation. *)
Definition fib_extend (a : cof) (T : ty) (f : tm) (B : ty) (v : tm) (c : cof) (x : tm) : tm :=
  fib_glue a f B (fib_extend_h T f B v c x) v c x.


(** The parts of a partial element [x] of [unglue_fun]'s fiber. *)
Lemma fib_parts phi Gamma a T f B v x :
  wf_ty phi Gamma (TGlue a T f B) -> has_ty phi Gamma v B ->
  has_ty phi Gamma x (hfiber (TGlue a T f B) B (unglue_fun a f) v) ->
  has_ty phi Gamma (fst x) (TGlue a T f B) /\
  has_ty phi Gamma (snd x) (TPath (ty_dshift B) (app (unglue_fun a f) (fst x)) v) /\
  has_ty phi Gamma (snd x) (TPath (ty_dshift B) (unglue a f (fst x)) v).
Proof.
  intros HG Hv Hx; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  try rewrite hfiber_def in Hx; unfold hfiber in Hx.
  pose proof (Typing.T_fst _ _ _ _ _ Hx) as H1.
  pose proof (Typing.T_snd _ _ _ _ _ Hx) as H2; rewrite hfiber_path_ty in H2.
  split; [exact H1 |]; split; [exact H2 |].
  apply (Typing.T_conv _ _ _ _ _ H2), Typing.TE_path.
  - apply Typing.TE_refl, wf_ty_dshift; exact HB.
  - rewrite ty_dsubst1_shift; apply (unglue_fun_app _ _ _ T); [exact HG | exact H1].
  - rewrite ty_dsubst1_shift; apply Typing.E_refl; exact Hv.
Qed.

(** Where [a] holds, the parts of a partial element of [unglue_fun]'s
    fiber are those of an element of [f]'s fiber. *)
Lemma fib_pair_face phi Gamma a T f B v x :
  wf_ty phi Gamma (TGlue a T f B) -> entails phi a -> has_ty phi Gamma v B ->
  has_ty phi Gamma x (hfiber (TGlue a T f B) B (unglue_fun a f) v) ->
  wf_ty phi Gamma T /\
  wf_ty phi (T :: Gamma)
    (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S (equiv_fun f)) (var 0)) (tm_ren S v)) /\
  has_ty phi Gamma (fst x) T /\
  has_ty phi Gamma (snd x) (TPath (ty_dshift B) (app (equiv_fun f) (fst x)) v).
Proof.
  intros HG Ha Hv Hx; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  destruct (fib_parts _ _ _ _ _ _ _ _ HG Hv Hx) as (H1 & _ & H3).
  pose proof (wf_ty_cof_le _ _ _ HT _ (cof_le_cut _ _ Ha)) as HT'.
  pose proof (has_ty_cof_cut _ _ _ _ _ Ha Hf) as Hf'.
  pose proof (hfiber_wf _ _ _ _ _ _ HT' HB (has_ty_equiv_fun _ _ _ _ _ Hf') Hv) as Hw.
  try rewrite hfiber_def in Hw; unfold hfiber in Hw.
  split; [exact HT' |]; split; [exact (proj2 (wf_sigma_inv _ _ _ _ Hw)) |].
  split; [exact (Typing.T_conv _ _ _ _ _ H1 (Typing.TE_glue_face _ _ _ _ _ _ HG Ha)) |].
  apply (Typing.T_conv _ _ _ _ _ H3), Typing.TE_path.
  - apply Typing.TE_refl, wf_ty_dshift; exact HB.
  - rewrite ty_dsubst1_shift; exact (Typing.E_unglue_face _ _ _ _ _ _ _ H1 Ha).
  - rewrite ty_dsubst1_shift; apply Typing.E_refl; exact Hv.
Qed.

(** Where [a] and [c] hold, [h]'s parts are [x]'s, the premises of
    UaWeakGlue.v's lemmas. *)
Lemma fib_glue_eqs phi Gamma a T f B h v c x :
  wf_ty phi Gamma (TGlue a T f B) -> has_ty phi Gamma v B ->
  has_ty (c :: phi) Gamma x (hfiber (TGlue a T f B) B (unglue_fun a f) v) ->
  tm_eq (c :: a :: phi) Gamma h (pair (fst x) (snd x)) (hfiber T B (equiv_fun f) v) ->
  tm_eq (c :: a :: phi) Gamma (fst h) (fst x) T /\
  tm_eq (c :: a :: phi) Gamma (snd h) (snd x) (TPath (ty_dshift B) (app (equiv_fun f) (fst h)) v).
Proof.
  intros HG Hv Hx Eh0.
  assert (HGca : wf_ty (c :: a :: phi) Gamma (TGlue a T f B)) by (eapply wf_ty_incl; [exact HG | inc_cof]).
  assert (Hxca : has_ty (c :: a :: phi) Gamma x (hfiber (TGlue a T f B) B (unglue_fun a f) v))
    by (eapply has_ty_incl; [exact Hx | inc_cof]).
  assert (Hvca : has_ty (c :: a :: phi) Gamma v B) by (eapply has_ty_incl; [exact Hv | inc_cof]).
  destruct (fib_pair_face _ _ _ _ _ _ _ _ HGca ltac:(apply E_hyp; right; now left) Hvca Hxca)
    as (HTca & HPca & H1a & H2a).
  try rewrite hfiber_def in Eh0; unfold hfiber in Eh0.
  rewrite <- hfiber_path_ty in H2a.
  pose proof (Typing.E_fst_beta _ _ _ _ _ _ HTca HPca H1a H2a) as Ef1.
  pose proof (Typing.E_snd_beta _ _ _ _ _ _ HTca HPca H1a H2a) as Es1.
  assert (Ef : tm_eq (c :: a :: phi) Gamma (fst h) (fst x) T)
    by exact (E_trans _ _ _ _ _ _ (Typing.E_fst _ _ _ _ _ _ Eh0) Ef1).
  assert (Eh : tm_eq (c :: a :: phi) Gamma (snd h) (snd x)
    (TPath (ty_dshift B) (app (equiv_fun f) (fst h)) v)).
  { rewrite <- hfiber_path_ty.
    pose proof (ty_eq_subst1_arg _ _ _ _ _ _ (wf_ty_wf_ctx _ _ _ HTca) HPca H1a (E_sym _ _ _ _ _ Ef)) as TE.
    exact (E_trans _ _ _ _ _ _ (Typing.E_snd _ _ _ _ _ _ Eh0) (Typing.E_conv _ _ _ _ _ _ Es1 TE)). }
  split; [exact Ef | exact Eh].
Qed.

(** Theorem 9: a partial element [x] of [unglue_fun]'s fiber over [v]
    on [c] extended to a total one, equal to [x] on [c], given an
    element [h] of [f]'s fiber where [a] holds, equal to [x]'s parts
    where both hold. *)
Lemma fib_glue_typed phi Gamma a T f B h v c x :
  wf_ty phi Gamma (TGlue a T f B) -> has_ty phi Gamma v B ->
  has_ty (c :: phi) Gamma x (hfiber (TGlue a T f B) B (unglue_fun a f) v) ->
  has_ty (a :: phi) Gamma h (hfiber T B (equiv_fun f) v) ->
  tm_eq (c :: a :: phi) Gamma h (pair (fst x) (snd x)) (hfiber T B (equiv_fun f) v) ->
  has_ty phi Gamma (fib_glue a f B h v c x) (hfiber (TGlue a T f B) B (unglue_fun a f) v) /\
  tm_eq (c :: phi) Gamma (fib_glue a f B h v c x) x (hfiber (TGlue a T f B) B (unglue_fun a f) v).
Proof.
  intros HG Hv Hx Hh Eh0; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  assert (HGc : wf_ty (c :: phi) Gamma (TGlue a T f B)) by (eapply wf_ty_incl; [exact HG | inc_cof]).
  assert (Hvc := has_ty_cof_weaken _ c _ _ _ Hv).
  destruct (fib_parts _ _ _ _ _ _ _ _ HGc Hvc Hx) as (H1 & H2 & H3).
  destruct (fib_glue_eqs _ _ _ _ _ _ _ _ _ _ HG Hv Hx Eh0) as [Ef Eh].
  pose proof (has_ty_wglue_path _ _ _ _ _ _ _ _ _ _ _ HG Hh Hv H2 Eh) as Hw.
  pose proof (has_ty_wglue_path_line _ _ _ _ _ _ _ _ _ _ _ HG Hh Hv H2 Eh) as HL.
  pose proof (hfiber_wf _ _ _ _ _ _ HG HB (has_ty_unglue_fun _ _ _ _ _ _ HG) Hv) as HF.
  try rewrite hfiber_def in HF |- *; unfold hfiber in HF |- *.
  destruct (wf_sigma_inv _ _ _ _ HF) as [_ HP].
  split.
  - unfold fib_glue; apply Typing.T_pair; [exact HG | exact HP | exact Hw |].
    rewrite hfiber_path_ty; apply (Typing.T_conv _ _ _ _ _ HL), Typing.TE_path.
    + apply Typing.TE_refl, wf_ty_dshift; exact HB.
    + rewrite ty_dsubst1_shift; apply E_sym, (unglue_fun_app _ _ _ T); [exact HG | exact Hw].
    + rewrite ty_dsubst1_shift; apply Typing.E_refl; exact Hv.
  - pose proof (wglue_path_face _ _ _ _ _ _ _ _ _ _ _ HG Hh Hv H1 H3 Eh Ef) as Ew.
    pose proof (wglue_path_line_face _ _ _ _ _ _ _ _ _ _ _ HG Hh Hv H1 H3 Eh Ef) as EL.
    assert (Hwc : has_ty (c :: phi) Gamma (wglue_path a f B h v c (snd x)) (TGlue a T f B))
      by (eapply has_ty_incl; [exact Hw | inc_cof]).
    assert (Eu : tm_eq (c :: phi) Gamma (unglue a f (fst x))
      (app (unglue_fun a f) (wglue_path a f B h v c (snd x))) B).
    { apply E_sym, (E_trans _ _ _ _ _ _ (unglue_fun_app _ _ _ T _ _ _ HGc Hwc)).
      apply (Typing.E_unglue _ _ _ _ T); [exact Hwc | apply E_hyp; now left | apply E_hyp; now left | | exact Ew].
      apply Typing.E_refl; eapply has_ty_incl; [exact Hf | inc_cof]. }
    unfold fib_glue.
    apply (E_trans _ _ _ (pair (fst x) (snd x))); [| apply E_sym, Typing.E_pair_eta; exact Hx].
    apply Typing.E_pair; [exact HGc | eapply wf_ty_incl; [exact HP | inc_cof] | exact Ew |].
    rewrite hfiber_path_ty; apply (Typing.E_conv _ _ _ _ _ _ EL), Typing.TE_path.
    + apply Typing.TE_refl, wf_ty_dshift; eapply wf_ty_incl; [exact HB | inc_cof].
    + rewrite ty_dsubst1_shift; exact Eu.
    + rewrite ty_dsubst1_shift; apply Typing.E_refl; exact Hvc.
Qed.

(** Theorem 9 with Lemma 7: the extension at Lemma 7's operation. *)
Lemma fib_extend_typed phi Gamma a T f B v c x :
  wf_ty phi Gamma (TGlue a T f B) -> has_ty phi Gamma v B ->
  has_ty (c :: phi) Gamma x (hfiber (TGlue a T f B) B (unglue_fun a f) v) ->
  has_ty phi Gamma (fib_extend a T f B v c x) (hfiber (TGlue a T f B) B (unglue_fun a f) v) /\
  tm_eq (c :: phi) Gamma (fib_extend a T f B v c x) x (hfiber (TGlue a T f B) B (unglue_fun a f) v).
Proof.
  intros HG Hv Hx; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  assert (Hva := has_ty_cof_weaken _ a _ _ _ Hv).
  pose proof (has_ty_equiv_contr _ _ _ _ _ _ Hf Hva) as Hk.
  pose proof (hfiber_wf _ _ _ _ _ _ HT (wf_ty_cof_le _ _ _ HB _ (cof_le_tl _ _))
    (has_ty_equiv_fun _ _ _ _ _ Hf) Hva) as HFf.
  assert (HGca : wf_ty (c :: a :: phi) Gamma (TGlue a T f B)) by (eapply wf_ty_incl; [exact HG | inc_cof]).
  assert (Hxca : has_ty (c :: a :: phi) Gamma x (hfiber (TGlue a T f B) B (unglue_fun a f) v))
    by (eapply has_ty_incl; [exact Hx | inc_cof]).
  assert (Hvca : has_ty (c :: a :: phi) Gamma v B) by (eapply has_ty_incl; [exact Hv | inc_cof]).
  destruct (fib_pair_face _ _ _ _ _ _ _ _ HGca ltac:(apply E_hyp; right; now left) Hvca Hxca)
    as (HTca & HPca & H1a & H2a).
  assert (Hxf : has_ty (c :: a :: phi) Gamma (pair (fst x) (snd x)) (hfiber T B (equiv_fun f) v)).
  { try rewrite hfiber_def; unfold hfiber; apply Typing.T_pair; try assumption.
    now rewrite hfiber_path_ty. }
  destruct (has_ty_contr_extend _ _ _ _ _ _ HFf Hk Hxf) as [Hh Eh0].
  exact (fib_glue_typed _ _ _ _ _ _ _ _ _ _ HG Hv Hx Hh Eh0).
Qed.
