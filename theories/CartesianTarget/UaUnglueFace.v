(** Where the cofibration [a] of [TGlue a T f B] holds, the parts of
    Lemma 7's converse at [unglue] in C5 are those of [f] (part (u3a)
    of docs/plans/d4-d5-cons.md): [unglue_fun a f] is [f]'s function
    ([unglue_fun_face]), the fiber of [unglue_fun] over [v] is [f]'s
    ([unglue_fiber_face]), the pair of UaWeakGlue.v's [wglue_path] and
    its path is the element [h] of [f]'s fiber it glues
    ([wglue_pair_face]), and so UaUnglue.v's [unglue_centre] is the
    centre of [f]'s fiber ([unglue_centre_face]). With them, a path
    at a fresh dimension [i] is its ends where [i = 0] and where
    [i = 1] ([papp_shift_end0], [papp_shift_end1]).

    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1, Section 7.2 (p. 16): [unglue] extends
    [f] where [φ] holds, and footnote 11 (p. 32): the proof of
    Theorem 9 can be given so that it extends [f.2]; these lemmas are
    the faces that proof needs.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping UaWeakGlue UaUnglue UaUnglueEquiv.
From Loquat.CartesianTarget Require RowWeakGlueTyping Typing ComGlueLaws.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** Close an inclusion of explicit lists of cofibrations. *)
Local Ltac inc_cof := intros ? ?; rewrite ?cshift_ctx_cons in *; simpl in *; tauto.

(** Where [a] holds, the variable of a context extended by [T] is in the Glue type. *)
Lemma unglue_var_glue phi Gamma a T f B :
  wf_ty phi Gamma (TGlue a T f B) -> entails phi a ->
  wf_ty phi (T :: Gamma) (TGlue a (ty_ren S T) (tm_ren S f) (ty_ren S B)) /\
  has_ty phi (T :: Gamma) (var 0) (TGlue a (ty_ren S T) (tm_ren S f) (ty_ren S B)).
Proof.
  intros HG Ha; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  pose proof (wf_ty_cof_le _ _ _ HT _ (cof_le_cut _ _ Ha)) as HT'.
  assert (HC : wf_ctx phi (T :: Gamma)) by (apply Typing.C_cons; [exact (wf_ty_wf_ctx _ _ _ HT') | exact HT']).
  assert (HG1 : wf_ty phi (T :: Gamma) (TGlue a (ty_ren S T) (tm_ren S f) (ty_ren S B)))
    by exact (wf_ty_weaken _ _ _ _ HG HC).
  split; [exact HG1 |].
  apply (Typing.T_conv _ _ _ (ty_ren S T)); [apply Typing.T_var; [exact HC | constructor] |].
  apply Typing.TE_sym, Typing.TE_glue_face; [exact HG1 | exact Ha].
Qed.

(** Where [a] holds, [unglue_fun] is [f]'s function. *)
Lemma unglue_fun_face phi Gamma a T f B :
  wf_ty phi Gamma (TGlue a T f B) -> entails phi a ->
  tm_eq phi Gamma (unglue_fun a f) (equiv_fun f) (TPi T (ty_ren S B)).
Proof.
  intros HG Ha; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  pose proof (wf_ty_cof_le _ _ _ HT _ (cof_le_cut _ _ Ha)) as HT'.
  pose proof (has_ty_cof_cut _ _ _ _ _ Ha Hf) as Hf'.
  pose proof (has_ty_equiv_fun _ _ _ _ _ Hf') as HF.
  destruct (unglue_var_glue _ _ _ _ _ _ HG Ha) as [HG1 Hx].
  apply (E_trans _ _ _ (lam (app (tm_ren S (equiv_fun f)) (var 0)))); [| apply E_sym, Typing.E_lam_eta; exact HF].
  unfold unglue_fun; apply Typing.E_lam; [exact HT' |].
  exact (Typing.E_unglue_face _ _ _ _ _ _ _ Hx Ha).
Qed.

(** Where [a] holds, [unglue_fun]'s fiber is [f]'s. *)
Lemma unglue_fiber_face phi Gamma a T f B v :
  wf_ty phi Gamma (TGlue a T f B) -> entails phi a -> has_ty phi Gamma v B ->
  ty_eq phi Gamma (hfiber (TGlue a T f B) B (unglue_fun a f) v) (hfiber T B (equiv_fun f) v).
Proof.
  intros HG Ha Hv; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  pose proof (wf_ty_cof_le _ _ _ HT _ (cof_le_cut _ _ Ha)) as HT'.
  destruct (unglue_var_glue _ _ _ _ _ _ HG Ha) as [HG1 Hx].
  assert (HC : wf_ctx phi (T :: Gamma)) by (apply Typing.C_cons; [exact (wf_ty_wf_ctx _ _ _ HT') | exact HT']).
  apply (Typing.TE_trans _ _ _ (hfiber T B (unglue_fun a f) v)).
  - apply hfiber_eq; [exact HG | exact (Typing.TE_glue_face _ _ _ _ _ _ HG Ha) |
      apply Typing.TE_refl; exact HB | exact (has_ty_unglue_fun _ _ _ _ _ _ HG) | exact Hv].
  - try rewrite !hfiber_def; unfold hfiber.
    apply Typing.TE_sigma; [exact HT' | apply Typing.TE_refl; exact HT' |].
    apply Typing.TE_path.
    + apply Typing.TE_refl, wf_ty_dshift, wf_ty_weaken; [exact HB | exact HC].
    + rewrite ty_dsubst1_shift, unglue_fun_ren.
      exact (E_trans _ _ _ _ _ _ (unglue_fun_app _ _ _ _ _ _ _ HG1 Hx) (Typing.E_unglue_face _ _ _ _ _ _ _ Hx Ha)).
    + rewrite ty_dsubst1_shift; apply Typing.E_refl; exact (has_ty_weaken _ _ _ _ _ Hv HC).
Qed.

(** Where [a] holds, the pair of [wglue_path] and its path is [h]. *)
Lemma wglue_pair_face phi Gamma a T f B h b c p v :
  wf_ty phi Gamma (TGlue a T f B) -> entails phi a ->
  has_ty (a :: phi) Gamma h (hfiber T B (equiv_fun f) b) ->
  has_ty phi Gamma b B ->
  has_ty (c :: phi) Gamma p (TPath (ty_dshift B) v b) ->
  tm_eq (c :: a :: phi) Gamma (snd h) p (TPath (ty_dshift B) (app (equiv_fun f) (fst h)) b) ->
  tm_eq phi Gamma (pair (wglue_path a f B h b c p) (wglue_path_line a f B h b c p)) h
    (hfiber T B (equiv_fun f) b).
Proof.
  intros HG Ha Hh Hb Hp Eh; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  pose proof (wf_ty_cof_le _ _ _ HT _ (cof_le_cut _ _ Ha)) as HT'.
  pose proof (has_ty_cof_cut _ _ _ _ _ Ha Hf) as Hf'.
  pose proof (has_ty_equiv_fun _ _ _ _ _ Hf') as HF.
  pose proof (has_ty_cof_cut _ _ _ _ _ Ha Hh) as Hh'.
  pose proof (has_ty_wglue_path _ _ _ _ _ _ _ _ _ _ _ HG Hh Hb Hp Eh) as Hw.
  pose proof (has_ty_wglue_path_line _ _ _ _ _ _ _ _ _ _ _ HG Hh Hb Hp Eh) as HL.
  pose proof (kan_ok_wglue_path _ _ _ _ _ _ _ _ _ _ _ HG Hh Hb Hp Eh) as Hk.
  pose proof (has_ty_fiber_snd _ _ _ _ _ _ _ Hh') as Hs.
  pose proof (hfiber_wf _ _ _ _ _ _ HT' HB HF Hb) as HFf.
  set (w := wglue_path a f B h b c p) in *; set (l := wglue_path_line a f B h b c p) in *.
  assert (Ew : tm_eq phi Gamma w (fst h) T).
  { apply (Typing.E_conv _ _ _ _ (TGlue a T f B)); [| exact (Typing.TE_glue_face _ _ _ _ _ _ HG Ha)].
    unfold w, wglue_path; apply Typing.E_glue_face; [exact Hw | exact Ha]. }
  assert (Ea : tm_eq phi Gamma (app (equiv_fun f) w) (app (equiv_fun f) (fst h)) B).
  { pose proof (Typing.E_app _ _ _ _ _ _ _ _ (Typing.E_refl _ _ _ _ HF) Ew) as E.
    rewrite ty_subst1_shift in E; exact E. }
  assert (EL : tm_eq phi Gamma l (snd h) (TPath (ty_dshift B) (app (equiv_fun f) (fst h)) b)).
  { apply (E_trans _ _ _ (plam (papp (tm_dshift (snd h)) (dvar 0)))); [| apply E_sym, Typing.E_path_eta; exact Hs].
    apply Typing.E_plam.
    - apply (Typing.T_conv _ _ _ _ _ HL), Typing.TE_path.
      + apply Typing.TE_refl, wf_ty_dshift; exact HB.
      + rewrite ty_dsubst1_shift; exact (E_trans _ _ _ _ _ _ (Typing.E_unglue_face _ _ _ _ _ _ _ Hw Ha) Ea).
      + rewrite ty_dsubst1_shift; apply Typing.E_refl; exact Hb.
    - pose proof (fill_tube phi Gamma (ty_dshift B) d1 d0 (cor a c) _ b Hk) as Et.
      pose proof Hk as Hk'; try rewrite kan_ok_def in Hk'.
      pose proof (proj1 (proj2 Hk')) as Ht.
      assert (Hle : cof_le (cshift_ctx phi) (cshift (cor a c) :: cshift_ctx phi)).
      { apply cof_le_cut, (CartesianInterval_Conj.Stability.entails_le (cshift a :: cshift_ctx phi)).
        - apply E_or_l, E_hyp; now left.
        - exact (CartesianInterval_Conj.Stability.cof_le_shift _ _ (cof_le_cut _ _ Ha)). }
      pose proof (KanSystems.tm_eq_cof_le _ _ _ _ _ _ Et Hle) as Et'.
      apply (E_trans _ _ _ _ _ _ Et').
      apply (E_split_l _ _ (ty_dshift B)); [exact (has_ty_cof_le _ _ _ _ Ht _ Hle) |].
      apply (CartesianInterval_Conj.Stability.entails_le (cshift a :: cshift_ctx phi));
        [apply E_hyp; now left | exact (CartesianInterval_Conj.Stability.cof_le_shift _ _ (cof_le_cut _ _ Ha))]. }
  try rewrite hfiber_def in HFf, Hh' |- *; unfold hfiber in HFf, Hh' |- *.
  destruct (wf_sigma_inv _ _ _ _ HFf) as [_ HP].
  apply (E_trans _ _ _ (pair (fst h) (snd h))); [| apply E_sym, Typing.E_pair_eta; exact Hh'].
  apply Typing.E_pair; [exact HT' | exact HP | exact Ew |].
  rewrite hfiber_path_ty; apply (Typing.E_conv _ _ _ _ _ _ EL), Typing.TE_path.
  - apply Typing.TE_refl, wf_ty_dshift; exact HB.
  - rewrite ty_dsubst1_shift; exact (E_sym _ _ _ _ _ Ea).
  - rewrite ty_dsubst1_shift; apply Typing.E_refl; exact Hb.
Qed.

(** Where [a] holds, [unglue_centre] is the centre of [f]'s fiber. *)
Lemma unglue_centre_face phi Gamma a T f B v :
  wf_ty phi Gamma (TGlue a T f B) -> entails phi a -> has_ty phi Gamma v B ->
  tm_eq phi Gamma (unglue_centre a f B v) (fst (app (snd f) v)) (hfiber T B (equiv_fun f) v).
Proof.
  intros HG Ha Hv; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  assert (Hh : has_ty (a :: phi) Gamma (fst (app (snd f) v)) (hfiber T B (equiv_fun f) v)).
  { pose proof (has_ty_equiv_contr _ _ _ _ _ _ Hf (has_ty_cof_weaken _ _ _ _ _ Hv)) as Hc.
    try rewrite contractible_def in Hc; exact (Typing.T_fst _ _ _ _ _ Hc). }
  assert (Hp : has_ty (cbot :: phi) Gamma abort (TPath (ty_dshift B) v v)).
  { apply Typing.T_abort; [apply E_hyp; now left |].
    apply Typing.W_path; [| rewrite ty_dsubst1_shift; exact (has_ty_cof_weaken _ _ _ _ _ Hv)..].
    apply wf_ty_dshift; eapply wf_ty_incl; [exact HB | inc_cof]. }
  assert (Eh : tm_eq (cbot :: a :: phi) Gamma (snd (fst (app (snd f) v))) abort
    (TPath (ty_dshift B) (app (equiv_fun f) (fst (fst (app (snd f) v)))) v)).
  { apply E_absurd; [apply E_hyp; now left |].
    exact (has_ty_cof_weaken _ _ _ _ _ (has_ty_fiber_snd _ _ _ _ _ _ _ Hh)). }
  exact (wglue_pair_face _ _ _ _ _ _ _ _ _ _ _ HG Ha Hh Hv Hp Eh).
Qed.

(** ** Paths at a fresh dimension *)

(** A path at a fresh dimension [i], where [i = r]. *)
Lemma papp_shift_cof phi Gamma A a0 a1 p r :
  has_ty phi Gamma p (TPath (ty_dshift A) a0 a1) ->
  tm_eq (ceq (dvar 0) r :: cshift_ctx phi) (dshift_ctx Gamma) (papp (tm_dshift p) (dvar 0))
    (papp (tm_dshift p) r) (ty_dshift A).
Proof.
  intros Hp; pose proof (has_ty_dshift _ _ _ _ Hp) as H; rewrite ty_dshift_path in H.
  pose proof (has_ty_cof_weaken _ (ceq (dvar 0) r) _ _ _ H) as H'.
  pose proof (Typing.E_papp _ _ _ _ _ _ _ (dvar 0) r (Typing.E_refl _ _ _ _ H') ltac:(apply E_hyp; now left)) as E.
  rewrite ty_dsubst1_fill in E; exact E.
Qed.

(** A path weakened past a fresh dimension. *)
Lemma path_dshift_ty A a0 a1 :
  ty_dshift (TPath (ty_dshift A) a0 a1) = TPath (ty_dshift (ty_dshift A)) (tm_dshift a0) (tm_dshift a1).
Proof.
  transitivity (Syntax.TPath (Syntax.ty_dsubst (Syntax.dup Syntax.dshift) (Syntax.ty_dshift A))
    (tm_dshift a0) (tm_dshift a1)); [reflexivity |].
  rewrite ty_dsubst_up_shift; reflexivity.
Qed.

(** A path at a fresh dimension [i], where [i = 0] and where [i = 1]. *)
Lemma papp_shift_end0 phi Gamma A a0 a1 p :
  has_ty phi Gamma p (TPath (ty_dshift A) a0 a1) ->
  tm_eq (ceq (dvar 0) d0 :: cshift_ctx phi) (dshift_ctx Gamma) (papp (tm_dshift p) (dvar 0))
    (tm_dshift a0) (ty_dshift A).
Proof.
  intros Hp; apply (E_trans _ _ _ _ _ _ (papp_shift_cof _ _ _ _ _ _ d0 Hp)).
  pose proof (has_ty_dshift _ _ _ _ Hp) as H; rewrite path_dshift_ty in H.
  pose proof (Typing.E_papp0 _ _ _ _ _ _ (has_ty_cof_weaken _ (ceq (dvar 0) d0) _ _ _ H)) as E.
  rewrite ty_dsubst1_shift in E; exact E.
Qed.

Lemma papp_shift_end1 phi Gamma A a0 a1 p :
  has_ty phi Gamma p (TPath (ty_dshift A) a0 a1) ->
  tm_eq (ceq (dvar 0) d1 :: cshift_ctx phi) (dshift_ctx Gamma) (papp (tm_dshift p) (dvar 0))
    (tm_dshift a1) (ty_dshift A).
Proof.
  intros Hp; apply (E_trans _ _ _ _ _ _ (papp_shift_cof _ _ _ _ _ _ d1 Hp)).
  pose proof (has_ty_dshift _ _ _ _ Hp) as H; rewrite path_dshift_ty in H.
  pose proof (Typing.E_papp1 _ _ _ _ _ _ (has_ty_cof_weaken _ (ceq (dvar 0) d1) _ _ _ H)) as E.
  rewrite ty_dsubst1_shift in E; exact E.
Qed.

(** [f]'s fiber under a fresh dimension. *)
Lemma equiv_fiber_dshift T f B v :
  ty_dshift (hfiber T B (equiv_fun f) v)
  = hfiber (ty_dshift T) (ty_dshift B) (equiv_fun (tm_dshift f)) (tm_dshift v).
Proof.
  transitivity (Syntax.ty_dsubst Syntax.dshift (Equivalences.hfiber T B (equiv_fun f) v));
    [reflexivity |].
  rewrite ComGlueLaws.ty_dsubst_hfiber; reflexivity.
Qed.
