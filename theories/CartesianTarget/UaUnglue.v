(** Lemma 7's converse at [unglue] in C5, its first half (part (u2) of
    docs/plans/d4-d5-cons.md): [unglue] as a function [unglue_fun a f]
    from the Glue type [TGlue a T f B] to its base [B]
    ([has_ty_unglue_fun]), which computes to [unglue a f g] at [g]
    ([unglue_fun_app]), and the centre of its fiber over each [v : B]
    ([has_ty_unglue_centre]): the weak glue of UaWeakGlue.v at the
    centre of [f]'s fiber over [v] where [a] holds, with the false
    cofibration and [abort] for the tube, paired with its path to [v].

    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1, the proof of Theorem 9 (p. 16), its
    element [b̃] and path [α̃] at [ψ] false, the centre that the proof
    of Lemma 5 (p. 12) takes as [contr []]. The paper's [t] and [β]
    come by Lemma 7 (p. 13), a composition from the centre of [f]'s
    fiber with an empty system at [ψ] false; this file takes that
    centre itself. The contraction, Lemma 5's path at
    [ψ = (i = 0) ∨ (i = 1)], is not here.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping UaWeakGlue.
From Loquat.CartesianTarget Require RowWeakGlueTyping Typing.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** Close an inclusion of explicit lists of cofibrations. *)
Local Ltac inc_cof := intros ? ?; rewrite ?cshift_ctx_cons in *; simpl in *; tauto.

(** ** [unglue] as a function *)

Definition unglue_fun (a : cof) (f : tm) : tm := lam (unglue a (tm_ren S f) (var 0)).

Lemma has_ty_unglue_body phi Gamma a T f B :
  wf_ty phi Gamma (TGlue a T f B) ->
  has_ty phi (TGlue a T f B :: Gamma) (unglue a (tm_ren S f) (var 0)) (ty_ren S B).
Proof.
  intros HG; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  assert (HC : wf_ctx phi (TGlue a T f B :: Gamma))
    by (apply Typing.C_cons; [exact (wf_ty_wf_ctx _ _ _ HB) | exact HG]).
  apply (Typing.T_unglue _ _ _ (ty_ren S T)).
  - exact (wf_ty_weaken _ _ _ _ HG HC).
  - rewrite <- ty_ren_equiv; apply has_ty_weaken; [exact Hf | exact (wf_ctx_cof_weaken _ _ _ HC)].
  - apply Typing.T_var; [exact HC | constructor].
Qed.

Lemma has_ty_unglue_fun phi Gamma a T f B :
  wf_ty phi Gamma (TGlue a T f B) ->
  has_ty phi Gamma (unglue_fun a f) (TPi (TGlue a T f B) (ty_ren S B)).
Proof.
  intros HG; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & _ & _).
  assert (HC : wf_ctx phi (TGlue a T f B :: Gamma))
    by (apply Typing.C_cons; [exact (wf_ty_wf_ctx _ _ _ HB) | exact HG]).
  unfold unglue_fun; apply Typing.T_lam; [exact HG | exact (wf_ty_weaken _ _ _ _ HB HC) |].
  exact (has_ty_unglue_body _ _ _ _ _ _ HG).
Qed.

Lemma unglue_fun_app phi Gamma a T f B g :
  wf_ty phi Gamma (TGlue a T f B) -> has_ty phi Gamma g (TGlue a T f B) ->
  tm_eq phi Gamma (app (unglue_fun a f) g) (unglue a f g) B.
Proof.
  intros HG Hg.
  pose proof (Typing.E_app_beta _ _ _ _ _ _ HG (has_ty_unglue_body _ _ _ _ _ _ HG) Hg) as E.
  rewrite ty_subst1_shift in E; unfold unglue_fun; cbn in E.
  change (Syntax.tm_subst (Syntax.scons g Syntax.var) (tm_ren S f))
    with (Syntax.tm_subst1 g (tm_ren S f)) in E.
  rewrite tm_subst1_shift in E; exact E.
Qed.

(** ** The centre of its fiber *)

(** Theorem 9's [(b̃, α̃)] at [ψ] false: the weak glue at the centre of
    [f]'s fiber over [v], and its path to [v]. *)
Definition unglue_centre (a : cof) (f : tm) (B : ty) (v : tm) : tm :=
  pair (wglue_path a f B (fst (app (snd f) v)) v cbot abort)
    (wglue_path_line a f B (fst (app (snd f) v)) v cbot abort).

Lemma has_ty_unglue_centre phi Gamma a T f B v :
  wf_ty phi Gamma (TGlue a T f B) -> has_ty phi Gamma v B ->
  has_ty phi Gamma (unglue_centre a f B v) (hfiber (TGlue a T f B) B (unglue_fun a f) v).
Proof.
  intros HG Hv; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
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
  pose proof (has_ty_wglue_path _ _ _ _ _ _ _ _ _ _ _ HG Hh Hv Hp Eh) as Hw.
  pose proof (has_ty_wglue_path_line _ _ _ _ _ _ _ _ _ _ _ HG Hh Hv Hp Eh) as HL.
  pose proof (hfiber_wf _ _ _ _ _ _ HG HB (has_ty_unglue_fun _ _ _ _ _ _ HG) Hv) as HF.
  try rewrite hfiber_def in HF |- *; unfold hfiber in HF |- *.
  destruct (wf_sigma_inv _ _ _ _ HF) as [_ HP].
  unfold unglue_centre; apply Typing.T_pair; [exact HG | exact HP | exact Hw |].
  rewrite hfiber_path_ty; apply (Typing.T_conv _ _ _ _ _ HL), Typing.TE_path.
  - apply Typing.TE_refl, wf_ty_dshift; exact HB.
  - rewrite ty_dsubst1_shift; apply E_sym, (unglue_fun_app _ _ _ T); [exact HG | exact Hw].
  - rewrite ty_dsubst1_shift; apply Typing.E_refl; exact Hv.
Qed.
