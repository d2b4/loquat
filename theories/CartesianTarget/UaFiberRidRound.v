(** Part (t5c) of docs/plans/d4-d5-cons.md, in C5, its first piece:
    each map between the fibre by paths and the fibre by reversed
    identity types after the other joined to the identity by a path in
    the fibre, by UaPathRid.v's [rid_round] in its second component in
    the reversed fibre ([fib_rid_round], [fib_rid_round_typed]) and by
    [rpath_round] in the fibre by paths ([fib_rpath_round],
    [fib_rpath_round_typed]); with [rid_to_path] at equal left ends and
    equal elements ([rid_to_path_cong]), from UaIdSym.v's
    [id_sym_cong].

    Source: Written here, following UaFiberRound.v, whose header gives
    the source, with each identity type reversed by UaPathRid.v's maps.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping UaIdRound UaFiberId UaRetract UaIdSym UaPathRid
  UaFiberRid.
From Loquat.CartesianTarget Require RowWeakGlueTyping Typing Presupposition.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** [rid_to_path] at equal left ends and equal elements. *)
Lemma rid_to_path_cong phi Gamma A a0 a0' a1 q q' :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
  tm_eq phi Gamma a0 a0' A -> tm_eq phi Gamma q q' (TId A a1 a0) ->
  tm_eq phi Gamma (rid_to_path A a0 a1 q) (rid_to_path A a0' a1 q') (TPath (ty_dshift A) a0 a1).
Proof.
  intros HA Ha0 Ha1 E0 E.
  exact (id_to_path_eq _ _ _ _ _ _ _ HA Ha0 Ha1 (id_sym_cong _ _ _ _ _ _ _ _ HA Ha1 Ha0 E0 E)).
Qed.

(** * The round trips in the fibres *)

Lemma fib_rid_round_start phi Gamma T B f b v :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma v (hfiber_rid T B f b) ->
  tm_eq phi Gamma (app (fib_to_rid B b) (app (fib_of_rid B f b) v))
    (pair (fst v) (path_to_rid B b (rid_to_path B (app f (fst v)) b (snd v)))) (hfiber_rid T B f b).
Proof.
  intros HT HB Hf Hb Hv.
  pose proof (fib_of_rid_beta _ _ _ _ _ _ _ HT HB Hf Hb Hv) as Ein.
  pose proof (proj2 (Presupposition.tm_eq_has_ty _ _ _ _ _ Ein)) as HX.
  pose proof (E_app _ _ _ _ _ _ _ _ (Typing.E_refl _ _ _ _ (fib_to_rid_typed _ _ _ _ _ _ HT HB Hf Hb)) Ein) as Eap;
    rewrite ty_subst1_shift in Eap.
  pose proof (fib_to_rid_beta _ _ _ _ _ _ _ HT HB Hf Hb HX) as Eb.
  destruct (hfiber_rid_parts _ _ _ _ _ _ _ HT Hf Hv) as (Hx & Hfx & Hq).
  pose proof (rid_to_path_typed _ _ _ _ _ _ HB Hfx Hb Hq) as Hp.
  pose proof (hfiber_wf _ _ _ _ _ _ HT HB Hf Hb) as HH; try rewrite hfiber_def in HH; unfold hfiber in HH.
  destruct (wf_sigma_inv _ _ _ _ HH) as [_ HP].
  assert (Hp' : has_ty phi Gamma (rid_to_path B (app f (fst v)) b (snd v))
      (ty_subst1 (fst v) (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S f) (var 0)) (tm_ren S b))))
    by (rewrite hfiber_path_ty; exact Hp).
  pose proof (Typing.E_fst_beta _ _ _ _ _ _ HT HP Hx Hp') as Ef.
  pose proof (Typing.E_snd_beta _ _ _ _ _ _ HT HP Hx Hp') as Es; rewrite hfiber_path_ty in Es.
  assert (Eq2 : tm_eq phi Gamma (path_to_rid B b (snd (pair (fst v) (rid_to_path B (app f (fst v)) b (snd v)))))
      (path_to_rid B b (rid_to_path B (app f (fst v)) b (snd v)))
      (TId B b (app f (fst (pair (fst v) (rid_to_path B (app f (fst v)) b (snd v))))))).
  { apply (Typing.E_conv _ _ _ _ _ _ (path_to_rid_eq _ _ _ _ _ _ _ HB Hfx Hb Es)).
    apply Typing.TE_id; [apply Typing.TE_refl, HB | apply Typing.E_refl, Hb |].
    pose proof (E_app _ _ _ _ _ _ _ _ (Typing.E_refl _ _ _ _ Hf) (E_sym _ _ _ _ _ Ef)) as Ea;
      rewrite ty_subst1_shift in Ea; exact Ea. }
  pose proof (hfiber_rid_wf _ _ _ _ _ _ HT HB Hf Hb) as HI; unfold hfiber_rid in HI |- *.
  destruct (wf_sigma_inv _ _ _ _ HI) as [_ HQ].
  apply (E_trans _ _ _ _ _ _ Eap), (E_trans _ _ _ _ _ _ Eb).
  apply Typing.E_pair; [exact HT | exact HQ | exact Ef | rewrite hfiber_rid_ty; exact Eq2].
Qed.

Lemma fib_rpath_round_start phi Gamma T B f b v :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma v (hfiber T B f b) ->
  tm_eq phi Gamma (app (fib_of_rid B f b) (app (fib_to_rid B b) v))
    (pair (fst v) (rid_to_path B (app f (fst v)) b (path_to_rid B b (snd v)))) (hfiber T B f b).
Proof.
  intros HT HB Hf Hb Hv.
  pose proof (fib_to_rid_beta _ _ _ _ _ _ _ HT HB Hf Hb Hv) as Ein.
  pose proof (proj2 (Presupposition.tm_eq_has_ty _ _ _ _ _ Ein)) as HX.
  pose proof (E_app _ _ _ _ _ _ _ _ (Typing.E_refl _ _ _ _ (fib_of_rid_typed _ _ _ _ _ _ HT HB Hf Hb)) Ein) as Eap;
    rewrite ty_subst1_shift in Eap.
  pose proof (fib_of_rid_beta _ _ _ _ _ _ _ HT HB Hf Hb HX) as Eb.
  destruct (hfiber_parts _ _ _ _ _ _ _ HT Hf Hv) as (Hx & Hfx & Hp).
  pose proof (path_to_rid_typed _ _ _ _ _ _ HB Hfx Hb Hp) as Hq.
  pose proof (hfiber_rid_wf _ _ _ _ _ _ HT HB Hf Hb) as HI; unfold hfiber_rid in HI.
  destruct (wf_sigma_inv _ _ _ _ HI) as [_ HQ].
  assert (Hq' : has_ty phi Gamma (path_to_rid B b (snd v))
      (ty_subst1 (fst v) (TId (ty_ren S B) (tm_ren S b) (app (tm_ren S f) (var 0)))))
    by (rewrite hfiber_rid_ty; exact Hq).
  pose proof (Typing.E_fst_beta _ _ _ _ _ _ HT HQ Hx Hq') as Ef.
  pose proof (Typing.E_snd_beta _ _ _ _ _ _ HT HQ Hx Hq') as Es; rewrite hfiber_rid_ty in Es.
  set (X := pair (fst v) (path_to_rid B b (snd v))) in *.
  pose proof (proj1 (Presupposition.tm_eq_has_ty _ _ _ _ _ Ef)) as HfX.
  pose proof (Typing.T_app _ _ _ _ _ _ Hf HfX) as HfX'; rewrite ty_subst1_shift in HfX'.
  assert (Ea : tm_eq phi Gamma (app f (fst X)) (app f (fst v)) B).
  { pose proof (E_app _ _ _ _ _ _ _ _ (Typing.E_refl _ _ _ _ Hf) Ef) as Ea;
      rewrite ty_subst1_shift in Ea; exact Ea. }
  assert (Es' : tm_eq phi Gamma (snd X) (path_to_rid B b (snd v)) (TId B b (app f (fst X)))).
  { apply (Typing.E_conv _ _ _ _ _ _ Es).
    apply Typing.TE_id; [apply Typing.TE_refl, HB | apply Typing.E_refl, Hb | apply E_sym, Ea]. }
  pose proof (rid_to_path_cong _ _ _ _ _ _ _ _ HB HfX' Hb Ea Es') as Eq2.
  pose proof (hfiber_wf _ _ _ _ _ _ HT HB Hf Hb) as HH; try rewrite hfiber_def in HH |- *; unfold hfiber in HH |- *.
  destruct (wf_sigma_inv _ _ _ _ HH) as [_ HP].
  apply (E_trans _ _ _ _ _ _ Eap), (E_trans _ _ _ _ _ _ Eb).
  apply Typing.E_pair; [exact HT | exact HP | exact Ef | rewrite hfiber_path_ty; exact Eq2].
Qed.

(** The path from [fib_to_rid (fib_of_rid v)] to [v], by [rid_round]. *)
Definition fib_rid_round (B : ty) (f b v : tm) : tm := sig_path v (rid_round B (app f (fst v)) b (snd v)).

Theorem fib_rid_round_typed phi Gamma T B f b v :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma v (hfiber_rid T B f b) ->
  has_ty phi Gamma (fib_rid_round B f b v)
    (TPath (ty_dshift (hfiber_rid T B f b)) (app (fib_to_rid B b) (app (fib_of_rid B f b) v)) v).
Proof.
  intros HT HB Hf Hb Hv.
  destruct (hfiber_rid_parts _ _ _ _ _ _ _ HT Hf Hv) as (Hx & Hfx & Hq).
  pose proof (rid_round_typed _ _ _ _ _ _ HB Hfx Hb Hq) as HL.
  pose proof (fib_rid_round_start _ _ _ _ _ _ _ HT HB Hf Hb Hv) as E.
  pose proof (hfiber_rid_wf _ _ _ _ _ _ HT HB Hf Hb) as HI; unfold hfiber_rid in HI, Hv, E |- *.
  destruct (wf_sigma_inv _ _ _ _ HI) as [_ HP].
  rewrite <- hfiber_rid_ty in HL.
  pose proof (sig_path_typed _ _ _ _ _ _ _ HT HP Hv HL) as HS.
  apply (Typing.T_conv _ _ _ _ _ HS).
  apply Typing.TE_path; rewrite ?ty_dsubst1_shift; [apply Typing.TE_refl, wf_ty_dshift, HI | apply E_sym, E |
    apply Typing.E_refl, Hv].
Qed.

(** The path from [fib_of_rid (fib_to_rid v)] to [v], by [rpath_round]. *)
Definition fib_rpath_round (B : ty) (f b v : tm) : tm := sig_path v (rpath_round B (app f (fst v)) b (snd v)).

Theorem fib_rpath_round_typed phi Gamma T B f b v :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma v (hfiber T B f b) ->
  has_ty phi Gamma (fib_rpath_round B f b v)
    (TPath (ty_dshift (hfiber T B f b)) (app (fib_of_rid B f b) (app (fib_to_rid B b) v)) v).
Proof.
  intros HT HB Hf Hb Hv.
  destruct (hfiber_parts _ _ _ _ _ _ _ HT Hf Hv) as (Hx & Hfx & Hp).
  pose proof (rpath_round_typed _ _ _ _ _ _ HB Hfx Hb Hp) as HL.
  pose proof (fib_rpath_round_start _ _ _ _ _ _ _ HT HB Hf Hb Hv) as E.
  pose proof (hfiber_wf _ _ _ _ _ _ HT HB Hf Hb) as HH; try rewrite hfiber_def in HH, Hv, E |- *;
    unfold hfiber in HH, Hv, E |- *.
  destruct (wf_sigma_inv _ _ _ _ HH) as [_ HP].
  rewrite <- hfiber_path_ty in HL.
  pose proof (sig_path_typed _ _ _ _ _ _ _ HT HP Hv HL) as HS.
  apply (Typing.T_conv _ _ _ _ _ HS).
  apply Typing.TE_path; rewrite ?ty_dsubst1_shift; [apply Typing.TE_refl, wf_ty_dshift, HH | apply E_sym, E |
    apply Typing.E_refl, Hv].
Qed.
