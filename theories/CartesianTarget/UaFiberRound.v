(** Part (u5b3) of docs/plans/d4-d5-cons.md, in C5: each map
    between the fibres after the other joined to the identity by a path
    in the fibre: by [id_round] in its second component in the fibre by
    identity types ([fib_id_round], [fib_id_round_typed]), and by
    [path_round] in the fibre by paths ([fib_path_round],
    [fib_path_round_typed]).
    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1, §9.1 (p. 24): the identity
    types and the path types of a type are equivalent, so that a type is
    contractible by paths if, and only if, it is by identity types; here
    for the fibres of a function, the translation of D5's.
    System: CartesianTarget. Layer: syntactic metatheory.
    License: MIT. *)
From Loquat.CartesianTarget Require Import WeakGlueTyping UaPathId UaIdRound UaPathRound UaFiberId UaFiberMaps UaRetract.
Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** * The round trips in the fibres *)

Lemma fib_id_round_start phi Gamma T B f b v :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma v (hfiber_id T B f b) ->
  tm_eq phi Gamma (app fib_to_id (app (fib_of_id B b) v)) (pair (fst v) (path_to_id (id_to_path B b (snd v))))
    (hfiber_id T B f b).
Proof.
  intros HT HB Hf Hb Hv.
  pose proof (fib_of_id_beta _ _ _ _ _ _ _ HT HB Hf Hb Hv) as Ein.
  pose proof (proj2 (Presupposition.tm_eq_has_ty _ _ _ _ _ Ein)) as HX.
  pose proof (E_app _ _ _ _ _ _ _ _ (Typing.E_refl _ _ _ _ (fib_to_id_typed _ _ _ _ _ _ HT HB Hf Hb)) Ein) as Eap;
    rewrite ty_subst1_shift in Eap.
  pose proof (fib_to_id_beta _ _ _ _ _ _ _ HT HB Hf Hb HX) as Eb.
  destruct (hfiber_id_parts _ _ _ _ _ _ _ HT Hf Hv) as (Hx & Hfx & Hq).
  pose proof (id_to_path_typed _ _ _ _ _ _ HB Hfx Hb Hq) as Hp.
  pose proof (hfiber_wf _ _ _ _ _ _ HT HB Hf Hb) as HH; try rewrite hfiber_def in HH; unfold hfiber in HH.
  destruct (wf_sigma_inv _ _ _ _ HH) as [_ HP].
  assert (Hp' : has_ty phi Gamma (id_to_path B b (snd v))
      (ty_subst1 (fst v) (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S f) (var 0)) (tm_ren S b))))
    by (rewrite hfiber_path_ty; exact Hp).
  pose proof (Typing.E_fst_beta _ _ _ _ _ _ HT HP Hx Hp') as Ef.
  pose proof (Typing.E_snd_beta _ _ _ _ _ _ HT HP Hx Hp') as Es; rewrite hfiber_path_ty in Es.
  pose proof (proj1 (Presupposition.tm_eq_has_ty _ _ _ _ _ Ef)) as HfX.
  pose proof (Typing.T_app _ _ _ _ _ _ Hf HfX) as HfX'; rewrite ty_subst1_shift in HfX'.
  assert (Eq2 : tm_eq phi Gamma (path_to_id (snd (pair (fst v) (id_to_path B b (snd v)))))
      (path_to_id (id_to_path B b (snd v))) (TId B (app f (fst (pair (fst v) (id_to_path B b (snd v))))) b)).
  { apply (Typing.E_conv _ _ _ _ _ _ (path_to_id_eq _ _ _ _ _ _ _ HB Hfx Hb Es)).
    apply Typing.TE_id; [apply Typing.TE_refl, HB | | apply Typing.E_refl, Hb].
    pose proof (E_app _ _ _ _ _ _ _ _ (Typing.E_refl _ _ _ _ Hf) (E_sym _ _ _ _ _ Ef)) as Ea;
      rewrite ty_subst1_shift in Ea; exact Ea. }
  pose proof (hfiber_id_wf _ _ _ _ _ _ HT HB Hf Hb) as HI; unfold hfiber_id in HI |- *.
  destruct (wf_sigma_inv _ _ _ _ HI) as [_ HQ].
  apply (E_trans _ _ _ _ _ _ Eap), (E_trans _ _ _ _ _ _ Eb).
  apply Typing.E_pair; [exact HT | exact HQ | exact Ef | rewrite hfiber_id_ty; exact Eq2].
Qed.

Lemma fib_path_round_start phi Gamma T B f b v :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma v (hfiber T B f b) ->
  tm_eq phi Gamma (app (fib_of_id B b) (app fib_to_id v)) (pair (fst v) (id_to_path B b (path_to_id (snd v))))
    (hfiber T B f b).
Proof.
  intros HT HB Hf Hb Hv.
  pose proof (fib_to_id_beta _ _ _ _ _ _ _ HT HB Hf Hb Hv) as Ein.
  pose proof (proj2 (Presupposition.tm_eq_has_ty _ _ _ _ _ Ein)) as HX.
  pose proof (E_app _ _ _ _ _ _ _ _ (Typing.E_refl _ _ _ _ (fib_of_id_typed _ _ _ _ _ _ HT HB Hf Hb)) Ein) as Eap;
    rewrite ty_subst1_shift in Eap.
  pose proof (fib_of_id_beta _ _ _ _ _ _ _ HT HB Hf Hb HX) as Eb.
  destruct (hfiber_parts _ _ _ _ _ _ _ HT Hf Hv) as (Hx & Hfx & Hp).
  pose proof (path_to_id_typed _ _ _ _ _ _ HB Hfx Hb Hp) as Hq.
  pose proof (hfiber_id_wf _ _ _ _ _ _ HT HB Hf Hb) as HI; unfold hfiber_id in HI.
  destruct (wf_sigma_inv _ _ _ _ HI) as [_ HQ].
  assert (Hq' : has_ty phi Gamma (path_to_id (snd v))
      (ty_subst1 (fst v) (TId (ty_ren S B) (app (tm_ren S f) (var 0)) (tm_ren S b))))
    by (rewrite hfiber_id_ty; exact Hq).
  pose proof (Typing.E_fst_beta _ _ _ _ _ _ HT HQ Hx Hq') as Ef.
  pose proof (Typing.E_snd_beta _ _ _ _ _ _ HT HQ Hx Hq') as Es; rewrite hfiber_id_ty in Es.
  assert (Eq2 : tm_eq phi Gamma (id_to_path B b (snd (pair (fst v) (path_to_id (snd v)))))
      (id_to_path B b (path_to_id (snd v)))
      (TPath (ty_dshift B) (app f (fst (pair (fst v) (path_to_id (snd v))))) b)).
  { apply (Typing.E_conv _ _ _ _ _ _ (id_to_path_eq _ _ _ _ _ _ _ HB Hfx Hb Es)).
    apply Typing.TE_path; rewrite ?ty_dsubst1_shift; [apply Typing.TE_refl, wf_ty_dshift, HB | | apply Typing.E_refl, Hb].
    pose proof (E_app _ _ _ _ _ _ _ _ (Typing.E_refl _ _ _ _ Hf) (E_sym _ _ _ _ _ Ef)) as Ea;
      rewrite ty_subst1_shift in Ea; exact Ea. }
  pose proof (hfiber_wf _ _ _ _ _ _ HT HB Hf Hb) as HH; try rewrite hfiber_def in HH |- *; unfold hfiber in HH |- *.
  destruct (wf_sigma_inv _ _ _ _ HH) as [_ HP].
  apply (E_trans _ _ _ _ _ _ Eap), (E_trans _ _ _ _ _ _ Eb).
  apply Typing.E_pair; [exact HT | exact HP | exact Ef | rewrite hfiber_path_ty; exact Eq2].
Qed.

(** The path from [fib_to_id (fib_of_id v)] to [v], by [id_round]. *)
Definition fib_id_round (B : ty) (b v : tm) : tm := sig_path v (id_round B b (snd v)).

Theorem fib_id_round_typed phi Gamma T B f b v :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma v (hfiber_id T B f b) ->
  has_ty phi Gamma (fib_id_round B b v)
    (TPath (ty_dshift (hfiber_id T B f b)) (app fib_to_id (app (fib_of_id B b) v)) v).
Proof.
  intros HT HB Hf Hb Hv.
  destruct (hfiber_id_parts _ _ _ _ _ _ _ HT Hf Hv) as (Hx & Hfx & Hq).
  pose proof (id_round_typed _ _ _ _ _ _ HB Hfx Hb Hq) as HL.
  pose proof (fib_id_round_start _ _ _ _ _ _ _ HT HB Hf Hb Hv) as E.
  pose proof (hfiber_id_wf _ _ _ _ _ _ HT HB Hf Hb) as HI; unfold hfiber_id in HI, Hv, E |- *.
  destruct (wf_sigma_inv _ _ _ _ HI) as [_ HP].
  rewrite <- hfiber_id_ty in HL.
  pose proof (sig_path_typed _ _ _ _ _ _ _ HT HP Hv HL) as HS.
  apply (Typing.T_conv _ _ _ _ _ HS).
  apply Typing.TE_path; rewrite ?ty_dsubst1_shift; [apply Typing.TE_refl, wf_ty_dshift, HI | apply E_sym, E |
    apply Typing.E_refl, Hv].
Qed.

(** The path from [fib_of_id (fib_to_id v)] to [v], by [path_round]. *)
Definition fib_path_round (B : ty) (f b v : tm) : tm := sig_path v (path_round B (app f (fst v)) b (snd v)).

Theorem fib_path_round_typed phi Gamma T B f b v :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma v (hfiber T B f b) ->
  has_ty phi Gamma (fib_path_round B f b v)
    (TPath (ty_dshift (hfiber T B f b)) (app (fib_of_id B b) (app fib_to_id v)) v).
Proof.
  intros HT HB Hf Hb Hv.
  destruct (hfiber_parts _ _ _ _ _ _ _ HT Hf Hv) as (Hx & Hfx & Hp).
  pose proof (path_round_typed _ _ _ _ _ _ HB Hfx Hb Hp) as HL.
  pose proof (fib_path_round_start _ _ _ _ _ _ _ HT HB Hf Hb Hv) as E.
  pose proof (hfiber_wf _ _ _ _ _ _ HT HB Hf Hb) as HH; try rewrite hfiber_def in HH, Hv, E |- *;
    unfold hfiber in HH, Hv, E |- *.
  destruct (wf_sigma_inv _ _ _ _ HH) as [_ HP].
  rewrite <- hfiber_path_ty in HL.
  pose proof (sig_path_typed _ _ _ _ _ _ _ HT HP Hv HL) as HS.
  apply (Typing.T_conv _ _ _ _ _ HS).
  apply Typing.TE_path; rewrite ?ty_dsubst1_shift; [apply Typing.TE_refl, wf_ty_dshift, HH | apply E_sym, E |
    apply Typing.E_refl, Hv].
Qed.

