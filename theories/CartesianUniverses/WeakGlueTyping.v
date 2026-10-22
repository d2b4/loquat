(** Typing of C4's weak glue: [wglue (α ↦ h) (b) (β ↦ g)] is in the
    Glue type when [h] is in the fiber over [b] where [α] holds, [g] is
    in the Glue type with [unglue g] equal to [b] where [β] holds, and
    [h] is [g]'s fiber where both hold.

    Source: Written here, following C3's WeakGlueTyping.v
    (CartesianCircle), whose statements and proofs hold unchanged over
    C4's judgments, and through it C2's WeakGlueTyping.v
    (CartesianGlue), itself written for the weak glue of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.11 (p. 448), which
    says that it is in the Glue type (where [α] holds, the composition
    in [B] is [f(fst h)] at its end) without a derivation.

    System: CartesianUniverses. Layer: syntactic metatheory.
    Dependencies: CartesianUniverses.FiberTyping,
    CartesianInterval.Stability, CartesianInterval.Entailment, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability Entailment.
From Loquat.CartesianUniverses Require Export FiberTyping.
Import ListNotations.

(** * Weak glue *)

Lemma papp_shift_plam psi Gamma B x y u :
  has_ty psi Gamma (plam (tm_dshift u)) (TPath (ty_dshift B) x y) -> has_ty psi Gamma u B ->
  tm_eq (cshift_ctx psi) (dshift_ctx Gamma) (papp (tm_dshift (plam (tm_dshift u))) (dvar 0))
    (tm_dshift u) (ty_dshift B).
Proof.
  intros H Hu; assert (Hb : has_ty (cshift_ctx (cshift_ctx psi)) (dshift_ctx (dshift_ctx Gamma))
    (tm_dsubst (dup dshift) (tm_dshift u)) (ty_dsubst (dup dshift) (ty_dshift B))).
  { rewrite tm_dsubst_up_shift, ty_dsubst_up_shift.
    exact (has_ty_dshift _ _ _ _ (has_ty_dshift _ _ _ _ Hu)). }
  pose proof (E_path_beta _ _ _ _ _ _ (dvar 0) (has_ty_dshift _ _ _ _ H) Hb) as E.
  now rewrite tm_dsubst1_fill_tube, ty_dsubst1_fill in E.
Qed.

Lemma tm_dsubst1_split r a t b u :
  tm_dsubst1 r (tsplit (cshift a) t (cshift b) u) =
  tsplit a (tm_dsubst1 r t) b (tm_dsubst1 r u).
Proof.
  unfold tm_dsubst1; cbn; fold (csubst1 r (cshift a)) (csubst1 r (cshift b)).
  now rewrite !csubst1_shift.
Qed.

(** Close an inclusion of cofibration contexts. *)
Ltac inc := intros ? ?; simpl in *; tauto.

(** The premises of the [com] of [wglue]. *)
Lemma kan_ok_wglue phi Gamma a T f B h b c g :
  wf_ty phi Gamma (TGlue a T f B) ->
  has_ty (a :: phi) Gamma h (hfiber T B (equiv_fun f) b) ->
  has_ty phi Gamma b B ->
  has_ty (c :: phi) Gamma g (TGlue a T f B) ->
  tm_eq (c :: phi) Gamma (unglue a f g) b B ->
  tm_eq (c :: a :: phi) Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) b) ->
  kan_ok phi Gamma (ty_dshift B) d1 d0 (cor a c)
    (tsplit (cshift a) (papp (tm_dshift (snd h)) (dvar 0)) (cshift c) (tm_dshift (unglue a f g)))
    b.
Proof.
  intros HG Hh Hb Hg Ev Eh; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  assert (Hs : has_ty (a :: phi) Gamma (snd h)
    (TPath (ty_dshift B) (app (equiv_fun f) (fst h)) b))
    by (rewrite <- hfiber_path_ty; exact (T_snd _ _ _ _ _ Hh)).
  pose proof (T_papp _ _ _ _ _ _ d1 Hs) as Hs1; rewrite ty_dsubst1_shift in Hs1.
  pose proof (E_papp1 _ _ _ _ _ _ Hs) as Es1; rewrite ty_dsubst1_shift in Es1.
  pose proof (E_papp0 _ _ _ _ _ _ Hs) as Es0; rewrite ty_dsubst1_shift in Es0.
  assert (Hu : has_ty (c :: phi) Gamma (unglue a f g) B)
    by (apply (T_unglue _ _ _ T); [eapply has_ty_incl; [exact Hf | inc] | exact Hg]).
  pose proof (proj1 (proj2 judg_dsubst) _ _ _ HB dshift) as HB'.
  set (P := papp (tm_dshift (snd h)) (dvar 0)); set (U := tm_dshift (unglue a f g)).
  assert (Ht : has_ty (cshift (cor a c) :: cshift_ctx phi) (dshift_ctx Gamma)
    (tsplit (cshift a) P (cshift c) U) (ty_dshift B)).
  { apply T_split; [apply E_hyp; now left | eapply wf_ty_incl; [exact HB' | inc] |
      eapply has_ty_incl; [exact (has_ty_papp_shift _ _ _ _ _ _ Hs) | inc] |
      eapply has_ty_incl; [exact (has_ty_dshift _ _ _ _ Hu) | inc] |].
    assert (Hca : entails (c :: a :: phi) a) by (apply E_hyp; simpl; tauto).
    assert (HG' : wf_ty (c :: a :: phi) Gamma (TGlue a T f B)) by (eapply wf_ty_incl; [exact HG | inc]).
    assert (Hg' : has_ty (c :: a :: phi) Gamma g (TGlue a T f B)) by (eapply has_ty_incl; [exact Hg | inc]).
    assert (Hb' : has_ty (c :: a :: phi) Gamma b B) by (eapply has_ty_incl; [exact Hb | inc]).
    assert (Ev' : tm_eq (c :: a :: phi) Gamma (unglue a f g) b B) by (eapply tm_eq_incl; [exact Ev | inc]).
    pose proof (fiber_snd_eq _ _ _ _ _ _ _ _ _ HG' Hca Hg' Hb' Ev' Eh) as Es.
    destruct (glue_to_fiber_parts _ _ _ _ _ _ _ _ HG' Hca Hg' Hb' Ev') as (_ & _ & _ & Hp).
    assert (Hu' : has_ty (c :: a :: phi) Gamma (unglue a f g) B)
      by (eapply has_ty_incl; [exact Hu | inc]).
    eapply tm_eq_incl; [exact (E_trans _ _ _ _ _ _ (tm_eq_papp_shift _ _ _ _ _ _ _ Es)
      (papp_shift_plam _ _ _ _ _ _ Hp Hu')) | inc]. }
  split; [exact HB' |]; split; [exact Ht |]; split; [now rewrite ty_dsubst1_shift |].
  rewrite tm_dsubst1_split, ty_dsubst1_shift; unfold P, U;
    rewrite papp_shift_end, tm_dsubst1_shift.
  assert (Hsp : has_ty (cor a c :: phi) Gamma (tsplit a (papp (snd h) d1) c (unglue a f g)) B).
  { apply T_split; [apply E_hyp; now left | eapply wf_ty_incl; [exact HB | inc] |
      eapply has_ty_incl; [exact Hs1 | inc] | eapply has_ty_incl; [exact Hu | inc] |].
    apply (E_trans _ _ _ b); [eapply tm_eq_incl; [exact Es1 | inc] |].
    apply E_sym; eapply tm_eq_incl; [exact Ev | inc]. }
  apply (tm_eq_or _ _ a c); [apply E_hyp; now left | eapply wf_ty_incl; [exact HB | inc] |
    exact Hsp | eapply has_ty_incl; [exact Hb | inc] | |].
  - apply (E_trans _ _ _ (papp (snd h) d1));
      [apply E_split_l; [eapply has_ty_incl; [exact Hsp | inc] | apply E_hyp; now left] |
       eapply tm_eq_incl; [exact Es1 | inc]].
  - apply (E_trans _ _ _ (unglue a f g));
      [apply E_split_r; [eapply has_ty_incl; [exact Hsp | inc] | apply E_hyp; now left] |
       eapply tm_eq_incl; [exact Ev | inc]].
Qed.

(** Where [α] holds, the equivalence takes the first component of [h]
    to the base of [wglue]: its [com] is the tube there, the fiber's
    path at [0], which ends at the image of the first component. *)
Lemma wglue_fun_eq phi Gamma a T f B h b c g :
  wf_ty phi Gamma (TGlue a T f B) ->
  has_ty (a :: phi) Gamma h (hfiber T B (equiv_fun f) b) ->
  has_ty phi Gamma b B ->
  has_ty (c :: phi) Gamma g (TGlue a T f B) ->
  tm_eq (c :: phi) Gamma (unglue a f g) b B ->
  tm_eq (c :: a :: phi) Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) b) ->
  tm_eq (a :: phi) Gamma (app (equiv_fun f) (fst h))
    (hcom B d1 d0 (cor a c)
       (tsplit (cshift a) (papp (tm_dshift (snd h)) (dvar 0))
          (cshift c) (tm_dshift (unglue a f g)))
       b) B.
Proof.
  intros HG Hh Hb Hg Ev Eh.
  assert (Hs : has_ty (a :: phi) Gamma (snd h)
    (TPath (ty_dshift B) (app (equiv_fun f) (fst h)) b))
    by (rewrite <- hfiber_path_ty; exact (T_snd _ _ _ _ _ Hh)).
  pose proof (E_papp0 _ _ _ _ _ _ Hs) as Es0; rewrite ty_dsubst1_shift in Es0.
  pose proof (kan_ok_wglue _ _ _ _ _ _ _ _ _ _ HG Hh Hb Hg Ev Eh) as Hk.
  set (P := papp (tm_dshift (snd h)) (dvar 0)) in Hk; set (U := tm_dshift (unglue a f g)) in Hk.
  pose proof (proj1 (proj2 Hk)) as Ht.
  pose proof (has_ty_dsubst1 (cor a c :: phi) _ _ _ d0 Ht) as Ht0.
  rewrite tm_dsubst1_split, ty_dsubst1_shift in Ht0; unfold P, U in Ht0;
    rewrite papp_shift_end, tm_dsubst1_shift in Ht0.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ Hk) as Hcom.
  assert (Hac : entails (a :: phi) (cor a c)) by (apply E_or_l, E_hyp; now left).
  assert (Hcom' := has_ty_cof_weaken _ a _ _ _ Hcom).
  pose proof (E_com_tube _ _ _ _ _ _ _ _ Hcom' Hac) as E.
  rewrite tm_dsubst1_split, ty_dsubst1_shift in E; unfold P, U in E;
    rewrite papp_shift_end, tm_dsubst1_shift in E.
  assert (Ht0' := proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht0 (a :: phi)
    (cof_le_cons_r _ _ _ (cof_le_tl _ _) Hac)).
  apply E_sym, (E_trans _ _ _ _ _ _ E).
  apply (E_trans _ _ _ (papp (snd h) d0)); [| exact Es0].
  apply E_split_l; [exact Ht0' | apply E_hyp; now left].
Qed.

(** [wglue (α ↦ h) (b) (β ↦ g)] is in the Glue type when [h] is in the
    fiber over [b] where [α] holds, [g] is in the Glue type with
    [unglue g] equal to [b] where [β] holds, and [h] is [g]'s fiber
    where both hold. *)
Lemma has_ty_wglue phi Gamma a T f B h b c g :
  wf_ty phi Gamma (TGlue a T f B) ->
  has_ty (a :: phi) Gamma h (hfiber T B (equiv_fun f) b) ->
  has_ty phi Gamma b B ->
  has_ty (c :: phi) Gamma g (TGlue a T f B) ->
  tm_eq (c :: phi) Gamma (unglue a f g) b B ->
  tm_eq (c :: a :: phi) Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) b) ->
  has_ty phi Gamma (wglue a f B h b c g) (TGlue a T f B).
Proof.
  intros HG Hh Hb Hg Ev Eh.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ (kan_ok_wglue _ _ _ _ _ _ _ _ _ _ HG Hh Hb Hg Ev Eh))
    as Hcom.
  unfold wglue, hcom; apply T_glue;
    [exact HG | now rewrite ty_dsubst1_shift in Hcom | exact (T_fst _ _ _ _ _ Hh) |].
  exact (wglue_fun_eq _ _ _ _ _ _ _ _ _ _ HG Hh Hb Hg Ev Eh).
Qed.
