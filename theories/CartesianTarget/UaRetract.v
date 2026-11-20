(** Part (u5b3) of docs/plans/d4-d5-cons.md, in C5: paths composed,
    [p] then [q], by transport of [p] along [q] in the family
    [Path B x y] over [y] ([concat], [concat_typed]); a path in a Σ type
    from one in the second component over a fixed first
    ([sig_path], [sig_path_typed]); and a retract of a contractible
    type contractible, by paths ([contr_retract], [contr_retract_typed]):
    the centre the retraction's image of the centre, the contraction at
    [y] the retraction applied along the contraction at the section's
    image of [y], composed with the given path back to [y].
    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1, Appendix B, the second
    proof of Corollary 26 (p. 33), which uses that a retract of a
    contractible type is contractible; transport as C5's
    KanEquations.v states it.
    System: CartesianTarget. Layer: syntactic metatheory.
    License: MIT. *)
From Loquat.CartesianTarget Require Import WeakGlueTyping UaPathRound.
From Loquat.CartesianTarget Require IdentityEquivTyping.
Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

Definition concat_motive (B : ty) (x : tm) : ty := TPath (ty_dshift (ty_ren S B)) (tm_ren S x) (var 0).

Lemma concat_motive_subst1 B x u : ty_subst1 u (concat_motive B x) = TPath (ty_dshift B) x u.
Proof.
  unfold concat_motive, TPath, ty_dshift, var, tm_ren, ty_ren, ty_subst1, Syntax.ty_subst1.
  cbn [Syntax.ty_subst Syntax.tm_subst]. rewrite !ty_subst_dshift.
  cbn [Syntax.ty_subst Syntax.tm_subst Syntax.scons].
  change (Syntax.ty_subst (Syntax.scons u Syntax.var) (Syntax.ty_ren S B)) with (ty_subst1 u (ty_ren S B)).
  change (Syntax.tm_subst (Syntax.scons u Syntax.var) (Syntax.tm_ren S x)) with (tm_subst1 u (tm_ren S x)).
  rewrite ty_subst1_shift, tm_subst1_shift; reflexivity.
Qed.

Lemma concat_motive_wf phi Gamma B x :
  wf_ty phi Gamma B -> has_ty phi Gamma x B -> wf_ty phi (B :: Gamma) (concat_motive B x).
Proof.
  intros HB Hx; pose proof (Presupposition.has_ty_wf_ctx _ _ _ _ Hx) as HG.
  assert (HC1 : wf_ctx phi (B :: Gamma)) by (apply Typing.C_cons; [exact HG | exact HB]).
  pose proof (wf_ty_weaken _ _ _ _ HB HC1) as HB1.
  assert (Hv : has_ty phi (B :: Gamma) (var 0) (ty_ren S B)) by (apply Typing.T_var; [exact HC1 | constructor]).
  unfold concat_motive; apply Typing.W_path; [exact (wf_ty_dshift _ _ _ HB1) | |]; rewrite ty_dsubst1_shift;
    [exact (has_ty_weaken _ _ _ _ _ Hx HC1) | exact Hv].
Qed.

(** Paths composed: [p] from [x] to [y], then [q] from [y] to [z]. *)
Definition concat (B : ty) (x p q : tm) : tm := transport (concat_motive B x) cbot q p.

Theorem concat_typed phi Gamma B x y z p q :
  wf_ty phi Gamma B -> has_ty phi Gamma x B -> has_ty phi Gamma y B ->
  has_ty phi Gamma p (TPath (ty_dshift B) x y) -> has_ty phi Gamma q (TPath (ty_dshift B) y z) ->
  has_ty phi Gamma (concat B x p q) (TPath (ty_dshift B) x z).
Proof.
  intros HB Hx Hy Hp Hq.
  assert (Eq : tm_eq (cshift cbot :: cshift_ctx phi) (dshift_ctx Gamma)
      (papp (tm_dshift q) (dvar 0)) (tm_dshift y) (ty_dshift B)).
  { apply IdentitySquare.tm_eq_absurd; [apply E_hyp; now left | |].
    - apply has_ty_cof_weaken; exact (has_ty_papp_shift _ _ _ _ _ _ Hq).
    - apply has_ty_cof_weaken, has_ty_dshift, Hy. }
  assert (Hb : has_ty phi Gamma p (ty_subst1 y (concat_motive B x))) by (rewrite concat_motive_subst1; exact Hp).
  pose proof (TransportTyping.has_ty_transport _ _ _ _ _ _ _ _ _ (concat_motive_wf _ _ _ _ HB Hx) Hq Hy Eq Hb) as HT.
  rewrite concat_motive_subst1 in HT; exact HT.
Qed.


Lemma ty_dshift_subst1 u P : ty_dshift (ty_subst1 u P) = ty_subst1 (tm_dshift u) (ty_dshift P).
Proof.
  unfold ty_dshift, ty_subst1, tm_dshift, Syntax.ty_subst1, Syntax.ty_dshift, Syntax.tm_dshift.
  rewrite SubstLaws.ty_dsubst_subst; apply SubstLaws.ty_subst_ext; intros [|n]; reflexivity.
Qed.

Lemma sig_path_end r a L : tm_dsubst1 r (pair (tm_dshift a) (papp (tm_dshift L) (dvar 0))) = pair a (papp L r).
Proof.
  transitivity (pair (tm_dsubst1 r (tm_dshift a)) (papp (tm_dsubst1 r (tm_dshift L)) r)); [reflexivity |].
  rewrite !tm_dsubst1_shift; reflexivity.
Qed.

Definition sig_path (z L : tm) : tm := plam (pair (tm_dshift (fst z)) (papp (tm_dshift L) (dvar 0))).

Theorem sig_path_typed phi Gamma A P z w L :
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) P -> has_ty phi Gamma z (TSigma A P) ->
  has_ty phi Gamma L (TPath (ty_dshift (ty_subst1 (fst z) P)) w (snd z)) ->
  has_ty phi Gamma (sig_path z L) (TPath (ty_dshift (TSigma A P)) (pair (fst z) w) z).
Proof.
  intros HA HP Hz HL.
  pose proof (Typing.T_fst _ _ _ _ _ Hz) as Hf.
  pose proof (has_ty_papp_shift _ _ _ _ _ _ HL) as Hb; rewrite ty_dshift_subst1 in Hb.
  pose proof (has_ty_dshift _ _ _ _ Hf) as Hf'.
  assert (Hpair : has_ty (cshift_ctx phi) (dshift_ctx Gamma) (pair (tm_dshift (fst z)) (papp (tm_dshift L) (dvar 0)))
      (ty_dshift (TSigma A P))).
  { change (ty_dshift (TSigma A P)) with (TSigma (ty_dshift A) (ty_dshift P)).
    apply Typing.T_pair; [exact (wf_ty_dshift _ _ _ HA) | exact (wf_ty_dshift _ _ _ HP) | exact Hf' | exact Hb]. }
  unfold sig_path; apply Typing.T_plam;
    [exact (Presupposition.has_ty_wf_ty _ _ _ _ Hpair) | exact Hpair | |]; rewrite ty_dsubst1_shift.
  - rewrite sig_path_end.
    pose proof (Typing.E_papp0 _ _ _ _ _ _ HL) as E0; rewrite ty_dsubst1_shift in E0.
    apply Typing.E_pair; [exact HA | exact HP | apply Typing.E_refl, Hf | exact E0].
  - rewrite sig_path_end.
    pose proof (Typing.E_papp1 _ _ _ _ _ _ HL) as E1; rewrite ty_dsubst1_shift in E1.
    apply (E_trans _ _ _ _ _ _ (Typing.E_pair _ _ _ _ _ _ _ _ HA HP (Typing.E_refl _ _ _ _ Hf) E1)).
    apply E_sym, (Typing.E_pair_eta _ _ _ _ _ Hz).
Qed.

(** * Contractibility along a retraction *)

Lemma pi_weaken_ty X Y : ty_ren S (TPi X (ty_ren S Y)) = TPi (ty_ren S X) (ty_ren S (ty_ren S Y)).
Proof.
  transitivity (TPi (ty_ren S X) (ty_ren (Renamings.up_ren S) (ty_ren S Y))); [reflexivity |].
  now rewrite ty_ren_up_shift.
Qed.

Lemma app_weak_typed phi Gamma Z X Y f x :
  wf_ty phi Gamma Z -> has_ty phi Gamma f (TPi X (ty_ren S Y)) -> has_ty phi (Z :: Gamma) x (ty_ren S X) ->
  has_ty phi (Z :: Gamma) (app (tm_ren S f) x) (ty_ren S Y).
Proof.
  intros HZ Hf Hx; pose proof (Presupposition.has_ty_wf_ctx _ _ _ _ Hx) as HC1.
  pose proof (has_ty_weaken _ _ _ _ _ Hf HC1) as Hf1; rewrite pi_weaken_ty in Hf1.
  pose proof (Typing.T_app _ _ _ _ _ _ Hf1 Hx) as Ha; rewrite ty_subst1_shift in Ha; exact Ha.
Qed.

(** [B] a retract of a contractible [A], by [r : A -> B], [s : B -> A]
    and [hy], at the variable [y : B], a path from [r (s y)] to [y]: the
    centre [r (fst c)], and at [y] the image under [r] of the
    contraction at [s y], composed with [hy]. *)
Definition contr_retract (B : ty) (r s hy c : tm) : tm :=
  pair (app r (fst c))
    (lam (concat (ty_ren S B) (app (tm_ren S r) (fst (tm_ren S c)))
       (ap (tm_ren S r) (app (snd (tm_ren S c)) (app (tm_ren S s) (var 0)))) hy)).

Theorem contr_retract_typed phi Gamma A B r s hy c :
  wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  has_ty phi Gamma r (TPi A (ty_ren S B)) -> has_ty phi Gamma s (TPi B (ty_ren S A)) ->
  has_ty phi (B :: Gamma) hy
    (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S r) (app (tm_ren S s) (var 0))) (var 0)) ->
  has_ty phi Gamma c (contractible A) ->
  has_ty phi Gamma (contr_retract B r s hy c) (contractible B).
Proof.
  intros HA HB Hr Hs Hh Hc; pose proof (wf_ty_wf_ctx _ _ _ HB) as HG.
  assert (HC1 : wf_ctx phi (B :: Gamma)) by (apply Typing.C_cons; [exact HG | exact HB]).
  pose proof (wf_ty_weaken _ _ _ _ HA HC1) as HA1.
  pose proof (wf_ty_weaken _ _ _ _ HB HC1) as HB1.
  assert (Hv : has_ty phi (B :: Gamma) (var 0) (ty_ren S B)) by (apply Typing.T_var; [exact HC1 | constructor]).
  pose proof (app_weak_typed _ _ _ _ _ _ _ HB Hs Hv) as Hsy.
  pose proof (has_ty_weaken _ _ _ _ _ Hc HC1) as Hc1; rewrite ComGlueLaws.ty_ren_contractible in Hc1.
  try rewrite contractible_def in Hc1; unfold contractible in Hc1.
  pose proof (Typing.T_fst _ _ _ _ _ Hc1) as Hf1.
  pose proof (Typing.T_snd _ _ _ _ _ Hc1) as Hs1; rewrite <- UaUnglueEquiv.contr_snd_ty in Hs1.
  pose proof (Typing.T_app _ _ _ _ _ _ Hs1 Hsy) as Hk.
  assert (Hk' : has_ty phi (B :: Gamma) (app (snd (tm_ren S c)) (app (tm_ren S s) (var 0)))
      (TPath (ty_dshift (ty_ren S A)) (fst (tm_ren S c)) (app (tm_ren S s) (var 0))))
    by (rewrite <- concat_motive_subst1; exact Hk).
  pose proof (has_ty_weaken _ _ _ _ _ Hr HC1) as Hr1; rewrite pi_weaken_ty in Hr1.
  pose proof (ap_typed _ _ _ _ _ _ _ _ HB1 Hr1 Hk') as Hap.
  pose proof (Typing.T_app _ _ _ _ _ _ Hr1 Hf1) as Hx; rewrite ty_subst1_shift in Hx.
  pose proof (Typing.T_app _ _ _ _ _ _ Hr1 Hsy) as Hy; rewrite ty_subst1_shift in Hy.
  pose proof (concat_typed _ _ _ _ _ _ _ _ HB1 Hx Hy Hap Hh) as Hcat.
  pose proof (IdentityEquivTyping.contractible_wf _ _ _ HB) as HW; try rewrite contractible_def in HW |- *;
    unfold contractible in HW |- *.
  destruct (wf_sigma_inv _ _ _ _ HW) as [_ HP].
  pose proof (Typing.T_fst _ _ _ _ _ Hc) as Hf.
  pose proof (Typing.T_app _ _ _ _ _ _ Hr Hf) as Hrc; rewrite ty_subst1_shift in Hrc.
  unfold contr_retract; apply Typing.T_pair; [exact HB | exact HP | exact Hrc |].
  rewrite <- UaUnglueEquiv.contr_snd_ty.
  change (tm_ren S (app r (fst c))) with (app (tm_ren S r) (fst (tm_ren S c))).
  apply Typing.T_lam; [exact HB | exact (Presupposition.has_ty_wf_ty _ _ _ _ Hcat) | exact Hcat].
Qed.
