(** The typing of the right side of C1b's Kan equation of path types:
    the [com] under [Λx] in [com_path] has the premises of a [com] when
    the left side does, and [com_path] has the type of the left side.
    At a closed dimension [x], its line, cofibration, tube and base
    are those of the [com] in the line at [x], which is well typed, and
    its tube is an endpoint of the line where [x] is one.

    Source: Written here, for the equation of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.10 (p. 447). At the start
    of the composition the tube is the base: on [α] by the left side's
    agreement with its base, on [x = 0] and [x = 1] because the base is
    a path with the line's endpoints. At [x = 0] and [x = 1] the
    composition is its tube, so [com_path] has the endpoints of the
    left side's type. The parts at [x] are moved from C1b's
    GluingCom.v, since they mention no gluing.

    System: CartesianPaths. Layer: syntactic metatheory.
    Dependencies: CartesianPaths.KanTyping, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export KanTyping.
Import ListNotations.

(** * The [com] under [Λx] *)

Theorem kan_ok_path_body phi Gamma A a0 a1 r r' a t b :
  kan_ok phi Gamma (TPath A a0 a1) r r' a t b ->
  kan_ok (cshift_ctx phi) (dshift_ctx Gamma) (ty_dsubst dswap A)
    (dshift_dim r) (dshift_dim r') (com_path_cof a)
    (com_path_tube a0 a1 a t) (com_path_base b).
Proof.
  intros (HP & Ht & Hb & Htb).
  destruct (com_path_tube_typed _ _ _ _ _ _ _ HP Ht) as (HA' & HT & _).
  destruct (wf_path_inv _ _ _ _ _ HP) as (_ & Ha0 & Ha1).
  set (X := ty_dsubst (dup dshift) (ty_dsubst (dup (dscons r dvar)) A)).
  assert (E5 : ty_dsubst1 (dshift_dim r) (ty_dsubst dswap A) = ty_dsubst1 (dvar 0) X)
    by (subst X; dext).
  assert (Hshift : forall phi' Gamma' u B, has_ty phi' Gamma' u (ty_dsubst1 r B) ->
    has_ty (cshift_ctx phi') (dshift_ctx Gamma') (tm_dshift u) (ty_dshift (ty_dsubst1 r B)))
    by (intros; now apply has_ty_dshift).
  pose proof (Hshift _ _ _ _ Hb) as Hb1.
  pose proof (Hshift _ _ _ _ (has_ty_dsubst1 (a :: phi) _ _ _ r Ht)) as Ht1.
  pose proof (Hshift _ _ _ _ (has_ty_dsubst1 _ _ _ _ r Ha0)) as Ha01.
  pose proof (Hshift _ _ _ _ (has_ty_dsubst1 _ _ _ _ r Ha1)) as Ha11.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ Htb dshift) as Htb1.
  change (map (csubst dshift) (a :: phi)) with (cshift_ctx (a :: phi)) in Htb1.
  change (map (ty_dsubst dshift) Gamma) with (dshift_ctx Gamma) in Htb1.
  fold (ty_dshift (ty_dsubst1 r (TPath A a0 a1))) in Htb1.
  unfold ty_dsubst1, ty_dshift in Hb1, Ht1, Htb1.
  cbn [ty_dsubst cshift_ctx map] in Hb1, Ht1, Htb1; fold X in Hb1, Ht1, Htb1.
  assert (E0 : ty_dshift (ty_dsubst1 r (ty_dsubst1 d0 A)) = ty_dsubst1 d0 X)
    by (subst X; dext).
  assert (E1 : ty_dshift (ty_dsubst1 r (ty_dsubst1 d1 A)) = ty_dsubst1 d1 X)
    by (subst X; dext).
  rewrite E0 in Ha01; rewrite E1 in Ha11.
  split; [exact HA' |]; split; [exact HT |]; split.
  - rewrite E5; eapply T_papp; exact Hb1.
  - assert (ET : tm_dsubst1 (dshift_dim r) (com_path_tube a0 a1 a t)
      = tsplit (cshift a) (papp (tm_dshift (tm_dsubst1 r t)) (dvar 0))
          (cor (ceq (dvar 0) d0) (ceq (dvar 0) d1))
          (tsplit (ceq (dvar 0) d0) (tm_dshift (tm_dsubst1 r a0))
             (ceq (dvar 0) d1) (tm_dshift (tm_dsubst1 r a1)))).
    { unfold com_path_tube, tm_dsubst1 at 1; cbn [tm_dsubst csubst dsubst dscons].
      change (csubst (dscons (dshift_dim r) dvar) (cshift (cshift a)))
        with (csubst1 (dshift_dim r) (cshift (cshift a))).
      rewrite csubst1_shift; f_equal; [f_equal | f_equal]; dext. }
    rewrite ET, E5.
    assert (HwX : wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dsubst1 (dvar 0) X))
      by (rewrite <- E5; now apply wf_ty_dsubst1).
    apply (split3_eq _ _ _ _ _ X); auto.
    + intros psi' Hi Hc; apply TE_sym.
      replace (ty_dsubst1 d0 X) with (ty_dsubst (dscons d0 dshift) (ty_dsubst1 (dvar 0) X))
        by (subst X; dext).
      apply ty_eq_dsubst_conv; [eapply wf_ty_incl; [exact HwX | exact Hi] | now apply unifier_pin0].
    + intros psi' Hi Hc; apply TE_sym.
      replace (ty_dsubst1 d1 X) with (ty_dsubst (dscons d1 dshift) (ty_dsubst1 (dvar 0) X))
        by (subst X; dext).
      apply ty_eq_dsubst_conv; [eapply wf_ty_incl; [exact HwX | exact Hi] | now apply unifier_pin0].
Qed.

(** * The type of [com_path] *)

Theorem has_ty_com_path phi Gamma A a0 a1 r r' a t b :
  kan_ok phi Gamma (TPath A a0 a1) r r' a t b ->
  has_ty phi Gamma (com_path A a0 a1 r r' a t b)
    (ty_dsubst1 r' (TPath A a0 a1)).
Proof.
  intros H; pose proof (has_ty_kan _ _ _ _ _ _ _ _ (kan_ok_path_body _ _ _ _ _ _ _ _ _ _ H))
    as Hbody.
  destruct H as (HP & Ht & _ & _).
  destruct (com_path_tube_typed _ _ _ _ _ _ _ HP Ht) as (_ & _ & HE0 & HE1).
  rewrite com_path_parts; unfold ty_dsubst1; cbn [ty_dsubst].
  set (body := com _ _ _ _ _ _) in *.
  replace (ty_dsubst1 (dshift_dim r') (ty_dsubst dswap A))
    with (ty_dsubst (dup (dscons r' dvar)) A) in Hbody by dext.
  assert (Hctx : map (csubst (dscons r' (dscons d0 dvar))) (cshift_ctx (cshift_ctx phi)) = phi /\
    map (ty_dsubst (dscons r' (dscons d0 dvar))) (dshift_ctx (dshift_ctx Gamma)) = Gamma).
  { destruct (ctx_dsubst_shift2 (dscons r' (dscons d0 dvar)) dvar phi Gamma
      (fun n => eq_refl)) as [-> ->].
    split; (erewrite map_ext; [apply map_id | intros; first [apply csubst_id | apply ty_dsubst_id]]). }
  assert (Hctx1 : map (csubst (dscons r' (dscons d1 dvar))) (cshift_ctx (cshift_ctx phi)) = phi /\
    map (ty_dsubst (dscons r' (dscons d1 dvar))) (dshift_ctx (dshift_ctx Gamma)) = Gamma).
  { destruct (ctx_dsubst_shift2 (dscons r' (dscons d1 dvar)) dvar phi Gamma
      (fun n => eq_refl)) as [-> ->].
    split; (erewrite map_ext; [apply map_id | intros; first [apply csubst_id | apply ty_dsubst_id]]). }
  pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ HE0
    (dscons r' (dscons d0 dvar))) as HE0'.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ HE1
    (dscons r' (dscons d1 dvar))) as HE1'.
  cbn [map] in HE0', HE1'; destruct Hctx as [Hc0 Hg0]; destruct Hctx1 as [Hc1 Hg1].
  rewrite Hc0, Hg0 in HE0'; rewrite Hc1, Hg1 in HE1'.
  apply T_plam; [exact Hbody | |].
  - pose proof (has_ty_dsubst1 _ _ _ _ d0 Hbody) as Hb0.
    unfold body, tm_dsubst1 in Hb0 |- *; cbn [tm_dsubst] in Hb0 |- *.
    rewrite !dsubst_shift_dim in Hb0 |- *.
    replace (ty_dsubst1 d0 (ty_dsubst (dup (dscons r' dvar)) A))
      with (ty_dsubst1 r' (ty_dsubst (dup (dscons d0 dvar)) (ty_dsubst dswap A))) in Hb0 |- *
      by dext.
    eapply E_trans; [apply E_com_tube; [exact Hb0 | apply E_or_r, E_or_l, Entailment.E_refl] |].
    replace (tm_dsubst1 r' (tm_dsubst (dup (dscons d0 dvar)) (com_path_tube a0 a1 a t)))
      with (tm_dsubst (dscons r' (dscons d0 dvar)) (com_path_tube a0 a1 a t)) by dext.
    replace (tm_dsubst (dscons r' dvar) a0) with
      (tm_dsubst (dscons r' (dscons d0 dvar)) (tm_dsubst dins1 a0)) by dext.
    replace (ty_dsubst1 r' (ty_dsubst (dup (dscons d0 dvar)) (ty_dsubst dswap A)))
      with (ty_dsubst (dscons r' (dscons d0 dvar)) (ty_dsubst dswap A)) by dext.
    apply (tm_eq_cof_le _ _ _ _ _ _ HE0').
    intros c [<- | [<- | Hc]]; [apply Entailment.E_refl | apply E_or_r, E_or_l, Entailment.E_refl
      | now apply E_hyp].
  - pose proof (has_ty_dsubst1 _ _ _ _ d1 Hbody) as Hb1.
    unfold body, tm_dsubst1 in Hb1 |- *; cbn [tm_dsubst] in Hb1 |- *.
    rewrite !dsubst_shift_dim in Hb1 |- *.
    replace (ty_dsubst1 d1 (ty_dsubst (dup (dscons r' dvar)) A))
      with (ty_dsubst1 r' (ty_dsubst (dup (dscons d1 dvar)) (ty_dsubst dswap A))) in Hb1 |- *
      by dext.
    eapply E_trans; [apply E_com_tube; [exact Hb1 | apply E_or_r, E_or_r, Entailment.E_refl] |].
    replace (tm_dsubst1 r' (tm_dsubst (dup (dscons d1 dvar)) (com_path_tube a0 a1 a t)))
      with (tm_dsubst (dscons r' (dscons d1 dvar)) (com_path_tube a0 a1 a t)) by dext.
    replace (tm_dsubst (dscons r' dvar) a1) with
      (tm_dsubst (dscons r' (dscons d1 dvar)) (tm_dsubst dins1 a1)) by dext.
    replace (ty_dsubst1 r' (ty_dsubst (dup (dscons d1 dvar)) (ty_dsubst dswap A)))
      with (ty_dsubst (dscons r' (dscons d1 dvar)) (ty_dsubst dswap A)) by dext.
    apply (tm_eq_cof_le _ _ _ _ _ _ HE1').
    intros c [<- | [<- | Hc]]; [apply Entailment.E_refl | apply E_or_r, E_or_r, Entailment.E_refl
      | now apply E_hyp].
Qed.

(** * The parts of [com_path] at [x] *)

(** The line of [com_path] at [x], after a substitution [θ] of the
    direction and the dimensions. *)
Lemma ty_line_swap th x B :
  ty_dsubst th (ty_dsubst (dup (dscons x dvar)) (ty_dsubst dswap B))
  = ty_dsubst1 (dsubst th (dshift_dim x)) (ty_dsubst (dup th) B).
Proof.
  unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [|[|n]]; cbn;
    try reflexivity; symmetry; apply dsubst_shift_dim.
Qed.

Lemma cof_com_path x a :
  csubst (dscons x dvar) (com_path_cof a) = cor a (cor (ceq x d0) (ceq x d1)).
Proof.
  unfold com_path_cof; cbn [csubst].
  change (csubst (dscons x dvar) (cshift a)) with (csubst1 x (cshift a)).
  now rewrite csubst1_shift.
Qed.

Lemma tube_com_path x a0 a1 a t :
  tm_dsubst (dup (dscons x dvar)) (com_path_tube a0 a1 a t)
  = tsplit (cshift a) (papp t (dshift_dim x))
      (cor (ceq (dshift_dim x) d0) (ceq (dshift_dim x) d1))
      (tsplit (ceq (dshift_dim x) d0) a0 (ceq (dshift_dim x) d1) a1).
Proof.
  unfold com_path_tube; cbn [tm_dsubst csubst]; rewrite !tm_dsubst_dup_ins1, csubst_up_shift.
  change (csubst (dscons x dvar) (cshift a)) with (csubst1 x (cshift a)).
  now rewrite csubst1_shift.
Qed.

Lemma base_com_path x b : tm_dsubst (dscons x dvar) (com_path_base b) = papp b x.
Proof.
  unfold com_path_base; cbn [tm_dsubst dsubst dscons].
  change (tm_dsubst (dscons x dvar) (tm_dshift b)) with (tm_dsubst1 x (tm_dshift b)).
  now rewrite tm_dsubst1_shift.
Qed.

(** The [com] of [com_path] at [x] is well typed. *)
Lemma kan_ok_com_path Delta B a0 a1 r r' a t b x :
  kan_ok [] Delta (TPath B a0 a1) r r' a t b ->
  kan_ok [] Delta (ty_dsubst (dup (dscons x dvar)) (ty_dsubst dswap B)) r r'
    (cor a (cor (ceq x d0) (ceq x d1)))
    (tsplit (cshift a) (papp t (dshift_dim x))
       (cor (ceq (dshift_dim x) d0) (ceq (dshift_dim x) d1))
       (tsplit (ceq (dshift_dim x) d0) a0 (ceq (dshift_dim x) d1) a1))
    (papp b x).
Proof.
  intros HK; pose proof (kan_ok_dsubst (dscons x dvar) _ _ _ _ _ _ _ _
    (kan_ok_path_body _ _ _ _ _ _ _ _ _ _ HK)) as K.
  cbn [cshift_ctx map] in K.
  rewrite !dsubst_shift_dim, cof_com_path, tube_com_path, base_com_path in K.
  rewrite dctx_dscons_dshift, dctx_id in K; exact K.
Qed.

(** Its tube is an endpoint of the line where [x] is one. *)
Lemma tube_com_path_ends Delta B a0 a1 a t x :
  wf_ty [] (dshift_ctx Delta) (TPath B a0 a1) ->
  has_ty [cshift a] (dshift_ctx Delta) t (TPath B a0 a1) ->
  forall c e, (c = d0 /\ e = a0) \/ (c = d1 /\ e = a1) ->
  tm_eq [ceq (dshift_dim x) c; cshift (cor a (cor (ceq x d0) (ceq x d1)))] (dshift_ctx Delta)
    (tsplit (cshift a) (papp t (dshift_dim x))
       (cor (ceq (dshift_dim x) d0) (ceq (dshift_dim x) d1))
       (tsplit (ceq (dshift_dim x) d0) a0 (ceq (dshift_dim x) d1) a1))
    e (ty_dsubst (dup (dscons x dvar)) (ty_dsubst dswap B)).
Proof.
  intros HP Ht c e Hce.
  destruct (com_path_tube_typed [] Delta B a0 a1 a t HP Ht) as (_ & _ & E0 & E1).
  set (tx := tsplit (cshift a) (papp t (dshift_dim x))
    (cor (ceq (dshift_dim x) d0) (ceq (dshift_dim x) d1))
    (tsplit (ceq (dshift_dim x) d0) a0 (ceq (dshift_dim x) d1) a1)).
  assert (G : forall c' e', dsubst (dup (dscons x dvar)) c' = c' ->
    tm_eq (ceq (dvar 1) c' :: cshift (com_path_cof a) :: cshift_ctx (cshift_ctx []))
      (dshift_ctx (dshift_ctx Delta)) (com_path_tube a0 a1 a t) (tm_dsubst dins1 e')
      (ty_dsubst dswap B) ->
    tm_eq [ceq (dshift_dim x) c'; cshift (cor a (cor (ceq x d0) (ceq x d1)))]
      (dshift_ctx Delta) tx e' (ty_dsubst (dup (dscons x dvar)) (ty_dsubst dswap B))).
  { intros c' e' Hc E.
    pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ E (dup (dscons x dvar)))
      as E'.
    cbn [map cshift_ctx csubst] in E'.
    rewrite Hc, csubst_up_shift, cof_com_path, tube_com_path, tm_dsubst_dup_ins1 in E'.
    rewrite <- dshift_ctx_dsubst, dctx_dscons_dshift, dctx_id in E'; exact E'. }
  destruct Hce as [[-> ->] | [-> ->]]; apply G; auto.
Qed.
