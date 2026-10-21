(** Computability of C1c's Kan operation for closed terms, at [bool]
    and at path types: the predicate that a [com] in a line [A] whose
    line is computable, whose tube is computable where its cofibration
    holds and whose base is computable is computable; its case of
    [bool], where the tube is the base's constant where its cofibration
    holds; and its case of path types, given it at smaller types. Π and
    Σ are in ClosedKanPiSigma.v.

    Source: Written here, following C1b's KanComputability.v
    (CartesianPaths), whose cases of [bool] and of path types these
    restate for C1c's closed predicates (ClosedComputability.v,
    ClosedTypes.v), the case of path types as a lemma with the predicate
    at smaller types as hypothesis, as C1c's OpenKanPath.v states it for
    open terms; and through them Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Theorem 4.19 (1) (p. 23), with the
    computability of terms under a restriction, [I, φ ⊩ u : A] (§3,
    p. 6). Departures, as in C1b's KanComputability.v: the predicates
    read terms up to judgmental equality, so only Theorem 4.19 (1) is
    proved; in [bool], the equation under the cofibration follows from
    its instances (Restriction.v, Huber's Remark 4.18); in a path type,
    [com] equals [com_path] (Angiuli et al., MSCS 2021, §2.10, p. 447),
    whose applications are [com]s in the line, of smaller size.

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.ClosedConversion,
    CartesianPiSigma.Restriction, CartesianPiSigma.ComPathTyping,
    CartesianInterval.Stability, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Stability Decision.
From Loquat.CartesianPiSigma Require Export ClosedConversion Restriction ComPathTyping.
Import ListNotations.

(** * Terms under a cofibration *)

(** The paper's [I, φ ⊩ u : A]: every instance that makes [φ] hold is
    computable. *)
Definition ccomp_on (a : cof) (A : ty) (t : tm) : Prop :=
  forall rho, entails [] (csubst rho a) -> ccomp (ty_dsubst rho A) (tm_dsubst rho t).

Lemma ccomp_on_dsubst a A t sigma :
  ccomp_on a A t -> ccomp_on (csubst sigma a) (ty_dsubst sigma A) (tm_dsubst sigma t).
Proof.
  intros H rho Hr; rewrite ty_dsubst_comp, tm_dsubst_comp.
  apply H; now rewrite <- csubst_comp.
Qed.

(** * The predicate *)

(** [ckan_comp A]: every [com] in the line [A] whose parts are
    computable is computable. *)
Definition ckan_comp (A : ty) : Prop :=
  forall r r' a t b,
  kan_ok [] [] A r r' a t b -> ccompty A ->
  ccomp_on (cshift a) A t -> ccomp (ty_dsubst1 r A) b ->
  ccomp (ty_dsubst1 r' A) (com A r r' a t b).

(** * [com] at [bool] *)

(** The tube is the base's constant where [α] holds, since a boolean
    line is constant. *)
Theorem ckan_comp_bool : ckan_comp TBool.
Proof.
  intros r r' a t b HK _ Hton Hb.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  destruct HK as (_ & Ht & _ & Htb).
  change (has_ty [cshift a] [] t TBool) in Ht.
  change (ty_dsubst1 r' TBool) with TBool in *; change (ty_dsubst1 r TBool) with TBool in *.
  destruct Hb as [_ (c & Hc & Hbc)].
  assert (Hcd : forall rho, tm_dsubst rho c = c) by (destruct Hc as [-> | ->]; reflexivity).
  assert (Htc : tm_eq [cshift a] [] t c TBool).
  { apply tm_eq_of_instances; [apply W_bool, C_nil | exact Ht
      | destruct Hc as [-> | ->]; [apply T_true, C_nil | apply T_false, C_nil] |].
    intros theta Hth; specialize (Hth _ (or_introl eq_refl)).
    set (rho := fun n => theta (S n)).
    assert (Hrho : entails [] (csubst rho a))
      by (unfold cshift in Hth; rewrite csubst_comp in Hth; exact Hth).
    (* The line of the tube, with [z] free, is a constant [c0]. *)
    destruct (Hton (dup rho)) as [_ (c0 & Hc0 & Ht0)].
    { rewrite csubst_up_shift; exact (entails_shift _ _ Hrho). }
    change (ty_dsubst (dup rho) TBool) with TBool in Ht0.
    assert (Hc0d : forall rho, tm_dsubst rho c0 = c0)
      by (destruct Hc0 as [-> | ->]; reflexivity).
    pose proof (tm_eq_dsubst (dscons (theta 0) dvar) _ _ _ _ Ht0) as Hth0.
    pose proof (tm_eq_dsubst (dscons (dsubst rho r) dvar) _ _ _ _ Ht0) as Hr0.
    rewrite tm_dsubst_comp, Hc0d in Hth0, Hr0.
    pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ Htb rho) as Htb'.
    apply (tm_eq_cof_le _ []) in Htb'; [| intros c' [<- | []]; exact Hrho].
    pose proof (tm_eq_dsubst rho _ _ _ _ Hbc) as Hbc'; rewrite Hcd in Hbc'.
    (* At [z = r] it is the base, so [c0] is [c]. *)
    assert (Hcc : c0 = c).
    { apply bool_const_unique; [exact Hc0 | exact Hc |].
      replace (tm_dsubst rho (tm_dsubst1 r t))
        with (tm_dsubst (fun n => dsubst (dscons (dsubst rho r) dvar) (dup rho n)) t) in Htb'
        by (unfold tm_dsubst1; rewrite !tm_dsubst_comp; apply tm_dsubst_ext;
            intros [|n]; cbn; [reflexivity | apply csubst1_dshift_dim]).
      apply E_trans with (tm_dsubst (fun n => dsubst (dscons (dsubst rho r) dvar) (dup rho n)) t);
        [now apply E_sym | apply E_trans with (tm_dsubst rho b); [exact Htb' | exact Hbc']]. }
    subst c0; rewrite Hcd; erewrite tm_dsubst_ext; [exact Hth0 |].
    intros [|n]; cbn; [reflexivity | symmetry; apply csubst1_dshift_dim]. }
  split; [exact Hcom |]; exists c; split; [exact Hc |].
  destruct Hc as [-> | ->]; [apply E_com_true | apply E_com_false]; assumption.
Qed.

(** * The tube of [com_path] *)

Lemma com_path_tube_ccomp B a0 a1 a t :
  wf_ty [] [] (TPath B a0 a1) -> has_ty [cshift a] [] t (TPath B a0 a1) ->
  ccompty (TPath B a0 a1) -> ccomp_on (cshift a) (TPath B a0 a1) t ->
  ccomp_on (cshift (com_path_cof a)) (ty_dsubst dswap B) (com_path_tube a0 a1 a t).
Proof.
  intros HP Ht HPc Hton theta Hth.
  rewrite ccompty_path in HPc; destruct HPc as (_ & HcB & Hc0 & Hc1).
  destruct (com_path_tube_typed [] [] B a0 a1 a t HP Ht) as (_ & HT & HE0 & HE1).
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ HT theta) as HT'.
  cbn [map] in HT'; apply (has_ty_cof_cut _ _ _ _ _ Hth) in HT'.
  assert (Hcut : forall c u v C, entails [] (csubst theta c) ->
    tm_eq [c; cshift (com_path_cof a)] [] u v C ->
    tm_eq [] [] (tm_dsubst theta u) (tm_dsubst theta v) (ty_dsubst theta C)).
  { intros c u v C Hc H.
    pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ H theta) as H'.
    apply (tm_eq_cof_le _ _ _ _ _ _ H'); intros c' [<- | [<- | []]]; assumption. }
  clear HT HP.
  change (csubst theta (cshift (com_path_cof a))) with (cor (csubst theta (cshift (cshift a)))
    (cor (ceq (theta 1) d0) (ceq (theta 1) d1))) in Hth.
  set (nu := fun n => dsubst theta (dins1 n)).
  assert (Hty : ccompty (ty_dsubst theta (ty_dsubst dswap B))).
  { specialize (HcB nu (theta 1)).
    replace (ty_dsubst theta (ty_dsubst dswap B)) with (ty_dsubst (dscons (theta 1) nu) B);
      [exact HcB |].
    rewrite ty_dsubst_comp; apply ty_dsubst_ext; intros [|[|n]]; reflexivity. }
  destruct (entails_nil_or _ _ Hth) as [Ha | H01];
    [| destruct (entails_nil_or _ _ H01) as [H0 | H1]].
  - (* On [α], the tube of the left side applied to [x]. *)
    unfold com_path_tube in HT' |- *; cbn [tm_dsubst] in HT' |- *.
    eapply ccomp_tm_eq; [exact Hty | | apply E_sym, E_split_l; [exact HT' | exact Ha] | exact HT'].
    assert (Hnu : csubst nu (cshift a) = csubst theta (cshift (cshift a)))
      by (unfold cshift; rewrite !csubst_comp; now apply csubst_ext).
    pose proof (Hton nu ltac:(now rewrite Hnu)) as Hn.
    cbn [ty_dsubst] in Hn; rewrite ccomp_path in Hn.
    destruct Hn as [_ Hn]; specialize (Hn dvar (theta 1)); rewrite tm_dsubst_id in Hn.
    rewrite tm_dsubst_comp; fold nu.
    replace (ty_dsubst theta (ty_dsubst dswap B))
      with (ty_dsubst (dscons (theta 1) dvar) (ty_dsubst (dup nu) B)); [exact Hn |].
    rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [|[|n]]; cbn; try reflexivity.
    all: apply csubst1_dshift_dim.
  - (* On [x = 0], the endpoint [a0]. *)
    pose proof (Hcut (ceq (dvar 1) d0) _ _ _ H0 HE0) as Hq.
    pose proof (entails_nil_eq _ _ H0) as Heq.
    pose proof (ccomp_dsubst nu _ _ Hc0) as Hn.
    replace (ty_dsubst nu (ty_dsubst1 d0 B)) with (ty_dsubst theta (ty_dsubst dswap B)) in Hn.
    2: { unfold ty_dsubst1, nu; rewrite !ty_dsubst_comp; apply ty_dsubst_ext;
         intros [|[|n]]; cbn; congruence. }
    rewrite tm_dsubst_comp in Hq; fold nu in Hq.
    eapply ccomp_tm_eq; [exact Hty | exact Hn | apply E_sym, Hq | exact HT'].
  - (* On [x = 1], the endpoint [a1]. *)
    pose proof (Hcut (ceq (dvar 1) d1) _ _ _ H1 HE1) as Hq.
    pose proof (entails_nil_eq _ _ H1) as Heq.
    pose proof (ccomp_dsubst nu _ _ Hc1) as Hn.
    replace (ty_dsubst nu (ty_dsubst1 d1 B)) with (ty_dsubst theta (ty_dsubst dswap B)) in Hn.
    2: { unfold ty_dsubst1, nu; rewrite !ty_dsubst_comp; apply ty_dsubst_ext;
         intros [|[|n]]; cbn; congruence. }
    rewrite tm_dsubst_comp in Hq; fold nu in Hq.
    eapply ccomp_tm_eq; [exact Hty | exact Hn | apply E_sym, Hq | exact HT'].
Qed.

(** * [com] at a path type *)

(** [com] is [com_path], whose applications are [com]s in the line. *)
Theorem ckan_comp_path B a0 a1 :
  (forall A, ty_size A < ty_size (TPath B a0 a1) -> ckan_comp A) -> ckan_comp (TPath B a0 a1).
Proof.
  intros IH r r' a t b HK HtyA Hton Hb.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  pose proof (has_ty_com_path _ _ _ _ _ _ _ _ _ _ HK) as Hcp0.
  pose proof (ccompty_dsubst (dscons r' dvar) _ HtyA) as HtyR.
  apply ccomp_tm_eq with (com_path B a0 a1 r r' a t b);
    [exact HtyR | | apply E_sym, E_com_path, Hcom | exact Hcom].
  unfold ty_dsubst1; cbn [ty_dsubst]; apply ccomp_path; split; [exact Hcp0 |]; intros rho s.
  rewrite tm_dsubst_com_path, com_path_parts.
  pose proof (kan_ok_dsubst rho _ _ _ _ _ _ _ _ HK) as Kr; cbn [map ty_dsubst] in Kr.
  pose proof (has_ty_com_path _ _ _ _ _ _ _ _ _ _ Kr) as Hcp.
  unfold ty_dsubst1 in Hcp; cbn [ty_dsubst] in Hcp; rewrite com_path_parts in Hcp.
  pose proof (E_path_beta _ _ _ _ _ _ s Hcp) as Hbeta.
  replace (ty_dsubst (dscons s rho) (ty_dsubst (dup (dscons r' dvar)) B))
    with (ty_dsubst1 s (ty_dsubst (dup (dscons (dsubst rho r') dvar))
            (ty_dsubst (dup (dup rho)) B))).
  2: { unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext;
       intros [|[|n]]; cbn; try reflexivity.
       - rewrite !dsubst_comp; apply dsubst_ext; intros m; cbn; apply dsubst_id.
       - rewrite !dsubst_comp; etransitivity; [| apply dsubst_id];
           apply dsubst_ext; intros m; reflexivity. }
  pose proof (T_papp _ _ _ _ _ _ s Hcp) as Hps.
  pose proof (ccompty_dsubst (dup rho) _ HtyA) as Hr1.
  pose proof (ccompty_dsubst (dscons (dsubst rho r') dvar) _ Hr1) as Hr2.
  cbn [ty_dsubst] in Hr2; rewrite ccompty_path in Hr2; destruct Hr2 as (_ & HX & _).
  specialize (HX dvar s).
  eapply ccomp_tm_eq; [exact HX | | apply E_sym, Hbeta | exact Hps].
  clear Hbeta Hcp Hcom Hps Hcp0 HX Hr1 HtyR.
  pose proof (kan_ok_dsubst (dscons s dvar) _ _ _ _ _ _ _ _
    (kan_ok_path_body _ _ _ _ _ _ _ _ _ _ Kr)) as Kb.
  cbn [map cshift_ctx] in Kb.
  unfold tm_dsubst1 at 1; cbn [tm_dsubst].
  replace (ty_dsubst1 s (ty_dsubst (dup (dscons (dsubst rho r') dvar))
             (ty_dsubst (dup (dup rho)) B)))
    with (ty_dsubst1 (dsubst (dscons s dvar) (dshift_dim (dsubst rho r')))
            (ty_dsubst (dup (dscons s dvar)) (ty_dsubst dswap (ty_dsubst (dup (dup rho)) B)))).
  2: { rewrite csubst1_dshift_dim; unfold ty_dsubst1; rewrite !ty_dsubst_comp;
       apply ty_dsubst_ext; intros [|[|n]]; cbn; rewrite ?csubst1_dshift_dim; try reflexivity.
       rewrite !dsubst_comp; apply dsubst_ext; intros m; reflexivity. }
  apply (IH (ty_dsubst (dup (dscons s dvar)) (ty_dsubst dswap (ty_dsubst (dup (dup rho)) B))));
    [rewrite !ty_size_dsubst; simpl; lia | exact Kb | | |].
  - (* The line, an instance of the path type's line. *)
    pose proof HtyA as HP; rewrite ccompty_path in HP; destruct HP as (_ & HB & _).
    specialize (HB (dup rho) (dshift_dim s)).
    replace (ty_dsubst (dup (dscons s dvar)) (ty_dsubst dswap (ty_dsubst (dup (dup rho)) B)))
      with (ty_dsubst (dscons (dshift_dim s) (dup rho)) B); [exact HB |].
    rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [|[|n]]; cbn; try reflexivity.
    rewrite !dsubst_comp; apply dsubst_ext; intros m; reflexivity.
  - (* The tube, case by case. *)
    rewrite <- csubst_up_shift; apply ccomp_on_dsubst.
    pose proof (ccomp_on_dsubst _ _ _ (dup rho) Hton) as Hr.
    rewrite csubst_up_shift in Hr.
    pose proof (ccompty_dsubst (dup rho) _ HtyA) as Hty.
    apply com_path_tube_ccomp; [exact (proj1 Kr) | exact (proj1 (proj2 Kr)) | exact Hty | exact Hr].
  - (* The base, an application of the base. *)
    unfold com_path_base; cbn [tm_dsubst dsubst dscons].
    change (tm_dsubst (dscons s dvar) (tm_dshift (tm_dsubst rho b)))
      with (tm_dsubst1 s (tm_dshift (tm_dsubst rho b))).
    rewrite tm_dsubst1_shift, csubst1_dshift_dim.
    unfold ty_dsubst1 in Hb; cbn [ty_dsubst] in Hb; rewrite ccomp_path in Hb.
    destruct Hb as [_ Hb]; specialize (Hb rho s).
    replace (ty_dsubst1 (dsubst rho r) (ty_dsubst (dup (dscons s dvar))
               (ty_dsubst dswap (ty_dsubst (dup (dup rho)) B))))
      with (ty_dsubst (dscons s rho) (ty_dsubst (dup (dscons r dvar)) B)); [exact Hb |].
    unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext;
      intros [|[|n]]; cbn; rewrite ?csubst1_dshift_dim; try reflexivity.
    + rewrite dsubst_comp; apply dsubst_ext; intros m; reflexivity.
    + rewrite !dsubst_comp; etransitivity; [symmetry; apply dsubst_id |];
        apply dsubst_ext; intros m; reflexivity.
Qed.

(** * Examples *)

(** Coercion of [true] along the constant line of [bool] is computable. *)
Example ccomp_coe_true : ccomp TBool (coe TBool d0 d1 ttrue).
Proof.
  apply (ckan_comp_bool d0 d1 cbot abort ttrue); [| apply ccompty_bool_closed | |].
  - repeat split; cbn.
    + apply W_bool, C_nil.
    + apply T_abort; [apply E_hyp; now left | apply W_bool, C_nil].
    + apply T_true, C_nil.
    + assert (Hbot : entails [cbot] cbot) by (apply E_hyp; now left).
      apply (E_trans _ _ _ abort); [| apply E_sym]; apply E_absurd; try exact Hbot.
      * apply T_abort; [exact Hbot | apply W_bool, C_nil].
      * apply T_true, C_nil.
  - intros rho Hr; exfalso; apply consistent; exact Hr.
  - exact ccomp_true.
Qed.
