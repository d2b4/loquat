(** Computability of the Kan operation of C1b, after Huber: a [com]
    whose line of types is computable, whose tube is computable where
    its cofibration holds and whose base is computable is computable.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Theorem 4.19 (1) (p. 23), with its
    computability of path types (rule Pa-C, §3, p. 6) and of terms
    under a restriction, [I, φ ⊩ u : A] (§3, p. 6). Departures:
    - C1b's predicates read terms up to judgmental equality
      (Computability.v), so Theorem 4.19's equalities (2) and (3)
      follow from congruence, and only (1) is proved.
    - A type is computable when, at each path type in it, the line is
      computable and the endpoints are, as in rule Pa-C; the paper's
      typing premises are carried apart, by [kan_ok].
    - In [bool], the tube is constant where its cofibration holds,
      because the base is a constant and a boolean line is constant
      (the paper's discreteness of [N]); the equation under the
      cofibration then follows from its instances (Restriction.v,
      Huber's Remark 4.18). In a path type, [com] equals [com_path]
      (Angiuli et al., MSCS 2021, §2.10, p. 447), whose applications
      are [com]s in the line, of smaller size, with a tube computable
      case by case: where a cofibration holds without hypotheses, one
      of its disjuncts holds.

    System: CartesianPaths. Layer: semantic metatheory.
    Dependencies: CartesianPaths.ComPathTyping, CartesianPaths.Computability,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Semantics Decision.
From Loquat.CartesianPaths Require Export ComPathTyping Computability.
Import ListNotations.

(** * Computable types and terms under a cofibration *)

(** A type is computable when the endpoints of each path type in it
    are computable. *)
Fixpoint ty_computable (A : ty) : Prop :=
  match A with
  | TBool => True
  | TPath B a0 a1 =>
      ty_computable B /\ computable (ty_dsubst1 d0 B) a0 /\
      computable (ty_dsubst1 d1 B) a1
  end.

(** The paper's [I, φ ⊩ u : A]: every instance that makes [φ] hold is
    computable. *)
Definition computable_on (a : cof) (A : ty) (t : tm) : Prop :=
  forall rho, entails [] (csubst rho a) ->
    computable (ty_dsubst rho A) (tm_dsubst rho t).

Lemma ty_computable_dsubst A rho :
  ty_computable A -> ty_computable (ty_dsubst rho A).
Proof.
  revert rho; induction A as [| B IH a0 a1]; intros rho; simpl; [auto |].
  intros (HB & H0 & H1); split; [now apply IH |].
  split; [pose proof (computable_dsubst _ _ rho H0) as H | pose proof (computable_dsubst _ _ rho H1) as H];
    rewrite ty_dsubst_dsubst1 in H; exact H.
Qed.

Lemma computable_on_dsubst a A t sigma :
  computable_on a A t ->
  computable_on (csubst sigma a) (ty_dsubst sigma A) (tm_dsubst sigma t).
Proof.
  intros H rho Hr; rewrite ty_dsubst_comp, tm_dsubst_comp.
  apply H; now rewrite <- csubst_comp.
Qed.

(** * Entailment without hypotheses *)

Lemma entails_nil_eq r s : entails [] (ceq r s) -> r = s.
Proof.
  intros H; pose proof (entails_sound _ _ H dvar ltac:(intros c [])) as Hs.
  simpl in Hs; now rewrite !dsubst_id in Hs.
Qed.

(** * The tube of [com_path] *)

Lemma com_path_tube_computable B a0 a1 a t :
  wf_ty [] [] (TPath B a0 a1) -> has_ty [cshift a] [] t (TPath B a0 a1) ->
  ty_computable (TPath B a0 a1) -> computable_on (cshift a) (TPath B a0 a1) t ->
  computable_on (cshift (com_path_cof a)) (ty_dsubst dswap B)
    (com_path_tube a0 a1 a t).
Proof.
  intros HP Ht (_ & Hc0 & Hc1) Hton theta Hth.
  destruct (com_path_tube_typed [] [] B a0 a1 a t HP Ht) as (_ & HT & HE0 & HE1).
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ HT theta) as HT'.
  cbn [map] in HT'; apply (has_ty_cof_cut _ _ _ _ _ Hth) in HT'.
  change (map _ (dshift_ctx (dshift_ctx []))) with (@nil ty) in HT'.
  assert (Hcut : forall c u v C, entails [] (csubst theta c) ->
    tm_eq [c; cshift (com_path_cof a)] [] u v C ->
    tm_eq [] [] (tm_dsubst theta u) (tm_dsubst theta v) (ty_dsubst theta C)).
  { intros c u v C Hc H.
    pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ H theta) as H'.
    apply (tm_eq_cof_le _ _ _ _ _ _ H'); intros c' [<- | [<- | []]]; assumption. }
  clear HT HP.
  change (csubst theta (cshift (com_path_cof a))) with (cor (csubst theta (cshift (cshift a)))
    (cor (ceq (theta 1) d0) (ceq (theta 1) d1))) in Hth.
  destruct (entails_nil_or _ _ Hth) as [Ha | H01];
    [| destruct (entails_nil_or _ _ H01) as [H0 | H1]].
  - (* On [α], the tube of the left side applied to [x]. *)
    unfold com_path_tube in HT' |- *; cbn [tm_dsubst] in HT' |- *.
    eapply computable_tm_eq; [| apply E_sym, E_split_l; [exact HT' | exact Ha]].
    set (nu := fun n => dsubst theta (dins1 n)).
    assert (Hnu : csubst nu (cshift a) = csubst theta (cshift (cshift a)))
      by (unfold cshift; rewrite !csubst_comp; now apply csubst_ext).
    pose proof (Hton nu ltac:(now rewrite Hnu)) as Hn.
    cbn [ty_dsubst] in Hn; rewrite computable_path in Hn.
    specialize (Hn dvar (theta 1)); rewrite tm_dsubst_id in Hn.
    rewrite tm_dsubst_comp; fold nu.
    replace (ty_dsubst theta (ty_dsubst dswap B))
      with (ty_dsubst (dscons (theta 1) dvar) (ty_dsubst (dup nu) B)); [exact Hn |].
    rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [|[|n]]; cbn; try reflexivity.
    all: apply csubst1_dshift_dim.
  - (* On [x = 0], the endpoint [a0]. *)
    eapply computable_tm_eq; [| apply E_sym, (Hcut (ceq (dvar 1) d0)); [exact H0 | exact HE0]].
    pose proof (entails_nil_eq _ _ H0) as Heq.
    pose proof (computable_dsubst _ _ (fun n => dsubst theta (dins1 n)) Hc0) as Hn.
    rewrite tm_dsubst_comp; replace (ty_dsubst theta (ty_dsubst dswap B))
      with (ty_dsubst (fun n => dsubst theta (dins1 n)) (ty_dsubst1 d0 B)); [exact Hn |].
    unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [|[|n]]; cbn;
      congruence.
  - (* On [x = 1], the endpoint [a1]. *)
    eapply computable_tm_eq; [| apply E_sym, (Hcut (ceq (dvar 1) d1)); [exact H1 | exact HE1]].
    pose proof (entails_nil_eq _ _ H1) as Heq.
    pose proof (computable_dsubst _ _ (fun n => dsubst theta (dins1 n)) Hc1) as Hn.
    rewrite tm_dsubst_comp; replace (ty_dsubst theta (ty_dsubst dswap B))
      with (ty_dsubst (fun n => dsubst theta (dins1 n)) (ty_dsubst1 d1 B)); [exact Hn |].
    unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [|[|n]]; cbn;
      congruence.
Qed.

(** * Computability of [com] *)

Theorem computable_com A r r' a t b :
  kan_ok [] [] A r r' a t b -> ty_computable A ->
  computable_on (cshift a) A t -> computable (ty_dsubst1 r A) b ->
  computable (ty_dsubst1 r' A) (com A r r' a t b).
Proof.
  revert r r' a t b; induction A as [[| B a0 a1] IH] using size_ind;
    intros r r' a t b HK HtyA Hton Hb.
  - (* [bool]: the tube is the base's constant where [α] holds. *)
    pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
    destruct HK as (_ & Ht & _ & Htb).
    change (has_ty [cshift a] [] t TBool) in Ht.
    change (ty_dsubst1 r' TBool) with TBool in *; change (ty_dsubst1 r TBool) with TBool in *.
    destruct Hb as (c & Hc & Hbc).
    assert (Hcd : forall rho, tm_dsubst rho c = c) by (destruct Hc as [-> | ->]; reflexivity).
    assert (Htc : tm_eq [cshift a] [] t c TBool).
    { apply tm_eq_of_instances; [apply W_bool, C_nil | exact Ht
        | destruct Hc as [-> | ->]; [apply T_true, C_nil | apply T_false, C_nil] |].
      intros theta Hth; specialize (Hth _ (or_introl eq_refl)).
      set (rho := fun n => theta (S n)).
      assert (Hrho : entails [] (csubst rho a))
        by (unfold cshift in Hth; rewrite csubst_comp in Hth; exact Hth).
      (* The line of the tube, with [z] free, is a constant [c0]. *)
      destruct (Hton (dup rho)) as (c0 & Hc0 & Ht0).
      { rewrite csubst_up_shift; exact (entails_shift _ _ Hrho). }
      change (ty_dsubst (dup rho) TBool) with TBool in Ht0.
      assert (Hc0d : forall rho, tm_dsubst rho c0 = c0)
        by (destruct Hc0 as [-> | ->]; reflexivity).
      pose proof (tm_eq_nil_dsubst (dscons (theta 0) dvar) _ _ _ Ht0) as Hth0.
      pose proof (tm_eq_nil_dsubst (dscons (dsubst rho r) dvar) _ _ _ Ht0) as Hr0.
      rewrite tm_dsubst_comp, Hc0d in Hth0, Hr0.
      pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ Htb rho) as Htb'.
      apply (tm_eq_cof_le _ []) in Htb'; [| intros c' [<- | []]; exact Hrho].
      pose proof (tm_eq_nil_dsubst rho _ _ _ Hbc) as Hbc'; rewrite Hcd in Hbc'.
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
    exists c; split; [exact Hc |].
    destruct Hc as [-> | ->]; [apply E_com_true | apply E_com_false]; assumption.
  - (* A path type: [com] is [com_path], whose applications are [com]s
       in the line. *)
    pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
    apply computable_tm_eq with (com_path B a0 a1 r r' a t b); [| apply E_sym, E_com_path, Hcom].
    unfold ty_dsubst1; cbn [ty_dsubst]; apply computable_path; intros rho s.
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
    eapply computable_tm_eq; [| apply E_sym, Hbeta]; clear Hbeta Hcp Hcom.
    pose proof (kan_ok_dsubst (dscons s dvar) _ _ _ _ _ _ _ _
      (kan_ok_path_body _ _ _ _ _ _ _ _ _ _ Kr)) as Kb.
    cbn [map cshift_ctx dshift_ctx] in Kb.
    unfold tm_dsubst1 at 1; cbn [tm_dsubst].
    replace (ty_dsubst1 s (ty_dsubst (dup (dscons (dsubst rho r') dvar))
               (ty_dsubst (dup (dup rho)) B)))
      with (ty_dsubst1 (dsubst (dscons s dvar) (dshift_dim (dsubst rho r')))
              (ty_dsubst (dup (dscons s dvar)) (ty_dsubst dswap (ty_dsubst (dup (dup rho)) B)))).
    2: { rewrite csubst1_dshift_dim; unfold ty_dsubst1; rewrite !ty_dsubst_comp;
         apply ty_dsubst_ext; intros [|[|n]]; cbn; rewrite ?csubst1_dshift_dim; try reflexivity.
         rewrite !dsubst_comp; apply dsubst_ext; intros m; reflexivity. }
    apply IH; [rewrite !ty_size_dsubst; simpl; lia | exact Kb | | |].
    + apply ty_computable_dsubst, ty_computable_dsubst, ty_computable_dsubst, (proj1 HtyA).
    + rewrite <- csubst_up_shift; apply computable_on_dsubst.
      pose proof (computable_on_dsubst _ _ _ (dup rho) Hton) as Hr; rewrite csubst_up_shift in Hr.
      apply com_path_tube_computable; [exact (proj1 Kr) | exact (proj1 (proj2 Kr))
        | exact (ty_computable_dsubst _ (dup rho) HtyA) | exact Hr].
    + unfold com_path_base; cbn [tm_dsubst dsubst dscons].
      change (tm_dsubst (dscons s dvar) (tm_dshift (tm_dsubst rho b)))
        with (tm_dsubst1 s (tm_dshift (tm_dsubst rho b))).
      rewrite tm_dsubst1_shift, csubst1_dshift_dim.
      unfold ty_dsubst1 in Hb; cbn [ty_dsubst] in Hb; rewrite computable_path in Hb.
      specialize (Hb rho s).
      replace (ty_dsubst1 (dsubst rho r) (ty_dsubst (dup (dscons s dvar))
                 (ty_dsubst dswap (ty_dsubst (dup (dup rho)) B))))
        with (ty_dsubst (dscons s rho) (ty_dsubst (dup (dscons r dvar)) B)); [exact Hb |].
      unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext;
        intros [|[|n]]; cbn; rewrite ?csubst1_dshift_dim; try reflexivity.
      * rewrite dsubst_comp; apply dsubst_ext; intros m; reflexivity.
      * rewrite !dsubst_comp; etransitivity; [symmetry; apply dsubst_id |];
          apply dsubst_ext; intros m; reflexivity.
Qed.

(** * Examples *)

(** Coercion of [true] along the constant line of [bool] is computable. *)
Example computable_coe_true : computable TBool (coe TBool d0 d1 ttrue).
Proof.
  apply (computable_com TBool d0 d1 cbot abort ttrue); [| exact I | |].
  - repeat split; cbn.
    + apply W_bool, C_nil.
    + apply T_abort; [apply E_hyp; now left | apply W_bool, C_nil].
    + apply T_true, C_nil.
    + assert (Hbot : entails [cbot] cbot) by (apply E_hyp; now left).
      apply (E_trans _ _ _ abort); [| apply E_sym]; apply E_absurd; try exact Hbot.
      * apply T_abort; [exact Hbot | apply W_bool, C_nil].
      * apply T_true, C_nil.
  - intros rho Hr; exfalso; apply consistent; exact Hr.
  - exists ttrue; split; [now left | apply E_refl, T_true, C_nil].
Qed.
