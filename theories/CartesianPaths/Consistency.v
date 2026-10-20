(** Consistency of C1b: every judgment holds in the two-point model of
    [Model.v], so [true] and [false] are not judgmentally equal.

    Source: Written here, from the rules of [Typing.v] (Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §§2.4–2.13), with the
    soundness of entailment of C1a's [Semantics.v].

    A judgment holds in the model when it holds at every valuation [ρ]
    of the dimension variables in [{0, 1}] that satisfies its
    cofibrations and every environment [g] of values in its types: a
    type contains its element [canon], a term's value lies in its type
    and the parts of a [com] or a system agree as its typing rule asks
    ([good]), equal types have the same elements, and equal terms the same value.
    The model is not the cube model, so it says nothing of paths between
    distinct booleans; canonicity is not proved here.

    System: CartesianPaths. Layer: semantic metatheory.
    Dependencies: CartesianPaths.ModelFacts, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianPaths Require Export ModelFacts.
Import ListNotations.

(** * Soundness *)

(** What the typing of [com] and of a system says of its parts, beyond
    the value: the base lies in its type and agrees with the tube, and
    the cofibrations of a system cover the valuation, its branches
    agreeing where both hold. The rules for [com] at [r = r'] and for
    systems need it, and only the typing rule of the term states it. *)
Definition good (t : tm) (rho : nat -> bool) (g : nat -> value) : Prop :=
  match t with
  | com A r r' a t b =>
      sty (ty_dsubst1 r A) rho g (ev b rho g) /\
      (sat (dval rho) a -> ev (tm_dsubst1 r t) rho g = ev b rho g)
  | tsplit a t b u =>
      (sat (dval rho) a \/ sat (dval rho) b) /\
      (sat (dval rho) a -> sat (dval rho) b -> ev t rho g = ev u rho g)
  | _ => True
  end.

Theorem judg_sound :
  (forall phi Gamma, wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, wf_ty phi Gamma A ->
     forall rho g, scof phi rho -> sctx Gamma rho g ->
     sty A rho g (canon A rho g)) /\
  (forall phi Gamma t A, has_ty phi Gamma t A ->
     forall rho g, scof phi rho -> sctx Gamma rho g ->
     sty A rho g (ev t rho g) /\ good t rho g) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B ->
     forall rho g, scof phi rho -> sctx Gamma rho g ->
     forall v, sty A rho g v <-> sty B rho g v) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A ->
     forall rho g, scof phi rho -> sctx Gamma rho g ->
     ev t rho g = ev u rho g /\ sty A rho g (ev t rho g)).
Proof.
  assert (Hbot : forall phi rho, entails phi cbot -> scof phi rho -> False)
    by (intros phi rho He Hs; apply (scof_entails _ _ rho He) in Hs; discriminate).
  apply judg_mut; intros; try exact I.
  (* Types *)
  - simpl; auto.
  - simpl; split; [reflexivity |].
    split; [apply (sty_dsubst1 d0 A rho g) | apply (sty_dsubst1 d1 A rho g)];
      [apply H0 | apply H1]; auto.
  (* Terms *)
  - split; [eauto | exact I].
  - simpl; auto.
  - simpl; auto.
  - split; [| exact I]; simpl; apply sty_subst1.
    destruct (proj1 (H0 rho g H3 H4)) as [E | E]; rewrite E.
    + apply (sty_subst1 ttrue C rho g); eapply proj1, H1; auto.
    + apply (sty_subst1 tfalse C rho g); eapply proj1, H2; auto.
  - split; [| exact I]; simpl.
    destruct (H0 rho g H2 H3) as [E0 S0], (H1 rho g H2 H3) as [E1 S1].
    rewrite ev_dsubst1 in E0, E1, S0, S1; apply sty_dsubst1 in S0, S1; simpl in *.
    rewrite E0, E1 in *; auto.
  - split; [| exact I]; simpl; apply (sty_papp A a0 a1), H; auto.
  - split.
    + rewrite ev_com; apply sty_dsubst1; destruct (satb (dval rho) a) eqn:Ea.
      * eapply proj1, H0; [apply scof_cons_shift; [apply sat_satb; exact Ea | exact H3]
                          | apply sctx_shift, H4].
      * destruct A as [| A0 c0 c1].
        -- exact (proj1 (H1 rho g H3 H4)).
        -- exact (H _ g (scof_shift _ _ _ H3) (sctx_shift _ _ _ _ H4)).
    + split; [exact (proj1 (H1 rho g H3 H4)) |].
      intros Ha; exact (proj1 (H2 rho g (scof_cons _ _ _ Ha H3) H4)).
  - exfalso; eauto.
  - assert (Hab : sat (dval rho) (cor a b)) by (eapply scof_entails; eauto).
    simpl; split.
    + destruct (satb (dval rho) a) eqn:Ea.
      * eapply proj1, H0; [apply scof_cons; [apply sat_satb; exact Ea | exact H3]
                          | exact H4].
      * destruct Hab as [Ha | Hb]; [apply sat_satb in Ha; congruence |].
        eapply proj1, H1; [apply scof_cons; [exact Hb | exact H3] | exact H4].
    + split; [exact Hab |].
      intros Ha Hb; apply (H2 rho g); [| exact H4].
      apply scof_cons; [exact Hb | apply scof_cons; [exact Ha | exact H3]].
  - destruct (H rho g H1 H2) as [S G]; split; [apply H0 |]; auto.
  (* Equality of types *)
  - reflexivity.
  - symmetry; apply H; auto.
  - etransitivity; [apply H | apply H0]; auto.
  - simpl; destruct (H0 rho g H2 H3) as [E0 _], (H1 rho g H2 H3) as [E1 _].
    rewrite E0, E1.
    pose proof (H (bcons false rho) g (scof_shift _ _ _ H2) (sctx_shift _ _ _ _ H3))
      as HA0.
    pose proof (H (bcons true rho) g (scof_shift _ _ _ H2) (sctx_shift _ _ _ _ H3))
      as HA1.
    firstorder.
  - exfalso; eauto.
  - destruct (scof_entails _ _ _ e H3) as [Ha | Hb];
      [apply H1 | apply H2]; auto using scof_cons.
  (* Equality of terms: equivalence and conversion *)
  - split; [reflexivity | eapply proj1, H; eauto].
  - destruct (H rho g H0 H1) as [E S]; rewrite E in S; split; auto.
  - destruct (H rho g H1 H2) as [E S], (H0 rho g H1 H2) as [E' S']; split; congruence.
  - destruct (H rho g H1 H2) as [E S]; split; [exact E | apply H0; auto].
  (* Congruence *)
  - destruct (H0 rho g H3 H4) as [Eu Su], (H1 rho g H3 H4) as [E1 S1],
      (H2 rho g H3 H4) as [E2 S2].
    simpl; rewrite <- Eu, <- E1, <- E2; split; [reflexivity |].
    apply sty_subst1; destruct Su as [Ev | Ev]; rewrite Ev;
      [apply (sty_subst1 ttrue C rho g) | apply (sty_subst1 tfalse C rho g)];
      assumption.
  - destruct (H rho g H1 H2) as [S _]; split; [| exact S]; simpl.
    f_equal; apply (H0 _ g (scof_shift _ _ _ H1) (sctx_shift _ _ _ _ H2)).
  - destruct (H rho g H0 H1) as [E S]; split.
    + simpl; rewrite E, (sat_ceq _ _ _ (scof_entails _ _ _ e H0)); reflexivity.
    + simpl; apply (sty_papp A a0 a1); exact S.
  - destruct (H rho g H3 H4) as [S _]; split; [| exact S].
    rewrite ev_com in *.
    assert (Ea : satb (dval rho) a = satb (dval rho) a')
      by (apply eq_true_iff_eq; rewrite <- !sat_satb; split; intro;
          eapply scof_entails; eauto using scof_cons).
    rewrite ev_com, <- Ea, <- (sat_ceq _ _ _ (scof_entails _ _ _ e0 H3)).
    destruct (satb (dval rho) a) eqn:Ea'.
    + apply (H1 _ g); [| apply sctx_shift, H4].
      apply scof_cons_shift; [apply sat_satb; exact Ea' | exact H3].
    + rewrite <- (proj1 (H2 rho g H3 H4)); apply coev_unique.
      * apply (H0 _ g (scof_shift _ _ _ H3) (sctx_shift _ _ _ _ H4)).
      * now apply sty_dsubst1 in S.
  - destruct (H rho g H2 H3) as [S [Hab _]]; split; [| exact S]; simpl.
    assert (Ea : satb (dval rho) a = satb (dval rho) a')
      by (apply eq_true_iff_eq; rewrite <- !sat_satb; split; intro;
          eapply scof_entails; eauto using scof_cons).
    rewrite <- Ea; destruct (satb (dval rho) a) eqn:Ea'.
    + apply (H0 rho g); [apply scof_cons; [apply sat_satb; exact Ea' | exact H2] | exact H3].
    + destruct Hab as [Ha | Hb]; [apply sat_satb in Ha; congruence |].
      apply (H1 rho g); [apply scof_cons; [exact Hb | exact H2] | exact H3].
  (* Booleans *)
  - split; [reflexivity | eapply proj1, H; eauto].
  - split; [reflexivity | eapply proj1, H; eauto].
  (* Paths *)
  - destruct (H rho g H0 H1) as [S _]; split.
    + simpl; rewrite ev_dsubst1; destruct (deval rho r); reflexivity.
    + exact (sty_papp _ _ _ r _ _ _ S).
  - destruct (H rho g H0 H1) as [S _]; split; [| exact S].
    destruct S as [E _]; simpl; rewrite !ev_dshift, E; reflexivity.
  - destruct (H rho g H0 H1) as [S _]; split; [| exact (sty_papp _ _ _ d0 _ _ _ S)].
    destruct S as [E _]; simpl; rewrite E; reflexivity.
  - destruct (H rho g H0 H1) as [S _]; split; [| exact (sty_papp _ _ _ d1 _ _ _ S)].
    destruct S as [E _]; simpl; rewrite E; reflexivity.
  (* The Kan operation *)
  - destruct (H rho g H0 H1) as [S [Sb Gt]]; split; [| exact S].
    pose proof (sat_ceq _ _ _ (scof_entails _ _ _ e H0)) as Er.
    rewrite ev_com; destruct (satb (dval rho) a) eqn:Ea.
    + rewrite <- (Gt (proj2 (sat_satb _ _) Ea)), ev_dsubst1, Er; reflexivity.
    + apply sty_dsubst1 in Sb; rewrite Er in Sb.
      destruct A; [reflexivity |]; destruct Sb as [E _]; simpl; rewrite E; reflexivity.
  - split; [| apply H; auto].
    rewrite ev_com, ev_dsubst1, (proj1 (sat_satb _ _) (scof_entails _ _ _ e H0));
      reflexivity.
  - split; [| eapply proj1, H; eauto].
    rewrite ev_com; destruct (satb (dval rho) a) eqn:Ea.
    + exact (proj1 (H0 _ g (scof_cons_shift _ _ _ _ (proj2 (sat_satb _ _) Ea) H2)
                      (sctx_shift _ _ _ _ H3))).
    + exact (proj1 (H1 rho g H2 H3)).
  - split; [| eapply proj1, H; eauto].
    rewrite ev_com; destruct (satb (dval rho) a) eqn:Ea.
    + exact (proj1 (H0 _ g (scof_cons_shift _ _ _ _ (proj2 (sat_satb _ _) Ea) H2)
                      (sctx_shift _ _ _ _ H3))).
    + exact (proj1 (H1 rho g H2 H3)).
  - destruct (H rho g H0 H1) as [S _]; split; [| exact S].
    apply sty_dsubst1 in S; rewrite ev_com, ev_com_path in *.
    destruct (satb (dval rho) a); [| reflexivity].
    destruct S as [E _]; rewrite E; reflexivity.
  (* Cofibrations *)
  - exfalso; eauto.
  - destruct (H rho g H0 H1) as [S _]; split; [| exact S]; simpl.
    now rewrite (proj1 (sat_satb _ _) (scof_entails _ _ _ e H0)).
  - destruct (H rho g H0 H1) as [S [_ Gtu]]; split; [| exact S]; simpl.
    pose proof (scof_entails _ _ _ e H0) as Hb.
    destruct (satb (dval rho) a) eqn:Ea; [| reflexivity].
    apply Gtu; [apply sat_satb |]; assumption.
  - split; [simpl; now destruct (satb (dval rho) a) | eapply proj1, H; eauto].
Qed.

(** * Consistency *)

Theorem consistency : ~ tm_eq [] [] ttrue tfalse TBool.
Proof.
  intros H.
  destruct (proj2 (proj2 (proj2 (proj2 judg_sound))) _ _ _ _ _ H
              (fun _ => false) (fun _ => vjunk)) as [Heq _].
  - intros c [].
  - intros n A Hn; inversion Hn.
  - discriminate.
Qed.
