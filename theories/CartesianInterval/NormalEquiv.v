(** The normal form of a cofibration is interderivable with it: the
    cofibration entails the disjunction of its equations, and each
    equation entails the cofibration. ∀ is handled by its monotonicity
    and by stripping the equations that mention its variable.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.4 (pp. 437–439), for the cofibrations and
    their rules. The elimination of ∀ is written here; it is where the
    rule [E_all_fresh] is used.

    System: CartesianInterval. Layer: algorithms.
    Dependencies: CartesianInterval.Normal, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Export Normal.
Import ListNotations.

(** * The normal form is interderivable with the cofibration *)

Lemma csubst1_var0_up_shift a : csubst1 (dvar 0) (csubst (dup dshift) a) = a.
Proof.
  unfold csubst1; rewrite csubst_comp.
  rewrite (csubst_ext _ dvar a); [apply csubst_id | now intros [|n]].
Qed.

(** Monotonicity of ∀. *)
Lemma all_mono phi a b :
  entails phi (call a) -> entails (a :: map cshift phi) b ->
  entails phi (call b).
Proof.
  intros Ha Hb; apply E_all_intro, (entails_cut _ a); [|exact Hb].
  rewrite <- (csubst1_var0_up_shift a).
  exact (E_all_elim _ _ (dvar 0) (entails_shift _ _ Ha)).
Qed.

(** Where [∀z.α] holds, [α] holds at the fresh dimension. *)
Lemma entails_all_shift a psi : entails (cshift (call a) :: psi) a.
Proof.
  pose proof (E_all_elim (cshift (call a) :: psi) (csubst (dup dshift) a) (dvar 0)
    (E_hyp _ _ (in_eq _ _))) as H.
  now rewrite csubst1_var0_up_shift in H.
Qed.

Lemma eshift_down e :
  mentions0 e = false -> (dshift_dim (ddown (fst e)), dshift_dim (ddown (snd e))) = e.
Proof.
  destruct e as [r s]; unfold mentions0; simpl; intros H.
  apply orb_false_iff in H as [H1 H2].
  now rewrite !is_var0_false.
Qed.

Lemma cshift_disj es :
  cshift (disj es)
  = disj (map (fun e => (dshift_dim (fst e), dshift_dim (snd e))) es).
Proof. induction es as [|e es IH]; simpl; [reflexivity | now rewrite <- IH]. Qed.

(** Drop the equations of the bound variable with another term. *)
Lemma strip_fresh phi xs rs :
  (forall e, In e xs -> mentions0 e = true /\ is_refl0 e = false) ->
  entails phi (call (disj (xs ++ rs))) -> entails phi (call (disj rs)).
Proof.
  induction xs as [|[r s] xs IH]; simpl; intros Hx H; [exact H|].
  apply IH; [intros e He; apply Hx; now right|].
  destruct (Hx (r, s) (or_introl eq_refl)) as [Hm Hr].
  unfold mentions0, is_refl0 in Hm, Hr; simpl in Hm, Hr.
  destruct (is_var0 r) eqn:E1.
  - apply is_var0_true in E1; subst r; simpl in Hr.
    apply (E_all_fresh _ _ (ddown s)); now rewrite is_var0_false.
  - simpl in Hm; apply is_var0_true in Hm; subst s.
    apply (E_all_fresh _ _ (ddown r)); rewrite is_var0_false by exact E1.
    apply (all_mono _ _ _ H).
    apply (E_or_elim _ (ceq r (dvar 0)) (disj (xs ++ rs)));
      [| |apply E_hyp; now left].
    + apply E_or_l, dim_conv_sym, E_hyp; now left.
    + apply E_or_r, E_hyp; now left.
Qed.

Lemma nf_all_fwd phi es :
  existsb is_refl0 es = false ->
  entails phi (call (disj es)) ->
  entails phi (disj (map edown (filter (fun e => negb (mentions0 e)) es))).
Proof.
  intros Hr H.
  set (rs := filter (fun e => negb (mentions0 e)) es).
  assert (Hs : entails phi (call (disj rs))).
  { apply (strip_fresh _ (filter mentions0 es)).
    - intros e He; apply filter_In in He as [Hin Hm]; split; [exact Hm|].
      destruct (is_refl0 e) eqn:E; [|reflexivity].
      assert (existsb is_refl0 es = true) by (apply existsb_exists; eauto).
      congruence.
    - apply (all_mono _ _ _ H), (disj_sub _ es); [|apply E_hyp; now left].
      intros e Hin; apply in_app_iff.
      destruct (mentions0 e) eqn:E; [left | right]; apply filter_In;
        rewrite ?E; auto. }
  assert (Heq : disj rs = cshift (disj (map edown rs))).
  { rewrite cshift_disj, map_map; f_equal.
    rewrite <- (map_id rs) at 1; apply map_ext_in; intros e Hin.
    symmetry; apply eshift_down.
    apply filter_In in Hin as [_ Hm]; now apply negb_true_iff. }
  rewrite Heq in Hs; rewrite <- (csubst1_shift d0 (disj (map edown rs))).
  now apply E_all_elim.
Qed.

Theorem nf_equiv a :
  forall phi, (entails phi a -> entails phi (disj (nf a)))
              /\ (entails phi (disj (nf a)) -> entails phi a).
Proof.
  induction a as [r s | a IHa b IHb | a IHa]; intros phi; split; simpl.
  - intros H; now apply E_or_l.
  - intros H; apply (disj_elim _ [(r, s)] _ H); intros e [<- | []].
    apply E_hyp; now left.
  - intros H; apply (E_or_elim _ a b); [| |exact H].
    + apply (disj_elim _ (nf a)); [apply IHa, E_hyp; now left|].
      intros e Hin; apply (in_disj _ e); [apply in_app_iff; auto|].
      apply E_hyp; now left.
    + apply (disj_elim _ (nf b)); [apply IHb, E_hyp; now left|].
      intros e Hin; apply (in_disj _ e); [apply in_app_iff; auto|].
      apply E_hyp; now left.
  - intros H; apply (disj_elim _ _ _ H); intros e Hin.
    apply in_app_iff in Hin as [Hin | Hin]; [apply E_or_l, IHa | apply E_or_r, IHb];
      apply (in_disj _ e); auto; apply E_hyp; now left.
  - intros H; destruct (existsb is_refl0 (nf a)) eqn:Hr.
    + apply E_or_l, E_refl.
    + apply nf_all_fwd; [exact Hr|].
      apply (all_mono _ _ _ H), IHa, E_hyp; now left.
  - intros H; apply E_all_intro, IHa.
    destruct (existsb is_refl0 (nf a)) eqn:Hr.
    + apply existsb_exists in Hr as ([r s] & Hin & Hr).
      apply andb_prop in Hr as [Hr Hs]; simpl in Hr, Hs.
      apply is_var0_true in Hr, Hs; subst.
      apply (in_disj _ (dvar 0, dvar 0)); [exact Hin | apply E_refl].
    + apply entails_shift in H; rewrite cshift_disj, map_map in H.
      apply (disj_sub _ _ _ ltac:(intros e He; exact He)) in H.
      apply (disj_elim _ _ _ H); intros e Hin.
      apply in_map_iff in Hin as (e0 & <- & Hin).
      apply filter_In in Hin as [Hin Hm]; apply negb_true_iff in Hm.
      apply (in_disj _ e0); [exact Hin|].
      apply E_hyp; left; unfold edown; simpl; now rewrite (eshift_down e0 Hm).
Qed.
