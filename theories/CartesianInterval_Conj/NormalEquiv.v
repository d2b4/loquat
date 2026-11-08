(** The normal form of a cofibration with conjunction is
    interderivable with it. Under ∀, a conjunction that puts the bound
    variable equal to another term is dropped by C1a's rule
    [E_all_fresh], reached through the elimination of conjunction, and
    the kept ones are read below the binder by instantiating it.

    Source: Written here, following C1a's [NormalEquiv.v], with the
    rules for conjunction of Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.16 (p. 454).

    System: CartesianInterval_Conj. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianInterval_Conj Require Export Normal.
Import ListNotations.

Definition eshift (e : eqn) : eqn := (dshift_dim (fst e), dshift_dim (snd e)).

Lemma eshift_down e : mentions0 e = false -> eshift (edown e) = e.
Proof.
  destruct e as [r s]; unfold mentions0; simpl; intros H.
  apply orb_false_iff in H as [H1 H2].
  unfold eshift, edown; simpl; now rewrite !is_var0_false.
Qed.

Lemma cshift_conj C : cshift (conj C) = conj (map eshift C).
Proof. induction C as [|e C IH]; simpl; [reflexivity | now rewrite <- IH]. Qed.

Lemma cshift_dnf Ds : cshift (dnf Ds) = dnf (map (map eshift) Ds).
Proof.
  induction Ds as [|C Ds IH]; [reflexivity|].
  unfold cshift in *; simpl; f_equal; [apply cshift_conj | exact IH].
Qed.

(** A kept conjunction is entailed by its reading below the binder,
    shifted back. *)
Lemma conj_down0 phi C :
  keep0 C = true -> entails (conj (map eshift (down0 C)) :: phi) (conj C).
Proof.
  intros Hk; apply conj_intro; intros [r s] He.
  pose proof (proj1 (forallb_forall _ _) Hk _ He) as Hrs; cbv beta in Hrs.
  destruct (is_refl0 (r, s)) eqn:Er.
  - unfold is_refl0 in Er; simpl in Er; apply andb_prop in Er as [E1 E2].
    apply is_var0_true in E1, E2; subst; apply E_refl.
  - simpl in Hrs; apply negb_true_iff in Hrs.
    apply (conj_proj _ (map eshift (down0 C))); [|apply entails_head].
    rewrite <- (eshift_down _ Hrs) at 1; apply in_map, in_map, filter_In.
    split; [exact He | now rewrite Er].
Qed.

Lemma conj_down0_rev phi C :
  keep0 C = true -> entails (conj C :: phi) (conj (map eshift (down0 C))).
Proof.
  intros Hk; apply conj_intro; intros e' He'.
  apply in_map_iff in He' as (e0 & <- & He0); apply in_map_iff in He0 as (e & <- & He).
  apply filter_In in He as [He Hr]; apply negb_true_iff in Hr.
  pose proof (proj1 (forallb_forall _ _) Hk _ He) as Hm; cbv beta in Hm; rewrite Hr in Hm.
  simpl in Hm; apply negb_true_iff in Hm.
  rewrite (eshift_down _ Hm); exact (conj_proj _ _ _ He (entails_head _ _)).
Qed.

(** A conjunction that is not kept puts the bound variable equal to a
    term without it. *)
Lemma conj_fresh phi C :
  keep0 C = false ->
  exists r, entails (conj C :: phi) (ceq (dvar 0) (dshift_dim r)).
Proof.
  induction C as [|[r s] C IH]; [discriminate|]; unfold keep0; simpl.
  destruct (is_refl0 (r, s) || negb (mentions0 (r, s))) eqn:Hrs; simpl.
  - intros Hk; destruct (IH Hk) as (t & Ht); exists t.
    apply (entails_hyp_le _ (conj C)); [exact (entails_and_r _ _ _ (entails_head _ _)) | exact Ht].
  - intros _; apply orb_false_iff in Hrs as [Hr Hm]; apply negb_false_iff in Hm.
    unfold is_refl0, mentions0 in Hr, Hm; simpl in Hr, Hm.
    assert (H : entails (cand (ceq r s) (conj C) :: phi) (ceq r s))
      by exact (entails_and_l _ _ _ (entails_head _ _)).
    destruct (is_var0 r) eqn:E1.
    + apply is_var0_true in E1; subst r; simpl in Hr.
      exists (ddown s); now rewrite is_var0_false.
    + simpl in Hm; apply is_var0_true in Hm; subst s.
      exists (ddown r); rewrite is_var0_false by exact E1; now apply dim_conv_sym.
Qed.

(** Drop the conjunctions that put the bound variable equal to another
    term. *)
Lemma strip_fresh phi xs rs :
  (forall C, In C xs -> keep0 C = false) ->
  entails phi (call (dnf (xs ++ rs))) -> entails phi (call (dnf rs)).
Proof.
  induction xs as [|C xs IH]; simpl; intros Hx H; [exact H|].
  apply IH; [intros C' HC'; apply Hx; now right|].
  destruct (conj_fresh (map cshift phi) C (Hx C (or_introl eq_refl))) as (t & Ht).
  apply (E_all_fresh _ _ t), (all_mono _ _ _ H).
  apply (E_or_elim _ (conj C) (dnf (xs ++ rs))); [| |apply entails_head].
  - apply E_or_l; apply (entails_weaken _ _ Ht); intros d [<- | Hd]; [now left | right; now right].
  - apply E_or_r, entails_head.
Qed.

Lemma nf_all_fwd phi Ds :
  entails phi (call (dnf Ds)) -> entails phi (dnf (map down0 (filter keep0 Ds))).
Proof.
  intros H.
  set (rs := filter keep0 Ds).
  assert (Hs : entails phi (call (dnf rs))).
  { apply (strip_fresh _ (filter (fun C => negb (keep0 C)) Ds)).
    - intros C HC; apply filter_In in HC as [_ HC]; now apply negb_true_iff.
    - apply (all_mono _ _ _ H), (dnf_sub _ Ds); [|apply entails_head].
      intros C Hin; apply in_app_iff.
      destruct (keep0 C) eqn:E; [right | left]; apply filter_In; rewrite ?E; auto. }
  rewrite <- (csubst1_shift d0 (dnf (map down0 rs))).
  apply E_all_elim, (all_mono _ _ _ Hs).
  rewrite cshift_dnf; apply (dnf_elim _ _ _ (entails_head _ _)); intros C HC.
  apply (in_dnf _ (map eshift (down0 C))).
  - rewrite map_map; now apply (in_map (fun C => map eshift (down0 C))).
  - apply filter_In in HC as [_ Hk].
    apply (entails_weaken _ _ (conj_down0_rev (dnf rs :: map cshift phi) C Hk)).
    apply incl_refl.
Qed.

Theorem nf_equiv a :
  forall phi, (entails phi a -> entails phi (dnf (nf a)))
              /\ (entails phi (dnf (nf a)) -> entails phi a).
Proof.
  induction a as [r s | a IHa b IHb | a IHa b IHb | a IHa]; intros phi; split; simpl.
  - intros H; apply E_or_l, E_and_intro; [exact H | apply E_refl].
  - intros H; apply (dnf_elim _ [[(r, s)]] _ H); intros C [<- | []].
    exact (entails_and_l _ _ _ (entails_head _ _)).
  - intros H; apply (E_or_elim _ a b); [| |exact H].
    + apply (dnf_elim _ (nf a)); [apply IHa, entails_head|].
      intros C Hin; apply (in_dnf _ C); [apply in_app_iff; auto | apply entails_head].
    + apply (dnf_elim _ (nf b)); [apply IHb, entails_head|].
      intros C Hin; apply (in_dnf _ C); [apply in_app_iff; auto | apply entails_head].
  - intros H; apply (dnf_elim _ _ _ H); intros C Hin.
    apply in_app_iff in Hin as [Hin | Hin]; [apply E_or_l, IHa | apply E_or_r, IHb];
      apply (in_dnf _ C); auto; apply entails_head.
  - intros H.
    apply (dnf_elim _ (nf a)); [apply IHa, (entails_and_l _ _ _ H)|]; intros C HC.
    apply (dnf_elim _ (nf b)).
    { apply IHb; apply (entails_weaken _ _ (entails_and_r _ _ _ H)); apply incl_tl, incl_refl. }
    intros D HD; apply (in_dnf _ (C ++ D)).
    + apply in_flat_map; exists C; split; [exact HC | now apply in_map].
    + apply conj_intro; intros e He; apply in_app_iff in He as [He | He].
      * apply (conj_proj _ C _ He), E_hyp; right; now left.
      * apply (conj_proj _ D _ He), entails_head.
  - intros H; apply (dnf_elim _ _ _ H); intros CD Hin.
    apply in_flat_map in Hin as (C & HC & Hin); apply in_map_iff in Hin as (D & <- & HD).
    apply E_and_intro; [apply IHa | apply IHb].
    + apply (in_dnf _ C _ HC), conj_intro; intros e He.
      apply (conj_proj _ (C ++ D)); [apply in_app_iff; now left | apply entails_head].
    + apply (in_dnf _ D _ HD), conj_intro; intros e He.
      apply (conj_proj _ (C ++ D)); [apply in_app_iff; now right | apply entails_head].
  - intros H; apply nf_all_fwd, (all_mono _ _ _ H), IHa, entails_head.
  - intros H; apply E_all_intro, IHa.
    apply entails_shift in H; rewrite cshift_dnf in H.
    apply (dnf_elim _ _ _ H); intros C' Hin.
    rewrite map_map in Hin; apply in_map_iff in Hin as (C & <- & Hin).
    apply filter_In in Hin as [Hin Hk].
    apply (in_dnf _ C _ Hin), conj_down0, Hk.
Qed.
