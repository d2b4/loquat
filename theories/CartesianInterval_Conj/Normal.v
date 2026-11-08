(** Normal forms of cofibrations with conjunction: disjunctions of
    conjunctions of equations, with the rules that introduce and
    eliminate them, and the normal form of a cofibration, satisfied by
    the same substitutions as the cofibration. Under ∀, a conjunction
    is dropped when one of its equations puts the bound variable equal
    to another term, and kept, without its equations [x = x], when
    none does.

    Source: Written here, following C1a's [Normal.v], whose normal
    forms are disjunctions of single equations; the rules for
    conjunction are those of Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.16 (p. 454).

    The equations and C1a's operations on them, which read the bound
    variable, are C1a's.

    System: CartesianInterval_Conj. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianInterval_Conj Require Export Semantics.
Import ListNotations.

(** * Disjunctions of conjunctions of equations *)

Definition eqc (e : eqn) : cof := ceq (fst e) (snd e).

Fixpoint conj (C : list eqn) : cof :=
  match C with
  | [] => ctop
  | e :: C => cand (eqc e) (conj C)
  end.

Fixpoint dnf (Ds : list (list eqn)) : cof :=
  match Ds with
  | [] => cbot
  | C :: Ds => cor (conj C) (dnf Ds)
  end.

Lemma conj_intro phi C :
  (forall e, In e C -> entails phi (eqc e)) -> entails phi (conj C).
Proof.
  induction C as [|e C IH]; simpl; intros H; [apply E_refl|].
  apply E_and_intro; [apply H; now left | apply IH; intros e' He'; apply H; now right].
Qed.

Lemma conj_proj phi C e :
  In e C -> entails phi (conj C) -> entails phi (eqc e).
Proof.
  induction C as [|e' C IH]; simpl; [easy|].
  intros [<- | Hin] H; [exact (entails_and_l _ _ _ H) | exact (IH Hin (entails_and_r _ _ _ H))].
Qed.

Lemma in_dnf phi C Ds :
  In C Ds -> entails phi (conj C) -> entails phi (dnf Ds).
Proof.
  induction Ds as [|C' Ds IH]; simpl; [easy|].
  intros [<- | Hin] H; [now apply E_or_l | apply E_or_r; auto].
Qed.

Lemma dnf_elim phi Ds c :
  entails phi (dnf Ds) ->
  (forall C, In C Ds -> entails (conj C :: phi) c) -> entails phi c.
Proof.
  revert phi; induction Ds as [|C Ds IH]; simpl; intros phi H Hc.
  - now apply E_absurd.
  - apply (E_or_elim _ (conj C) (dnf Ds) _ (Hc C (or_introl eq_refl))); [|exact H].
    apply IH; [apply entails_head|].
    intros C' Hin; apply (entails_weaken _ _ (Hc C' (or_intror Hin))).
    intros x [<- | Hx]; [now left | right; now right].
Qed.

(** A conjunction as a hypothesis gives its equations. *)
Lemma conj_hyp phi C c :
  entails (map eqc C ++ phi) c -> entails (conj C :: phi) c.
Proof.
  intros H; apply (entails_cut_all _ _ H); intros d Hd.
  apply in_app_iff in Hd as [Hd | Hd].
  - apply in_map_iff in Hd as (e & <- & He); exact (conj_proj _ _ _ He (entails_head _ _)).
  - apply E_hyp; now right.
Qed.

Lemma dnf_sub phi Ds Ds' :
  (forall C, In C Ds -> In C Ds') -> entails phi (dnf Ds) -> entails phi (dnf Ds').
Proof.
  intros Hsub H; apply (dnf_elim _ _ _ H); intros C Hin.
  apply (in_dnf _ C); [auto | apply entails_head].
Qed.

(** * The normal form *)

(** A conjunction is kept under ∀ when each of its equations either
    is [x = x] or does not mention [x]; it is then read without the
    first and with the rest moved down. *)
Definition keep0 (C : list eqn) : bool :=
  forallb (fun e => is_refl0 e || negb (mentions0 e)) C.

Definition down0 (C : list eqn) : list eqn :=
  map edown (filter (fun e => negb (is_refl0 e)) C).

Fixpoint nf (a : cof) : list (list eqn) :=
  match a with
  | ceq r s => [[(r, s)]]
  | cor a b => nf a ++ nf b
  | cand a b => flat_map (fun C => map (app C) (nf b)) (nf a)
  | call a => map down0 (filter keep0 (nf a))
  end.

(** * The normal form is satisfied by the same substitutions *)

Definition sat_conj (sigma : nat -> dim) (C : list eqn) : Prop :=
  forall e, In e C -> sat sigma (eqc e).

Lemma sat_conj_app sigma C D :
  sat_conj sigma (C ++ D) <-> sat_conj sigma C /\ sat_conj sigma D.
Proof.
  unfold sat_conj; split.
  - intros H; split; intros e He; apply H, in_app_iff; auto.
  - intros [H1 H2] e He; apply in_app_iff in He as [He | He]; auto.
Qed.

Lemma sat_nf sigma a :
  sat sigma a <-> exists C, In C (nf a) /\ sat_conj sigma C.
Proof.
  revert sigma; induction a as [r s | a IHa b IHb | a IHa b IHb | a IHa]; intros sigma; simpl.
  - split; [intros H; exists [(r, s)]; split; [now left | intros e [<- | []]; exact H]|].
    intros (C & [<- | []] & H); exact (H _ (or_introl eq_refl)).
  - rewrite IHa, IHb; split.
    + intros [(C & Hin & H) | (C & Hin & H)]; exists C; rewrite in_app_iff; auto.
    + intros (C & Hin & H); apply in_app_iff in Hin as [Hin | Hin]; [left | right]; eauto.
  - rewrite IHa, IHb; split.
    + intros [(C & HC & H1) (D & HD & H2)]; exists (C ++ D); split.
      * apply in_flat_map; exists C; split; [exact HC | now apply in_map].
      * now apply sat_conj_app.
    + intros (CD & Hin & H); apply in_flat_map in Hin as (C & HC & Hin).
      apply in_map_iff in Hin as (D & <- & HD); apply sat_conj_app in H as [H1 H2].
      split; eauto.
  - rewrite IHa; split.
    + intros (C & Hin & H); exists (down0 C); split.
      * apply in_map, filter_In; split; [exact Hin|].
        apply forallb_forall; intros [r s] He; specialize (H _ He); simpl in H.
        unfold is_refl0, mentions0; simpl.
        destruct (is_var0 r) eqn:E1, (is_var0 s) eqn:E2; simpl; try reflexivity.
        -- apply is_var0_true in E1; subst r; simpl in H.
           now destruct (dsubst_up_neq0 sigma s E2).
        -- apply is_var0_true in E2; subst s; simpl in H.
           now destruct (dsubst_up_neq0 sigma r E1).
      * intros e' He'; apply in_map_iff in He' as ([r s] & <- & He').
        apply filter_In in He' as [He' Hr]; specialize (H _ He'); simpl in H |- *.
        unfold is_refl0 in Hr; simpl in Hr.
        destruct (is_var0 r) eqn:E1, (is_var0 s) eqn:E2; simpl in Hr; try discriminate.
        -- apply is_var0_true in E1; subst r; simpl in H.
           now destruct (dsubst_up_neq0 sigma s E2).
        -- apply is_var0_true in E2; subst s; simpl in H.
           now destruct (dsubst_up_neq0 sigma r E1).
        -- rewrite !dsubst_up_down in H by assumption; now apply dshift_dim_inj.
    + intros (C' & Hin & H); apply in_map_iff in Hin as (C & <- & Hin).
      apply filter_In in Hin as [Hin Hk]; exists C; split; [exact Hin|].
      intros [r s] He; simpl.
      pose proof (proj1 (forallb_forall _ _) Hk _ He) as Hrs.
      unfold is_refl0, mentions0 in Hrs; simpl in Hrs.
      destruct (is_var0 r) eqn:E1, (is_var0 s) eqn:E2; simpl in Hrs; try discriminate.
      * apply is_var0_true in E1, E2; now subst.
      * assert (Hd : In (edown (r, s)) (down0 C)).
        { apply in_map, filter_In; split; [exact He|].
          unfold is_refl0; simpl; now rewrite E1. }
        specialize (H _ Hd); simpl in H.
        now rewrite !dsubst_up_down, H by assumption.
Qed.
