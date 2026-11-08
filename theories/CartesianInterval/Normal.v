(** Normal forms of cofibrations: every cofibration is a finite
    disjunction of equations satisfied by the same substitutions
    (NormalEquiv.v shows the two interderivable). ∀ is eliminated by
    dropping the equations that mention its variable, or by the true
    equation when one of them is [x = x].

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.4 (pp. 437–439), for the cofibrations and
    their rules. The elimination of ∀ is written here.

    System: CartesianInterval. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Export Semantics.
Import ListNotations.

(** * Equations and their disjunctions *)

Definition eqn : Type := (dim * dim)%type.

Definition eqc (e : eqn) : cof := ceq (fst e) (snd e).

(** An equation that entails [0 = 1]. *)
Definition eqn_absurd (e : eqn) : Prop := entails [eqc e] cbot.

Fixpoint disj (es : list eqn) : cof :=
  match es with
  | [] => cbot
  | e :: es => cor (eqc e) (disj es)
  end.

Lemma in_disj phi e es :
  In e es -> entails phi (eqc e) -> entails phi (disj es).
Proof.
  induction es as [|e' es IH]; simpl; [easy|].
  intros [<- | Hin] H; [now apply E_or_l | apply E_or_r; auto].
Qed.

Lemma disj_elim phi es c :
  entails phi (disj es) ->
  (forall e, In e es -> entails (eqc e :: phi) c) -> entails phi c.
Proof.
  revert phi; induction es as [|e es IH]; simpl; intros phi H Hc.
  - now apply E_absurd.
  - apply (E_or_elim _ (eqc e) (disj es) _ (Hc e (or_introl eq_refl))); [|exact H].
    apply IH; [apply E_hyp; now left|].
    intros e' Hin; apply (entails_weaken _ _ (Hc e' (or_intror Hin))).
    intros x [<- | Hx]; [now left | right; now right].
Qed.

Lemma disj_sub phi es es' :
  (forall e, In e es -> In e es') ->
  entails phi (disj es) -> entails phi (disj es').
Proof.
  intros Hsub H; apply (disj_elim _ _ _ H); intros e Hin.
  apply (in_disj _ e); [auto | apply E_hyp; now left].
Qed.

(** * Eliminating ∀ *)

Definition is_var0 (r : dim) : bool :=
  match r with dvar 0 => true | _ => false end.

Definition mentions0 (e : eqn) : bool := is_var0 (fst e) || is_var0 (snd e).
Definition is_refl0 (e : eqn) : bool := is_var0 (fst e) && is_var0 (snd e).

(** Strengthen a dimension term that does not mention index 0. *)
Definition ddown (r : dim) : dim :=
  match r with
  | dvar (S n) => dvar n
  | r => r
  end.

Definition edown (e : eqn) : eqn := (ddown (fst e), ddown (snd e)).

Fixpoint nf (a : cof) : list eqn :=
  match a with
  | ceq r s => [(r, s)]
  | cor a b => nf a ++ nf b
  | call a =>
      if existsb is_refl0 (nf a) then [(d0, d0)]
      else map edown (filter (fun e => negb (mentions0 e)) (nf a))
  end.

Lemma is_var0_true r : is_var0 r = true -> r = dvar 0.
Proof. now destruct r as [| |[|]]. Qed.

Lemma is_var0_false r : is_var0 r = false -> dshift_dim (ddown r) = r.
Proof. now destruct r as [| |[|]]. Qed.

(** Weaken an equation past a fresh dimension variable, the inverse of
    [edown] on one that does not mention index 0. *)
Definition eshift (e : eqn) : eqn := (dshift_dim (fst e), dshift_dim (snd e)).

Lemma eshift_down e : mentions0 e = false -> eshift (edown e) = e.
Proof.
  destruct e as [r s]; unfold mentions0; simpl; intros H.
  apply orb_false_iff in H as [H1 H2].
  unfold eshift, edown; simpl; now rewrite !is_var0_false.
Qed.

Lemma dsubst_up_down sigma r :
  is_var0 r = false ->
  dsubst (dup sigma) r = dshift_dim (dsubst sigma (ddown r)).
Proof. intros H; rewrite <- (is_var0_false r H) at 1; apply dsubst_up_shift. Qed.

Lemma dshift_dim_inj r s : dshift_dim r = dshift_dim s -> r = s.
Proof. unfold dshift_dim, dshift; destruct r, s; simpl; congruence. Qed.

Lemma dsubst_up_neq0 sigma r :
  is_var0 r = false -> dsubst (dup sigma) r <> dvar 0.
Proof. intros H; rewrite dsubst_up_down by exact H; apply dshift_dim_neq. Qed.

(** * The normal form is satisfied by the same substitutions *)

Lemma sat_nf sigma a :
  sat sigma a <-> exists e, In e (nf a) /\ sat sigma (eqc e).
Proof.
  revert sigma; induction a as [r s | a IHa b IHb | a IHa]; intros sigma.
  - simpl; split; [intros H; exists (r, s); auto | intros (e & [<- | []] & H); exact H].
  - simpl; rewrite IHa, IHb; split.
    + intros [(e & Hin & H) | (e & Hin & H)]; exists e;
        rewrite in_app_iff; auto.
    + intros (e & Hin & H); apply in_app_iff in Hin as [Hin | Hin];
        [left | right]; eauto.
  - simpl; rewrite IHa.
    destruct (existsb is_refl0 (nf a)) eqn:Hr.
    + apply existsb_exists in Hr as ([r s] & Hin & Hr).
      apply andb_prop in Hr as [Hr Hs]; simpl in Hr, Hs.
      apply is_var0_true in Hr, Hs; subst.
      split; [intros _; exists (d0, d0); simpl; auto|].
      intros _; exists (dvar 0, dvar 0); split; [exact Hin | reflexivity].
    + split.
      * intros ([r s] & Hin & H).
        destruct (is_var0 r) eqn:E1, (is_var0 s) eqn:E2.
        -- assert (Hc : existsb is_refl0 (nf a) = true)
             by (apply existsb_exists; exists (r, s); split;
                 [exact Hin | unfold is_refl0; simpl; now rewrite E1, E2]).
           congruence.
        -- apply is_var0_true in E1; subst r; simpl in H.
           now destruct (dsubst_up_neq0 sigma s E2).
        -- apply is_var0_true in E2; subst s; simpl in H.
           now destruct (dsubst_up_neq0 sigma r E1).
        -- exists (edown (r, s)); split.
           ++ apply in_map, filter_In; split; [exact Hin|].
              unfold mentions0; simpl; now rewrite E1, E2.
           ++ simpl in *; rewrite !dsubst_up_down in H by assumption.
              now apply dshift_dim_inj.
      * intros (e' & Hin & H).
        apply in_map_iff in Hin as ([r s] & <- & Hin).
        apply filter_In in Hin as [Hin Hm].
        unfold mentions0 in Hm; simpl in Hm.
        apply negb_true_iff, orb_false_iff in Hm as [E1 E2].
        exists (r, s); split; [exact Hin|]; simpl in *.
        now rewrite !dsubst_up_down, H by assumption.
Qed.
