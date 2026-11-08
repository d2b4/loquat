(** Decidability of entailment with conjunction, and of the equality
    of cofibrations: a procedure that takes one conjunction of each
    hypothesis's normal form, unifies the equations taken, and checks
    that the unifier makes every equation of some conjunction of the
    goal's normal form trivial, proved sound and complete for the
    rules, which so are complete for the cube model. Two cofibrations
    are decided equal by deciding entailment both ways.

    Source: Written here, following C1a's [Decision.v], whose normal
    forms have one equation where these have a conjunction, and whose
    unifier, C1a's [solve], is used as it is; the lemmas that the
    equations entail their unifier are C1a's [Unify.v]'s, restated over
    this system's entailment. The rules decided are those of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.4 (p. 439) and
    §2.16 (p. 454).

    System: CartesianInterval_Conj. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianInterval_Conj Require Export NormalEquiv.
Import ListNotations.

(** * The procedure *)

(** The ways of choosing one conjunction from each disjunction, joined. *)
Fixpoint choices (Ds : list (list (list eqn))) : list (list eqn) :=
  match Ds with
  | [] => [[]]
  | D :: Ds => flat_map (fun C => map (app C) (choices Ds)) D
  end.

(** One conjunction entails [a] when it is inconsistent, or when its
    unifier makes every equation of a conjunction of [a]'s normal form
    trivial. *)
Definition branch_ok (a : cof) (C : list eqn) : bool :=
  match solve dvar C with
  | None => true
  | Some theta =>
      existsb (forallb (fun e => dim_eqb (dsubst theta (fst e)) (dsubst theta (snd e))))
        (nf a)
  end.

Definition decide (phi : list cof) (a : cof) : bool :=
  forallb (branch_ok a) (choices (map nf phi)).

(** The equality of cofibrations, decided as entailment both ways. *)
Definition decide_eq (phi : list cof) (a b : cof) : bool :=
  decide (a :: phi) b && decide (b :: phi) a.

Example decide_corner_in_and :
  decide [cand (ceq (dvar 1) d0) (ceq (dvar 0) d1)] (ceq (dvar 1) d0) = true.
Proof. reflexivity. Qed.

Example decide_and_or_distrib :
  decide [cand (ceq (dvar 1) d0) (cor (ceq (dvar 0) d0) (ceq (dvar 0) d1))]
    (cor (cand (ceq (dvar 1) d0) (ceq (dvar 0) d0)) (cand (ceq (dvar 0) d1) (ceq (dvar 1) d0)))
  = true.
Proof. reflexivity. Qed.

Example decide_and_not_or :
  decide [cor (ceq (dvar 1) d0) (ceq (dvar 0) d1)] (cand (ceq (dvar 1) d0) (ceq (dvar 0) d1))
  = false.
Proof. reflexivity. Qed.

Example decide_all_fresh_and :
  decide [call (cor (cand (ceq (dvar 0) (dvar 1)) (ceq (dvar 1) d0)) (ceq (dvar 1) d1))]
    (ceq (dvar 0) d1) = true.
Proof. reflexivity. Qed.

Example decide_eq_or_bot :
  decide_eq [] (cor (cand (ceq (dvar 0) d0) (ceq (dvar 1) d1)) cbot)
    (cand (ceq (dvar 1) d1) (ceq (dvar 0) d0)) = true.
Proof. reflexivity. Qed.

(** * Soundness *)

Lemma choices_cons D Ds C C' :
  In C D -> In C' (choices Ds) -> In (C ++ C') (choices (D :: Ds)).
Proof. intros HC HC'; simpl; apply in_flat_map; exists C; auto using in_map. Qed.

Lemma entails_split a Ds :
  forall Gamma, (forall D, In D Ds -> entails Gamma (dnf D)) ->
  (forall C, In C (choices Ds) -> entails (map eqc C ++ Gamma) a) ->
  entails Gamma a.
Proof.
  induction Ds as [|D Ds IH]; intros Gamma HD HC.
  - exact (HC [] (or_introl eq_refl)).
  - apply (dnf_elim _ D); [apply HD; now left|].
    intros C HCD; apply IH.
    + intros D' HD'; apply (entails_weaken Gamma); [apply HD; now right|].
      intros c Hc; now right.
    + intros C' HC'; apply (entails_cut_all _ _ (HC _ (choices_cons _ _ _ _ HCD HC'))).
      intros c Hc; rewrite map_app, <- app_assoc in Hc.
      apply in_app_iff in Hc as [Hc | Hc].
      * apply in_map_iff in Hc as (e & <- & He).
        apply (conj_proj _ _ _ He), E_hyp, in_app_iff; right; now left.
      * apply E_hyp; apply in_app_iff in Hc as [Hc | Hc]; apply in_app_iff;
          [now left | right; now right].
Qed.

(** * The equations entail their unifier *)

Section Derivation.

Variable Gamma : list cof.

Definition entails_unifier (theta : nat -> dim) : Prop :=
  forall k, entails Gamma (ceq (dvar k) (theta k)).

Lemma entails_unifier_dim theta r :
  entails_unifier theta -> entails Gamma (ceq r (dsubst theta r)).
Proof. intros H; destruct r; simpl; [apply E_refl | apply E_refl | apply H]. Qed.

Lemma entails_unifier_assign theta n t :
  entails_unifier theta -> entails Gamma (ceq (dvar n) t) ->
  entails_unifier (assign theta n t).
Proof.
  intros H Hn k; unfold assign; specialize (H k).
  destruct (theta k) as [| |m]; simpl; [exact H | exact H|].
  unfold dassign; destruct (Nat.eqb m n) eqn:En; [|exact H].
  apply Nat.eqb_eq in En; subst m.
  apply (dim_conv_trans _ _ (dvar n)); [exact H | exact Hn].
Qed.

Lemma solve_entails C theta :
  (forall e, In e C -> entails Gamma (eqc e)) -> entails_unifier theta ->
  match solve theta C with
  | None => entails Gamma cbot
  | Some theta' => entails_unifier theta'
  end.
Proof.
  revert theta; induction C as [|[r s] C IH]; intros theta HC Ht; simpl; [exact Ht|].
  assert (Hrs : entails Gamma (ceq (dsubst theta r) (dsubst theta s))).
  { apply (dim_conv_trans _ _ r); [apply dim_conv_sym, entails_unifier_dim, Ht|].
    apply (dim_conv_trans _ _ s); [apply (HC (r, s)); now left|].
    apply entails_unifier_dim, Ht. }
  assert (HC' : forall e, In e C -> entails Gamma (eqc e))
    by (intros e He; apply HC; now right).
  destruct (dim_eqb _ _) eqn:Eq; [now apply IH|].
  destruct (dsubst theta r) as [| |n], (dsubst theta s) as [| |m];
    try discriminate Eq;
    try (apply IH; [exact HC'|]; apply entails_unifier_assign; [exact Ht|];
         first [exact Hrs | apply dim_conv_sym, Hrs]).
  - exact Hrs.
  - apply dim_conv_sym, Hrs.
Qed.

End Derivation.

Lemma branch_ok_entails a C Gamma :
  branch_ok a C = true -> entails (map eqc C ++ Gamma) a.
Proof.
  set (G := map eqc C ++ Gamma).
  assert (HC : forall e, In e C -> entails G (eqc e)).
  { intros e He; apply E_hyp, in_app_iff; left; now apply in_map. }
  pose proof (solve_entails G C dvar HC ltac:(intros k; apply E_refl)) as Hs.
  unfold branch_ok; destruct (solve dvar C) as [theta|].
  - intros Hex; apply existsb_exists in Hex as (D & Hin & Heq).
    apply (proj2 (nf_equiv a G)), (in_dnf _ D _ Hin), conj_intro; intros [r s] He.
    apply (proj1 (forallb_forall _ _) Heq), dim_eqb_spec in He; simpl in He.
    apply (dim_conv_trans _ _ (dsubst theta r)); [now apply entails_unifier_dim|].
    rewrite He; apply dim_conv_sym; now apply entails_unifier_dim.
  - intros _; now apply E_absurd.
Qed.

(** The normal form of each cofibration of [φ] holds under [φ]. *)
Lemma entails_nf_all phi : forall D, In D (map nf phi) -> entails phi (dnf D).
Proof.
  intros D HD; apply in_map_iff in HD as (c & <- & Hc).
  apply (proj1 (nf_equiv c phi)), E_hyp, Hc.
Qed.

Theorem decide_sound phi a : decide phi a = true -> entails phi a.
Proof.
  intros H; apply (entails_split a (map nf phi)); [apply entails_nf_all |].
  intros C HC; apply branch_ok_entails.
  unfold decide in H; rewrite forallb_forall in H; auto.
Qed.

(** * Completeness *)

(** A choice contains a conjunction of each disjunction. *)
Lemma choices_pick Ds C D :
  In C (choices Ds) -> In D Ds -> exists C0, In C0 D /\ incl C0 C.
Proof.
  revert C; induction Ds as [|D' Ds IH]; intros C HC HD; [destruct HD|].
  simpl in HC; apply in_flat_map in HC as (C0 & HC0 & HC).
  apply in_map_iff in HC as (C' & <- & HC').
  destruct HD as [<- | HD].
  - exists C0; split; [exact HC0 | apply incl_appl, incl_refl].
  - destruct (IH C' HC' HD) as (C1 & ? & Hi); exists C1; split; [auto|].
    now apply incl_appr.
Qed.

Theorem models_decide phi a : models phi a -> decide phi a = true.
Proof.
  intros Hm; unfold decide; apply forallb_forall; intros C HC.
  unfold branch_ok; destruct (solve dvar C) as [theta|] eqn:Hs; [|reflexivity].
  destruct (solve_unifies C dvar theta ltac:(easy) Hs) as (_ & Hu & _).
  assert (Ha : sat theta a).
  { apply Hm; intros c Hc; apply sat_nf.
    destruct (choices_pick _ _ (nf c) HC (in_map nf _ _ Hc)) as (C0 & HC0 & Hi).
    exists C0; split; [exact HC0|]; intros e He; exact (Hu e (Hi _ He)). }
  apply sat_nf in Ha as (D & HD & Hsat).
  apply existsb_exists; exists D; split; [exact HD|].
  apply forallb_forall; intros e He; now apply dim_eqb_spec, (Hsat e He).
Qed.

Theorem decide_complete phi a : entails phi a -> decide phi a = true.
Proof. intros H; apply models_decide, entails_sound, H. Qed.

(** The rules are complete for the cube model. *)
Theorem entails_complete phi a : models phi a -> entails phi a.
Proof. intros H; apply decide_sound, models_decide, H. Qed.

Theorem entails_dec phi a : {entails phi a} + {~ entails phi a}.
Proof.
  destruct (decide phi a) eqn:H; [left; now apply decide_sound|].
  right; intros He; apply decide_complete in He; congruence.
Defined. (* computes: a decider, run by reduction *)

(** * Equality of cofibrations *)

Theorem decide_eq_sound phi a b : decide_eq phi a b = true -> cof_eq phi a b.
Proof.
  unfold decide_eq; intros H; apply andb_prop in H as [H1 H2].
  split; now apply decide_sound.
Qed.

Theorem decide_eq_complete phi a b : cof_eq phi a b -> decide_eq phi a b = true.
Proof.
  intros [H1 H2]; unfold decide_eq; now rewrite (decide_complete _ _ H1), (decide_complete _ _ H2).
Qed.

Theorem cof_eq_dec phi a b : {cof_eq phi a b} + {~ cof_eq phi a b}.
Proof.
  destruct (decide_eq phi a b) eqn:H; [left; now apply decide_eq_sound|].
  right; intros He; apply decide_eq_complete in He; congruence.
Defined. (* computes: a decider, run by reduction *)
