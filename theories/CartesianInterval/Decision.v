(** Decidability of entailment: a procedure that splits the context
    into conjunctions of equations, unifies each, and checks the goal's
    normal form under the unifier, proved sound and complete for the
    rules. Entailment so coincides with entailment in the cube model,
    and without hypotheses it has the disjunction property, which
    with consistency makes no hypotheses prime.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.4 (p. 439), for the rules decided, and their
    remark (§1.3, p. 433) that a constructive model needs cofibrations to be
    decidable. The procedure is written here.

    System: CartesianInterval. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Export Unify.
From Loquat.CartesianInterval Require Import NormalEquiv.
Import ListNotations.

(** * The procedure *)

(** The ways of choosing one equation from each disjunction. *)
Fixpoint choices (Ds : list (list eqn)) : list (list eqn) :=
  match Ds with
  | [] => [[]]
  | D :: Ds => flat_map (fun e => map (cons e) (choices Ds)) D
  end.

(** A property decided on each element of a list is decided on all. *)
Definition Forall_in_dec {X} (P : X -> Prop) (l : list X) :
  (forall x, In x l -> {P x} + {~ P x}) -> {Forall P l} + {~ Forall P l}.
Proof.
  induction l as [| x l IH]; intros d; [left; constructor |].
  destruct (d x (or_introl eq_refl)) as [Hx | Hx]; [| right; intros H; inversion H; contradiction].
  destruct (IH (fun y Hy => d y (or_intror Hy))) as [Hl | Hl]; [left; now constructor |].
  right; intros H; inversion H; contradiction.
Defined. (* computes: a decider, run by reduction *)

(** The two sides of a conjunction of booleans, by projections, so
    that the decider reduces without matching on proofs. *)
Lemma andb_l {a b : bool} : a && b = true -> a = true.
Proof. intros H; exact (proj1 (andb_prop _ _ H)). Qed.

Lemma andb_r {a b : bool} : a && b = true -> b = true.
Proof. intros H; exact (proj2 (andb_prop _ _ H)). Qed.

(** One conjunction entails [a] when it is inconsistent, or when its
    unifier makes an equation of [a]'s normal form trivial. *)
Definition branch_ok (a : cof) (C : list eqn) : bool :=
  match solve dvar C with
  | None => true
  | Some theta =>
      existsb (fun e => dim_eqb (dsubst theta (fst e)) (dsubst theta (snd e)))
        (nf a)
  end.

Definition decide (phi : list cof) (a : cof) : bool :=
  forallb (branch_ok a) (choices (map nf phi)).

Example decide_left_in_left_or_top :
  decide [ceq (dvar 1) d0] (cor (ceq (dvar 1) d0) (ceq (dvar 0) d1)) = true.
Proof. reflexivity. Qed.

Example decide_boundary_not_line :
  decide [] (cor (ceq (dvar 0) d0) (ceq (dvar 0) d1)) = false.
Proof. reflexivity. Qed.

Example decide_all_boundary_absurd :
  decide [call (cor (ceq (dvar 0) d0) (ceq (dvar 0) d1))] cbot = true.
Proof. reflexivity. Qed.

(** * Soundness *)

Lemma choices_cons D Ds e C :
  In e D -> In C (choices Ds) -> In (e :: C) (choices (D :: Ds)).
Proof. intros He HC; simpl; apply in_flat_map; exists e; auto using in_map. Qed.

Lemma entails_split a Ds :
  forall Gamma, (forall D, In D Ds -> entails Gamma (disj D)) ->
  (forall C, In C (choices Ds) -> entails (map eqc C ++ Gamma) a) ->
  entails Gamma a.
Proof.
  induction Ds as [|D Ds IH]; intros Gamma HD HC.
  - exact (HC [] (or_introl eq_refl)).
  - apply (disj_elim _ D); [apply HD; now left|].
    intros e He; apply IH.
    + intros D' HD'; apply (entails_weaken Gamma); [apply HD; now right|].
      intros c Hc; now right.
    + intros C HC'; apply (entails_weaken _ _ (HC _ (choices_cons _ _ _ _ He HC'))).
      intros c Hc; simpl in Hc; destruct Hc as [<- | Hc].
      * apply in_app_iff; right; now left.
      * apply in_app_iff in Hc as [Hc | Hc]; apply in_app_iff; [now left|].
        right; now right.
Qed.

Lemma branch_ok_entails a C Gamma :
  branch_ok a C = true -> entails (map eqc C ++ Gamma) a.
Proof.
  set (G := map eqc C ++ Gamma).
  assert (HC : forall e, In e C -> entails G (eqc e)).
  { intros e He; apply E_hyp, in_app_iff; left; now apply in_map. }
  pose proof (solve_entails G C dvar HC ltac:(intros k; apply E_refl)) as Hs.
  unfold branch_ok; destruct (solve dvar C) as [theta|].
  - intros Hex; apply existsb_exists in Hex as ([r s] & Hin & Heq).
    apply dim_eqb_spec in Heq; simpl in Heq.
    apply (proj2 (nf_equiv a G)), (in_disj _ (r, s) _ Hin).
    apply (dim_conv_trans _ _ (dsubst theta r)); [now apply entails_unifier_dim|].
    rewrite Heq; apply dim_conv_sym; now apply entails_unifier_dim.
  - intros _; now apply E_absurd.
Qed.

(** The normal form of each cofibration of [φ] holds under [φ]. *)
Lemma entails_nf_all phi : forall D, In D (map nf phi) -> entails phi (disj D).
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

(** A choice takes an equation from each disjunction. *)
Lemma choices_pick Ds C D :
  In C (choices Ds) -> In D Ds -> exists e, In e C /\ In e D.
Proof.
  revert C; induction Ds as [|D' Ds IH]; intros C HC HD; [destruct HD|].
  simpl in HC; apply in_flat_map in HC as (e & He & HC).
  apply in_map_iff in HC as (C' & <- & HC').
  destruct HD as [<- | HD].
  - exists e; split; [now left | exact He].
  - destruct (IH C' HC' HD) as (e' & ? & ?); exists e'; split; [now right | auto].
Qed.

Theorem models_decide phi a : models phi a -> decide phi a = true.
Proof.
  intros Hm; unfold decide; apply forallb_forall; intros C HC.
  unfold branch_ok; destruct (solve dvar C) as [theta|] eqn:Hs; [|reflexivity].
  destruct (solve_unifies C dvar theta ltac:(easy) Hs) as (_ & Hu & _).
  assert (Ha : sat theta a).
  { apply Hm; intros c Hc; apply sat_nf.
    destruct (choices_pick _ _ (nf c) HC (in_map nf _ _ Hc)) as (e & HeC & Hec).
    exists e; split; [exact Hec | exact (Hu e HeC)]. }
  apply sat_nf in Ha as (e & He & Hsat).
  apply existsb_exists; exists e; split; [exact He|].
  now apply dim_eqb_spec.
Qed.

Theorem decide_complete phi a : entails phi a -> decide phi a = true.
Proof. intros H; apply models_decide, entails_sound, H. Qed.

Lemma decide_false phi a : decide phi a = false -> ~ entails phi a.
Proof. intros Ha H; rewrite (decide_complete _ _ H) in Ha; discriminate. Qed.

Lemma decide_not_entails phi a : ~ entails phi a -> decide phi a = false.
Proof. intros Na; apply not_true_is_false; intros H; exact (Na (decide_sound _ _ H)). Qed.

(** The rules are complete for the cube model. *)
Theorem entails_complete phi a : models phi a -> entails phi a.
Proof. intros H; apply decide_sound, models_decide, H. Qed.

(** Without hypotheses, entailment has the disjunction property: the
    identity substitution is the generic point of the cube model. *)
Corollary entails_nil_or a b :
  entails [] (cor a b) -> entails [] a \/ entails [] b.
Proof.
  intros H; destruct (entails_sound _ _ H dvar ltac:(intros c [])) as [Hs | Hs];
    [left | right]; apply entails_complete; intros sigma _;
    exact (proj1 (sat_ext _ sigma _ (fun n => eq_refl)) (sat_mono _ sigma _ Hs)).
Qed.

(** Consistent cofibrations that entail a side of each disjunction
    they entail; no hypotheses are such. *)
Definition cof_prime (psi : list cof) : Prop :=
  ~ entails psi cbot /\
  forall a b, entails psi (cor a b) -> entails psi a \/ entails psi b.

Lemma cof_prime_nil : cof_prime [].
Proof. split; [exact consistent | exact entails_nil_or]. Qed.

(** Without hypotheses, an entailed equation of dimensions is an
    identity. *)
Corollary entails_nil_eq r s : entails [] (ceq r s) -> r = s.
Proof.
  intros H; pose proof (entails_sound _ _ H dvar ltac:(intros c [])) as Hs.
  simpl in Hs; now rewrite !dsubst_id in Hs.
Qed.

Theorem entails_dec phi a : {entails phi a} + {~ entails phi a}.
Proof.
  destruct (decide phi a) eqn:H; [left; now apply decide_sound|].
  right; intros He; apply decide_complete in He; congruence.
Defined. (* computes: a decider, run by reduction *)
