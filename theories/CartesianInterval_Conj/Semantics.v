(** The cube model of cofibrations with conjunction, and the soundness
    of entailment for it: a cofibration holds under a substitution of
    dimension terms when it becomes true by syntactic equality, with ∀
    read at a fresh variable and conjunction as both.

    Source: Written here, following C1a's [Semantics.v], whose reading
    follows Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.4 (pp. 437–439); conjunction is the intersection of
    sieves, the product of subobjects that the paper's [φ, α] already
    denotes (p. 437).

    System: CartesianInterval_Conj. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require Export Stability.
Import ListNotations.

(** * Satisfaction *)

Fixpoint sat (sigma : nat -> dim) (a : cof) : Prop :=
  match a with
  | ceq r s => dsubst sigma r = dsubst sigma s
  | cor a b => sat sigma a \/ sat sigma b
  | cand a b => sat sigma a /\ sat sigma b
  | call a => sat (dup sigma) a
  end.

(** Semantic entailment: every substitution that satisfies the context
    satisfies the cofibration. *)
Definition models (phi : list cof) (a : cof) : Prop :=
  forall sigma, (forall c, In c phi -> sat sigma c) -> sat sigma a.

Lemma sat_ext sigma tau a :
  (forall n, sigma n = tau n) -> sat sigma a <-> sat tau a.
Proof.
  revert sigma tau; induction a; intros sigma tau H; simpl.
  - now rewrite !(dsubst_ext sigma tau _ H).
  - now rewrite (IHa1 sigma tau H), (IHa2 sigma tau H).
  - now rewrite (IHa1 sigma tau H), (IHa2 sigma tau H).
  - exact (IHa _ _ (dup_ext sigma tau H)).
Qed.

Lemma sat_csubst sigma tau a :
  sat sigma (csubst tau a) <-> sat (fun n => dsubst sigma (tau n)) a.
Proof.
  revert sigma tau; induction a; intros sigma tau; simpl.
  - now rewrite !dsubst_comp.
  - now rewrite IHa1, IHa2.
  - now rewrite IHa1, IHa2.
  - rewrite IHa; apply sat_ext, dup_comp.
Qed.

(** Satisfaction is closed under further substitution: a sieve is
    closed under precomposition. *)
Lemma sat_mono sigma rho a :
  sat sigma a -> sat (fun n => dsubst rho (sigma n)) a.
Proof.
  revert sigma rho; induction a; intros sigma rho; simpl.
  - intros H; rewrite <- !dsubst_comp; now f_equal.
  - intros [H | H]; [left | right]; eauto.
  - intros [H1 H2]; split; eauto.
  - intros H; apply (sat_ext (fun n => dsubst (dup rho) (dup sigma n))).
    + intros [|n]; simpl; [reflexivity | apply dsubst_up_shift].
    + now apply IHa.
Qed.

Lemma sat_shift sigma a : sat sigma a -> sat (dup sigma) (cshift a).
Proof.
  intros H; apply sat_csubst; exact (sat_mono sigma dshift a H).
Qed.

Lemma sat_csubst1 sigma r a :
  sat sigma (csubst1 r a) <-> sat (dscons (dsubst sigma r) sigma) a.
Proof.
  unfold csubst1; rewrite sat_csubst; apply sat_ext.
  now intros [|n].
Qed.

(** * Soundness *)

Theorem entails_sound phi a : entails phi a -> models phi a.
Proof.
  induction 1; intros sigma Hphi; simpl in *.
  - now apply Hphi.
  - left; now apply IHentails.
  - right; now apply IHentails.
  - destruct (IHentails3 sigma Hphi) as [Ha | Hb].
    + apply IHentails1; intros d [<- | Hd]; auto.
    + apply IHentails2; intros d [<- | Hd]; auto.
  - split; auto.
  - destruct (IHentails1 sigma Hphi) as [Ha Hb].
    apply IHentails2; intros d [<- | [<- | Hd]]; auto.
  - apply IHentails; intros d Hd.
    apply in_map_iff in Hd as (c & <- & Hc).
    now apply sat_shift, Hphi.
  - apply sat_csubst1.
    apply (sat_ext (fun n => dsubst (dscons (dsubst sigma r) dvar)
                                    (dup sigma n))).
    + intros [|n]; simpl; [reflexivity|].
      rewrite dsubst_comp; apply dsubst_id.
    + apply sat_mono, IHentails, Hphi.
  - discriminate (IHentails sigma Hphi).
  - reflexivity.
  - apply sat_csubst1; rewrite <- (IHentails1 sigma Hphi).
    apply sat_csubst1, IHentails2, Hphi.
  - destruct (IHentails sigma Hphi) as [Heq | Ha]; [|exact Ha].
    simpl in Heq; rewrite dsubst_up_shift in Heq.
    destruct (dshift_dim_neq (dsubst sigma r)); auto.
Qed.

(** The false cofibration is not entailed by the empty context. *)
Corollary consistent : ~ entails [] cbot.
Proof.
  intros H; discriminate (entails_sound _ _ H dvar ltac:(easy)).
Qed.

(** Equal cofibrations hold under the same substitutions. *)
Corollary cof_eq_sat phi a b sigma :
  cof_eq phi a b -> (forall c, In c phi -> sat sigma c) -> sat sigma a <-> sat sigma b.
Proof.
  intros [Hab Hba] Hphi; split; intros H.
  - apply (entails_sound _ _ Hab); intros c [<- | Hc]; auto.
  - apply (entails_sound _ _ Hba); intros c [<- | Hc]; auto.
Qed.
