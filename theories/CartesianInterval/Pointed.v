(** Prime faces of cofibration hypotheses, and a boolean test of
    hypotheses equivalent to one. A list of cofibrations is prime when
    it is consistent and entails a side of each disjunction it entails
    (Decision.v's [cof_prime]); each consistent face of the hypotheses,
    the equations of one choice from each of their normal forms, is
    prime, since its unifier reduces its entailments to those of no
    hypotheses. Hypotheses that entail the equations of one consistent
    face are prime, which [pointed] decides. The type checkers of C2,
    C2-Plain and C3 decide [glue] and [unglue] under such hypotheses.

    Source: Written here, after Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Remark 4.18 (p. 23), whose faces and
    unifiers Unifiers.v builds; moved from C2's and C3's Primes.v,
    which stated it identically.
    The remark ranges over the irreducible faces α ≤ φ and their
    substitutions ᾱ, from the observation before it; prime lists, and
    the test of hypotheses that entail one face, are written here,
    the paper naming neither.

    System: CartesianInterval. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Unify Unifiers Decision Stability Instances.
Import ListNotations.

(** * Prime faces *)

(** On a face that its unifier solves, the hypotheses entail what the
    unifier makes hold without hypotheses, and so are prime. *)
Lemma face_entails phi C theta :
  In C (choices (map nf phi)) -> solve dvar C = Some theta ->
  forall c, entails (map eqc C ++ phi) c <-> entails [] (csubst theta c).
Proof.
  intros HC Hs; pose proof (face_solve phi C HC) as Hf; rewrite Hs in Hf.
  destruct Hf as [Hsat Hun].
  destruct (solve_unifies C dvar theta ltac:(intros k; reflexivity) Hs) as (_ & Hth & _).
  intros c; split; intros H.
  - apply (entails_cut_all _ _ (entails_subst _ _ H theta)).
    intros c' Hc'; apply in_map_iff in Hc' as (c'' & <- & Hc'').
    apply in_app_iff in Hc'' as [He | Hp]; [| exact (Hsat _ Hp)].
    apply in_map_iff in He as (e & <- & He); unfold eqc; cbn.
    rewrite (Hth e He); apply Entailment.E_refl.
  - apply (entails_cut _ (csubst theta c)).
    + apply (entails_weaken _ _ H); intros x [].
    + exact (proj2 (entails_csubst_conv _ _ c Hun)).
Qed.

Lemma face_prime phi C theta :
  In C (choices (map nf phi)) -> solve dvar C = Some theta -> cof_prime (map eqc C ++ phi).
Proof.
  intros HC Hs; pose proof (face_entails phi C theta HC Hs) as E; split.
  - intros H; apply E in H; exact (consistent H).
  - intros a b H; apply E in H; destruct (entails_nil_or _ _ H) as [Ha | Hb].
    + left; now apply E.
    + right; now apply E.
Qed.

(** * Pointed hypotheses *)

(** Hypotheses that entail the equations of a face its unifier solves;
    they are equivalent to the face, so prime. *)
Definition pointed (phi : list cof) : bool :=
  existsb (fun C => match solve dvar C with
                    | Some _ => forallb (fun e => decide phi (eqc e)) C
                    | None => false
                    end) (choices (map nf phi)).

Theorem pointed_prime phi : pointed phi = true -> cof_prime phi.
Proof.
  intros H; apply existsb_exists in H as (C & HC & H).
  destruct (solve dvar C) as [theta |] eqn:Hs; [| discriminate].
  rewrite forallb_forall in H.
  assert (Hle : cof_le phi (map eqc C ++ phi)).
  { intros c Hc; apply in_app_iff in Hc as [Hc | Hc]; [| now apply E_hyp].
    apply in_map_iff in Hc as (e & <- & He); exact (decide_sound _ _ (H e He)). }
  destruct (face_prime phi C theta HC Hs) as [Hc Hp]; split.
  - intros Hbot; exact (Hc (entails_le _ _ _ Hbot (cof_le_app phi C))).
  - intros a b Hab; destruct (Hp a b (entails_le _ _ _ Hab (cof_le_app phi C))) as [Ha | Hb].
    + left; exact (entails_le _ _ _ Ha Hle).
    + right; exact (entails_le _ _ _ Hb Hle).
Qed.
