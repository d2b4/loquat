(** Judgments of C3 glued from the prime faces of their hypotheses. A
    list of cofibrations is prime when it is consistent and entails a
    side of each disjunction it entails (CartesianInterval's
    [cof_prime]); each consistent face of the hypotheses, the
    equations of one choice from each of their normal forms, is prime,
    since its unifier reduces its entailments to those of no
    hypotheses. So a judgment closed under case splits on a
    disjunction holds under any hypotheses once it holds under each
    prime list below them, as equality of types does. Hypotheses that entail
    the equations of one consistent face are prime, which a boolean
    test decides. Part (d8a) of C3's Dec (docs/plans/c3-dec.md): the
    checker reads the heads of types under any hypotheses
    (HypInversion.v), where Glue types make the head of a type depend
    on the face.

    Source: Written here, following C2's Primes.v (CartesianGlue),
    unchanged but for its imports; after Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, Remark 4.18 (p. 23),
    whose faces and unifiers Restriction.v builds.

    System: CartesianCircle. Layer: syntactic metatheory.
    Dependencies: CartesianCircle.Restriction, CartesianCircle.CofStability,
    CartesianInterval.Unify, CartesianInterval.Unifiers, CartesianInterval.Decision,
    CartesianInterval.Stability, CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Unify Unifiers Decision Stability Instances.
From Loquat.CartesianCircle Require Import Restriction CofStability.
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

(** * Gluing *)

(** A judgment of the hypotheses below [φ0], closed under weakening,
    case splits and absurd hypotheses, holds under [φ0] once it holds
    under every prime list below it. *)
Section Cover.

Variable phi0 : list cof.
Variable J : list cof -> Prop.
Hypothesis J_le : forall phi psi, cof_le psi phi -> J phi -> J psi.
Hypothesis J_split : forall phi a b,
  cof_le phi phi0 -> entails phi (cor a b) -> J (a :: phi) -> J (b :: phi) -> J phi.
Hypothesis J_bot : forall phi, entails phi cbot -> J phi.

Lemma cover_disj es :
  forall phi, cof_le phi phi0 -> entails phi (disj es) ->
  (forall e, In e es -> J (eqc e :: phi)) -> J phi.
Proof.
  induction es as [| e es IH]; intros phi Hle Hes He; cbn in Hes; [now apply J_bot |].
  apply (J_split _ _ _ Hle Hes); [now apply He, in_eq |].
  apply IH; [exact (fun c Hc => entails_le _ _ _ (Hle c Hc) (cof_le_tl _ _)) |
    apply E_hyp, in_eq |].
  intros e' He'; refine (J_le _ _ (cof_le_incl _ _ _) (He e' (in_cons _ _ _ He'))).
  intros c [<- | Hc]; [now left | right; now right].
Qed.

Lemma cover_choices Ds :
  forall phi, cof_le phi phi0 -> (forall D, In D Ds -> entails phi (disj D)) ->
  (forall C, In C (choices Ds) -> J (map eqc C ++ phi)) -> J phi.
Proof.
  induction Ds as [| D Ds IH]; intros phi Hle HD HC.
  - exact (HC [] (or_introl eq_refl)).
  - apply (cover_disj D _ Hle); [apply HD, in_eq |].
    intros e He; apply IH; [exact (fun c Hc => entails_le _ _ _ (Hle c Hc) (cof_le_tl _ _)) | |].
    + intros D' HD'; apply (entails_weaken phi); [apply HD; now right |].
      apply incl_tl, incl_refl.
    + intros C HC'; refine (J_le _ _ (cof_le_incl _ _ _) (HC _ (choices_cons _ _ _ _ He HC'))).
      intros c Hc; simpl in Hc; destruct Hc as [<- | Hc].
      * apply in_app_iff; right; now left.
      * apply in_app_iff in Hc as [Hc | Hc]; apply in_app_iff; [now left |].
        right; now right.
Qed.

Theorem cover_primes :
  (forall psi, cof_prime psi -> cof_le psi phi0 -> J psi) -> J phi0.
Proof.
  intros H; apply (cover_choices (map nf phi0) _ (cof_le_refl _) (entails_nf_all phi0)).
  intros C HC; destruct (solve dvar C) as [theta |] eqn:Hs.
  - exact (H _ (face_prime _ _ _ HC Hs) (cof_le_app phi0 C)).
  - apply J_bot; pose proof (face_solve phi0 C HC) as Hf; now rewrite Hs in Hf.
Qed.

End Cover.

(** A cofibration that the hypotheses do not entail fails on a prime
    list below them. *)
Theorem prime_not phi c :
  ~ entails phi c -> exists psi, cof_prime psi /\ cof_le psi phi /\ ~ entails psi c.
Proof.
  intros N.
  destruct (Forall_Exists_dec (fun psi => entails psi c)
    (fun psi => entails_dec psi c) (map (fun C => map eqc C ++ phi) (choices (map nf phi))))
    as [HF | HE].
  - exfalso; apply N; rewrite Forall_forall in HF.
    apply (cover_choices phi (fun psi => entails psi c)
      (fun _ _ Hle H => entails_le _ _ _ H Hle)
      (fun _ a b _ Hab Ha Hb => E_or_elim _ a b c Ha Hb Hab)
      (fun _ H => Entailment.E_absurd _ _ H) (map nf phi) phi (cof_le_refl _)
      (entails_nf_all phi)).
    intros C HC; apply HF, in_map_iff; now exists C.
  - apply Exists_exists in HE as (psi & Hpsi & Hn); apply in_map_iff in Hpsi as (C & <- & HC).
    destruct (solve dvar C) as [theta |] eqn:Hs.
    + exists (map eqc C ++ phi); split; [exact (face_prime _ _ _ HC Hs) |].
      split; [exact (cof_le_app phi C) | exact Hn].
    + exfalso; apply Hn; pose proof (face_solve phi C HC) as Hf; rewrite Hs in Hf.
      exact (Entailment.E_absurd _ _ Hf).
Qed.

(** * Judgments glued *)

Lemma cof_le_bot psi phi : entails psi cbot -> cof_le psi phi.
Proof. intros H c _; exact (Entailment.E_absurd _ _ H). Qed.

Theorem ty_eq_primes phi Gamma A B :
  wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  (forall psi, cof_prime psi -> cof_le psi phi -> ty_eq psi Gamma A B) ->
  ty_eq phi Gamma A B.
Proof.
  intros HA HB; apply (cover_primes phi (fun psi => ty_eq psi Gamma A B)).
  - intros psi chi Hle H; exact (ty_eq_cof_le _ _ _ _ _ H Hle).
  - intros psi a b Hle Hab Ha Hb.
    exact (TE_split _ _ _ _ _ _ Hab (proj1 (proj2 judg_cof_le) _ _ _ HA _ Hle)
      (proj1 (proj2 judg_cof_le) _ _ _ HB _ Hle) Ha Hb).
  - intros psi Hbot; pose proof (cof_le_bot psi phi Hbot) as Hle.
    exact (TE_absurd _ _ _ _ Hbot (proj1 (proj2 judg_cof_le) _ _ _ HA _ Hle)
      (proj1 (proj2 judg_cof_le) _ _ _ HB _ Hle)).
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
