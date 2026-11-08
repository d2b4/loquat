(** Laws of entailed unifiers: a substitution of dimensions each of
    whose variables a list of cofibrations entails equal to its image
    (Unify.v's [entails_unifier]) fixes every valuation that satisfies
    the list, makes each cofibration equivalent to its image, so that
    the list entails a cofibration when it entails its image and the
    image of an entailment lifts to one under the list, survives
    extension and a binder of a dimension; one that sends a variable to
    a term the list entails equal to it, and fixes the others, is one;
    a consistent equation has one that makes it hold, and so does a
    face of the normal forms of a list for that list, and the unifier
    of a face of a cofibration (Faces.v) for that face weakened by a
    direction; a stage that makes a list hold factors through the
    unifier of one of its faces; and the empty list is below every list. Inserting a
    variable at index 1 and then giving it a value is swapping and then
    pinning it. Instances.v's satisfaction of a list at
    an instance is that of each of its cofibrations in the cube model
    (Semantics.v).
    Judgments under cofibrations are recovered from their instance at
    such a unifier in C1b and C1c (their DimConv.v and CtxConv.v).

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.3 (dimension substitution, p. 436) and §2.5
    (equality reflection, pp. 440–441), and Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, Remark 4.18 (p. 23).
    Moved from C1b's DimConv.v, CtxConv.v, KanTyping.v,
    NormalSystems.v, Restriction.v, NormalTrees.v and GluingComBool.v
    (CartesianPaths), and from C1c's NormalTrees.v and ComFaces.v
    (CartesianPiSigma), so that C1c states
    them once with C1b, and [sat_face] from C4's CheckerShift.v
    (CartesianUniverses), as a fact of C1a's cofibrations alone. Entailment of a cofibration and of its image is transported
    through the completeness of entailment for the cube model
    (Decision.v).

    System: CartesianInterval. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability Decision NormalEquiv Faces.
From Loquat.CartesianInterval Require Instances.
Import ListNotations.

(** * Entailed unifiers *)

(** A substitution satisfying [entails_unifier φ σ] fixes, up to [φ],
    every valuation that satisfies [φ]. *)
Lemma unifier_sat phi sigma tau :
  entails_unifier phi sigma -> (forall c, In c phi -> sat tau c) ->
  forall n, dsubst tau (sigma n) = tau n.
Proof.
  intros H Htau n; symmetry; exact (entails_sound _ _ (H n) tau Htau).
Qed.

Lemma entails_csubst_conv phi sigma a :
  entails_unifier phi sigma ->
  entails (a :: phi) (csubst sigma a) /\ entails (csubst sigma a :: phi) a.
Proof.
  intros H; split; apply entails_complete; intros tau Htau.
  - rewrite sat_csubst; apply (sat_ext tau).
    + intros n; symmetry; apply (unifier_sat phi); auto using in_cons.
    + apply Htau; now left.
  - specialize (Htau (csubst sigma a) (or_introl eq_refl)) as Ha.
    rewrite sat_csubst in Ha; apply (sat_ext _ tau) in Ha; [exact Ha |].
    intros n; apply (unifier_sat phi); auto using in_cons.
Qed.

Lemma unifier_cons phi sigma a :
  entails_unifier phi sigma -> entails_unifier (a :: phi) sigma.
Proof.
  intros H n; apply (entails_weaken _ _ (H n)); auto using incl_tl, incl_refl.
Qed.

(** Hypotheses that entail a unifier's equations entail a cofibration
    when they entail its image, and the image of an entailment. *)
Lemma entails_csubst_back phi sigma a :
  entails_unifier phi sigma -> entails phi (csubst sigma a) -> entails phi a.
Proof. intros H Ha; exact (entails_cut _ _ _ Ha (proj2 (entails_csubst_conv _ _ a H))). Qed.

Lemma entails_csubst_hyp phi sigma a b :
  entails_unifier phi sigma -> entails [csubst sigma a] (csubst sigma b) -> entails (a :: phi) b.
Proof.
  intros H Hab; apply (entails_csubst_back _ sigma); [exact (unifier_cons _ _ a H) |].
  apply (entails_cut _ _ _ (proj1 (entails_csubst_conv _ _ a H))).
  apply (entails_weaken _ _ Hab); intros x [<- | []]; now left.
Qed.

Lemma unifier_shift phi sigma :
  entails_unifier phi sigma -> entails_unifier (cshift_ctx phi) (dup sigma).
Proof.
  intros H [| n]; [apply Entailment.E_refl |].
  exact (entails_subst _ _ (H n) dshift).
Qed.

Lemma cof_le_nil psi : cof_le psi [].
Proof. intros c []. Qed.

(** A cofibration the hypotheses do not entail is not entailed at a
    unifier of them. *)
Lemma unifier_not_entails phi theta a :
  entails_unifier phi theta -> ~ entails phi a -> ~ entails [] (csubst theta a).
Proof. intros H Na Ha; exact (Na (entails_csubst_back _ _ _ H (entails_le _ _ _ Ha (cof_le_nil phi)))). Qed.

(** * Instances in the cube model *)

(** The two satisfactions of C1a agree: a list holds without
    hypotheses at an instance exactly when each of its cofibrations
    holds there in the cube model. *)
Lemma instances_sat_iff rho phi :
  Instances.sat rho phi <-> (forall c, In c phi -> sat rho c).
Proof.
  split; intros H c Hc.
  - pose proof (entails_sound _ _ (H c Hc) dvar (fun _ (Hn : In _ []) => match Hn with end)) as Hs.
    apply sat_csubst in Hs; apply (sat_ext _ rho) in Hs; [exact Hs |].
    intros n; apply dsubst_id.
  - apply entails_complete; intros sigma _; apply sat_csubst, sat_mono, H, Hc.
Qed.

(** * Unifiers that pin one variable *)

(** Give index 1 the value [c], and fix the others. *)
Definition dpin1 (c : dim) (n : nat) : dim :=
  match n with 1 => c | n => dvar n end.

Lemma unifier_pin1 psi c :
  entails psi (ceq (dvar 1) c) -> entails_unifier psi (dpin1 c).
Proof.
  intros H [|[|k]]; simpl; [apply Entailment.E_refl | exact H | apply Entailment.E_refl].
Qed.

(** Under [z] and [x], inserting [x] under the binder of [z] and then
    giving it the value [c] is swapping [z] and [x] and then pinning
    [x] to [c]; at [c = x], the pin is the identity. The Kan equation
    of path types uses these at its endpoints (LibCubical.KanTyping). *)
Lemma dins1_dswap n : dsubst (dscons (dvar 1) dvar) (dup dins1 n) = dswap n.
Proof. now destruct n as [|[|k]]. Qed.

Lemma dins1_dpin1 c n :
  dsubst (dscons c dvar) (dup dins1 n) = dsubst (dpin1 c) (dswap n).
Proof. now destruct n as [|[|k]]. Qed.

Lemma unifier_pin0 psi c :
  entails psi (ceq (dvar 0) c) -> entails_unifier psi (dscons c dshift).
Proof. intros H [|k]; simpl; [exact H | apply Entailment.E_refl]. Qed.

(** * Faces and their unifiers *)

(** The hypotheses of a face are below it. *)
Lemma cof_le_app phi C : cof_le (map eqc C ++ phi) phi.
Proof. apply cof_le_incl; intros c Hc; apply in_app_iff; now right. Qed.


(** The unifier of a choice for [φ] makes [φ] hold. *)
Lemma unifier_holds phi C theta :
  In C (choices (map nf phi)) -> unifies theta C ->
  forall c, In c phi -> entails [] (csubst theta c).
Proof.
  intros HC Hth c Hc.
  destruct (choices_pick _ _ _ HC (in_map _ _ _ Hc)) as (e & HeC & He).
  assert (Hce : entails [eqc e] c).
  { apply (proj2 (nf_equiv c [eqc e])), (in_disj _ e); [exact He | apply E_hyp; now left]. }
  apply (entails_cut_all _ _ (entails_subst _ _ Hce theta)).
  intros c' [<- | []]; unfold eqc; simpl; rewrite (Hth e HeC); apply Entailment.E_refl.
Qed.

(** * The unifier of an equation *)

(** The most general unifier of a consistent equation makes it hold,
    and is entailed by it. *)
Lemma eqn_unifier e :
  ~ eqn_absurd e ->
  exists theta, entails_unifier [eqc e] theta /\ entails [] (csubst theta (eqc e)).
Proof.
  intros He.
  assert (Hin : forall e', In e' [e] -> entails [eqc e] (eqc e'))
    by (intros e' [<- | []]; apply E_hyp; now left).
  pose proof (solve_entails [eqc e] [e] dvar Hin ltac:(intros k; apply Entailment.E_refl))
    as Hs.
  destruct (solve dvar [e]) as [theta |] eqn:Hsolve; [| contradiction].
  destruct (solve_unifies [e] dvar theta ltac:(intros k; reflexivity) Hsolve)
    as (_ & Hun & _).
  exists theta; split; [exact Hs |].
  unfold eqc; simpl; rewrite (Hun e (or_introl eq_refl)); apply Entailment.E_refl.
Qed.

(** * Faces *)

(** On a face of the hypotheses, the unifier that [solve] (Unify.v)
    computes makes the hypotheses hold and is most general, and where
    it computes none the face is inconsistent. *)
Lemma face_solve phi C :
  In C (choices (map nf phi)) ->
  match solve dvar C with
  | Some theta => Instances.sat theta phi /\ entails_unifier (map eqc C ++ phi) theta
  | None => entails (map eqc C ++ phi) cbot
  end.
Proof.
  intros HC; set (psi := map eqc C ++ phi).
  assert (HtC : forall e, In e C -> entails psi (eqc e))
    by (intros e He; apply E_hyp, in_app_iff; left; now apply in_map).
  pose proof (solve_entails psi C dvar HtC ltac:(intros k; apply Entailment.E_refl))
    as Hs.
  destruct (solve dvar C) as [theta |] eqn:Hsolve; [| exact Hs].
  destruct (solve_unifies C dvar theta ltac:(intros k; reflexivity) Hsolve)
    as (_ & Hun & _).
  split; [exact (unifier_holds phi C theta HC Hun) | exact Hs].
Qed.

(** A stage that makes [φ] hold factors through the unifier of a solved
    face of [φ]. *)
Lemma sat_face phi sigma : Instances.sat sigma phi ->
  exists F theta, In F (choices (map nf phi)) /\ solve dvar F = Some theta /\
    forall k, dsubst sigma (theta k) = sigma k.
Proof.
  intros Hs; pose proof (proj1 (instances_sat_iff _ _) Hs) as Hm.
  assert (HF : exists F, In F (choices (map nf phi)) /\ forall e, In e F -> sat sigma (eqc e)).
  { clear Hs; induction phi as [| c phi IH]; [exists []; split; [left; reflexivity | intros _ []] |].
    destruct (proj1 (sat_nf sigma c) (Hm c (or_introl eq_refl))) as (e & He & Hse).
    destruct IH as (F & HF & HFs); [intros c' Hc'; apply Hm; right; exact Hc' |].
    exists (e :: F); split; [exact (choices_cons _ _ _ _ He HF) | intros e' [<- | He']; auto]. }
  destruct HF as (F & HF & HFs); pose proof (face_solve phi F HF) as Hf.
  assert (Hall : forall c, In c (map eqc F ++ phi) -> sat sigma c).
  { intros c Hc; apply in_app_iff in Hc as [Hc | Hc]; [| exact (Hm c Hc)].
    apply in_map_iff in Hc as (e & <- & He); exact (HFs e He). }
  destruct (solve dvar F) as [theta |] eqn:E.
  - exists F, theta; split; [exact HF | split; [exact E | exact (unifier_sat _ _ _ (proj2 Hf) Hall)]].
  - exfalso; exact (sat_cbot_any sigma (entails_sound _ _ Hf sigma Hall)).
Qed.

(** On a face of the hypotheses, a most general unifier that makes the
    hypotheses hold, or inconsistency. *)
Lemma face_unifier phi C :
  In C (choices (map nf phi)) ->
  entails (map eqc C ++ phi) cbot \/
  exists theta, Instances.sat theta phi /\ entails_unifier (map eqc C ++ phi) theta.
Proof.
  intros HC; pose proof (face_solve phi C HC) as H.
  destruct (solve dvar C) as [theta |]; [right; now exists theta | now left].
Qed.

(** Under a face of [α], weakened by the direction of composition, the
    face's unifier, which leaves the direction alone, is entailed. *)
Lemma face_unifier_shift a e :
  In e (faces a) -> entails_unifier [cshift (eqc e)] (dup (face_mgu e)).
Proof.
  intros He k; apply entails_complete; intros sigma Hs.
  specialize (Hs _ (or_introl eq_refl)); apply sat_csubst in Hs.
  destruct k as [|k]; cbn; [reflexivity |].
  rewrite dsubst_comp; exact (eq_sym (face_mgu_factor e _ (faces_proper _ _ He) Hs k)).
Qed.
