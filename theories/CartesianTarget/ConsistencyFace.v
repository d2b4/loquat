(** A stuck composition's tube at a consistent clause against its base,
    for C5's consistency (part (w1) of docs/plans/c5-cons.md). The
    clauses of a shifted cofibration do not name the direction, so
    their unifiers fix it and send no other name to it
    ([face_mgu_shift]); the tube at such a clause's unifier, with the
    direction then sent to the start, is the tube at the start under
    the clause's stage, which satisfies the composition's cofibration.
    So in the empty context, the canonical normal form of the tube's
    entry at a consistent clause and the canonical normal form of the
    base have one head ([com_face_head]), by the typing of the
    composition and ConsistencyCanon.v's [canon_head_eq].

    Source: Written here, following C1a-Conj's Normal.v and Unify.v,
    whose normal forms and unifiers it bounds, and C5's typing of a
    composition ([kan_ok]).

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Import SyntaxLaws TypingInversion GluingEnvModel NbeStageCases
  ConsistencyWritten ConsistencyCanon.
Import ListNotations.

(** * Clauses of a shifted cofibration *)

(** No equation of a clause of a cofibration substituted by [σ] names
    [m] when [σ] sends no name to [m]. *)
Lemma nf_avoid a : forall sigma m, (forall k, sigma k <> dvar m) ->
  forall C, In C (CartesianInterval_Conj.Normal.nf (csubst sigma a)) ->
  forall e, In e C -> Datatypes.fst e <> dvar m /\ Datatypes.snd e <> dvar m.
Proof.
  induction a as [r s | a IHa b IHb | a IHa b IHb | a IHa]; intros sigma m Hs C HC e He; cbn in HC.
  - destruct HC as [<- | []]; destruct He as [<- | []]; cbn.
    split; [destruct r | destruct s]; cbn; try discriminate; apply Hs.
  - apply in_app_or in HC as [HC | HC]; [exact (IHa _ _ Hs _ HC _ He) | exact (IHb _ _ Hs _ HC _ He)].
  - apply in_flat_map in HC as (C1 & H1 & H2); apply in_map_iff in H2 as (C2 & <- & H2).
    apply in_app_or in He as [He | He]; [exact (IHa _ _ Hs _ H1 _ He) | exact (IHb _ _ Hs _ H2 _ He)].
  - apply in_map_iff in HC as (C' & <- & HC'); apply filter_In in HC' as [HC' Hk].
    unfold CartesianInterval_Conj.Normal.down0 in He.
    apply in_map_iff in He as (e' & <- & He'); apply filter_In in He' as [He' Hr].
    assert (Hd : forall k, dup sigma k <> dvar (S m)).
    { intros [| k]; cbn; [discriminate |].
      destruct (sigma k) as [| | j] eqn:E; cbn; try discriminate.
      intros [=]; subst; exact (Hs k E). }
    destruct (IHa _ _ Hd _ HC' _ He') as [H1 H2].
    unfold CartesianInterval_Conj.Normal.keep0 in Hk; rewrite forallb_forall in Hk.
    specialize (Hk _ He'); destruct e' as [r s]; cbn in *.
    split; [destruct r as [| | [| j]] | destruct s as [| | [| j]]]; cbn in *; try discriminate;
      try (destruct s as [| | [|]]; discriminate); try (destruct r as [| | [|]]; discriminate);
      intros [=]; subst; congruence.
Qed.

(** A dimension other than [0] stays so under a substitution that sends
    no name but [0] to [0]. *)
Lemma dsubst_avoid0 theta r : (forall k, k <> 0 -> theta k <> dvar 0) -> theta 0 = dvar 0 ->
  r <> dvar 0 -> dsubst theta r <> dvar 0.
Proof.
  intros Hk H0 Hr; destruct r as [| | [| k]]; cbn; try discriminate; [contradiction |].
  apply Hk; discriminate.
Qed.

Lemma solve_avoid0 C : forall theta theta',
  (forall e, In e C -> Datatypes.fst e <> dvar 0 /\ Datatypes.snd e <> dvar 0) ->
  theta 0 = dvar 0 -> (forall k, k <> 0 -> theta k <> dvar 0) -> solve theta C = Some theta' ->
  theta' 0 = dvar 0 /\ (forall k, k <> 0 -> theta' k <> dvar 0).
Proof.
  induction C as [| [r s] C IH]; intros theta theta' He H0 Hk Hs; cbn in Hs.
  - injection Hs as <-; split; assumption.
  - destruct (He (r, s) (or_introl eq_refl)) as [Hr Hs'].
    pose proof (dsubst_avoid0 _ _ Hk H0 Hr) as Hr'; pose proof (dsubst_avoid0 _ _ Hk H0 Hs') as Hs''.
    assert (He' : forall e, In e C -> Datatypes.fst e <> dvar 0 /\ Datatypes.snd e <> dvar 0) by (intros e' h; apply He; right; exact h).
    assert (Ha : forall n t, n <> 0 -> t <> dvar 0 ->
      assign theta n t 0 = dvar 0 /\ (forall k, k <> 0 -> assign theta n t k <> dvar 0)).
    { intros n t Hn Ht; unfold assign; split.
      - rewrite H0; cbn; unfold dassign; destruct (Nat.eqb_spec 0 n); [congruence | reflexivity].
      - intros k hk; pose proof (Hk k hk) as h; destruct (theta k) as [| | j]; cbn; try discriminate.
        unfold dassign; destruct (Nat.eqb_spec j n); [exact Ht | congruence]. }
    destruct (dim_eqb (dsubst theta r) (dsubst theta s)); [exact (IH _ _ He' H0 Hk Hs) |].
    cbn [Datatypes.fst Datatypes.snd] in Hr', Hs''.
    destruct (dsubst theta r) as [| | n] eqn:Er.
    3: destruct (Ha n (dsubst theta s) ltac:(congruence) Hs'') as [A0 Ak]; exact (IH _ _ He' A0 Ak Hs).
    all: destruct (dsubst theta s) as [| | m] eqn:Es; try discriminate.
    all: destruct (Ha m _ ltac:(congruence) Hr') as [A0 Ak]; exact (IH _ _ He' A0 Ak Hs).
Qed.

(** The unifier of a consistent clause of a shifted cofibration fixes
    the direction and sends no other name to it. *)
Theorem face_mgu_shift c C : In C (CartesianInterval_Conj.Normal.nf (cshift c)) -> clause_ok C = true ->
  face_mgu C 0 = dvar 0 /\ (forall k, k <> 0 -> face_mgu C k <> dvar 0).
Proof.
  intros HC Hok; unfold clause_ok, face_mgu in *; destruct (solve dvar C) as [theta |] eqn:E;
    [| discriminate].
  refine (solve_avoid0 C dvar theta _ eq_refl _ E).
  - exact (nf_avoid c dshift 0 (fun k => ltac:(discriminate)) C HC).
  - intros k hk; congruence.
Qed.

(** * The tube at a clause against the base *)

Section Face.

Variables (C : list eqn) (r : dim).
Let sigma := face_mgu C.
Let theta := fun n => sigma (S n).
Let rho := dscons (dsubst theta r) dshift.

Lemma face_rho_comp : sigma 0 = dvar 0 -> (forall k, k <> 0 -> sigma k <> dvar 0) ->
  forall k, dsubst rho (sigma k) = dsubst theta (dscons r dvar k).
Proof.
  intros H0 Hk [| k]; [rewrite H0; reflexivity |].
  cbn; specialize (Hk (S k) ltac:(discriminate)); fold sigma; unfold theta.
  destruct (sigma (S k)) as [| | [| j]]; cbn; try reflexivity; contradiction.
Qed.

End Face.

(** In the empty context, the canonical normal forms of a stuck
    composition's base and of its tube's entry at a consistent clause
    of a cofibration that entails its own have one head. *)
Theorem com_face_head T0 r r' a t b c C n bn :
  kan_ok [] [] T0 r r' a t b -> entails [c] a ->
  In C (CartesianInterval_Conj.Normal.nf (cshift c)) -> clause_ok C = true -> stuck_type T0 ->
  nf_of [] (ty_dsubst (face_mgu C) T0) (tm_dsubst (face_mgu C) t) n ->
  nf_of [] (ty_dsubst1 r T0) b bn ->
  canon_head T0 n <> None -> canon_head T0 bn <> None -> canon_head T0 n = canon_head T0 bn.
Proof.
  intros (_ & _ & _ & E) Hca HC Hok HT Hn Hbn Hcn Hcb.
  destruct (face_mgu_shift c C HC Hok) as [H0 Hk].
  set (theta := fun k => face_mgu C (S k)).
  set (rho := dscons (dsubst theta r) dshift).
  assert (Hsat : Semantics.sat theta a).
  { assert (Hs : Semantics.sat (face_mgu C) (cshift c)).
    { apply sat_nf; exists C; split; [exact HC | apply face_mgu_sat, Hok]. }
    apply sat_cshift in Hs; refine (entails_sound _ _ Hca theta _).
    intros c' [<- | []]; exact Hs. }
  pose proof (face_rho_comp C r H0 Hk) as Hc; cbn zeta in Hc; fold theta rho in Hc.
  assert (Et : tm_dsubst rho (tm_dsubst (face_mgu C) t) = tm_dsubst theta (tm_dsubst1 r t)).
  { unfold tm_dsubst1; rewrite !(proj2 dsubst_comp_all); apply (proj2 dsubst_ext_all), Hc. }
  assert (ET : ty_dsubst rho (ty_dsubst (face_mgu C) T0) = ty_dsubst theta (ty_dsubst1 r T0)).
  { unfold ty_dsubst1; rewrite !(proj1 dsubst_comp_all); apply (proj1 dsubst_ext_all), Hc. }
  rewrite <- (canon_head_ty_dsubst (face_mgu C)) in Hcn.
  rewrite <- (canon_head_ty_dsubst (dscons r dvar)) in Hcb; unfold ty_dsubst1 in Hbn.
  destruct (nf_canon_eq _ _ _ _ Hn Hcn) as (un & En & Hun).
  destruct (nf_canon_eq _ _ _ _ Hbn Hcb) as (ub & Eb & Hub).
  rewrite !canon_head_ty_dsubst in Hcn, Hcb.
  assert (Hnil : forall s, csat s []) by (intros s c' []).
  pose proof (tm_eq_inst _ _ _ _ _ rho En (Hnil rho)) as En'; cbn [map] in En'.
  rewrite Et, ET in En'.
  assert (Ha : csat theta [a]) by (intros c' [<- | []]; exact Hsat).
  pose proof (tm_eq_inst _ _ _ _ _ theta E Ha) as E'; cbn [map] in E'.
  pose proof (tm_eq_inst _ _ _ _ _ theta Eb (Hnil theta)) as Eb'; cbn [map] in Eb'.
  pose proof (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ En') (E_trans _ _ _ _ _ _ E' Eb')) as Eu.
  rewrite !canon_head_ty_dsubst in Hun; rewrite !canon_head_ty_dsubst in Hub.
  pose proof (canon_head_eq _ _ _ Eu) as Hh; unfold ty_dsubst1 in Hh.
  rewrite !canon_head_ty_dsubst, !canon_head_tm_dsubst in Hh.
  rewrite <- Hun, <- Hub; apply Hh; [rewrite Hun | rewrite Hub]; assumption.
Qed.
