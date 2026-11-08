(** The canonical form of a clause of C1a-Conj: a conjunction of
    equations written by every oriented, proper equation it forces,
    sorted, so that consistent clauses that entail each other are written
    alike ([clause_canon_equiv]).

    Source: Written here, following C1a's Faces.v (CartesianInterval),
    which orients and sorts the equations of a face, for the
    conjunctions of equations that C1a-Conj adds following Angiuli et
    al., MSCS 2021, §2.16 (p. 454).

    System: CartesianInterval_Conj. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Bool PeanoNat Sorted.
From Loquat.CartesianInterval Require Import Faces SyntaxDec.
From Loquat.CartesianInterval Require StrictSort.
From Loquat.CartesianInterval_Conj Require Export Decision.
Import ListNotations.

(** * A clause's unifier *)

(** The unifier of a clause, [dvar] for an absurd one. *)
Definition face_mgu (C : list eqn) : nat -> dim :=
  match solve dvar C with Some theta => theta | None => dvar end.

Definition clause_ok (C : list eqn) : bool :=
  match solve dvar C with Some _ => true | None => false end.

Lemma sat_conj_iff sigma C : sat sigma (conj C) <-> sat_conj sigma C.
Proof.
  induction C as [| e C IH]; simpl; unfold sat_conj in *; simpl.
  - split; [easy | reflexivity].
  - rewrite IH; split.
    + intros [He HC] e' [<- | He']; [exact He | now apply HC].
    + intros H; split; [apply H; now left | intros e' He'; apply H; now right].
Qed.

Lemma entails_hyp_conj C e : In e C -> entails [conj C] (eqc e).
Proof. intros He; apply (conj_proj _ _ _ He), E_hyp; now left. Qed.

Lemma entails1_trans a b c : entails [a] b -> entails [b] c -> entails [a] c.
Proof.
  intros H1 H2; apply entails_complete; intros sigma Hs.
  apply (entails_sound _ _ H2); intros x [<- | []].
  now apply (entails_sound _ _ H1).
Qed.

Lemma face_mgu_sat C : clause_ok C = true -> sat_conj (face_mgu C) C.
Proof.
  unfold clause_ok, face_mgu; destruct (solve dvar C) as [theta |] eqn:Hs; [| easy].
  intros _; destruct (solve_unifies C dvar theta ltac:(easy) Hs) as (_ & Hu & _).
  intros e He; exact (Hu e He).
Qed.

Lemma entails_mgu C k :
  clause_ok C = true -> entails [conj C] (ceq (dvar k) (face_mgu C k)).
Proof.
  unfold clause_ok, face_mgu; intros Hok.
  pose proof (solve_entails [conj C] C dvar (entails_hyp_conj C) (fun k => E_refl _ _)) as H.
  destruct (solve dvar C); [apply H | easy].
Qed.

(** A substitution that satisfies a clause factors through its unifier. *)
Lemma face_mgu_factor C sigma r :
  clause_ok C = true -> sat_conj sigma C -> dsubst sigma (dsubst (face_mgu C) r) = dsubst sigma r.
Proof.
  intros Hok Hs; destruct r as [| | k]; simpl; [reflexivity | reflexivity |].
  pose proof (entails_sound _ _ (entails_mgu C k Hok) sigma) as H; simpl in H.
  symmetry; apply H; intros c [<- | []]; now apply sat_conj_iff.
Qed.

Lemma clause_not_ok C : clause_ok C = false -> entails [conj C] cbot.
Proof.
  unfold clause_ok; pose proof (solve_entails [conj C] C dvar (entails_hyp_conj C)
    (fun k => E_refl _ _)) as H.
  destruct (solve dvar C); [easy | now intros _].
Qed.

Lemma clause_ok_not_absurd C : clause_ok C = true -> ~ entails [conj C] cbot.
Proof.
  intros Hok Habs.
  pose proof (entails_sound _ _ Habs (face_mgu C)) as H; simpl in H; cbv in H.
  enough (d0 = d1) by discriminate.
  apply H; intros c [<- | []]; now apply sat_conj_iff, face_mgu_sat.
Qed.

(** The equations forced by a consistent clause are those its unifier
    makes trivial. *)
Lemma forced_iff C e :
  clause_ok C = true ->
  dim_eqb (dsubst (face_mgu C) (fst e)) (dsubst (face_mgu C) (snd e)) = true
  <-> entails [conj C] (eqc e).
Proof.
  intros Hok; rewrite dim_eqb_spec; split.
  - intros H; unfold eqc.
    assert (Hu : forall r, dim_conv [conj C] r (dsubst (face_mgu C) r)).
    { intros [| | k]; [apply E_refl | apply E_refl | now apply entails_mgu]. }
    apply (dim_conv_trans _ _ (dsubst (face_mgu C) (fst e))); [apply Hu |].
    rewrite H; apply dim_conv_sym, Hu.
  - intros H; apply (entails_sound _ _ H); intros c [<- | []].
    now apply sat_conj_iff, face_mgu_sat.
Qed.

(** * The dimensions of a clause *)

Definition cdims (C : list eqn) : list dim :=
  d0 :: d1 :: flat_map (fun e => [fst e; snd e]) C.

Lemma cdims_fst C e : In e C -> In (fst e) (cdims C).
Proof. intros He; right; right; apply in_flat_map; exists e; simpl; auto. Qed.

Lemma cdims_snd C e : In e C -> In (snd e) (cdims C).
Proof. intros He; right; right; apply in_flat_map; exists e; simpl; auto. Qed.

(** A variable that a consistent clause does not mention is forced equal
    to nothing but itself. *)
Lemma forced_var C r x :
  clause_ok C = true -> entails [conj C] (ceq (dvar x) r) -> dvar x <> r -> In (dvar x) (cdims C).
Proof.
  intros Hok Hent Hne; destruct (in_dec dim_dec (dvar x) (cdims C)) as [Hin | Hnot]; [exact Hin |].
  exfalso.
  pose (s := fun (b : dim) k => if Nat.eqb k x then b else face_mgu C k).
  assert (Hs : forall b, sat_conj (s b) C).
  { intros b e He; pose proof (face_mgu_sat C Hok e He) as H.
    pose proof (cdims_fst C e He) as Hf; pose proof (cdims_snd C e He) as Hg.
    unfold eqc in *; simpl in *.
    assert (Hkeep : forall d, d <> dvar x -> dsubst (s b) d = dsubst (face_mgu C) d).
    { intros [| | k] Hd; simpl; [reflexivity | reflexivity |].
      unfold s; destruct (Nat.eqb_spec k x); [subst; contradiction | reflexivity]. }
    rewrite !Hkeep; [exact H | |]; intros E; rewrite E in *; contradiction. }
  assert (Hsx : forall b, dsubst (s b) (dvar x) = b).
  { intros b; simpl; unfold s; now rewrite Nat.eqb_refl. }
  assert (E0 : d0 = dsubst (s d0) r).
  { rewrite <- (Hsx d0) at 1; apply (entails_sound _ _ Hent (s d0)).
    intros c [<- | []]; apply sat_conj_iff, Hs. }
  assert (E1 : d1 = dsubst (s d1) r).
  { rewrite <- (Hsx d1) at 1; apply (entails_sound _ _ Hent (s d1)).
    intros c [<- | []]; apply sat_conj_iff, Hs. }
  destruct r as [| | y]; simpl in E0, E1; try discriminate.
  unfold s in E0, E1; destruct (Nat.eqb_spec y x); [subst; congruence | congruence].
Qed.

(** * Canonical clauses *)

(** Every oriented, proper equation over a clause's dimensions. *)
Definition cands (C : list eqn) : list eqn :=
  map orient (filter proper (list_prod (cdims C) (cdims C))).

(** The oriented, proper equations a clause forces, sorted. *)
Definition clause_canon (C : list eqn) : list eqn :=
  StrictSort.ssort eltb
    (filter (fun e => dim_eqb (dsubst (face_mgu C) (fst e)) (dsubst (face_mgu C) (snd e)))
       (cands C)).

Lemma orient_entails phi e : entails phi (eqc (orient e)) <-> entails phi (eqc e).
Proof.
  unfold orient; destruct (_ <? _); unfold eqc; simpl; [| tauto].
  split; intros H; exact (dim_conv_sym _ _ _ H).
Qed.

Theorem clause_canon_spec C e :
  clause_ok C = true ->
  (In e (clause_canon C) <-> proper e = true /\ orient e = e /\ entails [conj C] (eqc e)).
Proof.
  intros Hok; unfold clause_canon.
  rewrite (StrictSort.ssort_in elt eltb eltb_spec elt_total), filter_In; split.
  - intros [He Hf]; apply (forced_iff C e Hok) in Hf; split; [| split; [| exact Hf]];
      apply in_map_iff in He as (e0 & <- & He); apply filter_In in He as [_ He].
    + now rewrite orient_proper.
    + apply orient_idem.
  - intros (Hp & Ho & Hent); split; [| now apply forced_iff].
    apply in_map_iff; exists e; split; [exact Ho |].
    apply filter_In; split; [| exact Hp].
    assert (Hne : fst e <> snd e).
    { intros E; unfold proper in Hp; rewrite (proj2 (dim_eqb_spec _ _) E) in Hp; discriminate. }
    assert (Hin : forall r s, entails [conj C] (ceq r s) -> r <> s -> In r (cdims C)).
    { intros [| | k] s H Hrs; [left; reflexivity | right; left; reflexivity |].
      exact (forced_var C s k Hok H Hrs). }
    destruct e as [r s]; apply in_prod; [apply (Hin r s Hent Hne) |].
    apply (Hin _ r); [exact (dim_conv_sym _ _ _ Hent) | simpl in Hne; congruence].
Qed.

Lemma clause_canon_sorted C : StronglySorted elt (clause_canon C).
Proof. exact (StrictSort.ssort_sorted elt eltb eltb_spec elt_trans elt_total _). Qed.

(** A clause and its canonical form entail each other. *)
Lemma clause_canon_intro C : clause_ok C = true -> entails [conj C] (conj (clause_canon C)).
Proof. intros Hok; apply conj_intro; intros e He; now apply clause_canon_spec in He. Qed.

Lemma clause_canon_elim C : clause_ok C = true -> entails [conj (clause_canon C)] (conj C).
Proof.
  intros Hok; apply conj_intro; intros e He.
  pose proof (entails_hyp_conj C e He) as Hent.
  destruct (proper e) eqn:Hp.
  - apply orient_entails, (conj_proj _ (clause_canon C)); [| apply E_hyp; now left].
    apply clause_canon_spec; [exact Hok |].
    repeat split; [now rewrite orient_proper | apply orient_idem | now apply orient_entails].
  - unfold proper in Hp; apply andb_false_iff in Hp as [Hp | Hp].
    + apply negb_false_iff, dim_eqb_spec in Hp; unfold eqc; rewrite Hp; apply E_refl.
    + exfalso; apply negb_false_iff in Hp; apply (clause_ok_not_absurd C Hok).
      destruct e as [[| | r] [| | s]]; try discriminate; [exact Hent |].
      exact (dim_conv_sym _ _ _ Hent).
Qed.

(** Clauses that entail each other have one canonical form. *)
Theorem clause_canon_equiv C D :
  clause_ok C = true -> clause_ok D = true ->
  entails [conj C] (conj D) -> entails [conj D] (conj C) -> clause_canon C = clause_canon D.
Proof.
  intros HC HD H1 H2; apply (StrictSort.ssorted_unique elt elt_irrefl elt_trans);
    [apply clause_canon_sorted | apply clause_canon_sorted |].
  intros e; rewrite (clause_canon_spec C e HC), (clause_canon_spec D e HD).
  split; intros (Hp & Ho & H); repeat split; auto; eapply entails1_trans; eassumption.
Qed.

Definition canonical (C : list eqn) : Prop := clause_ok C = true /\ clause_canon C = C.

Lemma canonical_canon C : clause_ok C = true -> canonical (clause_canon C).
Proof.
  intros Hok; assert (Hok' : clause_ok (clause_canon C) = true).
  { destruct (clause_ok (clause_canon C)) eqn:E; [reflexivity |].
    exfalso; apply (clause_ok_not_absurd C Hok).
    exact (entails1_trans _ _ _ (clause_canon_intro C Hok) (clause_not_ok _ E)). }
  split; [exact Hok' |].
  symmetry; apply clause_canon_equiv; auto using clause_canon_intro, clause_canon_elim.
Qed.

(** A canonical clause contains the canonical form of what it entails. *)
Lemma canon_incl C D :
  canonical C -> clause_ok D = true -> entails [conj C] (conj D) -> incl (clause_canon D) C.
Proof.
  intros [HC Hc] HD Hent e He; apply clause_canon_spec in He as (Hp & Ho & H); [| exact HD].
  rewrite <- Hc; apply clause_canon_spec; [exact HC |].
  repeat split; auto; eapply entails1_trans; eassumption.
Qed.

Lemma incl_entails C D : incl D C -> entails [conj C] (conj D).
Proof. intros H; apply conj_intro; intros e He; apply entails_hyp_conj, H, He. Qed.

Lemma canonical_antisym C D : canonical C -> canonical D -> incl C D -> incl D C -> C = D.
Proof.
  intros [HC Hc] [HD Hd] H1 H2; rewrite <- Hc, <- Hd.
  apply clause_canon_equiv; auto using incl_entails.
Qed.

