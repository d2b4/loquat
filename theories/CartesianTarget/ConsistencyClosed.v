(** No closed neutral of C5 that readback writes, for C5's consistency
    (part (w1) of docs/plans/c5-cons.md). A neutral normal form of a
    term in the empty context ([ne_of] at [[]]) whose shape is one that
    readback writes (ConsistencyWritten.v's [wr]) does not exist
    ([closed_ne_none]), by induction on the derivation: a variable has
    no type in the empty context, an elimination's scrutinee is again
    such a neutral, a composition at a line of decodings has a neutral
    code, and a stuck composition at the booleans, the natural numbers,
    the empty type, a sum or an identity type has a canonical base and
    canonical entries at its consistent clauses, all of one head
    (ConsistencyFace.v's [com_face_head]), so that readback's test
    would not have failed. Names may be free: no dimension is
    substituted away.

    Source: Written here, following C5's NfOf.v, whose relations it
    inverts, and NfOfInv.v, whose inversion by heads it uses.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import Domain NfOfUniqueLaws TypingInversion ConsistencyWritten
  ConsistencyCanon ConsistencyFace.
Import ListNotations.

(** * Systems *)

Lemma sys_ents_in Cs s C n : In (C, n) (sys_ents Cs s) -> In C Cs.
Proof.
  revert s; induction Cs as [| C' Cs IH]; intros s H; [destruct H |].
  destruct s; cbn in H; try contradiction; destruct H as [E | H];
    [injection E as -> ->; left; reflexivity | right; exact (IH _ H)].
Qed.

(** The entry at a consistent clause is a normal form of the instance
    at the clause's unifier. *)
Lemma nfsys_ents Gamma T u Cs s : nfsys_of Gamma T u Cs s ->
  forall C n, In (C, n) (sys_ents Cs s) -> clause_ok C = true ->
  nf_of (dctx (face_mgu C) Gamma) (ty_dsubst (face_mgu C) T) (tm_dsubst (face_mgu C) u) n.
Proof.
  induction 1 as [| Gamma T u C Cs n s Hok Hn _ IH | Gamma T u C Cs s Hok _ IH];
    intros C' n' H H'; cbn in H; [destruct H | |];
    destruct H as [E | H]; try (injection E as <- <-); auto; congruence.
Qed.

(** * Stuck compositions *)

(** A stuck composition at a type of [stuck_type], typed in the empty
    context, whose base and entries are not written neutrals, is not
    written. *)
Lemma com_case T0 Tn X r r' a t b c s bn :
  has_ty [] [] (com T0 r r' a t b) X -> entails [c] a -> stuck_type T0 ->
  (forall x, canon_head Tn x = canon_head T0 x) -> ne_head (com Tn r r' c s bn) ->
  nfsys_of [] T0 t (CartesianInterval_Conj.Normal.nf (cshift c)) s ->
  nf_of [] (ty_dsubst1 r T0) b bn ->
  ents_all (CartesianInterval_Conj.Normal.nf (cshift c)) s (fun n => wr n -> ne_head n -> False) ->
  (wr bn -> ne_head bn -> False) -> wr (com Tn r r' c s bn) -> False.
Proof.
  intros Hty Hca HT Hc Hh Hs Hb IHs IHb Hw.
  destruct (wr_com_inv _ _ _ _ _ _ Hh Hw) as (Hst & Hwb & Hws & _).
  pose proof (com_inv _ _ _ _ _ _ _ _ _ Hty) as Hk.
  assert (Hcb : canon_head T0 bn <> None).
  { rewrite <- (canon_head_ty_dsubst (dscons r dvar)).
    exact (nf_canon _ _ _ _ Hb (IHb Hwb) (stuck_type_dsubst _ _ HT)). }
  apply Hst; rewrite Hc; split; [exact Hcb |].
  intros C n HC Hok; rewrite !Hc.
  pose proof (nfsys_ents _ _ _ _ _ Hs _ _ HC Hok) as Hn; cbn [map] in Hn.
  assert (Hcn : canon_head T0 n <> None).
  { rewrite <- (canon_head_ty_dsubst (face_mgu C)).
    exact (nf_canon _ _ _ _ Hn (IHs C n HC Hok (Hws C n HC Hok)) (stuck_type_dsubst _ _ HT)). }
  exact (com_face_head _ _ _ _ _ _ _ _ _ _ Hk Hca (sys_ents_in _ _ _ _ HC) Hok HT Hn Hb Hcn Hcb).
Qed.

(** * No closed written neutral *)

Theorem closed_written_all :
  (forall Gamma u e A, ne_of Gamma u e A -> Gamma = [] -> wr e -> False) /\
  (forall Gamma A u v, nf_of Gamma A u v -> Gamma = [] -> wr v -> ne_head v -> False) /\
  (forall Gamma C X, nfty_of Gamma C X -> Gamma = [] -> forall e, X = TEl e -> wr e -> False) /\
  (forall Gamma c T f B Cs T' f' B', nfglue_of Gamma c T f B Cs T' f' B' -> True) /\
  (forall Gamma T u Cs s, nfsys_of Gamma T u Cs s -> Gamma = [] ->
     ents_all Cs s (fun n => wr n -> ne_head n -> False)) /\
  (forall Gamma T Cs S, nftysys_of Gamma T Cs S -> True).
Proof.
  apply nf_of_all_mut; intros; try exact I; subst.
  (* A normal form whose head is not neutral. *)
  all: try match goal with Hh : ne_head ?x |- False => cbn in Hh; try contradiction end.
  (* A variable has no type in the empty context. *)
  all: try match goal with h : has_ty [] [] (var _) _ |- False =>
         destruct (var_inv _ _ _ _ h) as (? & Hin & _); inversion Hin end.
  (* A normal type that is no decoding. *)
  all: try match goal with E : TEl _ = TEl _ |- _ => injection E as <- end; try discriminate.
  (* An elimination: its scrutinee. *)
  all: try (match goal with Hw : wr _ |- False =>
              inversion Hw; subst; [| match goal with Hn : ~ ne_head _ |- _ => exact (Hn I) end] end;
            match goal with IH : [] = [] -> wr ?e -> False, Hw' : wr ?e |- _ => exact (IH eq_refl Hw') end).
  (* The same normal form, by the induction hypothesis. *)
  all: try match goal with IH : [] = [] -> wr ?e -> False, Hw : wr ?e |- False =>
         exact (IH eq_refl Hw) end.
  all: try match goal with IH : [] = [] -> wr ?e -> ne_head ?e -> False, Hw : wr ?e, Hh : ne_head ?e
         |- False => exact (IH eq_refl Hw Hh) end.
  all: try match goal with IH : [] = [] -> forall e0, TEl ?e = TEl e0 -> wr e0 -> False, Hw : wr ?e
         |- False => exact (IH eq_refl _ eq_refl Hw) end.
  (* A composition at a line of decodings: its neutral code. *)
  all: try match goal with
         | H : wr (com (TEl ?e) ?r ?r' ?c ?s ?bn),
           IH : dshift_ctx [] = [] -> forall e2, TEl ?e = TEl e2 -> wr e2 -> False |- False =>
             destruct (wr_com_inv _ _ _ _ _ _ (I : ne_head (com (TEl e) r r' c s bn)) H)
               as (_ & _ & _ & He);
             exact (IH eq_refl _ eq_refl (He _ eq_refl))
         end.
  (* A stuck composition. *)
  all: try match goal with
         | h : has_ty [] [] (com ?T0 _ _ _ _ _) _, Hs : nfsys_of _ ?T0 _ _ _, Hb : nf_of [] _ _ ?bn,
           IHs : dshift_ctx [] = [] -> ents_all _ _ _,
           IHb : [] = [] -> wr ?bn -> ne_head ?bn -> False, Hw : wr (com ?Tn _ _ _ _ ?bn),
           Hc : entails [?c] ?a |- False =>
             exact (com_case _ Tn _ _ _ _ _ _ _ _ _ h Hc I (fun x => ltac:(destruct x; reflexivity)) I
                      Hs Hb (IHs eq_refl) (IHb eq_refl) Hw)
         end.
  (* Systems, entry by entry. *)
  all: intros C' n' Hin Hok; cbn in Hin; try destruct Hin as [E | Hin];
    try (injection E as <- <-); try contradiction; try congruence.
  all: try exact (H eq_refl).
  all: try exact (H0 eq_refl _ _ Hin Hok).
  all: exact (H eq_refl _ _ Hin Hok).
Qed.

(** The neutral normal forms that readback writes are not closed. *)
Corollary closed_ne_none u e A : ne_of [] u e A -> wr e -> False.
Proof. intros H; exact (proj1 closed_written_all _ _ _ _ H eq_refl). Qed.

(** A normal form in the empty context that readback writes, at the
    empty type, does not exist. *)
Corollary closed_empty_none u v : nf_of [] TEmpty u v -> wr v -> False.
Proof.
  intros H Hw.
  assert (Hh : ne_head v).
  { destruct (ne_head_dec v) as [Hh | Hn]; [exact Hh |].
    exfalso; exact (nf_canon _ _ _ _ H Hn I eq_refl). }
  exact (proj1 (proj2 closed_written_all) _ _ _ _ H eq_refl Hw Hh).
Qed.
