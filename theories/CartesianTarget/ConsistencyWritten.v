(** The shape of what C5's readback writes at a neutral, for C5's
    consistency (part (w1) of docs/plans/c5-cons.md). A neutral's
    spine ([wr]) runs through eliminations down to a variable, or to a
    stuck composition whose readback test failed ([stuck_ok]): its
    base is not canonical at its type, or the entry at some consistent
    clause of its tube has another head ([canon_head]), as DomainCom.v's
    [rstuck] and [rcom_nat] and Evaluation.v's [vcom_sum] and
    [vcom_id] test before they write a composition. The base, the
    entries at consistent clauses and, at a line of decodings, the
    neutral code are written too. A system's entries are read off the
    term [rsys] writes, one per clause ([sys_ents]). A term with no
    neutral head is written ([wr_other]), so the junk that untyped
    evaluation writes, such as [abort], is.

    Source: Written here, following C5's DomainCom.v and Evaluation.v,
    whose readback of stuck compositions it states.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Import Domain NfOfInvNe.
Import ListNotations.

(** * Systems over clauses *)

(** The entries of a system written over the clauses [Cs], one for
    each clause, as DomainCom.v's [rsys] writes them. *)
Fixpoint sys_ents (Cs : list (list eqn)) (s : tm) : list (list eqn * tm) :=
  match Cs, s with
  | C :: Cs', tsplit _ n _ s' => (C, n) :: sys_ents Cs' s'
  | _, _ => []
  end.

(** [P] holds of the entry at every consistent clause. *)
Definition ents_all (Cs : list (list eqn)) (s : tm) (P : tm -> Prop) : Prop :=
  forall C n, In (C, n) (sys_ents Cs s) -> clause_ok C = true -> P n.

(** * Canonical heads *)

(** The head of a canonical form at a type where readback may write a
    stuck composition: [None] for any other term or type. *)
Definition canon_head (T : ty) (t : tm) : option nat :=
  match T, t with
  | TBool, ttrue => Some 0
  | TBool, tfalse => Some 1
  | TNat, tzero => Some 2
  | TNat, tsucc _ => Some 3
  | TSum _ _, tinl _ => Some 4
  | TSum _ _, tinr _ => Some 5
  | TId _ _ _, idpair _ _ => Some 6
  | _, _ => None
  end.

(** The readback test of a composition at [T] over the clauses [Cs],
    with tube [s] and base [b], failed: the base is not canonical, or
    some entry at a consistent clause has another head. *)
Definition stuck_ok (T : ty) (Cs : list (list eqn)) (s b : tm) : Prop :=
  ~ (canon_head T b <> None /\ ents_all Cs s (fun n => canon_head T n = canon_head T b)).

(** * Written terms *)

Inductive wr : tm -> Prop :=
| wr_var n : wr (var n)
| wr_app e t : wr e -> wr (app e t)
| wr_fst e : wr e -> wr (fst e)
| wr_snd e : wr e -> wr (snd e)
| wr_papp e r : wr e -> wr (papp e r)
| wr_if C e t1 t2 : wr e -> wr (tif C e t1 t2)
| wr_s1ind C b l e : wr e -> wr (s1ind C b l e)
| wr_unglue a f e : wr e -> wr (unglue a f e)
| wr_natrec C z s e : wr e -> wr (natrec C z s e)
| wr_emptyrec C e : wr e -> wr (emptyrec C e)
| wr_sumrec C l r e : wr e -> wr (sumrec C l r e)
| wr_idJ A C c e : wr e -> wr (idJ A C c e)
| wr_com T r r' c s b :
    stuck_ok T (CartesianInterval_Conj.Normal.nf (cshift c)) s b -> wr b ->
    ents_all (CartesianInterval_Conj.Normal.nf (cshift c)) s wr ->
    (forall e, T = TEl e -> wr e) -> wr (com T r r' c s b)
| wr_clift e : wr e -> wr (clift e)
| wr_other t : ~ ne_head t -> (forall e, t <> clift e) -> wr t.

(** Whether a head is neutral is decided. *)
Lemma ne_head_dec t : ne_head t \/ ~ ne_head t.
Proof.
  destruct t; cbn; try (left; exact I); try (right; intros []).
  match goal with T : ty |- _ => destruct T end; cbn; try (left; exact I); right; intros [].
Qed.

(** * Inversion *)

(** The parts of a written term at a neutral head are written. *)
Lemma wr_com_inv T r r' c s b : ne_head (com T r r' c s b) -> wr (com T r r' c s b) ->
  stuck_ok T (CartesianInterval_Conj.Normal.nf (cshift c)) s b /\ wr b /\
  ents_all (CartesianInterval_Conj.Normal.nf (cshift c)) s wr /\ (forall e, T = TEl e -> wr e).
Proof. intros Hh H; inversion H; subst; [tauto | contradiction]. Qed.

(** A neutral code under lifts is written. *)
Lemma wr_unlift e : wr e -> wr (unlift e).
Proof.
  induction e; intros H; try exact H.
  apply IHe; inversion H; subst; [assumption | exfalso; eapply H1; reflexivity].
Qed.
