(** A strict total order on clauses of C1a-Conj, for sorting the faces of
    a cofibration, the inclusion of clauses as a decidable test, and a
    minimal element of a nonempty list of clauses.

    Source: Written here, for C1a-Conj's Faces.v, over C1a's order on
    equations (EqnSort.v).

    System: CartesianInterval_Conj. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import EqnSort Unify.
From Loquat.CartesianInterval_Conj Require Export Clauses.
Import ListNotations.

(** * An order on clauses *)

Inductive clause_lt : list eqn -> list eqn -> Prop :=
| clt_nil e C : clause_lt [] (e :: C)
| clt_head e e' C D : elt e e' -> clause_lt (e :: C) (e' :: D)
| clt_tail e C D : clause_lt C D -> clause_lt (e :: C) (e :: D).

Fixpoint clause_ltb (C D : list eqn) : bool :=
  match C, D with
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | e :: C', e' :: D' => eltb e e' || (negb (eltb e' e) && clause_ltb C' D')
  end.

Lemma eltb_refl e : eltb e e = false.
Proof.
  destruct (eltb e e) eqn:E; [| reflexivity].
  apply eltb_spec in E; destruct (elt_irrefl _ E).
Qed.

Lemma clause_ltb_spec C D : clause_ltb C D = true <-> clause_lt C D.
Proof.
  revert D; induction C as [| e C IH]; intros [| e' D]; simpl.
  - split; intros H; [discriminate | inversion H].
  - split; intros _; [constructor | reflexivity].
  - split; intros H; [discriminate | inversion H].
  - split; intros H.
    + apply orb_true_iff in H as [H | H]; [now apply clt_head, eltb_spec |].
      apply andb_true_iff in H as [H1 H2]; apply negb_true_iff in H1.
      destruct (eltb e e') eqn:E1; [now apply clt_head, eltb_spec |].
      assert (Eq : e = e').
      { destruct (elt_total e e') as [H | [H | H]]; [| exact H |];
          apply eltb_spec in H; congruence. }
      subst e'; now apply clt_tail, IH.
    + inversion H; subst.
      * apply orb_true_iff; left; now apply eltb_spec.
      * apply orb_true_iff; right; rewrite eltb_refl; simpl; now apply IH.
Qed.

Lemma clause_lt_irrefl C : ~ clause_lt C C.
Proof.
  induction C as [| e C IH]; intros H; inversion H; subst;
    [exact (elt_irrefl _ H1) | exact (IH H1)].
Qed.

Lemma clause_lt_trans C D E : clause_lt C D -> clause_lt D E -> clause_lt C E.
Proof.
  intros H1; revert E; induction H1; intros E H2; inversion H2; subst.
  - constructor.
  - constructor.
  - apply clt_head; eapply elt_trans; eassumption.
  - now apply clt_head.
  - now apply clt_head.
  - apply clt_tail; now apply IHclause_lt.
Qed.

Lemma clause_lt_total C D : clause_lt C D \/ C = D \/ clause_lt D C.
Proof.
  revert D; induction C as [| e C IH]; intros [| e' D];
    [right; now left | left; constructor | right; right; constructor |].
  destruct (elt_total e e') as [H | [H | H]].
  - left; now apply clt_head.
  - subst e'; destruct (IH D) as [H | [H | H]].
    + left; now apply clt_tail.
    + right; left; now subst.
    + right; right; now apply clt_tail.
  - right; right; now apply clt_head.
Qed.

Definition eqn_eqb (e e' : eqn) : bool :=
  dim_eqb (fst e) (fst e') && dim_eqb (snd e) (snd e').

Lemma eqn_eqb_spec e e' : eqn_eqb e e' = true <-> e = e'.
Proof.
  unfold eqn_eqb; rewrite andb_true_iff, !dim_eqb_spec.
  destruct e, e'; simpl; split; [intros [-> ->]; reflexivity | intros [=]; auto].
Qed.

Definition subsetb (D C : list eqn) : bool :=
  forallb (fun e => existsb (eqn_eqb e) C) D.

Lemma subsetb_spec D C : subsetb D C = true <-> incl D C.
Proof.
  unfold subsetb; rewrite forallb_forall; split; intros H e He.
  - specialize (H e He); apply existsb_exists in H as (e' & He' & E).
    apply eqn_eqb_spec in E; now subst.
  - apply existsb_exists; exists e; split; [now apply H | now apply eqn_eqb_spec].
Qed.

(** A nonempty list has a clause below which only copies of itself lie. *)
Lemma minimal_exists (L : list (list eqn)) :
  L <> [] -> exists M, In M L /\ forall D, In D L -> incl D M -> incl M D.
Proof.
  induction L as [| x L IH]; intros Hne; [contradiction |].
  destruct L as [| y L].
  - exists x; split; [now left | intros D [<- | []] _; apply incl_refl].
  - destruct (IH ltac:(congruence)) as (M & HM & Hmin).
    destruct (subsetb x M && negb (subsetb M x)) eqn:E.
    + apply andb_true_iff in E as [E1 E2]; apply subsetb_spec in E1.
      apply negb_true_iff in E2; exists x; split; [now left |].
      intros D [<- | HD] Hle; [apply incl_refl |].
      exfalso; assert (Hsub : subsetb M x = true); [| congruence].
      apply subsetb_spec; intros e He; apply Hle, (Hmin D HD); [| exact He].
      intros e' He'; now apply E1, Hle.
    + exists M; split; [now right |]; intros D [<- | HD] Hle; [| now apply Hmin].
      apply andb_false_iff in E as [E | E].
      * exfalso; assert (Hsub : subsetb x M = true) by (now apply subsetb_spec); congruence.
      * now apply negb_false_iff, subsetb_spec in E.
Qed.

