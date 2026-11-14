(** The Kan predicate of C5's completeness model at every line valid at
    every substitution of dimensions ([ckv], NbeKanValid.v), by
    induction on the size of the line, where the clauses of the
    [com_u] codes hold ([cuhyps_kan], NbeKanUCong.v), which the
    fundamental lemma is to give, or at a line whose left type has no
    universe in it ([ty_univ_free], [ckan_line_ckv_free]), where those
    clauses are not used. As in C4: a decoding is Kan against every
    right side, and every line against a decoding, from the clause at
    its code (NbeKanLineEl.v); the universes, by the relation at a
    universe, at one level; Π, Σ, path and Glue types by their cases
    (NbeKanLinePi.v, NbeKanLine.v, NbeKanLineGlueAll.v), at a level at
    which their families and parts are equal, the predicate holding at
    every level below the one proved ([ckan_line_cumu]). New here: unit,
    the empty type and [nat] are Kan with themselves (NbeKanUnit.v,
    NbeKanEmpty.v, NbeKanNat.v); a sum, where its parts are, at every
    substitution of dimensions, against the right side's and themselves
    (NbeKanSum.v); and an identity type, where its path types are
    (NbeKanId.v), which the path case gives from its type's validity
    shifted past the path's dimension ([ckv_dsubst]). Part (n4) of C5's
    Norm (docs/plans/c5-norm.md), its file following C4's
    NbeKanLineAll.v.

    Source: Written here, following C4's NbeKanLineAll.v
    (CartesianUniverses), with the cases at C5's new types, new.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia Wf_nat Bool.
From Loquat.CartesianInterval_Conj Require Stability.
From Loquat.CartesianTarget Require Export NbeKanLineEl NbeKanLineGlueAll NbeKanLinePi.
From Loquat.CartesianTarget Require Export NbeKanUnit NbeKanEmpty NbeKanNat NbeKanSum NbeKanId.
From Loquat.CartesianTarget Require Import NbeKanValidDsubst.
Import ListNotations.

(** * The size of a type *)

Fixpoint ty_size (A : ty) : nat :=
  match A with
  | TBool | TS1 | TU _ | TEl _ | TNat | TEmpty | TUnit => 1
  | TPi A B | TSigma A B | TSum A B => S (ty_size A + ty_size B)
  | TPath A _ _ | TId A _ _ => S (ty_size A)
  | TGlue _ T _ B => S (ty_size T + ty_size B)
  end.

Lemma ty_size_dsubst sigma A : ty_size (ty_dsubst sigma A) = ty_size A.
Proof. revert sigma; induction A; intros sigma; simpl; auto. Qed.

Lemma ty_size_ind (P : ty -> Prop) :
  (forall A, (forall B, ty_size B < ty_size A -> P B) -> P A) ->
  forall A, P A.
Proof.
  intros H A; remember (ty_size A) as n eqn:E; revert A E.
  induction n as [n IH] using lt_wf_ind; intros A ->.
  apply H; intros B HB; exact (IH _ HB B eq_refl).
Qed.

(** * Levels *)

(** The predicate at a level holds at every level below it: the right
    sides it is asked against are fewer. *)
Lemma ckan_at_cumu l m A A' rho rho' delta : l <= m ->
  ckan_at m A A' rho rho' delta -> ckan_at l A A' rho rho' delta.
Proof.
  intros Hl K r r1 r' r1' a a' t t' b b' Er Er' Ea HA.
  apply (K r r1 r' r1' a a' t t' b b' Er Er' Ea).
  intros sigma x; destruct (HA sigma x) as (R & D); exists R; exact (teq_cumu _ _ _ _ _ _ _ _ _ Hl D).
Qed.

Lemma ckan_line_cumu phi Gamma l m A A' : l <= m ->
  ckan_line phi Gamma m A A' -> ckan_line phi Gamma l A A'.
Proof.
  intros Hl K delta tau rho tau' rho' G G' Hs Ht.
  exact (ckan_at_cumu _ _ _ _ _ _ _ Hl (K _ _ _ _ _ G G' Hs Ht)).
Qed.

(** * The universes *)

(** Two universes equal at every substitution of dimensions are Kan
    along every line: at a point of the line they are equal, so at one
    level. *)
Lemma ckan_line_univ_csv phi Gamma l j j' : csv phi Gamma (TU j) (TU j') -> cuniv_all j ->
  (forall rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckan_line phi Gamma l (TU j) (TU j').
Proof.
  intros HS HK HC delta tau rho tau' rho' G G' Hs Ht.
  pose proof (HS dvar) as (_ & lv & H); rewrite map_csubst_id, ContextLaws.dctx_id in H.
  destruct (H _ _ _ _ _ (Hs dvar (dvar 0)) (cereg_shift _ _ G) (cereg_shift _ _ G') (Ht dvar (dvar 0)))
    as (R & D).
  cbn [ty_dsubst ty_subst] in D; unfold teq in D; inversion D; subst.
  exact (ckan_line_univ _ _ _ _ HK HC _ _ _ _ _ G G' Hs Ht).
Qed.

(** * The path types of an identity type *)

(** An identity type's path types are Kan along every line, at every
    substitution of dimensions, where its type is, shifted past the
    path's dimension and at every substitution of dimensions. *)
Lemma ckan_line_id_path phi Gamma l A A' a0 a1 a0' a1' :
  (forall zeta psi Delta X', ckv psi Delta (ty_dsubst zeta A) X' ->
     ckan_line psi Delta l (ty_dsubst zeta A) X') ->
  ckv phi Gamma A A' ->
  forall zeta, ckan_line (map (csubst zeta) phi) (map (ty_dsubst zeta) Gamma) l
    (ty_dsubst zeta (TPath (ty_dshift A) a0 a1)) (ty_dsubst zeta (TPath (ty_dshift A') a0' a1')).
Proof.
  intros IA K zeta; cbn [ty_dsubst]; apply ckan_line_path.
  rewrite Loquat.CartesianInterval_Conj.Stability.cshift_ctx_dsubst, ContextLaws.dshift_ctx_dsubst.
  unfold ty_dshift; rewrite !SyntaxLaws.ty_dsubst_comp.
  apply IA; rewrite <- !SyntaxLaws.ty_dsubst_comp.
  apply ckv_dsubst, ckv_dsubst; exact (ckv_dsubst A dshift phi Gamma A' K).
Qed.

(** * The predicate at every valid line *)

(** [ty_univ_free A]: no universe is among [A]'s type components. The
    clause at [com_u]'s codes is asked only at the universes. *)
Fixpoint ty_univ_free (A : ty) : bool :=
  match A with
  | TBool | TS1 | TEl _ | TNat | TEmpty | TUnit => true
  | TU _ => false
  | TPi A B | TSigma A B | TSum A B => ty_univ_free A && ty_univ_free B
  | TPath A _ _ | TId A _ _ => ty_univ_free A
  | TGlue _ T _ B => ty_univ_free T && ty_univ_free B
  end.

Lemma ty_univ_free_dsubst sigma A : ty_univ_free (ty_dsubst sigma A) = ty_univ_free A.
Proof. revert sigma; induction A; intros sigma; cbn [ty_dsubst ty_univ_free]; congruence. Qed.

(** A component with a universe is one of [A]'s. *)
Local Ltac univ_sub C :=
  let Hf := fresh in
  intros Hf; apply C; cbn [ty_univ_free]; rewrite ?ty_univ_free_dsubst in Hf; rewrite Hf;
  rewrite ?andb_false_r; reflexivity.

Theorem ckan_line_ckv_gen :
  forall A, (ty_univ_free A = false ->
             forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  forall phi Gamma l A', ckv phi Gamma A A' -> ckan_line phi Gamma l A A'.
Proof.
  intros A; induction A as [A IH] using ty_size_ind; intros C phi Gamma l A' HA.
  destruct A as [| A B | A B | A a0 a1 | a T f B | | j | t | | | | A B | A a0 a1];
    [| | | | | | | exact (ckan_line_ckv_el _ _ _ _ _ HA) | | | | |].
  5: { (* Glue types *)
    pose proof HA as (_ & K); cbn [ckv] in K.
    assert (IT : forall zeta psi Delta X', ckv psi Delta (ty_dsubst zeta T) X' ->
      forall m, ckan_line psi Delta m (ty_dsubst zeta T) X')
      by (intros; apply IH; [simpl; rewrite ty_size_dsubst; lia | univ_sub C | assumption]).
    assert (IB : forall zeta psi Delta X', ckv psi Delta (ty_dsubst zeta B) X' ->
      forall m, ckan_line psi Delta m (ty_dsubst zeta B) X')
      by (intros; apply IH; [simpl; rewrite ty_size_dsubst; lia | univ_sub C | assumption]).
    destruct (decide phi a) eqn:Ha.
    { apply (ckan_line_glue _ _ _ _ _ _ _ _ HA); [intros; apply IT; assumption | intros; apply IB; assumption
        | intros ? ? ? ? Ha'; rewrite Ha in Ha'; discriminate | intros ? Ha'; rewrite Ha in Ha'; discriminate]. }
    destruct (ty_head_at phi A') as [| | | | a' T' f' B' | | | t' | | | | |] eqn:Eh; try contradiction.
    - destruct K as (_ & _ & KT & KB & _).
      destruct (ckv_eq _ _ _ _ KT) as (_ & lT & HT); destruct (ckv_eq _ _ _ _ KB) as (_ & lB & HB).
      apply (ckan_line_cumu _ _ l (max l (max lT lB))); [lia |].
      apply (ckan_line_glue _ _ _ _ _ _ _ _ HA); [intros; apply IT; assumption | intros; apply IB; assumption | |].
      + intros a'' T'' f'' B'' _ Eh'; rewrite Eh in Eh'; injection Eh' as <- <- <- <-.
        split; [apply (csem_ty_lvl_cumu _ _ lT) | apply (csem_ty_lvl_cumu _ _ lB)]; first [lia | assumption].
      + intros t' _ Eh'; rewrite Eh in Eh'; discriminate.
    - exact (ckan_line_head_el _ _ _ _ _ _ Eh (proj2 (proj2 (proj2 K)))). }
  all: destruct HA as (HS & K); cbn [ckv] in K;
    destruct (ty_head_at phi A') as [| A1 B1 | A1 B1 | A1 a0' a1' | ? ? ? ? | | j' | t' | | | | A1 B1 | A1 a0' a1']
      eqn:Eh;
    try contradiction; try (apply ckan_line_head_r; rewrite Eh).
  - apply ckan_line_bool.
  - exact (ckan_line_head_el _ _ _ _ (TEl t') t' eq_refl K).
  - (* Π types *)
    destruct K as (KA & KB); pose proof (ckv_eq _ _ _ _ KA) as EA.
    apply ckan_line_pi; [exact (proj1 EA) | |].
    + apply IH; [simpl; rewrite ty_size_dsubst; lia | univ_sub C | apply ckv_dsubst, KA].
    + apply IH; [simpl; lia | univ_sub C | exact KB].
  - exact (ckan_line_head_el _ _ _ _ (TEl t') t' eq_refl (proj2 (proj2 K))).
  - (* Σ types *)
    destruct K as (KA & KB).
    apply ckan_line_sigma.
    + apply IH; [simpl; lia | univ_sub C | exact KA].
    + apply IH; [simpl; rewrite ty_size_dsubst; lia | univ_sub C | apply ckv_dsubst, KA].
    + apply IH; [simpl; lia | univ_sub C | exact KB].
  - exact (ckan_line_head_el _ _ _ _ (TEl t') t' eq_refl (proj2 (proj2 K))).
  - (* path types *)
    apply ckan_line_path, IH; [simpl; rewrite ty_size_dsubst; lia | univ_sub C | apply ckv_dsubst, K].
  - exact (ckan_line_head_el _ _ _ _ (TEl t') t' eq_refl (proj2 K)).
  - apply ckan_line_s1.
  - exact (ckan_line_head_el _ _ _ _ (TEl t') t' eq_refl K).
  - (* the universes *)
    apply ckan_line_univ_csv; [| apply cuniv_all_el | apply C; reflexivity].
    rewrite <- Eh; exact (csv_trans _ _ _ _ _ HS (csv_head _ _ _ (csv_wf_r _ _ _ _ HS))).
  - exact (ckan_line_head_el _ _ _ _ (TEl t') t' eq_refl K).
  - exact (ckan_line_head_el _ _ _ _ (TEl t') t' eq_refl K).
  - apply ckan_line_nat.
  - exact (ckan_line_head_el _ _ _ _ (TEl t') t' eq_refl K).
  - apply ckan_line_empty.
  - exact (ckan_line_head_el _ _ _ _ (TEl t') t' eq_refl K).
  - apply ckan_line_unit.
  - exact (ckan_line_head_el _ _ _ _ (TEl t') t' eq_refl (proj2 (proj2 K))).
  - (* sums *)
    destruct K as (KA & KB).
    apply ckan_line_sum; [exact (proj1 (ckv_eq _ _ _ _ KA)) | | | |]; intros zeta.
    + apply IH; [simpl; rewrite ty_size_dsubst; lia | univ_sub C | apply ckv_dsubst, KA].
    + apply IH; [simpl; rewrite ty_size_dsubst; lia | univ_sub C | apply ckv_dsubst, KB].
    + apply IH; [simpl; rewrite ty_size_dsubst; lia | univ_sub C | apply ckv_dsubst, (ckv_l _ _ _ _ KA)].
    + apply IH; [simpl; rewrite ty_size_dsubst; lia | univ_sub C | apply ckv_dsubst, (ckv_l _ _ _ _ KB)].
  - exact (ckan_line_head_el _ _ _ _ (TEl t') t' eq_refl (proj2 K)).
  - (* identity types *)
    assert (IA : forall zeta psi Delta X', ckv psi Delta (ty_dsubst zeta A) X' ->
      ckan_line psi Delta l (ty_dsubst zeta A) X')
      by (intros; apply IH; [simpl; rewrite ty_size_dsubst; lia | univ_sub C | assumption]).
    apply ckan_line_id; [exact (proj1 (ckv_eq _ _ _ _ K)) | |];
      apply (ckan_line_id_path _ _ _ _ _ _ _ _ _ IA); [exact K | exact (ckv_l _ _ _ _ K)].
Qed.

Corollary ckan_line_ckv :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  forall A phi Gamma l A', ckv phi Gamma A A' -> ckan_line phi Gamma l A A'.
Proof. intros C A; exact (ckan_line_ckv_gen A (fun _ => C)). Qed.

(** A valid pair whose left side has no universe is Kan along every
    line, with no hypothesis on [com_u]'s codes. *)
Corollary ckan_line_ckv_free A phi Gamma l A' : ty_univ_free A = true ->
  ckv phi Gamma A A' -> ckan_line phi Gamma l A A'.
Proof. intros Hf; apply ckan_line_ckv_gen; intros Hf'; rewrite Hf in Hf'; discriminate. Qed.
