(** C2-Plain's evaluation under renaming of term variables: the value
    of a term renamed by [ξ] is similar to the term's value under the
    environment read through [ξ], where similar readings are equal but
    for the types of their reflected neutrals, which may differ by a
    renaming that their environments undo; [unglue] and [if] preserve
    similarity, and readback of similar values at a type renamed alike
    is equal. So readback at a type weakened past a fresh variable is
    readback at the type, as readback of an open term of an equivalence
    needs (Evaluation.v's [readback_open]).

    Source: Written here, following C2's Similarity.v and EvalSimilar.v
    (CartesianGlue) for the fragment and for renamings only: C2-Plain's
    readings hold no closures, so similarity is C2's at neutrals,
    without its substitutions of dimensions, whose stages are compared
    pointwise. C2's files follow Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §3.5 (p. 26, footnote 8).

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.EvalStage, CartesianGlue_Plain.StageLaws,
    CartesianGlue.SyntaxLaws, CartesianGlue.ContextLaws,
    CartesianInterval.Faces, CartesianInterval.Decision, LibRen.Renamings,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.LibRen Require Import Renamings.
From Loquat.CartesianGlue_Plain Require Import EvalStage.
From Loquat.CartesianGlue_Plain Require Export StageLaws.
From Loquat.CartesianGlue Require Import SyntaxLaws ContextLaws.

(** * The relation *)

(** [rsim a b]: [a] is [b] but that the type of a reflected neutral of
    [a] may be renamed by [ξ], where [b]'s neutral has its environment
    read through [ξ]. *)
Fixpoint rsim (a b : rd) {struct a} : Prop :=
  match a with
  | RBot => b = RBot
  | RNf t => b = RNf t
  | RNe A rho delta e =>
      match b with
      | RNe A' rho' delta' e' =>
          e = e' /\ seq delta delta' /\ exists xi, A = ty_ren xi A' /\
            forall k sigma, rsim (rho (xi k) sigma) (rho' k sigma)
      | _ => False
      end
  | RGlue a1 => match b with RGlue b1 => rsim a1 b1 | _ => False end
  end.

Definition vsim (v v' : val) : Prop := forall sigma, rsim (v sigma) (v' sigma).

(** [env_sim ξ ρ ρ']: the environment [ρ] read through [ξ]. *)
Definition env_sim (xi : nat -> nat) (rho rho' : nat -> val) : Prop :=
  forall k, vsim (rho (xi k)) (rho' k).

Lemma rsim_refl a : rsim a a.
Proof.
  induction a as [t | A rho IH delta e | a IH |]; simpl; auto.
  split; [reflexivity | split; [intros i; reflexivity |]].
  exists (fun n => n); split; [symmetry; apply ty_ren_id | exact IH].
Qed.

Lemma vsim_refl v : vsim v v.
Proof. intros sigma; apply rsim_refl. Qed.

Lemma env_sim_venv xi tau rho rho' :
  env_sim xi rho rho' -> env_sim xi (venv tau rho) (venv tau rho').
Proof. intros H k sigma; apply H. Qed.

Lemma env_sim_econs xi v v' rho rho' :
  vsim v v' -> env_sim xi rho rho' -> env_sim (up_ren xi) (econs v rho) (econs v' rho').
Proof. intros Hv H [| k]; simpl; [exact Hv | apply H]. Qed.

(** An environment extended by a value, read through [S], is the
    environment. *)
Lemma env_sim_wk x rho : env_sim S (econs x rho) rho.
Proof. intros k; apply vsim_refl. Qed.

Lemma rsim_ren zeta a b : rsim a b -> rsim (rd_ren zeta a) (rd_ren zeta b).
Proof.
  revert b; induction a as [t | A rho IH delta e | a IH |]; intros b' H; simpl in *.
  - subst; reflexivity.
  - destruct b' as [| A' rho' delta' e' | |]; try contradiction; simpl.
    destruct H as (-> & Hd & xi & HA & Hr); split; [reflexivity | split; [exact Hd |]].
    exists xi; split; [exact HA |]; intros k sigma; apply IH, Hr.
  - destruct b'; try contradiction; apply IH, H.
  - subst; reflexivity.
Qed.

Lemma env_sim_renv zeta xi rho rho' :
  env_sim xi rho rho' -> env_sim xi (renv zeta rho) (renv zeta rho').
Proof. intros H k sigma; apply rsim_ren, H. Qed.

(** * Reflection, [unglue] and normal forms *)

Lemma rsim_reflect A xi rho rho' delta delta' e : env_sim xi rho rho' -> seq delta delta' ->
  rsim (rreflect (ty_ren xi A) rho delta e) (rreflect A rho' delta' e).
Proof.
  intros Hr Hd; induction A; simpl; try reflexivity.
  rewrite (csubst_seq _ _ c Hd); destruct (decide _ _); [exact IHA1 |].
  split; [reflexivity | split; [exact Hd |]]; exists xi; split; [reflexivity | exact Hr].
Qed.

Lemma vsim_reflect A xi rho rho' delta delta' e : env_sim xi rho rho' -> seq delta delta' ->
  vsim (vreflect (ty_ren xi A) rho delta e) (vreflect A rho' delta' e).
Proof.
  intros Hr Hd sigma; apply rsim_reflect;
    [apply env_sim_venv, Hr | apply dcomp_seq; [apply seq_refl | exact Hd]].
Qed.

Lemma rsim_unglue a b : rsim a b -> rsim (vunglue a) (vunglue b).
Proof.
  destruct a as [t | A rho delta e | a |]; intros H; simpl in H.
  - subst; reflexivity.
  - destruct b as [| A' rho' delta' e' | |]; try contradiction.
    destruct H as (<- & Hd & xi & -> & Hr).
    destruct A' as [| | | | c T f B]; try reflexivity; simpl.
    rewrite (csubst_seq _ _ c Hd); exact (rsim_reflect B xi _ _ _ _ _ Hr Hd).
  - destruct b; try contradiction; exact H.
  - subst; reflexivity.
Qed.

Lemma rnfo_sim a b : rsim a b -> rnfo a = rnfo b.
Proof. destruct a; intros H; simpl in H; try (subst; reflexivity); destruct b; easy. Qed.

Lemma ty_ren_S_up xi B : ty_ren S (ty_ren xi B) = ty_ren (up_ren xi) (ty_ren S B).
Proof. rewrite !ty_ren_comp; apply ty_ren_ext; intros n; reflexivity. Qed.

(** * The theorem *)

Theorem eval_sim n :
  (forall t xi rho rho' delta delta', env_sim xi rho rho' -> seq delta delta' ->
     vsim (eval n (tm_ren xi t) rho delta) (eval n t rho' delta')) /\
  (forall xi a e rho rho' delta delta' g g', env_sim xi rho rho' -> seq delta delta' ->
     vsim g g' -> vsim (vunglue_at n a (tm_ren xi e) rho delta g) (vunglue_at n a e rho' delta' g')) /\
  (forall C xi rho rho' delta delta' b b' w1 w1' w2 w2', env_sim xi rho rho' ->
     seq delta delta' -> vsim b b' -> vsim w1 w1' -> vsim w2 w2' ->
     rsim (vif n (ty_ren (up_ren xi) C) rho delta b w1 w2) (vif n C rho' delta' b' w1' w2')) /\
  (forall A xi rho rho' delta delta' v v', env_sim xi rho rho' -> seq delta delta' ->
     vsim v v' -> readback n (ty_ren xi A) rho delta v = readback n A rho' delta' v') /\
  (forall A B f xi rho rho' delta delta', env_sim xi rho rho' -> seq delta delta' ->
     readback_open n (ty_ren xi A) (ty_ren xi B) (tm_ren (up_ren xi) f) rho delta
     = readback_open n A B f rho' delta') /\
  (forall A xi rho rho' delta delta', env_sim xi rho rho' -> seq delta delta' ->
     readback_ty n (ty_ren xi A) rho delta = readback_ty n A rho' delta').
Proof.
  induction n as [| n IH].
  { repeat split; intros; simpl; try reflexivity; intros s; reflexivity. }
  destruct IH as (Hev & Hun & Hif & Hrb & Hro & Hrt).
  assert (Hsd : forall sigma delta delta', seq delta delta' ->
            seq (dcomp sigma delta) (dcomp sigma delta'))
    by (intros sigma d d' Hd; apply dcomp_seq; [apply seq_refl | exact Hd]).
  split; [| split; [| split; [| split; [| split]]]].
  - intros t xi rho rho' delta delta' Hr Hd;
      destruct t as [k | | | C u v1 v2 | t | t u | t u | t | t | t | t r | A r r' a t b | | a t b u | a t b | a f h];
      intros sigma; simpl; try reflexivity.
    + exact (Hr k sigma).
    + apply Hif; [apply env_sim_venv, Hr | apply Hsd, Hd | ..];
        intros s; apply (Hev _ xi _ _ _ _ Hr Hd).
    + rewrite (csubst_seq _ _ a (Hsd sigma _ _ Hd)); destruct (decide _ _);
        apply (Hev _ xi _ _ _ _ Hr Hd).
    + rewrite (csubst_seq _ _ a (Hsd sigma _ _ Hd)); destruct (decide _ _);
        apply (Hev _ xi _ _ _ _ Hr Hd).
    + exact (Hun _ _ _ _ _ _ _ _ _ Hr Hd (Hev _ xi _ _ _ _ Hr Hd) sigma).
  - intros xi a e rho rho' delta delta' g g' Hr Hd Hg sigma; simpl.
    rewrite (csubst_seq _ _ a (Hsd sigma _ _ Hd)).
    destruct (decide _ _); [| apply rsim_unglue, Hg].
    destruct e as [| | | | | | t1 t2 | | | | | | | | |]; try reflexivity.
    destruct t1; try reflexivity; simpl.
    apply (Hev _ (up_ren xi)); [| apply Hsd, Hd].
    apply env_sim_econs; [intros s; apply Hg | apply env_sim_venv, Hr].
  - intros C xi rho rho' delta delta' b b' w1 w1' w2 w2' Hr Hd Hb Hw1 Hw2; simpl.
    assert (Hs : env_sim xi (renv S rho) (renv S rho')) by (apply env_sim_renv, Hr).
    rewrite (Hrt C (up_ren xi) _ (econs vvar0 (renv S rho')) _ _
               (env_sim_econs _ _ _ _ _ (vsim_refl _) Hs) Hd),
      (Hrb C (up_ren xi) _ (econs vtrue rho') _ _ _ w1'
         (env_sim_econs _ _ _ _ _ (vsim_refl _) Hr) Hd Hw1),
      (Hrb C (up_ren xi) _ (econs vfalse rho') _ _ _ w2'
         (env_sim_econs _ _ _ _ _ (vsim_refl _) Hr) Hd Hw2).
    assert (Hneu : forall e,
      rsim (match readback_ty n C (econs vvar0 (renv S rho')) delta',
                  readback n C (econs vtrue rho') delta' w1',
                  readback n C (econs vfalse rho') delta' w2' with
            | Some C', Some v1, Some v2 =>
                rreflect (ty_ren (up_ren xi) C) (econs b rho) delta (tif C' e v1 v2)
            | _, _, _ => RBot end)
           (match readback_ty n C (econs vvar0 (renv S rho')) delta',
                  readback n C (econs vtrue rho') delta' w1',
                  readback n C (econs vfalse rho') delta' w2' with
            | Some C', Some v1, Some v2 => rreflect C (econs b' rho') delta' (tif C' e v1 v2)
            | _, _, _ => RBot end)).
    { intros e; destruct (readback_ty n C (econs vvar0 (renv S rho')) delta'),
        (readback n C (econs vtrue rho') delta' w1'),
        (readback n C (econs vfalse rho') delta' w2'); try reflexivity.
      apply rsim_reflect; [apply env_sim_econs; [exact Hb | exact Hr] | exact Hd]. }
    pose proof (Hb dvar) as Hb0; destruct (b dvar) as [e | | |]; simpl in Hb0.
    + rewrite Hb0; destruct e; try exact (Hneu _); [apply Hw1 | apply Hw2].
    + destruct (b' dvar); try contradiction; reflexivity.
    + destruct (b' dvar); try contradiction; reflexivity.
    + rewrite Hb0; reflexivity.
  - intros A xi rho rho' delta delta' v v' Hr Hd Hv;
      destruct A as [| A B | A B | A a0 a1 | a T f B]; simpl; try reflexivity.
    + apply rnfo_sim, Hv.
    + rewrite (csubst_seq _ _ a Hd); destruct (decide _ _); [apply Hrb; assumption |].
      rewrite (rbsys_ext
        (fun p => readback n (ty_ren xi T) (venv (face_mgu p) rho) (dcomp (face_mgu p) delta)
                    (vshift (face_mgu p) v))
        (fun p => readback n T (venv (face_mgu p) rho') (dcomp (face_mgu p) delta')
                    (vshift (face_mgu p) v')));
        [| intros p; apply Hrb; [apply env_sim_venv, Hr | apply Hsd, Hd | intros s; apply Hv]].
      rewrite (Hrb B xi _ _ _ _ _ _ Hr Hd (Hun _ _ _ _ _ _ _ _ _ Hr Hd Hv)); reflexivity.
  - intros A B f xi rho rho' delta delta' Hr Hd; simpl.
    assert (Hs : env_sim xi (renv S rho) (renv S rho')) by (apply env_sim_renv, Hr).
    assert (Hx : env_sim (up_ren xi)
                   (econs (vreflect (ty_ren xi A) (renv S rho) delta (var 0)) (renv S rho))
                   (econs (vreflect A (renv S rho') delta' (var 0)) (renv S rho')))
      by (apply env_sim_econs; [apply vsim_reflect; assumption | exact Hs]).
    rewrite ty_ren_S_up; exact (Hrb _ _ _ _ _ _ _ _ Hx Hd (Hev f _ _ _ _ _ Hx Hd)).
  - intros A xi rho rho' delta delta' Hr Hd;
      destruct A as [| A B | A B | A a0 a1 | a T f B]; simpl; try reflexivity.
    rewrite (csubst_seq _ _ a Hd); destruct (decide _ _); [apply Hrt; assumption |].
    destruct f as [| | | | | | f1 f2 | | | | | | | | |]; try reflexivity.
    destruct f1; try reflexivity; destruct f2; try reflexivity; simpl.
    rewrite (rbsys_ty_ext
      (fun p => readback_ty n (ty_ren xi T) (venv (face_mgu p) rho) (dcomp (face_mgu p) delta))
      (fun p => readback_ty n T (venv (face_mgu p) rho') (dcomp (face_mgu p) delta')));
      [| intros p; apply Hrt; [apply env_sim_venv, Hr | apply Hsd, Hd]].
    rewrite (rbsys_ext
      (fun p => readback_open n (ty_ren xi T) (ty_ren xi B) (tm_ren (up_ren xi) f1)
                  (venv (face_mgu p) rho) (dcomp (face_mgu p) delta))
      (fun p => readback_open n T B f1 (venv (face_mgu p) rho') (dcomp (face_mgu p) delta')));
      [| intros p; apply Hro; [apply env_sim_venv, Hr | apply Hsd, Hd]].
    rewrite (rbsys_ext
      (fun p => readback_open n (ty_ren xi B) (ty_ren xi T) (tm_ren (up_ren xi) f2)
                  (venv (face_mgu p) rho) (dcomp (face_mgu p) delta))
      (fun p => readback_open n B T f2 (venv (face_mgu p) rho') (dcomp (face_mgu p) delta')));
      [| intros p; apply Hro; [apply env_sim_venv, Hr | apply Hsd, Hd]].
    rewrite (Hrt B xi _ _ _ _ Hr Hd); reflexivity.
Qed.

(** Readback at a type weakened past a fresh variable is readback at
    the type. *)
Corollary readback_wk n B x rho delta v :
  readback n (ty_ren S B) (econs x rho) delta v = readback n B rho delta v.
Proof.
  exact (proj1 (proj2 (proj2 (proj2 (eval_sim n)))) B S (econs x rho) rho delta delta v v
           (env_sim_wk x rho) (seq_refl _) (vsim_refl _)).
Qed.
