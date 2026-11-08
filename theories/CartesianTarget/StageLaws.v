(** Readings of C5 that read pointwise equal stages alike: a relation
    [rrel] on readings whose closures, codes and reflected neutrals hold
    environments, and whose stuck compositions in the circle hold a
    tube and a base, that read pointwise equal stages alike, with the
    relations [vrel] and [erel] it induces on values and environments,
    partial equivalences contained in [req] and preserved by renaming,
    the lift of a code, the successor, the components of an injection
    and of an element of an identity type, and the stuck compositions
    at [bool], the natural numbers and the empty type.

    Source: Written here, following C4's StageLaws.v
    (CartesianUniverses), with the clauses of C5's injections and
    elements of identity types, which compare cofibrations as written,
    and the systems of a stuck composition over clauses.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianTarget Require Export RenLaws.

(** * The relations *)

(** [rrel a b]: [a] and [b] are the same reading, and the environments
    of their closures and neutrals read pointwise equal stages alike. *)
Fixpoint rrel (a b : rd) {struct a} : Prop :=
  match a with
  | RNf t => b = RNf t
  | RNe A rho delta e =>
      match b with
      | RNe A' rho' delta' e' =>
          A = A' /\ seq delta delta' /\ e = e' /\
          forall k sigma sigma', seq sigma sigma' -> rrel (rho k sigma) (rho' k sigma')
      | _ => False
      end
  | RLam t rho delta =>
      match b with
      | RLam t' rho' delta' =>
          t = t' /\ seq delta delta' /\
          forall k sigma sigma', seq sigma sigma' -> rrel (rho k sigma) (rho' k sigma')
      | _ => False
      end
  | RPair a1 a2 => match b with RPair b1 b2 => rrel a1 b1 /\ rrel a2 b2 | _ => False end
  | RPath f => match b with RPath g => forall r, rrel (f r) (g r) | _ => False end
  | RGlue a1 => match b with RGlue b1 => rrel a1 b1 | _ => False end
  | RHcom r r' a t u =>
      match b with
      | RHcom r2 r2' a2 t2 u2 =>
          r = r2 /\ r' = r2' /\ a = a2 /\
          (forall sigma sigma', seq sigma sigma' -> rrel (t sigma) (t2 sigma')) /\
          forall sigma sigma', seq sigma sigma' -> rrel (u sigma) (u2 sigma')
      | _ => False
      end
  | RCode A rho delta =>
      match b with
      | RCode A' rho' delta' =>
          A = A' /\ seq delta delta' /\
          forall k sigma sigma', seq sigma sigma' -> rrel (rho k sigma) (rho' k sigma')
      | _ => False
      end
  | RInl a1 => match b with RInl b1 => rrel a1 b1 | _ => False end
  | RInr a1 => match b with RInr b1 => rrel a1 b1 | _ => False end
  | RIdPair c a1 => match b with RIdPair c' b1 => c = c' /\ rrel a1 b1 | _ => False end
  | RBot => b = RBot
  end.

Definition vrel (v w : val) : Prop :=
  forall sigma sigma', seq sigma sigma' -> rrel (v sigma) (w sigma').
Definition erel (rho rho' : nat -> val) : Prop := forall k, vrel (rho k) (rho' k).

(** * A partial equivalence within [req] *)

Lemma rrel_sym a b : rrel a b -> rrel b a.
Proof.
  revert b; induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' ca t IHt u IHu
                   | A rho IH delta | a IH | a IH | c a IH |];
    intros b H; destruct b; simpl in *; try contradiction; try discriminate.
  - injection H as ->; reflexivity.
  - destruct H as (-> & Hd & -> & H); repeat split; [apply seq_sym, Hd |].
    intros k sigma sigma' Hs; apply IH, H, seq_sym, Hs.
  - destruct H as (-> & Hd & H); repeat split; [apply seq_sym, Hd |].
    intros k sigma sigma' Hs; apply IH, H, seq_sym, Hs.
  - destruct H; split; auto.
  - intros x; apply IH, H.
  - apply IH, H.
  - destruct H as (-> & -> & -> & Ht & Hu); repeat split; intros s s' Hs;
      [apply IHt, Ht | apply IHu, Hu]; apply seq_sym, Hs.
  - destruct H as (-> & Hd & H); repeat split; [apply seq_sym, Hd |].
    intros k sigma sigma' Hs; apply IH, H, seq_sym, Hs.
  - apply IH, H.
  - apply IH, H.
  - destruct H as (-> & H); split; [reflexivity | apply IH, H].
  - reflexivity.
Qed.

Lemma rrel_trans a b c : rrel a b -> rrel b c -> rrel a c.
Proof.
  revert b c;
    induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' ca t IHt u IHu
                   | A rho IH delta | a IH | a IH | c0 a IH |];
    intros b c Hab Hbc; destruct b; simpl in *; try contradiction; try discriminate.
  - injection Hab as ->; exact Hbc.
  - destruct c; try contradiction.
    destruct Hab as (-> & Hd1 & -> & H1), Hbc as (-> & Hd2 & -> & H2).
    repeat split; [intros i; now rewrite Hd1 |].
    intros k sigma sigma' Hs; apply (IH _ _ _ _ (H1 _ _ _ (seq_refl sigma)) (H2 _ _ _ Hs)).
  - destruct c; try contradiction.
    destruct Hab as (-> & Hd1 & H1), Hbc as (-> & Hd2 & H2).
    repeat split; [intros i; now rewrite Hd1 |].
    intros k sigma sigma' Hs; apply (IH _ _ _ _ (H1 _ _ _ (seq_refl sigma)) (H2 _ _ _ Hs)).
  - destruct c; try contradiction; destruct Hab, Hbc; split; eauto.
  - destruct c; try contradiction; intros x; eauto.
  - destruct c; try contradiction; eauto.
  - destruct c; try contradiction.
    destruct Hab as (-> & -> & -> & Ht1 & Hu1), Hbc as (-> & -> & -> & Ht2 & Hu2).
    repeat split; intros s s' Hs;
      [apply (IHt _ _ _ (Ht1 _ _ (seq_refl s)) (Ht2 _ _ Hs))
      | apply (IHu _ _ _ (Hu1 _ _ (seq_refl s)) (Hu2 _ _ Hs))].
  - destruct c; try contradiction.
    destruct Hab as (-> & Hd1 & H1), Hbc as (-> & Hd2 & H2).
    repeat split; [intros i; now rewrite Hd1 |].
    intros k sigma sigma' Hs; apply (IH _ _ _ _ (H1 _ _ _ (seq_refl sigma)) (H2 _ _ _ Hs)).
  - destruct c; try contradiction; eauto.
  - destruct c; try contradiction; eauto.
  - destruct c; try contradiction.
    destruct Hab as (-> & H1), Hbc as (-> & H2); split; [reflexivity | eauto].
  - subst; reflexivity.
Qed.

Lemma rrel_req a b : rrel a b -> req a b.
Proof.
  revert b; induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' ca t IHt u IHu
                   | A rho IH delta | a IH | a IH | c a IH |];
    intros b H; destruct b; simpl in *; try contradiction; try discriminate.
  - injection H as ->; apply req_refl.
  - destruct H as (-> & Hd & -> & H); apply req_ne; [| exact Hd].
    intros k sigma; apply IH, H, seq_refl.
  - destruct H as (-> & Hd & H); apply req_lam; [| exact Hd].
    intros k sigma; apply IH, H, seq_refl.
  - destruct H; apply req_pair; auto.
  - apply req_path; intros x; apply IH, H.
  - apply req_glue, IH, H.
  - destruct H as (-> & -> & -> & Ht & Hu); apply req_hcom; intros s;
      [apply IHt, Ht | apply IHu, Hu]; apply seq_refl.
  - destruct H as (-> & Hd & H); apply req_code; [| exact Hd].
    intros k sigma; apply IH, H, seq_refl.
  - apply req_inl, IH, H.
  - apply req_inr, IH, H.
  - destruct H as (-> & H); apply req_idpair, IH, H.
  - apply req_refl.
Qed.

Lemma rrel_ren xi a b : rrel a b -> rrel (rd_ren xi a) (rd_ren xi b).
Proof.
  revert b; induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' ca t IHt u IHu
                   | A rho IH delta | a IH | a IH | c a IH |];
    intros b H; destruct b; simpl in *; try contradiction; try discriminate.
  - injection H as ->; reflexivity.
  - destruct H as (-> & Hd & -> & H); repeat split; [exact Hd |].
    intros k sigma sigma' Hs; apply IH, H, Hs.
  - destruct H as (-> & Hd & H); repeat split; [exact Hd |].
    intros k sigma sigma' Hs; apply IH, H, Hs.
  - destruct H; split; auto.
  - intros x; apply IH, H.
  - apply IH, H.
  - destruct H as (-> & -> & -> & Ht & Hu); repeat split; intros s s' Hs;
      [apply IHt, Ht | apply IHu, Hu]; exact Hs.
  - destruct H as (-> & Hd & H); repeat split; [exact Hd |].
    intros k sigma sigma' Hs; apply IH, H, Hs.
  - apply IH, H.
  - apply IH, H.
  - destruct H as (-> & H); split; [reflexivity | apply IH, H].
  - reflexivity.
Qed.

Lemma rnfo_rrel a b : rrel a b -> rnfo a = rnfo b.
Proof. intros H; apply rnfo_req, rrel_req, H. Qed.

(** * Stages, values and environments *)

Lemma vrel_shift v w sigma sigma' :
  vrel v w -> seq sigma sigma' -> vrel (vshift sigma v) (vshift sigma' w).
Proof. intros H Hs k k' Hk; apply H, dcomp_seq; assumption. Qed.

Lemma erel_venv rho rho' sigma sigma' :
  erel rho rho' -> seq sigma sigma' -> erel (venv sigma rho) (venv sigma' rho').
Proof. intros H Hs k; apply vrel_shift; [apply H | exact Hs]. Qed.

Lemma erel_venv_id rho : erel rho rho -> erel (venv dvar rho) rho.
Proof. intros H k s s' Hs; apply H, Hs. Qed.

Lemma erel_econs v v' rho rho' :
  vrel v v' -> erel rho rho' -> erel (econs v rho) (econs v' rho').
Proof. intros Hv H [| k]; simpl; auto. Qed.

Lemma vrel_ren xi v w : vrel v w -> vrel (vren xi v) (vren xi w).
Proof. intros H sigma sigma' Hs; apply rrel_ren, H, Hs. Qed.

Lemma erel_renv xi rho rho' : erel rho rho' -> erel (renv xi rho) (renv xi rho').
Proof. intros H k; apply vrel_ren, H. Qed.

Lemma vrel_nf t : vrel (fun _ => RNf t) (fun _ => RNf t).
Proof. intros sigma sigma' _; reflexivity. Qed.

Lemma vrel_loop0 : vrel vloop0 vloop0.
Proof. intros sigma sigma' Hs; unfold vloop0; rewrite (Hs 0); destruct (sigma' 0); reflexivity. Qed.

(** A tube read as a path, as [s1ind] on a stuck composition and the
    compositions of payloads read it. *)
Lemma vrel_tube t t' : vrel t t' -> vrel (vtube t) (vtube t').
Proof. intros H sigma sigma' Hs x; apply H, dscons_seq, Hs. Qed.

(** * Components *)

Lemma rrel_succ a b : rrel a b -> rrel (rsucc a) (rsucc b).
Proof.
  destruct a; intros H; destruct b; simpl in H; try contradiction; try discriminate;
    simpl; reflexivity || (injection H as ->; reflexivity).
Qed.

Lemma vrel_pred x x' : vrel x x' -> vrel (vpred x) (vpred x').
Proof.
  intros H sigma sigma' Hs; unfold vpred; pose proof (H _ _ Hs) as H0.
  destruct (x sigma); destruct (x' sigma'); simpl in H0; try contradiction; try discriminate;
    try reflexivity.
  injection H0 as ->; destruct t; reflexivity.
Qed.

Lemma vrel_out x x' : vrel x x' -> vrel (vout x) (vout x').
Proof.
  intros H sigma sigma' Hs; unfold vout; pose proof (H _ _ Hs) as H0.
  destruct (x sigma); destruct (x' sigma'); simpl in H0; try contradiction; try discriminate;
    first [reflexivity | exact H0].
Qed.

Lemma vrel_idpath x x' : vrel x x' -> vrel (vidpath x) (vidpath x').
Proof.
  intros H sigma sigma' Hs; unfold vidpath; pose proof (H _ _ Hs) as H0.
  destruct (x sigma); destruct (x' sigma'); simpl in H0; try contradiction; try discriminate;
    first [reflexivity | apply H0].
Qed.

(** * Matching on readbacks *)

Lemma rrel_match1 {X} (a a' : option X) f f' :
  a = a' -> (forall x, rrel (f x) (f' x)) ->
  rrel (match a with Some x => f x | None => RBot end)
       (match a' with Some x => f' x | None => RBot end).
Proof. intros -> Hf; destruct a'; first [apply Hf | reflexivity]. Qed.

Lemma rrel_match2 {X Y} (a a' : option X) (b b' : option Y) f f' :
  a = a' -> b = b' -> (forall x y, rrel (f x y) (f' x y)) ->
  rrel (match a, b with Some x, Some y => f x y | _, _ => RBot end)
       (match a', b' with Some x, Some y => f' x y | _, _ => RBot end).
Proof. intros -> -> Hf; destruct a', b'; first [apply Hf | reflexivity]. Qed.

Lemma rrel_match3 {X Y Z} (a a' : option X) (b b' : option Y) (c c' : option Z) f f' :
  a = a' -> b = b' -> c = c' -> (forall x y z, rrel (f x y z) (f' x y z)) ->
  rrel (match a, b, c with Some x, Some y, Some z => f x y z | _, _, _ => RBot end)
       (match a', b', c' with Some x, Some y, Some z => f' x y z | _, _, _ => RBot end).
Proof. intros -> -> -> Hf; destruct a', b', c'; first [apply Hf | reflexivity]. Qed.

Lemma rrel_match4 {X Y Z W} (a a' : option X) (b b' : option Y) (c c' : option Z)
  (d d' : option W) f f' :
  a = a' -> b = b' -> c = c' -> d = d' -> (forall x y z w, rrel (f x y z w) (f' x y z w)) ->
  rrel (match a, b, c, d with Some x, Some y, Some z, Some w => f x y z w | _, _, _, _ => RBot end)
       (match a', b', c', d' with Some x, Some y, Some z, Some w => f' x y z w | _, _, _, _ => RBot end).
Proof. intros -> -> -> -> Hf; destruct a', b', c', d'; first [apply Hf | reflexivity]. Qed.

Lemma rrel_match5 {X Y Z W V} (a a' : option X) (b b' : option Y) (c c' : option Z)
  (d d' : option W) (e e' : option V) f f' :
  a = a' -> b = b' -> c = c' -> d = d' -> e = e' ->
  (forall x y z w v, rrel (f x y z w v) (f' x y z w v)) ->
  rrel (match a, b, c, d, e with
        | Some x, Some y, Some z, Some w, Some v => f x y z w v | _, _, _, _, _ => RBot end)
       (match a', b', c', d', e' with
        | Some x, Some y, Some z, Some w, Some v => f' x y z w v | _, _, _, _, _ => RBot end).
Proof. intros -> -> -> -> -> Hf; destruct a', b', c', d', e'; first [apply Hf | reflexivity]. Qed.

(** * Clauses of a composition *)

Lemma clauses_forall_rrel Cs T T' p :
  vrel T T' -> (forall a b, rrel a b -> p a = p b) ->
  clauses_forall Cs T p = clauses_forall Cs T' p.
Proof.
  intros H Hp; unfold clauses_forall; induction Cs as [| C Cs IH]; simpl; [reflexivity |].
  rewrite IH; destruct (clause_ok C); [| reflexivity].
  rewrite (Hp _ _ (H _ _ (seq_refl _))); reflexivity.
Qed.

Lemma is_rinl_rrel a b : rrel a b -> is_rinl a = is_rinl b.
Proof. destruct a; intros H; destruct b; simpl in H; try contradiction; try discriminate; reflexivity. Qed.

Lemma is_rinr_rrel a b : rrel a b -> is_rinr a = is_rinr b.
Proof. destruct a; intros H; destruct b; simpl in H; try contradiction; try discriminate; reflexivity. Qed.

Lemma is_ridpair_rrel a b : rrel a b -> is_ridpair a = is_ridpair b.
Proof. destruct a; intros H; destruct b; simpl in H; try contradiction; try discriminate; reflexivity. Qed.

Lemma vidcof_rrel r r' Cs T T' cb :
  vrel T T' -> vidcof r r' Cs T cb = vidcof r r' Cs T' cb.
Proof.
  intros H; unfold vidcof; induction Cs as [| C Cs IH]; simpl; [reflexivity |].
  rewrite IH; destruct (clause_ok C); [| reflexivity].
  pose proof (H (dcomp dvar (face_mgu C)) _ (seq_refl _)) as H0.
  destruct (T _); destruct (T' _); simpl in H0; try contradiction; try discriminate;
    try reflexivity.
  destruct H0 as (-> & _); reflexivity.
Qed.

(** * Codes and compositions at [bool], [nat] and the empty type *)

(** A neutral read alike under environments and stages related. *)
Lemma rrel_ne A rho rho' delta delta' e :
  erel rho rho' -> seq delta delta' -> rrel (RNe A rho delta e) (RNe A rho' delta' e).
Proof. intros H Hd; simpl; repeat split; [exact Hd | intros k; apply H]. Qed.

Lemma rrel_lift a b : rrel a b -> rrel (rlift a) (rlift b).
Proof.
  destruct a; intros H; destruct b; simpl in H; try contradiction; try discriminate;
    simpl; try exact H; try reflexivity; [injection H as ->; reflexivity |].
  destruct H as (-> & H); split; [reflexivity | exact H].
Qed.

Lemma vrel_code A rho rho' delta delta' :
  erel rho rho' -> seq delta delta' -> vrel (vcode A rho delta) (vcode A rho' delta').
Proof.
  intros H Hd sigma sigma' Hs; simpl; repeat split;
    [apply dcomp_seq; assumption | apply erel_venv; assumption].
Qed.

Lemma rrel_opt_rd o : rrel (opt_rd o) (opt_rd o).
Proof. destruct o; reflexivity. Qed.

Lemma rrel_stuck r r' a t t' b b' :
  vrel t t' -> rrel b b' -> rrel (rstuck r r' a t b) (rstuck r r' a t' b').
Proof.
  intros Ht Hb; unfold rstuck; cbv zeta; rewrite (rnfo_rrel _ _ Hb).
  destruct (rnfo b') as [bn |]; [| reflexivity].
  assert (E : forall C, In C (nf (cshift (ccanon a))) ->
            rnfo (t (face_mgu C)) = rnfo (t' (face_mgu C)))
    by (intros C _; apply rnfo_rrel, Ht, seq_refl).
  rewrite (sys_forall_ext _ _ _ _ E), (rcom_stuck_ext _ _ _ _ _ _ _ E).
  destruct (_ && _); [reflexivity | apply rrel_opt_rd].
Qed.

Lemma rrel_stuck_nat r r' a t t' b b' :
  vrel t t' -> rrel b b' -> rrel (rstuck_nat r r' a t b) (rstuck_nat r r' a t' b').
Proof.
  intros Ht Hb; unfold rstuck_nat; rewrite (rnfo_rrel _ _ Hb).
  destruct (rnfo b') as [bn |]; [| reflexivity].
  rewrite (rcom_nat_ext r r' a _ (fun C => rnfo (t' (face_mgu C))) bn);
    [apply rrel_opt_rd | intros C; apply rnfo_rrel, Ht, seq_refl].
Qed.

Lemma rrel_stuck_empty r r' a t t' b b' :
  vrel t t' -> rrel b b' -> rrel (rstuck_empty r r' a t b) (rstuck_empty r r' a t' b').
Proof.
  intros Ht Hb; unfold rstuck_empty; rewrite (rnfo_rrel _ _ Hb).
  destruct (rnfo b') as [bn |]; [| reflexivity].
  rewrite (rcom_stuck_ext _ _ _ _ _ (fun C => rnfo (t' (face_mgu C))));
    [apply rrel_opt_rd | intros C _; apply rnfo_rrel, Ht, seq_refl].
Qed.
