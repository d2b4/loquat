(** An order on C5's readings in which the out-of-fuel reading [RBot]
    is least, and the monotonicity in it of renaming, of the lift of a
    code, of the projections of the new readings, and of the
    compositions of DomainCom.v, with their systems over clauses.

    Source: Written here, following C4's FuelOrder.v
    (CartesianUniverses), whose order this file keeps. Departures for
    C5: the readings [RInl], [RInr] and [RIdPair]; systems over the
    clauses of a canonical cofibration, and a stuck composition that
    tests its branches ([rcom_nat]), so a branch out of fuel leaves the
    composition out of fuel ([sys_forall_gap]).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import SyntaxLaws.
From Loquat.CartesianTarget Require Export DomainCom.

(** * The order *)

(** [rle a b]: [b] is [a] with some of its [RBot] readings defined,
    and stages compared pointwise. *)
Fixpoint rle (a b : rd) {struct a} : Prop :=
  match a with
  | RBot => True
  | RNf t => b = RNf t
  | RNe A rho delta e =>
      match b with
      | RNe A' rho' delta' e' =>
          A = A' /\ (forall i, delta i = delta' i) /\ e = e' /\ forall k sigma, rle (rho k sigma) (rho' k sigma)
      | _ => False
      end
  | RLam t rho delta =>
      match b with
      | RLam t' rho' delta' =>
          t = t' /\ (forall i, delta i = delta' i) /\ forall k sigma, rle (rho k sigma) (rho' k sigma)
      | _ => False
      end
  | RPair a1 a2 => match b with RPair b1 b2 => rle a1 b1 /\ rle a2 b2 | _ => False end
  | RPath f => match b with RPath g => forall r, rle (f r) (g r) | _ => False end
  | RGlue a1 => match b with RGlue b1 => rle a1 b1 | _ => False end
  | RHcom r r' a t u =>
      match b with
      | RHcom r2 r2' a2 t2 u2 =>
          r = r2 /\ r' = r2' /\ a = a2 /\ (forall sigma, rle (t sigma) (t2 sigma)) /\
          forall sigma, rle (u sigma) (u2 sigma)
      | _ => False
      end
  | RCode A rho delta =>
      match b with
      | RCode A' rho' delta' =>
          A = A' /\ (forall i, delta i = delta' i) /\ forall k sigma, rle (rho k sigma) (rho' k sigma)
      | _ => False
      end
  | RInl a1 => match b with RInl b1 => rle a1 b1 | _ => False end
  | RInr a1 => match b with RInr b1 => rle a1 b1 | _ => False end
  | RIdPair c a1 => match b with RIdPair c' b1 => c = c' /\ rle a1 b1 | _ => False end
  end.

Definition vle (v v' : val) : Prop := forall sigma, rle (v sigma) (v' sigma).
Definition env_le (rho rho' : nat -> val) : Prop := forall k, vle (rho k) (rho' k).

Lemma rle_refl a : rle a a.
Proof. induction a; simpl; auto. Qed.

Lemma vle_refl v : vle v v.
Proof. intros sigma; apply rle_refl. Qed.

Lemma env_le_refl rho : env_le rho rho.
Proof. intros k; apply vle_refl. Qed.

Lemma vle_shift tau v v' : vle v v' -> vle (vshift tau v) (vshift tau v').
Proof. intros H sigma; apply H. Qed.

Lemma vle_vtube t t' : vle t t' -> vle (vtube t) (vtube t').
Proof. intros H s; cbn; intros s'; apply H. Qed.

Lemma env_le_venv tau rho rho' : env_le rho rho' -> env_le (venv tau rho) (venv tau rho').
Proof. intros H k sigma; apply H. Qed.

Lemma env_le_econs v v' rho rho' :
  vle v v' -> env_le rho rho' -> env_le (econs v rho) (econs v' rho').
Proof. intros Hv H [|k]; simpl; auto. Qed.

(** A neutral, or a closure, read alike under environments and stages
    below each other. *)
Lemma rle_ne A rho rho' delta delta' e :
  env_le rho rho' -> seq delta delta' -> rle (RNe A rho delta e) (RNe A rho' delta' e).
Proof. intros H Hd; simpl; repeat split; [exact Hd | apply H]. Qed.

Lemma rle_ren xi a b : rle a b -> rle (rd_ren xi a) (rd_ren xi b).
Proof.
  revert b;
    induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH
                   | r r' a t IHt u IHu | A rho IH delta | a IH | a IH | c a IH |];
    intros b' Hle; simpl in *.
  - subst; reflexivity.
  - destruct b'; try contradiction; destruct Hle as (-> & Hd & -> & Hle); simpl; auto.
  - destruct b'; try contradiction; destruct Hle as (-> & Hd & Hle); simpl; auto.
  - destruct b'; try contradiction; destruct Hle; simpl; auto.
  - destruct b'; try contradiction; simpl; auto.
  - destruct b'; try contradiction; simpl; auto.
  - destruct b'; try contradiction; destruct Hle as (-> & -> & -> & Ht & Hu); simpl.
    repeat split; intros sigma; [apply IHt, Ht | apply IHu, Hu].
  - destruct b'; try contradiction; destruct Hle as (-> & Hd & Hle); simpl; auto.
  - destruct b'; try contradiction; simpl; auto.
  - destruct b'; try contradiction; simpl; auto.
  - destruct b'; try contradiction; destruct Hle as (-> & Hle); simpl; auto.
  - exact I.
Qed.

Lemma env_le_renv xi rho rho' : env_le rho rho' -> env_le (renv xi rho) (renv xi rho').
Proof. intros H k sigma; apply rle_ren, H. Qed.

Lemma vle_ren xi v v' : vle v v' -> vle (vren xi v) (vren xi v').
Proof. intros H sigma; apply rle_ren, H. Qed.

(** * Codes *)

Lemma rle_lift a b : rle a b -> rle (rlift a) (rlift b).
Proof.
  destruct a; simpl; intros H; try (subst; simpl; reflexivity); auto;
    destruct b; try contradiction; simpl; auto.
  destruct H as (-> & H); split; [reflexivity | exact H].
Qed.

Lemma vle_code A rho rho' delta delta' :
  env_le rho rho' -> seq delta delta' -> vle (vcode A rho delta) (vcode A rho' delta').
Proof.
  intros H Hd sigma; simpl; repeat split;
    [exact (dcomp_seq _ _ _ _ (seq_refl _) Hd) | apply env_le_venv, H].
Qed.

(** * Successors and the parts of readings *)

Lemma rle_succ a b : rle a b -> rle (rsucc a) (rsucc b).
Proof.
  destruct a; intros H; simpl in H;
    first [exact I | subst; apply rle_refl | destruct b; try contradiction; apply rle_refl].
Qed.

Lemma vle_pred x x' : vle x x' -> vle (vpred x) (vpred x').
Proof.
  intros H sigma; unfold vpred; specialize (H sigma); destruct (x sigma); simpl in H;
    first [exact I | rewrite H; destruct t; apply rle_refl
          | destruct (x' sigma); try contradiction; apply rle_refl].
Qed.

Lemma vle_out x x' : vle x x' -> vle (vout x) (vout x').
Proof.
  intros H sigma; unfold vout; specialize (H sigma); destruct (x sigma); simpl in H;
    first [exact I | rewrite H; apply rle_refl
          | destruct (x' sigma); try contradiction; first [exact H | apply rle_refl]].
Qed.

Lemma vle_idpath x x' : vle x x' -> vle (vidpath x) (vidpath x').
Proof.
  intros H sigma; unfold vidpath; specialize (H sigma); destruct (x sigma); simpl in H;
    first [exact I | rewrite H; apply rle_refl
          | destruct (x' sigma); try contradiction; first [apply H | apply rle_refl]].
Qed.

(** * Options found from readings *)

(** [ole a b]: whatever [a] finds, [b] finds. *)
Definition ole {X} (a b : option X) : Prop := forall x, a = Some x -> b = Some x.

Lemma rle_opt_rd o o' : ole o o' -> rle (opt_rd o) (opt_rd o').
Proof. destruct o as [t |]; simpl; intros H; [rewrite (H t eq_refl); reflexivity | exact I]. Qed.

Section OptOleMatch.
  Variables (R : rd -> rd -> Prop) (HR : forall b, R RBot b).

  Lemma opt_ole_match1 {X} (a a' : option X) f f' :
    ole a a' -> (forall x, R (f x) (f' x)) ->
    R (match a with Some x => f x | None => RBot end)
      (match a' with Some x => f' x | None => RBot end).
  Proof. intros Ha Hf; destruct a as [x |]; [rewrite (Ha x eq_refl); apply Hf | apply HR]. Qed.

  Lemma opt_ole_match2 {X Y} (a a' : option X) (b b' : option Y) f f' :
    ole a a' -> ole b b' -> (forall x y, R (f x y) (f' x y)) ->
    R (match a, b with Some x, Some y => f x y | _, _ => RBot end)
      (match a', b' with Some x, Some y => f' x y | _, _ => RBot end).
  Proof.
    intros Ha Hb Hf; destruct a as [x |]; [| apply HR]; destruct b as [y |]; [| apply HR].
    rewrite (Ha x eq_refl), (Hb y eq_refl); apply Hf.
  Qed.

  Lemma opt_ole_match3 {X Y Z} (a a' : option X) (b b' : option Y) (c c' : option Z) f f' :
    ole a a' -> ole b b' -> ole c c' -> (forall x y z, R (f x y z) (f' x y z)) ->
    R (match a, b, c with Some x, Some y, Some z => f x y z | _, _, _ => RBot end)
      (match a', b', c' with Some x, Some y, Some z => f' x y z | _, _, _ => RBot end).
  Proof.
    intros Ha Hb Hc Hf; destruct a as [x |]; [| apply HR]; destruct b as [y |]; [| apply HR];
      destruct c as [z |]; [| apply HR].
    rewrite (Ha x eq_refl), (Hb y eq_refl), (Hc z eq_refl); apply Hf.
  Qed.

  Lemma opt_ole_match4 {X Y Z W} (a a' : option X) (b b' : option Y) (c c' : option Z)
    (d d' : option W) f f' :
    ole a a' -> ole b b' -> ole c c' -> ole d d' ->
    (forall x y z w, R (f x y z w) (f' x y z w)) ->
    R (match a, b, c, d with Some x, Some y, Some z, Some w => f x y z w | _, _, _, _ => RBot end)
      (match a', b', c', d' with Some x, Some y, Some z, Some w => f' x y z w | _, _, _, _ => RBot end).
  Proof.
    intros Ha Hb Hc Hd Hf; destruct a as [x |]; [| apply HR]; destruct b as [y |]; [| apply HR];
      destruct c as [z |]; [| apply HR]; destruct d as [w |]; [| apply HR].
    rewrite (Ha x eq_refl), (Hb y eq_refl), (Hc z eq_refl), (Hd w eq_refl); apply Hf.
  Qed.

  Lemma opt_ole_match5 {X Y Z W V} (a a' : option X) (b b' : option Y) (c c' : option Z)
    (d d' : option W) (e e' : option V) f f' :
    ole a a' -> ole b b' -> ole c c' -> ole d d' -> ole e e' ->
    (forall x y z w v, R (f x y z w v) (f' x y z w v)) ->
    R (match a, b, c, d, e with
         | Some x, Some y, Some z, Some w, Some v => f x y z w v | _, _, _, _, _ => RBot end)
      (match a', b', c', d', e' with
       | Some x, Some y, Some z, Some w, Some v => f' x y z w v | _, _, _, _, _ => RBot end).
  Proof.
    intros Ha Hb Hc Hd He Hf; destruct a as [x |]; [| apply HR]; destruct b as [y |]; [| apply HR];
      destruct c as [z |]; [| apply HR]; destruct d as [w |]; [| apply HR];
      destruct e as [v |]; [| apply HR].
    rewrite (Ha x eq_refl), (Hb y eq_refl), (Hc z eq_refl), (Hd w eq_refl), (He v eq_refl); apply Hf.
  Qed.
End OptOleMatch.


Lemma ole_map {X W} (a a' : option X) (f : X -> W) :
  ole a a' ->
  ole (match a with Some x => Some (f x) | None => None end)
      (match a' with Some x => Some (f x) | None => None end).
Proof. intros Ha w; destruct a as [x |]; [| discriminate]; rewrite (Ha x eq_refl); exact id. Qed.

(** * Normal forms *)

Lemma rnfo_le a b : rle a b -> ole (rnfo a) (rnfo b).
Proof.
  intros H x E; destruct a; simpl in *; try discriminate; [subst; exact E | ..].
  all: destruct b; try contradiction; exact E.
Qed.

(** * Systems over clauses *)

Lemma rsys_le Cs f f' : (forall C, ole (f C) (f' C)) -> ole (rsys Cs f) (rsys Cs f').
Proof.
  intros H; induction Cs as [| C Cs IH]; intros T E; simpl in *; [exact E |].
  destruct (clause_ok C).
  - destruct (f C) eqn:E1; [| discriminate]; destruct (rsys Cs f) eqn:E2; [| discriminate].
    rewrite (H _ _ E1), (IH _ eq_refl); exact E.
  - destruct (rsys Cs f) eqn:E2; [| discriminate]; rewrite (IH _ eq_refl); exact E.
Qed.

Lemma rsys_some Cs f T :
  rsys Cs f = Some T -> forall C, In C Cs -> clause_ok C = true -> f C <> None.
Proof.
  revert T; induction Cs as [| C Cs IH]; intros T E C' Hin Hok; simpl in *; [contradiction |].
  destruct (clause_ok C) eqn:Ec.
  - destruct (f C) eqn:E1; [| discriminate]; destruct (rsys Cs f) eqn:E2; [| discriminate].
    destruct Hin as [<- | Hin]; [congruence | exact (IH _ eq_refl _ Hin Hok)].
  - destruct (rsys Cs f) eqn:E2; [| discriminate].
    destruct Hin as [<- | Hin]; [congruence | exact (IH _ eq_refl _ Hin Hok)].
Qed.

Lemma sys_forall_le Cs f f' p :
  (forall C, ole (f C) (f' C)) -> sys_forall Cs f p = true -> sys_forall Cs f' p = true.
Proof.
  intros H; unfold sys_forall; rewrite !forallb_forall; intros Hall C Hin.
  specialize (Hall C Hin); destruct (clause_ok C); [| reflexivity].
  destruct (f C) eqn:E; [| discriminate]; now rewrite (H _ _ E).
Qed.

(** Branches that pass the test above but not below were out of fuel
    below, so no system was found there. *)
Lemma sys_forall_gap Cs f f' p T :
  (forall C, ole (f C) (f' C)) -> sys_forall Cs f p = false -> sys_forall Cs f' p = true ->
  rsys Cs f = Some T -> False.
Proof.
  intros H Hf Hu ET.
  apply Bool.not_true_iff_false in Hf; apply Hf.
  unfold sys_forall in *; rewrite forallb_forall in Hu |- *; intros C Hin.
  specialize (Hu C Hin); destruct (clause_ok C) eqn:Ec; [| reflexivity].
  pose proof (rsys_some _ _ _ ET C Hin Ec) as Hs.
  destruct (f C) eqn:E; [| contradiction].
  now rewrite (H _ _ E) in Hu.
Qed.

Lemma rcom_stuck_le A r r' a f f' b :
  (forall C, ole (f C) (f' C)) -> ole (rcom_stuck A r r' a f b) (rcom_stuck A r r' a f' b).
Proof.
  intros H x; unfold rcom_stuck; destruct (rsys _ f) eqn:E; [| discriminate].
  rewrite (rsys_le _ _ _ H _ E); exact id.
Qed.

Lemma rcom_stuck_some A r r' a f b x :
  rcom_stuck A r r' a f b = Some x -> exists T, rsys (nf (cshift (ccanon a))) f = Some T.
Proof. unfold rcom_stuck; destruct (rsys _ f); [eauto | discriminate]. Qed.

(** A test that passed, or a stuck composition found, is kept above. *)
Lemma rcom_tested_le A r r' a f f' p (yes : option tm) yes' b :
  (forall C, ole (f C) (f' C)) ->
  (sys_forall (nf (cshift (ccanon a))) f p = true ->
   sys_forall (nf (cshift (ccanon a))) f' p = true -> ole yes yes') ->
  ole (if sys_forall (nf (cshift (ccanon a))) f p then yes else rcom_stuck A r r' a f b)
      (if sys_forall (nf (cshift (ccanon a))) f' p then yes' else rcom_stuck A r r' a f' b).
Proof.
  intros H Hy x; destruct (sys_forall _ f p) eqn:E1.
  - rewrite (sys_forall_le _ _ _ _ H E1); apply Hy; [reflexivity | exact (sys_forall_le _ _ _ _ H E1)].
  - destruct (sys_forall _ f' p) eqn:E2.
    + intros E; destruct (rcom_stuck_some _ _ _ _ _ _ _ E) as (T & ET).
      exfalso; exact (sys_forall_gap _ _ _ _ _ H E1 E2 ET).
    + exact (rcom_stuck_le _ _ _ _ _ _ _ H _).
Qed.

(** * Compositions over normal forms *)

(** The order of stuck compositions needs only the order of their normal
    forms. *)
Lemma rle_stuck_nfo r r' a t t' b b' :
  (forall C, ole (rnfo (t (face_mgu C))) (rnfo (t' (face_mgu C)))) -> ole (rnfo b) (rnfo b') ->
  rle (rstuck r r' a t b) (rstuck r r' a t' b').
Proof.
  intros Hf Hb; unfold rstuck.
  destruct (rnfo b) as [bn |] eqn:Eb; [| exact I].
  rewrite (Hb _ eq_refl).
  destruct (bool_eqb bn bn); simpl; [| apply rle_opt_rd, rcom_stuck_le, Hf].
  destruct (sys_forall _ (fun C => rnfo (t (face_mgu C))) _) eqn:E1.
  - rewrite (sys_forall_le _ _ _ _ Hf E1); reflexivity.
  - destruct (sys_forall _ (fun C => rnfo (t' (face_mgu C))) _) eqn:E2.
    + unfold opt_rd; destruct (rcom_stuck _ _ _ _ _ _) eqn:E; [| exact I].
      destruct (rcom_stuck_some _ _ _ _ _ _ _ E) as (T & ET).
      exfalso; exact (sys_forall_gap _ _ _ _ _ Hf E1 E2 ET).
    + apply rle_opt_rd, rcom_stuck_le, Hf.
Qed.

Lemma rle_stuck r r' a t t' b b' :
  vle t t' -> rle b b' -> rle (rstuck r r' a t b) (rstuck r r' a t' b').
Proof. intros Ht Hb; apply rle_stuck_nfo; [intros C; apply rnfo_le, Ht | apply rnfo_le, Hb]. Qed.

Fixpoint rcom_nat_le r r' a b f f'
  (H : forall C, ole (f C) (f' C)) {struct b} :
  ole (rcom_nat r r' a f b) (rcom_nat r r' a f' b).
Proof.
  destruct b; cbn [rcom_nat]; try (apply rcom_stuck_le; exact H).
  - apply rcom_tested_le; [exact H | intros _ _; intros x; exact id].
  - apply rcom_tested_le; [exact H | intros _ _].
    apply (ole_map _ _ tsucc), rcom_nat_le.
    intros C x; destruct (f C) as [y |] eqn:E; simpl; [| discriminate].
    rewrite (H _ _ E); exact id.
Qed.

Lemma rle_stuck_nat_nfo r r' a t t' b b' :
  (forall C, ole (rnfo (t (face_mgu C))) (rnfo (t' (face_mgu C)))) -> ole (rnfo b) (rnfo b') ->
  rle (rstuck_nat r r' a t b) (rstuck_nat r r' a t' b').
Proof.
  intros Hf Hb; unfold rstuck_nat.
  destruct (rnfo b) as [bn |] eqn:Eb; [| exact I].
  rewrite (Hb _ eq_refl).
  apply rle_opt_rd, rcom_nat_le, Hf.
Qed.

Lemma rle_stuck_nat r r' a t t' b b' :
  vle t t' -> rle b b' -> rle (rstuck_nat r r' a t b) (rstuck_nat r r' a t' b').
Proof. intros Ht Hb; apply rle_stuck_nat_nfo; [intros C; apply rnfo_le, Ht | apply rnfo_le, Hb]. Qed.

Lemma rle_stuck_empty_nfo r r' a t t' b b' :
  (forall C, ole (rnfo (t (face_mgu C))) (rnfo (t' (face_mgu C)))) -> ole (rnfo b) (rnfo b') ->
  rle (rstuck_empty r r' a t b) (rstuck_empty r r' a t' b').
Proof.
  intros Hf Hb; unfold rstuck_empty.
  destruct (rnfo b) as [bn |] eqn:Eb; [| exact I].
  rewrite (Hb _ eq_refl).
  apply rle_opt_rd, rcom_stuck_le, Hf.
Qed.

Lemma rle_stuck_empty r r' a t t' b b' :
  vle t t' -> rle b b' -> rle (rstuck_empty r r' a t b) (rstuck_empty r r' a t' b').
Proof. intros Ht Hb; apply rle_stuck_empty_nfo; [intros C; apply rnfo_le, Ht | apply rnfo_le, Hb]. Qed.


(** * Clauses of a composition at sums and identity types *)

Lemma clauses_forall_le (R : rd -> rd -> Prop) Cs T T' p :
  (forall sigma, R (T sigma) (T' sigma)) -> (forall a b, R a b -> p a = true -> p b = true) ->
  clauses_forall Cs T p = true -> clauses_forall Cs T' p = true.
Proof.
  intros H Hp; unfold clauses_forall; rewrite !forallb_forall; intros Hall C Hin.
  specialize (Hall C Hin); destruct (clause_ok C); [| reflexivity].
  exact (Hp _ _ (H _) Hall).
Qed.

(** A head that a branch shows above but not below was out of fuel
    below. *)
Lemma clauses_forall_gap (R : rd -> rd -> Prop) Cs T T' p :
  (forall sigma, R (T sigma) (T' sigma)) -> (forall a b, R a b -> p b = true -> a = RBot \/ p a = true) ->
  clauses_forall Cs T p = false -> clauses_forall Cs T' p = true ->
  exists C, In C Cs /\ clause_ok C = true /\ T (dcomp dvar (face_mgu C)) = RBot.
Proof.
  intros H Hp; unfold clauses_forall; induction Cs as [| C Cs IH]; simpl; [discriminate |].
  intros Hf Hu; apply andb_prop in Hu as [Hu1 Hu2].
  destruct (clause_ok C) eqn:Ec; simpl in *.
  - destruct (p (T (dcomp dvar (face_mgu C)))) eqn:Ep; simpl in Hf.
    + destruct (IH Hf Hu2) as (C' & Hin & Hc & HT); exists C'; auto.
    + destruct (Hp _ _ (H (dcomp dvar (face_mgu C))) Hu1) as [HT | HT]; [| congruence].
      exists C; auto.
  - destruct (IH Hf Hu2) as (C' & Hin & Hc & HT); exists C'; auto.
Qed.

(** An element of an identity type above another holds its cofibration. *)
Lemma rle_ridpair_head c p b : rle (RIdPair c p) b -> exists p', b = RIdPair c p'.
Proof. destruct b; simpl; try contradiction; intros (-> & _); eauto. Qed.

(** The cofibration of a composition at an identity type is the same
    when all its branches are pairs, since an order of pairs keeps
    their cofibrations. *)
Lemma vidcof_le (R : rd -> rd -> Prop) r r' Cs T T' cb :
  (forall c p b, R (RIdPair c p) b -> exists p', b = RIdPair c p') ->
  (forall sigma, R (T sigma) (T' sigma)) -> clauses_forall Cs T is_ridpair = true ->
  vidcof r r' Cs T cb = vidcof r r' Cs T' cb.
Proof.
  intros HR H; unfold clauses_forall, vidcof; induction Cs as [| C Cs IH]; simpl; [reflexivity |].
  intros Hall; apply andb_prop in Hall as [H1 H2]; rewrite (IH H2).
  destruct (clause_ok C); [| reflexivity].
  pose proof (H (dcomp dvar (face_mgu C))) as HC.
  destruct (T (dcomp dvar (face_mgu C))); simpl in H1; try discriminate.
  destruct (HR _ _ _ HC) as (p' & ->); reflexivity.
Qed.

(** The heads that compositions test keep, and that only [RBot] gains. *)
Lemma is_rinl_le a b : rle a b -> is_rinl a = true -> is_rinl b = true.
Proof. destruct a; simpl; try discriminate; destruct b; try contradiction; auto. Qed.
Lemma is_rinr_le a b : rle a b -> is_rinr a = true -> is_rinr b = true.
Proof. destruct a; simpl; try discriminate; destruct b; try contradiction; auto. Qed.
Lemma is_ridpair_le a b : rle a b -> is_ridpair a = true -> is_ridpair b = true.
Proof. destruct a; simpl; try discriminate; destruct b; try contradiction; auto. Qed.

Lemma is_rinl_gap a b : rle a b -> is_rinl b = true -> a = RBot \/ is_rinl a = true.
Proof. destruct a; simpl; auto; destruct b; try discriminate; intros H; try contradiction; try discriminate; auto. Qed.
Lemma is_rinr_gap a b : rle a b -> is_rinr b = true -> a = RBot \/ is_rinr a = true.
Proof. destruct a; simpl; auto; destruct b; try discriminate; intros H; try contradiction; try discriminate; auto. Qed.
Lemma is_ridpair_gap a b : rle a b -> is_ridpair b = true -> a = RBot \/ is_ridpair a = true.
Proof. destruct a; simpl; auto; destruct b; try discriminate; intros H; try contradiction; try discriminate; auto. Qed.

(** * The parts of a composition's type *)

Lemma part_ty_ext d d' X : seq d d' -> part_ty d X = part_ty d' X.
Proof. intros H; unfold part_ty; now rewrite (ty_dsubst_ext X _ _ (dup_ext _ _ H)). Qed.

Lemma part_tm_ext d d' t : seq d d' -> part_tm d t = part_tm d' t.
Proof. intros H; unfold part_tm; now rewrite (tm_dsubst_ext t _ _ (dup_ext _ _ H)). Qed.
