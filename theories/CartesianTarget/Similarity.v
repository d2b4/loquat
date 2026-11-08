(** Similarity of C5's readings: readings equal but for the terms of
    their closures, the decodings of their codes and the types of their
    reflected neutrals, which may differ by a renaming of term
    variables and a substitution of dimensions that the environments
    and stages of the closures undo, and whose stuck compositions in
    the circle hold similar tubes and bases; its reflexivity, and its
    preservation by renaming of readings, the lift of a code, the
    successor, the components of an injection and of an element of an
    identity type, and the stuck compositions at [bool], the natural
    numbers and the empty type.

    Source: Written here, following C4's Similarity.v
    (CartesianUniverses), with the clauses of C5's injections and
    elements of identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianTarget Require Export FuelOrder.
From Loquat.CartesianTarget Require Import ContextLaws RenLaws.

(** * The relation *)

(** [rsim a b]: [a] is [b] but that a closure [RLam t ρ δ] of [a] may
    hold [t] renamed by [up_ren ξ] and substituted by [τ], where [b]'s
    closure holds [t] under the environment [ρ ∘ ξ] and the stage
    [δ ∘ τ]; and so for the type of a reflected neutral and the
    decoding of a code, by [ξ]. A
    stuck composition in the circle is similar to one with the same
    dimensions and cofibration, tube and base similar at every stage. *)
Fixpoint rsim (a b : rd) {struct a} : Prop :=
  match a with
  | RBot => b = RBot
  | RNf t => b = RNf t
  | RNe A rho delta e =>
      match b with
      | RNe A' rho' delta' e' =>
          e = e' /\ exists xi tau, A = ty_ren xi (ty_dsubst tau A') /\
            seq (dcomp delta tau) delta' /\
            forall k sigma, rsim (rho (xi k) sigma) (rho' k sigma)
      | _ => False
      end
  | RLam t rho delta =>
      match b with
      | RLam t' rho' delta' =>
          exists xi tau, t = tm_ren (up_ren xi) (tm_dsubst tau t') /\
            seq (dcomp delta tau) delta' /\
            forall k sigma, rsim (rho (xi k) sigma) (rho' k sigma)
      | _ => False
      end
  | RPair a1 a2 => match b with RPair b1 b2 => rsim a1 b1 /\ rsim a2 b2 | _ => False end
  | RPath f => match b with RPath g => forall r, rsim (f r) (g r) | _ => False end
  | RGlue a1 => match b with RGlue b1 => rsim a1 b1 | _ => False end
  | RHcom r r' c t u =>
      match b with
      | RHcom r2 r2' c2 t2 u2 =>
          r = r2 /\ r' = r2' /\ c = c2 /\ (forall sigma, rsim (t sigma) (t2 sigma)) /\
            forall sigma, rsim (u sigma) (u2 sigma)
      | _ => False
      end
  | RCode A rho delta =>
      match b with
      | RCode A' rho' delta' =>
          exists xi tau, A = ty_ren xi (ty_dsubst tau A') /\
            seq (dcomp delta tau) delta' /\
            forall k sigma, rsim (rho (xi k) sigma) (rho' k sigma)
      | _ => False
      end
  | RInl a1 => match b with RInl b1 => rsim a1 b1 | _ => False end
  | RInr a1 => match b with RInr b1 => rsim a1 b1 | _ => False end
  | RIdPair c a1 => match b with RIdPair c' b1 => c = c' /\ rsim a1 b1 | _ => False end
  end.

Definition vsim (v v' : val) : Prop := forall sigma, rsim (v sigma) (v' sigma).

(** [env_sim xi rho rho']: the environment [rho] read through [xi]. *)
Definition env_sim (xi : nat -> nat) (rho rho' : nat -> val) : Prop :=
  forall k, vsim (rho (xi k)) (rho' k).

(** * Reflexivity *)

Lemma rsim_refl a : rsim a a.
Proof.
  induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' c t IHt u IHu
                 | A rho IH delta | a IH | a IH | c a IH |]; simpl; auto.
  - split; [reflexivity |]; exists (fun n => n), dvar; split; [| split].
    + now rewrite ty_dsubst_id, ty_ren_id.
    + intros i; reflexivity.
    + exact IH.
  - exists (fun n => n), dvar; split; [| split].
    + rewrite tm_dsubst_id, (tm_ren_ext t (up_ren (fun n => n)) (fun n => n)), tm_ren_id;
        [reflexivity | intros [|n]; reflexivity].
    + intros i; reflexivity.
    + exact IH.
  - exists (fun n => n), dvar; split; [| split].
    + now rewrite ty_dsubst_id, ty_ren_id.
    + intros i; reflexivity.
    + exact IH.
Qed.

Lemma vsim_refl v : vsim v v.
Proof. intros sigma; apply rsim_refl. Qed.

Lemma env_sim_refl rho : env_sim (fun n => n) rho rho.
Proof. intros k; apply vsim_refl. Qed.

(** * Stages of a cofibration *)

(** Stages.v's [csubst_sim] is about [CartesianInterval]'s cofibrations. *)
Lemma csubst_conj_sim delta delta' tau a :
  seq (dcomp delta tau) delta' -> csubst delta (csubst tau a) = csubst delta' a.
Proof. intros H; rewrite csubst_comp; apply csubst_ext, H. Qed.

(** * Environments *)

Lemma env_sim_venv xi tau rho rho' :
  env_sim xi rho rho' -> env_sim xi (venv tau rho) (venv tau rho').
Proof. intros H k sigma; apply H. Qed.

Lemma env_sim_econs xi v v' rho rho' :
  vsim v v' -> env_sim xi rho rho' -> env_sim (up_ren xi) (econs v rho) (econs v' rho').
Proof. intros Hv H [| k]; simpl; [exact Hv | apply H]. Qed.

Lemma rsim_ren zeta a b : rsim a b -> rsim (rd_ren zeta a) (rd_ren zeta b).
Proof.
  revert b; induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' c t IHt u IHu
                 | A rho IH delta | a IH | a IH | c a IH |];
    intros b' H; simpl in *.
  - subst; reflexivity.
  - destruct b' as [| A' rho' delta' e' | | | | | | | | | |]; try contradiction; simpl.
    destruct H as (-> & xi & tau & HA & Hd & Hr); split; [reflexivity |].
    exists xi, tau; split; [| split]; [exact HA | exact Hd |].
    intros k sigma; apply IH, Hr.
  - destruct b' as [| | t' rho' delta' | | | | | | | | |]; try contradiction; simpl.
    destruct H as (xi & tau & Ht & Hd & Hr); exists xi, tau; split; [| split];
      [exact Ht | exact Hd |].
    intros k sigma; apply IH, Hr.
  - destruct b'; try contradiction; destruct H; split; auto.
  - destruct b'; try contradiction; intros s; apply IH, H.
  - destruct b'; try contradiction; apply IH, H.
  - destruct b'; try contradiction; destruct H as (-> & -> & -> & Ht & Hu).
    repeat split; intros s; [apply IHt, Ht | apply IHu, Hu].
  - destruct b' as [| | | | | | | A' rho' delta' | | | |]; try contradiction; simpl.
    destruct H as (xi & tau & HA & Hd & Hr); exists xi, tau; split; [| split];
      [exact HA | exact Hd |].
    intros k sigma; apply IH, Hr.
  - destruct b'; try contradiction; apply IH, H.
  - destruct b'; try contradiction; apply IH, H.
  - destruct b'; try contradiction; destruct H as (-> & H); split; [reflexivity | apply IH, H].
  - subst; reflexivity.
Qed.

Lemma env_sim_renv xi zeta rho rho' :
  env_sim xi rho rho' -> env_sim xi (renv zeta rho) (renv zeta rho').
Proof. intros H k sigma; apply rsim_ren, H. Qed.

(** * Inversions *)

(** A reflected neutral's type, with the renaming and the substitution
    of the similarity. *)
Lemma rsim_ne_inv A rho delta e b :
  rsim (RNe A rho delta e) b ->
  exists A' rho' delta' xi tau, b = RNe A' rho' delta' e /\
    A = ty_ren xi (ty_dsubst tau A') /\ env_sim xi rho rho' /\ seq (dcomp delta tau) delta'.
Proof.
  destruct b as [| A' rho' delta' e' | | | | | | | | | |]; simpl; try contradiction.
  intros (-> & xi & tau & HA & Hd & Hr); exists A', rho', delta', xi, tau; auto.
Qed.

(** A code's decoding, with the renaming and the substitution of the
    similarity. *)
Lemma rsim_code_inv A rho delta b :
  rsim (RCode A rho delta) b ->
  exists A' rho' delta' xi tau, b = RCode A' rho' delta' /\
    A = ty_ren xi (ty_dsubst tau A') /\ env_sim xi rho rho' /\ seq (dcomp delta tau) delta'.
Proof.
  destruct b as [| | | | | | | A' rho' delta' | | | |]; simpl; try contradiction.
  intros (xi & tau & HA & Hd & Hr); exists A', rho', delta', xi, tau; auto.
Qed.

(** * Normal forms, codes and composition at [bool] *)

Lemma rnfo_sim a b : rsim a b -> rnfo a = rnfo b.
Proof.
  intros H; destruct a; simpl in H; try (subst; reflexivity);
    destruct b; try contradiction; reflexivity.
Qed.

Lemma rsim_opt_rd o : rsim (opt_rd o) (opt_rd o).
Proof. destruct o; reflexivity. Qed.

Lemma rsim_stuck r r' a t t' b b' :
  vsim t t' -> rsim b b' -> rsim (rstuck r r' a t b) (rstuck r r' a t' b').
Proof.
  intros Ht Hb; unfold rstuck; cbv zeta; rewrite (rnfo_sim _ _ Hb).
  destruct (rnfo b') as [bn |]; [| reflexivity].
  assert (E : forall C, In C (nf (cshift (ccanon a))) ->
            rnfo (t (face_mgu C)) = rnfo (t' (face_mgu C)))
    by (intros C _; apply rnfo_sim, Ht).
  rewrite (sys_forall_ext _ _ _ _ E), (rcom_stuck_ext _ _ _ _ _ _ _ E).
  destruct (_ && _); [reflexivity | apply rsim_opt_rd].
Qed.

Lemma rsim_stuck_nat r r' a t t' b b' :
  vsim t t' -> rsim b b' -> rsim (rstuck_nat r r' a t b) (rstuck_nat r r' a t' b').
Proof.
  intros Ht Hb; unfold rstuck_nat; rewrite (rnfo_sim _ _ Hb).
  destruct (rnfo b') as [bn |]; [| reflexivity].
  rewrite (rcom_nat_ext r r' a _ (fun C => rnfo (t' (face_mgu C))) bn);
    [apply rsim_opt_rd | intros C; apply rnfo_sim, Ht].
Qed.

Lemma rsim_stuck_empty r r' a t t' b b' :
  vsim t t' -> rsim b b' -> rsim (rstuck_empty r r' a t b) (rstuck_empty r r' a t' b').
Proof.
  intros Ht Hb; unfold rstuck_empty; rewrite (rnfo_sim _ _ Hb).
  destruct (rnfo b') as [bn |]; [| reflexivity].
  rewrite (rcom_stuck_ext _ _ _ _ _ (fun C => rnfo (t' (face_mgu C))));
    [apply rsim_opt_rd | intros C _; apply rnfo_sim, Ht].
Qed.

(** * Components of the new types *)

Lemma rsim_succ a b : rsim a b -> rsim (rsucc a) (rsucc b).
Proof.
  destruct a; intros H; destruct b; simpl in H; try contradiction; try discriminate;
    simpl; reflexivity || (injection H as ->; reflexivity).
Qed.

Lemma vsim_pred x x' : vsim x x' -> vsim (vpred x) (vpred x').
Proof.
  intros H sigma; unfold vpred; pose proof (H sigma) as H0.
  destruct (x sigma); destruct (x' sigma); simpl in H0; try contradiction; try discriminate;
    try reflexivity.
  injection H0 as ->; destruct t; reflexivity.
Qed.

Lemma vsim_out x x' : vsim x x' -> vsim (vout x) (vout x').
Proof.
  intros H sigma; unfold vout; pose proof (H sigma) as H0.
  destruct (x sigma); destruct (x' sigma); simpl in H0; try contradiction; try discriminate;
    first [reflexivity | exact H0].
Qed.

Lemma vsim_idpath x x' : vsim x x' -> vsim (vidpath x) (vidpath x').
Proof.
  intros H sigma; unfold vidpath; pose proof (H sigma) as H0.
  destruct (x sigma); destruct (x' sigma); simpl in H0; try contradiction; try discriminate;
    first [reflexivity | apply H0].
Qed.

Lemma clauses_forall_sim Cs T T' p :
  vsim T T' -> (forall a b, rsim a b -> p a = p b) ->
  clauses_forall Cs T p = clauses_forall Cs T' p.
Proof.
  intros H Hp; unfold clauses_forall; induction Cs as [| C Cs IH]; simpl; [reflexivity |].
  rewrite IH; destruct (clause_ok C); [| reflexivity].
  rewrite (Hp _ _ (H _)); reflexivity.
Qed.

Lemma is_rinl_sim a b : rsim a b -> is_rinl a = is_rinl b.
Proof. destruct a; intros H; destruct b; simpl in H; try contradiction; try discriminate; reflexivity. Qed.

Lemma is_rinr_sim a b : rsim a b -> is_rinr a = is_rinr b.
Proof. destruct a; intros H; destruct b; simpl in H; try contradiction; try discriminate; reflexivity. Qed.

Lemma is_ridpair_sim a b : rsim a b -> is_ridpair a = is_ridpair b.
Proof. destruct a; intros H; destruct b; simpl in H; try contradiction; try discriminate; reflexivity. Qed.

Lemma vidcof_sim r r' Cs T T' cb :
  vsim T T' -> vidcof r r' Cs T cb = vidcof r r' Cs T' cb.
Proof.
  intros H; unfold vidcof; induction Cs as [| C Cs IH]; simpl; [reflexivity |].
  rewrite IH; destruct (clause_ok C); [| reflexivity].
  pose proof (H (dcomp dvar (face_mgu C))) as H0.
  destruct (T _); destruct (T' _); simpl in H0; try contradiction; try discriminate;
    try reflexivity.
  destruct H0 as (-> & _); reflexivity.
Qed.

(** * Matching on readbacks *)

Lemma rsim_match1 {X} (a a' : option X) f f' :
  a = a' -> (forall x, rsim (f x) (f' x)) ->
  rsim (match a with Some x => f x | None => RBot end)
       (match a' with Some x => f' x | None => RBot end).
Proof. intros -> Hf; destruct a'; first [apply Hf | reflexivity]. Qed.

Lemma rsim_match2 {X Y} (a a' : option X) (b b' : option Y) f f' :
  a = a' -> b = b' -> (forall x y, rsim (f x y) (f' x y)) ->
  rsim (match a, b with Some x, Some y => f x y | _, _ => RBot end)
       (match a', b' with Some x, Some y => f' x y | _, _ => RBot end).
Proof. intros -> -> Hf; destruct a', b'; first [apply Hf | reflexivity]. Qed.

Lemma rsim_match3 {X Y Z} (a a' : option X) (b b' : option Y) (c c' : option Z) f f' :
  a = a' -> b = b' -> c = c' -> (forall x y z, rsim (f x y z) (f' x y z)) ->
  rsim (match a, b, c with Some x, Some y, Some z => f x y z | _, _, _ => RBot end)
       (match a', b', c' with Some x, Some y, Some z => f' x y z | _, _, _ => RBot end).
Proof. intros -> -> -> Hf; destruct a', b', c'; first [apply Hf | reflexivity]. Qed.

Lemma rsim_match4 {X Y Z W} (a a' : option X) (b b' : option Y) (c c' : option Z)
  (d d' : option W) f f' :
  a = a' -> b = b' -> c = c' -> d = d' -> (forall x y z w, rsim (f x y z w) (f' x y z w)) ->
  rsim (match a, b, c, d with Some x, Some y, Some z, Some w => f x y z w | _, _, _, _ => RBot end)
       (match a', b', c', d' with Some x, Some y, Some z, Some w => f' x y z w | _, _, _, _ => RBot end).
Proof. intros -> -> -> -> Hf; destruct a', b', c', d'; first [apply Hf | reflexivity]. Qed.

Lemma rsim_match5 {X Y Z W V} (a a' : option X) (b b' : option Y) (c c' : option Z)
  (d d' : option W) (e e' : option V) f f' :
  a = a' -> b = b' -> c = c' -> d = d' -> e = e' ->
  (forall x y z w v, rsim (f x y z w v) (f' x y z w v)) ->
  rsim (match a, b, c, d, e with
        | Some x, Some y, Some z, Some w, Some v => f x y z w v | _, _, _, _, _ => RBot end)
       (match a', b', c', d', e' with
        | Some x, Some y, Some z, Some w, Some v => f' x y z w v | _, _, _, _, _ => RBot end).
Proof. intros -> -> -> -> -> Hf; destruct a', b', c', d', e'; first [apply Hf | reflexivity]. Qed.

(** * The tube *)

Lemma vsim_tube t t' : vsim t t' -> vsim (vtube t) (vtube t').
Proof. intros H sigma s; apply H. Qed.

(** * Codes *)

Lemma rsim_lift a b : rsim a b -> rsim (rlift a) (rlift b).
Proof.
  intros H; destruct a, b; cbn in H |- *; try contradiction; try discriminate; try exact H;
    try (injection H as ->; reflexivity); try reflexivity.
  destruct H as (xi & tau & -> & H); exists xi, tau; split; [| exact H].
  rewrite ty_dsubst_lift, ty_ren_lift; reflexivity.
Qed.

Lemma vsim_code xi tau A rho rho' delta delta' :
  env_sim xi rho rho' -> seq (dcomp delta tau) delta' ->
  vsim (vcode (ty_ren xi (ty_dsubst tau A)) rho delta) (vcode A rho' delta').
Proof.
  intros Hr Hd sigma; simpl; exists xi, tau; split; [reflexivity | split];
    [apply seq_sim_comp, Hd | apply env_sim_venv, Hr].
Qed.
