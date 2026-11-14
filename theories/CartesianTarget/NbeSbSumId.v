(** Computations and closures related up to a substitution of terms
    (NbeSbComp.v, NbeSbClo.v) at C5's new types: the relations at the
    natural numbers, the empty type and the unit type hold of
    computations related to related ones; related computations read the
    same heads of sums and identity types, the same neutrals, and
    related payloads and paths; and related closures of sums and of
    identity types have related parts, an identity type's path type
    among them. The laws NbePerMove.v asks at these types. A part of
    C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSimSumId.v for similarity
    and C4's NbeSbRead.v (CartesianUniverses) at [bool].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeExtSumId.
From Loquat.CartesianTarget Require Export NbeSbS1.

(** * The relations at the natural numbers, the empty and unit types *)

Lemma cnumeric_sb c d : csb c d -> cnumeric c <-> cnumeric d.
Proof.
  intros Q; pose proof (fun sigma t => csb_cnf c d sigma t Q) as E; pose proof Q as (_ & _ & H & H').
  split; intros (Hn & Hs & W); split; [| split | | split].
  - intros m sigma; destruct (H' m) as (m' & K); exact (rnfs_sup _ _ _ (K sigma) (Hn m' sigma)).
  - intros sigma s t Ht; destruct (Hs sigma s t (proj2 (E _ _) Ht)) as (t' & Ht' & N).
    exists t'; split; [apply E, Ht' | exact N].
  - apply (nwf_incl _ _ W); intros sigma t Ht; apply E, Ht.
  - intros m sigma; destruct (H m) as (m' & K); exact (rnfs_sub _ _ _ (K sigma) (Hn m' sigma)).
  - intros sigma s t Ht; destruct (Hs sigma s t (proj1 (E _ _) Ht)) as (t' & Ht' & N).
    exists t'; split; [apply E, Ht' | exact N].
  - apply (nwf_incl _ _ W); intros sigma t Ht; apply E, Ht.
Qed.

(** Every reading of [d] is a normal form or undefined exactly when
    every reading of [c] is. *)
Lemma rnfs_all_sb c d : csb c d ->
  (forall m sigma, rnfs (c m sigma)) <-> (forall m sigma, rnfs (d m sigma)).
Proof.
  intros (_ & _ & H & H'); split; intros Hn m sigma.
  - destruct (H' m) as (m' & K); exact (rnfs_sup _ _ _ (K sigma) (Hn m' sigma)).
  - destruct (H m) as (m' & K); exact (rnfs_sub _ _ _ (K sigma) (Hn m' sigma)).
Qed.

Lemma nat_rel_sb c c' d d' : csb c d -> csb c' d' -> nat_rel c c' <-> nat_rel d d'.
Proof.
  intros H H'; pose proof H as (Cc & Cd & _); pose proof H' as (Cc' & Cd' & _);
    pose proof (cnumeric_sb _ _ H) as B; pose proof (cnumeric_sb _ _ H') as B'.
  split; intros (_ & _ & Bc & Bc' & K); (split; [assumption | split; [assumption |]]);
    (split; [apply B; exact Bc | split; [apply B'; exact Bc' |]]);
    intros sigma; destruct (K sigma) as (t & Ht & Ht'); exists t;
    (split; [apply (csb_cnf _ _ _ _ H), Ht | apply (csb_cnf _ _ _ _ H'), Ht']).
Qed.

Lemma empty_rel_sb c c' d d' : csb c d -> csb c' d' -> empty_rel c c' <-> empty_rel d d'.
Proof.
  intros H H'; pose proof H as (Cc & Cd & _); pose proof H' as (Cc' & Cd' & _);
    pose proof (rnfs_all_sb _ _ H) as B; pose proof (rnfs_all_sb _ _ H') as B'.
  split; intros (_ & _ & Bc & Bc' & K); (split; [assumption | split; [assumption |]]);
    (split; [apply B; exact Bc | split; [apply B'; exact Bc' |]]);
    intros sigma; destruct (K sigma) as (t & Ht & Ht'); exists t;
    (split; [apply (csb_cnf _ _ _ _ H), Ht | apply (csb_cnf _ _ _ _ H'), Ht']).
Qed.

Lemma unit_rel_sb c c' d d' : csb c d -> csb c' d' -> unit_rel c c' <-> unit_rel d d'.
Proof.
  intros H H'; pose proof H as (Cc & Cd & _); pose proof H' as (Cc' & Cd' & _).
  split; intros (_ & _ & K); (split; [assumption | split; [assumption |]]);
    intros sigma; destruct (K sigma) as (Ht & Ht');
    (split; [apply (csb_cnf _ _ _ _ H), Ht | apply (csb_cnf _ _ _ _ H'), Ht']).
Qed.

(** * Heads and parts of sums and identity types *)

Lemma cinl_sb c d : csb c d -> cinl c <-> cinl d.
Proof.
  intros (_ & _ & H & H'); split; intros (m & X).
  - destruct (H m) as (m' & K); exists m'; pose proof (K dvar) as S.
    destruct (c m dvar), (d m' dvar); simpl in *; try discriminate; try contradiction; reflexivity.
  - destruct (H' m) as (m' & K); exists m'; pose proof (K dvar) as S.
    destruct (d m dvar), (c m' dvar); simpl in *; try discriminate; try contradiction; reflexivity.
Qed.

Lemma cinr_sb c d : csb c d -> cinr c <-> cinr d.
Proof.
  intros (_ & _ & H & H'); split; intros (m & X).
  - destruct (H m) as (m' & K); exists m'; pose proof (K dvar) as S.
    destruct (c m dvar), (d m' dvar); simpl in *; try discriminate; try contradiction; reflexivity.
  - destruct (H' m) as (m' & K); exists m'; pose proof (K dvar) as S.
    destruct (d m dvar), (c m' dvar); simpl in *; try discriminate; try contradiction; reflexivity.
Qed.

Lemma cidp_sb c d cf : csb c d -> cidp c cf <-> cidp d cf.
Proof.
  intros (_ & _ & H & H'); split; intros (m & p & X).
  - destruct (H m) as (m' & K); pose proof (K dvar) as S; rewrite X in S.
    destruct (d m' dvar) eqn:Ed; simpl in S; try contradiction.
    destruct S as [<- _]; exists m'; eexists; exact Ed.
  - destruct (H' m) as (m' & K); pose proof (K dvar) as S; rewrite X in S.
    destruct (c m' dvar) eqn:Ec; simpl in S; try contradiction.
    destruct S as [-> _]; exists m'; eexists; exact Ec.
Qed.

Lemma cneut_sum_sb c d e : csb c d -> cneut_sum c e <-> cneut_sum d e.
Proof.
  intros (_ & _ & H & H'); split; intros (m & A & B & r & dl & X).
  - destruct (H m) as (m' & K); pose proof (K dvar) as S; rewrite X in S.
    destruct (d m' dvar) eqn:Ed; simpl in S; try contradiction.
    destruct S as [<- (sg & tau & HA & _)].
    first [destruct t; try discriminate; exists m'; do 4 eexists; exact Ed
          | subst; cbn in Ed; exists m'; do 4 eexists; exact Ed].
  - destruct (H' m) as (m' & K); pose proof (K dvar) as S; rewrite X in S.
    destruct (c m' dvar) eqn:Ec; simpl in S; try contradiction.
    destruct S as [-> (sg & tau & HA & _)].
    first [destruct t; try discriminate; exists m'; do 4 eexists; exact Ec
          | subst; cbn in Ec; exists m'; do 4 eexists; exact Ec].
Qed.

Lemma cneut_id_sb c d e : csb c d -> cneut_id c e <-> cneut_id d e.
Proof.
  intros (_ & _ & H & H'); split; intros (m & A & a0 & a1 & r & dl & X).
  - destruct (H m) as (m' & K); pose proof (K dvar) as S; rewrite X in S.
    destruct (d m' dvar) eqn:Ed; simpl in S; try contradiction.
    destruct S as [<- (sg & tau & HA & _)].
    first [destruct t; try discriminate; exists m'; do 5 eexists; exact Ed
          | subst; cbn in Ed; exists m'; do 5 eexists; exact Ed].
  - destruct (H' m) as (m' & K); pose proof (K dvar) as S; rewrite X in S.
    destruct (c m' dvar) eqn:Ec; simpl in S; try contradiction.
    destruct S as [-> (sg & tau & HA & _)].
    first [destruct t; try discriminate; exists m'; do 5 eexists; exact Ec
          | subst; cbn in Ec; exists m'; do 5 eexists; exact Ec].
Qed.

Lemma vsub_out g x x' : vsub g x x' -> vsub g (vout x) (vout x').
Proof.
  intros H sigma; unfold vout; pose proof (H sigma) as H0.
  destruct (x sigma); destruct (x' sigma); simpl in H0; try contradiction; simpl;
    first [exact I | reflexivity | exact H0 | apply rsub_bot].
Qed.

Lemma vsup_out g x x' : vsup g x x' -> vsup g (vout x) (vout x').
Proof.
  intros H sigma; unfold vout; pose proof (H sigma) as H0.
  destruct (x sigma); destruct (x' sigma); simpl in H0; try contradiction; simpl;
    first [exact I | reflexivity | exact H0].
Qed.

Lemma vsub_idpath g x x' : vsub g x x' -> vsub g (vidpath x) (vidpath x').
Proof.
  intros H sigma; unfold vidpath; pose proof (H sigma) as H0.
  destruct (x sigma); destruct (x' sigma); simpl in H0; try contradiction; simpl;
    first [exact I | reflexivity | apply H0 | apply rsub_bot].
Qed.

Lemma vsup_idpath g x x' : vsup g x x' -> vsup g (vidpath x) (vidpath x').
Proof.
  intros H sigma; unfold vidpath; pose proof (H sigma) as H0.
  destruct (x sigma); destruct (x' sigma); simpl in H0; try contradiction; simpl;
    first [exact I | reflexivity | apply H0].
Qed.

Lemma csb_out c d : csb c d -> csb (cout c) (cout d).
Proof.
  intros (Cc & Cd & H & H'); split; [apply creg_out, Cc | split; [apply creg_out, Cd | split]];
    intros m; [destruct (H m) as (m' & K) | destruct (H' m) as (m' & K)]; exists m';
    [apply vsub_out, K | apply vsup_out, K].
Qed.

Lemma csb_idpath c d : csb c d -> csb (cidpath c) (cidpath d).
Proof.
  intros (Cc & Cd & H & H'); split; [apply creg_idpath, Cc | split; [apply creg_idpath, Cd | split]];
    intros m; [destruct (H m) as (m' & K) | destruct (H' m) as (m' & K)]; exists m';
    [apply vsub_idpath, K | apply vsup_idpath, K].
Qed.

(** * Closures of sums and identity types *)

Lemma cclo_sb_sum_l A B rho delta A' B' rho' delta' :
  cclo_sb (TSum A B) rho delta (TSum A' B') rho' delta' -> cclo_sb A rho delta A' rho' delta'.
Proof. apply cclo_sb_map; intros sg tau E; injection E as EA _; exact EA. Qed.

Lemma cclo_sb_sum_r A B rho delta A' B' rho' delta' :
  cclo_sb (TSum A B) rho delta (TSum A' B') rho' delta' -> cclo_sb B rho delta B' rho' delta'.
Proof. apply cclo_sb_map; intros sg tau E; injection E as _ EB; exact EB. Qed.

Lemma cclo_sb_id_ty A a0 a1 rho delta A' a0' a1' rho' delta' :
  cclo_sb (TId A a0 a1) rho delta (TId A' a0' a1') rho' delta' -> cclo_sb A rho delta A' rho' delta'.
Proof. apply cclo_sb_map; intros sg tau E; injection E as EA _ _; exact EA. Qed.

(** An identity type's path type, whose type line is constant. *)
Lemma cclo_sb_id_path A a0 a1 rho delta A' a0' a1' rho' delta' :
  cclo_sb (TId A a0 a1) rho delta (TId A' a0' a1') rho' delta' ->
  cclo_sb (TPath (ty_dshift A) a0 a1) rho delta (TPath (ty_dshift A') a0' a1') rho' delta'.
Proof.
  apply cclo_sb_map; intros sg tau E; injection E as EA E0 E1.
  subst; cbn [ty_subst ty_dsubst]; rewrite ty_dshift_sub; reflexivity.
Qed.

(** * Examples *)

(** A regular computation reads an injection on the left exactly when
    it does, related to itself. *)
Example cinl_sb_refl c : creg c -> cinl c <-> cinl c.
Proof. intros C; exact (cinl_sb c c (csb_refl c C)). Qed.
