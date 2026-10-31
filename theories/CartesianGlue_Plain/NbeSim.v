(** The relation [cper] of C2-Plain's completeness model (NbePer.v)
    under renaming of term variables in its type: a type renamed by [ξ]
    relates under an environment as the type relates under the
    environment read through [ξ], and similar computations (EvalSimilar.v)
    relate alike. So a weakened type relates as the type, as related
    substitutions under a binder need (NbeSubst.v). And one side of a
    relation moves along similar, cofinal or pointwise equal
    computations.

    Source: Written here, following C2's NbeSim.v and NbeSubst.v
    (CartesianGlue), whose [cper_ty_ren] this is, for the fragment.
    Departure: C2 proves similarity of closures for [cper] and [cteq]
    together, its readings holding closures; C2-Plain's [cper] reads no
    [cteq] and its readings no closures, so only [cper] is proved here,
    by induction on the type, with EvalSimilar.v's similarity lifted to
    computations. C2's file follows Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §3.5 (p. 26, footnote 8).

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NbePerExt, CartesianGlue_Plain.NbeCofinal,
    CartesianGlue_Plain.EvalSimilar, CartesianGlue.ContextLaws,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianGlue Require Import ContextLaws.
From Loquat.CartesianGlue_Plain Require Export NbePerExt NbeCofinal EvalSimilar.
Import ListNotations.

(** * Similar computations *)

Definition csim (c d : comp) : Prop := forall m, vsim (c m) (d m).

(** [cesim ξ ρ ρ']: the environment [ρ] read through [ξ] is similar to
    [ρ']. *)
Definition cesim (xi : nat -> nat) (rho rho' : cenv) : Prop :=
  forall k, csim (rho (xi k)) (rho' k).

Lemma csim_refl c : csim c c.
Proof. intros m; apply vsim_refl. Qed.

Lemma csim_shift tau c d : csim c d -> csim (comp_shift tau c) (comp_shift tau d).
Proof. intros H m sigma; apply H. Qed.

Lemma cesim_shift xi tau rho rho' :
  cesim xi rho rho' -> cesim xi (cenv_shift tau rho) (cenv_shift tau rho').
Proof. intros H k; apply csim_shift, H. Qed.

Lemma csim_eval t xi rho rho' delta delta' : cesim xi rho rho' -> seq delta delta' ->
  csim (ceval (tm_ren xi t) rho delta) (ceval t rho' delta').
Proof. intros H Hd m; exact (proj1 (eval_sim m) t xi _ _ _ _ (fun k => H k m) Hd). Qed.

Lemma csim_unglue a e xi rho rho' delta delta' c c' :
  cesim xi rho rho' -> seq delta delta' -> csim c c' ->
  csim (cunglue a (tm_ren xi e) rho delta c) (cunglue a e rho' delta' c').
Proof.
  intros H Hd Hc m; exact (proj1 (proj2 (eval_sim m)) xi a e _ _ _ _ _ _ (fun k => H k m) Hd (Hc m)).
Qed.

(** * Booleans *)

Lemma rnfs_sim a b : rsim a b -> rnfs a <-> rnfs b.
Proof.
  destruct a as [t | A rho delta e | a |]; intros H; simpl in H.
  - subst; reflexivity.
  - destruct b; try contradiction; split; intros [E | (? & E)]; discriminate.
  - destruct b; try contradiction; split; intros [E | (? & E)]; discriminate.
  - subst; reflexivity.
Qed.

Lemma cnf_sim c d sigma t : csim c d -> cnf c sigma t <-> cnf d sigma t.
Proof.
  intros H; split; apply evnf_ext; intros n; rewrite (rnfo_sim _ _ (H n sigma)); reflexivity.
Qed.

Lemma cbool_sim c d : csim c d -> cbool c <-> cbool d.
Proof.
  intros H; unfold cbool, cstable; split; intros (N & St); split.
  - intros m sigma; apply (rnfs_sim _ _ (H m sigma)), N.
  - intros sigma s t Ht Hn; apply (cnf_sim _ _ _ _ H), St; [exact Ht |].
    apply (cnf_sim _ _ _ _ H), Hn.
  - intros m sigma; apply (rnfs_sim _ _ (H m sigma)), N.
  - intros sigma s t Ht Hn; apply (cnf_sim _ _ _ _ H), St; [exact Ht |].
    apply (cnf_sim _ _ _ _ H), Hn.
Qed.

(** * The theorem *)

Definition cper_sim_at (A : ty) : Prop := forall xi rho rho' delta delta' c c' d d',
  cereg rho -> cereg rho' -> cesim xi rho rho' -> seq delta delta' ->
  csim c d -> csim c' d' -> creg c -> creg c' -> creg d -> creg d' ->
  cper (ty_ren xi A) rho delta c c' <-> cper A rho' delta' d d'.

Theorem cper_sim A : cper_sim_at A.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT e B IHB];
    intros xi rho rho' delta delta' c c' d d' G G' Hr Hd Hc Hc' Rc Rc' Rd Rd';
    cbn [ty_ren cper].
  1-4: split; intros (_ & _ & H); [split; [exact Rd | split; [exact Rd' |]]
                                   | split; [exact Rc | split; [exact Rc' |]]].
  3-8: contradiction.
  - (* bool *)
    destruct H as (S & S' & H); split; [apply (cbool_sim _ _ Hc), S |].
    split; [apply (cbool_sim _ _ Hc'), S' |].
    intros sigma; destruct (H sigma) as (t & H1 & H2); exists t.
    split; [apply (cnf_sim _ _ _ _ Hc), H1 | apply (cnf_sim _ _ _ _ Hc'), H2].
  - destruct H as (S & S' & H); split; [apply (cbool_sim _ _ Hc), S |].
    split; [apply (cbool_sim _ _ Hc'), S' |].
    intros sigma; destruct (H sigma) as (t & H1 & H2); exists t.
    split; [apply (cnf_sim _ _ _ _ Hc), H1 | apply (cnf_sim _ _ _ _ Hc'), H2].
  - (* Glue: on its cofibration by [T]; off it, by [unglue], whose
       renamed equivalence is similar, and by [T] at later stages. *)
    rewrite <- (csubst_seq _ _ a Hd).
    assert (Ht : forall sigma, cper (ty_ren xi T) (cenv_shift sigma rho) (dcomp sigma delta)
                   (comp_shift sigma c) (comp_shift sigma c')
                 <-> cper T (cenv_shift sigma rho') (dcomp sigma delta')
                   (comp_shift sigma d) (comp_shift sigma d')).
    { intros sigma; apply IHT; try (apply cereg_shift; assumption);
        try (apply creg_shift; assumption);
        [apply cesim_shift, Hr | apply dcomp_seq; [apply seq_refl | exact Hd]
        | apply csim_shift, Hc | apply csim_shift, Hc']. }
    assert (Hb : cper (ty_ren xi B) rho delta (cunglue a (tm_ren xi e) rho delta c)
                   (cunglue a (tm_ren xi e) rho delta c')
                 <-> cper B rho' delta' (cunglue a e rho' delta' d) (cunglue a e rho' delta' d')).
    { apply IHB; try assumption; try (apply creg_unglue; assumption);
        apply csim_unglue; assumption. }
    destruct (decide [] (csubst delta a)) eqn:E.
    + split; intros (_ & _ & H); (split; [assumption | split; [assumption |]]);
        revert H; apply IHT; assumption.
    + split; intros (_ & _ & H1 & H2); (split; [assumption | split; [assumption |]]);
        (split; [apply Hb, H1 |]); intros sigma Hs;
        [rewrite <- (dec_seq _ _ _ _ Hd) in Hs | rewrite (dec_seq _ _ _ _ Hd) in Hs];
        apply Ht, H2, Hs.
Qed.

(** A type renamed by [ξ] relates as the type under the environment
    read through [ξ]. *)
Corollary cper_ty_ren A xi rho delta c c' : cereg rho ->
  cper (ty_ren xi A) rho delta c c' <-> cper A (fun k => rho (xi k)) delta c c'.
Proof.
  intros G.
  assert (G' : cereg (fun k => rho (xi k))) by (intros k; apply G).
  assert (E : creg c -> creg c' ->
            cper (ty_ren xi A) rho delta c c' <-> cper A (fun k => rho (xi k)) delta c c')
    by (intros Rc Rc'; apply cper_sim; try assumption;
        first [intros k; apply csim_refl | apply seq_refl | apply csim_refl]).
  split; intros H; destruct (cper_reg _ _ _ _ _ H) as (Rc & Rc'); apply (E Rc Rc'), H.
Qed.

(** Similar computations relate alike. *)
Corollary cper_csim_iff A rho delta c c' d d' : cereg rho ->
  creg c -> creg c' -> creg d -> creg d' -> csim c d -> csim c' d' ->
  cper A rho delta c c' <-> cper A rho delta d d'.
Proof.
  intros G Rc Rc' Rd Rd' Hc Hc'; rewrite <- (ty_ren_id A) at 1.
  apply cper_sim; try assumption; [intros k; apply csim_refl | apply seq_refl].
Qed.

(** A term renamed by [S] under an environment extended by any
    computation is similar to the term. *)
Lemma csim_eval_wk t x rho delta : csim (ceval (tm_ren S t) (ccons x rho) delta) (ceval t rho delta).
Proof. apply csim_eval; [intros k; apply csim_refl | apply seq_refl]. Qed.

(** * Moving one side of a relation *)

Lemma cper_l_sim X rho delta c c2 d : cereg rho -> creg c2 -> csim c2 c ->
  cper X rho delta c d -> cper X rho delta c2 d.
Proof.
  intros G R2 H P; destruct (cper_reg _ _ _ _ _ P) as (Rc & Rd).
  exact (proj2 (cper_csim_iff X rho delta c2 d c d G R2 Rd Rc Rd H (csim_refl d)) P).
Qed.

Lemma cper_lr_sim X rho delta c c2 d d2 : cereg rho -> creg c2 -> creg d2 ->
  csim c2 c -> csim d2 d -> cper X rho delta c d -> cper X rho delta c2 d2.
Proof.
  intros G R2 R2' H H' P; destruct (cper_reg _ _ _ _ _ P) as (Rc & Rd).
  exact (proj2 (cper_csim_iff X rho delta c2 d2 c d G R2 R2' Rc Rd H H') P).
Qed.

Lemma cper_l_ccof X rho delta c c2 d : cereg rho -> creg c2 -> ccof c c2 ->
  cper X rho delta c d -> cper X rho delta c2 d.
Proof.
  intros G R2 H P; destruct (cper_reg _ _ _ _ _ P) as (_ & Rd).
  exact (cper_cle _ _ _ _ _ _ _ _ G G (cenv_cof_refl _) H (ccof_refl d) R2 Rd P).
Qed.

Lemma cper_r_ccof X rho delta c d d2 : cereg rho -> creg d2 -> ccof d d2 ->
  cper X rho delta c d -> cper X rho delta c d2.
Proof.
  intros G R2 H P; destruct (cper_reg _ _ _ _ _ P) as (Rc & _).
  exact (cper_cle _ _ _ _ _ _ _ _ G G (cenv_cof_refl _) (ccof_refl c) H Rc R2 P).
Qed.

Lemma cper_l_eq X rho delta c c2 d : cereg rho -> creg c2 -> comp_eq c c2 ->
  cper X rho delta c d -> cper X rho delta c2 d.
Proof.
  intros G R2 H P; destruct (cper_reg _ _ _ _ _ P) as (_ & Rd).
  exact (cper_ext _ _ _ _ _ _ _ _ _ G G (ceenv_refl _) (seq_refl _) H (comp_eq_refl d) R2 Rd P).
Qed.

Lemma cper_r_eq X rho delta c d d2 : cereg rho -> creg d2 -> comp_eq d d2 ->
  cper X rho delta c d -> cper X rho delta c d2.
Proof.
  intros G R2 H P; destruct (cper_reg _ _ _ _ _ P) as (Rc & _).
  exact (cper_ext _ _ _ _ _ _ _ _ _ G G (ceenv_refl _) (seq_refl _) (comp_eq_refl c) H Rc R2 P).
Qed.

(** Evaluation of a variable reads the environment, from fuel [1] on. *)
Lemma ccof_var n rho delta : cereg rho -> ccof (ceval (var n) rho delta) (rho n).
Proof.
  intros G; split; intros m.
  - exists m; destruct m as [| m]; intros s; [exact I | apply rle_refl].
  - exists (S m); apply (proj1 (G n)); auto.
Qed.
