(** The agreement of C5's gluing family (GluingAgree.v) at the clauses of path
    and Glue types, from the agreement at their parts. Part (n5d2) of C5's
    Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingAgreeGlue.v
    (CartesianUniverses). Departure: a cofibration's decision at a stage is
    C1a-Conj's ([FacesStages.decide_stage_sat]).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require FacesStages.
From Loquat.CartesianTarget Require Export GluingAgree.
Import ListNotations.

(** * Paths *)

Section Paths.
  Variables (a0 a1 a0' a1' : tm) (rho rho' : cenv) (delta delta' : stage)
    (PA PA' : stage -> dim -> gtype) (EA EA' : stage -> dim -> gterm).
  Hypothesis SA : forall s r, gty_same (PA s r) (PA' s r).
  Hypothesis H0 : forall Gamma T t, EA dvar d0 Gamma T t (ceval a0 rho delta) <-> EA' dvar d0 Gamma T t (ceval a0' rho' delta').
  Hypothesis H1 : forall Gamma T t, EA dvar d1 Gamma T t (ceval a1 rho delta) <-> EA' dvar d1 Gamma T t (ceval a1' rho' delta').

  Lemma gpath_parts_agree Gamma T1 t0 t1 :
    gpath_parts a0 a1 rho delta PA EA Gamma T1 t0 t1 <-> gpath_parts a0' a1' rho' delta' PA' EA' Gamma T1 t0 t1.
  Proof.
    split; intros (HL & E0 & E1); split; [| split | | split].
    - intros s r; exact (proj1 (SA s r _ _) (HL s r)).
    - exact (proj1 (H0 _ _ _) E0).
    - exact (proj1 (H1 _ _ _) E1).
    - intros s r; exact (proj2 (SA s r _ _) (HL s r)).
    - exact (proj2 (H0 _ _ _) E0).
    - exact (proj2 (H1 _ _ _) E1).
  Qed.

  Lemma gpath_ty_agree A A' : gty_same (tyof (TPath A a0 a1) rho delta) (tyof (TPath A' a0' a1') rho' delta') ->
    gty_same (gpath_ty A a0 a1 rho delta PA EA) (gpath_ty A' a0' a1' rho' delta' PA' EA').
  Proof.
    intros St Gamma T; split; intros (Ht & T1 & t0 & t1 & E1 & Hp).
    - split; [exact (proj1 (St _ _) Ht) |]; exists T1, t0, t1; exact (Logic.conj E1 (proj1 (gpath_parts_agree _ _ _ _) Hp)).
    - split; [exact (proj2 (St _ _) Ht) |]; exists T1, t0, t1; exact (Logic.conj E1 (proj2 (gpath_parts_agree _ _ _ _) Hp)).
  Qed.

  Lemma gpath_tm_agree A A' Gamma T u c c' :
    gty_same (tyof (TPath A a0 a1) rho delta) (tyof (TPath A' a0' a1') rho' delta') -> creg c -> creg c' ->
    (forall r Delta X t, EA dvar r Delta X t (cpapp c r) <-> EA' dvar r Delta X t (cpapp c' r)) ->
    gpath_tm A a0 a1 rho delta PA EA Gamma T u c <-> gpath_tm A' a0' a1' rho' delta' PA' EA' Gamma T u c'.
  Proof.
    intros St Rc Rc' Hp; split; intros (Hb0 & T1 & t0 & t1 & E1 & Hq & H).
    - split; [exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ St Rc' Hb0) |]; exists T1, t0, t1.
      split; [exact E1 | split; [exact (proj1 (gpath_parts_agree _ _ _ _) Hq) |]].
      intros r; exact (proj1 (Hp r _ _ _) (H r)).
    - split; [exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ (gty_same_sym _ _ St) Rc Hb0) |]; exists T1, t0, t1.
      split; [exact E1 | split; [exact (proj2 (gpath_parts_agree _ _ _ _) Hq) |]].
      intros r; exact (proj2 (Hp r _ _ _) (H r)).
  Qed.
End Paths.

(** * Glue types *)

(** Cofibrations that hold at the same later stages entail one another. *)
Lemma entails_stages a a' delta delta' a1 :
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = decide [] (csubst (dcomp sigma delta') a')) ->
  (entails [a1] (csubst delta a) -> entails [a1] (csubst delta' a')) /\
  (entails [csubst delta a] a1 -> entails [csubst delta' a'] a1).
Proof.
  intros H.
  assert (S : forall s, sat s (csubst delta' a') -> sat s (csubst delta a)).
  { intros s Hs; apply FacesStages.decide_stage_sat; rewrite H; apply FacesStages.decide_stage_sat, Hs. }
  assert (S' : forall s, sat s (csubst delta a) -> sat s (csubst delta' a')).
  { intros s Hs; apply FacesStages.decide_stage_sat; rewrite <- H; apply FacesStages.decide_stage_sat, Hs. }
  split; intros E; apply entails_complete; intros s Hs; pose proof (entails_sound _ _ E s) as Hm.
  - apply S', Hm, Hs.
  - apply Hm; intros c [<- | []]; apply S, Hs; left; reflexivity.
Qed.

Section Glue.
  Variables (a a' : cof) (T T' : ty) (f f' : tm) (B B' : ty) (rho rho' : cenv) (delta delta' : stage)
    (PB PB' PT PT' : stage -> gtype) (EB EB' EF EF' : stage -> gterm).
  Hypothesis Hdec : forall sigma, decide [] (csubst (dcomp sigma delta) a)
                                  = decide [] (csubst (dcomp sigma delta') a').
  Hypothesis SB : forall s, gty_same (PB s) (PB' s).
  Hypothesis ST : forall s, decide [] (csubst (dcomp s delta) a) = true -> gty_same (PT s) (PT' s).
  Hypothesis SF : forall s, decide [] (csubst (dcomp s delta) a) = true -> forall Gamma X u,
    EF s Gamma X u (ceval f (cenv_shift s rho) (dcomp s delta)) <->
    EF' s Gamma X u (ceval f' (cenv_shift s rho') (dcomp s delta')).
  Hypothesis SG : forall s, decide [] (csubst (dcomp s delta) a) = true -> forall Gamma X u,
    gequiv_tie T f B (cenv_shift s rho) (dcomp s delta) Gamma X u <->
    gequiv_tie T' f' B' (cenv_shift s rho') (dcomp s delta') Gamma X u.
  Hypothesis SN : forall s, decide [] (csubst (dcomp s delta) a) = true -> forall Gamma X u,
    gequiv_nf T f B (cenv_shift s rho) (dcomp s delta) Gamma X u <->
    gequiv_nf T' f' B' (cenv_shift s rho') (dcomp s delta') Gamma X u.

  Lemma gglue_parts_agree Gamma a1 T1 f1 B1 :
    gglue_parts a T f B rho delta PB PT EF Gamma a1 T1 f1 B1 <-> gglue_parts a' T' f' B' rho' delta' PB' PT' EF' Gamma a1 T1 f1 B1.
  Proof.
    pose proof (entails_stages _ _ _ _ a1 Hdec) as [S1 S2].
    assert (Hsym : forall sigma, decide [] (csubst (dcomp sigma delta') a') = decide [] (csubst (dcomp sigma delta) a))
      by (intros sigma; symmetry; apply Hdec).
    pose proof (entails_stages _ _ _ _ a1 Hsym) as [S3 S4].
    split; intros (Ha1 & Ha2 & HB & H).
    - split; [exact (S1 Ha1) | split; [exact (S2 Ha2) | split]].
      + intros s; exact (proj1 (SB s _ _) (HB s)).
      + intros sigma Hs; assert (Hs' := eq_trans (Hdec sigma) Hs).
        destruct (H sigma Hs') as (H1 & H2 & H3 & H4).
        exact (Logic.conj (proj1 (ST _ Hs' _ _) H1) (Logic.conj (proj1 (SF _ Hs' _ _ _) H2)
          (Logic.conj (proj1 (SG _ Hs' _ _ _) H3) (proj1 (SN _ Hs' _ _ _) H4)))).
    - split; [exact (S3 Ha1) | split; [exact (S4 Ha2) | split]].
      + intros s; exact (proj2 (SB s _ _) (HB s)).
      + intros sigma Hs; assert (Hs' := eq_trans (Hsym sigma) Hs).
        destruct (H sigma Hs') as (H1 & H2 & H3 & H4).
        exact (Logic.conj (proj2 (ST _ Hs _ _) H1) (Logic.conj (proj2 (SF _ Hs _ _ _) H2)
          (Logic.conj (proj2 (SG _ Hs _ _ _) H3) (proj2 (SN _ Hs _ _ _) H4)))).
  Qed.

  Lemma gglue_ty_agree : gty_same (tyof (TGlue a T f B) rho delta) (tyof (TGlue a' T' f' B') rho' delta') ->
    gty_same (gglue_ty a T f B rho delta PB PT EF) (gglue_ty a' T' f' B' rho' delta' PB' PT' EF').
  Proof.
    intros St Gamma X; split; intros (Ht & a1 & T1 & f1 & B1 & E1 & Hp).
    - split; [exact (proj1 (St _ _) Ht) |]; exists a1, T1, f1, B1;
        exact (Logic.conj E1 (proj1 (gglue_parts_agree _ _ _ _ _) Hp)).
    - split; [exact (proj2 (St _ _) Ht) |]; exists a1, T1, f1, B1;
        exact (Logic.conj E1 (proj2 (gglue_parts_agree _ _ _ _ _) Hp)).
  Qed.

  Lemma gglue_tm_agree Gamma X u c c' :
    gty_same (tyof (TGlue a T f B) rho delta) (tyof (TGlue a' T' f' B') rho' delta') -> creg c -> creg c' ->
    (forall Delta Y t, EB dvar Delta Y t (cunglue a rho delta (ceval f rho delta) c) <->
       EB' dvar Delta Y t (cunglue a' rho' delta' (ceval f' rho' delta') c')) ->
    gglue_tm a T f B rho delta PB EB PT EF Gamma X u c <->
    gglue_tm a' T' f' B' rho' delta' PB' EB' PT' EF' Gamma X u c'.
  Proof.
    intros St Rc Rc' Hu; split; intros (Hb0 & a1 & T1 & f1 & B1 & E1 & Hp & H).
    - split; [exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ St Rc' Hb0) |]; exists a1, T1, f1, B1.
      exact (Logic.conj E1 (Logic.conj (proj1 (gglue_parts_agree _ _ _ _ _) Hp) (proj1 (Hu _ _ _) H))).
    - split; [exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ (gty_same_sym _ _ St) Rc Hb0) |]; exists a1, T1, f1, B1.
      exact (Logic.conj E1 (Logic.conj (proj2 (gglue_parts_agree _ _ _ _ _) Hp) (proj2 (Hu _ _ _) H))).
  Qed.
End Glue.

(** * Examples *)

Example entails_stages_self a delta a1 : entails [a1] (csubst delta a) -> entails [a1] (csubst delta a).
Proof. exact (proj1 (entails_stages a a delta delta a1 (fun _ => eq_refl))). Qed.
