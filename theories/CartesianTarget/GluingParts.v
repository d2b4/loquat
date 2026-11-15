(** The normal types of the parts of a type glued to a closure of C5's gluing
    family (Gluing.v), which a neutral's normal form names: a relation of
    the family holds [tyof], and types that read one normal type at
    pointwise equal closures are equal, by [nfty_of_unique]; so from a Π or
    Σ type's clause, by the family at a variable reflected at the domain,
    and from a path type's clause at a fresh dimension, the parts are
    related to the normal types the closure reads. Part (n5d2) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingParts.v (CartesianUniverses),
    with the cases of C5's new clauses.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingAgree GluingConvParts.
From Loquat.CartesianTarget Require Import GluingTieLaws NbeRbEl NbeRbGlue NbeRbSigma NfOfUnique NbeRegularRead.
Import ListNotations.

(** * Types *)

(** A closure's relation on types holds [tyof]. *)
Lemma glu_tyof l G A rho delta P E : glu_ l G A rho delta P E -> cereg rho ->
  forall Gamma T, P Gamma T -> tyof A rho delta Gamma T.
Proof.
  induction 1 as
    [ rho delta P E HP HE | rho delta P E HP HE | rho delta P E HP HE | rho delta P E HP HE | rho delta P E HP HE | j rho delta P E Hj HP HE
    | A B rho delta PA EA PB EB P E HA IHA HB IHB HP HE
    | A B rho delta PA EA PB EB P E HA IHA HB IHB HP HE
    | A a0 a1 rho delta PA EA P E HA IHA HP HE
    | A B rho delta PA EA PB EB P E HA IHA HB IHB HP HE
    | A a0 a1 rho delta PA EA PP EP P E HA IHA HPP IHP HP HE
    | a T f B rho delta PB EB PT ET PF EF P E Hoff HB IHB HT IHT HF IHF HP HE
    | a T f B rho delta P E Hon HT IHT | t rho delta A1 delta1 P E Hc HD IHD
    | t rho delta e P E Hn HP HE ]; intros Gr Gamma X H.
  1-6: exact (proj1 (HP _ _) H).
  1-5: exact (proj1 (proj1 (HP _ _) H)).
  - exact (proj1 (proj1 (HP _ _) H)).
  - destruct (IHT Gr _ _ H) as (N & Hr & Hn); exists N; split; [exact (crbty_glue_on _ _ _ _ _ _ _ Gr Hon Hr) | exact Hn].
  - destruct (IHD (cereg_code _ _ (creg_eval _ _ _ Gr)) _ _ H) as (N & Hr & Hn).
    exists N; split; [exact (crbty_el_of _ _ _ _ _ _ Gr Hc Hr) | exact Hn].
  - exact (proj1 (HP _ _) H).
Qed.

(** A glued term's type is related to the closure. *)
Lemma glu_tm_tyof l G A rho delta P E : glu_ l G A rho delta P E -> cereg rho ->
  forall Gamma T u c, E Gamma T u c -> tyof A rho delta Gamma T.
Proof.
  induction 1 as
    [ rho delta P E HP HE | rho delta P E HP HE | rho delta P E HP HE | rho delta P E HP HE | rho delta P E HP HE | j rho delta P E Hj HP HE
    | A B rho delta PA EA PB EB P E HA IHA HB IHB HP HE
    | A B rho delta PA EA PB EB P E HA IHA HB IHB HP HE
    | A a0 a1 rho delta PA EA P E HA IHA HP HE
    | A B rho delta PA EA PB EB P E HA IHA HB IHB HP HE
    | A a0 a1 rho delta PA EA PP EP P E HA IHA HPP IHP HP HE
    | a T f B rho delta PB EB PT ET PF EF P E Hoff HB IHB HT IHT HF IHF HP HE
    | a T f B rho delta P E Hon HT IHT | t rho delta A1 delta1 P E Hc HD IHD
    | t rho delta e P E Hn HP HE ]; intros Gr Gamma X u c H;
    try (apply HE in H; exact (proj2 (proj2 (proj1 H)))).
  - destruct (IHT Gr _ _ _ _ H) as (N & Hr & Hn); exists N; split; [exact (crbty_glue_on _ _ _ _ _ _ _ Gr Hon Hr) | exact Hn].
  - destruct (IHD (cereg_code _ _ (creg_eval _ _ _ Gr)) _ _ _ _ H) as (N & Hr & Hn).
    exists N; split; [exact (crbty_el_of _ _ _ _ _ _ Gr Hc Hr) | exact Hn].
Qed.

(** What [tyof] says of a normal type the closure reads. *)
Lemma tyof_read C rho delta Gamma T N : cereg rho -> tyof C rho delta Gamma T -> crbty C rho delta N ->
  nfty_of Gamma T N /\ nbety Gamma T N.
Proof.
  intros Gr (N0 & H & Hn & Hb) H'; rewrite <- (crbty_unique _ _ _ _ _ Gr H H'); exact (Logic.conj Hn Hb).
Qed.

(** Types that read one normal type at pointwise equal closures are equal,
    with no inversion of type equality. *)
Lemma tyof_unique A rho rho' delta delta' Gamma T T' : cereg rho -> ceenv rho' rho -> seq delta' delta ->
  tyof A rho delta Gamma T -> tyof A rho' delta' Gamma T' -> ty_eq [] Gamma T T'.
Proof.
  intros Gr Er Ed H H'; pose proof (tyof_ext _ _ _ _ _ _ _ Er Ed H') as (N & Hr & Hn & _).
  exact (nfty_of_unique _ _ _ _ (proj1 (tyof_read _ _ _ _ _ _ Gr H Hr)) Hn).
Qed.

(** * Π and Σ *)

(** The variable of a Π or Σ type's family, at a closure's stage. *)
Definition cvar0 (A : ty) (rho : cenv) (delta : stage) : comp :=
  creflect A (cenv_ren S rho) delta (var 0).

(** At a stage, given the variable related and glued at the domain, the
    parts' normal types are those of the closure. *)
Lemma gfam_parts l G A B rho delta PA EA PB EB Gamma T1 T2 sigma :
  cereg rho -> wf_ctx [] (dctx sigma Gamma) ->
  (forall xi s, glu_ l G A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
     glu_ l G B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)) ->
  cper A (cenv_ren S (cenv_shift sigma rho)) (dcomp sigma delta)
    (cvar0 A (cenv_shift sigma rho) (dcomp sigma delta)) (cvar0 A (cenv_shift sigma rho) (dcomp sigma delta)) ->
  gout EA S sigma (ty_dsubst sigma T1 :: dctx sigma Gamma) (ty_ren S (ty_dsubst sigma T1)) (var 0)
    (cvar0 A (cenv_shift sigma rho) (dcomp sigma delta)) ->
  gfam A rho delta PA EA PB Gamma T1 T2 ->
  exists NA NB, crbty A (cenv_ren (fun n => n) (cenv_shift sigma rho)) (dcomp sigma delta) NA /\
    crbty B (ccons (cvar0 A (cenv_shift sigma rho) (dcomp sigma delta)) (cenv_ren S (cenv_shift sigma rho)))
      (dcomp sigma delta) NB /\
    nfty_of (dctx sigma Gamma) (ty_dsubst sigma T1) NA /\
    nfty_of (ty_dsubst sigma T1 :: dctx sigma Gamma) (ty_dsubst sigma T2) NB.
Proof.
  intros Gr Wc HA HB Px Hv Hf.
  assert (Rr := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr)).
  destruct (proj2 Hf sigma (fun n => n) _ (ren_ok_id _) Wc) as [H1 _]; rewrite ty_ren_id in H1.
  destruct (glu_tyof _ _ _ _ _ _ _ (HA _ _) (Rr _ _) _ _ H1) as (NA & RA & Na & _).
  assert (Wc' : wf_ctx [] (ty_dsubst sigma T1 :: dctx sigma Gamma))
    by exact (C_cons _ _ _ Wc (nfty_of_wf _ _ _ Na)).
  destruct (proj2 Hf sigma S _ (ren_ok_shift _ _) Wc') as [_ H2].
  specialize (H2 (var 0) _ Px Hv (gtie_var0 _ _ _ _ _ (cereg_shift sigma _ Gr) (gty_rel_dsubst sigma _ _ _ _ _ Gr (proj1 Hf))));
    rewrite ty_subst1_var0_shift in H2.
  pose proof (proj1 (cper_reg _ _ _ _ _ Px)) as Rx.
  destruct (glu_tyof _ _ _ _ _ _ _ (HB _ _ _ Px) (cereg_ccons _ _ Rx (Rr _ _)) _ _ H2) as (NB & RB & Nb & _).
  exists NA, NB; split; [exact RA | split; [exact RB | split; assumption]].
Qed.

(** At the identity stage, the type's own normal type, from its parts'. *)
Section Identity.
  Variables (l : nat) (G : nat -> ty -> cenv -> stage -> gtype) (A B : ty) (rho : cenv) (delta : stage)
    (PA : (nat -> nat) -> stage -> gtype) (EA : (nat -> nat) -> stage -> gterm)
    (PB : (nat -> nat) -> stage -> comp -> gtype) (EB : (nat -> nat) -> stage -> comp -> gterm)
    (Gamma : list ty) (T1 T2 : ty).
  Hypothesis Gr : cereg rho.
  Hypothesis Wc : wf_ctx [] Gamma.
  Hypothesis HA : forall xi s, glu_ l G A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s).
  Hypothesis HB : forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
     glu_ l G B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x).
  Hypothesis Px : cper A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta)
    (cvar0 A (cenv_shift dvar rho) (dcomp dvar delta)) (cvar0 A (cenv_shift dvar rho) (dcomp dvar delta)).
  Hypothesis Hv : gout EA S dvar (T1 :: Gamma) (ty_ren S T1) (var 0)
    (cvar0 A (cenv_shift dvar rho) (dcomp dvar delta)).
  Hypothesis Hf : gfam A rho delta PA EA PB Gamma T1 T2.

  Lemma gfam_parts_id : exists NA NB, crbty A rho delta NA /\
    crbty B (ccons (creflect A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta) (var 0))
               (cenv_ren S (cenv_shift dvar rho))) (dcomp dvar delta) NB /\
    nfty_of Gamma T1 NA /\ nfty_of (T1 :: Gamma) T2 NB.
  Proof.
    pose proof (gfam_parts l G A B rho delta PA EA PB EB Gamma T1 T2 dvar Gr) as H.
    rewrite !ty_dsubst_id, dctx_id in H.
    destruct (H Wc HA HB Px Hv Hf) as (NA & NB & RA & RB & Na & Nb).
    exists NA, NB; split; [| exact (Logic.conj RB (Logic.conj Na Nb))].
    exact (crbty_ext _ _ _ _ _ _ (ceenv_ren_id_shift _ Gr) (dcomp_id_l _) RA).
  Qed.

  Lemma gpi_parts : tyof (TPi A B) rho delta Gamma (TPi T1 T2) ->
    exists NA NB, crbty (TPi A B) rho delta (TPi NA NB) /\ nfty_of Gamma T1 NA /\
      nfty_of (T1 :: Gamma) T2 NB /\ nbety Gamma (TPi T1 T2) (TPi NA NB).
  Proof.
    intros Ht; destruct gfam_parts_id as (NA & NB & RA & RB & Na & Nb); exists NA, NB.
    pose proof (crbty_pi_of _ _ _ _ _ _ Gr RA RB) as R.
    exact (Logic.conj R (Logic.conj Na (Logic.conj Nb (proj2 (tyof_read _ _ _ _ _ _ Gr Ht R))))).
  Qed.

  Lemma gsigma_parts : tyof (TSigma A B) rho delta Gamma (TSigma T1 T2) ->
    exists NA NB, crbty (TSigma A B) rho delta (TSigma NA NB) /\ nfty_of Gamma T1 NA /\
      nfty_of (T1 :: Gamma) T2 NB /\ nbety Gamma (TSigma T1 T2) (TSigma NA NB).
  Proof.
    intros Ht; destruct gfam_parts_id as (NA & NB & RA & RB & Na & Nb); exists NA, NB.
    pose proof (crbty_sigma_of _ _ _ _ _ _ Gr RA RB) as R.
    exact (Logic.conj R (Logic.conj Na (Logic.conj Nb (proj2 (tyof_read _ _ _ _ _ _ Gr Ht R))))).
  Qed.
End Identity.

(** * Paths *)

Lemma crbty_path_inv A a0 a1 rho delta N : crbty (TPath A a0 a1) rho delta N ->
  exists NA n0 n1, N = TPath NA n0 n1 /\
    crbty A (cenv_shift dshift rho) (dscons (dvar 0) (dcomp dshift delta)) NA.
Proof.
  intros ([| n] & Hm); [discriminate |]; cbn in Hm.
  destruct (readback_ty n A _ _) as [NA |] eqn:E; [| discriminate].
  destruct (readback n A _ (dscons d0 delta) _) as [n0 |]; [| discriminate].
  destruct (readback n A _ (dscons d1 delta) _) as [n1 |]; [| discriminate].
  injection Hm as <-; exists NA, n0, n1; split; [reflexivity | exists (S n)].
  exact (readback_ty_le _ _ _ _ _ _ _ _ (le_S _ _ (le_n _)) (env_le_refl _) (seq_refl _) E).
Qed.

(** At a fresh dimension, the line's normal type is that of the closure;
    the endpoints' normal forms are those the closure reads. *)
Lemma gpath_parts_nfty l G A a0 a1 rho delta PA EA Gamma T1 t0 t1 : cereg rho ->
  (forall s r, glu_ l G A (cenv_shift s rho) (dscons r (dcomp s delta)) (PA s r) (EA s r)) ->
  tyof (TPath A a0 a1) rho delta Gamma (TPath T1 t0 t1) ->
  gpath_parts a0 a1 rho delta PA EA Gamma T1 t0 t1 ->
  exists NA n0 n1, crbty (TPath A a0 a1) rho delta (TPath NA n0 n1) /\
    nfty_of (dshift_ctx Gamma) T1 NA /\ nbety Gamma (TPath T1 t0 t1) (TPath NA n0 n1).
Proof.
  intros Gr HA (N & Hr & _ & Hb) (HL & _ & _).
  destruct (crbty_path_inv _ _ _ _ _ _ Hr) as (NA & n0 & n1 & -> & RA).
  exists NA, n0, n1; split; [exact Hr | split; [| exact Hb]].
  pose proof (HL dshift (dvar 0)) as H; rewrite ty_dsubst_dscons_shift, dctx_dshift in H.
  exact (proj1 (tyof_read _ _ _ _ _ _ (cereg_shift _ _ Gr)
    (glu_tyof _ _ _ _ _ _ _ (HA _ _) (cereg_shift _ _ Gr) _ _ H) RA)).
Qed.

(** * Examples *)

Example tyof_unique_self A rho delta Gamma T : cereg rho -> tyof A rho delta Gamma T -> ty_eq [] Gamma T T.
Proof. intros Gr H; exact (tyof_unique _ _ _ _ _ _ _ _ Gr (ceenv_refl _) (seq_refl _) H H). Qed.
