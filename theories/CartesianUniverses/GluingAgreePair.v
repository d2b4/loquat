(** The agreement of C4's gluing family (GluingAgree.v) at the clauses of Π
    and Σ types, from the agreement at their parts, and its instance at
    pointwise equal environments and equal stages, which the laws
    (GluingExt.v) read. Part (n4c3) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, for the clauses of GluingClauses.v.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingAgree,
    CartesianUniverses.NbeCperStat, CartesianUniverses.NbeCtx,
    CartesianUniverses.NbeRegular, CartesianUniverses.NbeSemDsubst,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stages.
From Loquat.CartesianUniverses Require Export GluingAgree.
From Loquat.CartesianUniverses Require Import NbeCperStat NbeCtx NbeRegular NbeSemDsubst.
Import ListNotations.

(** An argument at a stage of a closure's family, shifted, is one at every
    later stage. *)
Lemma cper_later A rho delta xi sigma tau x y : cereg rho ->
  cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) x y ->
  cper A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
    (comp_shift tau x) (comp_shift tau y).
Proof.
  intros Gr H; assert (Rr := cereg_ren xi _ (cereg_shift sigma _ Gr)).
  refine (cper_eenv _ _ _ _ _ _ _ (cereg_shift tau _ Rr) (cereg_ren _ _ (cereg_shift _ _ Gr)) _ _
            (cper_shift _ _ _ _ _ tau Rr H)).
  - exact (ceenv_ren xi _ _ (ceenv_shift_comp tau sigma rho Gr)).
  - exact (seq_sym _ _ (dcomp_assoc _ _ _)).
Qed.

Section Pairs.
  Variables (A A' : ty) (rho rho' : cenv) (delta delta' : stage)
    (PA PA' : (nat -> nat) -> stage -> gtype) (EA EA' : (nat -> nat) -> stage -> gterm)
    (PB PB' : (nat -> nat) -> stage -> comp -> gtype) (EB EB' : (nat -> nat) -> stage -> comp -> gterm)
    (RA : (nat -> nat) -> stage -> crel).
  Hypothesis Gr : cereg rho.
  Hypothesis CL : forall xi s x, RA xi s x x <-> cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x.
  Hypothesis CR : forall xi s x, RA xi s x x <-> cper A' (cenv_ren xi (cenv_shift s rho')) (dcomp s delta') x x.
  Hypothesis SA : forall xi s, gagree (RA xi s) (PA xi s) (EA xi s) (PA' xi s) (EA' xi s).
  Hypothesis SB : forall xi s x, RA xi s x x -> gty_same (PB xi s x) (PB' xi s x).
  Hypothesis SG : forall Gamma T, gty_rel Gamma T A rho delta <-> gty_rel Gamma T A' rho' delta'.

  Lemma gout_agree xi sigma Delta T b x : RA xi sigma x x ->
    (gout EA xi sigma Delta T b x <-> gout EA' xi sigma Delta T b x).
  Proof.
    intros Hx.
    assert (Hl : forall tau, RA xi (dcomp tau sigma) (comp_shift tau x) (comp_shift tau x))
      by (intros tau; apply CL, cper_later; [exact Gr | apply CL, Hx]).
    split; intros H tau.
    - exact (proj1 (proj2 (SA _ _) _ _ _ _ _ (Hl tau)) (H tau)).
    - exact (proj2 (proj2 (SA _ _) _ _ _ _ _ (Hl tau)) (H tau)).
  Qed.

  (** Between two computations the relation holds of at every later
      stage. *)
  Lemma gout_rel xi sigma Delta T b x y :
    (forall tau, RA xi (dcomp tau sigma) (comp_shift tau x) (comp_shift tau y)) ->
    (gout EA xi sigma Delta T b x <-> gout EA' xi sigma Delta T b y).
  Proof.
    intros Hl; split; intros H tau.
    - exact (proj1 (proj2 (SA _ _) _ _ _ _ _ (Hl tau)) (H tau)).
    - exact (proj2 (proj2 (SA _ _) _ _ _ _ _ (Hl tau)) (H tau)).
  Qed.

  Lemma gfam_agree Gamma T1 T2 :
    gfam A rho delta PA EA PB Gamma T1 T2 <-> gfam A' rho' delta' PA' EA' PB' Gamma T1 T2.
  Proof.
    split; intros [Ht H]; (split; [apply SG; exact Ht |]); intros sigma xi Delta Hxi HD;
      destruct (H sigma xi Delta Hxi HD) as [H1 H2]; split.
    - exact (proj1 (proj1 (SA _ _) _ _) H1).
    - intros b x Hx Hb Hy; assert (Rx : RA xi sigma x x) by (apply CR, Hx).
      exact (proj1 (SB _ _ _ Rx _ _)
               (H2 b x (proj1 (CL _ _ _) Rx) (proj2 (gout_agree _ _ _ _ _ _ Rx) Hb) Hy)).
    - exact (proj2 (proj1 (SA _ _) _ _) H1).
    - intros b x Hx Hb Hy; assert (Rx : RA xi sigma x x) by (apply CL, Hx).
      exact (proj2 (SB _ _ _ Rx _ _)
               (H2 b x (proj1 (CR _ _ _) Rx) (proj1 (gout_agree _ _ _ _ _ _ Rx) Hb) Hy)).
  Qed.

  Lemma gpair_agree K C C' : gty_same (tyof C rho delta) (tyof C' rho' delta') ->
    gty_same (gpair_ty K A rho delta PA EA PB C) (gpair_ty K A' rho' delta' PA' EA' PB' C').
  Proof.
    intros St Gamma T; split; intros (Ht & T1 & T2 & E1 & Hf).
    - split; [exact (proj1 (St _ _) Ht) |]; exists T1, T2; exact (conj E1 (proj1 (gfam_agree _ _ _) Hf)).
    - split; [exact (proj2 (St _ _) Ht) |]; exists T1, T2; exact (conj E1 (proj2 (gfam_agree _ _ _) Hf)).
  Qed.

  (** At Π: applications of related computations to an argument agree. *)
  Lemma gpi_agree B B' Gamma T u c c' :
    gty_same (tyof (TPi A B) rho delta) (tyof (TPi A' B') rho' delta') -> creg c -> creg c' ->
    (forall xi x, RA xi dvar x x -> forall Delta X t, EB xi dvar x Delta X t (capp (cren xi c) x) <->
       EB' xi dvar x Delta X t (capp (cren xi c') x)) ->
    gpi_tm A B rho delta PA EA PB EB Gamma T u c <-> gpi_tm A' B' rho' delta' PA' EA' PB' EB' Gamma T u c'.
  Proof.
    intros St Rc Rc' Hap; split; intros (Hb0 & T1 & T2 & E1 & Hf & H).
    - split; [exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ St Rc' Hb0) |]; exists T1, T2.
      split; [exact E1 | split; [exact (proj1 (gfam_agree _ _ _) Hf) |]].
      intros xi Delta Hxi HD b x Hx Hb Hy; assert (Rx : RA xi dvar x x) by (apply CR, Hx).
      apply (proj1 (Hap _ _ Rx _ _ _)), (H xi Delta Hxi HD b x (proj1 (CL _ _ _) Rx)); [| exact Hy].
      exact (proj2 (gout_agree _ _ _ _ _ _ Rx) Hb).
    - split; [exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ (gty_same_sym _ _ St) Rc Hb0) |]; exists T1, T2.
      split; [exact E1 | split; [exact (proj2 (gfam_agree _ _ _) Hf) |]].
      intros xi Delta Hxi HD b x Hx Hb Hy; assert (Rx : RA xi dvar x x) by (apply CL, Hx).
      apply (proj2 (Hap _ _ Rx _ _ _)), (H xi Delta Hxi HD b x (proj1 (CR _ _ _) Rx)); [| exact Hy].
      exact (proj1 (gout_agree _ _ _ _ _ _ Rx) Hb).
  Qed.

  (** At Σ: the guards hold of both sides, and the projections are
      related at each renaming, at any computations pointwise equal to the
      renamed first projections. *)
  Lemma gsigma_agree B B' Gamma T u c c' :
    gty_same (tyof (TSigma A B) rho delta) (tyof (TSigma A' B') rho' delta') -> creg c -> creg c' ->
    (forall xi sigma tau x y, RA xi sigma x y -> RA xi (dcomp tau sigma) (comp_shift tau x) (comp_shift tau y)) ->
    (forall xi, cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) (cren xi (cfst c)) (cren xi (cfst c))) ->
    (forall xi, cper A' (cenv_ren xi (cenv_shift dvar rho')) (dcomp dvar delta') (cren xi (cfst c')) (cren xi (cfst c'))) ->
    RA (fun n => n) dvar (cfst c) (cfst c') ->
    (forall xi x y, creg x -> creg y -> comp_eq x (cren xi (cfst c)) -> comp_eq y (cren xi (cfst c')) ->
       RA xi dvar x y) ->
    (forall xi x y, creg x -> creg y -> comp_eq x (cren xi (cfst c)) -> comp_eq y (cren xi (cfst c')) ->
       forall Delta X t, EB xi dvar x Delta X t (cren xi (csnd c)) <-> EB' xi dvar y Delta X t (cren xi (csnd c'))) ->
    (forall xi x y, creg x -> creg y -> comp_eq x (cren xi (cfst c)) -> comp_eq y (cren xi (cfst c')) ->
       forall Delta X t, gty_rel Delta X A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) ->
       gtie Delta X t x <-> gtie Delta X t y) ->
    gsigma_tm A B rho delta PA EA PB EB Gamma T u c <-> gsigma_tm A' B' rho' delta' PA' EA' PB' EB' Gamma T u c'.
  Proof.
    intros St Rc Rc' RS Gl Gl' Rf Rx Sn Tx; pose proof (proj2 (SA (fun n => n) dvar)) as Sf.
    split; intros (Hb0 & T1 & T2 & E1 & Hf & _ & H1 & H2).
    - split; [exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ St Rc' Hb0) |]; exists T1, T2.
      split; [exact E1 | split; [exact (proj1 (gfam_agree _ _ _) Hf) | split; [exact Gl' | split]]].
      + exact (proj1 (Sf _ _ _ _ _ Rf) H1).
      + intros xi Delta Hxi HD y Hy Ey Hb Ht.
        pose proof (proj1 (cper_reg _ _ _ _ _ (Gl xi))) as Rg; pose proof (proj1 (cper_reg _ _ _ _ _ Hy)) as Rg'.
        assert (Ex := comp_eq_refl (cren xi (cfst c))).
        apply (proj1 (Sn _ _ _ Rg Rg' Ex Ey _ _ _)), (H2 xi Delta Hxi HD _ (Gl xi) Ex).
        * exact (proj2 (gout_rel _ _ _ _ _ _ _ (fun tau => RS _ _ tau _ _ (Rx _ _ _ Rg Rg' Ex Ey))) Hb).
        * exact (proj2 (Tx _ _ _ Rg Rg' Ex Ey _ _ _ (gty_rel_at _ _ _ _ _ _ _ Gr Hxi (proj1 Hf))) Ht).
    - split; [exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ (gty_same_sym _ _ St) Rc Hb0) |]; exists T1, T2.
      split; [exact E1 | split; [exact (proj2 (gfam_agree _ _ _) Hf) | split; [exact Gl | split]]].
      + exact (proj2 (Sf _ _ _ _ _ Rf) H1).
      + intros xi Delta Hxi HD x Hx Ex Hb Ht.
        pose proof (proj1 (cper_reg _ _ _ _ _ Hx)) as Rg; pose proof (proj1 (cper_reg _ _ _ _ _ (Gl' xi))) as Rg'.
        assert (Ey := comp_eq_refl (cren xi (cfst c'))).
        apply (proj2 (Sn _ _ _ Rg Rg' Ex Ey _ _ _)), (H2 xi Delta Hxi HD _ (Gl' xi) Ey).
        * exact (proj1 (gout_rel _ _ _ _ _ _ _ (fun tau => RS _ _ tau _ _ (Rx _ _ _ Rg Rg' Ex Ey))) Hb).
        * exact (proj1 (Tx _ _ _ Rg Rg' Ex Ey _ _ _ (gty_rel_at _ _ _ _ _ _ _ Gr Hxi (proj1 (proj2 (gfam_agree _ _ _) Hf)))) Ht).
  Qed.
End Pairs.

(** * Moves

    A closure's clauses along pointwise equal environments and equal
    stages: the agreement at the relation of a computation to itself. *)

Section Moves.
  Variables (A : ty) (rho rho' : cenv) (delta delta' : stage)
    (PA PA' : (nat -> nat) -> stage -> gtype) (EA EA' : (nat -> nat) -> stage -> gterm)
    (PB PB' : (nat -> nat) -> stage -> comp -> gtype).
  Hypothesis Gr : cereg rho.
  Hypothesis Gr' : cereg rho'.
  Hypothesis Er : ceenv rho rho'.
  Hypothesis Ed : seq delta delta'.
  Hypothesis SA : forall xi s, gty_same (PA xi s) (PA' xi s).
  Hypothesis SE : forall xi s, gtm_same (EA xi s) (EA' xi s).
  Hypothesis SP : forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
    gty_same (PB xi s x) (PB' xi s x).

  Let RA xi s : crel := fun x y => x = y /\ cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x.

  Let CL xi s x : RA xi s x x <-> cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x.
  Proof. split; [intros [_ H]; exact H | intros H; exact (conj eq_refl H)]. Qed.

  Let CR xi s x : RA xi s x x <-> cper A (cenv_ren xi (cenv_shift s rho')) (dcomp s delta') x x.
  Proof.
    split; [intros [_ H]; exact (cper_part _ _ _ _ Gr Gr' Er Ed _ _ _ _ H) |].
    intros H; exact (conj eq_refl (cper_part _ _ _ _ Gr' Gr (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ H)).
  Qed.

  Let SR xi s : gagree (RA xi s) (PA xi s) (EA xi s) (PA' xi s) (EA' xi s).
  Proof. split; [apply SA | intros Gamma T u c c' [<- _]; apply SE]. Qed.

  Let SQ xi s x (H : RA xi s x x) : gty_same (PB xi s x) (PB' xi s x) := SP xi s x (proj2 H).

  Let SG Gamma T : gty_rel Gamma T A rho delta <-> gty_rel Gamma T A rho' delta' :=
    conj (gty_rel_eenv _ _ _ _ _ _ _ Gr Gr' Er Ed) (gty_rel_eenv _ _ _ _ _ _ _ Gr' Gr (ceenv_sym _ _ Er) (seq_sym _ _ Ed)).

  Lemma gpair_move K C Gamma T :
    gpair_ty K A rho delta PA EA PB C Gamma T <-> gpair_ty K A rho' delta' PA' EA' PB' C Gamma T.
  Proof.
    exact (gpair_agree _ _ _ _ _ _ _ _ _ _ _ _ RA Gr CL CR SR SQ SG _ _ _
             (fun _ _ => tyof_iff _ _ _ _ _ _ _ Er Ed) _ _).
  Qed.

  Lemma gpi_move B EB EB' Gamma T u c :
    (forall xi x, cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) x x ->
       gtm_same (EB xi dvar x) (EB' xi dvar x)) ->
    gpi_tm A B rho delta PA EA PB EB Gamma T u c <-> gpi_tm A B rho' delta' PA' EA' PB' EB' Gamma T u c.
  Proof.
    intros SF.
    enough (I : creg c -> (gpi_tm A B rho delta PA EA PB EB Gamma T u c <-> gpi_tm A B rho' delta' PA' EA' PB' EB' Gamma T u c))
      by (split; intros H; [exact (proj1 (I (proj1 (proj1 H))) H) | exact (proj2 (I (proj1 (proj1 H))) H)]).
    intros Rc; refine (gpi_agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ RA Gr CL CR SR SQ SG _ _ _ _ _ _ _
                         (fun _ _ => tyof_iff _ _ _ _ _ _ _ Er Ed) Rc Rc _).
    intros xi x [_ Hx] Delta X t; apply SF, Hx.
  Qed.

  Lemma gsigma_move B EB EB' Gamma T u c :
    (forall xi x, cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) x x ->
       gtm_same (EB xi dvar x) (EB' xi dvar x)) ->
    gsigma_tm A B rho delta PA EA PB EB Gamma T u c <-> gsigma_tm A B rho' delta' PA' EA' PB' EB' Gamma T u c.
  Proof.
    intros SF.
    assert (St : gty_same (tyof (TSigma A B) rho delta) (tyof (TSigma A B) rho' delta'))
      by exact (fun _ _ => tyof_iff _ _ _ _ _ _ _ Er Ed).
    assert (Gf := fun Gamma T1 T2 => gfam_agree _ _ _ _ _ _ _ _ _ _ _ _ RA Gr CL CR SR SQ SG Gamma T1 T2).
    assert (Go := fun xi Delta T b x H => gout_agree _ _ _ _ _ _ _ RA Gr CL SR xi dvar Delta T b x (proj2 (CL xi dvar x) H)).
    split; intros (Hb0 & T1 & T2 & E1 & Hf & Hx & H1 & H2).
    - split; [exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ St (proj1 Hb0) Hb0) |]; exists T1, T2.
      split; [exact E1 | split; [exact (proj1 (Gf _ _ _) Hf) | split; [| split]]].
      + intros xi; exact (proj1 (CR _ _ _) (conj eq_refl (Hx xi))).
      + exact (proj1 (SE _ _ _ _ _ _) H1).
      + intros xi Delta Hxi HD x Hy Ex Hb Ht.
        assert (Hy0 := proj2 (proj2 (CR _ _ _) Hy)).
        apply (proj1 (SF _ _ Hy0 _ _ _ _)), (H2 xi Delta Hxi HD x Hy0 Ex); [exact (proj2 (Go _ _ _ _ _ Hy0) Hb) | exact Ht].
    - split; [exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ (gty_same_sym _ _ St) (proj1 Hb0) Hb0) |]; exists T1, T2.
      split; [exact E1 | split; [exact (proj2 (Gf _ _ _) Hf) | split; [| split]]].
      + intros xi; exact (proj2 (proj2 (CR _ _ _) (Hx xi))).
      + exact (proj2 (SE _ _ _ _ _ _) H1).
      + intros xi Delta Hxi HD x Hy Ex Hb Ht.
        apply (proj2 (SF _ _ Hy _ _ _ _)), (H2 xi Delta Hxi HD x (proj1 (CR _ _ _) (conj eq_refl Hy)) Ex); [exact (proj1 (Go _ _ _ _ _ Hy) Hb) | exact Ht].
  Qed.
End Moves.

(** * Examples *)

Example gout_of_self (EA : (nat -> nat) -> stage -> gterm) xi sigma Delta T b x :
  (forall tau, EA xi (dcomp tau sigma) (dctx tau Delta) (ty_dsubst tau T) (tm_dsubst tau b) (comp_shift tau x)) ->
  gout EA xi sigma Delta T b x.
Proof. exact (fun H => H). Qed.
