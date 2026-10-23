(** Reflection, gluing, readback and eventual definedness in C3's
    completeness model at path types, from the same at the component.
    The endpoints of a computation follow by the gluing law at the
    component (NbeNePath.v's [cend]); the line at a stage that sends
    the dimension to a variable reads the neutral applied to it, and at
    a stage that sends it to an endpoint is the endpoint, shifted.

    Source: Written here, following C2's NbeGluePath.v (CartesianGlue),
    with the circle among the readings and types, and through it C1c's
    NbeGluePath.v (CartesianPiSigma),
    with readback's closure taken at its head (NbeGlue.v).
    C1c's file follows Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.5 (p. 47), whose proof at function types is restated
    here at path types.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeNePath, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianCircle Require Export NbeNePath.

(** * Readback *)

(** A path reads back under a fresh dimension variable. *)
Lemma crb_plam A a0 a1 rho delta c u : cereg rho -> creg c ->
  crb A (cenv_shift dshift rho) (dscons (dvar 0) (dcomp dshift delta))
    (cpapp (comp_shift dshift c) (dvar 0)) u ->
  crb (TPath A a0 a1) rho delta c (plam u).
Proof.
  intros Gr (Mc & _) (k & E). exists (S k); cbn [readback].
  assert (Hr : env_le (cat (cenv_shift dshift rho) k) (venv dshift (cat rho (S k))))
    by (intros j s; apply (cenv_mono_reg _ Gr j k (S k)); lia).
  unshelve erewrite (readback_le k k _ _ _ _ _ _ _ _ (le_n k) Hr (seq_refl _) _ E);
    [| reflexivity].
  intros s; apply (proj1 (proj2 (proj2 (proj2 (fuel_mono k k (le_n k)))))), Mc; lia.
Qed.

Lemma crb_path A a0 a1 : crb_at A -> crb_at (TPath A a0 a1).
Proof.
  intros RB; apply crb_at_head.
  intros rho delta A'' rho' delta' c c' Hh Gr Gr' T (Rc & Rc' & L & _).
  destruct A'' as [| | | A' b0 b1 | |]; simpl in T, Hh; try rewrite Hh in T; try contradiction.
  destruct (RB _ _ _ _ _ _ _ (cereg_shift _ _ Gr) (cereg_shift _ _ Gr')
              (proj1 T dshift (dvar 0)) (L dshift (dvar 0))) as (u & Hu & Hu').
  exists (plam u); split; apply crb_plam; assumption.
Qed.

(** * Definedness *)

Lemma cdef_path A a0 a1 : cdef_at A -> cdef_at (TPath A a0 a1).
Proof.
  intros DA rho delta c c' Gr T (Rc & _ & _ & E0 & _) sigma.
  destruct (cteq_end false _ _ _ _ _ _ _ _ _ _ T) as (T0 & _).
  destruct (DA _ _ _ _ Gr T0 E0 sigma) as (m & Hm).
  exists m; intros Z; apply Hm; unfold cpapp; rewrite Z; destruct m; reflexivity.
Qed.

(** * Reflection *)

Lemma crefl_path A a0 a1 : crefl_at A -> cglue_at A -> crefl_at (TPath A a0 a1).
Proof.
  intros CA GA rho delta c c' Gr T Rc Rc' H.
  assert (Hc : cpath_at A a0 a1 rho delta c).
  { intros sigma; destruct (H sigma) as [(e & _ & _ & N & _) | P]; [left; exists e; exact N |].
    right; exists (comp_shift sigma c), (comp_shift sigma c'); split;
      [exact P | apply rcof_shift_id, Rc]. }
  assert (Hc' : cpath_at A a0 a1 rho delta c').
  { intros sigma; destruct (H sigma) as [(e & _ & _ & _ & N) | P]; [left; exists e; exact N |].
    right; exists (comp_shift sigma c'), (comp_shift sigma c); split; [| apply rcof_shift_id, Rc'].
    exact (cper_sym _ _ _ _ _ _ _ _ (cteq_shift _ _ _ _ _ _ sigma Gr Gr T) P). }
  pose proof (fun b => cend b A a0 a1 rho delta c GA Gr T Rc Hc) as E.
  pose proof (fun b => cend b A a0 a1 rho delta c' GA Gr T Rc' Hc') as E'.
  refine (conj Rc (conj Rc' (conj _ (conj (E false) (conj (E' false) (conj (E true) (E' true))))))).
  intros sigma r.
  apply CA; [apply cereg_shift, Gr | apply (proj1 T) | apply creg_papp, creg_shift, Rc
            | apply creg_papp, creg_shift, Rc' |].
  intros tau.
  destruct (H (dcomp tau sigma)) as [(e & _ & _ & N & N') | P].
  - destruct (dsubst tau r) as [| | j] eqn:Er.
    1, 2: right.
    1: destruct (cteq_end false _ _ _ _ _ _ _ _ _ _ T) as (Tb & _); pose (b := false).
    2: destruct (cteq_end true _ _ _ _ _ _ _ _ _ _ T) as (Tb & _); pose (b := true).
    1, 2: apply (cper_line_end b); try assumption;
      exact (cper_trans _ _ _ _ _ _ _ _ _ Tb (E b) (cper_sym _ _ _ _ _ _ _ _ Tb (E' b))).
    left; exists (papp e (dvar j)); split; [intros [He | He]; discriminate |]; split; [intros [He | (? & He)]; discriminate |]; split.
    + exact (cneu_line A a0 a1 _ _ _ _ (comp_shift sigma c) tau r j e (cereg_shift _ _ Gr)
               (cereg_shift _ _ (cereg_shift _ _ Gr)) (proj1 (creg_shift _ _ Rc)) Er
               (ceenv_sym _ _ (ceenv_shift_comp _ _ _ Gr)) (seq_line _ _ _ _ _ Er) N).
    + exact (cneu_line A a0 a1 _ _ _ _ (comp_shift sigma c') tau r j e (cereg_shift _ _ Gr)
               (cereg_shift _ _ (cereg_shift _ _ Gr)) (proj1 (creg_shift _ _ Rc')) Er
               (ceenv_sym _ _ (ceenv_shift_comp _ _ _ Gr)) (seq_line _ _ _ _ _ Er) N').
  - right.
    pose proof (cper_line_at _ _ _ _ _ _ _ _ _ r _ Gr Rc' eq_refl P) as L.
    destruct (cper_reg _ _ _ _ _ L) as (_ & R2).
    refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L); cregs.
    all: first [apply ceenv_refl | intros n; reflexivity | apply comp_eq_refl | exact R2
      | apply comp_eq_papp_shift; [exact Rc | reflexivity]
      | apply creg_shift, creg_papp, creg_shift, Rc].
Qed.

(** * Gluing *)

Lemma cglue_path A a0 a1 : cglue_at A -> cglue_at (TPath A a0 a1).
Proof.
  intros GA rho delta c d Gr T Rc Pd H.
  assert (Hc : cpath_at A a0 a1 rho delta c).
  { intros sigma; destruct (H sigma) as (x & P & [R | (e & N & _)]);
      [right; exists x, (comp_shift sigma d); split; assumption | left; exists e; exact N]. }
  pose proof (fun b => cend b A a0 a1 rho delta c GA Gr T Rc Hc) as E.
  destruct Pd as (Rd & _ & Ld & Ed0 & _ & Ed1 & _).
  refine (conj Rc (conj Rd (conj _ (conj (E false) (conj Ed0 (conj (E true) Ed1)))))).
  intros sigma r.
  apply GA; [apply cereg_shift, Gr | apply (proj1 T) | apply creg_papp, creg_shift, Rc
            | apply Ld |].
  intros tau.
  destruct (dsubst tau r) as [| | j] eqn:Er.
  1, 2: exists (comp_shift tau (cpapp (comp_shift sigma c) r)); split;
    [| left; apply rcof_shift_id, creg_papp, creg_shift, Rc].
  1: destruct (cteq_end false _ _ _ _ _ _ _ _ _ _ T) as (Tb & _); pose (b := false); pose (Eb := Ed0).
  2: destruct (cteq_end true _ _ _ _ _ _ _ _ _ _ T) as (Tb & _); pose (b := true); pose (Eb := Ed1).
  1, 2: apply (cper_line_end b); try assumption;
    exact (cper_trans _ _ _ _ _ _ _ _ _ Tb (E b) (cper_sym _ _ _ _ _ _ _ _ Tb Eb)).
  destruct (H (dcomp tau sigma)) as (x & P & Ag).
  destruct (cper_reg _ _ _ _ _ P) as ((Mx & _) & _).
  exists (cpapp x (dvar j)); split; [exact (cper_line_at _ _ _ _ _ _ _ _ _ r _ Gr Rd Er P) |].
  destruct Ag as [R | (e & N & N')].
  - left.
    change (rcof (fun m => vpapp m (c m (dcomp tau sigma)) (dsubst tau r))
                 (fun m => vpapp m (x m dvar) (dvar j))).
    rewrite Er; apply rcof_papp; [intros m m' Hl; apply (proj1 Rc _ _ Hl)
                                 | intros m m' Hl; apply (Mx _ _ Hl) | exact R].
  - right; exists (papp e (dvar j)); split.
    + exact (cneu_line A a0 a1 _ _ _ _ (comp_shift sigma c) tau r j e (cereg_shift _ _ Gr)
               (cereg_shift _ _ (cereg_shift _ _ Gr)) (proj1 (creg_shift _ _ Rc)) Er
               (ceenv_sym _ _ (ceenv_shift_comp _ _ _ Gr)) (seq_line _ _ _ _ _ Er) N).
    + exact (cneu_line A a0 a1 _ _ _ _ x dvar (dvar j) j e (cereg_shift _ _ Gr)
               (cereg_shift _ _ (cereg_shift _ _ Gr)) Mx eq_refl
               (ceenv_sym _ _ (ceenv_shift_comp _ _ _ Gr)) (seq_line _ _ _ _ _ Er) N').
Qed.
