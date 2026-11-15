(** Closure of C5's gluing family (Gluing.v) under judgmental
    equality: a type equal to a glued one is glued, a term glued at a
    type is glued at every type equal to it, and a term equal to a
    glued one is glued to the same computation. Each clause holds a
    type's parts as an existential, so no inversion of type equality
    is asked, and a closure's derivation is the induction's measure,
    so C3's shapes on each side of an equality are not needed. A part
    of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingConv.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingLevels GluingConvParts.
From Loquat.CartesianTarget Require Import Presupposition NbeRegularRead.
Import ListNotations.

(** * The family *)

Section Family.
  Variables (l : nat) (G : nat -> ty -> cenv -> stage -> gtype).
  Hypothesis Gconv : forall j, j < l -> forall A rho delta Gamma T T', cereg rho ->
    G j A rho delta Gamma T -> ty_eq [] Gamma T T' -> G j A rho delta Gamma T'.

  Theorem glu_conv A rho delta P E : glu_ l G A rho delta P E -> cereg rho ->
    (forall Gamma T T', P Gamma T -> ty_eq [] Gamma T T' -> P Gamma T') /\
    (forall Gamma T T' u u' c, E Gamma T u c -> ty_eq [] Gamma T T' -> tm_eq [] Gamma u u' T ->
       E Gamma T' u' c).
  Proof.
    induction 1 as
      [ rho delta P E HP HE | rho delta P E HP HE | rho delta P E HP HE | rho delta P E HP HE
      | rho delta P E HP HE | j rho delta P E Hj HP HE
      | A B rho delta PA EA PB EB P E HA IHA HB IHB HP HE
      | A B rho delta PA EA PB EB P E HA IHA HB IHB HP HE
      | A a0 a1 rho delta PA EA P E HA IHA HP HE
      | A B rho delta PA EA PB EB P E HA IHA HB IHB HP HE
      | A a0 a1 rho delta PA EA PB EB P E HA IHA HB IHB HP HE
      | a T f B rho delta PB EB PT ET PF EF P E Hoff HB IHB HT IHT HF IHF HP HE
      | a T f B rho delta P E Hon HT IHT | t rho delta A1 delta1 P E Hc HD IHD
      | t rho delta e P E Hn HP HE ]; intros Gr;
      [split | split | split | split | split | split | split | split | split | split | split | split
      | exact (IHT Gr)
      | exact (IHD (cereg_code _ _ (creg_eval _ _ _ Gr))) | split].
    (* bool *)
    - intros Gamma X X' H EX; apply HP in H; apply HP; exact (tyof_conv _ _ _ _ _ _ H EX).
    - intros Gamma X X' u u' c H EX Eu; apply HE in H; apply HE; destruct H as [Hb Hn].
      split; [exact (gbase_conv _ _ _ _ _ _ _ _ _ Hb EX Eu) |].
      assert (Eu' := E_conv _ _ _ _ _ _ Eu (tyof_bool _ _ _ _ (proj2 (proj2 Hb)))).
      exact (gnf_conv _ _ _ _ _ _ Hn (tm_eq_ty_refl _ _ _ _ Eu') Eu').
    (* the circle *)
    - intros Gamma X X' H EX; apply HP in H; apply HP; exact (tyof_conv _ _ _ _ _ _ H EX).
    - intros Gamma X X' u u' c H EX Eu; apply HE in H; apply HE; destruct H as [Hb Hn].
      split; [exact (gbase_conv _ _ _ _ _ _ _ _ _ Hb EX Eu) |].
      assert (Eu' := E_conv _ _ _ _ _ _ Eu (tyof_s1 _ _ _ _ (proj2 (proj2 Hb)))).
      exact (gs1_tm_eq _ _ _ _ Hn Eu').
    (* the natural numbers, the empty type and unit *)
    - intros Gamma X X' H EX; apply HP in H; apply HP; exact (tyof_conv _ _ _ _ _ _ H EX).
    - intros Gamma X X' u u' c H EX Eu; apply HE in H; apply HE; destruct H as [Hb Hn].
      split; [exact (gbase_conv _ _ _ _ _ _ _ _ _ Hb EX Eu) |].
      assert (Eu' := E_conv _ _ _ _ _ _ Eu (tyof_nat _ _ _ _ (proj2 (proj2 Hb)))).
      exact (gnf_conv _ _ _ _ _ _ Hn (tm_eq_ty_refl _ _ _ _ Eu') Eu').
    - intros Gamma X X' H EX; apply HP in H; apply HP; exact (tyof_conv _ _ _ _ _ _ H EX).
    - intros Gamma X X' u u' c H EX Eu; apply HE in H; apply HE; destruct H as [Hb Hn].
      split; [exact (gbase_conv _ _ _ _ _ _ _ _ _ Hb EX Eu) |].
      assert (Eu' := E_conv _ _ _ _ _ _ Eu (tyof_empty _ _ _ _ (proj2 (proj2 Hb)))).
      exact (gnf_conv _ _ _ _ _ _ Hn (tm_eq_ty_refl _ _ _ _ Eu') Eu').
    - intros Gamma X X' H EX; apply HP in H; apply HP; exact (tyof_conv _ _ _ _ _ _ H EX).
    - intros Gamma X X' u u' c H EX Eu; apply HE in H; apply HE; destruct H as [Hb Hn].
      split; [exact (gbase_conv _ _ _ _ _ _ _ _ _ Hb EX Eu) |].
      assert (Eu' := E_conv _ _ _ _ _ _ Eu (tyof_unit _ _ _ _ (proj2 (proj2 Hb)))).
      exact (gnf_conv _ _ _ _ _ _ Hn (tm_eq_ty_refl _ _ _ _ Eu') Eu').
    (* universes *)
    - intros Gamma X X' H EX; apply HP in H; apply HP; exact (tyof_conv _ _ _ _ _ _ H EX).
    - intros Gamma X X' u u' c H EX Eu; apply HE in H; apply HE.
      destruct H as (Hb & H1 & H2 & H3).
      assert (Eu' := E_conv _ _ _ _ _ _ Eu (tyof_univ _ _ _ _ _ (proj2 (proj2 Hb)))).
      assert (EEl := TE_El _ _ _ _ _ Eu').
      split; [exact (gbase_conv _ _ _ _ _ _ _ _ _ Hb EX Eu) | split; [| split]].
      + intros m t Er; exact (nf_conv _ _ _ _ _ _ (H1 m t Er) Eu' (tm_eq_ty_refl _ _ _ _ Eu')).
      + intros A' delta1 Hc.
        exact (Gconv j Hj _ _ _ _ _ _ (cereg_code _ _ (proj1 Hb)) (H2 _ _ Hc) EEl).
      + intros e He; exact (nt_conv _ _ _ _ (H3 e He) EEl).
    (* Π *)
    - intros Gamma X X' H EX; apply HP in H; apply HP; destruct H as (Ht & T1 & T2 & E1 & Hf).
      split; [exact (tyof_conv _ _ _ _ _ _ Ht EX) |].
      exists T1, T2; exact (Logic.conj (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EX) E1) Hf).
    - intros Gamma X X' u u' c H EX Eu; apply HE in H; apply HE.
      destruct H as (Hb & T1 & T2 & E1 & Hf & H).
      split; [exact (gbase_conv _ _ _ _ _ _ _ _ _ Hb EX Eu) |].
      exists T1, T2; split; [exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EX) E1) | split; [exact Hf |]].
      intros xi Delta Hxi HD b x Hx Hbx Hty.
      assert (Hb0 := Hbx dvar); rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in Hb0.
      assert (Eb := Typing.E_refl _ _ _ _ (glu_tm_typed _ _ _ _ _ _ _ (HA xi dvar) _ _ _ _ Hb0)).
      assert (Ea := E_app _ _ _ _ _ _ _ _
        (tm_eq_ren _ _ _ _ _ _ _ Hxi HD (E_conv _ _ _ _ _ _ Eu E1)) Eb).
      exact (proj2 (IHB xi dvar x Hx (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ Hx))
        (cereg_ren _ _ (cereg_shift _ _ Gr)))) _ _ _ _ _ _ (H xi Delta Hxi HD b x Hx Hbx Hty)
        (tm_eq_ty_refl _ _ _ _ Ea) Ea).
    (* Σ *)
    - intros Gamma X X' H EX; apply HP in H; apply HP; destruct H as (Ht & T1 & T2 & E1 & Hf).
      split; [exact (tyof_conv _ _ _ _ _ _ Ht EX) |].
      exists T1, T2; exact (Logic.conj (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EX) E1) Hf).
    - intros Gamma X X' u u' c H EX Eu; apply HE in H; apply HE.
      destruct H as (Hb & T1 & T2 & E1 & Hf & Hx & H1 & H2).
      assert (Gi := cereg_ren (fun n => n) _ (cereg_shift dvar _ Gr)).
      assert (Eu' := E_conv _ _ _ _ _ _ Eu E1).
      assert (Ef := E_fst _ _ _ _ _ _ Eu').
      split; [exact (gbase_conv _ _ _ _ _ _ _ _ _ Hb EX Eu) |].
      exists T1, T2; split; [exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EX) E1) |].
      split; [exact Hf | split; [exact Hx | split]].
      + exact (proj2 (IHA _ _ Gi) _ _ _ _ _ _ H1 (tm_eq_ty_refl _ _ _ _ Ef) Ef).
      + intros xi Delta Hxi HD x Hz Ez Hbx Hty.
        assert (Er := tm_eq_ren _ _ _ _ _ _ _ Hxi HD Eu'); cbn [ty_ren] in Er.
        assert (Efr := E_fst _ _ _ _ _ _ Er).
        assert (Esr := E_snd _ _ _ _ _ _ Er).
        pose proof (proj1 (tm_eq_has_ty _ _ _ _ _ Er)) as Hu1.
        destruct (wf_sigma_inv _ _ _ _ (has_ty_wf_ty _ _ _ _ Hu1)) as [_ W2].
        assert (Hb1 : gout EA xi dvar Delta (ty_ren xi T1) (fst (tm_ren xi u)) x).
        { intros t; pose proof (tm_eq_dsubst t _ _ _ _ (E_sym _ _ _ _ _ Efr)) as Et.
          exact (proj2 (IHA _ _ (cereg_ren _ _ (cereg_shift _ _ Gr))) _ _ _ _ _ _ (Hbx t)
            (tm_eq_ty_refl _ _ _ _ Et) Et). }
        exact (proj2 (IHB _ _ _ Hz (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ Hz)) (cereg_ren _ _ (cereg_shift _ _ Gr))))
          _ _ _ _ _ _ (H2 xi Delta Hxi HD x Hz Ez Hb1
            (gtie_conv _ _ _ _ _ _ (tm_eq_ty_refl _ _ _ _ (E_sym _ _ _ _ _ Efr)) (E_sym _ _ _ _ _ Efr) Hty))
          (ty_eq_subst1_arg _ _ _ _ _ _ (has_ty_wf_ctx _ _ _ _ Hu1) W2 (proj1 (tm_eq_has_ty _ _ _ _ _ Efr)) Efr) Esr).
    (* paths *)
    - intros Gamma X X' H EX; apply HP in H; apply HP; destruct H as (Ht & T1 & t0 & t1 & E1 & Hp).
      split; [exact (tyof_conv _ _ _ _ _ _ Ht EX) |].
      exists T1, t0, t1; exact (Logic.conj (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EX) E1) Hp).
    - intros Gamma X X' u u' c H EX Eu; apply HE in H; apply HE.
      destruct H as (Hb & T1 & t0 & t1 & E1 & Hp & H).
      split; [exact (gbase_conv _ _ _ _ _ _ _ _ _ Hb EX Eu) |].
      exists T1, t0, t1; split; [exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EX) E1) | split; [exact Hp |]].
      intros r; assert (Ep := E_papp _ _ _ _ _ _ _ r r (E_conv _ _ _ _ _ _ Eu E1) (Entailment.E_refl _ _)).
      exact (proj2 (IHA _ _ (cereg_shift _ _ Gr)) _ _ _ _ _ _ (H r) (tm_eq_ty_refl _ _ _ _ Ep) Ep).
    (* sums *)
    - intros Gamma X X' H EX; apply HP in H; apply HP; destruct H as (Ht & T1 & T2 & E1 & Hp).
      split; [exact (tyof_conv _ _ _ _ _ _ Ht EX) |].
      exists T1, T2; exact (Logic.conj (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EX) E1) Hp).
    - intros Gamma X X' u u' c H EX Eu; apply HE in H; apply HE.
      destruct H as (Hb & T1 & T2 & E1 & Hp & H).
      assert (Eu' := E_conv _ _ _ _ _ _ Eu E1).
      split; [exact (gbase_conv _ _ _ _ _ _ _ _ _ Hb EX Eu) |].
      exists T1, T2; split; [exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EX) E1) | split; [exact Hp |]].
      destruct H as [(Hl & v & Ev & Hv) | [(Hl & v & Ev & Hv) | (e & Hn & Hf)]].
      + left; split; [exact Hl |]; exists v.
        exact (Logic.conj (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Eu') Ev) Hv).
      + right; left; split; [exact Hl |]; exists v.
        exact (Logic.conj (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Eu') Ev) Hv).
      + right; right; exists e; exact (Logic.conj Hn (nf_conv _ _ _ _ _ _ Hf Eu EX)).
    (* identity types *)
    - intros Gamma X X' H EX; apply HP in H; apply HP; destruct H as (Ht & T1 & t0 & t1 & E1 & Hp).
      split; [exact (tyof_conv _ _ _ _ _ _ Ht EX) |].
      exists T1, t0, t1; exact (Logic.conj (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EX) E1) Hp).
    - intros Gamma X X' u u' c H EX Eu; apply HE in H; apply HE.
      destruct H as (Hb & T1 & t0 & t1 & E1 & Hp & H).
      assert (Eu' := E_conv _ _ _ _ _ _ Eu E1).
      split; [exact (gbase_conv _ _ _ _ _ _ _ _ _ Hb EX Eu) |].
      exists T1, t0, t1; split; [exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EX) E1) | split; [exact Hp |]].
      destruct H as [(cf & cf' & p & Hc & F1 & F2 & Ep & Epp & Hw) | (e & Hn & Hf)].
      + left; exists cf, cf', p; do 3 (split; [assumption |]).
        exact (Logic.conj (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Eu') Ep) (Logic.conj Epp Hw)).
      + right; exists e; exact (Logic.conj Hn (nf_conv _ _ _ _ _ _ Hf Eu EX)).
    (* a Glue type off its cofibration *)
    - intros Gamma X X' H EX; apply HP in H; apply HP; destruct H as (Ht & a' & T' & f' & B' & E1 & Hp).
      split; [exact (tyof_conv _ _ _ _ _ _ Ht EX) |].
      exists a', T', f', B'; exact (Logic.conj (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EX) E1) Hp).
    - intros Gamma X X' u u' c H EX Eu; apply HE in H; apply HE.
      destruct H as (Hb & a' & T' & f' & B' & E1 & Hp & H).
      split; [exact (gbase_conv _ _ _ _ _ _ _ _ _ Hb EX Eu) |].
      exists a', T', f', B'; split; [exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EX) E1) | split; [exact Hp |]].
      assert (Eu' := E_conv _ _ _ _ _ _ Eu E1).
      pose proof (proj1 (tm_eq_has_ty _ _ _ _ _ Eu')) as Hu0.
      destruct (wf_glue_inv _ _ _ _ _ _ (has_ty_wf_ty _ _ _ _ Hu0)) as (_ & _ & Hf).
      assert (Eg := E_unglue _ _ _ _ _ _ _ _ _ _ Hu0 (Entailment.entails_head _ _) (Entailment.entails_head _ _)
        (Typing.E_refl _ _ _ _ Hf) Eu').
      exact (proj2 (IHB dvar (cereg_shift _ _ Gr)) _ _ _ _ _ _ H (tm_eq_ty_refl _ _ _ _ Eg) Eg).
    (* a neutral code *)
    - intros Gamma X X' H EX; apply HP in H; apply HP; exact (tyof_conv _ _ _ _ _ _ H EX).
    - intros Gamma X X' u u' c H EX Eu; apply HE in H; apply HE; destruct H as [Hb Hg].
      exact (Logic.conj (gbase_conv _ _ _ _ _ _ _ _ _ Hb EX Eu) (gnf_conv _ _ _ _ _ _ Hg EX Eu)).
  Qed.
End Family.

(** * The levels *)

Lemma gels_conv l : forall j A rho delta Gamma T T', cereg rho ->
  gels l j A rho delta Gamma T -> ty_eq [] Gamma T T' -> gels l j A rho delta Gamma T'.
Proof.
  induction l as [| l IH]; intros j A rho delta Gamma T T' Gr; cbn; [intros [] |].
  destruct (Nat.eqb j l).
  - intros (P & E & D & H) EX; exists P, E; split; [exact D |].
    exact (proj1 (glu_conv l (gels l) (fun k _ => IH k) _ _ _ _ _ D Gr) _ _ _ H EX).
  - apply IH; exact Gr.
Qed.

Theorem gty_conv l A rho delta Gamma T T' : cereg rho ->
  gty l A rho delta Gamma T -> ty_eq [] Gamma T T' -> gty l A rho delta Gamma T'.
Proof.
  intros Gr H EX sigma; destruct (H sigma) as (P & E & D & Hp); exists P, E; split; [exact D |].
  exact (proj1 (glu_conv l (gels l) (fun k _ => gels_conv l k) _ _ _ _ _ D (cereg_shift _ _ Gr)) _ _ _ Hp
    (ty_eq_dsubst _ _ _ _ EX)).
Qed.

Theorem gl_conv l A rho delta Gamma T T' u u' c : cereg rho ->
  gl l A rho delta Gamma T u c -> ty_eq [] Gamma T T' -> tm_eq [] Gamma u u' T ->
  gl l A rho delta Gamma T' u' c.
Proof.
  intros Gr H EX Eu sigma; destruct (H sigma) as (P & E & D & He); exists P, E; split; [exact D |].
  exact (proj2 (glu_conv l (gels l) (fun k _ => gels_conv l k) _ _ _ _ _ D (cereg_shift _ _ Gr)) _ _ _ _ _ _ He
    (ty_eq_dsubst _ _ _ _ EX) (tm_eq_dsubst _ _ _ _ _ Eu)).
Qed.

(** A derivation's term relation along equal types and terms. *)
Lemma glu_tm_conv l A rho delta P E Gamma T T' u u' c : glu l A rho delta P E -> cereg rho ->
  E Gamma T u c -> ty_eq [] Gamma T T' -> tm_eq [] Gamma u u' T -> E Gamma T' u' c.
Proof.
  intros D Gr H EX Eu.
  exact (proj2 (glu_conv l (gels l) (fun k _ => gels_conv l k) _ _ _ _ _ D Gr) _ _ _ _ _ _ H EX Eu).
Qed.

(** A derivation's term relation along equal types. *)
Lemma glu_tm_ty l A rho delta P E Gamma T T' u c : glu l A rho delta P E -> cereg rho ->
  E Gamma T u c -> ty_eq [] Gamma T T' -> E Gamma T' u c.
Proof.
  intros D Gr H EX.
  exact (glu_tm_conv _ _ _ _ _ _ _ _ _ _ _ _ D Gr H EX (Typing.E_refl _ _ _ _ (glu_tm_typed _ _ _ _ _ _ _ D _ _ _ _ H))).
Qed.

(** * Examples *)

(** [true], glued at [bool], is glued at the decoding of [bool]'s code. *)
Example gl_true_el l j :
  gl l TBool (fun _ _ _ => RBot) dvar [] (TEl (cbool j)) ttrue (fun _ _ => RNf ttrue).
Proof.
  assert (Gr : cereg (fun _ _ _ => RBot))
    by (intros k; split; [intros m m' _ s; apply rle_refl | intros m s s' _; reflexivity]).
  exact (gl_conv l _ _ _ _ _ _ _ _ _ Gr (gl_true l)
    (TE_sym _ _ _ _ (TE_El_bool _ _ _ (C_nil _))) (Typing.E_refl _ _ _ _ (T_true _ _ (C_nil _)))).
Qed.
