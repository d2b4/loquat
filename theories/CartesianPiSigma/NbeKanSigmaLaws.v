(** Laws of C1c's completeness model for the Kan predicate at Σ
    (NbeKanSigma.v): the relation at a Σ type from its two components
    and the neutral readings of each side, the readings of [com] at a Σ
    type, which are never neutral, moving a relation between a stage
    and its identity shift, and the filler at the target of its line.

    Source: Written here, for NbeKanSigma.v, which follows C1c's
    OpenKanSigma.v ([kan_comp_sigma]).

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeKanFill, CartesianPiSigma.NbeSemSigma,
    CartesianPiSigma.SubstLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export NbeKanFill NbeSemSigma.
From Loquat.CartesianPiSigma Require Import SubstLaws.

(** * The relation at Σ from its parts *)

Lemma cper_sigma_fst A B rho0 delta0 c c' d d' : cereg rho0 -> creg d -> creg d' ->
  ccof (cfst c) d -> ccof (cfst c') d' -> cper (TSigma A B) rho0 delta0 c c' ->
  cper A rho0 delta0 d d'.
Proof.
  intros G0 Rd Rd' H H' (_ & _ & P & _).
  exact (cper_r_ccof _ _ _ _ _ _ G0 Rd' H' (cper_l_ccof _ _ _ _ _ _ G0 Rd H P)).
Qed.

Lemma cper_sigma_snd A B rho0 delta0 c c' d d' e : cereg rho0 -> creg d -> creg d' -> creg e ->
  ccof (cfst c) e -> ccof (csnd c) d -> ccof (csnd c') d' -> cper (TSigma A B) rho0 delta0 c c' ->
  cper B (ccons e rho0) delta0 d d'.
Proof.
  intros G0 Rd Rd' Re He H H' (Rc & Rc' & _ & P & _).
  exact (cper_cle _ _ _ _ _ _ _ _ (cereg_ccons _ _ (creg_fst _ Rc) G0) (cereg_ccons _ _ Re G0)
    (cenv_cof_ccons _ _ _ _ (creg_fst _ Rc) Re G0 G0 He (cenv_cof_refl _)) H H' Rd Rd' P).
Qed.

(** The clause of [cper] at Σ on the neutral readings of one side. *)
Definition csig_ne (A B : ty) (rho0 : cenv) (delta0 : stage) (d : comp) : Prop :=
  forall xi sigma m A1 B1 rho1 delta1 e, d m sigma = RNe (TSigma A1 B1) rho1 delta1 e ->
  forall a a', cper A (cenv_ren xi (cenv_shift sigma rho0)) (dcomp sigma delta0) a a' ->
  cteq B (ccons a (cenv_ren xi (cenv_shift sigma rho0))) (dcomp sigma delta0)
    B1 (ccons a' (cenv_ren xi (cne_env d sigma))) delta1.

Lemma csig_ne_r A B rho0 delta0 c c' : cper (TSigma A B) rho0 delta0 c c' -> csig_ne A B rho0 delta0 c'.
Proof.
  intros (_ & _ & _ & _ & N) xi sigma m A1 B1 rho1 delta1 e Hd.
  exact (N c' xi sigma m A1 B1 rho1 delta1 e (or_intror eq_refl) Hd).
Qed.

Lemma csig_ne_com A B A0 B0 r r' a t b rho delta rho0 delta0 :
  csig_ne A0 B0 rho0 delta0 (ceval (com (TSigma A B) r r' a t b) rho delta).
Proof. intros xi sigma [| [| m]] A1 B1 rho1 delta1 e Hd; discriminate. Qed.

Lemma cper_sigma_intro A B rho0 delta0 c c' : creg c -> creg c' ->
  csig_ne A B rho0 delta0 c -> csig_ne A B rho0 delta0 c' ->
  cper A rho0 delta0 (cfst c) (cfst c') -> cper B (ccons (cfst c) rho0) delta0 (csnd c) (csnd c') ->
  cper (TSigma A B) rho0 delta0 c c'.
Proof.
  intros Rc Rc' N N' P1 P2; split; [exact Rc | split; [exact Rc' | split; [exact P1 | split; [exact P2 |]]]].
  intros d xi sigma m A1 B1 rho1 delta1 e [-> | ->]; [apply N | apply N'].
Qed.

(** * Moving between a stage and its identity shift *)

Lemma cper_at_id X rho0 x delta0 c c' : cereg rho0 ->
  cper X rho0 (dscons x delta0) c c' <->
  cper X (cenv_shift dvar rho0) (dscons x (dcomp dvar delta0)) c c'.
Proof.
  intros G0; assert (G1 : cereg (cenv_shift dvar rho0)) by cregs.
  assert (Q : seq (dscons x (dcomp dvar delta0)) (dscons x delta0)) by apply dscons_seq, dcomp_id_l.
  split; intros P; destruct (cper_reg _ _ _ _ _ P) as (R & R').
  - exact (cper_ext X _ _ _ _ _ _ _ _ G0 G1 (ceenv_sym _ _ (ceenv_shift_id _ G0)) (seq_sym _ _ Q)
      (comp_eq_refl _) (comp_eq_refl _) R R' P).
  - exact (cper_ext X _ _ _ _ _ _ _ _ G1 G0 (ceenv_shift_id _ G0) Q
      (comp_eq_refl _) (comp_eq_refl _) R R' P).
Qed.

Lemma cper_at_id_cons X rho0 e x delta0 c c' : cereg rho0 -> creg e ->
  cper X (ccons e rho0) (dscons x delta0) c c' <->
  cper X (ccons e (cenv_shift dvar rho0)) (dscons x (dcomp dvar delta0)) c c'.
Proof.
  intros G0 Re; assert (G1 : cereg (cenv_shift dvar rho0)) by cregs.
  assert (Ee : ceenv (ccons e (cenv_shift dvar rho0)) (ccons e rho0))
    by (apply ceenv_ccons; [apply comp_eq_refl | apply ceenv_shift_id, G0]).
  assert (Q : seq (dscons x (dcomp dvar delta0)) (dscons x delta0)) by apply dscons_seq, dcomp_id_l.
  split; intros P; destruct (cper_reg _ _ _ _ _ P) as (R & R').
  - exact (cper_ext X _ _ _ _ _ _ _ _ (cereg_ccons _ _ Re G0) (cereg_ccons _ _ Re G1)
      (ceenv_sym _ _ Ee) (seq_sym _ _ Q) (comp_eq_refl _) (comp_eq_refl _) R R' P).
  - exact (cper_ext X _ _ _ _ _ _ _ _ (cereg_ccons _ _ Re G1) (cereg_ccons _ _ Re G0)
      Ee Q (comp_eq_refl _) (comp_eq_refl _) R R' P).
Qed.

(** The filler at the target is the composition. *)
Lemma tm_dsubst1_fill r' A r a u v :
  tm_dsubst (dscons r' dvar) (fill A r a u v) = com A r r' a u v.
Proof.
  unfold fill; cbn [tm_dsubst]; f_equal.
  - rewrite ty_dsubst_comp; etransitivity; [| apply ty_dsubst_id];
      apply ty_dsubst_ext; intros [| n]; reflexivity.
  - destruct r; reflexivity.
  - unfold cshift; rewrite csubst_comp; etransitivity; [| apply csubst_id];
      apply csubst_ext; intros n; reflexivity.
  - rewrite tm_dsubst_comp; etransitivity; [| apply tm_dsubst_id];
      apply tm_dsubst_ext; intros [| n]; reflexivity.
  - unfold tm_dshift; rewrite tm_dsubst_comp; etransitivity; [| apply tm_dsubst_id];
      apply tm_dsubst_ext; intros n; reflexivity.
Qed.
