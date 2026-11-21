(** Moves in C4's completeness model that its incoherent composition needs
    (C4's Norm, part (n3d8g5d1), docs/plans/c4-norm.md): a line at the
    identity stage reads at the stage itself; and an [unglue], a type or
    a term at the instance of a line at [r] reads at the stage that
    reads [r]. Then the lemmas of LibCubical's NbeKanRel.v at this
    rung's instances and derivations, which these moves let them read.

    Source: Written here, following C3's NbeLineInstance.v
    (CartesianCircle), with C4's relations, which move along
    equivalent environments by NbeSemDsubst.v's [cper_eenv] and
    [cteq_eenv] and are equal at a level; C3's [cung] is C4's
    [cunglue] at the equivalence's value. C3's file follows C2's
    NbeLineInstance.v (CartesianGlue) and C2's OpenWeakGlue.v
    ([ocomp_icom_glue]), for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.11 ([icom], p. 449).

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Import NbeGlueEval NbeSemDsubst NbeSimClo
  NbeKanFill.
From Loquat.LibCubical Require NbeKanRel.
Import ListNotations.

(** * Moving between a line at the identity and a stage *)

Lemma cteq_line_dvar l A A' rho rho' delta x : cereg rho -> cereg rho' ->
  cteq l A (cenv_shift dvar rho) (dscons x (dcomp dvar delta))
    A' (cenv_shift dvar rho') (dscons x (dcomp dvar delta)) ->
  cteq l A rho (dscons x delta) A' rho' (dscons x delta).
Proof.
  intros G G'; exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') G G'
    (ceenv_shift_dvar _ G) (seq_dvar_cons _ _) (ceenv_shift_dvar _ G') (seq_dvar_cons _ _)).
Qed.

Lemma comp_eq_line_dvar t rho delta x : cereg rho ->
  comp_eq (ceval t (cenv_shift dvar rho) (dscons x (dcomp dvar delta))) (ceval t rho (dscons x delta)).
Proof. intros G; apply comp_eq_eval; [apply ceenv_shift_dvar, G | apply seq_dvar_cons]. Qed.

Lemma cper_line_dvar X t t' rho rho' delta x : cereg rho -> cereg rho' ->
  cper X (cenv_shift dvar rho) (dscons x (dcomp dvar delta))
    (ceval t (cenv_shift dvar rho) (dscons x (dcomp dvar delta)))
    (ceval t' (cenv_shift dvar rho') (dscons x (dcomp dvar delta))) ->
  cper X rho (dscons x delta) (ceval t rho (dscons x delta)) (ceval t' rho' (dscons x delta)).
Proof.
  intros G G' P.
  apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_dvar _ G) (seq_dvar_cons _ _)) in P.
  exact (cper_ext _ _ _ _ _ _ _ G (comp_eq_line_dvar _ _ _ _ G) (comp_eq_line_dvar _ _ _ _ G')
    (creg_eval _ _ _ G) (creg_eval _ _ _ G') P).
Qed.

(** * The [unglue] of an instance of a Glue type *)

(** An [unglue] along the instance of a Glue line at [r] reads as the
    [unglue] along the line at the stage that reads [r]. *)
Lemma csim_unglue1 a f b r rho delta :
  csim (cunglue (csubst1 r a) rho delta (ceval (tm_dsubst1 r f) rho delta) (ceval b rho delta))
    (cunglue a rho (dcomp delta (dscons r dvar)) (ceval f rho (dcomp delta (dscons r dvar)))
       (ceval b rho delta)).
Proof.
  exact (cclo_sim_unglue _ TBool _ TBool _ _ _ TBool _ TBool _ _ _ _
    (cclo_sim_dsubst_r (TGlue a TBool f TBool) (dscons r dvar) rho delta) (csim_refl _)).
Qed.

Lemma comp_eq_unglue1 a f b r rho delta :
  comp_eq (cunglue a rho (dcomp delta (dscons r dvar)) (ceval f rho (dcomp delta (dscons r dvar)))
       (ceval b rho delta))
    (cunglue a rho (dscons (dsubst delta r) delta) (ceval f rho (dscons (dsubst delta r) delta))
       (ceval b rho delta)).
Proof.
  apply comp_eq_unglue; [apply seq_sym, seq_dsubst1 | | apply comp_eq_refl].
  apply comp_eq_eval; [apply ceenv_refl | apply seq_sym, seq_dsubst1].
Qed.

Lemma cper_l_unglue1 X E0 D0 a f b r rho delta d : cereg E0 -> cereg rho ->
  cper X E0 D0 (cunglue a rho (dscons (dsubst delta r) delta)
       (ceval f rho (dscons (dsubst delta r) delta)) (ceval b rho delta)) d ->
  cper X E0 D0 (ceval (unglue (csubst1 r a) (tm_dsubst1 r f) b) rho delta) d.
Proof.
  intros G0 G P.
  assert (R : forall m, creg (cunglue m rho delta (ceval (tm_dsubst1 r f) rho delta) (ceval b rho delta)))
    by (intros; apply creg_unglue; apply creg_eval, G).
  refine (cper_l_ccof _ _ _ _ _ _ G0 (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_eval_unglue _ _ _ _ _ G)) _).
  refine (cper_l_sim _ _ _ _ _ _ G0 (R _) (csim_unglue1 _ _ _ _ _ _) _).
  refine (cper_l_eq _ _ _ _ _ _ G0 (creg_unglue _ _ _ _ _ (creg_eval _ _ _ G) (creg_eval _ _ _ G))
    (comp_eq_sym _ _ (comp_eq_unglue1 _ _ _ _ _ _)) P).
Qed.

Lemma cper_r_unglue1 X E0 D0 a f b r rho delta d : cereg E0 -> cereg rho ->
  cper X E0 D0 d (cunglue a rho (dscons (dsubst delta r) delta)
       (ceval f rho (dscons (dsubst delta r) delta)) (ceval b rho delta)) ->
  cper X E0 D0 d (ceval (unglue (csubst1 r a) (tm_dsubst1 r f) b) rho delta).
Proof.
  intros G0 G P.
  assert (R : forall m, creg (cunglue m rho delta (ceval (tm_dsubst1 r f) rho delta) (ceval b rho delta)))
    by (intros; apply creg_unglue; apply creg_eval, G).
  refine (cper_r_ccof _ _ _ _ _ _ G0 (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_eval_unglue _ _ _ _ _ G)) _).
  refine (cper_r_sim _ _ _ _ _ _ G0 (R _) (csim_unglue1 _ _ _ _ _ _) _).
  refine (cper_r_eq _ _ _ _ _ _ G0 (creg_unglue _ _ _ _ _ (creg_eval _ _ _ G) (creg_eval _ _ _ G))
    (comp_eq_sym _ _ (comp_eq_unglue1 _ _ _ _ _ _)) P).
Qed.

(** * Moving between an instance at [r] and the stage that reads [r] *)

Lemma cper_ty1 X r E D c c' : cereg E ->
  cper (ty_dsubst1 r X) E D c c' <-> cper X E (dscons (dsubst D r) D) c c'.
Proof. intros G; exact (cper_ty_dsubst_seq _ _ _ _ _ _ _ G (seq_sym _ _ (seq_dsubst1 D r))). Qed.

Lemma cteq_ty1 l X X' r E E' D : cereg E -> cereg E' ->
  cteq l X E (dscons (dsubst D r) D) X' E' (dscons (dsubst D r) D) ->
  cteq l (ty_dsubst1 r X) E D (ty_dsubst1 r X') E' D.
Proof.
  intros G G'; exact (proj2 (cteq_ty_dsubst_seq _ _ _ _ _ _ _ _ G G' (seq_sym _ _ (seq_dsubst1 D r)))).
Qed.

Lemma cper_l_tm1 X E0 D0 t r rho0 D d : cereg E0 -> cereg rho0 -> creg d ->
  cper X E0 D0 (ceval t rho0 (dscons (dsubst D r) D)) d ->
  cper X E0 D0 (ceval (tm_dsubst1 r t) rho0 D) d.
Proof.
  intros G0 G Rd; exact (proj2 (cper_l_dsubst _ _ _ _ _ _ _ _ _ G0 G Rd (seq_sym _ _ (seq_dsubst1 D r)))).
Qed.

Lemma cper_r_tm1 X E0 D0 t r rho0 D d : cereg E0 -> cereg rho0 -> creg d ->
  cper X E0 D0 d (ceval t rho0 (dscons (dsubst D r) D)) ->
  cper X E0 D0 d (ceval (tm_dsubst1 r t) rho0 D).
Proof.
  intros G0 G Rd; exact (proj2 (cper_r_dsubst _ _ _ _ _ _ _ _ _ G0 G Rd (seq_sym _ _ (seq_dsubst1 D r)))).
Qed.

(** * LibCubical's NbeKanRel.v at this rung *)

(** Its lemmas at this rung's instances and derivations, each field
    reduced to this rung's own definition. *)
Definition eper_cper := ltac:(nbe_at (@NbeKanRel.eper_cper _ _ _ _ _ _ _
  teq (fun _ _ _ _ _ => iff_refl _))).
Definition cper_eper := ltac:(nbe_at (@NbeKanRel.cper_eper _ _ _ _ _ _ _
  teq (fun _ _ _ _ _ _ _ => iff_refl _) teq_refl_lvl cper_iff)).
Definition ckan_rel_iff := ltac:(nbe_at (@NbeKanRel.ckan_rel_iff _ _ _ _ _ _ _
  teq dvar (fun _ _ _ _ _ => iff_refl _) (fun _ _ _ _ _ _ _ => iff_refl _) teq_refl_lvl cper_iff
  cteq_line_dvar)).
