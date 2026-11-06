(** The instance of a family of C4's completeness model at a term: a
    type substituted by a term and variables is equal to the type under
    the environment of the term's value and those variables' values
    ([cclo_sb_inst], [cteq_inst]), given that type's equality with
    itself there, by NbeSbLevels.v's [teq_sb_lvl]. So the predicate at a
    Π type (NbeKanPi.v) and at a Σ type (NbeKanSigma.v) gets the family's
    instance from the type's equality with itself, against every right
    side (the decision of 2026-11-05 on that instance). Part (n3d8h3c5)
    of C4's Norm (docs/plans/c4-norm.md). The instance on both sides
    ([cteq_inst_both]) is for (n4e4e1).

    Source: Written here; Abel's habilitation thesis, §3.5, as C3's
    SubstOrder.v cites it, notes the extensional equality.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Import NbeSbLevels NbeKanPiLaws NbeSemDsubst NbeNeApp SyntaxLaws.

(** * The instance *)

(** The values of a term and variables, and the environment of the
    term's value and those variables' values, at one fuel. *)
Lemma env_sub_inst (xi : nat -> nat) u E D m :
  env_sub m (scons u (fun n => var (xi n))) (cat E m) D (cat (ccons (ceval u E D) (fun k => E (xi k))) m).
Proof.
  intros [| k] j sigma Hj; cbn [scons].
  - apply rsub_of_rle, eval_le; [exact Hj | apply env_le_refl].
  - destruct (eval_var_cases j (xi k) (cat E m) D sigma) as [-> | ->]; [apply rsub_bot | apply rsub_refl].
Qed.

Lemma env_sup_inst (xi : nat -> nat) u E D m :
  env_sup m (scons u (fun n => var (xi n))) (cat E m) D (cat (ccons (ceval u E D) (fun k => E (xi k))) m).
Proof.
  intros [| k] sigma; cbn [scons].
  - apply rsup_of_rle, eval_le; [lia | apply env_le_refl].
  - apply rsup_refl.
Qed.

Lemma cereg_inst (xi : nat -> nat) u E D : cereg E -> cereg (ccons (ceval u E D) (fun k => E (xi k))).
Proof. intros G; apply cereg_ccons; [apply creg_eval, G | intros k; apply G]. Qed.

(** The substitution of a term and variables, and that environment. *)
Lemma cclo_sb_inst (xi : nat -> nat) u B E D : cereg E ->
  cclo_sb (ty_subst (scons u (fun n => var (xi n))) B) E D
    B (ccons (ceval u E D) (fun k => E (xi k))) D.
Proof.
  intros G; split; [exact G | split; [apply cereg_inst, G | split]]; intros m;
    exists (scons u (fun n => var (xi n))), dvar, m;
    (split; [rewrite ty_dsubst_id; reflexivity | split; [apply dcomp_id_r |]]);
    [apply env_sub_inst | apply env_sup_inst].
Qed.

(** A term so substituted, and that environment. *)
Lemma csb_eval_inst (xi : nat -> nat) u t E D : cereg E ->
  csb (ceval (tm_subst (scons u (fun n => var (xi n))) t) E D)
    (ceval t (ccons (ceval u E D) (fun k => E (xi k))) D).
Proof.
  intros G; apply csb_eval; [exact G | apply cereg_inst, G | |]; intros m;
    exists (scons u (fun n => var (xi n))), dvar, m;
    (split; [rewrite tm_dsubst_id; reflexivity | split; [apply dcomp_id_r |]]);
    [apply env_sub_inst | apply env_sup_inst].
Qed.

(** A type's equality with itself at the value's environment gives the
    substituted type's equality with it. *)
Lemma cteq_inst l (xi : nat -> nat) u B E D : cereg E ->
  let Z := ccons (ceval u E D) (fun k => E (xi k)) in
  cteq l B Z D B Z D -> cteq l (ty_subst (scons u (fun n => var (xi n))) B) E D B Z D.
Proof.
  intros G Z (R & H); pose proof (cclo_sb_inst xi u B E D G) as C; pose proof C as (_ & GZ & _).
  exists R; exact (proj1 (teq_sb_lvl _ _ _ _ _ _ _ _ H GZ GZ) true _ _ _ _ _ _ G GZ C (cclo_sb_refl _ _ _ GZ)).
Qed.

(** * At a Π type *)

(** The family of a Π type equal to itself along a line, weakened past
    an argument, at a term related to itself at the domain. *)
Lemma cteq_pi_inst l A B rho delta : cereg rho ->
  (forall sigma x, cteq l (TPi A B) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     (TPi A B) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))) ->
  forall xi sigma e u s x, creg e ->
  let X := cenv_ren xi (cenv_shift sigma rho) in
  let E := cenv_shift s (ccons e X) in
  let D := dscons x (dcomp s (dcomp sigma delta)) in
  cper (ty_ren S A) E D (ceval u E D) (ceval u E D) ->
  cteq l (ty_subst (scons u (fun n => var (S n))) B) E D B (ccons (ceval u E D) (cenv_shift s X)) D.
Proof.
  intros G H xi sigma e u s x R X E D Hu.
  assert (GX : cereg X) by (apply cereg_ren, cereg_shift, G).
  assert (GS : cereg (cenv_shift s X)) by (apply cereg_shift, GX).
  assert (GE : cereg E) by (apply cereg_shift, cereg_ccons; assumption).
  apply (cteq_inst l S u B E D GE).
  set (d0 := dscons x (dcomp (dcomp s sigma) delta)).
  set (R0 := cenv_shift (dcomp s sigma) rho).
  assert (GR0 : cereg R0) by (apply cereg_shift, G).
  set (E0 := cenv_ren xi (cenv_shift dvar R0)).
  assert (GE0 : cereg E0) by (apply cereg_ren, cereg_shift, GR0).
  assert (Q : ceenv (cenv_shift s X) E0).
  { intros k; refine (comp_eq_trans _ _ _ (comp_eq_sym _ _ (ceenv_ren_shift xi s sigma rho G k)) _).
    apply comp_eq_ren, comp_eq_sym, comp_eq_shift_dvar, GR0. }
  assert (Sd : seq D (dcomp dvar d0)).
  { intros n; rewrite (dcomp_id_l d0 n); revert n; apply dscons_seq.
    intros n; symmetry; apply dcomp_assoc. }
  pose proof (proj1 (cper_ty_ren _ _ _ _ _ _ GE) Hu) as Hu1.
  assert (Hu0 : cper A E0 (dcomp dvar d0) (ceval u E D) (ceval u E D)).
  { exact (cper_eenv _ _ _ _ _ _ _ GS GE0 Q Sd Hu1). }
  pose proof (proj2 (cteq_pi_fam l A B R0 d0 A B R0 d0 xi dvar GR0 GR0 (H _ x)) _ _ Hu0) as T.
  pose proof (cereg_ccons _ _ (creg_eval u E D GE) GE0) as GZ0.
  pose proof (cereg_ccons _ _ (creg_eval u E D GE) GS) as GZ.
  assert (QZ : ceenv (ccons (ceval u E D) E0) (ccons (ceval u E D) (cenv_shift s X))).
  { apply ceenv_ccons; [apply comp_eq_refl | intros k; apply comp_eq_sym, Q]. }
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GZ0 GZ0 GZ GZ QZ (fun n => eq_sym (Sd n)) QZ (fun n => eq_sym (Sd n)) T).
Qed.

(** * At a Σ type *)

Lemma cteq_subst1_inst l u B E D : cereg E ->
  cteq l B (ccons (ceval u E D) E) D B (ccons (ceval u E D) E) D ->
  cteq l (ty_subst1 u B) E D B (ccons (ceval u E D) E) D.
Proof. intros G; exact (cteq_inst l (fun n => n) u B E D G). Qed.

(** Two instances of families, equal at the values of their terms, are equal. *)
Lemma cteq_inst_both l u X E D F (zeta : nat -> nat) Y E2 D2 : cereg E -> cereg E2 ->
  cteq l X (ccons (ceval u E D) E) D Y (ccons (ceval F E2 D2) (fun k => E2 (zeta k))) D2 ->
  cteq l (ty_subst1 u X) E D (ty_subst (scons F (fun n => var (zeta n))) Y) E2 D2.
Proof.
  intros G G2 C.
  assert (GZ : cereg (ccons (ceval u E D) E)) by (apply cereg_ccons; [apply creg_eval, G | exact G]).
  pose proof (cereg_inst zeta F E2 D2 G2) as GZ2.
  pose proof (cteq_subst1_inst l u X E D G (cteq_refl _ _ _ _ _ _ _ GZ GZ2 C)) as C1.
  pose proof (cteq_inst l zeta F Y E2 D2 G2 (cteq_refl _ _ _ _ _ _ _ GZ2 GZ (cteq_sym _ _ _ _ _ _ _ GZ GZ2 C))) as C2.
  exact (cteq_trans _ _ _ _ _ _ _ _ _ _ G GZ2 G2 (cteq_trans _ _ _ _ _ _ _ _ _ _ G GZ GZ2 C1 C) (cteq_sym _ _ _ _ _ _ _ G2 GZ2 C2)).
Qed.

(** * Examples *)

(** The instance of a closed family. *)
Example cteq_subst1_bool l u E D : cereg E -> cteq l (ty_subst1 u TBool) E D TBool (ccons (ceval u E D) E) D.
Proof.
  intros G; apply cteq_subst1_inst; [exact G |]; exists bool_rel; apply teq_bool_any.
Qed.
