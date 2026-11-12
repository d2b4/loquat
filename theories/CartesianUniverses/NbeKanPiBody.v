(** The body of [com_pi] in C4's completeness model (C4's Norm, part
    (n3d8g3b2), docs/plans/c4-norm.md): at an argument related at the
    domain of a Π line, the body of [com_pi] is a composition in the
    line [B[F/x]], where [F] is the filler of the coercion of the
    argument (NbeKanPiLaws.v's [fill_coe_kan]). Its premises hold: the
    line is related to the other side's, the base (the base applied to
    the coercion of the argument to the source) and the tube (the tube
    applied to the filler) are related, and they agree at the source.
    So the Kan predicate at the line [B[F/x]] gives the body's three
    conclusions, which NbeKanPi.v reads back at the argument.

    Source: Written here, following C3's NbeKanPiBody.v
    (CartesianCircle), unchanged but for its imports and C4's relations.
    Departures: the line's types are equal at a level [l] (NbeKan.v);
    C4's [cteq] is a derivation, so its symmetry and transitivity, and
    the reflexivity, symmetry and transitivity of [cper], ask the
    environments regular where C3's ask the types equal, and
    [cteq_fam_common], which C3 states in its NbeCtx.v, is stated here
    with those premises; the relation at Π is read through
    NbeKanPiLaws.v's [cper_pi_ap]; and a move of the environment and
    stage goes through NbeSemDsubst.v's [cper_eenv], since C4's
    [cper_ext] moves only the computations. C3's file follows C2's and
    C1c's NbeKanPiBody.v, and through them C1c's OpenKanPi.v, whose
    case of Π types ([kan_comp_pi]) it reads in the completeness model,
    after Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2,
    Theorem 4.19, case Pi-C (p. 25). The predicate (NbeKan.v) relates
    two compositions at the target, and a composition to its tube's end
    where its cofibration holds: the theorem's (2) and (3), and the
    first conclusion of its (1), read in the completeness model, from
    any [r] to any [r'] where the theorem's go from [i0] to [i1]. It
    also relates a composition along a trivial direction to its base,
    which the theorem does not state, and it does not state the second
    conclusion of (1), the composition forced equal to its reduct.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Semantics.
From Loquat.CartesianUniverses Require Export NbeKanPiLaws.
From Loquat.CartesianUniverses Require Import NbeNeApp NbeSemDsubst.

(** * Families at related arguments *)

(** Where a family is equal to another at related arguments, its
    instances at two arguments related to a common one are equal. *)
Corollary cteq_fam_common l A rho delta B B' rho' D e e' W : cereg rho -> cereg rho' ->
  (forall W W', cper A rho delta W W' -> cteq l B (ccons W rho) D B' (ccons W' rho') D) ->
  cper A rho delta e e' -> cper A rho delta W e' -> cteq l B (ccons W rho) D B (ccons e rho) D.
Proof.
  intros G G' HB He HW.
  destruct (cper_reg _ _ _ _ _ He) as (Re & Re'); destruct (cper_reg _ _ _ _ _ HW) as (RW & _).
  exact (cteq_trans _ _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ RW G) (cereg_ccons _ _ Re' G') (cereg_ccons _ _ Re G)
    (HB _ _ HW) (cteq_sym _ _ _ _ _ _ _ (cereg_ccons _ _ Re G) (cereg_ccons _ _ Re' G') (HB _ _ He))).
Qed.

(** * The premises of the body *)

Section Body.

Variables (l : nat) (A B A' B' : ty) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm)
  (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (Er : dsubst delta r = dsubst delta r1) (Er' : dsubst delta r' = dsubst delta r1')
  (Ea : forall sigma, Semantics.sat (dcomp sigma delta) a <-> Semantics.sat (dcomp sigma delta) a')
  (HL : forall sigma x, cteq l (TPi A B) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     (TPi A' B') (cenv_shift sigma rho') (dscons x (dcomp sigma delta)))
  (Hb : cper (TPi A B) rho (dscons (dsubst delta r) delta) (ceval b rho delta) (ceval b' rho' delta))
  (Ht : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     cper (TPi A B) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x))
  (Htb : forall sigma, Semantics.sat (dcomp sigma delta) a ->
     cper (TPi A B) (cenv_shift sigma rho)
       (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
       (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))).

(** The argument [e], related to [e'] at the domain at the target, under
    a renaming [ξ] and a stage [σ]. *)
Variables (xi : nat -> nat) (sigma : stage) (e e' : comp).

Local Notation Ex := (cenv_ren xi (cenv_shift sigma rho)).
Local Notation Ex' := (cenv_ren xi (cenv_shift sigma rho')).
Local Notation D0 := (dcomp sigma delta).
Local Notation Es s := (cenv_shift s (ccons e Ex)).
Local Notation Es' s := (cenv_shift s (ccons e' Ex')).
Local Notation F := (fill (ty_ren S A) r' cbot abort (var 0)).
Local Notation F' := (fill (ty_ren S A') r1' cbot abort (var 0)).
Local Notation BF := (ty_subst (scons F (fun n => var (S n))) B).
Local Notation BF' := (ty_subst (scons F' (fun n => var (S n))) B').

Hypothesis He : cper A Ex (dcomp sigma (dscons (dsubst delta r') delta)) e e'.

(** The filler of the coercion at each point, as NbeKanPiLaws.v's
    [fill_coe_kan] concludes from the predicate at the domain weakened
    past the argument and the filler's dimension, and the family's
    instance at a term related to itself at the domain, on each side. *)
Hypotheses
  (FK : forall s y,
     let E := Es s in let D := dscons y (dcomp s D0) in
     cper (ty_ren S A) E D (ceval F E D) (ceval F' (Es' s) D) /\
     (dsubst (dcomp s D0) r' = y ->
      cper (ty_ren S A) E D (ceval F E D) (comp_shift s (ceval (var 0) (ccons e' Ex') D0))))
  (HF : forall u s x,
     let E := Es s in let D := dscons x (dcomp s D0) in
     cper (ty_ren S A) E D (ceval u E D) (ceval u E D) ->
     cteq l (ty_subst (scons u (fun n => var (S n))) B) E D B (ccons (ceval u E D) (cenv_shift s Ex)) D)
  (HF' : forall u s x,
     let E := Es' s in let D := dscons x (dcomp s D0) in
     cper (ty_ren S A') E D (ceval u E D) (ceval u E D) ->
     cteq l (ty_subst (scons u (fun n => var (S n))) B') E D B' (ccons (ceval u E D) (cenv_shift s Ex')) D).

Lemma pi_reg_e : creg e.
Proof. exact (proj1 (cper_reg _ _ _ _ _ He)). Qed.

Lemma pi_reg_e' : creg e'.
Proof. exact (proj2 (cper_reg _ _ _ _ _ He)). Qed.

Lemma reg_sx s : cereg (cenv_shift s Ex).
Proof. reg. Qed.

(** ** The filler and the line of the body *)

Lemma pi_fill s y :
  cper A (cenv_shift s Ex) (dscons y (dcomp s D0))
    (ceval F (Es s) (dscons y (dcomp s D0))) (ceval F' (Es' s) (dscons y (dcomp s D0))).
Proof.
  assert (Gs : cereg (Es s)) by (pose proof pi_reg_e; reg).
  exact (proj1 (cper_ty_ren _ _ _ _ _ _ Gs) (proj1 (FK s y))).
Qed.

Lemma pi_line_dom s x : cteq l A (cenv_shift s Ex) (dscons x (dcomp s D0))
  A' (cenv_shift s Ex') (dscons x (dcomp s D0)).
Proof. exact (cteq_pi_line_dom l A B A' B' rho rho' delta G G' HL xi sigma s x). Qed.

Lemma pi_line_dom_ren s x : cteq l (ty_ren S A) (Es s) (dscons x (dcomp s D0))
  (ty_ren S A') (Es' s) (dscons x (dcomp s D0)).
Proof.
  assert (Gs : cereg (Es s)) by (pose proof pi_reg_e; reg).
  assert (Gs' : cereg (Es' s)) by (pose proof pi_reg_e'; reg).
  exact (proj2 (cteq_ty_ren l A A' S S _ _ _ _ Gs Gs') (pi_line_dom s x)).
Qed.

Lemma pi_fill_refl s x :
  let E := Es s in let D := dscons x (dcomp s D0) in
  cper (ty_ren S A) E D (ceval F E D) (ceval F E D).
Proof.
  assert (Gs : cereg (Es s)) by (pose proof pi_reg_e; reg).
  exact (cper_refl _ _ _ _ _ Gs (proj1 (FK s x))).
Qed.

Lemma pi_fill_refl_r s x :
  let E := Es' s in let D := dscons x (dcomp s D0) in
  cper (ty_ren S A') E D (ceval F' E D) (ceval F' E D).
Proof.
  assert (Gs : cereg (Es s)) by (pose proof pi_reg_e; reg).
  assert (Gs' : cereg (Es' s)) by (pose proof pi_reg_e'; reg).
  exact (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gs Gs' (pi_line_dom_ren s x))
    (cper_refl_r _ _ _ _ _ Gs (proj1 (FK s x)))).
Qed.

(** The line of the body, [B[F/x]], against the other side's. *)
Lemma pi_line_body s x : cteq l BF (Es s) (dscons x (dcomp s D0)) BF' (Es' s) (dscons x (dcomp s D0)).
Proof.
  pose proof pi_reg_e as Re; pose proof pi_reg_e' as Re'.
  assert (Gs : cereg (Es s)) by reg.
  assert (Gs' : cereg (Es' s)) by reg.
  assert (GF : cereg (ccons (ceval F (Es s) (dscons x (dcomp s D0))) (cenv_shift s Ex)))
    by (apply cereg_ccons; [apply creg_eval |]; reg).
  assert (GF' : cereg (ccons (ceval F' (Es' s) (dscons x (dcomp s D0))) (cenv_shift s Ex')))
    by (apply cereg_ccons; [apply creg_eval |]; reg).
  exact (cteq_trans _ _ _ _ _ _ _ _ _ _ Gs GF Gs' (HF F s x (pi_fill_refl s x))
    (cteq_trans _ _ _ _ _ _ _ _ _ _ GF GF' Gs'
      (cteq_pi_line_fam l A B A' B' rho rho' delta G G' HL xi sigma s x _ _ (pi_fill s x))
      (cteq_sym _ _ _ _ _ _ _ Gs' GF' (HF' F' s x (pi_fill_refl_r s x))))).
Qed.

(** A relation in the family at an argument related to the filler is
    one in the line of the body. *)
Lemma pi_to_line s x W X Y :
  let D := dscons x (dcomp s D0) in
  cper A (cenv_shift s Ex) D W (ceval F (Es s) D) ->
  cper B (ccons W (cenv_shift s Ex)) D X Y -> cper BF (Es s) D X Y.
Proof.
  intros D HW P.
  pose proof pi_reg_e as Re; pose proof pi_reg_e' as Re'.
  destruct (cper_reg _ _ _ _ _ HW) as (RW & _).
  assert (Gs : cereg (Es s)) by reg.
  assert (Gx : cereg (cenv_shift s Ex)) by reg.
  assert (Gx' : cereg (cenv_shift s Ex')) by reg.
  assert (GF : cereg (ccons (ceval F (Es s) D) (cenv_shift s Ex))) by (apply cereg_ccons; [apply creg_eval |]; reg).
  pose proof (cper_refl _ _ _ _ _ Gx (pi_fill s x)) as Fr.
  pose proof (cteq_fam_common _ _ _ _ _ _ _ _ _ _ _ Gx Gx'
    (cteq_pi_line_fam l A B A' B' rho rho' delta G G' HL xi sigma s x) Fr HW) as S.
  apply (proj2 (cper_teq _ _ _ _ _ _ _ _ _ Gs GF (HF F s x (pi_fill_refl s x)))).
  exact (proj1 (cper_teq _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ RW Gx) GF S) P).
Qed.

(** ** The base *)

Local Notation C := (coe (ty_ren S A) r' r (var 0)).
Local Notation C' := (coe (ty_ren S A') r1' r1 (var 0)).

(** The filler at the source is the coercion of the argument to it. *)
Lemma pi_fill_coe s :
  let q := dsubst (dcomp s D0) r in
  cper (ty_ren S A) (Es s) (dscons q (dcomp s D0)) (ceval F (Es s) (dscons q (dcomp s D0)))
    (ceval C (Es s) (dcomp s D0)).
Proof.
  intros q; assert (Gs : cereg (Es s)) by (pose proof pi_reg_e; reg).
  unfold coe; rewrite <- tm_dsubst1_fill.
  apply (proj2 (cper_r_dsubst _ _ _ _ F (dscons r dvar) (Es s) (dcomp s D0) (dscons q (dcomp s D0))
    Gs Gs ltac:(apply creg_eval, Gs) ltac:(intros [| n]; reflexivity))).
  exact (pi_fill_refl s q).
Qed.

Lemma pi_fill_coe_r s :
  let q := dsubst (dcomp s D0) r1 in
  cper (ty_ren S A') (Es' s) (dscons q (dcomp s D0)) (ceval F' (Es' s) (dscons q (dcomp s D0)))
    (ceval C' (Es' s) (dcomp s D0)).
Proof.
  intros q; assert (Gs : cereg (Es' s)) by (pose proof pi_reg_e'; reg).
  unfold coe; rewrite <- tm_dsubst1_fill.
  apply (proj2 (cper_r_dsubst _ _ _ _ F' (dscons r1 dvar) (Es' s) (dcomp s D0) (dscons q (dcomp s D0))
    Gs Gs ltac:(apply creg_eval, Gs) ltac:(intros [| n]; reflexivity))).
  exact (pi_fill_refl_r s q).
Qed.

(** The coercions of the arguments to the source are related. *)
Lemma pi_coe s :
  let q := dsubst (dcomp s D0) r in
  cper (ty_ren S A) (Es s) (dscons q (dcomp s D0)) (ceval C (Es s) (dcomp s D0))
    (ceval C' (Es' s) (dcomp s D0)).
Proof.
  intros q.
  assert (Eq : dsubst (dcomp s D0) r1 = q) by (unfold q; rewrite !dsubst_dcomp, Er; reflexivity).
  pose proof (pi_fill_coe s) as L; pose proof (pi_fill_coe_r s) as R; cbv zeta in L, R; fold q in L.
  rewrite Eq in R.
  pose proof (proj1 (FK s q)) as M; cbv zeta in M.
  assert (Gs : cereg (Es s)) by (pose proof pi_reg_e; reg).
  assert (Gs' : cereg (Es' s)) by (pose proof pi_reg_e'; reg).
  apply (proj2 (cper_teq _ _ _ _ _ _ _ _ _ Gs Gs' (pi_line_dom_ren s q))) in R.
  exact (cper_trans _ _ _ _ _ _ Gs (cper_trans _ _ _ _ _ _ Gs (cper_sym _ _ _ _ _ Gs L) M) R).
Qed.

Local Notation bb := (app (tm_ren S b) C).
Local Notation bb' := (app (tm_ren S b') C').

(** The base of the body: the base applied to the coercion of the
    argument to the source. *)
Lemma pi_base : cper BF (ccons e Ex) (dscons (dsubst D0 r) D0)
  (ceval bb (ccons e Ex) D0) (ceval bb' (ccons e' Ex') D0).
Proof.
  set (q := dsubst D0 r).
  pose proof pi_reg_e as Re; pose proof pi_reg_e' as Re'.
  assert (Gx : cereg Ex) by reg.
  assert (Gx' : cereg Ex') by reg.
  assert (Ge : cereg (ccons e Ex)) by reg.
  assert (Ge' : cereg (ccons e' Ex')) by reg.
  assert (G1 : cereg (Es dvar)) by reg.
  assert (G1' : cereg (Es' dvar)) by reg.
  assert (Gd : cereg (cenv_shift dvar Ex)) by reg.
  assert (Eq : dsubst (dcomp dvar D0) r = q) by (unfold q; rewrite dsubst_dcomp, dsubst_id; reflexivity).
  pose proof (pi_fill_coe dvar) as L; cbv zeta in L; rewrite Eq in L.
  apply (proj1 (cper_ty_ren _ _ _ _ _ _ G1)) in L.
  apply (proj2 (cper_at_id _ _ _ _ _ _ Ge)).
  apply (pi_to_line dvar q (ceval C (Es dvar) (dcomp dvar D0))).
  { exact (cper_sym _ _ _ _ _ Gd L). }
  assert (Rd : creg (ceval C (Es dvar) (dcomp dvar D0))) by apply creg_eval, G1.
  assert (Gl : cereg (ccons (ceval C (Es dvar) (dcomp dvar D0)) (cenv_shift dvar Ex))) by reg.
  apply cper_l_app_ren; [exact Gl | exact Ge | apply creg_eval, Ge' |].
  apply cper_r_app_ren; [exact Gl | exact Ge' | apply creg_app; apply creg_eval; assumption |].
  pose proof (pi_coe dvar) as Cb; cbv zeta in Cb; rewrite Eq in Cb.
  apply (proj1 (cper_ty_ren _ _ _ _ _ _ G1)) in Cb.
  assert (Q : seq (dscons q (dcomp dvar D0)) (dcomp sigma (dscons (dsubst delta r) delta)))
    by (intros [| n]; [apply dsubst_dcomp | exact (dcomp_id_l D0 n)]).
  assert (Cb' : cper A Ex (dcomp sigma (dscons (dsubst delta r) delta))
    (ceval C (ccons e Ex) D0) (ceval C' (ccons e' Ex') D0)).
  { refine (cper_ext _ _ _ _ _ _ _ Gx _ _ (creg_eval _ _ _ Ge) (creg_eval _ _ _ Ge')
      (cper_eenv _ _ _ _ _ _ _ Gd Gx (ceenv_shift_dvar _ Gx) Q Cb)).
    - apply comp_eq_eval; [apply ceenv_shift_dvar, Ge | apply dcomp_id_l].
    - apply comp_eq_eval; [apply ceenv_shift_dvar, Ge' | apply dcomp_id_l]. }
  pose proof (cper_pi_ap _ _ _ _ _ _ xi sigma _ _ G Hb Cb') as P.
  apply (cper_eenv _ _ _ _ (dscons q (dcomp dvar D0)) _ _ (cereg_ccons _ _ (creg_eval _ _ _ Ge) Gx) Gl) in P;
    [| apply ceenv_ccons; [| apply ceenv_sym, ceenv_shift_dvar, Gx];
       apply comp_eq_eval; [apply ceenv_sym, ceenv_shift_dvar, Ge | apply seq_sym, dcomp_id_l]
     | exact (seq_sym _ _ Q)].
  refine (cper_ext _ _ _ _ _ _ _ Gl _ _ _ _ P).
  - apply comp_eq_app; [apply comp_eq_eval_kripke, G | apply comp_eq_refl].
  - apply comp_eq_app; [apply comp_eq_eval_kripke, G' | apply comp_eq_refl].
  - apply creg_app; apply creg_eval; assumption.
  - apply creg_app; apply creg_eval; assumption.
Qed.

(** ** The tube *)

Local Notation tb := (app (tm_ren S t) F).
Local Notation tb' := (app (tm_ren S t') F').

(** A relation at Π at a stage further shifted by [s], applied at the
    renaming [ξ] to arguments related at the domain there. *)
Lemma pi_app s x c c' W W' :
  cper (TPi A B) (cenv_shift (dcomp s sigma) rho) (dscons x (dcomp (dcomp s sigma) delta)) c c' ->
  cper A (cenv_shift s Ex) (dscons x (dcomp s D0)) W W' ->
  cper B (ccons W (cenv_shift s Ex)) (dscons x (dcomp s D0))
    (capp (cren xi (comp_shift dvar c)) W) (capp (cren xi (comp_shift dvar c')) W').
Proof.
  intros Hc HW; destruct (cper_reg _ _ _ _ _ HW) as (RW & RW').
  destruct (cper_reg _ _ _ _ _ Hc) as (Rc & Rc').
  set (E0 := cenv_ren xi (cenv_shift dvar (cenv_shift (dcomp s sigma) rho))).
  assert (G0 : cereg E0) by (unfold E0; reg).
  assert (GE : cereg (cenv_shift s Ex)) by reg.
  assert (P0 : cper A E0 (dcomp dvar (dscons x (dcomp (dcomp s sigma) delta))) W W').
  { exact (cper_eenv _ _ _ _ _ _ _ GE G0 (ceenv_sym _ _ (ceenv_kripke_shift _ _ _ _ G))
      (seq_sym _ _ (dcomp_id_dscons_seq _ _ _ _)) HW). }
  assert (Gc : cereg (cenv_shift (dcomp s sigma) rho)) by reg.
  pose proof (cper_pi_ap _ _ _ _ _ _ xi dvar W W' Gc Hc P0) as T.
  exact (cper_eenv _ _ _ _ _ _ _ (cereg_ccons _ _ RW G0) (cereg_ccons _ _ RW GE)
    (ceenv_ccons _ _ _ _ (comp_eq_refl _) (ceenv_kripke_shift _ _ _ _ G)) (dcomp_id_dscons_seq _ _ _ _) T).
Qed.

(** Evaluations at a stage shifted by [s ∘ σ], read through [ξ], are
    evaluations under the environment shifted by [s]. *)
Lemma pi_eval_kripke u rho0 s x : cereg rho0 ->
  comp_eq (cren xi (comp_shift dvar
      (ceval u (cenv_shift (dcomp s sigma) rho0) (dscons x (dcomp (dcomp s sigma) delta)))))
    (ceval u (cenv_shift s (cenv_ren xi (cenv_shift sigma rho0))) (dscons x (dcomp s D0))).
Proof.
  intros G0; eapply comp_eq_trans; [apply comp_eq_eval_kripke; reg |].
  apply comp_eq_eval; [apply ceenv_kripke_shift, G0 | apply dcomp_id_dscons_seq].
Qed.

Lemma pi_base_kripke u rho0 s : cereg rho0 ->
  comp_eq (cren xi (comp_shift dvar (comp_shift (dcomp s sigma) (ceval u rho0 delta))))
    (ceval u (cenv_shift s (cenv_ren xi (cenv_shift sigma rho0))) (dcomp s D0)).
Proof.
  intros G0; eapply comp_eq_trans; [apply comp_eq_ren, comp_eq_shift, comp_eq_shift_eval, G0 |].
  eapply comp_eq_trans; [apply comp_eq_eval_kripke; reg |].
  apply comp_eq_eval; [apply ceenv_kripke_shift, G0 |].
  intros n; exact (eq_trans (dcomp_id_l _ n) (dcomp_assoc s sigma delta n)).
Qed.

Lemma pi_sat s : Semantics.sat (dcomp s D0) a -> Semantics.sat (dcomp (dcomp s sigma) delta) a.
Proof. intros Ha; exact (proj2 (sat_ext _ _ a (dcomp_assoc s sigma delta)) Ha). Qed.

(** The tube of the body: the tube applied to the filler. *)
Lemma pi_tube s x : Semantics.sat (dcomp s D0) a ->
  cper BF (Es s) (dscons x (dcomp s D0)) (ctube tb (ccons e Ex) D0 s x) (ctube tb' (ccons e' Ex') D0 s x).
Proof.
  intros Ha; pose proof pi_reg_e as Re; pose proof pi_reg_e' as Re'.
  assert (Gs : cereg (Es s)) by reg.
  assert (Gs' : cereg (Es' s)) by reg.
  pose proof (pi_fill s x) as Fx.
  apply (pi_to_line s x (ceval F (Es s) (dscons x (dcomp s D0))));
    [exact (cper_refl _ _ _ _ _ (reg_sx s) Fx) |].
  assert (Rf : creg (ceval F (Es s) (dscons x (dcomp s D0)))) by apply creg_eval, Gs.
  assert (Gl : cereg (ccons (ceval F (Es s) (dscons x (dcomp s D0))) (cenv_shift s Ex))) by reg.
  unfold ctube; apply cper_l_app_ren; [exact Gl | exact Gs | apply creg_eval, Gs' |].
  apply cper_r_app_ren; [exact Gl | exact Gs' | apply creg_app; apply creg_eval; [intros k; apply Gs | exact Gs] |].
  pose proof (pi_app s x _ _ _ _ (Ht (dcomp s sigma) x (pi_sat s Ha)) Fx) as P.
  unfold ctube in P.
  eapply cper_l_eq; [exact Gl | apply creg_app; [apply creg_eval; intros k; apply Gs | exact Rf]
    | apply comp_eq_app; [exact (pi_eval_kripke t rho s x G) | apply comp_eq_refl] |].
  eapply cper_r_eq; [exact Gl | apply creg_app; [apply creg_eval; intros k; apply Gs' | apply creg_eval, Gs']
    | apply comp_eq_app; [exact (pi_eval_kripke t' rho' s x G') | apply comp_eq_refl] |].
  exact P.
Qed.

(** At the source, the tube agrees with the base. *)
Lemma pi_adj s : Semantics.sat (dcomp s D0) a ->
  cper BF (Es s) (dscons (dsubst (dcomp s D0) r) (dcomp s D0))
    (ctube tb (ccons e Ex) D0 s (dsubst (dcomp s D0) r)) (comp_shift s (ceval bb (ccons e Ex) D0)).
Proof.
  intros Ha; set (q := dsubst (dcomp s D0) r).
  pose proof pi_reg_e as Re.
  assert (Ge : cereg (ccons e Ex)) by reg.
  assert (Gs : cereg (Es s)) by reg.
  assert (Eq : dsubst (dcomp (dcomp s sigma) delta) r = q) by (unfold q; apply dsubst_seq, dcomp_assoc).
  pose proof (Htb (dcomp s sigma) (pi_sat s Ha)) as T; rewrite Eq in T.
  pose proof (pi_fill_coe s) as L; cbv zeta in L; fold q in L.
  apply (proj1 (cper_ty_ren _ _ _ _ _ _ Gs)) in L.
  pose proof (pi_fill s q) as Fq.
  apply (pi_to_line s q (ceval F (Es s) (dscons q (dcomp s D0))));
    [exact (cper_refl _ _ _ _ _ (reg_sx s) Fq) |].
  assert (Rf : creg (ceval F (Es s) (dscons q (dcomp s D0)))) by apply creg_eval, Gs.
  assert (Rc : creg (ceval C (Es s) (dcomp s D0))) by apply creg_eval, Gs.
  assert (Gl : cereg (ccons (ceval F (Es s) (dscons q (dcomp s D0))) (cenv_shift s Ex))) by reg.
  unfold ctube; apply cper_l_app_ren; [exact Gl | exact Gs | apply creg_shift, creg_eval, Ge |].
  apply (cper_r_eq _ _ _ _ (ceval bb (Es s) (dcomp s D0)));
    [exact Gl | apply creg_shift, creg_eval, Ge | apply comp_eq_sym, comp_eq_shift_eval, Ge |].
  apply cper_r_app_ren; [exact Gl | exact Gs | apply creg_app; [apply creg_eval; intros k; apply Gs | exact Rf] |].
  pose proof (pi_app s q _ _ _ _ T L) as P; unfold ctube in P.
  eapply cper_l_eq; [exact Gl | apply creg_app; [apply creg_eval; intros k; apply Gs | exact Rf]
    | apply comp_eq_app; [exact (pi_eval_kripke t rho s q G) | apply comp_eq_refl] |].
  eapply cper_r_eq; [exact Gl | apply creg_app; [apply creg_eval; intros k; apply Gs | exact Rc]
    | apply comp_eq_app; [exact (pi_base_kripke b rho s G) | apply comp_eq_refl] |].
  exact P.
Qed.

(** ** The composition of the body *)

(** The predicate at the line [B[u/x]], for terms [u] related along the
    line at the domain weakened past the argument. *)
Hypothesis K2 : forall u u',
  (forall s x, cper (ty_ren S A) (Es s) (dscons x (dcomp s D0))
     (ceval u (Es s) (dscons x (dcomp s D0))) (ceval u' (Es' s) (dscons x (dcomp s D0)))) ->
  ckan_at l (ty_subst (scons u (fun n => var (S n))) B) (ty_subst (scons u' (fun n => var (S n))) B')
    (ccons e Ex) (ccons e' Ex') D0.

Lemma pi_sat_iff s : Semantics.sat (dcomp s D0) a <-> Semantics.sat (dcomp s D0) a'.
Proof.
  rewrite <- !(sat_ext _ _ _ (dcomp_assoc s sigma delta)); apply Ea.
Qed.

Lemma pi_body_kan :
  let y := dsubst D0 r' in
  cper BF (ccons e Ex) (dscons y D0) (ceval (com_pi_body A B r r' a t b) (ccons e Ex) D0)
    (ceval (com_pi_body A' B' r1 r1' a' t' b') (ccons e' Ex') D0) /\
  (Semantics.sat D0 a -> cper BF (ccons e Ex) (dscons y D0)
     (ceval (com_pi_body A B r r' a t b) (ccons e Ex) D0) (ceval tb' (ccons e' Ex') (dscons y D0))) /\
  (dsubst D0 r = y -> cper BF (ccons e Ex) (dscons y D0)
     (ceval (com_pi_body A B r r' a t b) (ccons e Ex) D0) (ceval bb' (ccons e' Ex') D0)).
Proof.
  exact (K2 F F' (fun s x => proj1 (FK s x)) r r1 r' r1' a a' tb tb' bb bb'
    ltac:(rewrite !dsubst_dcomp, Er; reflexivity) ltac:(rewrite !dsubst_dcomp, Er'; reflexivity)
    pi_sat_iff pi_line_body pi_base pi_tube pi_adj).
Qed.

(** At the target the filler is the argument, so a relation in the
    line of the body there is one in the family at the argument. *)
Lemma pi_to_fam X Y :
  cper BF (ccons e Ex) (dscons (dsubst D0 r') D0) X Y ->
  cper B (ccons e Ex) (dcomp sigma (dscons (dsubst delta r') delta)) X Y.
Proof.
  intros P; set (y := dsubst D0 r') in P.
  pose proof pi_reg_e as Re; pose proof pi_reg_e' as Re'.
  destruct (cper_reg _ _ _ _ _ P) as (RX & RY).
  assert (Gx : cereg Ex) by reg.
  assert (Ge : cereg (ccons e Ex)) by reg.
  assert (Ge' : cereg (ccons e' Ex')) by reg.
  assert (G1 : cereg (Es dvar)) by reg.
  assert (Gd : cereg (cenv_shift dvar Ex)) by reg.
  apply (proj1 (cper_at_id _ _ _ _ _ _ Ge)) in P.
  assert (GF : cereg (ccons (ceval F (Es dvar) (dscons y (dcomp dvar D0))) (cenv_shift dvar Ex)))
    by (apply cereg_ccons; [apply creg_eval |]; reg).
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G1 GF (HF F dvar y (pi_fill_refl dvar y)))) in P.
  assert (Q : seq (dscons y (dcomp dvar D0)) (dcomp sigma (dscons (dsubst delta r') delta)))
    by (intros [| n]; [apply dsubst_dcomp | exact (dcomp_id_l D0 n)]).
  assert (He1 : cper A (cenv_shift dvar Ex) (dscons y (dcomp dvar D0)) e e').
  { exact (cper_eenv _ _ _ _ _ _ _ Gx Gd (ceenv_sym _ _ (ceenv_shift_dvar _ Gx)) (seq_sym _ _ Q) He). }
  assert (Ey : dsubst (dcomp dvar D0) r' = y) by (unfold y; rewrite dsubst_dcomp, dsubst_id; reflexivity).
  pose proof (proj2 (FK dvar y) Ey) as F2; cbv zeta in F2.
  apply (proj1 (cper_ty_ren _ _ _ _ _ _ G1)) in F2.
  apply (cper_r_eq _ _ _ _ _ (ceval (var 0) (ccons e' Ex') D0)) in F2;
    [| exact Gd | apply creg_eval, Ge' | apply comp_eq_shift_dvar, creg_eval, Ge'].
  apply (cper_r_ccof _ _ _ _ _ e') in F2; [| exact Gd | exact Re' | exact (ccof_var 0 _ D0 Ge')].
  assert (Gd' : cereg (cenv_shift dvar Ex')) by reg.
  pose proof (cteq_fam_common _ _ _ _ _ _ _ _ _ _ _ Gd Gd'
    (cteq_pi_line_fam l A B A' B' rho rho' delta G G' HL xi sigma dvar y) He1 F2) as S.
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ GF (cereg_ccons _ _ Re Gd) S)) in P.
  exact (cper_eenv _ _ _ _ _ _ _ (cereg_ccons _ _ Re Gd) Ge
    (ceenv_ccons _ _ _ _ (comp_eq_refl _) (ceenv_shift_dvar _ Gx)) Q P).
Qed.

(** The bodies of the two sides' [com_pi] at related arguments are
    related at the family. *)
Lemma pi_body :
  cper B (ccons e Ex) (dcomp sigma (dscons (dsubst delta r') delta))
    (ceval (com_pi_body A B r r' a t b) (ccons e Ex) D0)
    (ceval (com_pi_body A' B' r1 r1' a' t' b') (ccons e' Ex') D0).
Proof. exact (pi_to_fam _ _ (proj1 pi_body_kan)). Qed.

End Body.
