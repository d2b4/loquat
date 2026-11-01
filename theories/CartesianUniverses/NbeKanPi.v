(** The Kan predicate of C4's completeness model (NbeKan.v) at a Π
    type (C4's Norm, part (n3d8g3b3), docs/plans/c4-norm.md): [com] at
    [Π A B] is [com_pi], a λ whose body is a composition in the line
    [B[F/x]], where [F] fills the coercion of the argument
    (NbeKanPiBody.v). Applied to an argument, the composition is the
    body, so the three conclusions of the predicate at the line
    [B[F/x]] give those at Π: at the target the filler is the argument,
    the tube applied to it is the tube's instance, and along a trivial
    direction the coercion of the argument is the argument. The
    predicate at Π follows from it at the domain weakened past the
    argument and the filler's dimension, and at the lines [B[u/x]] for
    terms [u] related along the line, with the family's instance at a
    term related to itself, as at Σ (NbeKanSigma.v).

    Source: Written here, following C3's NbeKanPi.v (CartesianCircle),
    unchanged but for its imports and C4's relations. Departures: the
    predicate has a level (NbeKan.v); the parts of the Π type at the
    target come by NbeKanPiLaws.v's [cteq_pi_fam], and the relation at
    Π is read and proved through NbeSemPi.v's [cper_pi_iff], at a
    derivation from the Π type at the target to itself; C4's relation
    at Π is C3's clause, under every renaming and stage, so unlike the
    case at Σ no hypothesis on the family under renamings is added. The
    right side is a Π type (the decision of 2026-11-01 on the Kan
    predicate's level and right sides). C3's file follows C2's and
    C1c's NbeKanPi.v, and through them C1c's OpenKanPi.v, whose case of
    Π types ([kan_comp_pi]) it reads in the completeness model, after
    Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2,
    Theorem 4.19 (1), case Pi-C (p. 25).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanPiBody,
    CartesianUniverses.NbeNeApp, CartesianUniverses.NbeSemDsubst,
    CartesianInterval.Semantics.

    License: MIT. *)

From Loquat.CartesianInterval Require Import Semantics.
From Loquat.CartesianUniverses Require Export NbeKanPiBody.
From Loquat.CartesianUniverses Require Import NbeNeApp NbeSemDsubst.

(** * The case at Π *)

Section Pi.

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

Local Notation Ex xi sigma := (cenv_ren xi (cenv_shift sigma rho)).
Local Notation Ex' xi sigma := (cenv_ren xi (cenv_shift sigma rho')).
Local Notation y := (dsubst delta r').
Local Notation F := (fill (ty_ren S A) r' cbot abort (var 0)).
Local Notation F' := (fill (ty_ren S A') r1' cbot abort (var 0)).
Local Notation C' := (coe (ty_ren S A') r1' r1 (var 0)).

(** The predicate at the domain weakened past an argument and the
    filler's dimension, the family's instance at a term related to
    itself on each side, and the predicate at the lines [B[u/x]], at
    every argument related at the domain. *)
Hypotheses
  (Kf : forall xi sigma z e e', cper A (Ex xi sigma) (dcomp sigma (dscons z delta)) e e' ->
     forall s x, ckan_at l (ty_dsubst (dup dshift) (ty_ren S A)) (ty_dsubst (dup dshift) (ty_ren S A'))
       (cenv_shift s (ccons e (Ex xi sigma))) (cenv_shift s (ccons e' (Ex' xi sigma)))
       (dscons x (dcomp s (dcomp sigma delta))))
  (HF : forall xi sigma z e e', cper A (Ex xi sigma) (dcomp sigma (dscons z delta)) e e' ->
     forall u s x,
     let E := cenv_shift s (ccons e (Ex xi sigma)) in let D := dscons x (dcomp s (dcomp sigma delta)) in
     cper (ty_ren S A) E D (ceval u E D) (ceval u E D) ->
     cteq l (ty_subst (scons u (fun n => var (S n))) B) E D B
       (ccons (ceval u E D) (cenv_shift s (Ex xi sigma))) D)
  (HF' : forall xi sigma z e e', cper A (Ex xi sigma) (dcomp sigma (dscons z delta)) e e' ->
     forall u s x,
     let E := cenv_shift s (ccons e' (Ex' xi sigma)) in let D := dscons x (dcomp s (dcomp sigma delta)) in
     cper (ty_ren S A') E D (ceval u E D) (ceval u E D) ->
     cteq l (ty_subst (scons u (fun n => var (S n))) B') E D B'
       (ccons (ceval u E D) (cenv_shift s (Ex' xi sigma))) D)
  (K2 : forall xi sigma z e e', cper A (Ex xi sigma) (dcomp sigma (dscons z delta)) e e' ->
     forall u u',
     (forall s x,
        cper (ty_ren S A) (cenv_shift s (ccons e (Ex xi sigma))) (dscons x (dcomp s (dcomp sigma delta)))
          (ceval u (cenv_shift s (ccons e (Ex xi sigma))) (dscons x (dcomp s (dcomp sigma delta))))
          (ceval u' (cenv_shift s (ccons e' (Ex' xi sigma))) (dscons x (dcomp s (dcomp sigma delta))))) ->
     ckan_at l (ty_subst (scons u (fun n => var (S n))) B) (ty_subst (scons u' (fun n => var (S n))) B')
       (ccons e (Ex xi sigma)) (ccons e' (Ex' xi sigma)) (dcomp sigma delta)).

(** ** The line at the target *)

Lemma pi_cteq_y : cteq l (TPi A B) rho (dscons y delta) (TPi A' B') rho' (dscons y delta).
Proof.
  assert (G1 : cereg (cenv_shift dvar rho)) by reg.
  assert (G1' : cereg (cenv_shift dvar rho')) by reg.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 G1' G G' (ceenv_shift_id _ G) (dscons_seq _ _ _ (dcomp_id_l _))
    (ceenv_shift_id _ G') (dscons_seq _ _ _ (dcomp_id_l _)) (HL dvar y)).
Qed.

Lemma pi_fam xi sigma W W' : cper A (Ex xi sigma) (dcomp sigma (dscons y delta)) W W' ->
  cteq l B (ccons W (Ex xi sigma)) (dcomp sigma (dscons y delta)) B' (ccons W' (Ex' xi sigma))
    (dcomp sigma (dscons y delta)).
Proof. exact (proj2 (cteq_pi_fam _ _ _ _ _ _ _ _ _ xi sigma G G' pi_cteq_y) W W'). Qed.

(** An argument related to the other side's argument may stand for it
    in the family. *)
Lemma pi_fam_move xi sigma e e' W X Y :
  cper A (Ex xi sigma) (dcomp sigma (dscons y delta)) e e' ->
  cper A (Ex xi sigma) (dcomp sigma (dscons y delta)) W e' ->
  cper B (ccons W (Ex xi sigma)) (dcomp sigma (dscons y delta)) X Y ->
  cper B (ccons e (Ex xi sigma)) (dcomp sigma (dscons y delta)) X Y.
Proof.
  intros He HW P.
  destruct (cper_reg _ _ _ _ _ He) as (Re & _); destruct (cper_reg _ _ _ _ _ HW) as (RW & _).
  assert (Gx : cereg (Ex xi sigma)) by reg.
  assert (Gx' : cereg (Ex' xi sigma)) by reg.
  exact (proj1 (cper_teq _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ RW Gx) (cereg_ccons _ _ Re Gx)
    (cteq_fam_common _ _ _ _ _ _ _ _ _ _ _ Gx Gx' (pi_fam xi sigma) He HW)) P).
Qed.

(** ** The argument at the target *)

(** The other side's filler at the target is related to its argument. *)
Lemma pi_fill_r_target xi sigma e e' (He : cper A (Ex xi sigma) (dcomp sigma (dscons y delta)) e e') :
  let D0 := dcomp sigma delta in let y0 := dsubst D0 r' in
  cper (ty_ren S A) (cenv_shift dvar (ccons e (Ex xi sigma))) (dscons y0 (dcomp dvar D0))
    (ceval F' (cenv_shift dvar (ccons e' (Ex' xi sigma))) (dscons y0 (dcomp dvar D0)))
    (comp_shift dvar (ceval (var 0) (ccons e' (Ex' xi sigma)) D0)).
Proof.
  intros D0 y0.
  assert (Ey : dsubst (dcomp dvar D0) r' = y0) by (unfold y0; rewrite dsubst_dcomp, dsubst_id; reflexivity).
  destruct (fill_coe_kan l A B A' B' rho rho' delta G G' HL r' r1' xi sigma e e' Er' He
    (Kf xi sigma _ e e' He) dvar y0) as (F1 & F2); cbv zeta in F1, F2; specialize (F2 Ey).
  destruct (cper_reg _ _ _ _ _ He) as (Re & _).
  assert (G1 : cereg (cenv_shift dvar (ccons e (Ex xi sigma)))) by reg.
  exact (cper_trans _ _ _ _ _ _ G1 (cper_sym _ _ _ _ _ G1 F1) F2).
Qed.

(** What is related at the target to the other side's argument, read
    through the shift by [dvar], is related to it at the domain. *)
Lemma pi_at_target xi sigma e e' X X' (He : cper A (Ex xi sigma) (dcomp sigma (dscons y delta)) e e') :
  let D0 := dcomp sigma delta in let y0 := dsubst D0 r' in
  cper (ty_ren S A) (cenv_shift dvar (ccons e (Ex xi sigma))) (dscons y0 (dcomp dvar D0)) X
    (comp_shift dvar (ceval (var 0) (ccons e' (Ex' xi sigma)) D0)) ->
  comp_eq X X' -> creg X' -> cper A (Ex xi sigma) (dcomp sigma (dscons y delta)) X' e'.
Proof.
  intros D0 y0 P EX RX'.
  destruct (cper_reg _ _ _ _ _ He) as (Re & Re').
  assert (Gx : cereg (Ex xi sigma)) by reg.
  assert (Ge : cereg (ccons e (Ex xi sigma))) by reg.
  assert (Ge' : cereg (ccons e' (Ex' xi sigma))) by reg.
  assert (G1 : cereg (cenv_shift dvar (ccons e (Ex xi sigma)))) by reg.
  assert (Gd : cereg (cenv_shift dvar (Ex xi sigma))) by reg.
  apply (proj1 (cper_ty_ren _ _ _ _ _ _ G1)) in P.
  apply (cper_r_eq _ _ _ _ _ (ceval (var 0) (ccons e' (Ex' xi sigma)) D0)) in P;
    [| exact Gd | apply creg_eval, Ge' | apply comp_eq_shift_dvar, creg_eval, Ge'].
  apply (cper_r_ccof _ _ _ _ _ e') in P; [| exact Gd | exact Re' | exact (ccof_var 0 _ D0 Ge')].
  assert (Q : seq (dscons y0 (dcomp dvar D0)) (dcomp sigma (dscons y delta)))
    by (intros [| n]; [apply dsubst_dcomp | exact (dcomp_id_l D0 n)]).
  exact (cper_ext _ _ _ _ _ _ _ Gx EX (comp_eq_refl _) RX' Re' (cper_eenv _ _ _ _ _ _ _ Gd Gx (ceenv_shift_id _ Gx) Q P)).
Qed.

(** ** The three conclusions at an argument *)

Local Notation c := (ceval (com (TPi A B) r r' a t b) rho delta).

Section Arg.

Variables (xi : nat -> nat) (sigma : stage) (e e' : comp).
Hypothesis He : cper A (Ex xi sigma) (dcomp sigma (dscons y delta)) e e'.

Let PBK := pi_body_kan l A B A' B' r r1 r' r1' a a' t t' b b' rho rho' delta G G' Er Er' Ea HL Hb Ht Htb
  xi sigma e e' He (Kf xi sigma _ e e' He) (HF xi sigma _ e e' He) (HF' xi sigma _ e e' He)
  (K2 xi sigma _ e e' He).

Let P2F X Y := pi_to_fam l A B A' B' r' r1' rho rho' delta G G' Er' HL xi sigma e e' He
  (Kf xi sigma _ e e' He) (HF xi sigma _ e e' He) X Y.

Lemma pi_arg_com :
  cper B (ccons e (Ex xi sigma)) (dcomp sigma (dscons y delta))
    (capp (cren xi (comp_shift sigma c)) e)
    (capp (cren xi (comp_shift sigma (ceval (com (TPi A' B') r1 r1' a' t' b') rho' delta))) e').
Proof.
  destruct (cper_reg _ _ _ _ _ He) as (Re & Re').
  assert (Ge : cereg (ccons e (Ex xi sigma))) by reg.
  apply cper_l_app_com_pi; [exact Ge | exact G | exact Re |].
  apply cper_r_app_com_pi; [exact Ge | exact G' | exact Re' |].
  exact (pi_body l A B A' B' r r1 r' r1' a a' t t' b b' rho rho' delta G G' Er Er' Ea HL Hb Ht Htb
    xi sigma e e' He (Kf xi sigma _ e e' He) (HF xi sigma _ e e' He) (HF' xi sigma _ e e' He)
    (K2 xi sigma _ e e' He)).
Qed.

(** Where the cofibration holds, the composition applied is the tube at
    the target applied. *)
Lemma pi_arg_tube : Semantics.sat delta a ->
  cper B (ccons e (Ex xi sigma)) (dcomp sigma (dscons y delta))
    (capp (cren xi (comp_shift sigma c)) e)
    (capp (cren xi (comp_shift sigma (ceval t' rho' (dscons y delta)))) e').
Proof.
  intros Ha; set (D0 := dcomp sigma delta); set (y0 := dsubst D0 r').
  destruct (cper_reg _ _ _ _ _ He) as (Re & Re').
  assert (Gx : cereg (Ex xi sigma)) by reg.
  assert (Gx' : cereg (Ex' xi sigma)) by reg.
  assert (Ge : cereg (ccons e (Ex xi sigma))) by reg.
  assert (Ge' : cereg (ccons e' (Ex' xi sigma))) by reg.
  assert (G1 : cereg (cenv_shift dvar rho)) by reg.
  assert (G1' : cereg (cenv_shift dvar rho')) by reg.
  pose proof PBK as K; cbv zeta in K; destruct K as (_ & K & _).
  pose proof (P2F _ _ (K (sat_mono _ sigma _ Ha))) as P1.
  (* the tube at the target, related to itself at Π *)
  pose proof (Ht dvar y (sat_mono _ dvar _ Ha)) as T; unfold ctube in T.
  assert (Q : seq (dscons y (dcomp dvar delta)) (dscons y delta)) by apply dscons_seq, dcomp_id_l.
  apply (cper_eenv _ _ _ _ _ _ _ G1 G (ceenv_shift_id _ G) Q) in T.
  apply (cper_ext _ _ _ _ _ (ceval t rho (dscons y delta)) (ceval t' rho' (dscons y delta)) G) in T;
    [| apply comp_eq_eval; [apply ceenv_shift_id, G | exact Q]
     | apply comp_eq_eval; [apply ceenv_shift_id, G' | exact Q] | apply creg_eval, G | apply creg_eval, G'].
  pose proof (cper_refl_r _ _ _ _ _ G T) as T'.
  (* the other side's filler at the target is its argument *)
  assert (RF : creg (ceval F' (ccons e' (Ex' xi sigma)) (dscons y0 D0))) by apply creg_eval, Ge'.
  pose proof (pi_at_target xi sigma e e' _ (ceval F' (ccons e' (Ex' xi sigma)) (dscons y0 D0)) He
    (pi_fill_r_target xi sigma e e' He)
    (comp_eq_eval _ _ _ _ _ (ceenv_shift_id _ Ge') (dscons_seq _ _ _ (dcomp_id_l _))) RF) as R1.
  pose proof (pi_fam_move _ _ _ _ _ _ _ He R1 (cper_pi_ap _ _ _ _ _ _ xi sigma _ _ G T' R1)) as P2.
  assert (Qs : seq (dcomp sigma (dscons y delta)) (dscons y0 D0))
    by (intros [| n]; [symmetry; apply dsubst_dcomp | reflexivity]).
  apply (cper_l_eq _ _ _ _ (capp (ceval t' (Ex' xi sigma) (dscons y0 D0)) (ceval F' (ccons e' (Ex' xi sigma)) (dscons y0 D0))))
    in P2; [| exact Ge | apply creg_app; [apply creg_eval, Gx' | exact RF]
    | apply comp_eq_app; [| apply comp_eq_refl];
      exact (comp_eq_trans _ _ _ (comp_eq_eval_kripke t' xi sigma rho' (dscons y delta) G')
        (comp_eq_eval _ _ _ _ _ (ceenv_refl _) Qs))].
  pose proof (cper_l_app_ren _ _ _ t' F' (ccons e' (Ex' xi sigma)) (dscons y0 D0) _ Ge Ge'
    ltac:(apply creg_app; [apply creg_ren, creg_shift, creg_eval, G' | exact Re']) P2) as P3.
  apply cper_l_app_com_pi; [exact Ge | exact G | exact Re |].
  exact (cper_trans _ _ _ _ _ _ Ge P1 P3).
Qed.

(** Along a trivial direction, the composition applied is the base
    applied. *)
Lemma pi_arg_base : dsubst delta r = dsubst delta r' ->
  cper B (ccons e (Ex xi sigma)) (dcomp sigma (dscons y delta))
    (capp (cren xi (comp_shift sigma c)) e)
    (capp (cren xi (comp_shift sigma (ceval b' rho' delta))) e').
Proof.
  intros Hr; set (D0 := dcomp sigma delta); set (y0 := dsubst D0 r').
  destruct (cper_reg _ _ _ _ _ He) as (Re & Re').
  assert (Gx' : cereg (Ex' xi sigma)) by reg.
  assert (Ge : cereg (ccons e (Ex xi sigma))) by reg.
  assert (Ge' : cereg (ccons e' (Ex' xi sigma))) by reg.
  assert (Hr0 : dsubst D0 r = y0) by (unfold y0, D0; rewrite !dsubst_dcomp, Hr; reflexivity).
  pose proof PBK as K; cbv zeta in K; destruct K as (_ & _ & K).
  pose proof (P2F _ _ (K Hr0)) as P1.
  (* the base, related to itself at Π at the target *)
  pose proof Hb as Hb0; rewrite Hr in Hb0.
  pose proof (cper_refl_r _ _ _ _ _ G Hb0) as T'.
  (* the other side's coercion along the trivial direction is its argument *)
  assert (Eq1 : dsubst (dcomp dvar D0) r1 = y0)
    by (unfold y0, D0; rewrite !dsubst_dcomp, dsubst_id, <- Er, Hr; reflexivity).
  pose proof (pi_fill_coe_r l A B A' B' r1 r' r1' rho rho' delta G G' Er' HL xi sigma e e' He
    (Kf xi sigma _ e e' He) dvar) as L; cbv zeta in L; fold D0 in L; rewrite Eq1 in L.
  pose proof (pi_line_dom_ren l A B A' B' r' rho rho' delta G G' HL xi sigma e e' He dvar y0) as LD.
  assert (G1 : cereg (cenv_shift dvar (ccons e (Ex xi sigma)))) by reg.
  assert (G1' : cereg (cenv_shift dvar (ccons e' (Ex' xi sigma)))) by reg.
  apply (proj2 (cper_teq _ _ _ _ _ _ _ _ _ G1 G1' LD)) in L.
  pose proof (cper_trans _ _ _ _ _ _ G1 (cper_sym _ _ _ _ _ G1 L)
    (pi_fill_r_target xi sigma e e' He)) as N.
  assert (RC : creg (ceval C' (ccons e' (Ex' xi sigma)) D0)) by apply creg_eval, Ge'.
  pose proof (pi_at_target xi sigma e e' _ (ceval C' (ccons e' (Ex' xi sigma)) D0) He N
    (comp_eq_eval _ _ _ _ _ (ceenv_shift_id _ Ge') (dcomp_id_l _)) RC) as R1.
  pose proof (pi_fam_move _ _ _ _ _ _ _ He R1 (cper_pi_ap _ _ _ _ _ _ xi sigma _ _ G T' R1)) as P2.
  apply (cper_l_eq _ _ _ _ (capp (ceval b' (Ex' xi sigma) D0) (ceval C' (ccons e' (Ex' xi sigma)) D0)))
    in P2; [| exact Ge | apply creg_app; [apply creg_eval, Gx' | exact RC]
    | apply comp_eq_app; [apply comp_eq_eval_kripke, G' | apply comp_eq_refl]].
  pose proof (cper_l_app_ren _ _ _ b' C' (ccons e' (Ex' xi sigma)) D0 _ Ge Ge'
    ltac:(apply creg_app; [apply creg_ren, creg_shift, creg_eval, G' | exact Re']) P2) as P3.
  apply cper_l_app_com_pi; [exact Ge | exact G | exact Re |].
  exact (cper_trans _ _ _ _ _ _ Ge P1 P3).
Qed.

End Arg.

Lemma pi_kan :
  cper (TPi A B) rho (dscons y delta) c (ceval (com (TPi A' B') r1 r1' a' t' b') rho' delta) /\
  (Semantics.sat delta a -> cper (TPi A B) rho (dscons y delta) c (ceval t' rho' (dscons y delta))) /\
  (dsubst delta r = dsubst delta r' -> cper (TPi A B) rho (dscons y delta) c (ceval b' rho' delta)).
Proof.
  destruct (cteq_refl _ _ _ _ _ _ _ G G' pi_cteq_y) as (R & D).
  split; [| split; [intros Ha | intros Hr]]; apply (proj2 (cper_pi_iff _ _ _ _ _ _ _ _ G D));
    (split; [apply creg_eval, G | split; [apply creg_eval, G' | intros xi sigma e e' He]]).
  - exact (pi_arg_com xi sigma e e' He).
  - exact (pi_arg_tube xi sigma e e' He Ha).
  - exact (pi_arg_base xi sigma e e' He Hr).
Qed.

End Pi.

(** The predicate at a Π type follows from it at the domain weakened
    past an argument and the filler's dimension, and at the lines
    [B[u/x]] for terms [u] related along the line, with the family's
    instance at a term related to itself on each side, at every
    argument related at the domain. *)
Theorem ckan_at_pi l A B A' B' rho rho' delta : cereg rho -> cereg rho' ->
  (forall xi sigma z e e', cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma (dscons z delta)) e e' ->
     forall s x, ckan_at l (ty_dsubst (dup dshift) (ty_ren S A)) (ty_dsubst (dup dshift) (ty_ren S A'))
       (cenv_shift s (ccons e (cenv_ren xi (cenv_shift sigma rho))))
       (cenv_shift s (ccons e' (cenv_ren xi (cenv_shift sigma rho'))))
       (dscons x (dcomp s (dcomp sigma delta)))) ->
  (forall xi sigma z e e', cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma (dscons z delta)) e e' ->
     forall u s x,
     let E := cenv_shift s (ccons e (cenv_ren xi (cenv_shift sigma rho))) in
     let D := dscons x (dcomp s (dcomp sigma delta)) in
     cper (ty_ren S A) E D (ceval u E D) (ceval u E D) ->
     cteq l (ty_subst (scons u (fun n => var (S n))) B) E D B
       (ccons (ceval u E D) (cenv_shift s (cenv_ren xi (cenv_shift sigma rho)))) D) ->
  (forall xi sigma z e e', cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma (dscons z delta)) e e' ->
     forall u s x,
     let E := cenv_shift s (ccons e' (cenv_ren xi (cenv_shift sigma rho'))) in
     let D := dscons x (dcomp s (dcomp sigma delta)) in
     cper (ty_ren S A') E D (ceval u E D) (ceval u E D) ->
     cteq l (ty_subst (scons u (fun n => var (S n))) B') E D B'
       (ccons (ceval u E D) (cenv_shift s (cenv_ren xi (cenv_shift sigma rho')))) D) ->
  (forall xi sigma z e e', cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma (dscons z delta)) e e' ->
     forall u u',
     (forall s x,
        let E := cenv_shift s (ccons e (cenv_ren xi (cenv_shift sigma rho))) in
        let E' := cenv_shift s (ccons e' (cenv_ren xi (cenv_shift sigma rho'))) in
        let D := dscons x (dcomp s (dcomp sigma delta)) in
        cper (ty_ren S A) E D (ceval u E D) (ceval u' E' D)) ->
     ckan_at l (ty_subst (scons u (fun n => var (S n))) B) (ty_subst (scons u' (fun n => var (S n))) B')
       (ccons e (cenv_ren xi (cenv_shift sigma rho))) (ccons e' (cenv_ren xi (cenv_shift sigma rho')))
       (dcomp sigma delta)) ->
  ckan_at l (TPi A B) (TPi A' B') rho rho' delta.
Proof.
  intros G G' Kf HF HF' K2 r r1 r' r1' a a' t t' b b' Er Er' Ea HL Hb Ht Htb.
  exact (pi_kan l A B A' B' r r1 r' r1' a a' t t' b b' rho rho' delta G G' Er Er' Ea HL Hb Ht Htb
    Kf HF HF' K2).
Qed.

(** * Examples *)

(** Compositions at [bool → bool] satisfy the predicate. *)
Example ckan_at_pi_bool l rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at l (TPi TBool TBool) (TPi TBool TBool) rho rho' delta.
Proof.
  intros G G'; apply ckan_at_pi; [exact G | exact G'
    | intros xi sigma z e e' He s x; destruct (cper_reg _ _ _ _ _ He); apply ckan_at_bool; reg
    | intros; exists bool_rel; apply teq_bool_any | intros; exists bool_rel; apply teq_bool_any
    | intros xi sigma z e e' He u u' _; destruct (cper_reg _ _ _ _ _ He); apply ckan_at_bool; reg].
Qed.
