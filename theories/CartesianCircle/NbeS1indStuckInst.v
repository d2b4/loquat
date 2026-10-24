(** The premises of C3's NbeS1indStuck.v's [s1v_com_stuck], at a later
    stage [s] where a stuck scrutinee [X] reads a stuck composition
    [Xs] again: the instances of [s1var] (NbeS1indVar.v) under the
    environment of [s1ind_comt] at [Xs] related to those under the
    shifted tube, base and branches of [X], at the base and along the
    tube where the cofibration holds, and the tube at the source
    against the base under the first. They are NbeS1indInst.v's, the
    other side given by the shifted tube and base of [X], which
    NbeS1indStuck.v's [s1v_parts_stuck] relates to [Xs], from
    NbeS1indRule.v's [s1vrel] at the bases, the tubes and the tube at
    the source against the base: the pairs of [s1coh_hbase] and
    [s1coh_htube] (NbePerS1.v), and the clause of [cs1_hcom] at [Xs].
    The branches read at the stage [s] after [σ] are those read at
    [σ], shifted to [s], up to equality ([ceenv_cs1envp_branches]).

    Source: Written here, for the composition that [s1ind] evaluates on
    a stuck composition (Typing.v's [s1ind_com], after Sterling and
    Angiuli, arXiv 2101.11479v2, Fig. 11, p. 21), from C3's
    NbeS1indInst.v and NbeS1indStuck.v.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeS1indStuck, CartesianCircle.NbeS1indInst,
    CartesianCircle.NbeHcomS1ind, CartesianCircle.NbeSubst,
    CartesianCircle.NbePerShiftGlue, CartesianCircle.NbeKanValid,
    CartesianCircle.NbeKanLineEq, CartesianInterval.Instances,
    CartesianInterval.Semantics.

    License: MIT. *)

From Loquat.CartesianInterval Require Instances Semantics.
From Loquat.CartesianCircle Require Export NbeS1indStuck NbeS1indInst.
From Loquat.CartesianCircle Require Import NbeHcomS1ind NbeSubst NbePerShiftGlue NbeKanValid NbeKanLineEq.

(** Environments of [s1ind_comt] with equal branches are equal. *)
Lemma ceenv_cs1envp_branches T B wb wb' wl wl' rho :
  comp_eq wb wb' -> comp_eq wl wl' -> ceenv (cs1envp T B wb wl rho) (cs1envp T B wb' wl' rho).
Proof.
  intros Eb El; unfold cs1envp.
  repeat apply ceenv_ccons; try apply comp_eq_refl; try assumption; apply ceenv_refl.
Qed.

Section StuckInst.

Variables (phi : list cof) (Gamma : list ty) (delta sigma : stage) (tau : nat -> tm) (rho : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (E : csub_per Gamma delta tau rho tau rho).
Variables (C : ty) (b l u : tm).
Hypotheses (HC : csv phi (TS1 :: Gamma) C C) (KC : ckanv phi (TS1 :: Gamma) C C)
  (Hb : csem_tm_eq phi Gamma b b (s1vbase C))
  (Hp : csem_tm_eq phi Gamma (plam l) (plam l) (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) b b)).
Variables (r r' : dim) (a : cof).

(** As in NbeS1indStuck.v, with the branches read from [b] and
    [plam l], at [σ] and at [s ∘ σ]. *)
Local Notation X := (comp_shift sigma (ceval u rho delta)).
Local Notation wb := (comp_shift sigma (ceval (tm_subst tau b) rho delta)).
Local Notation wl := (comp_shift sigma (ceval (tm_subst tau (plam l)) rho delta)).

Hypotheses (PX : cper TS1 (cenv_shift sigma rho) (dcomp sigma delta) X X) (H : chcom X r r' a).

Variables (s : stage) (a1 : cof).
Hypotheses (Q : dsubst s r <> dsubst s r') (Ha : ~ Semantics.sat s a).

Local Notation ds := (dcomp (dcomp s sigma) delta).
Local Notation zs := (dcomp dshift (dcomp (dcomp s sigma) delta)).
Local Notation Xs := (comp_shift (dcomp s sigma) (ceval u rho delta)).
Local Notation wbs := (comp_shift (dcomp s sigma) (ceval (tm_subst tau b) rho delta)).
Local Notation wls := (comp_shift (dcomp s sigma) (ceval (tm_subst tau (plam l)) rho delta)).
Local Notation envs := (cs1env Xs wbs wls (cenv_shift (dcomp s sigma) rho)).
Local Notation envs' := (cs1envp (comp_shift (dup s) (chtube X)) (comp_shift s (chbase X)) (comp_shift s wb)
  (comp_shift s wl) (cenv_shift (dcomp s sigma) rho)).
Local Notation envi := (cs1envp (comp_shift (dup s) (chtube X)) (comp_shift s (chbase X)) wbs wls
  (cenv_shift (dcomp s sigma) rho)).
Local Notation tube := (papp (var 1) (dvar 0)).
Local Notation T x z C0 :=
  (ty_subst (scons x (s1sub x z tau)) (ty_ren (up_ren (fun k => 3 + k)) (ty_dsubst z C0)))
  (z in scope function_scope).
Local Notation V x z C0 := (tm_subst (s1sub x z tau) (s1var (ty_dsubst z C0)))
  (z in scope function_scope).

Hypotheses (H1 : chcom Xs (dsubst s r) (dsubst s r') a1)
  (Ha1 : forall s', Semantics.sat s' a1 <-> Semantics.sat s' (csubst s a)).

(** [s1vrel] at the base of [Xs] against the shifted base of [X], at
    the tube of [Xs] against the shifted tube of [X] where the
    cofibration holds, and at the tube of [Xs] at the source against
    its base there. *)
Hypotheses (IB : forall s', s1vrel (comp_shift s' (chbase Xs)) (comp_shift s' (comp_shift s (chbase X))))
  (IT : forall s' x, Semantics.sat s' a1 ->
     s1vrel (comp_shift (dscons x s') (chtube Xs)) (comp_shift (dscons x s') (comp_shift (dup s) (chtube X))))
  (ITB : forall s', Semantics.sat s' a1 ->
     s1vrel (comp_shift (dscons (dsubst s' (dsubst s r)) s') (chtube Xs)) (comp_shift s' (chbase Xs))).

Let RX : creg X. Proof. apply creg_shift, creg_eval, G. Qed.
Let RXs : creg Xs. Proof. apply creg_shift, creg_eval, G. Qed.
Let RT' : creg (comp_shift (dup s) (chtube X)). Proof. apply creg_shift, (proj1 (creg_tube_base _ RX)). Qed.
Let RB' : creg (comp_shift s (chbase X)). Proof. apply creg_shift, (proj2 (creg_tube_base _ RX)). Qed.

Let PS := s1v_parts_stuck delta sigma rho G u r r' a PX H s a1 Q Ha H1 Ha1.

(** The branches at [s ∘ σ] are those at [σ] shifted to [s]. *)
Let Es : cereg envs.
Proof. apply cereg_cs1env; first [exact RXs | apply creg_shift, creg_eval, G | apply cereg_shift, G]. Qed.
Let Es' : cereg envs'.
Proof.
  apply cereg_cs1envp; first [exact RT' | exact RB' | apply creg_shift, creg_shift, creg_eval, G | apply cereg_shift, G].
Qed.

Let Ee : ceenv envi envs'.
Proof. apply ceenv_cs1envp_branches; apply comp_eq_sym, comp_eq_shift_comp, creg_eval, G. Qed.

(** At the base. *)
Theorem s1v_stuck_base :
  cper (T (var 0) ds C) envs dvar (ceval (V (var 0) ds C) envs dvar) (ceval (V (var 0) ds C) envs' dvar).
Proof.
  pose proof (s1v_inst_base phi Gamma delta (dcomp s sigma) tau tau rho rho Hs G G E C C b b l l HC KC Hb Hp
    Xs _ _ (dsubst s r) a1 (csubst s a) RXs RT' RB' PS IB) as P.
  exact (cper_r_eq _ _ _ _ _ _ Es (creg_eval _ _ _ Es') (comp_eq_eval _ _ _ _ _ Ee (seq_refl _)) P).
Qed.

(** Along the tube, where the cofibration holds. *)
Theorem s1v_stuck_tube t y : Semantics.sat (dcomp t dvar) a1 ->
  cper (T tube zs C) (cenv_shift t envs) (dscons y (dcomp t dvar))
    (ceval (V tube zs C) (cenv_shift t envs) (dscons y (dcomp t dvar)))
    (ceval (V tube zs C) (cenv_shift t envs') (dscons y (dcomp t dvar))).
Proof.
  intros Hx.
  pose proof (s1v_inst_tube phi Gamma delta (dcomp s sigma) tau tau rho rho Hs G G E C C b b l l HC KC Hb Hp
    Xs _ _ (dsubst s r) a1 (csubst s a) RXs RT' RB' PS IT t y Hx) as P.
  exact (cper_r_eq _ _ _ _ _ _ (cereg_shift _ _ Es) (creg_eval _ _ _ (cereg_shift _ _ Es'))
    (comp_eq_eval _ _ _ _ _ (ceenv_shift _ _ _ Ee) (seq_refl _)) P).
Qed.

(** The tube at the source against the base, under the environment at
    [Xs], where the cofibration holds. *)
Theorem s1v_stuck_src t : Semantics.sat (dcomp t dvar) a1 ->
  cper (T tube zs C) (cenv_shift t envs) (dscons (dsubst (dcomp t dvar) (dsubst s r)) (dcomp t dvar))
    (ceval (V tube zs C) (cenv_shift t envs) (dscons (dsubst (dcomp t dvar) (dsubst s r)) (dcomp t dvar)))
    (ceval (V (var 0) zs C) (cenv_shift t envs) (dscons (dsubst (dcomp t dvar) (dsubst s r)) (dcomp t dvar))).
Proof.
  exact (s1v_inst_src phi Gamma delta (dcomp s sigma) tau tau rho rho Hs G G E C C b b l l HC KC Hb Hp
    Xs _ _ (dsubst s r) a1 (csubst s a) RXs RT' RB' PS ITB t).
Qed.

End StuckInst.
