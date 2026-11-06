(** The relation of a fiber and of its contractibility to their closures in C4's gluing family
    (Gluing.v): a function and a point tied to their closures relate [hfiber], and [contractible]
    of it, to the closures of the same shape, at every later stage ([gty_rel_fiber]). Part
    (n4e5c1) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingContrAt.v (CartesianCircle). Departure: C3 reads a
    fiber from its type's shape, so has no such relation. A later stage's derivation does not
    exist at the renamed closure, so the parts at a renaming come from the Π clause
    ([cteq_fun_at]).

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingKanBound.
From Loquat.CartesianUniverses Require Import NbeKanPiLaws NbeNeApp NbeRenLaws GluingReflectVar GluingPathParts NbeSemComplete.
Import ListNotations.

(** * The environments reached *)

Lemma kreach_form E E' D E1 E1' D1 : cereg E -> cereg E' -> kreach E E' D E1 E1' D1 ->
  exists xi s, ceenv E1 (cenv_ren xi (cenv_shift s E)) /\ ceenv E1' (cenv_ren xi (cenv_shift s E')) /\ seq D1 (dcomp s D).
Proof.
  intros G G' K; induction K as [| xi sigma E1 E1' D1 K (x & s & H1 & H2 & H3) | s0 E1 E1' D1 K (x & s & H1 & H2 & H3)].
  - exists (fun n => n), dvar; split; [exact (ceenv_sym _ _ (ceenv_ren_id_shift _ G)) |].
    split; [exact (ceenv_sym _ _ (ceenv_ren_id_shift _ G')) | exact (seq_sym _ _ (dcomp_id_l _))].
  - exists (fun n => xi (x n)), (dcomp sigma s); split; [| split].
    + refine (ceenv_trans _ _ _ (ceenv_ren _ _ _ (ceenv_shift _ _ _ H1)) _).
      refine (ceenv_trans _ _ _ (ceenv_ren _ _ _ (ceenv_sym _ _ (ceenv_ren_shift x sigma s E G))) _).
      exact (ceenv_ren_comp _ _ _).
    + refine (ceenv_trans _ _ _ (ceenv_ren _ _ _ (ceenv_shift _ _ _ H2)) _).
      refine (ceenv_trans _ _ _ (ceenv_ren _ _ _ (ceenv_sym _ _ (ceenv_ren_shift x sigma s E' G'))) _).
      exact (ceenv_ren_comp _ _ _).
    + exact (seq_trans _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) H3) (seq_sym _ _ (dcomp_assoc _ _ _))).
  - exists x, (dcomp s0 s); split; [| split].
    + refine (ceenv_trans _ _ _ (ceenv_shift _ _ _ H1) _).
      exact (ceenv_sym _ _ (ceenv_ren_shift x s0 s E G)).
    + refine (ceenv_trans _ _ _ (ceenv_shift _ _ _ H2) _).
      exact (ceenv_sym _ _ (ceenv_ren_shift x s0 s E' G')).
    + exact (seq_trans _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) H3) (seq_sym _ _ (dcomp_assoc _ _ _))).
Qed.

(** * A function type's parts at every environment reached *)

Lemma cteq_fun_at l T B Tc Bc E D E' D' : cereg E -> cereg E' ->
  cteq l (TPi T (ty_ren S B)) E D (TPi Tc (ty_ren S Bc)) E' D' -> forall xi s,
  cteq l T (cenv_ren xi (cenv_shift s E)) (dcomp s D) Tc (cenv_ren xi (cenv_shift s E')) (dcomp s D') /\
  cteq l B (cenv_ren xi (cenv_shift s E)) (dcomp s D) Bc (cenv_ren xi (cenv_shift s E')) (dcomp s D').
Proof.
  intros G G' C xi s.
  destruct (cteq_pi_fam _ _ _ _ _ _ _ _ _ xi s G G' C) as (Cd & Cf); split; [exact Cd |].
  pose proof (cereg_ren xi _ (cereg_shift s _ G)) as Gx.
  pose proof (cereg_ren xi _ (cereg_shift s _ G')) as Gx'.
  pose proof (cteq_refl _ _ _ _ _ _ _ Gx Gx' Cd) as Cs.
  pose proof (cper_creflect _ _ _ _ _ Gx (nterm_var 0) Cs) as Pa.
  pose proof (Cf _ _ Pa) as CP.
  pose proof (proj1 (cper_reg _ _ _ _ _ Pa)) as Ra.
  pose proof (proj1 (cteq_ty_ren_r _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra Gx) (cereg_ccons _ _ Ra Gx')) CP) as C1.
  pose proof (proj1 (cteq_ty_ren_l _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra Gx) (fun n => Gx' n)) C1) as C2.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (fun n => Gx _) (fun n => Gx' _) Gx Gx'
    (fun n => comp_eq_refl _) (seq_refl _) (fun n => comp_eq_refl _) (seq_refl _) C2).
Qed.

(** * Across stages *)

Lemma cteq_undsubst_r k A rho delta B zeta rho' delta' : cereg rho -> cereg rho' ->
  cteq k A rho delta (ty_dsubst zeta B) rho' delta' -> cteq k A rho delta B rho' (dcomp delta' zeta).
Proof.
  intros G G' C; rewrite <- (ty_dsubst_id A) in C.
  pose proof (proj1 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ G G') C) as C1.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G G' G G' (ceenv_refl _) (dcomp_id_r _) (ceenv_refl _) (seq_refl _) C1).
Qed.

Section Stages.
Variables (l : nat) (T B : ty) (f v : tm) (Tc Bc : ty) (F V : tm) (E E' : cenv) (D' : stage).
Hypotheses (G : cereg E) (G' : cereg E')
  (HT : forall xi s, cteq l T (cenv_ren xi (cenv_shift s E)) (dcomp s dvar) Tc (cenv_ren xi (cenv_shift s E')) (dcomp s D'))
  (HB : forall xi s, cteq l B (cenv_ren xi (cenv_shift s E)) (dcomp s dvar) Bc (cenv_ren xi (cenv_shift s E')) (dcomp s D'))
  (Hf : cper (TPi T (ty_ren S B)) E dvar (ceval f E dvar) (ceval F E' D'))
  (Hv : cper B E dvar (ceval v E dvar) (ceval V E' D')).

Let at_reached (X Xc : ty)
  (H : forall xi s, cteq l X (cenv_ren xi (cenv_shift s E)) (dcomp s dvar) Xc (cenv_ren xi (cenv_shift s E')) (dcomp s D')) :
  forall E1 E1' D1, kreach E E' dvar E1 E1' D1 -> cteq l X E1 D1 (ty_dsubst D' Xc) E1' D1.
Proof.
  intros E1 E1' D1 K.
  destruct (kreach_form _ _ _ _ _ _ G G' K) as (xi & s & H1 & H2 & H3).
  destruct (kreach_reg _ _ _ _ _ _ G G' K) as (G1 & G1').
  apply (cteq_dsubst_r _ _ _ _ _ _ _ _ G1 G1').
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ G)) (cereg_ren _ _ (cereg_shift _ _ G')) G1 G1'
    (ceenv_sym _ _ H1) (seq_sym _ _ H3) (ceenv_sym _ _ H2)
    (seq_sym _ _ (dcomp_seq _ _ _ _ (seq_trans _ _ _ H3 (dcomp_id_r s)) (seq_refl _))) (H xi s)).
Qed.

Let RT := at_reached T Tc HT.
Let RB := at_reached B Bc HB.

Let Hf0 : cper (TPi T (ty_ren S B)) E dvar (ceval f E dvar) (ceval (tm_dsubst D' F) E' dvar).
Proof. apply (proj2 (cper_r_dsubst _ _ _ _ _ _ _ _ _ G G' (creg_eval _ _ _ G) (dcomp_id_l D'))); exact Hf. Qed.

Let Hv0 : cper B E dvar (ceval v E dvar) (ceval (tm_dsubst D' V) E' dvar).
Proof. apply (proj2 (cper_r_dsubst _ _ _ _ _ _ _ _ _ G G' (creg_eval _ _ _ G) (dcomp_id_l D'))); exact Hv. Qed.

Lemma fiber_reached E1 E1' D1 : kreach E E' dvar E1 E1' D1 ->
  cteq l (hfiber T B f v) E1 D1 (ty_dsubst D' (hfiber Tc Bc F V)) E1' D1.
Proof.
  intros K; rewrite ty_dsubst_hfiber.
  destruct (kreach_reg _ _ _ _ _ _ G G' K) as (G1 & G1').
  assert (HFr : forall E2 E2' D2, kreach E E' dvar E2 E2' D2 ->
    cteq l (TPi T (ty_ren S B)) E2 D2 (TPi (ty_dsubst D' Tc) (ty_ren S (ty_dsubst D' Bc))) E2' D2).
  { intros E2 E2' D2 K2; destruct (kreach_reg _ _ _ _ _ _ G G' K2) as (G2 & G2').
    apply (cteq_fun_reached _ _ _ _ _ _ _ _ G2 G2'); intros E3 E3' D3 K3;
      [apply RT | apply RB]; exact (kreach_trans _ _ _ _ _ _ _ _ _ K2 K3). }
  apply (cteq_hfiber_reached _ _ _ _ _ _ _ _ _ _ _ _ G1 G1').
  - intros E2 E2' D2 K2; exact (RT _ _ _ (kreach_trans _ _ _ _ _ _ _ _ _ K K2)).
  - intros E2 E2' D2 K2; exact (RB _ _ _ (kreach_trans _ _ _ _ _ _ _ _ _ K K2)).
  - exact (kreach_cper_eval _ _ _ _ _ _ _ _ _ _ _ G G' HFr Hf0 K).
  - exact (kreach_cper_eval _ _ _ _ _ _ _ _ _ _ _ G G' RB Hv0 K).
Qed.

Theorem cteq_fiber_stages : cteq l (hfiber T B f v) E dvar (hfiber Tc Bc F V) E' D'.
Proof.
  pose proof (cteq_undsubst_r _ _ _ _ _ _ _ _ G G' (fiber_reached _ _ _ (kreach_refl _ _ _))) as C.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G G' G G' (ceenv_refl _) (seq_refl _) (ceenv_refl _) (dcomp_id_l _) C).
Qed.

Theorem cteq_contr_fiber_stages :
  cteq l (contractible (hfiber T B f v)) E dvar (contractible (hfiber Tc Bc F V)) E' D'.
Proof.
  pose proof (cteq_contractible _ _ _ _ _ _ G G' fiber_reached) as C.
  rewrite <- ty_dsubst_contractible in C.
  pose proof (cteq_undsubst_r _ _ _ _ _ _ _ _ G G' C) as C1.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G G' G G' (ceenv_refl _) (seq_refl _) (ceenv_refl _) (dcomp_id_l _) C1).
Qed.

End Stages.

(** * The instance's fiber, related to the closure's *)

Theorem gty_rel_fiber Gamma T B f v Tc Bc F V rho delta : cereg rho ->
  gty_rel Gamma (TPi T (ty_ren S B)) (TPi Tc (ty_ren S Bc)) rho delta ->
  gtie Gamma (TPi T (ty_ren S B)) f (ceval F rho delta) -> gtie Gamma B v (ceval V rho delta) ->
  gty_rel Gamma (hfiber T B f v) (hfiber Tc Bc F V) rho delta /\
  gty_rel Gamma (contractible (hfiber T B f v)) (contractible (hfiber Tc Bc F V)) rho delta.
Proof.
  intros Gr Rf Tf Tv.
  assert (Key : forall tau xi Delta, ren_ok xi (dctx tau Gamma) Delta -> wf_ctx [] Delta -> exists l,
    let T1 := ty_ren xi (ty_dsubst tau T) in let B1 := ty_ren xi (ty_dsubst tau B) in
    let f1 := tm_ren xi (tm_dsubst tau f) in let v1 := tm_ren xi (tm_dsubst tau v) in
    let E' := cenv_ren xi (cenv_shift tau rho) in
    cteq l (hfiber T1 B1 f1 v1) (cenv_id Delta) dvar (hfiber Tc Bc F V) E' (dcomp tau delta) /\
    cteq l (contractible (hfiber T1 B1 f1 v1)) (cenv_id Delta) dvar (contractible (hfiber Tc Bc F V)) E' (dcomp tau delta)).
  { intros tau xi Delta Hxi HD.
    destruct (Rf tau xi Delta Hxi HD) as (l & C); exists l; cbv zeta.
    pose proof (cereg_cenv_ctx Delta (fun k => k)) as GE.
    pose proof (cereg_ren xi _ (cereg_shift tau _ Gr)) as Gx.
    assert (EF : ty_ren xi (ty_dsubst tau (TPi T (ty_ren S B))) =
      TPi (ty_ren xi (ty_dsubst tau T)) (ty_ren S (ty_ren xi (ty_dsubst tau B)))).
    { cbn [ty_dsubst ty_ren]; rewrite ty_dsubst_ren, ty_ren_up_shift; reflexivity. }
    rewrite EF in C.
    pose proof (cteq_fun_at _ _ _ _ _ _ _ _ _ GE Gx C) as P.
    assert (Pf := Tf tau xi Delta Hxi HD); rewrite EF in Pf.
    assert (Pv := Tv tau xi Delta Hxi HD).
    assert (Ek : forall t, comp_eq (cren xi (comp_shift tau (ceval t rho delta))) (ceval t (cenv_ren xi (cenv_shift tau rho)) (dcomp tau delta))).
    { intros t; exact (comp_eq_trans _ _ _ (comp_eq_ren xi _ _ (comp_eq_shift_eval _ _ _ _ Gr)) (comp_eq_ren_eval _ _ _ _)). }
    assert (Pf' := cper_r_eq _ _ _ _ _ _ GE (creg_eval F _ _ Gx) (Ek F) Pf).
    assert (Pv' := cper_r_eq _ _ _ _ _ _ GE (creg_eval V _ _ Gx) (Ek V) Pv).
    assert (HT := fun xi0 s => proj1 (P xi0 s)); assert (HB := fun xi0 s => proj2 (P xi0 s)).
    split; [exact (cteq_fiber_stages _ _ _ _ _ _ _ _ _ _ _ _ GE Gx HT HB Pf' Pv') |
      exact (cteq_contr_fiber_stages _ _ _ _ _ _ _ _ _ _ _ _ GE Gx HT HB Pf' Pv')]. }
  split; intros tau xi Delta Hxi HD; destruct (Key tau xi Delta Hxi HD) as (l & C1 & C2); exists l.
  - rewrite ty_dsubst_hfiber, ty_ren_hfiber; exact C1.
  - rewrite ty_dsubst_contractible, ty_ren_contractible, ty_dsubst_hfiber, ty_ren_hfiber; exact C2.
Qed.

(** * Examples *)

(** The fiber of a function between the booleans. *)
Example gty_rel_fiber_bool Gamma f v F V rho delta : cereg rho ->
  gty_rel Gamma (TPi TBool (ty_ren S TBool)) (TPi TBool (ty_ren S TBool)) rho delta ->
  gtie Gamma (TPi TBool (ty_ren S TBool)) f (ceval F rho delta) -> gtie Gamma TBool v (ceval V rho delta) ->
  gty_rel Gamma (hfiber TBool TBool f v) (hfiber TBool TBool F V) rho delta.
Proof. intros G R Tf Tv; exact (proj1 (gty_rel_fiber _ _ _ _ _ _ _ _ _ _ _ G R Tf Tv)). Qed.
