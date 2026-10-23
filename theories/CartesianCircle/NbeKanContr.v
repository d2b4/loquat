(** Contractions in C3's completeness model, for the Kan equation of
    Glue types: a related contraction joins its centre to related
    elements by related paths; and [contr_extend] by related
    contractions of partial elements related where they are defined is
    related, and related to the partial element where it is defined.

    Source: Written here, following C2's NbeKanContr.v (CartesianGlue),
    unchanged; C2's file follows C2's OpenFiber.v
    ([ocomp_contr_path] and [ocomp_contr_extend]), for the definitions
    of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.7
    ([Contractible] and [contr_extend_partial], pp. 442–443), read in
    the completeness model of NbePer.v.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeKanFiber, CartesianCircle.ComGlueLaws,
    CartesianCircle.NbeSemPath, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export NbeKanFiber.
From Loquat.CartesianCircle Require Import ComGlueLaws NbeSemPath.
Import ListNotations.

(** * Contractions *)

(** The line of a contraction's paths, renamed past two variables. *)
Lemma cclo_sim_dshift_ren2 A E2 E D r :
  (forall m, env_sim (fun k => S (S k)) (cat E2 m) (cat E m)) ->
  cclo_sim (ty_dshift (ty_ren S (ty_ren S A))) E2 (dscons r D) A E D.
Proof.
  intros H m; exists (fun k => S (S k)), dshift; unfold ty_dshift.
  rewrite !ty_dsubst_ren, ty_ren_comp.
  split; [reflexivity | split; [intros i; reflexivity | apply H]].
Qed.

Lemma cper_dshift_ren2 A E2 E D r c c' : cereg E2 -> cereg E ->
  (forall m, env_sim (fun k => S (S k)) (cat E2 m) (cat E m)) -> creg c -> creg c' ->
  cper (ty_dshift (ty_ren S (ty_ren S A))) E2 (dscons r D) c c' <-> cper A E D c c'.
Proof.
  intros G2 G H R R'; exact (proj1 (cper_cteq_sim A) _ _ _ _ _ _ _ _ _ G2 G
    (cclo_sim_dshift_ren2 A E2 E D r H) R R' R R' (csim_refl _) (csim_refl _)).
Qed.

(** A related contraction joins its centre to related elements by
    related paths, as the paper's [Contractible(A)] (§2.7, p. 442)
    says. *)
Lemma cper_contr_path A E D C C' X X' : cereg E ->
  cper (contractible A) E D C C' -> cper A E D X X' ->
  (forall r, cper A E D (cpapp (capp (csnd C) X) r) (cpapp (capp (csnd C') X') r)) /\
  cper A E D (cpapp (capp (csnd C) X) d0) (cfst C) /\
  cper A E D (cpapp (capp (csnd C') X') d0) (cfst C) /\
  cper A E D (cpapp (capp (csnd C) X) d1) X /\
  cper A E D (cpapp (capp (csnd C') X') d1) X.
Proof.
  intros G Hc Hx; unfold contractible in Hc; destruct Hc as (RC & RC' & H1 & H2 & _).
  destruct (cper_reg _ _ _ _ _ Hx) as (RX & RX'); set (Y := cfst C) in *.
  assert (RY : creg Y) by (apply creg_fst, RC).
  assert (GY : cereg (ccons Y E)) by (apply cereg_ccons; [exact RY | exact G]).
  assert (Gi : cereg (cenv_ren (fun n => n) (ccons Y E))) by cregs.
  (* the contraction at [X], read at the identity renaming *)
  assert (Px1 : cper (ty_ren S A) (cenv_ren (fun n => n) (ccons Y E)) D X X').
  { apply (proj2 (cper_ty_ren A S _ _ _ _ Gi)).
    refine (cper_ext _ _ _ _ _ _ _ _ _ G _ _ (seq_refl _) (comp_eq_refl _) (comp_eq_refl _)
      RX RX' Hx); [cregs |].
    apply ceenv_sym; intros k; exact (ceenv_ren_id (ccons Y E) (S k)). }
  pose proof (cper_pi_app _ _ _ _ _ _ (fun n => n) _ _ GY H2 Px1) as Q.
  set (E3 := ccons X (ccons Y E)).
  assert (G3 : cereg E3) by (apply cereg_ccons; [exact RX | exact GY]).
  assert (RP : creg (capp (csnd C) X)) by (apply creg_app; [apply creg_snd, RC | exact RX]).
  assert (RP' : creg (capp (csnd C') X')) by (apply creg_app; [apply creg_snd, RC' | exact RX']).
  assert (Q3 : cper (TPath (ty_dshift (ty_ren S (ty_ren S A))) (var 1) (var 0)) E3 D
                 (capp (csnd C) X) (capp (csnd C') X')).
  { refine (cper_ext _ _ _ _ _ _ _ _ _ _ G3 _ (seq_refl _) _ _ RP RP' Q); [cregs | | |].
    - apply ceenv_ccons; [apply comp_eq_refl | apply ceenv_ren_id].
    - apply comp_eq_app; [exact (ceenv_ren_id (fun _ => csnd C) 0) | apply comp_eq_refl].
    - apply comp_eq_app; [exact (ceenv_ren_id (fun _ => csnd C') 0) | apply comp_eq_refl]. }
  clear Q; destruct Q3 as (_ & _ & L & L0 & L0' & L1 & L1').
  (* the path's line and endpoints, read at [A] *)
  assert (Hs : forall m, env_sim (fun k => S (S k)) (cat E3 m) (cat E m))
    by (intros m k; apply vsim_refl).
  assert (Rv : forall k, creg (ceval (var k) E3 D)) by (intros k; apply creg_eval, G3).
  rewrite (cper_dshift_ren2 _ _ _ _ _ _ _ G3 G Hs (creg_papp _ _ RP) (Rv 1)) in L0.
  rewrite (cper_dshift_ren2 _ _ _ _ _ _ _ G3 G Hs (creg_papp _ _ RP') (Rv 1)) in L0'.
  rewrite (cper_dshift_ren2 _ _ _ _ _ _ _ G3 G Hs (creg_papp _ _ RP) (Rv 0)) in L1.
  rewrite (cper_dshift_ren2 _ _ _ _ _ _ _ G3 G Hs (creg_papp _ _ RP') (Rv 0)) in L1'.
  split; [| split; [| split; [| split]]].
  4: exact (cper_r_ccof _ _ _ _ _ _ G RX (ccof_var 0 _ _ G3) L1).
  4: exact (cper_r_ccof _ _ _ _ _ _ G RX (ccof_var 0 _ _ G3) L1').
  2: exact (cper_r_ccof _ _ _ _ _ _ G RY (ccof_var 1 _ _ G3) L0).
  2: exact (cper_r_ccof _ _ _ _ _ _ G RY (ccof_var 1 _ _ G3) L0').
  intros r; specialize (L dvar r).
  assert (L2 : cper (ty_dshift (ty_ren S (ty_ren S A))) E3 (dscons r D)
                 (cpapp (capp (csnd C) X) r) (cpapp (capp (csnd C') X') r)).
  { refine (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G3) G3 (ceenv_shift_id _ G3) _
      (comp_eq_papp _ _ _ (comp_eq_shift_id _ RP)) (comp_eq_papp _ _ _ (comp_eq_shift_id _ RP'))
      (creg_papp _ _ RP) (creg_papp _ _ RP') L).
    intros [|n]; [reflexivity | apply (dcomp_id_l D n)]. }
  exact (proj1 (cper_dshift_ren2 _ _ _ _ _ _ _ G3 G Hs (creg_papp _ _ RP) (creg_papp _ _ RP')) L2).
Qed.

(** * The extension of a partial element *)

(** The tube of [contr_extend], at a direction [y], reads as the
    contraction's path at [y]. *)
Definition contr_tube (c x : tm) : tm := papp (app (tm_dshift (snd c)) (tm_dshift x)) (dvar 0).

Lemma contr_tube_moves c x E D y : cereg E ->
  let P := cpapp (capp (csnd (ceval c E D)) (ceval x E D)) y in
  let P1 := cpapp (capp (ceval (snd c) E D) (ceval x E D)) y in
  let D' := dcomp (dscons y D) dshift in
  let P2 := cpapp (capp (ceval (snd c) E D') (ceval x E D')) y in
  let P3 := cpapp (capp (ceval (tm_dshift (snd c)) E (dscons y D))
                (ceval (tm_dshift x) E (dscons y D))) y in
  ccof P P1 /\ comp_eq P1 P2 /\ csim P3 P2 /\ ccof P3 (ceval (contr_tube c x) E (dscons y D)) /\
  creg P1 /\ creg P2 /\ creg P3 /\ creg (ceval (contr_tube c x) E (dscons y D)).
Proof.
  intros G P P1 D' P2 P3.
  assert (Rv : forall t E1 D1, cereg E1 -> creg (ceval t E1 D1)) by (intros; apply creg_eval; assumption).
  assert (QD : seq D D') by (intros i; reflexivity).
  split; [| split; [| split; [| split]]].
  - apply ccof_papp;
      [apply creg_app; [apply creg_snd, Rv, G | apply Rv, G] | apply creg_app; apply Rv, G |].
    apply ccof_app; [apply creg_snd, Rv, G | apply Rv, G | apply Rv, G | apply Rv, G | |
      apply ccof_refl].
    apply ccof_sym, ccof_eval_snd, G.
  - apply comp_eq_papp, comp_eq_app; apply comp_eq_eval; first [apply ceenv_refl | exact QD].
  - apply csim_papp, csim_capp; intros m; apply eval_dsubst_sim.
  - refine (ccof_trans _ _ _ _ (ccof_sym _ _ (ccof_eval_papp _ _ _ _ G))).
    apply ccof_papp; [apply creg_app; apply Rv, G | apply Rv, G |].
    apply ccof_sym, ccof_eval_app, G.
  - repeat split; first [apply creg_papp, creg_app; apply Rv, G | apply Rv, G].
Qed.

Lemma cper_contr_tube_l Z E0 D0 c x E D y W : cereg E0 -> cereg E ->
  cper Z E0 D0 (cpapp (capp (csnd (ceval c E D)) (ceval x E D)) y) W ->
  cper Z E0 D0 (ceval (contr_tube c x) E (dscons y D)) W.
Proof.
  intros G0 G P; destruct (contr_tube_moves c x E D y G) as (H1 & H2 & H3 & H4 & R1 & R2 & R3 & R4).
  apply (cper_l_ccof _ _ _ _ _ _ G0 R4 H4), (cper_l_sim _ _ _ _ _ _ G0 R3 H3).
  apply (cper_l_eq _ _ _ _ _ _ G0 R2 H2); exact (cper_l_ccof _ _ _ _ _ _ G0 R1 H1 P).
Qed.

Lemma cper_contr_tube_r Z E0 D0 c x E D y W : cereg E0 -> cereg E ->
  cper Z E0 D0 W (cpapp (capp (csnd (ceval c E D)) (ceval x E D)) y) ->
  cper Z E0 D0 W (ceval (contr_tube c x) E (dscons y D)).
Proof.
  intros G0 G P; destruct (contr_tube_moves c x E D y G) as (H1 & H2 & H3 & H4 & R1 & R2 & R3 & R4).
  apply (cper_r_ccof _ _ _ _ _ _ G0 R4 H4), (cper_r_sim _ _ _ _ _ _ G0 R3 H3).
  apply (cper_r_eq _ _ _ _ _ _ G0 R2 H2); exact (cper_r_ccof _ _ _ _ _ _ G0 R1 H1 P).
Qed.

(** A relation of evaluated terms at the identity shift holds at the
    environments and stage themselves. *)
Lemma cper_eval_dvar X t t' rho rho' delta : cereg rho -> cereg rho' ->
  cper X (cenv_shift dvar rho) (dcomp dvar delta)
    (ceval t (cenv_shift dvar rho) (dcomp dvar delta))
    (ceval t' (cenv_shift dvar rho') (dcomp dvar delta)) ->
  cper X rho delta (ceval t rho delta) (ceval t' rho' delta).
Proof.
  intros G G' P.
  refine (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_id _ G) (dcomp_id_l delta)
    _ _ (creg_eval _ _ _ G) (creg_eval _ _ _ G') P);
    apply comp_eq_eval; first [apply ceenv_shift_id; assumption | apply dcomp_id_l].
Qed.

Section Extend.

Variables (A A' : ty) (c c' x x' : tm) (b b' : cof) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (K : ckan_at (ty_dshift A) (ty_dshift A') rho rho' delta)
  (HL : forall sigma, cteq A (cenv_shift sigma rho) (dcomp sigma delta)
     A' (cenv_shift sigma rho') (dcomp sigma delta))
  (Hc : forall sigma, cper (contractible A) (cenv_shift sigma rho) (dcomp sigma delta)
     (ceval c (cenv_shift sigma rho) (dcomp sigma delta))
     (ceval c' (cenv_shift sigma rho') (dcomp sigma delta)))
  (Eb : forall sigma, Semantics.sat (dcomp sigma delta) b <-> Semantics.sat (dcomp sigma delta) b')
  (Hx : forall sigma, Semantics.sat (dcomp sigma delta) b ->
     cper A (cenv_shift sigma rho) (dcomp sigma delta)
       (ceval x (cenv_shift sigma rho) (dcomp sigma delta))
       (ceval x' (cenv_shift sigma rho') (dcomp sigma delta))).

(** [contr_extend] is a [com] in the constant line of [A], whose tube,
    where [b] holds, is the contraction's path to [x], and whose base
    is the contraction's centre: the two sides are related, and where
    [b] holds the left one is related to [x']. *)
Theorem cper_contr_extend :
  cper A rho delta (ceval (contr_extend A c b x) rho delta)
    (ceval (contr_extend A' c' b' x') rho' delta) /\
  (Semantics.sat delta b ->
   cper A rho delta (ceval (contr_extend A c b x) rho delta) (ceval x' rho' delta)).
Proof.
  pose proof (cper_eval_dvar _ _ _ _ _ _ G G' (Hc dvar)) as Hc0.
  pose proof (cteq_ext _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G (cereg_shift _ _ G') G'
    (ceenv_shift_id _ G) (dcomp_id_l _) (ceenv_shift_id _ G') (dcomp_id_l _) (HL dvar)) as HL0.
  assert (GS : forall sigma, cereg (cenv_shift sigma rho)) by (intros; apply cereg_shift, G).
  (* the premises of [com] in the constant line *)
  assert (HA : forall sigma y,
    cteq (ty_dshift A) (cenv_shift sigma rho) (dscons y (dcomp sigma delta))
      (ty_dshift A') (cenv_shift sigma rho') (dscons y (dcomp sigma delta))).
  { intros sigma y; refine (proj2 (proj2 (cper_cteq_sim A) _ _ _ _ _ _ _ _ _ _ _ (GS sigma)
      (GS sigma) (cereg_shift _ _ G') (cereg_shift _ _ G') (cclo_sim_dshift _ _ _ y)
      (cclo_sim_dshift _ _ _ y)) (HL sigma)). }
  assert (Hb : cper (ty_dshift A) rho (dscons (dsubst delta d0) delta)
                 (ceval (fst c) rho delta) (ceval (fst c') rho' delta)).
  { apply (cper_dshift _ _ _ _ _ _ G); destruct Hc0 as (_ & _ & H1 & _).
    refine (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_eval_fst _ _ _ G)) _).
    exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G') (ccof_sym _ _ (ccof_eval_fst _ _ _ G'))
      H1). }
  assert (Ht : forall sigma y, Semantics.sat (dcomp sigma delta) b ->
    cper (ty_dshift A) (cenv_shift sigma rho) (dscons y (dcomp sigma delta))
      (ctube (contr_tube c x) rho delta sigma y) (ctube (contr_tube c' x') rho' delta sigma y)).
  { intros sigma y Hs; unfold ctube; apply (cper_dshift _ _ _ _ _ _ (GS sigma)).
    apply cper_contr_tube_l; [exact (GS sigma) | exact (GS sigma) |].
    apply cper_contr_tube_r; [exact (GS sigma) | apply cereg_shift, G' |].
    exact (proj1 (cper_contr_path _ _ _ _ _ _ _ (GS sigma) (Hc sigma) (Hx sigma Hs)) y). }
  assert (Htb : forall sigma, Semantics.sat (dcomp sigma delta) b ->
    cper (ty_dshift A) (cenv_shift sigma rho)
      (dscons (dsubst (dcomp sigma delta) d0) (dcomp sigma delta))
      (ctube (contr_tube c x) rho delta sigma (dsubst (dcomp sigma delta) d0))
      (comp_shift sigma (ceval (fst c) rho delta))).
  { intros sigma Hs; unfold ctube; cbn [dsubst]; apply (cper_dshift _ _ _ _ _ _ (GS sigma)).
    apply cper_contr_tube_l; [exact (GS sigma) | exact (GS sigma) |].
    refine (cper_r_eq _ _ _ _ _ _ (GS sigma) (creg_shift _ _ (creg_eval _ _ _ G))
      (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G)) _).
    refine (cper_r_ccof _ _ _ _ _ _ (GS sigma) (creg_eval _ _ _ (GS sigma))
      (ccof_sym _ _ (ccof_eval_fst _ _ _ (GS sigma))) _).
    exact (proj1 (proj2 (cper_contr_path _ _ _ _ _ _ _ (GS sigma) (Hc sigma) (Hx sigma Hs)))). }
  change (contr_extend A c b x) with (com (ty_dshift A) d0 d1 b (contr_tube c x) (fst c)).
  change (contr_extend A' c' b' x') with (com (ty_dshift A') d0 d1 b' (contr_tube c' x') (fst c')).
  destruct (K d0 d0 d1 d1 b b' (contr_tube c x) (contr_tube c' x') (fst c) (fst c') eq_refl eq_refl
    Eb HA Hb Ht Htb) as (P & Q & _).
  cbn [dsubst] in P, Q; split; [exact (proj1 (cper_dshift _ _ _ _ _ _ G) P) |].
  (* where [b] holds: the tube at [1], the contraction's path's end, is [x] *)
  intros Hs; specialize (Q Hs); apply (proj1 (cper_dshift A rho delta d1 _ _ G)) in Q.
  assert (Hs0 : Semantics.sat (dcomp dvar delta) b)
    by (apply (proj2 (Semantics.sat_ext _ _ _ (dcomp_id_l delta))), Hs).
  pose proof (cper_eval_dvar _ _ _ _ _ _ G G' (Hx dvar Hs0)) as Hx0.
  pose proof (proj2 (proj2 (proj2 (proj2 (cper_contr_path _ _ _ _ _ _ _ G Hc0 Hx0))))) as L1.
  pose proof (cper_contr_tube_l _ _ _ _ _ _ _ d1 _ G G' L1) as L2.
  exact (cper_trans _ _ _ _ _ _ _ _ _ HL0 (cper_trans _ _ _ _ _ _ _ _ _ HL0 Q L2) Hx0).
Qed.

End Extend.
