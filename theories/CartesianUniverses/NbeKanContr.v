(** Contractions in C4's completeness model (C4's Norm, part
    (n3d8g5b2), docs/plans/c4-norm.md), for the Kan equation of Glue
    types: a related contraction joins its centre to related elements
    by related paths; and [contr_extend] by related contractions of
    partial elements related where they are defined is related, and
    related to the partial element where it is defined.

    Source: Written here, following C3's NbeKanContr.v
    (CartesianCircle), with C4's relations: the contraction's centre
    and paths are read by NbeSemSigmaRel.v's [cper_sigma_iff] and
    NbeSemPath.v's [cper_path_iff] from the derivation that relates
    them, the renamed types by [cper_dshift] and [cper_ty_ren] where
    C3 reads them by similar closures, and the lines of [contr_extend]
    are equal at the level at which [ckan_at] composes. C3's file
    follows C2's NbeKanContr.v (CartesianGlue) and C2's OpenFiber.v
    ([ocomp_contr_path] and [ocomp_contr_extend]), for the definitions
    of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.7
    ([Contractible] and [contr_extend_partial], pp. 442–443).

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeKanWglue.
From Loquat.CartesianUniverses Require Import NbeSemSigmaRel NbeSemPath NbeSemPi NbeSemDsubst
  NbeSemS1indNe NbeShiftLaws NbeNeApp NbeBeta NbeSimClo ComGlue Equivalences.
Import ListNotations.

(** * Contractions *)

(** A related contraction's centres are related. *)
Lemma cper_contr_fst A E D C C' : cereg E ->
  cper (contractible A) E D C C' -> cper A E D (cfst C) (cfst C').
Proof.
  intros G Hc; pose proof Hc as (l & R & DS & _); unfold contractible in *.
  apply (cper_sigma_iff _ _ _ _ _ _ _ _ G DS) in Hc as (_ & _ & H1 & _); exact H1.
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
  intros G Hc Hx; pose proof Hc as (l & R & DS & _); unfold contractible in *.
  apply (cper_sigma_iff _ _ _ _ _ _ _ _ G DS) in Hc as (RC & RC' & _ & H2 & _).
  destruct (cper_reg _ _ _ _ _ Hx) as (RX & RX'); set (Y := cfst C) in *.
  assert (RY : creg Y) by (apply creg_fst, RC).
  assert (GY : cereg (ccons Y E)) by (apply cereg_ccons; [exact RY | exact G]).
  (* the contraction at [X] *)
  assert (Px : cper (ty_ren S A) (ccons Y E) D X X')
    by (apply (proj2 (cper_ty_ren A S _ _ _ _ GY)); exact Hx).
  pose proof (cper_pi_app _ _ _ _ _ _ _ _ GY H2 Px) as Q.
  set (E3 := ccons X (ccons Y E)) in Q.
  assert (G3 : cereg E3) by (apply cereg_ccons; [exact RX | exact GY]).
  pose proof Q as (l2 & R2 & DP & _).
  apply (cper_path_iff _ _ _ _ _ _ _ _ _ G3 DP) in Q as (RP & RP' & L & L0 & L0' & L1 & L1').
  (* the path's line and endpoints, read at [A] *)
  assert (Sp : forall c c' r, cper (ty_dshift (ty_ren S (ty_ren S A))) E3 (dscons r D) c c' ->
                 cper A E D c c').
  { intros c c' r P; apply (proj1 (cper_dshift _ _ D r c c' G3)) in P.
    apply (proj1 (cper_ty_ren _ S _ _ _ _ G3)) in P.
    exact (proj1 (cper_ty_ren A S _ _ _ _ GY) P). }
  split; [| split; [| split; [| split]]].
  - intros r; specialize (L dvar r).
    assert (Q : seq (dscons r (dcomp dvar D)) (dscons r D))
      by (intros [|n]; [reflexivity | apply (dcomp_id_l D n)]).
    apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G3) G3 (ceenv_shift_dvar _ G3) Q) in L.
    apply (cper_ext _ _ _ _ _ _ _ G3 (comp_eq_papp _ _ _ (comp_eq_shift_dvar _ RP))
             (comp_eq_papp _ _ _ (comp_eq_shift_dvar _ RP')) (creg_papp _ _ RP) (creg_papp _ _ RP')) in L.
    exact (Sp _ _ _ L).
  - exact (cper_r_ccof _ _ _ _ _ _ G RY (ccof_var 1 _ _ G3) (Sp _ _ _ L0)).
  - exact (cper_r_ccof _ _ _ _ _ _ G RY (ccof_var 1 _ _ G3) (Sp _ _ _ L0')).
  - exact (cper_r_ccof _ _ _ _ _ _ G RX (ccof_var 0 _ _ G3) (Sp _ _ _ L1)).
  - exact (cper_r_ccof _ _ _ _ _ _ G RX (ccof_var 0 _ _ G3) (Sp _ _ _ L1')).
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
  apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_dvar _ G) (dcomp_id_l delta)) in P.
  refine (cper_ext _ _ _ _ _ _ _ G _ _ (creg_eval _ _ _ G) (creg_eval _ _ _ G') P);
    apply comp_eq_eval; first [apply ceenv_shift_dvar; assumption | apply dcomp_id_l].
Qed.

(** Lines shifted past a fresh dimension are equal where the lines
    are. *)
Lemma cteq_dshift l A A' rho rho' delta y : cereg rho -> cereg rho' ->
  cteq l A rho delta A' rho' delta ->
  cteq l (ty_dshift A) rho (dscons y delta) (ty_dshift A') rho' (dscons y delta).
Proof.
  intros G G' H; unfold ty_dshift; apply (proj2 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ G G')).
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G G' G G' (ceenv_refl _)
    (seq_sym _ _ (dshift_seq _ _)) (ceenv_refl _) (seq_sym _ _ (dshift_seq _ _)) H).
Qed.

(** What the extension's readers ask of it: it is related to the other, and, where [b] holds, to the
    other tube at [1]. *)
Definition ce_rel (A A' : ty) (b b' : cof) (c c' x x' : tm) (E E' : cenv) (D : stage) : Prop :=
  cper (ty_dshift A) E (dscons d1 D) (ceval (contr_extend A c b x) E D) (ceval (contr_extend A' c' b' x') E' D) /\
  (Semantics.sat D b -> cper (ty_dshift A) E (dscons d1 D) (ceval (contr_extend A c b x) E D)
     (ceval (contr_tube c' x') E' (dscons d1 D))).

Section Extend.

Variables (l : nat) (A A' : ty) (c c' x x' : tm) (b b' : cof) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (HL : forall sigma, cteq l A (cenv_shift sigma rho) (dcomp sigma delta)
     A' (cenv_shift sigma rho') (dcomp sigma delta))
  (Hc : forall sigma, cper (contractible A) (cenv_shift sigma rho) (dcomp sigma delta)
     (ceval c (cenv_shift sigma rho) (dcomp sigma delta))
     (ceval c' (cenv_shift sigma rho') (dcomp sigma delta)))
  (Eb : forall sigma, Semantics.sat (dcomp sigma delta) b <-> Semantics.sat (dcomp sigma delta) b')
  (Hx : forall sigma, Semantics.sat (dcomp sigma delta) b ->
     cper A (cenv_shift sigma rho) (dcomp sigma delta)
       (ceval x (cenv_shift sigma rho) (dcomp sigma delta))
       (ceval x' (cenv_shift sigma rho') (dcomp sigma delta))).

(** The premises of the [com] of [contr_extend]: its line constant at [A], its tube, where [b] holds,
    the contraction's path to [x], and its base the contraction's centre. *)
Theorem ckan_prem_contr : ckan_prem l (ty_dshift A) (ty_dshift A') rho rho' delta d0 d0 d1 d1 b b'
  (contr_tube c x) (contr_tube c' x') (fst c) (fst c').
Proof.
  pose proof (cper_eval_dvar _ _ _ _ _ _ G G' (Hc dvar)) as Hc0.
  assert (GS : forall sigma, cereg (cenv_shift sigma rho)) by (intros; apply cereg_shift, G).
  (* the premises of [com] in the constant line *)
  assert (HA : forall sigma y,
    cteq l (ty_dshift A) (cenv_shift sigma rho) (dscons y (dcomp sigma delta))
      (ty_dshift A') (cenv_shift sigma rho') (dscons y (dcomp sigma delta)))
    by (intros sigma y; exact (cteq_dshift _ _ _ _ _ _ _ (GS sigma) (cereg_shift _ _ G') (HL sigma))).
  assert (Hb : cper (ty_dshift A) rho (dscons (dsubst delta d0) delta)
                 (ceval (fst c) rho delta) (ceval (fst c') rho' delta)).
  { apply (cper_dshift _ _ _ _ _ _ G); pose proof (cper_contr_fst _ _ _ _ _ G Hc0) as H1.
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
      (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G)) _).
    refine (cper_r_ccof _ _ _ _ _ _ (GS sigma) (creg_eval _ _ _ (GS sigma))
      (ccof_sym _ _ (ccof_eval_fst _ _ _ (GS sigma))) _).
    exact (proj1 (proj2 (cper_contr_path _ _ _ _ _ _ _ (GS sigma) (Hc sigma) (Hx sigma Hs)))). }
  exact (conj eq_refl (conj eq_refl (conj Eb (conj HA (conj Hb (conj Ht Htb)))))).
Qed.

(** The relations, from the model's Kan predicate at the constant line. *)
Lemma ce_rel_of_kan : ckan_at l (ty_dshift A) (ty_dshift A') rho rho' delta ->
  ce_rel A A' b b' c c' x x' rho rho' delta.
Proof.
  intros K; destruct ckan_prem_contr as (_ & _ & _ & HA & Hb & Ht & Htb).
  destruct (K d0 d0 d1 d1 b b' (contr_tube c x) (contr_tube c' x') (fst c) (fst c') eq_refl eq_refl
    Eb HA Hb Ht Htb) as (P & Q & _).
  exact (conj P Q).
Qed.

(** [contr_extend] is a [com] in the constant line of [A], whose tube,
    where [b] holds, is the contraction's path to [x], and whose base
    is the contraction's centre: the two sides are related, and where
    [b] holds the left one is related to [x']. *)
Theorem cper_contr_extend : ce_rel A A' b b' c c' x x' rho rho' delta ->
  cper A rho delta (ceval (contr_extend A c b x) rho delta)
    (ceval (contr_extend A' c' b' x') rho' delta) /\
  (Semantics.sat delta b ->
   cper A rho delta (ceval (contr_extend A c b x) rho delta) (ceval x' rho' delta)).
Proof.
  intros (P & Q); pose proof (cper_eval_dvar _ _ _ _ _ _ G G' (Hc dvar)) as Hc0.
  split; [exact (proj1 (cper_dshift _ _ _ _ _ _ G) P) |].
  (* where [b] holds: the tube at [1], the contraction's path's end, is [x] *)
  intros Hs; specialize (Q Hs); apply (proj1 (cper_dshift A rho delta d1 _ _ G)) in Q.
  assert (Hs0 : Semantics.sat (dcomp dvar delta) b)
    by (apply (proj2 (Semantics.sat_ext _ _ _ (dcomp_id_l delta))), Hs).
  pose proof (cper_eval_dvar _ _ _ _ _ _ G G' (Hx dvar Hs0)) as Hx0.
  pose proof (proj2 (proj2 (proj2 (proj2 (cper_contr_path _ _ _ _ _ _ _ G Hc0 Hx0))))) as L1.
  pose proof (cper_contr_tube_l _ _ _ _ _ _ _ d1 _ G G' L1) as L2.
  exact (cper_trans _ _ _ _ _ _ G (cper_trans _ _ _ _ _ _ G Q L2) Hx0).
Qed.

End Extend.
