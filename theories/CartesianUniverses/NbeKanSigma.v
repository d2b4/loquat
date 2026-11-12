(** The Kan predicate of C4's completeness model (NbeKan.v) at a Σ
    type (C4's Norm, part (n3d8g3a), docs/plans/c4-norm.md): [com] at
    [Σ A B] is [com_sigma], a pair of a composition in the line [A] of
    the first components and a composition in the line [B[F/x]] of the
    second, where [F] is the filler of the first (NbeKanFill.v). The
    predicate at Σ follows from it at [A], at the filler's line and at
    [B[u/x]] for terms [u] related at [A] along the line, together with
    the family's instance at such a term: [B[u/x]] under [ρ] is [B]
    under [u] consed to [ρ]. That instance is the substitution lemma of
    evaluation, a section hypothesis here, which [ckan_at_sigma] takes
    from the type's equality with itself (NbeKanInst.v).

    Source: Written here, following C3's NbeKanSigma.v
    (CartesianCircle), unchanged but for its imports and C4's relations.
    Departures: the predicate has a level (NbeKan.v); the relation is
    proved of the pair that the composition evaluates to and moved to
    the composition by cofinality ([sigma_kan]); and C4's relation at Σ
    asks the second projections of each side, renamed and shifted,
    related at the family's instance at any computation related to their
    first projection ([csig_snd], NbeKanSigmaLaws.v), which C3's does
    not. For the pairs this is [sigma_snd_ren]: the second component's
    composition is related at the line's instance at the filler, which
    renamings and shifts preserve (NbeSubst.v's [cper_kripke]), and the
    instance is moved to the family by the family's instance under
    renamings, a further section hypothesis ([HFr]) that [ckan_at_sigma]
    takes from NbeKanInst.v, since equal closures need not stay equal
    under renamings (decisions.md, 2026-10-31, on the law under
    renamings). The right side is a Σ type (the decision of 2026-11-01
    on the Kan predicate's level and right sides). C3's file follows
    C2's and C1c's NbeKanSigma.v, and through them C1c's OpenKanSigma.v,
    whose case of Σ types ([kan_comp_sigma]) it reads in the
    completeness model, after Huber, Canonicity for Cubical Type Theory,
    arXiv 1607.04156v2, Theorem 4.19, case Si-C (pp. 25–26). The
    predicate (NbeKan.v) relates two compositions at the target, and a
    composition to its tube's end where its cofibration holds: the
    theorem's (2) and (3), and the first conclusion of its (1), read in
    the completeness model, from any [r] to any [r'] where the theorem's
    go from [i0] to [i1]. It also relates a composition along a trivial
    direction to its base, which the theorem does not state, and it does
    not state the second conclusion of (1), the composition forced equal
    to its reduct.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Semantics.
From Loquat.CartesianUniverses Require Export NbeKanSigmaLaws.
From Loquat.CartesianUniverses Require Import KanEquations NbeNeApp NbeCperStat NbeSemDsubst NbeKanInst.
Import ListNotations.

(** * The case at Σ *)

Section Sigma.

Variables (l : nat) (A B A' B' : ty) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm)
  (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (Er : dsubst delta r = dsubst delta r1) (Er' : dsubst delta r' = dsubst delta r1')
  (Ea : forall sigma, Semantics.sat (dcomp sigma delta) a <-> Semantics.sat (dcomp sigma delta) a')
  (HL : forall sigma x, cteq l (TSigma A B) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     (TSigma A' B') (cenv_shift sigma rho') (dscons x (dcomp sigma delta)))
  (Hb : cper (TSigma A B) rho (dscons (dsubst delta r) delta) (ceval b rho delta) (ceval b' rho' delta))
  (Ht : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     cper (TSigma A B) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x))
  (Htb : forall sigma, Semantics.sat (dcomp sigma delta) a ->
     cper (TSigma A B) (cenv_shift sigma rho)
       (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
       (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))).

(** The predicate at the line of the first components, and at the line
    of the second components over terms related along the line; and the
    family's instance at a term related to itself, on each side, and on
    the left under renamings too. *)
Hypotheses (K1 : ckan_at l A A' rho rho' delta)
  (K2 : forall u u', (forall sigma x,
       cper A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
         (ceval u (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))
         (ceval u' (cenv_shift sigma rho') (dscons x (dcomp sigma delta)))) ->
     ckan_at l (ty_subst1 u B) (ty_subst1 u' B') rho rho' delta)
  (HF : forall u sigma x,
     let E := cenv_shift sigma rho in let D := dscons x (dcomp sigma delta) in
     cper A E D (ceval u E D) (ceval u E D) ->
     cteq l (ty_subst1 u B) E D B (ccons (ceval u E D) E) D)
  (HF' : forall u sigma x,
     let E := cenv_shift sigma rho' in let D := dscons x (dcomp sigma delta) in
     cper A' E D (ceval u E D) (ceval u E D) ->
     cteq l (ty_subst1 u B') E D B' (ccons (ceval u E D) E) D)
  (HFr : forall u xi sigma x,
     let E := cenv_ren xi (cenv_shift sigma rho) in let D := dcomp sigma (dscons x delta) in
     cper A E D (ceval u E D) (ceval u E D) ->
     cteq l (ty_subst1 u B) E D B (ccons (ceval u E D) E) D).

Local Notation F := (fill A r a (fst t) (fst b)).
Local Notation F' := (fill A' r1 a' (fst t') (fst b')).

(** ** The premises of the first components *)

Lemma sigma_line_fst sigma x : cteq l A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
  A' (cenv_shift sigma rho') (dscons x (dcomp sigma delta)).
Proof. exact (proj1 (cteq_sigma_parts _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') (HL sigma x))). Qed.

Lemma sigma_base_fst : cper A rho (dscons (dsubst delta r) delta) (ceval (fst b) rho delta) (ceval (fst b') rho' delta).
Proof.
  exact (cper_sigma_fst _ _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G')
    (ccof_sym _ _ (ccof_eval_fst _ _ _ G)) (ccof_sym _ _ (ccof_eval_fst _ _ _ G')) Hb).
Qed.

Lemma sigma_tube_fst sigma x : Semantics.sat (dcomp sigma delta) a ->
  cper A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (ctube (fst t) rho delta sigma x) (ctube (fst t') rho' delta sigma x).
Proof.
  intros Ha; assert (G1 : cereg (cenv_shift sigma rho)) by cregs.
  assert (G1' : cereg (cenv_shift sigma rho')) by cregs.
  exact (cper_sigma_fst _ _ _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) (creg_eval _ _ _ G1')
    (ccof_sym _ _ (ccof_eval_fst _ _ _ G1)) (ccof_sym _ _ (ccof_eval_fst _ _ _ G1')) (Ht sigma x Ha)).
Qed.

Lemma sigma_adj_fst sigma : Semantics.sat (dcomp sigma delta) a ->
  cper A (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
    (ctube (fst t) rho delta sigma (dsubst (dcomp sigma delta) r))
    (comp_shift sigma (ceval (fst b) rho delta)).
Proof.
  intros Ha; assert (G1 : cereg (cenv_shift sigma rho)) by cregs.
  exact (cper_sigma_fst _ _ _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) (creg_shift _ _ (creg_eval _ _ _ G))
    (ccof_sym _ _ (ccof_eval_fst _ _ _ G1))
    (ccof_shift sigma _ _ (ccof_sym _ _ (ccof_eval_fst _ _ _ G))) (Htb sigma Ha)).
Qed.

(** The filler of the first components at each point, as NbeKanFill.v's
    [fill_kan] concludes from the predicate at the filler's line. *)
Hypothesis FK : fill_rel A A' r r1 a a' (fst t) (fst t') (fst b) (fst b') rho rho' delta.

(** ** The line of the second components *)

Lemma sigma_fill_refl sigma x :
  let E := cenv_shift sigma rho in let D := dscons x (dcomp sigma delta) in
  cper A E D (ceval F E D) (ceval F E D).
Proof. exact (cper_refl _ _ _ _ _ (cereg_shift _ _ G) (proj1 (FK sigma x))). Qed.

Lemma sigma_fill_refl_r sigma x :
  let E := cenv_shift sigma rho' in let D := dscons x (dcomp sigma delta) in
  cper A' E D (ceval F' E D) (ceval F' E D).
Proof.
  exact (proj1 (cper_teq _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') (sigma_line_fst sigma x))
    (cper_refl_r _ _ _ _ _ (cereg_shift _ _ G) (proj1 (FK sigma x)))).
Qed.

Lemma sigma_line_snd sigma x : cteq l (ty_subst1 F B) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
  (ty_subst1 F' B') (cenv_shift sigma rho') (dscons x (dcomp sigma delta)).
Proof.
  assert (G1 : cereg (cenv_shift sigma rho)) by cregs.
  assert (G1' : cereg (cenv_shift sigma rho')) by cregs.
  assert (G2 : cereg (ccons (ceval F (cenv_shift sigma rho) (dscons x (dcomp sigma delta))) (cenv_shift sigma rho)))
    by (apply cereg_ccons; [apply creg_eval |]; exact G1).
  assert (G2' : cereg (ccons (ceval F' (cenv_shift sigma rho') (dscons x (dcomp sigma delta))) (cenv_shift sigma rho')))
    by (apply cereg_ccons; [apply creg_eval |]; exact G1').
  refine (cteq_trans _ _ _ _ _ _ _ _ _ _ G1 G2 G1' (HF F sigma x (sigma_fill_refl sigma x)) _).
  refine (cteq_trans _ _ _ _ _ _ _ _ _ _ G2 G2' G1' _
    (cteq_sym _ _ _ _ _ _ _ G1' G2' (HF' F' sigma x (sigma_fill_refl_r sigma x)))).
  exact (proj2 (cteq_sigma_parts _ _ _ _ _ _ _ _ _ G1 G1' (HL sigma x)) _ _ (proj1 (FK sigma x))).
Qed.

(** A relation in the family at a first component related to the
    filler is one in the line of the second components. *)
Lemma sigma_to_line sigma x e X Y :
  let E := cenv_shift sigma rho in let D := dscons x (dcomp sigma delta) in
  cper A E D e (ceval F E D) -> cper B (ccons e E) D X Y -> cper (ty_subst1 F B) E D X Y.
Proof.
  intros E D He P.
  assert (G1 : cereg E) by (unfold E; cregs).
  destruct (cper_reg _ _ _ _ _ He) as (Re & _).
  assert (Ge : cereg (ccons e E)) by (apply cereg_ccons; assumption).
  assert (GF : cereg (ccons (ceval F E D) E)) by (apply cereg_ccons; [apply creg_eval |]; exact G1).
  pose proof (cteq_refl _ _ _ _ _ _ _ G1 (cereg_shift _ _ G') (HL sigma x)) as S.
  apply (proj2 (cper_teq _ _ _ _ _ _ _ _ _ G1 GF (HF F sigma x (sigma_fill_refl sigma x)))).
  exact (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Ge GF
    (proj2 (cteq_sigma_parts _ _ _ _ _ _ _ _ _ G1 G1 S) _ _ He)) P).
Qed.

Lemma sigma_base_snd : cper (ty_subst1 F B) rho (dscons (dsubst delta r) delta)
  (ceval (snd b) rho delta) (ceval (snd b') rho' delta).
Proof.
  set (x0 := dsubst delta r).
  apply (proj2 (cper_at_id _ _ _ _ _ _ G)).
  assert (G1 : cereg (cenv_shift dvar rho)) by cregs.
  assert (Rf : creg (ceval (fst b) rho delta)) by apply creg_eval, G.
  apply (sigma_to_line dvar x0 (ceval (fst b) rho delta)).
  - assert (Ex : dsubst (dcomp dvar delta) r = x0) by (rewrite dsubst_dcomp, dsubst_id; reflexivity).
    pose proof (proj2 (proj2 (FK dvar x0)) Ex) as F3; cbv zeta in F3.
    apply (cper_r_eq _ _ _ _ _ _ G1 (creg_eval _ _ _ G') (comp_eq_shift_dvar _ (creg_eval _ _ _ G'))) in F3.
    pose proof (proj1 (cper_at_id _ _ _ _ _ _ G) sigma_base_fst) as P.
    exact (cper_trans _ _ _ _ _ _ G1 P (cper_sym _ _ _ _ _ G1 F3)).
  - apply (proj1 (cper_at_id_cons _ _ _ _ _ _ _ G Rf)).
    exact (cper_sigma_snd _ _ _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G') Rf
      (ccof_sym _ _ (ccof_eval_fst _ _ _ G)) (ccof_sym _ _ (ccof_eval_snd _ _ _ G))
      (ccof_sym _ _ (ccof_eval_snd _ _ _ G')) Hb).
Qed.

Lemma sigma_tube_snd sigma x : Semantics.sat (dcomp sigma delta) a ->
  cper (ty_subst1 F B) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (ctube (snd t) rho delta sigma x) (ctube (snd t') rho' delta sigma x).
Proof.
  intros Ha; assert (G1 : cereg (cenv_shift sigma rho)) by cregs.
  assert (G1' : cereg (cenv_shift sigma rho')) by cregs.
  apply (sigma_to_line sigma x (ctube (fst t) rho delta sigma x)).
  - pose proof (proj1 (proj2 (FK sigma x)) Ha) as F2; cbv zeta in F2.
    exact (cper_trans _ _ _ _ _ _ G1 (sigma_tube_fst sigma x Ha) (cper_sym _ _ _ _ _ G1 F2)).
  - exact (cper_sigma_snd _ _ _ _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) (creg_eval _ _ _ G1')
      (creg_eval _ _ _ G1) (ccof_sym _ _ (ccof_eval_fst _ _ _ G1)) (ccof_sym _ _ (ccof_eval_snd _ _ _ G1))
      (ccof_sym _ _ (ccof_eval_snd _ _ _ G1')) (Ht sigma x Ha)).
Qed.

Lemma sigma_adj_snd sigma : Semantics.sat (dcomp sigma delta) a ->
  cper (ty_subst1 F B) (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
    (ctube (snd t) rho delta sigma (dsubst (dcomp sigma delta) r))
    (comp_shift sigma (ceval (snd b) rho delta)).
Proof.
  intros Ha; set (q := dsubst (dcomp sigma delta) r).
  assert (G1 : cereg (cenv_shift sigma rho)) by cregs.
  apply (sigma_to_line sigma q (ctube (fst t) rho delta sigma q)).
  - pose proof (proj1 (proj2 (FK sigma q)) Ha) as F2; cbv zeta in F2.
    exact (cper_trans _ _ _ _ _ _ G1 (sigma_tube_fst sigma q Ha) (cper_sym _ _ _ _ _ G1 F2)).
  - pose proof (Htb sigma Ha) as P; fold q in P.
    apply (cper_r_eq _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) (comp_eq_shift_eval _ _ _ _ G)) in P.
    apply (cper_r_eq _ _ _ _ _ _ (cereg_ccons _ _ (creg_eval _ _ _ G1) G1)
      (creg_shift _ _ (creg_eval _ _ _ G)) (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G))).
    exact (cper_sigma_snd _ _ _ _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) (creg_eval _ _ _ G1)
      (creg_eval _ _ _ G1) (ccof_sym _ _ (ccof_eval_fst _ _ _ G1)) (ccof_sym _ _ (ccof_eval_snd _ _ _ G1))
      (ccof_sym _ _ (ccof_eval_snd _ _ _ G1)) P).
Qed.

(** ** The compositions of the components *)

Let K1t := com A r r' a (fst t) (fst b).
Let K2t := com (ty_subst1 F B) r r' a (snd t) (snd b).
Let K1t' := com A' r1 r1' a' (fst t') (fst b').
Let K2t' := com (ty_subst1 F' B') r1 r1' a' (snd t') (snd b').

Lemma sigma_com_fst :
  cper A rho (dscons (dsubst delta r') delta) (ceval K1t rho delta) (ceval K1t' rho' delta) /\
  (Semantics.sat delta a -> cper A rho (dscons (dsubst delta r') delta)
     (ceval K1t rho delta) (ceval (fst t') rho' (dscons (dsubst delta r') delta))) /\
  (dsubst delta r = dsubst delta r' -> cper A rho (dscons (dsubst delta r') delta)
     (ceval K1t rho delta) (ceval (fst b') rho' delta)).
Proof. exact (K1 r r1 r' r1' a a' (fst t) (fst t') (fst b) (fst b') Er Er' Ea sigma_line_fst sigma_base_fst sigma_tube_fst sigma_adj_fst). Qed.

Lemma sigma_com_snd :
  cper (ty_subst1 F B) rho (dscons (dsubst delta r') delta) (ceval K2t rho delta) (ceval K2t' rho' delta) /\
  (Semantics.sat delta a -> cper (ty_subst1 F B) rho (dscons (dsubst delta r') delta)
     (ceval K2t rho delta) (ceval (snd t') rho' (dscons (dsubst delta r') delta))) /\
  (dsubst delta r = dsubst delta r' -> cper (ty_subst1 F B) rho (dscons (dsubst delta r') delta)
     (ceval K2t rho delta) (ceval (snd b') rho' delta)).
Proof.
  exact (K2 F F' (fun sigma x => proj1 (FK sigma x)) r r1 r' r1' a a' (snd t) (snd t') (snd b) (snd b')
    Er Er' Ea sigma_line_snd sigma_base_snd sigma_tube_snd sigma_adj_snd).
Qed.

(** The composition at Σ evaluates as the pair of the components'
    compositions ([com_sigma], NbeKan.v's [ccof_com_sigma]); the
    relation is proved of that pair, and moved to the composition at
    the end. *)
Let p := ceval (com_sigma A B r r' a t b) rho delta.
Let p' := ceval (com_sigma A' B' r1 r1' a' t' b') rho' delta.
Let y := dsubst delta r'.
Let D' := dscons y delta.

Lemma sigma_creg : creg p.
Proof. apply creg_eval, G. Qed.

Lemma sigma_cof_fst : ccof (ceval K1t rho delta) (cfst p).
Proof. apply ccof_sym, ccof_fst_pair, G. Qed.

Lemma sigma_cof_snd : ccof (ceval K2t rho delta) (csnd p).
Proof. apply ccof_sym, ccof_snd_pair, G. Qed.

(** The Σ type at the target is equal to itself. *)
Lemma sigma_self : cteq l (TSigma A B) rho D' (TSigma A B) rho D'.
Proof.
  assert (G1 : cereg (cenv_shift dvar rho)) by cregs.
  assert (G1' : cereg (cenv_shift dvar rho')) by cregs.
  pose proof (cteq_refl _ _ _ _ _ _ _ G1 G1' (HL dvar y)) as S.
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 G1 G G (ceenv_shift_dvar _ G) _ (ceenv_shift_dvar _ G) _ S);
    apply dscons_seq, dcomp_id_l.
Qed.

(** The filler at the target is the first component, at the identity
    stage and after the identity shift, given that component related to
    itself. *)
Lemma sigma_fill_target_of : cper A rho D' (ceval K1t rho delta) (ceval K1t rho delta) ->
  cper A rho D' (ceval F rho D') (ceval K1t rho delta).
Proof.
  intros S.
  apply (proj1 (cper_l_dsubst A _ _ _ F (dscons r' dvar) rho delta D' G G
    (creg_eval _ _ _ G) ltac:(intros [| n]; reflexivity))).
  rewrite tm_dsubst1_fill; exact S.
Qed.

Lemma sigma_fill_target_id : cper A rho D' (ceval F rho D') (ceval K1t rho delta).
Proof. exact (sigma_fill_target_of (cper_refl _ _ _ _ _ G (proj1 sigma_com_fst))). Qed.

Lemma sigma_fill_target : cper A (cenv_shift dvar rho) (dscons y (dcomp dvar delta))
  (ceval F (cenv_shift dvar rho) (dscons y (dcomp dvar delta))) (ceval K1t rho delta).
Proof.
  assert (G1 : cereg (cenv_shift dvar rho)) by cregs.
  pose proof (proj1 (cper_at_id _ _ _ _ _ _ G) sigma_fill_target_id) as P.
  refine (cper_l_eq _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) _ P).
  apply comp_eq_eval; [apply ceenv_sym, ceenv_shift_dvar, G | apply seq_sym, dscons_seq, dcomp_id_l].
Qed.

(** A relation in the line of the second components at the target is
    one of the second projections. *)
Lemma sigma_snd_out W W2 : creg W -> creg W2 -> ccof W W2 ->
  cper (ty_subst1 F B) rho D' (ceval K2t rho delta) W ->
  cper B (ccons (cfst p) rho) D' (csnd p) W2.
Proof.
  intros RW RW2 HW P.
  assert (G1 : cereg (cenv_shift dvar rho)) by cregs.
  assert (R1 : creg (ceval K1t rho delta)) by apply creg_eval, G.
  assert (GF : cereg (ccons (ceval F (cenv_shift dvar rho) (dscons y (dcomp dvar delta))) (cenv_shift dvar rho)))
    by (apply cereg_ccons; [apply creg_eval |]; exact G1).
  assert (GK : cereg (ccons (ceval K1t rho delta) (cenv_shift dvar rho))) by (apply cereg_ccons; assumption).
  apply (proj1 (cper_at_id _ _ _ _ _ _ G)) in P.
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G1 GF (HF F dvar y (sigma_fill_refl dvar y)))) in P.
  pose proof (cteq_refl _ _ _ _ _ _ _ G1 (cereg_shift _ _ G') (HL dvar y)) as S.
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ GF GK
    (proj2 (cteq_sigma_parts _ _ _ _ _ _ _ _ _ G1 G1 S) _ _ sigma_fill_target))) in P.
  apply (proj2 (cper_at_id_cons _ _ _ _ _ _ _ G R1)) in P.
  pose proof (creg_fst _ sigma_creg) as Rf.
  refine (cper_cenv_cof _ _ _ _ _ _ (cereg_ccons _ _ R1 G) (cereg_ccons _ _ Rf G)
    (cenv_cof_ccons _ _ _ _ R1 Rf G G sigma_cof_fst (cenv_cof_refl _)) _).
  refine (cper_r_ccof _ _ _ _ _ _ (cereg_ccons _ _ R1 G) RW2 HW _).
  exact (cper_l_ccof _ _ _ _ _ _ (cereg_ccons _ _ R1 G) (creg_snd _ sigma_creg) sigma_cof_snd P).
Qed.

(** ** The second projections under renamings *)

(** A computation related to itself in the line of the second
    components at the target is, renamed and shifted, related to itself
    in the family at any computation related to the renamed and shifted
    first component. *)
Lemma sigma_snd_ren X : cper (ty_subst1 F B) rho D' X X -> forall xi sigma a0,
  let E1 := cenv_ren xi (cenv_shift sigma rho) in
  cper A E1 (dcomp sigma D') a0 (cren xi (comp_shift sigma (ceval K1t rho delta))) ->
  cper B (ccons a0 E1) (dcomp sigma D') (cren xi (comp_shift sigma X)) (cren xi (comp_shift sigma X)).
Proof.
  intros PX xi sigma a0 E1 Ha0.
  assert (G1 : cereg E1) by (unfold E1; apply cereg_ren; cregs).
  destruct (cper_reg _ _ _ _ _ Ha0) as (Ra0 & _).
  set (D1 := dcomp sigma D').
  set (Fv := ceval F E1 D1).
  assert (GF : cereg (ccons Fv E1)) by (apply cereg_ccons; [apply creg_eval |]; exact G1).
  assert (Ga : cereg (ccons a0 E1)) by (apply cereg_ccons; assumption).
  destruct (cteq_sigma_fam _ _ _ _ _ xi sigma a0 Fv G sigma_self) as (SA & SB); fold E1 D1 in SA, SB.
  (* The filler at the target, renamed and shifted, is the first component. *)
  pose proof (cper_kripke _ _ _ _ xi sigma _ _ _ _ _ G G1 SA sigma_fill_target_id) as T.
  fold E1 D1 in T.
  apply (cper_l_eq _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) (comp_eq_eval_kripke _ _ _ _ _ G)) in T.
  assert (HaF : cper A E1 D1 a0 Fv) by exact (cper_trans _ _ _ _ _ _ G1 Ha0 (cper_sym _ _ _ _ _ G1 T)).
  pose proof (HFr F xi sigma y (cper_refl_r _ _ _ _ _ G1 HaF)) as HT; fold E1 D1 Fv in HT.
  pose proof (cper_kripke _ _ _ _ xi sigma _ _ _ _ _ G GF HT PX) as P; fold E1 D1 in P.
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G1 GF HT)) in P.
  exact (proj2 (cper_teq _ _ _ _ _ _ _ _ _ Ga GF (SB HaF)) P).
Qed.

(** The clause of the relation at Σ on the second projections, for the
    pair on the left and on the right. *)
Lemma sigma_snd_l : csig_snd A B rho D' p.
Proof.
  intros xi sigma a0 Ha0.
  assert (G1 : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren; cregs).
  destruct (cper_reg _ _ _ _ _ Ha0) as (Ra0 & _).
  pose proof (cper_refl _ _ _ _ _ G (proj1 sigma_com_snd)) as S.
  apply (cper_snd_at_pair _ _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra0 G1) G Ra0).
  apply (cper_fst_pair _ _ _ _ _ _ _ _ _ _ G1 G) in Ha0.
  apply (cper_r_eq _ _ _ _ _ _ G1 (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G)))
    (comp_eq_sym _ _ (comp_eq_eval_kripke _ _ _ _ _ G))) in Ha0.
  pose proof (sigma_snd_ren _ S xi sigma a0 Ha0) as P.
  refine (cper_l_eq _ _ _ _ _ _ (cereg_ccons _ _ Ra0 G1) (creg_eval _ _ _ G1)
    (comp_eq_eval_kripke _ _ _ _ _ G) _).
  exact (cper_r_eq _ _ _ _ _ _ (cereg_ccons _ _ Ra0 G1) (creg_eval _ _ _ G1)
    (comp_eq_eval_kripke _ _ _ _ _ G) P).
Qed.

Lemma sigma_snd_r : csig_snd A B rho D' p'.
Proof.
  intros xi sigma a0 Ha0.
  assert (G1 : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren; cregs).
  assert (G1' : cereg (cenv_ren xi (cenv_shift sigma rho'))) by (apply cereg_ren; cregs).
  destruct (cper_reg _ _ _ _ _ Ha0) as (Ra0 & _).
  pose proof (cper_refl_r _ _ _ _ _ G (proj1 sigma_com_snd)) as S.
  apply (cper_snd_at_pair _ _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra0 G1) G' Ra0).
  apply (cper_fst_pair _ _ _ _ _ _ _ _ _ _ G1 G') in Ha0.
  destruct (cteq_sigma_fam _ _ _ _ _ xi sigma a0 a0 G sigma_self) as (SA & _).
  pose proof (cper_kripke _ _ _ _ xi sigma _ _ _ _ _ G G1 SA (proj1 sigma_com_fst)) as K.
  apply (cper_r_eq _ _ _ _ _ _ G1 (creg_eval _ _ _ G1') (comp_eq_eval_kripke _ _ _ _ _ G')) in K.
  pose proof (cper_trans _ _ _ _ _ _ G1 Ha0 (cper_sym _ _ _ _ _ G1 K)) as Ha1.
  pose proof (sigma_snd_ren _ S xi sigma a0 Ha1) as P.
  refine (cper_l_eq _ _ _ _ _ _ (cereg_ccons _ _ Ra0 G1) (creg_eval _ _ _ G1')
    (comp_eq_eval_kripke _ _ _ _ _ G') _).
  exact (cper_r_eq _ _ _ _ _ _ (cereg_ccons _ _ Ra0 G1) (creg_eval _ _ _ G1')
    (comp_eq_eval_kripke _ _ _ _ _ G') P).
Qed.

Lemma sigma_ne_pair u v rho0 delta0 E0 D0 : csig_ne A B E0 D0 (ceval (pair u v) rho0 delta0).
Proof. intros xi sigma m A1 B1 rho1 delta1 e Hd; exfalso; exact (ceval_pair_ne _ _ _ _ _ _ _ _ _ _ Hd). Qed.

(** A right side related to the left side's base or tube carries the
    clauses of the relation at Σ. *)
Lemma sigma_clauses_r c0 d : cper (TSigma A B) rho D' c0 d ->
  csig_ne A B rho D' d /\ csig_snd A B rho D' d.
Proof. intros P; split; [exact (csig_ne_r _ _ _ _ _ _ G P) | exact (csig_snd_r _ _ _ _ _ _ G P)]. Qed.

Lemma sigma_kan_pair :
  cper (TSigma A B) rho D' p p' /\
  (Semantics.sat delta a -> cper (TSigma A B) rho D' p (ceval t' rho' D')) /\
  (dsubst delta r = dsubst delta r' -> cper (TSigma A B) rho D' p (ceval b' rho' delta)).
Proof.
  assert (R1 : creg (ceval K1t rho delta)) by apply creg_eval, G.
  destruct sigma_com_fst as (P1 & P2 & P3); destruct sigma_com_snd as (S1 & S2 & S3).
  pose proof (creg_eval (com_sigma A' B' r1 r1' a' t' b') _ delta G') as Rp'.
  split; [| split].
  - assert (C' : ccof (cfst p') (ceval K1t' rho' delta)) by apply ccof_fst_pair, G'.
    assert (C2' : ccof (csnd p') (ceval K2t' rho' delta)) by apply ccof_snd_pair, G'.
    apply (cper_sigma_intro l); [exact G | exact sigma_self | exact sigma_creg | exact Rp'
      | apply sigma_ne_pair | apply sigma_ne_pair | exact sigma_snd_l | exact sigma_snd_r | |].
    + apply (cper_l_ccof _ _ _ _ _ _ G (creg_fst _ sigma_creg) sigma_cof_fst).
      exact (cper_r_ccof _ _ _ _ _ _ G (creg_fst _ Rp') (ccof_sym _ _ C') P1).
    + exact (sigma_snd_out _ _ (creg_eval _ _ _ G') (creg_snd _ Rp') (ccof_sym _ _ C2') S1).
  - intros Ha.
    set (d := ceval t' rho' D').
    assert (Rd : creg d) by apply creg_eval, G'.
    assert (T : cper (TSigma A B) rho D' (ceval t rho D') d).
    { pose proof (Ht dvar y (sat_mono _ dvar _ Ha)) as T; unfold ctube in T.
      assert (G1 : cereg (cenv_shift dvar rho)) by cregs.
      assert (Q : seq (dscons y (dcomp dvar delta)) D') by apply dscons_seq, dcomp_id_l.
      apply (cper_eenv _ _ _ _ _ _ _ G1 G (ceenv_shift_dvar _ G) Q) in T.
      refine (cper_ext _ _ _ _ _ _ _ G _ _ (creg_eval _ _ _ G) Rd T).
      - apply comp_eq_eval; [apply ceenv_shift_dvar, G | exact Q].
      - apply comp_eq_eval; [apply ceenv_shift_dvar, G' | exact Q]. }
    destruct (sigma_clauses_r _ _ T) as (Nd & Sd).
    apply (cper_sigma_intro l); [exact G | exact sigma_self | exact sigma_creg | exact Rd
      | apply sigma_ne_pair | exact Nd | exact sigma_snd_l | exact Sd | |].
    + apply (cper_l_ccof _ _ _ _ _ _ G (creg_fst _ sigma_creg) sigma_cof_fst).
      exact (cper_r_ccof _ _ _ _ _ _ G (creg_fst _ Rd) (ccof_eval_fst _ _ _ G') (P2 Ha)).
    + exact (sigma_snd_out _ _ (creg_eval _ _ _ G') (creg_snd _ Rd) (ccof_eval_snd _ _ _ G') (S2 Ha)).
  - intros Hr.
    set (d := ceval b' rho' delta).
    assert (Rd : creg d) by apply creg_eval, G'.
    assert (T : cper (TSigma A B) rho D' (ceval b rho delta) d) by (unfold D', y; rewrite <- Hr; exact Hb).
    destruct (sigma_clauses_r _ _ T) as (Nd & Sd).
    apply (cper_sigma_intro l); [exact G | exact sigma_self | exact sigma_creg | exact Rd
      | apply sigma_ne_pair | exact Nd | exact sigma_snd_l | exact Sd | |].
    + apply (cper_l_ccof _ _ _ _ _ _ G (creg_fst _ sigma_creg) sigma_cof_fst).
      exact (cper_r_ccof _ _ _ _ _ _ G (creg_fst _ Rd) (ccof_eval_fst _ _ _ G') (P3 Hr)).
    + exact (sigma_snd_out _ _ (creg_eval _ _ _ G') (creg_snd _ Rd) (ccof_eval_snd _ _ _ G') (S3 Hr)).
Qed.

Lemma sigma_kan :
  cper (TSigma A B) rho D' (ceval (com (TSigma A B) r r' a t b) rho delta)
    (ceval (com (TSigma A' B') r1 r1' a' t' b') rho' delta) /\
  (Semantics.sat delta a -> cper (TSigma A B) rho D' (ceval (com (TSigma A B) r r' a t b) rho delta)
     (ceval t' rho' D')) /\
  (dsubst delta r = dsubst delta r' -> cper (TSigma A B) rho D'
     (ceval (com (TSigma A B) r r' a t b) rho delta) (ceval b' rho' delta)).
Proof.
  assert (C : ccof p (ceval (com (TSigma A B) r r' a t b) rho delta))
    by apply ccof_sym, (ccof_com_sigma _ _ _ _ _ _ _ _ _ G).
  assert (Rc : creg (ceval (com (TSigma A B) r r' a t b) rho delta)) by apply creg_eval, G.
  destruct sigma_kan_pair as (Q1 & Q2 & Q3); split; [| split].
  - apply (cper_l_ccof _ _ _ _ _ _ G Rc C).
    exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G')
      (ccof_sym _ _ (ccof_com_sigma _ _ _ _ _ _ _ _ _ G')) Q1).
  - intros Ha; exact (cper_l_ccof _ _ _ _ _ _ G Rc C (Q2 Ha)).
  - intros Hr; exact (cper_l_ccof _ _ _ _ _ _ G Rc C (Q3 Hr)).
Qed.

End Sigma.

(** The predicate at a Σ type follows from it at the line of the first
    components, at the filler's line, and at the line of the second
    components over terms related along the line; the family's instances
    follow from the type's equality with itself ([cteq_subst1_inst]). *)
Theorem ckan_at_sigma l A B A' B' rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at l A A' rho rho' delta ->
  (forall sigma y, ckan_at l (ty_dsubst (dup dshift) A) (ty_dsubst (dup dshift) A')
     (cenv_shift sigma rho) (cenv_shift sigma rho') (dscons y (dcomp sigma delta))) ->
  (forall u u', (forall sigma x,
       cper A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
         (ceval u (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))
         (ceval u' (cenv_shift sigma rho') (dscons x (dcomp sigma delta)))) ->
     ckan_at l (ty_subst1 u B) (ty_subst1 u' B') rho rho' delta) ->
  ckan_at l (TSigma A B) (TSigma A' B') rho rho' delta.
Proof.
  intros G G' K1 Kf K2 r r1 r' r1' a a' t t' b b' Er Er' Ea HL Hb Ht Htb.
  assert (GS : forall sigma, cereg (cenv_shift sigma rho)) by (intros; apply cereg_shift, G).
  assert (GS' : forall sigma, cereg (cenv_shift sigma rho')) by (intros; apply cereg_shift, G').
  assert (HS : forall sigma x, cteq l (TSigma A B) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (TSigma A B) (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))
    by (intros sigma x; exact (cteq_refl _ _ _ _ _ _ _ (GS _) (GS' _) (HL sigma x))).
  assert (HS' : forall sigma x, cteq l (TSigma A' B') (cenv_shift sigma rho') (dscons x (dcomp sigma delta))
    (TSigma A' B') (cenv_shift sigma rho') (dscons x (dcomp sigma delta)))
    by (intros sigma x; exact (cteq_refl _ _ _ _ _ _ _ (GS' _) (GS _)
      (cteq_sym _ _ _ _ _ _ _ (GS _) (GS' _) (HL sigma x)))).
  refine (sigma_kan l A B A' B' r r1 r' r1' a a' t t' b b' rho rho' delta G G' Er Er' Ea HL Hb Ht Htb
    K1 K2 _ _ _ (fill_kan l A A' r r1 a a' (fst t) (fst t') (fst b) (fst b') rho rho' delta G G' Er Ea
      (sigma_line_fst l A B A' B' rho rho' delta G G' HL) (sigma_base_fst A B r b b' rho rho' delta G G' Hb)
      (sigma_tube_fst A B a t t' rho rho' delta G G' Ht) (sigma_adj_fst A B r a t b rho delta G Htb) Kf)).
  - intros u sigma x E D Hu; apply cteq_subst1_inst; [apply GS |].
    exact (proj2 (cteq_sigma_parts _ _ _ _ _ _ _ _ _ (GS _) (GS _) (HS sigma x)) _ _ Hu).
  - intros u sigma x E D Hu; apply cteq_subst1_inst; [apply GS' |].
    exact (proj2 (cteq_sigma_parts _ _ _ _ _ _ _ _ _ (GS' _) (GS' _) (HS' sigma x)) _ _ Hu).
  - intros u xi sigma x E D Hu.
    assert (GE : cereg E) by apply cereg_ren, GS.
    apply cteq_subst1_inst; [exact GE |].
    assert (S0 : cteq l (TSigma A B) rho (dscons x delta) (TSigma A B) rho (dscons x delta)).
    { refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (GS _) (GS _) G G (ceenv_shift_dvar _ G) _ (ceenv_shift_dvar _ G) _
        (HS dvar x)); apply dscons_seq, dcomp_id_l. }
    exact (proj2 (cteq_sigma_fam _ _ _ _ _ xi sigma _ _ G S0) Hu).
Qed.

(** * Examples *)

(** Compositions at [bool × bool] satisfy the predicate. *)
Example ckan_at_sigma_bool l rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at l (TSigma TBool TBool) (TSigma TBool TBool) rho rho' delta.
Proof.
  intros G G'; apply ckan_at_sigma; [exact G | exact G' | apply ckan_at_bool; assumption
    | intros; apply ckan_at_bool; cregs | intros; apply ckan_at_bool; assumption].
Qed.
