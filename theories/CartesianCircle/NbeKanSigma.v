(** The Kan predicate of C3's completeness model (NbeKan.v) at a Σ
    type: [com] at [Σ A B] is [com_sigma], a pair of a composition in
    the line [A] of the first components and a composition in the line
    [B[F/x]] of the second, where [F] is the filler of the first
    (NbeKanFill.v). The predicate at Σ follows from it at [A], at the
    filler's line and at [B[u/x]] for terms [u] related at [A] along
    the line, together with the family's instance at such a term:
    [B[u/x]] under [ρ] is [B] under [u] consed to [ρ]. That instance is
    the substitution lemma of evaluation, which the semantic judgments
    give from the family's validity ([csem_motive]) and which does not
    hold of closures in general, so it is a hypothesis here.

    Source: Written here, following C2's NbeKanSigma.v (CartesianGlue),
    unchanged; C2's file follows C1c's NbeKanSigma.v (CartesianPiSigma),
    unchanged but for its imports; its right side is a Σ type, and one
    that is a Glue type on its cofibration reduces to its [T] by
    NbeKan.v's [ckan_at_glue_r] where the predicate is used. C1c's file
    follows C1c's OpenKanSigma.v, whose case of Σ types
    ([kan_comp_sigma]) it reads in the completeness model, after Huber,
    Canonicity for Cubical Type Theory, arXiv 1607.04156v2,
    Theorem 4.19, case Si-C (pp. 25–26). The predicate (NbeKan.v)
    relates two compositions at the target, and a composition to its
    tube's end where its cofibration holds: the theorem's (2) and (3),
    and the first conclusion of its (1), read in the completeness model,
    from any [r] to any [r'] where the theorem's go from [i0] to [i1].
    It also relates a composition along a trivial direction to its base,
    which the theorem does not state, and it does not state the second
    conclusion of (1), the composition forced equal to its reduct.

    System: CartesianCircle. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Semantics.
From Loquat.CartesianCircle Require Export NbeKanSigmaLaws.
Import ListNotations.

(** * The case at Σ *)

Section Sigma.

Variables (A B A' B' : ty) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm)
  (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (Er : dsubst delta r = dsubst delta r1) (Er' : dsubst delta r' = dsubst delta r1')
  (Ea : forall sigma, Semantics.sat (dcomp sigma delta) a <-> Semantics.sat (dcomp sigma delta) a')
  (HL : forall sigma x, cteq (TSigma A B) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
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

(** The predicate at the line of the first components, at the filler's
    line, and at the line of the second components over terms related
    along the line; and the family's instance at a term related to
    itself, on each side. *)
Hypotheses (K1 : ckan_at A A' rho rho' delta)
  (Kf : forall sigma y, ckan_at (ty_dsubst (dup dshift) A) (ty_dsubst (dup dshift) A')
     (cenv_shift sigma rho) (cenv_shift sigma rho') (dscons y (dcomp sigma delta)))
  (K2 : forall u u', (forall sigma x,
       cper A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
         (ceval u (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))
         (ceval u' (cenv_shift sigma rho') (dscons x (dcomp sigma delta)))) ->
     ckan_at (ty_subst1 u B) (ty_subst1 u' B') rho rho' delta)
  (HF : forall u sigma x,
     let E := cenv_shift sigma rho in let D := dscons x (dcomp sigma delta) in
     cper A E D (ceval u E D) (ceval u E D) -> cteq (ty_subst1 u B) E D B (ccons (ceval u E D) E) D)
  (HF' : forall u sigma x,
     let E := cenv_shift sigma rho' in let D := dscons x (dcomp sigma delta) in
     cper A' E D (ceval u E D) (ceval u E D) -> cteq (ty_subst1 u B') E D B' (ccons (ceval u E D) E) D).

Local Notation F := (fill A r a (fst t) (fst b)).
Local Notation F' := (fill A' r1 a' (fst t') (fst b')).

(** ** The premises of the first components *)

Lemma sigma_line_fst sigma x : cteq A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
  A' (cenv_shift sigma rho') (dscons x (dcomp sigma delta)).
Proof. exact (proj1 (HL sigma x)). Qed.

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

Let FK sigma y := fill_kan A A' r r1 a a' (fst t) (fst t') (fst b) (fst b') rho rho' delta G G' Er Ea
  sigma_line_fst sigma_base_fst sigma_tube_fst sigma_adj_fst Kf sigma y.

(** ** The line of the second components *)

Lemma sigma_fill_refl sigma x :
  let E := cenv_shift sigma rho in let D := dscons x (dcomp sigma delta) in
  cper A E D (ceval F E D) (ceval F E D).
Proof. exact (cper_refl _ _ _ _ _ _ _ _ (sigma_line_fst sigma x) (proj1 (FK sigma x))). Qed.

Lemma sigma_fill_refl_r sigma x :
  let E := cenv_shift sigma rho' in let D := dscons x (dcomp sigma delta) in
  cper A' E D (ceval F' E D) (ceval F' E D).
Proof.
  exact (proj1 (cper_teq _ _ _ _ _ _ _ _ (sigma_line_fst sigma x))
    (cper_refl_r _ _ _ _ _ _ _ _ (sigma_line_fst sigma x) (proj1 (FK sigma x)))).
Qed.

Lemma sigma_line_snd sigma x : cteq (ty_subst1 F B) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
  (ty_subst1 F' B') (cenv_shift sigma rho') (dscons x (dcomp sigma delta)).
Proof.
  exact (cteq_trans _ _ _ _ _ _ _ _ _ (HF F sigma x (sigma_fill_refl sigma x))
    (cteq_trans _ _ _ _ _ _ _ _ _ (proj1 (proj2 (HL sigma x)) _ _ (proj1 (FK sigma x)))
      (cteq_sym _ _ _ _ _ _ (HF' F' sigma x (sigma_fill_refl_r sigma x))))).
Qed.

(** A relation in the family at a first component related to the
    filler is one in the line of the second components. *)
Lemma sigma_to_line sigma x e X Y :
  let E := cenv_shift sigma rho in let D := dscons x (dcomp sigma delta) in
  cper A E D e (ceval F E D) -> cper B (ccons e E) D X Y -> cper (ty_subst1 F B) E D X Y.
Proof.
  intros E D He P.
  pose proof (cteq_refl _ _ _ _ _ _ (HL sigma x)) as S.
  apply (proj2 (cper_teq _ _ _ _ _ _ _ _ (HF F sigma x (sigma_fill_refl sigma x)))).
  exact (proj1 (cper_teq _ _ _ _ _ _ _ _ (proj1 (proj2 S) _ _ He)) P).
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
    apply (cper_r_eq _ _ _ _ _ _ G1 (creg_eval _ _ _ G') (comp_eq_shift_id _ (creg_eval _ _ _ G'))) in F3.
    pose proof (proj1 (cper_at_id _ _ _ _ _ _ G) sigma_base_fst) as P.
    exact (cper_trans _ _ _ _ _ _ _ _ _ (sigma_line_fst dvar x0) P (cper_sym _ _ _ _ _ _ _ _ (sigma_line_fst dvar x0) F3)).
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
    exact (cper_trans _ _ _ _ _ _ _ _ _ (sigma_line_fst sigma x) (sigma_tube_fst sigma x Ha)
      (cper_sym _ _ _ _ _ _ _ _ (sigma_line_fst sigma x) F2)).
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
    exact (cper_trans _ _ _ _ _ _ _ _ _ (sigma_line_fst sigma q) (sigma_tube_fst sigma q Ha)
      (cper_sym _ _ _ _ _ _ _ _ (sigma_line_fst sigma q) F2)).
  - pose proof (Htb sigma Ha) as P; fold q in P.
    apply (cper_r_eq _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) (comp_eq_eval_shift _ _ _ _ G)) in P.
    apply (cper_r_eq _ _ _ _ _ _ (cereg_ccons _ _ (creg_eval _ _ _ G1) G1)
      (creg_shift _ _ (creg_eval _ _ _ G)) (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G))).
    exact (cper_sigma_snd _ _ _ _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) (creg_eval _ _ _ G1)
      (creg_eval _ _ _ G1) (ccof_sym _ _ (ccof_eval_fst _ _ _ G1)) (ccof_sym _ _ (ccof_eval_snd _ _ _ G1))
      (ccof_sym _ _ (ccof_eval_snd _ _ _ G1)) P).
Qed.

(** ** The compositions of the components *)

Let K1t := com A r r' a (fst t) (fst b).
Let K2t := com (ty_subst1 F B) r r' a (snd t) (snd b).

Lemma sigma_com_fst :
  cper A rho (dscons (dsubst delta r') delta)
    (ceval K1t rho delta) (ceval (com A' r1 r1' a' (fst t') (fst b')) rho' delta) /\
  (Semantics.sat delta a -> cper A rho (dscons (dsubst delta r') delta)
     (ceval K1t rho delta) (ceval (fst t') rho' (dscons (dsubst delta r') delta))) /\
  (dsubst delta r = dsubst delta r' -> cper A rho (dscons (dsubst delta r') delta)
     (ceval K1t rho delta) (ceval (fst b') rho' delta)).
Proof. exact (K1 r r1 r' r1' a a' (fst t) (fst t') (fst b) (fst b') Er Er' Ea sigma_line_fst sigma_base_fst sigma_tube_fst sigma_adj_fst). Qed.

Lemma sigma_com_snd :
  cper (ty_subst1 F B) rho (dscons (dsubst delta r') delta)
    (ceval K2t rho delta) (ceval (com (ty_subst1 F' B') r1 r1' a' (snd t') (snd b')) rho' delta) /\
  (Semantics.sat delta a -> cper (ty_subst1 F B) rho (dscons (dsubst delta r') delta)
     (ceval K2t rho delta) (ceval (snd t') rho' (dscons (dsubst delta r') delta))) /\
  (dsubst delta r = dsubst delta r' -> cper (ty_subst1 F B) rho (dscons (dsubst delta r') delta)
     (ceval K2t rho delta) (ceval (snd b') rho' delta)).
Proof.
  exact (K2 F F' (fun sigma x => proj1 (FK sigma x)) r r1 r' r1' a a' (snd t) (snd t') (snd b) (snd b')
    Er Er' Ea sigma_line_snd sigma_base_snd sigma_tube_snd sigma_adj_snd).
Qed.

Let c := ceval (com (TSigma A B) r r' a t b) rho delta.

Lemma sigma_creg : creg c.
Proof. apply creg_eval, G. Qed.

Lemma sigma_cof_fst : ccof (ceval K1t rho delta) (cfst c).
Proof.
  apply ccof_sym; eapply ccof_trans; [apply ccof_fst, (ccof_com_sigma _ _ _ _ _ _ _ _ _ G) |].
  apply ccof_fst_pair, G.
Qed.

Lemma sigma_cof_snd : ccof (ceval K2t rho delta) (csnd c).
Proof.
  apply ccof_sym; eapply ccof_trans; [apply ccof_snd, (ccof_com_sigma _ _ _ _ _ _ _ _ _ G) |].
  apply ccof_snd_pair, G.
Qed.

(** The filler at the target is the first component. *)
Lemma sigma_fill_target : cper A (cenv_shift dvar rho) (dscons (dsubst delta r') (dcomp dvar delta))
  (ceval F (cenv_shift dvar rho) (dscons (dsubst delta r') (dcomp dvar delta))) (ceval K1t rho delta).
Proof.
  set (y := dsubst delta r').
  assert (G1 : cereg (cenv_shift dvar rho)) by cregs.
  pose proof (proj1 (cper_at_id _ _ _ _ _ _ G) (proj1 sigma_com_fst)) as P.
  pose proof (cper_refl _ _ _ _ _ _ _ _ (sigma_line_fst dvar y) P) as S.
  apply (cper_l_eq _ _ _ (ceval F rho (dscons y delta))); [exact G1 | apply creg_eval, G1 | |].
  - apply comp_eq_eval; [apply ceenv_sym, ceenv_shift_id, G | apply seq_sym, dscons_seq, dcomp_id_l].
  - apply (proj1 (cper_l_dsubst A _ _ _ F (dscons r' dvar) rho delta (dscons y delta) G1 G
      (creg_eval _ _ _ G) ltac:(intros [| n]; reflexivity))).
    rewrite tm_dsubst1_fill; exact S.
Qed.

(** A relation in the line of the second components at the target is
    one of the second projections. *)
Lemma sigma_snd_out W W2 : creg W -> creg W2 -> ccof W W2 ->
  cper (ty_subst1 F B) rho (dscons (dsubst delta r') delta) (ceval K2t rho delta) W ->
  cper B (ccons (cfst c) rho) (dscons (dsubst delta r') delta) (csnd c) W2.
Proof.
  intros RW RW2 HW P; set (y := dsubst delta r').
  assert (G1 : cereg (cenv_shift dvar rho)) by cregs.
  assert (R1 : creg (ceval K1t rho delta)) by apply creg_eval, G.
  apply (proj1 (cper_at_id _ _ _ _ _ _ G)) in P.
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ (HF F dvar y (sigma_fill_refl dvar y)))) in P.
  pose proof (cteq_refl _ _ _ _ _ _ (HL dvar y)) as S.
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ (proj1 (proj2 S) _ _ sigma_fill_target))) in P.
  apply (proj2 (cper_at_id_cons _ _ _ _ _ _ _ G R1)) in P.
  exact (cper_cle _ _ _ _ _ _ _ _ (cereg_ccons _ _ R1 G) (cereg_ccons _ _ (creg_fst _ sigma_creg) G)
    (cenv_cof_ccons _ _ _ _ R1 (creg_fst _ sigma_creg) G G sigma_cof_fst (cenv_cof_refl _)) sigma_cof_snd HW
    (creg_snd _ sigma_creg) RW2 P).
Qed.

Lemma sigma_kan :
  cper (TSigma A B) rho (dscons (dsubst delta r') delta) c
    (ceval (com (TSigma A' B') r1 r1' a' t' b') rho' delta) /\
  (Semantics.sat delta a -> cper (TSigma A B) rho (dscons (dsubst delta r') delta) c
     (ceval t' rho' (dscons (dsubst delta r') delta))) /\
  (dsubst delta r = dsubst delta r' -> cper (TSigma A B) rho (dscons (dsubst delta r') delta) c
     (ceval b' rho' delta)).
Proof.
  set (y := dsubst delta r').
  assert (R1 : creg (ceval K1t rho delta)) by apply creg_eval, G.
  destruct sigma_com_fst as (P1 & P2 & P3); destruct sigma_com_snd as (S1 & S2 & S3).
  split; [| split].
  - set (c' := ceval (com (TSigma A' B') r1 r1' a' t' b') rho' delta).
    assert (Rc' : creg c') by apply creg_eval, G'.
    assert (C' : ccof (cfst c') (ceval (com A' r1 r1' a' (fst t') (fst b')) rho' delta)).
    { eapply ccof_trans; [apply ccof_fst, (ccof_com_sigma _ _ _ _ _ _ _ _ _ G') |].
      apply ccof_fst_pair, G'. }
    assert (C2' : ccof (csnd c') (ceval (com (ty_subst1 F' B') r1 r1' a' (snd t') (snd b')) rho' delta)).
    { eapply ccof_trans; [apply ccof_snd, (ccof_com_sigma _ _ _ _ _ _ _ _ _ G') |].
      apply ccof_snd_pair, G'. }
    apply cper_sigma_intro; [exact sigma_creg | exact Rc' | apply csig_ne_com | apply csig_ne_com | |].
    + apply (cper_l_ccof _ _ _ _ _ _ G (creg_fst _ sigma_creg) sigma_cof_fst).
      exact (cper_r_ccof _ _ _ _ _ _ G (creg_fst _ Rc') (ccof_sym _ _ C') P1).
    + exact (sigma_snd_out _ _ (creg_eval _ _ _ G') (creg_snd _ Rc') (ccof_sym _ _ C2') S1).
  - intros Ha.
    assert (Gy : cereg rho') by exact G'.
    set (d := ceval t' rho' (dscons y delta)).
    assert (Rd : creg d) by apply creg_eval, G'.
    apply cper_sigma_intro; [exact sigma_creg | exact Rd | apply csig_ne_com | |  |].
    + pose proof (Ht dvar y (sat_mono _ dvar _ Ha)) as T; unfold ctube in T.
      apply (csig_ne_r _ _ _ _ (ceval t rho (dscons y delta))).
      assert (G1 : cereg (cenv_shift dvar rho)) by cregs.
      assert (G1' : cereg (cenv_shift dvar rho')) by cregs.
      assert (Q : seq (dscons y (dcomp dvar delta)) (dscons y delta)) by apply dscons_seq, dcomp_id_l.
      refine (cper_ext _ _ _ _ _ _ _ _ _ G1 G (ceenv_shift_id _ G) Q _ _ (creg_eval _ _ _ G) Rd T).
      * apply comp_eq_eval; [apply ceenv_shift_id, G | exact Q].
      * apply comp_eq_eval; [apply ceenv_shift_id, G' | exact Q].
    + apply (cper_l_ccof _ _ _ _ _ _ G (creg_fst _ sigma_creg) sigma_cof_fst).
      exact (cper_r_ccof _ _ _ _ _ _ G (creg_fst _ Rd) (ccof_eval_fst _ _ _ G') (P2 Ha)).
    + exact (sigma_snd_out _ _ (creg_eval _ _ _ G') (creg_snd _ Rd) (ccof_eval_snd _ _ _ G') (S2 Ha)).
  - intros Hr.
    set (d := ceval b' rho' delta).
    assert (Rd : creg d) by apply creg_eval, G'.
    apply cper_sigma_intro; [exact sigma_creg | exact Rd | apply csig_ne_com | |  |].
    + apply (csig_ne_r _ _ _ _ (ceval b rho delta)); rewrite <- Hr; exact Hb.
    + apply (cper_l_ccof _ _ _ _ _ _ G (creg_fst _ sigma_creg) sigma_cof_fst).
      exact (cper_r_ccof _ _ _ _ _ _ G (creg_fst _ Rd) (ccof_eval_fst _ _ _ G') (P3 Hr)).
    + exact (sigma_snd_out _ _ (creg_eval _ _ _ G') (creg_snd _ Rd) (ccof_eval_snd _ _ _ G') (S3 Hr)).
Qed.

End Sigma.

(** The predicate at a Σ type follows from it at the line of the first
    components, at the filler's line, and at the line of the second
    components over terms related along the line, with the family's
    instance at a term related to itself on each side. *)
Theorem ckan_at_sigma A B A' B' rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at A A' rho rho' delta ->
  (forall sigma y, ckan_at (ty_dsubst (dup dshift) A) (ty_dsubst (dup dshift) A')
     (cenv_shift sigma rho) (cenv_shift sigma rho') (dscons y (dcomp sigma delta))) ->
  (forall u u', (forall sigma x,
       cper A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
         (ceval u (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))
         (ceval u' (cenv_shift sigma rho') (dscons x (dcomp sigma delta)))) ->
     ckan_at (ty_subst1 u B) (ty_subst1 u' B') rho rho' delta) ->
  (forall u sigma x,
     let E := cenv_shift sigma rho in let D := dscons x (dcomp sigma delta) in
     cper A E D (ceval u E D) (ceval u E D) -> cteq (ty_subst1 u B) E D B (ccons (ceval u E D) E) D) ->
  (forall u sigma x,
     let E := cenv_shift sigma rho' in let D := dscons x (dcomp sigma delta) in
     cper A' E D (ceval u E D) (ceval u E D) -> cteq (ty_subst1 u B') E D B' (ccons (ceval u E D) E) D) ->
  ckan_at (TSigma A B) (TSigma A' B') rho rho' delta.
Proof.
  intros G G' K1 Kf K2 HF HF' r r1 r' r1' a a' t t' b b' Er Er' Ea HL Hb Ht Htb.
  eapply sigma_kan; eassumption.
Qed.

(** * Examples *)

(** Compositions at [bool × bool] satisfy the predicate. *)
Example ckan_at_sigma_bool rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at (TSigma TBool TBool) (TSigma TBool TBool) rho rho' delta.
Proof.
  intros G G'; apply ckan_at_sigma; [exact G | exact G' | apply ckan_bool; assumption
    | intros; apply ckan_bool; cregs | intros; apply ckan_bool; assumption
    | intros; exact I | intros; exact I].
Qed.
