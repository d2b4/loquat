(** The function of the equivalence of [com_u] (ComU.v) in C4's
    completeness model (C4's Norm, part (n3d8g7c4b2),
    docs/plans/c4-norm.md): where the cofibration [α ∨ r = r'] of a
    composition in a universe holds, the functions of two such
    equivalences, applied to arguments related at the part, are related
    at the base's decoding ([cper_com_u_fun]), as the clause of
    [teq_glue] (NbePer.v) at a Glue type's equivalence asks. That
    clause, and the ungluing it reads, take only the equivalence's first
    component, so [coe_is_equiv] is not related here. Where [α] holds,
    the function is a coercion along the tube's decodings, related by
    the Kan predicate at those lines, a hypothesis
    ([cper_com_u_fun_tube]); along a trivial direction, the equivalence
    is a split whose branches, applied, are each related to the
    argument, by the predicate's clause at a trivial direction or as
    the identity, and the split is glued to it ([cper_com_u_fun_id],
    and so [cper_com_u_fun_refl], by NbeSplitFun.v's
    [cper_app_fst_split]).

    Source: Written here, following NbeKanU.v for the decodings of the
    tube and the base. C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, CartesianUniverses.NbeCofReadings,
    CartesianUniverses.NbeRegular, CartesianUniverses.NbeNeApp,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.NbeDecode,
    CartesianUniverses.NbeCperStat, CartesianUniverses.NbeSubstWk,
    CartesianUniverses.ComU, CartesianUniverses.NbeKanFill,
    CartesianUniverses.NbeKanFiber, CartesianUniverses.NbeFiberEq,
    CartesianUniverses.NbeSplitFun, CartesianUniverses.NbeKanU, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import InstanceLaws StageDecisions.
From Loquat.CartesianUniverses Require Import NbeCofReadings NbeRegular NbeNeApp NbeShiftLaws NbeDecode
  NbeCperStat NbeSubstWk ComU NbeKanFill NbeKanFiber NbeFiberEq NbeSplitFun.
From Loquat.CartesianUniverses Require Export NbeKanU.
Import ListNotations.

(** * The function of [com_u]'s equivalence *)

Section Fun.

Variables (j : nat) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho').

Local Notation P := (tsplit a (tm_dsubst1 r' t) (ceq r r') b).
Local Notation F := (tsplit a (pair (coe_fun t r' r) (coe_is_equiv t r r')) (ceq r r') (id_equiv (TEl b))).
Local Notation F' :=
  (tsplit a' (pair (coe_fun t' r1' r1) (coe_is_equiv t' r1 r1')) (ceq r1 r1') (id_equiv (TEl b'))).

(** The hypotheses of the Kan predicate at the universe, and the
    predicate at the lines of the tube's decodings. *)
Hypotheses (Er : dsubst delta r = dsubst delta r1) (Er' : dsubst delta r' = dsubst delta r1').
Hypothesis Ea : forall sigma, Semantics.sat (dcomp sigma delta) a <-> Semantics.sat (dcomp sigma delta) a'.
Hypothesis Hb : cper (TU j) rho (dscons (dsubst delta r) delta) (ceval b rho delta) (ceval b' rho' delta).
Hypothesis Ht : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
  cper (TU j) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (ctube t rho delta sigma x) (ctube t' rho' delta sigma x).
Hypothesis Htb : forall sigma, Semantics.sat (dcomp sigma delta) a ->
  cper (TU j) (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
    (ctube t rho delta sigma (dsubst (dcomp sigma delta) r)) (comp_shift sigma (ceval b rho delta)).
Hypothesis K : forall sigma x x', creg x -> creg x' -> Semantics.sat (dcomp sigma delta) a ->
  ckan_at j (TEl (tm_ren S t)) (TEl (tm_ren S t')) (ccons x (cenv_shift sigma rho))
    (ccons x' (cenv_shift sigma rho')) (dcomp sigma delta).

(** Where [α] holds, the tube's decoding at [r] is the base's. *)
Lemma cteq_tube_base s : Semantics.sat (dcomp s delta) a ->
  cteq j (TEl t) (cenv_shift s rho) (dscons (dsubst (dcomp s delta) r) (dcomp s delta))
    (TEl b) (cenv_shift s rho) (dcomp s delta).
Proof.
  intros Hs; pose proof (cereg_shift s _ G) as Gs.
  apply teq_decode_urel; [exact Gs | exact Gs |].
  apply (proj1 (cper_univ_iff j (cenv_shift s rho) (dcomp s delta) _ _)).
  apply (cper_univ_move _ (cenv_shift s rho) (dscons (dsubst (dcomp s delta) r) (dcomp s delta))).
  exact (cper_r_eq _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs) (comp_eq_shift_eval s b rho delta G) (Htb s Hs)).
Qed.

(** Where [α] holds, the tube's decodings are equal along the line,
    at every later stage. *)
Lemma cteq_line s y : Semantics.sat (dcomp s delta) a ->
  cteq j (TEl t) (cenv_shift s rho) (dscons y (dcomp s delta))
    (TEl t') (cenv_shift s rho') (dscons y (dcomp s delta)).
Proof.
  intros Hs; apply teq_decode_urel; [apply cereg_shift, G | apply cereg_shift, G' |].
  exact (proj1 (cper_univ_iff _ _ _ _ _) (Ht s y Hs)).
Qed.

Lemma cteq_line_later s sigma y : Semantics.sat (dcomp s delta) a ->
  cteq j (TEl t) (cenv_shift sigma (cenv_shift s rho)) (dscons y (dcomp sigma (dcomp s delta)))
    (TEl t') (cenv_shift sigma (cenv_shift s rho')) (dscons y (dcomp sigma (dcomp s delta))).
Proof.
  intros Hs; assert (Q : seq (dscons y (dcomp (dcomp sigma s) delta)) (dscons y (dcomp sigma (dcomp s delta))))
    by exact (dscons_seq _ _ _ (dcomp_assoc sigma s delta)).
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
            (cereg_shift _ _ (cereg_shift _ _ G)) (cereg_shift _ _ (cereg_shift _ _ G'))
            (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) Q (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G')) Q _).
  exact (cteq_line _ _ (proj1 (sat_later_iff sigma s delta a) (sat_later sigma _ _ Hs))).
Qed.

Local Notation coeL s xs := (ceval (coe (TEl (tm_ren S t)) r' r (var 0)) (ccons xs (cenv_shift s rho)) (dcomp s delta)).
Local Notation coeR s xs' :=
  (ceval (coe (TEl (tm_ren S t')) r1' r1 (var 0)) (ccons xs' (cenv_shift s rho')) (dcomp s delta)).

(** Where [α] holds, the coercions along the tube's decodings of
    arguments related at the source are related at the base's decoding,
    and along a trivial direction the left one is related to the right
    argument. *)
Lemma cper_coe_tube s xs xs' : Semantics.sat (dcomp s delta) a ->
  cper (TEl t) (cenv_shift s rho) (dscons (dsubst (dcomp s delta) r') (dcomp s delta)) xs xs' ->
  cper (TEl b) (cenv_shift s rho) (dcomp s delta) (coeL s xs) (coeR s xs') /\
  (dsubst (dcomp s delta) r = dsubst (dcomp s delta) r' ->
   cper (TEl b) (cenv_shift s rho) (dcomp s delta) (coeL s xs) xs').
Proof.
  intros Hs Hx; destruct (cper_reg _ _ _ _ _ Hx) as (Rx & Rx').
  pose proof (cereg_shift s _ G) as Gs; pose proof (cereg_shift s _ G') as Gs'.
  pose proof (cereg_ccons _ _ Rx Gs) as Gc; pose proof (cereg_ccons _ _ Rx' Gs') as Gc'.
  assert (Ers : forall q q1, dsubst delta q = dsubst delta q1 -> dsubst (dcomp s delta) q = dsubst (dcomp s delta) q1)
    by (intros q q1 Eq; rewrite !dsubst_dcomp, Eq; reflexivity).
  assert (Tb : cteq j (TEl (tm_ren S t)) (ccons xs (cenv_shift s rho)) (dscons (dsubst (dcomp s delta) r) (dcomp s delta))
                 (TEl b) (cenv_shift s rho) (dcomp s delta))
    by exact (proj2 (cteq_ty_ren_l _ (TEl t) S _ _ _ _ _ Gc Gs) (cteq_tube_base s Hs)).
  assert (Tr : cteq j (TEl t) (cenv_shift s rho) (dscons (dsubst (dcomp s delta) r') (dcomp s delta))
                 (TEl (tm_ren S t)) (ccons xs (cenv_shift s rho)) (dscons (dsubst (dcomp s delta) r') (dcomp s delta))).
  { apply (proj2 (cteq_ty_ren_r _ (TEl t) _ _ (TEl t) S _ _ Gs Gc)).
    destruct (cteq_line s (dsubst (dcomp s delta) r') Hs) as (R0 & D0).
    exists R0; exact (teq_refl_lvl _ _ _ _ _ _ _ _ Gs Gs' D0). }
  assert (Hv : cper (TEl (tm_ren S t)) (ccons xs (cenv_shift s rho)) (dscons (dsubst (dcomp s delta) r') (dcomp s delta))
                 (ceval (var 0) (ccons xs (cenv_shift s rho)) (dcomp s delta))
                 (ceval (var 0) (ccons xs' (cenv_shift s rho')) (dcomp s delta))).
  { apply (cper_ccof _ _ _ xs xs' _ _ Gc (creg_eval _ _ _ Gc) (creg_eval _ _ _ Gc'));
      [exact (ccof_sym _ _ (ccof_var 0 _ _ Gc)) | exact (ccof_sym _ _ (ccof_var 0 _ _ Gc')) |].
    exact (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gs Gc Tr) Hx). }
  assert (HL : forall sigma y,
    cteq j (TEl (tm_ren S t)) (cenv_shift sigma (ccons xs (cenv_shift s rho))) (dscons y (dcomp sigma (dcomp s delta)))
      (TEl (tm_ren S t')) (cenv_shift sigma (ccons xs' (cenv_shift s rho'))) (dscons y (dcomp sigma (dcomp s delta)))).
  { intros sigma y.
    apply (proj2 (cteq_ty_ren_l _ (TEl t) S _ _ _ _ _ (cereg_shift _ _ Gc) (cereg_shift _ _ Gc'))).
    apply (proj2 (cteq_ty_ren_r _ (TEl t) _ _ (TEl t') S _ _ (cereg_shift _ _ Gs) (cereg_shift _ _ Gc'))).
    exact (cteq_line_later s sigma y Hs). }
  destruct (K s xs xs' Rx Rx' Hs r' r1' r r1 cbot cbot abort abort (var 0) (var 0) (Ers _ _ Er') (Ers _ _ Er)
              (fun _ => iff_refl _) HL Hv ltac:(intros ? ? F; discriminate F) ltac:(intros ? F; discriminate F))
    as (K1 & _ & K3).
  split.
  - exact (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gc Gs Tb) K1).
  - intros Ed; apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gc Gs Tb)).
    apply (cper_ccof _ _ _ _ _ _ _ Gc (creg_eval _ _ _ Gc) Rx' (ccof_refl _) (ccof_var 0 _ (dcomp s delta) Gc')).
    exact (K3 (eq_sym Ed)).
Qed.

(** Along a trivial direction, the function of each equivalence,
    applied to an argument related at the part, is related to the
    right argument at the base's decoding. *)
Lemma cper_com_u_fun_id x x' : dsubst delta r = dsubst delta r' ->
  cper (TEl P) rho delta x x' ->
  cper (TEl b) rho delta (capp (cfst (ceval F rho delta)) x) x' /\
  cper (TEl b) rho delta (capp (cfst (ceval F' rho' delta)) x') x'.
Proof.
  intros Ed Hx; destruct (cper_reg _ _ _ _ _ Hx) as (Rx & Rx').
  assert (TP : cteq j (TEl P) rho delta (TEl b) rho delta).
  { apply teq_decode_urel; [exact G | exact G |].
    apply (proj1 (cper_univ_iff j rho delta _ _)), (cper_univ_move _ rho (dscons (dsubst delta r') delta)).
    pose proof (cper_com_u_refl j r r' a t b b' rho rho' delta G G' Hb Htb Ed) as H1.
    apply (cper_ccof _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G') (ccof_com_u_part j r r' a t b rho delta G (or_intror Ed)) (ccof_refl _)) in H1.
    apply (cper_univ_move _ _ _ rho (dscons (dsubst delta r') delta)) in Hb.
    exact (cper_trans _ _ _ _ _ _ G H1 (cper_sym _ _ _ _ _ G Hb)). }
  pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G G TP) Hx) as Hxb.
  pose proof (cper_refl _ _ _ _ _ G (cper_sym _ _ _ _ _ G Hxb)) as Hxx.
  assert (Eds : forall sigma, dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r')
    by (intros sigma; rewrite !dsubst_dcomp, Ed; reflexivity).
  assert (Hc : forall sigma, Semantics.sat (dcomp sigma delta) a ->
    cper (TEl b) (cenv_shift sigma rho) (dcomp sigma delta) (coeL sigma (comp_shift sigma x)) (comp_shift sigma x') /\
    cper (TEl b) (cenv_shift sigma rho) (dcomp sigma delta) (coeR sigma (comp_shift sigma x')) (comp_shift sigma x')).
  { intros sigma Hs; pose proof (cereg_shift sigma _ G) as Gs.
    assert (Hxs : cper (TEl t) (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r') (dcomp sigma delta))
                    (comp_shift sigma x) (comp_shift sigma x')).
    { pose proof (cteq_tube_base sigma Hs) as T; rewrite Eds in T.
      apply (proj2 (cper_teq _ _ _ _ _ _ _ _ _ Gs Gs T)).
      exact (cper_shift _ _ _ _ _ sigma G Hxb). }
    destruct (cper_coe_tube sigma _ _ Hs Hxs) as (C1 & C3); pose proof (C3 (Eds sigma)) as C2.
    split; [exact C2 |].
    exact (cper_trans _ _ _ _ _ _ Gs (cper_sym _ _ _ _ _ Gs C1) C2). }
  split.
  - apply (cper_app_fst_split _ _ _ _ _ _ _ _ _ _ G G Rx Hxx).
    + intros sigma Hs; pose proof (cereg_shift sigma _ G) as Gs.
      refine (cper_ccof _ _ _ _ _ _ _ Gs (creg_shift _ _ (creg_app _ _ (creg_fst _ (creg_eval _ _ _ G)) Rx))
                (creg_shift _ _ Rx') (ccof_sym _ _ (ccof_trans _ _ _ (ccof_app_fst_shift _ _ _ _ _ G Rx)
                   (ccof_app_fst_pair_lam _ _ _ _ _ Gs (creg_shift _ _ Rx)))) (ccof_refl _) _).
      exact (proj1 (Hc sigma (entails_nil_sat _ _ Hs))).
    + intros sigma _; apply (cper_shift _ _ _ _ _ sigma G).
      exact (cper_ccof _ _ _ _ _ _ _ G (creg_app _ _ (creg_fst _ (creg_eval _ _ _ G)) Rx) Rx'
               (ccof_sym _ _ (ccof_app_fst_id_equiv _ _ _ _ G Rx)) (ccof_refl _) Hxb).
  - apply (cper_app_fst_split _ _ _ _ _ _ _ _ _ _ G G' Rx' Hxx).
    + intros sigma Hs; pose proof (cereg_shift sigma _ G) as Gs; pose proof (cereg_shift sigma _ G') as Gs'.
      refine (cper_ccof _ _ _ _ _ _ _ Gs (creg_shift _ _ (creg_app _ _ (creg_fst _ (creg_eval _ _ _ G')) Rx'))
                (creg_shift _ _ Rx') (ccof_sym _ _ (ccof_trans _ _ _ (ccof_app_fst_shift _ _ _ _ _ G' Rx')
                   (ccof_app_fst_pair_lam _ _ _ _ _ Gs' (creg_shift _ _ Rx')))) (ccof_refl _) _).
      exact (proj2 (Hc sigma (proj2 (Ea sigma) (entails_nil_sat _ _ Hs)))).
    + intros sigma _; apply (cper_shift _ _ _ _ _ sigma G).
      exact (cper_ccof _ _ _ _ _ _ _ G (creg_app _ _ (creg_fst _ (creg_eval _ _ _ G')) Rx') Rx'
               (ccof_sym _ _ (ccof_app_fst_id_equiv _ _ _ _ G' Rx')) (ccof_refl _) Hxx).
Qed.

(** So along a trivial direction the functions of the two
    equivalences, applied to arguments related at the part, are
    related at the base's decoding. *)
Lemma cper_com_u_fun_refl x x' : dsubst delta r = dsubst delta r' ->
  cper (TEl P) rho delta x x' ->
  cper (TEl b) rho delta (capp (cfst (ceval F rho delta)) x) (capp (cfst (ceval F' rho' delta)) x').
Proof.
  intros Ed Hx; destruct (cper_com_u_fun_id x x' Ed Hx) as (H1 & H2).
  exact (cper_trans _ _ _ _ _ _ G H1 (cper_sym _ _ _ _ _ G H2)).
Qed.

(** Where [α] holds, the function of each equivalence, applied, is
    the coercion of its argument along the tube's decodings. *)
Lemma ccof_com_u_fun_on q q1 c t0 b0 E x : cereg E -> creg x -> Semantics.sat delta c ->
  ccof (capp (cfst (ceval (tsplit c (pair (coe_fun t0 q1 q) (coe_is_equiv t0 q q1)) (ceq q q1)
                             (id_equiv (TEl b0))) E delta)) x)
    (ceval (coe (TEl (tm_ren S t0)) q1 q (var 0)) (ccons x E) delta).
Proof.
  intros GE Rx Hc; pose proof (creg_eval (tsplit c (pair (coe_fun t0 q1 q) (coe_is_equiv t0 q q1)) (ceq q q1)
                                            (id_equiv (TEl b0))) _ delta GE) as RF.
  refine (ccof_trans _ _ _ (ccof_app _ _ _ _ (creg_fst _ RF) (creg_fst _ (creg_eval _ _ _ GE)) Rx Rx
            (ccof_fst _ _ RF (creg_eval _ _ _ GE) (ccof_split_l _ _ _ _ E delta GE (sat_entails_nil _ _ Hc)))
            (ccof_refl _)) _).
  exact (ccof_app_fst_pair_lam _ _ _ _ _ GE Rx).
Qed.

(** Where [α] holds, the functions of the two equivalences, applied to
    arguments related at the part, are related at the base's
    decoding. *)
Lemma cper_com_u_fun_tube x x' : Semantics.sat delta a ->
  cper (TEl P) rho delta x x' ->
  cper (TEl b) rho delta (capp (cfst (ceval F rho delta)) x) (capp (cfst (ceval F' rho' delta)) x').
Proof.
  intros Ha Hx; destruct (cper_reg _ _ _ _ _ Hx) as (Rx & Rx').
  pose proof (sat_later dvar _ _ Ha) as Ha0; pose proof (cereg_shift dvar _ G) as G0.
  assert (Ha' : Semantics.sat delta a')
    by exact (proj1 (Semantics.sat_ext _ _ a' (dcomp_id_l delta)) (proj1 (Ea dvar) Ha0)).
  assert (Hx0 : cper (TEl t) (cenv_shift dvar rho) (dscons (dsubst (dcomp dvar delta) r') (dcomp dvar delta)) x x').
  { assert (T : cper (TU j) rho delta (ceval P rho delta) (ctube t rho delta dvar (dsubst (dcomp dvar delta) r'))).
    { pose proof (cper_refl _ _ _ _ _ G0 (Ht dvar (dsubst (dcomp dvar delta) r') Ha0)) as T0.
      pose proof (cper_univ_dsubst1 j r' t rho delta G _ _ _ dvar T0) as T1.
      apply cper_sym in T1; [| exact G0].
      apply (cper_univ_move _ (cenv_shift dvar rho) (dscons (dsubst (dcomp dvar delta) r') (dcomp dvar delta))).
      refine (cper_ccof _ _ _ _ _ _ _ G0 (creg_eval _ _ _ G) (creg_eval _ _ _ G0) _ (ccof_refl _) T1).
      exact (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_shift_dvar _ (creg_eval _ _ _ G)))
               (ccof_sym _ _ (ccof_split_l _ _ _ _ rho delta G (sat_entails_nil _ _ Ha)))). }
    apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G G0
                    (teq_decode_urel _ _ _ _ _ _ _ G G0 (proj1 (cper_univ_iff _ _ _ _ _) T)))).
    exact Hx. }
  destruct (cper_coe_tube dvar x x' Ha0 Hx0) as (C1 & _).
  pose proof (cper_move _ _ _ rho delta _ _ (ceval (coe (TEl (tm_ren S t)) r' r (var 0)) (ccons x rho) delta)
    (ceval (coe (TEl (tm_ren S t')) r1' r1 (var 0)) (ccons x' rho') delta) G0 G (ceenv_shift_dvar _ G)
    (dcomp_id_l delta)
    (comp_eq_eval _ _ _ _ _ (ceenv_ccons _ _ _ _ (comp_eq_refl _) (ceenv_shift_dvar _ G)) (dcomp_id_l delta))
    (comp_eq_eval _ _ _ _ _ (ceenv_ccons _ _ _ _ (comp_eq_refl _) (ceenv_shift_dvar _ G')) (dcomp_id_l delta))
    (creg_eval _ _ _ (cereg_ccons _ _ Rx G)) (creg_eval _ _ _ (cereg_ccons _ _ Rx' G')) C1) as C.
  exact (cper_ccof _ _ _ _ _ _ _ G (creg_app _ _ (creg_fst _ (creg_eval _ _ _ G)) Rx)
           (creg_app _ _ (creg_fst _ (creg_eval _ _ _ G')) Rx')
           (ccof_sym _ _ (ccof_com_u_fun_on _ _ _ _ _ _ _ G Rx Ha))
           (ccof_sym _ _ (ccof_com_u_fun_on _ _ _ _ _ _ _ G' Rx' Ha')) C).
Qed.

(** Where the cofibration of [com_u] holds, the functions of the two
    equivalences, applied to arguments related at the part, are
    related at the base's decoding: the clause of [teq_glue] at the
    equivalence. *)
Theorem cper_com_u_fun x x' : Semantics.sat delta (cor a (ceq r r')) ->
  cper (TEl P) rho delta x x' ->
  cper (TEl b) rho delta (capp (cfst (ceval F rho delta)) x) (capp (cfst (ceval F' rho' delta)) x').
Proof. intros [Ha | Ed]; [apply cper_com_u_fun_tube, Ha | apply cper_com_u_fun_refl, Ed]. Qed.

End Fun.
