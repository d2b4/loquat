(** The rule [E_s1ind_com] of C4's Typing.v in the completeness model
    at the stuck stages: where the scrutinee [com TS1 r r' a t u] reads
    a stuck composition, the evaluation of [s1ind_comt]
    (S1indReadings.v) that the [s1ind] reads there is related to the
    rule's right side [s1ind_com] shifted there ([s1t_stuck]), the
    premise of NbeS1indGlue.v's [cper_s1ind_hcom] at those stages. At
    the stage, NbeS1indTermCom.v's [s1t_com_at] relates the evaluation
    to the term composition, which is the right side read past the four
    entries of [cs1envp] (NbeS1indTermSyntax.v's [s1t_com_term]), and
    NbeS1indComEnd.v's [s1v_com_end] moves the relation from the line's
    end to the motive at the scrutinee ([s1t_stuck_end]). The premises
    of [s1t_com_at] come from the scrutinee's two readings, related by
    the rule's premise on it, stuck at the same stage
    (NbeKanS1Read.v's [s1_chcom]): the term side's tube and base taken
    as those of the other reading, moved to its evaluations of the
    terms by NbeKanS1Read.v's [s1_c1_hbase] ([s1t_parts]) and
    [s1_c1_htube] ([s1t_tubes]).

    Source: Written here, following C3's NbeS1indTermStuck.v (CartesianCircle),
    unchanged but for C4's relation at the circle, [s1per], whose clauses
    move along cofinal monotone computations by [s1per_move]
    (part (n3d8d4b4e) of C4's Norm, docs/plans/c4-norm.md).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeS1indTermCom,
    CartesianUniverses.NbeS1indTermSyntax,
    CartesianUniverses.NbeS1indComEnd, CartesianUniverses.NbeKanS1Read,
    CartesianUniverses.NbeKanFill, CartesianUniverses.NbeFillS1,
    CartesianUniverses.NbeS1indInst, CartesianUniverses.NbeSimClo,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.NbeSemS1,
    CartesianUniverses.NbeCperStat, CartesianUniverses.NbeSemEquiv,
    CartesianUniverses.NbeRegular, CartesianUniverses.NbeNeApp,
    CartesianUniverses.NbeSbS1, CartesianUniverses.SyntaxLaws,
    CartesianInterval.Instances, CartesianInterval.Semantics,
    CartesianInterval.StageDecisions.

    License: MIT. *)

From Loquat.CartesianInterval Require Instances Semantics StageDecisions.
From Loquat.CartesianUniverses Require Export NbeS1indTermCom NbeS1indTermSyntax NbeS1indComEnd.
From Loquat.CartesianUniverses Require Import NbeKanS1Read NbeKanFill NbeFillS1 NbeS1indInst NbeSimClo NbeSubstWk NbeSemS1 NbeCperStat
  NbeSemEquiv NbeRegular NbeNeApp NbeSbS1 SyntaxLaws.

Section TermStuck.

(** The premises of [T_s1ind] in the model that [s1t_com_at] reads,
    the scrutinee related to itself, two substitutions related at a
    stage, and a later stage [s]. *)
Variables (phi : list cof) (Gamma : list ty) (C : ty) (b l : tm) (r r' : dim) (a : cof) (t u : tm).
Hypotheses (HC : csv phi (TS1 :: Gamma) C C) (KC : ckanv phi (TS1 :: Gamma) C C)
  (Hb : csem_tm_eq phi Gamma b b (s1vbase C))
  (Hp : csem_tm_eq phi Gamma (plam l) (plam l) (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) b b))
  (Hx : csem_has_ty phi Gamma (com TS1 r r' a t u) TS1).
Variables (delta : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').

Variables (s : stage) (a1 : cof).

(** The stage [s] after [δ], the scrutinee's two readings and the
    branches there, and the environments of [s1ind_comt] on each side,
    the other side's tube taken from its own reading. *)
Local Notation sg := (dcomp s dvar).
Local Notation d := (dcomp (dcomp s dvar) delta).
Local Notation X := (comp_shift sg (ceval (tm_subst tau (com TS1 r r' a t u)) rho delta)).
Local Notation X' := (comp_shift sg (ceval (tm_subst tau' (com TS1 r r' a t u)) rho' delta)).
Local Notation wb := (comp_shift sg (ceval (tm_subst tau b) rho delta)).
Local Notation wl := (comp_shift sg (ceval (tm_subst tau (plam l)) rho delta)).
Local Notation wb' := (comp_shift sg (ceval (tm_subst tau' b) rho' delta)).
Local Notation wl' := (comp_shift sg (ceval (tm_subst tau' (plam l)) rho' delta)).
Local Notation B' := (comp_shift sg (ceval (tm_subst tau' u) rho' delta)).
Local Notation env := (cs1env X wb wl (cenv_shift sg rho)).
Local Notation env' := (cs1envp (chtube X') B' wb' wl' (cenv_shift sg rho')).

(** The stage is off a trivial direction and the cofibration, and the
    first reading is stuck there with the cofibration [a1]. *)
Hypotheses (Er : dsubst d r <> dsubst d r') (Ea : ~ Semantics.sat d a)
  (H1 : chcom X (dsubst d r) (dsubst d r') a1).

(** The other reading is stuck there too. *)
Lemma s1t_chcom_r : chcom X' (dsubst d r) (dsubst d r') (csubst d a).
Proof. cbn [tm_subst ty_subst]; exact (s1_chcom _ _ _ _ _ _ _ _ Er Ea). Qed.

Let PX : cper TS1 (cenv_shift sg rho) d X X'.
Proof. apply cper_shift; [exact G | exact (proj2 Hx _ _ _ _ _ Hs G G' E)]. Qed.
Let RX : creg X. Proof. apply creg_shift, creg_eval, G. Qed.
Let RX' : creg X'. Proof. apply creg_shift, creg_eval, G'. Qed.
Let HG : csem_ctx phi Gamma. Proof. exact (proj1 (proj1 (csv_id _ _ _ _ HC))). Qed.

Let S0 : s1per X X'.
Proof.
  assert (GR : cereg (cenv_shift sg rho)) by apply cereg_shift, G.
  destruct (proj1 (cper_s1_iff _ _ _ _ GR) PX) as (_ & _ & P).
  exact (s1per_ext _ _ (P dvar) _ _ (comp_eq_shift_dvar _ RX) (comp_eq_shift_dvar _ RX')).
Qed.

(** * The premises of [s1t_com_at] *)

(** The scrutinee's parts against the other side's: its tube, and its
    base read from [u]. *)
Lemma s1t_parts : s1parts X (dsubst d r) a1 (chtube X') B' (csubst d a).
Proof.
  pose proof (s1parts_s1per _ _ _ _ _ _ S0 H1 s1t_chcom_r) as (Q1 & Q2 & Q3 & Q4).
  split; [exact Q1 | split; [exact Q2 | split; [| exact Q4]]].
  intros k; assert (Rb' : creg (ceval (tm_subst tau' u) rho' delta)) by apply creg_eval, G'.
  assert (MX : cmono X) by (apply cmono_shift, cmono_eval, cereg_mono, G).
  assert (MB' : cmono B') by (apply cmono_shift, cmono_eval, cereg_mono, G').
  refine (s1per_move _ _ _ _ (cmono_shift k _ (proj2 (cmono_tube_base _ MX))) (cmono_shift k _ MB')
    (c1cof_comp_eq _ _ (comp_eq_refl _)) _ (Q3 k)).
  refine (c1cof_trans _ _ _ (s1_c1_hbase r r' a (tm_subst (dlift tau') t) (tm_subst tau' u) rho' delta G' sg
    Er Ea k) _).
  apply c1cof_comp_eq, comp_eq_sym, comp_eq_shift_comp, Rb'.
Qed.

Local Notation xt := (tm_ren (fun k => 4 + k) (tm_dsubst (dup d) (tm_subst (dlift tau') t))).

(** The scrutinee's tube against the term side's, the tube [t] read
    past the four entries, where the cofibration holds. *)
Lemma s1t_tubes s0 y : Semantics.sat (dcomp s0 dvar) a1 ->
  cper TS1 (cenv_shift s0 env) (dscons y (dcomp s0 dvar)) (ctube (papp (var 1) (dvar 0)) env dvar s0 y)
    (ctube xt env' dvar s0 y).
Proof.
  intros Ha.
  assert (GR : cereg (cenv_shift sg rho)) by apply cereg_shift, G.
  assert (GR' : cereg (cenv_shift sg rho')) by apply cereg_shift, G'.
  assert (Rt : creg (chtube X)) by exact (proj1 (creg_tube_base _ RX)).
  assert (Ru : creg (chbase X)) by exact (proj2 (creg_tube_base _ RX)).
  assert (Rb : creg wb) by (apply creg_shift, creg_eval, G).
  assert (Rl : creg wl) by (apply creg_shift, creg_eval, G).
  assert (GE : cereg (cenv_shift s0 env)) by (apply cereg_shift, cereg_cs1env; assumption).
  assert (Rt' : forall s1 x, creg (ctube (tm_subst (dlift tau') t) rho' delta s1 x))
    by (intros; apply creg_eval, cereg_shift, G').
  assert (P : cper TS1 (cenv_shift s0 env) (dscons y (dcomp s0 dvar)) (ctube (papp (var 1) (dvar 0)) env dvar s0 y)
    (ctube (tm_subst (dlift tau') t) rho' delta (dcomp s0 sg) y)).
  { apply (proj2 (cper_s1_iff _ _ _ _ GE)); split; [apply creg_eval, GE | split; [apply Rt' |]]; intros k.
    assert (Hk : Semantics.sat (dcomp k s0) a1)
      by (refine (proj1 (Semantics.sat_ext _ _ _ _) (StageDecisions.sat_later k _ _ Ha)); intros n; reflexivity).
    pose proof s1t_parts as (_ & Q2 & _).
    refine (s1per_move _ _ _ _ _ _ (c1cof_tube_cs1envp _ _ _ _ _ s0 y k Rt Ru Rb Rl GR) _ (Q2 _ (dsubst k y) Hk)).
    - apply cmono_shift, cmono_eval, cereg_mono, GE.
    - apply cmono_shift, cmono_eval, cereg_mono, cereg_shift, G'.
    - refine (c1cof_trans _ _ _ (s1_c1_htube r r' a (tm_subst (dlift tau') t) (tm_subst tau' u) rho' delta G' sg
        Er Ea (dcomp k s0) (dsubst k y)) _).
      apply c1cof_comp_eq, comp_eq_sym; eapply comp_eq_trans; [apply ctube_shift, G' |].
      intros m s2; apply rrel_req, (ctube_seq _ _ _ _ _ _ m G' (seq_sym _ _ (dcomp_assoc _ _ _)) s2 s2 (seq_refl _)). }
  apply (cper_r_eq _ _ _ _ _ (ceval (tm_subst (dlift tau') t) (cenv_shift s0 (cenv_shift sg rho'))
    (dscons y (dcomp s0 d))) GE) in P;
    [| apply creg_eval, cereg_shift, GR' |].
  2: { unfold ctube; apply comp_eq_eval; [apply ceenv_sym, ceenv_shift_comp, G' |].
       intros [| n]; [reflexivity |]; unfold dcomp; cbn; rewrite ?dsubst_comp; reflexivity. }
  destruct (cper_reg _ _ _ _ _ P) as (Rc & _).
  refine (cper_csim _ _ _ _ _ _ _ GE Rc _ (csim_refl _) _ P).
  - apply creg_eval, cereg_shift, cereg_cs1envp; [apply (proj1 (creg_tube_base _ RX')) | ..];
      [apply creg_shift, creg_eval, G'.. | exact GR'].
  - unfold ctube; apply csim_eval; intros m; exists (fun j => 4 + j), (dup d).
    split; [reflexivity | split; [| intros k; apply vsim_refl]].
    intros [| n]; [reflexivity |]; unfold dcomp, dup; cbn; rewrite ?dsubst_comp; reflexivity.
Qed.

(** * At the stuck stage *)

(** The evaluation of [s1ind_comt] at the stage, related to the right
    side shifted there at the motive at the scrutinee. *)
Lemma s1t_stuck_end :
  cper (ty_subst (scons (tm_subst tau (com TS1 r r' a t u)) tau) C) (cenv_shift sg rho) d
    (ceval (s1ind_comt (ty_dsubst d (ty_subst (up tau) C)) (dsubst d r) (dsubst d r') a1) env dvar)
    (comp_shift sg (ceval (tm_subst tau' (KanEquations.s1ind_com C b l r r' a t u)) rho' delta)).
Proof.
  assert (RT' : creg (chtube X')) by exact (proj1 (creg_tube_base _ RX')).
  assert (E1 : cereg env)
    by (apply cereg_cs1env; first [exact RX | apply cereg_shift, G | apply creg_shift, creg_eval, G]).
  assert (E1' : cereg env')
    by (apply cereg_cs1envp; first [exact RT' | apply cereg_shift, G' | apply creg_shift, creg_eval, G']).
  assert (GR' : cereg (cenv_shift sg rho')) by apply cereg_shift, G'.
  assert (Q : seq (dcomp dvar dvar) dvar) by (intros n; reflexivity).
  assert (Qe : forall z, seq (dscons (dsubst (dcomp dvar dvar) z) (dcomp dvar dvar)) (dscons (dsubst dvar z) dvar))
    by (intros z [| n]; [apply dsubst_seq, Q | reflexivity]).
  pose proof (s1t_com_at phi Gamma delta sg tau tau' rho rho' HG Hs G G' E C C b b l l u t HC KC Hb Hp X (chtube X')
    (dsubst d r) (dsubst d r') a1 (csubst d a) RX RT' s1t_parts s1t_tubes dvar) as P.
  cbv zeta in P; destruct P as (P & _).
  rewrite <- (s1t_com_term delta sg tau' C b l u t r r' a) in P.
  apply (cper_move _ _ _ _ _ _ _ _ _ (cereg_shift _ _ E1) E1 (ceenv_shift_dvar _ E1) (Qe _)
    (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ E1) Q) (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ E1') Q)
    (creg_eval _ _ _ E1) (creg_eval _ _ _ E1')) in P.
  apply (s1v_com_end phi Gamma delta sg tau tau' rho rho' HG Hs G G' E C C HC _ _ wb wl
    (creg_shift _ _ (creg_eval _ _ _ G)) (creg_shift _ _ (creg_eval _ _ _ G)) _ _ _ PX H1) in P.
  refine (cper_r_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_shift _ _ (creg_eval _ _ _ G'))
    (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G')) _).
  destruct (cper_reg _ _ _ _ _ P) as (Rc & _).
  refine (cper_csim_r _ _ _ _ _ _ _ (cereg_shift _ _ G) Rc (creg_eval _ _ _ GR') (csim_refl _) _ P).
  apply csim_eval; intros m; exists (fun j => 4 + j), d.
  split; [reflexivity | split; [intros n; unfold dcomp; apply dsubst_id | intros k; apply vsim_refl]].
Qed.

End TermStuck.

(** [s1t_stuck_end] at the later stage [s] of [cper_s1ind_hcom], the
    scrutinee read at [δ] and its dimensions and cofibration read
    there. *)
Theorem s1t_stuck phi Gamma C b l r r' a t u :
  csv phi (TS1 :: Gamma) C C -> ckanv phi (TS1 :: Gamma) C C ->
  csem_tm_eq phi Gamma b b (s1vbase C) ->
  csem_tm_eq phi Gamma (plam l) (plam l) (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) b b) ->
  csem_has_ty phi Gamma (com TS1 r r' a t u) TS1 ->
  forall delta tau rho tau' rho', Instances.sat delta phi -> cereg rho -> cereg rho' ->
  csub_per Gamma delta tau rho tau' rho' -> forall s a1,
  dsubst s (dsubst (dcomp dvar delta) r) <> dsubst s (dsubst (dcomp dvar delta) r') ->
  ~ Semantics.sat s (csubst (dcomp dvar delta) a) ->
  chcom (comp_shift (dcomp s dvar) (ceval (tm_subst tau (com TS1 r r' a t u)) rho delta))
    (dsubst s (dsubst (dcomp dvar delta) r)) (dsubst s (dsubst (dcomp dvar delta) r')) a1 ->
  cper (ty_subst (scons (tm_subst tau (com TS1 r r' a t u)) tau) C) (cenv_shift s rho) (dcomp s delta)
    (ceval (s1ind_comt (ty_dsubst (dcomp (dcomp s dvar) delta) (ty_subst (up tau) C))
       (dsubst s (dsubst (dcomp dvar delta) r)) (dsubst s (dsubst (dcomp dvar delta) r')) a1)
       (cs1env (comp_shift (dcomp s dvar) (ceval (tm_subst tau (com TS1 r r' a t u)) rho delta))
          (comp_shift (dcomp s dvar) (ceval (tm_subst tau b) rho delta))
          (comp_shift (dcomp s dvar) (ceval (tm_subst tau (plam l)) rho delta)) (cenv_shift (dcomp s dvar) rho))
       dvar)
    (comp_shift s (ceval (tm_subst tau' (KanEquations.s1ind_com C b l r r' a t u)) rho' delta)).
Proof.
  intros HC KC Hb Hp Hx delta tau rho tau' rho' Hs G G' E s a1 Er Ea H1.
  assert (Q : forall z, dsubst (dcomp (dcomp s dvar) delta) z = dsubst s (dsubst (dcomp dvar delta) z))
    by (intros z; rewrite !dsubst_dcomp; reflexivity).
  rewrite <- !Q in Er, H1 |- *; rewrite Semantics.sat_csubst_dcomp in Ea.
  pose proof (s1t_stuck_end phi Gamma C b l r r' a t u HC KC Hb Hp Hx delta tau tau' rho rho' Hs G G' E s a1
    Er Ea H1) as P.
  assert (RD : creg (ceval (tm_subst tau' (KanEquations.s1ind_com C b l r r' a t u)) rho' delta)) by apply creg_eval, G'.
  destruct (cper_reg _ _ _ _ _ P) as (Rc & _).
  refine (cper_move _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G) _ _ (comp_eq_refl _)
    (comp_eq_shift_seq _ _ _ RD (fun n => eq_refl)) Rc (creg_shift _ _ RD) P).
  - eapply ceenv_trans; [apply ceenv_sym, ceenv_shift_comp, G | apply ceenv_shift, ceenv_shift_dvar, G].
  - intros n; reflexivity.
Qed.
