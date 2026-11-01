(** The semantic rules of [s1ind] in C4's completeness model
    (NbeSemJudg.v states the judgments; C4's Norm, part (n3d8d4b3),
    docs/plans/c4-norm.md): the computation rules at [base] and at
    [loop]. At [base] the scrutinee reads [base] at a fuel uniform in
    the stage, so [s1ind] reads its branch at [base] and is cofinal
    with it ([ccof_s1ind_base]). At [loop] at [r], with the premises of
    [T_s1ind] in the model, the [s1ind] is glued at a stage sending [r]
    to a variable [j] to the branch at [loop] applied at [j]
    (NbeNeS1ind.v's [cper_s1ind_shift_loop]), which is its instance at
    [r] up to the fuel ([s1ind_loop_at_var]); at one sending [r] to an
    endpoint, to its branch at [base], which the boundary of the branch
    at [loop] relates to that branch's instance there
    ([s1ind_loop_at_end]).

    Source: Written here, following C3's NbeSemS1ind.v
    (CartesianCircle), its lemmas named above, after C3's NbeSemIf.v,
    whose computation rules of [if] it restates for [s1ind] at [base],
    and C3's NbeSemS1indLoop.v, whose readings at [loop] it relates to
    the branch's instance as NbeSemPathLam.v's [csem_path_beta] relates
    a path abstraction applied; the rules [E_s1ind_base] and
    [E_s1ind_loop] of C3's Typing.v, after Sterling and Angiuli, arXiv
    2101.11479v2, Fig. 11 (p. 21), where [ind_S1] at [base] is its
    branch there and at [loop(i)] its branch at [loop] applied at [i].
    Departures, as in C4's NbeSemIf.v: the motive's level is taken from
    its judgment before the stages (NbeSemMotive.v's [csem_ty_lvl]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Instances, CartesianInterval.Stages,
    CartesianUniverses.NbeSemS1indLoop, CartesianUniverses.NbeSemS1,
    CartesianUniverses.NbeSemPi, CartesianUniverses.NbePlam,
    CartesianUniverses.NbeNeApp, CartesianUniverses.NbeExtReadings,
    CartesianUniverses.NbeSimClo, CartesianUniverses.EvalSimilar,
    CartesianUniverses.SubstLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianInterval Require Instances Stages.
From Loquat.CartesianUniverses Require Export NbeSemS1indLoop.
From Loquat.CartesianUniverses Require Import NbeSemS1 NbeSemPi NbePlam NbeNeApp NbeExtReadings NbeSimClo
  EvalSimilar SubstLaws.

(** * The computation rule at [base] *)

(** At [base] the fuel is uniform in the stage, so [s1ind] is cofinal
    with its branch at [base]. *)
Lemma ccof_s1ind_base C b l rho delta : cereg rho ->
  ccof (ceval (s1ind C b l tbase) rho delta) (ceval b rho delta).
Proof.
  intros G; destruct (creg_eval b _ delta G) as (_ & R).
  assert (E : forall n sigma, ceval (s1ind C b l tbase) rho delta (S (S n)) sigma
                = eval (S n) b (cat rho (S (S n))) delta (dcomp dvar sigma))
    by (intros n sigma; reflexivity).
  split; intros m; exists (S (S m)); intros sigma.
  - eapply rle_trans; [apply (cmono_eval _ _ _ (cereg_mono _ G) m (S (S m))); lia |].
    rewrite E; eapply rle_trans; [apply (eval_le (S m) (S (S m))); [lia | apply env_le_refl] |].
    apply (proj1 (rrel_req _ _ (R (S (S m)) _ _ (Stages.dcomp_id_l sigma)))).
  - rewrite E; eapply rle_trans; [apply (proj2 (rrel_req _ _ (R m _ _ (Stages.dcomp_id_l sigma)))) |].
    apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

(** [E_s1ind_base]: [s1ind] at [base] is its branch at [base]. *)
Theorem csem_s1ind_base phi Gamma C b l :
  csem_has_ty phi Gamma (s1ind C b l tbase) (ty_subst1 tbase C) ->
  csem_tm_eq phi Gamma (s1ind C b l tbase) b (ty_subst1 tbase C).
Proof.
  intros (HA & H); split; [exact HA |]; intros delta tau rho tau' rho' Hs G G' E.
  pose proof (H _ _ _ _ _ Hs G G' E) as H1; revert H1; cbn [tm_subst]; intros H1.
  refine (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G') _ H1).
  apply ccof_s1ind_base, G'.
Qed.

(** * The computation rule at [loop] *)

Section Loop.

(** The premises of [T_s1ind] in the model, at the scrutinee [loop]
    at [r], the motive at the level [lC], and two substitutions
    related at a stage. *)
Variables (phi : list cof) (Gamma : list ty) (C : ty) (b l : tm) (r : dim) (lC : nat).
Hypotheses (HCl : csem_ty_lvl phi (TS1 :: Gamma) lC C C)
  (HCd : csem_wf_ty (cshift_ctx phi) (TS1 :: dshift_ctx Gamma) (ty_dshift C))
  (Hb : csem_has_ty phi Gamma b (ty_subst1 tbase C))
  (Hl : csem_has_ty (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)))
  (Hl0 : csem_tm_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C))
  (Hl1 : csem_tm_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C)).

Let Hx : csem_has_ty phi Gamma (tloop r) TS1.
Proof. exact (csem_loop_r _ _ r (proj1 (proj1 Hb))). Qed.

Variables (delta : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').

Local Notation A := (ty_subst (scons (tloop r) tau) C).
Local Notation X := (ceval (tloop r) rho delta).
Local Notation c := (ceval (s1ind (ty_subst (up tau) C) (tm_subst tau b) (tm_subst (dlift tau) l) (tloop r))
                       rho delta).
Local Notation W := (ceval (plam (tm_subst (dlift tau) l)) rho delta).
Local Notation W' := (ceval (plam (tm_subst (dlift tau') l)) rho' delta).

(** A term's instances at two dimensions that agree at the stage are
    related alike. *)
Lemma cper_dsubst1_r Y rho0 delta0 c0 u e : cereg rho0 -> creg c0 -> dsubst delta e = dsubst delta r ->
  cper Y rho0 delta0 c0 (ceval (tm_dsubst1 e u) rho' delta) ->
  cper Y rho0 delta0 c0 (ceval (tm_dsubst1 r u) rho' delta).
Proof.
  intros G0 Rc He P; unfold tm_dsubst1 in *.
  refine (cper_r_sim _ _ _ _ _ _ G0 (creg_eval _ _ _ G') (fun m => eval_dsubst_sim m u _ _ _) _).
  refine (cper_r_eq _ _ _ _ _ _ G0 (creg_eval _ _ _ G')
    (comp_eq_eval u rho' rho' (dcomp delta (dscons e dvar)) _ (ceenv_refl _) _) _).
  - intros n; rewrite <- (Stages.seq_dsubst1 delta r n), <- (Stages.seq_dsubst1 delta e n), He; reflexivity.
  - exact (cper_csim_r _ _ _ _ _ _ _ G0 Rc (creg_eval _ _ _ G') (csim_refl _)
      (fun m => eval_dsubst_sim m u _ _ _) P).
Qed.

(** The scrutinee reads [loop] at [r]'s instance at every stage. *)
Lemma s1ind_loop_crnf s : crnf (comp_shift s (comp_shift dvar X)) (s1nf (dsubst s (dsubst delta r))).
Proof.
  apply (crnf_ext _ _ _ (comp_eq_sym _ _ (comp_eq_shift_comp s dvar X (creg_eval _ _ _ G)))).
  exact (proj1 (cs1_loop_at X (dsubst delta r) (fun m s => eq_refl) (dcomp s dvar))).
Qed.

(** Where [r] is an endpoint, the [s1ind] is glued to its branch at
    [base], related by the boundary to the branch at [loop] there. *)
Lemma s1ind_loop_at_end e : e = d0 \/ e = d1 -> dsubst delta r = e ->
  cper A (cenv_shift dvar rho) (dcomp dvar delta) (comp_shift dvar c)
    (comp_shift dvar (ceval (tm_subst tau' (tm_dsubst1 e l)) rho' delta)).
Proof.
  intros He Er.
  assert (Hc : forall s, crnf (comp_shift s (comp_shift dvar X)) tbase)
    by (intros s; pose proof (s1ind_loop_crnf s) as H; rewrite Er in H; destruct He as [-> | ->]; exact H).
  pose proof (s1ind_prem_at _ _ _ _ Hx _ _ _ _ _ Hs G G' E dvar) as (_ & G1 & _).
  pose proof (s1ind_base_at _ _ _ _ _ _ _ _ HCl Hb Hx _ _ _ _ _ Hs G G' E _ Hc) as Hd1.
  pose proof (cper_s1ind_shift_base _ _ _ (ty_subst (up tau) C) _ (tm_subst (dlift tau) l) _ _ _
    dvar G1 G Hc (cper_refl _ _ _ _ _ G1 Hd1)) as L.
  assert (Hle : csem_tm_eq phi Gamma b (tm_dsubst1 e l) (ty_subst1 tbase C))
    by (apply csem_tm_sym; destruct He as [-> | ->]; assumption).
  pose proof (cper_shift _ _ _ _ _ dvar G (proj2 Hle _ _ _ _ _ Hs G G' E)) as P.
  rewrite ty_subst_subst1, ty_subst1_up in P; cbn [tm_subst] in P.
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G1 G1
    (s1ind_motive_base _ _ _ _ _ _ HCl Hx _ _ _ _ _ Hs G G' E dvar Hc))) in P.
  exact (cper_trans _ _ _ _ _ _ G1 L P).
Qed.

(** Where [r] is the variable [j], the [s1ind] is glued to the left
    branch at [loop] applied at [j], related to the right one by
    NbeSemS1indLoop.v's [s1ind_loop_line]. *)
Lemma s1ind_loop_at_var j : dsubst delta r = dvar j ->
  cper A (cenv_shift dvar rho) (dcomp dvar delta) (comp_shift dvar c) (cpapp (comp_shift dvar W') (dvar j)).
Proof.
  intros Er.
  assert (Hc : forall s, crnf (comp_shift s (comp_shift dvar X)) (s1nf (s j)))
    by (intros s; pose proof (s1ind_loop_crnf s) as H; rewrite Er in H; exact H).
  pose proof (s1ind_prem_at _ _ _ _ Hx _ _ _ _ _ Hs G G' E dvar) as (_ & G1 & _).
  pose proof (s1ind_loop_line _ _ _ _ _ _ _ _ HCl HCd Hl Hx _ _ _ _ _ Hs G G' E dvar j Hc) as P.
  pose proof (cper_refl _ _ _ _ _ G1 P) as HD.
  assert (Hv : forall s k, s j = dvar k ->
    cper A (cenv_shift s (cenv_shift dvar rho)) (dcomp s (dcomp dvar delta))
      (cpapp (comp_shift (dcomp s dvar) W) (dvar k)) (comp_shift s (cpapp (comp_shift dvar W) (dvar j)))).
  { intros s k Ej.
    refine (cper_l_eq _ _ _ _ _ _ (cereg_shift _ _ G1) (creg_papp _ _ (creg_shift _ _ (creg_eval _ _ _ G)))
      (comp_eq_sym _ _ (comp_eq_papp_shift _ _ _ _ _ (creg_eval _ _ _ G) _)) (cper_shift _ _ _ _ _ s G1 HD)).
    cbn; exact Ej. }
  pose proof (cper_s1ind_shift_loop _ _ _ (ty_subst (up tau) C) (tm_subst tau b)
    (tm_subst (dlift tau) l) (tloop r) _ _ _ j _ G1 G HD Hc Hv
    (fun s Hj => proj1 (s1ind_loop_base _ _ _ _ _ _ _ _ _ HCl Hb Hl0 Hl1 Hx _ _ _ _ _ Hs G G' E dvar j s Hc Hj)))
    as L.
  exact (cper_trans _ _ _ _ _ _ G1 L P).
Qed.

(** The [s1ind] is related to the right branch at [loop] at [r]. *)
Lemma s1ind_loop_at : cper A rho delta c (ceval (tm_subst tau' (tm_dsubst1 r l)) rho' delta).
Proof.
  assert (Rc : creg c) by (apply creg_eval, G).
  assert (Ext : forall d, creg d -> cper A (cenv_shift dvar rho) (dcomp dvar delta) (comp_shift dvar c)
    (comp_shift dvar d) -> cper A rho delta c d).
  { intros d Rd P.
    apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_dvar _ G) (Stages.dcomp_id_l delta)) in P.
    exact (cper_ext _ _ _ _ _ _ _ G (comp_eq_shift_dvar _ Rc) (comp_eq_shift_dvar _ Rd) Rc Rd P). }
  rewrite tm_subst_dsubst1.
  destruct (dsubst delta r) as [| | j] eqn:Er.
  - apply (cper_dsubst1_r _ _ _ _ _ d0 G Rc (eq_sym Er)); rewrite <- tm_subst_dsubst1.
    apply Ext; [apply creg_eval, G' | apply s1ind_loop_at_end; [now left | exact Er]].
  - apply (cper_dsubst1_r _ _ _ _ _ d1 G Rc (eq_sym Er)); rewrite <- tm_subst_dsubst1.
    apply Ext; [apply creg_eval, G' | apply s1ind_loop_at_end; [now right | exact Er]].
  - pose proof (s1ind_loop_at_var j Er) as P.
    assert (RW : creg W') by (apply creg_eval, G').
    apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_dvar _ G) (Stages.dcomp_id_l delta)) in P.
    apply (cper_ext _ _ _ _ _ _ _ G (comp_eq_shift_dvar _ Rc) (comp_eq_papp _ _ _ (comp_eq_shift_dvar _ RW))
      Rc (creg_papp _ _ RW)) in P.
    apply (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G') (ccof_papp_plam _ _ _ _ G')) in P.
    unfold tm_dsubst1.
    refine (cper_r_sim _ _ _ _ _ _ G (creg_eval _ _ _ G') (fun m => eval_dsubst_sim m _ _ _ _) _).
    refine (cper_r_eq _ _ _ _ _ _ G (creg_eval _ _ _ G') (comp_eq_eval _ rho' rho' _ _ (ceenv_refl _) _) P).
    intros n; rewrite <- (Stages.seq_dsubst1 delta r n), Er; reflexivity.
Qed.

End Loop.

(** [E_s1ind_loop]: [s1ind] at [loop] at [r] is its branch at [loop]
    at [r], given the premises of [T_s1ind], so the boundary of the
    branch at [loop] among them. *)
Theorem csem_s1ind_loop phi Gamma C b l r :
  csem_wf_ty phi (TS1 :: Gamma) C ->
  csem_wf_ty (cshift_ctx phi) (TS1 :: dshift_ctx Gamma) (ty_dshift C) ->
  csem_has_ty phi Gamma b (ty_subst1 tbase C) ->
  csem_has_ty (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  csem_tm_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C) ->
  csem_tm_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C) ->
  csem_tm_eq phi Gamma (s1ind C b l (tloop r)) (tm_dsubst1 r l) (ty_subst1 (tloop r) C).
Proof.
  intros HC HCd Hb Hl Hl0 Hl1; destruct (proj2 HC) as (lC & HCl).
  split; [exact (csem_wf_subst1 _ _ _ _ _ HC (csem_loop_r _ _ r (proj1 (proj1 Hb)))) |].
  intros delta tau rho tau' rho' Hs G G' E.
  rewrite ty_subst_subst1, ty_subst1_up; cbn [tm_subst].
  exact (s1ind_loop_at phi Gamma C b l r lC HCl HCd Hb Hl Hl0 Hl1 delta tau tau' rho rho' Hs G G' E).
Qed.
