(** The semantic rule of the natural numbers' eliminator in C5's
    completeness model: congruence ([csem_natrec]), which with equal
    sides is its typing rule. [natrec] over related bases and
    scrutinees is related at the motive's instance at the scrutinee by
    induction on the left scrutinee's well-founded predecessors
    ([natrec_nwf]): at each stage the scrutinees read zero, where both
    [natrec]s are related through their bases ([natrec_zero_at]), or a
    successor, where they are related through their steps under the
    predecessors and the recursive calls, which the induction relates
    ([natrec_succ_at]), or one neutral, where both read the neutral
    [natrec] of common readbacks (NbeSemNatrecNe.v), so reflection
    relates them ([cper_reflect]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemSumrec.v
    ([csem_sumrec]), whose scrutinee reads an injection or a neutral at
    each stage where [natrec]'s reads zero, a successor or a neutral;
    the successor case is its own induction step. C4 has no natural
    numbers.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Arith.
From Loquat.CartesianTarget Require Import NbeSemNatrecStage NbeSemNatrecNe NbeNeNatrec NbeSemMotive NbeCperStat
  NbeKanNat NbeSemNat Typing.

Section Natrec.

Variables (phi : list cof) (Gamma : list ty) (C C' : ty) (s s' : tm) (lC : nat).
Hypotheses (HG : csem_ctx phi Gamma) (HC : csem_ty_lvl phi (TNat :: Gamma) lC C C')
  (HCl : csem_ty_lvl phi (TNat :: Gamma) lC C C)
  (Hs : csem_tm_eq phi (C :: TNat :: Gamma) s s' (natrec_step_ty C)).

(** * The cases at zero and at a successor *)

Section At.

Variables (delta : stage) (tau tau' : nat -> tm) (rho rho' : cenv) (wz wz' x x' : comp).
Hypotheses (Hd : csat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho')
  (Hw : cper (ty_subst (scons tzero tau) C) rho delta wz wz') (Hx : cper TNat rho delta x x').

Local Notation CT := (ty_subst (up tau) C).
Local Notation c := (cnatrec CT (tm_subst (up (up tau)) s) rho delta wz x).
Local Notation c' := (cnatrec (ty_subst (up tau') C') (tm_subst (up (up tau')) s') rho' delta wz' x').

(** Where the scrutinee reads zero at every stage, both [natrec]s are
    related through their bases. *)
Lemma natrec_zero_at : (forall s0, cnf x s0 tzero) -> cper CT (ccons x rho) delta c c'.
Proof.
  intros Hz.
  pose proof (cper_reg _ _ _ _ _ Hx) as (Rx & Rx'); pose proof (cper_reg _ _ _ _ _ Hw) as (Rz & Rz').
  pose proof (proj1 (cper_nat_iff _ _ _ _ G) Hx) as Hn.
  assert (Hz' : forall s0, cnf x' s0 tzero) by (intros s0; apply (nat_rel_cnf _ _ _ _ Hn), Hz).
  assert (Gx : cereg (ccons x rho)) by (apply cereg_ccons; assumption).
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hd) G G' E) as El.
  (* The scrutinee is related at [nat] to zero. *)
  assert (H0 : cper (ty_subst tau TNat) rho delta x (ceval tzero rho delta)).
  { pose proof (cper_nat_rnf tzero _ delta G) as P0; destruct (cper_reg _ _ _ _ _ P0) as (R0 & _).
    refine (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) (ccof_eval_zero _ _) _).
    apply (cper_nat_iff _ _ _ _ G); pose proof (proj1 (cper_nat_iff _ _ _ _ G) P0) as (_ & _ & _ & N0 & _).
    pose proof Hn as (_ & _ & Nx & _).
    split; [exact Rx | split; [exact R0 | split; [exact Nx | split; [exact N0 |]]]].
    intros s0; exists tzero; split; [exact (Hz s0) | exists 0; reflexivity]. }
  pose proof (cmot _ _ _ _ _ _ HCl _ _ _ _ _ _ _ Hd G G El H0) as Tz.
  apply (proj2 (cper_teq _ _ _ _ _ _ _ _ _ Gx G Tz)) in Hw as Hw1.
  pose proof (cper_cnatrec_zero CT (ccons x rho) delta CT (tm_subst (up (up tau)) s) rho delta wz x Gx G Rz Rx Hz (cper_refl _ _ _ _ _ Gx Hw1)) as L.
  pose proof (cper_cnatrec_zero CT (ccons x rho) delta (ty_subst (up tau') C') (tm_subst (up (up tau')) s')
                rho' delta wz' x' Gx G' Rz' Rx' Hz' (cper_refl _ _ _ _ _ Gx (cper_sym _ _ _ _ _ Gx Hw1))) as R.
  exact (cper_trans _ _ _ _ _ _ Gx (cper_trans _ _ _ _ _ _ Gx L Hw1) (cper_sym _ _ _ _ _ Gx R)).
Qed.

(** The recursive calls. *)
Local Notation rec := (cnatrec CT (tm_subst (up (up tau)) s) rho delta wz (cpred x)).
Local Notation rec' := (cnatrec (ty_subst (up tau') C') (tm_subst (up (up tau')) s') rho' delta wz' (cpred x')).

(** Where the scrutinee reads a successor at every stage, both
    [natrec]s are related through their steps, under predecessors
    related at [nat] and recursive calls related at the motive. *)
Lemma natrec_succ_at : (forall s0, exists t, cnf x s0 (tsucc t)) ->
  nat_rel x (csucc (cpred x)) -> nat_rel (cpred x) (cpred x') ->
  cper CT (ccons (cpred x) rho) delta rec rec' ->
  cper CT (ccons x rho) delta c c'.
Proof.
  intros Hsx Hsp Hp Hrec.
  pose proof (cper_reg _ _ _ _ _ Hx) as (Rx & Rx'); pose proof (cper_reg _ _ _ _ _ Hw) as (Rz & Rz').
  pose proof (proj1 (cper_nat_iff _ _ _ _ G) Hx) as Hn.
  assert (Hsx' : forall s0, exists t, cnf x' s0 (tsucc t))
    by (intros s0; destruct (Hsx s0) as (t & Ht); exists t; apply (nat_rel_cnf _ _ _ _ Hn), Ht).
  assert (Gx : cereg (ccons x rho)) by (apply cereg_ccons; assumption).
  pose proof Hp as (Rp & Rp' & _).
  assert (Gp : cereg (ccons (cpred x) rho)) by (apply cereg_ccons; assumption).
  assert (Gp' : cereg (ccons (cpred x') rho')) by (apply cereg_ccons; assumption).
  pose proof (cper_reg _ _ _ _ _ Hrec) as (Rr & Rr').
  set (Es := ccons rec (ccons (cpred x) rho)); set (Es' := ccons rec' (ccons (cpred x') rho')).
  assert (GE : cereg Es) by (apply cereg_ccons; assumption).
  assert (GE' : cereg Es') by (apply cereg_ccons; assumption).
  pose proof (proj2 (cper_nat_iff rho delta _ _ G) Hp) as Hp1.
  pose proof (proj2 Hs _ _ _ _ _ Hd GE GE'
                (csub_per_up _ _ _ _ _ _ C _ _ Gp Gp' (csub_per_up _ _ _ _ _ _ TNat _ _ G G' E Hp1) Hrec)) as W.
  rewrite ty_subst_up_natrec_step in W.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hd) G G' E) as El.
  (* The step's type is the motive at the scrutinee. *)
  assert (Esub : csub_per (TNat :: Gamma) delta (scons (tsucc (var 1)) (fun k => tm_ren S (tm_ren S (tau k)))) Es
                   (up tau) (ccons x rho)).
  { split.
    - apply (csub_per_wk_l _ _ _ _ _ _ _ Gp Gx Rr).
      exact (csub_per_wk _ _ _ _ _ _ _ _ G G Rp Rx El).
    - change (cper TNat Es delta (ceval (tsucc (var 1)) Es delta) (ceval (var 0) (ccons x rho) delta)).
      refine (cper_r_ccof _ _ _ _ _ _ GE (creg_eval _ _ _ Gx) (ccof_sym _ _ (ccof_var 0 _ delta Gx)) _).
      refine (cper_l_ccof _ _ _ _ _ _ GE (creg_eval _ _ _ GE) _ (cper_sym _ _ _ _ _ GE (proj2 (cper_nat_iff Es delta _ _ GE) Hsp))).
      apply (ccof_trans _ (csucc (ceval (var 1) Es delta))).
      + exact (ccof_succ _ _ (ccof_sym _ _ (ccof_var 1 _ delta GE))).
      + exact (ccof_sym _ _ (ccof_eval_succ _ _ _ GE)). }
  pose proof (HCl _ _ _ _ _ Hd GE Gx Esub) as TS.
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ GE Gx TS)) in W.
  pose proof (cper_cnatrec_succ CT (ccons x rho) delta CT (tm_subst (up (up tau)) s) rho delta wz x Gx G Rz Rx Hsx
                (cper_refl _ _ _ _ _ Gx W)) as L.
  pose proof (cper_cnatrec_succ CT (ccons x rho) delta (ty_subst (up tau') C') (tm_subst (up (up tau')) s')
                rho' delta wz' x' Gx G' Rz' Rx' Hsx' (cper_refl _ _ _ _ _ Gx (cper_sym _ _ _ _ _ Gx W))) as R.
  exact (cper_trans _ _ _ _ _ _ Gx (cper_trans _ _ _ _ _ _ Gx L W) (cper_sym _ _ _ _ _ Gx R)).
Qed.

End At.
(** * The induction *)

(** By induction on the well-founded predecessors of the left
    scrutinee, [cnatrec]s over related bases and scrutinees are related
    at the motive's instance at the scrutinee. *)
Lemma natrec_nwf P : nwf P -> forall delta tau rho tau' rho' wz wz' x x',
  csat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  cper (ty_subst (scons tzero tau) C) rho delta wz wz' -> cper TNat rho delta x x' ->
  (forall sigma t, cnf x sigma t -> P sigma t) ->
  cper (ty_subst (up tau) C) (ccons x rho) delta
    (cnatrec (ty_subst (up tau) C) (tm_subst (up (up tau)) s) rho delta wz x)
    (cnatrec (ty_subst (up tau') C') (tm_subst (up (up tau')) s') rho' delta wz' x').
Proof.
  intros HP; induction HP as [P _ IH]; intros delta tau rho tau' rho' wz wz' x x' Hd G G' E Hw Hx HxP.
  pose proof (cper_reg _ _ _ _ _ Hx) as (Rx & Rx'); pose proof (cper_reg _ _ _ _ _ Hw) as (Rz & Rz').
  pose proof (proj1 (cper_nat_iff _ _ _ _ G) Hx) as Hn; pose proof Hn as (_ & _ & Nx & Nx' & Hnf).
  assert (Gx : cereg (ccons x rho)) by (apply cereg_ccons; assumption).
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hd) G G' E) as El.
  apply (cper_reflect lC); [exact Gx | exact (cmot_up _ _ _ _ _ _ HCl _ _ _ _ _ _ _ Hd G G El (cper_refl _ _ _ _ _ G Hx))
                           | apply creg_cnatrec; assumption | apply creg_cnatrec; assumption |].
  intros sigma.
  destruct (Hnf sigma) as (t & Ht & Ht').
  (* The data at the stage. *)
  pose proof (cereg_shift sigma _ G) as G1; pose proof (cereg_shift sigma _ G') as G1'.
  assert (Gx1 : cereg (ccons (comp_shift sigma x) (cenv_shift sigma rho)))
    by (apply cereg_ccons; [apply creg_shift, Rx | exact G1]).
  assert (Gc : cereg (cenv_shift sigma (ccons x rho))) by (apply cereg_shift, Gx).
  assert (Hback : forall c1 c1',
    cper (ty_subst (up tau) C) (ccons (comp_shift sigma x) (cenv_shift sigma rho)) (dcomp sigma delta)
      (cnatrec (ty_subst (up tau) C) (tm_subst (up (up tau)) s) (cenv_shift sigma rho) (dcomp sigma delta)
         (comp_shift sigma wz) (comp_shift sigma x))
      (cnatrec (ty_subst (up tau') C') (tm_subst (up (up tau')) s') (cenv_shift sigma rho') (dcomp sigma delta)
         (comp_shift sigma wz') (comp_shift sigma x')) ->
    c1 = cnatrec (ty_subst (up tau) C) (tm_subst (up (up tau)) s) rho delta wz x ->
    c1' = cnatrec (ty_subst (up tau') C') (tm_subst (up (up tau')) s') rho' delta wz' x' ->
    cper (ty_subst (up tau) C) (cenv_shift sigma (ccons x rho)) (dcomp sigma delta)
      (comp_shift sigma c1) (comp_shift sigma c1')).
  { intros c1 c1' H -> ->.
    apply (cper_eenv _ _ _ _ _ _ _ Gx1 Gc (ceenv_sym _ _ (ceenv_shift_ccons _ _ _)) (seq_refl _)).
    refine (cper_ext _ _ _ _ _ _ _ Gx1 (comp_eq_sym _ _ (comp_eq_shift_cnatrec _ _ _ _ _ _ _ G Rz Rx))
              (comp_eq_sym _ _ (comp_eq_shift_cnatrec _ _ _ _ _ _ _ G' Rz' Rx')) _ _ H);
      apply creg_shift, creg_cnatrec; assumption. }
  pose proof (csat_comp _ sigma _ Hd) as Hd1.
  pose proof (csem_shift _ _ _ _ _ _ _ sigma HG Hd G G' E) as E1.
  pose proof (cper_shift _ _ _ _ _ sigma G Hw) as Hw1.
  pose proof (cper_shift _ _ _ _ _ sigma G Hx) as Hx1.
  assert (Hc : t = tzero \/ (exists u, t = tsucc u) \/ (t <> tzero /\ forall u, t <> tsucc u))
    by (destruct t; eauto; right; right; split; intros; discriminate).
  destruct Hc as [-> | [(u & ->) | (Hz & Hsu)]].
  - right; refine (Hback _ _ _ eq_refl eq_refl).
    eapply natrec_zero_at; try eassumption.
    intros s0; pose proof Nx as (_ & Sx & _); destruct (Sx sigma s0 _ Ht) as (t1 & H1 & ->); exact H1.
  - right; refine (Hback _ _ _ eq_refl eq_refl).
    pose proof (nat_rel_pred x x' sigma u Hn Ht) as Hp.
    eapply natrec_succ_at; try eassumption.
    + intros s0; exact (cnf_succ_later x sigma u Nx Ht s0).
    + exact (nat_rel_succ_pred x sigma u Rx Nx Ht).
    + apply (IH sigma u (HxP _ _ Ht)); try assumption.
      * exact (proj2 (cper_nat_iff _ _ _ _ G1) Hp).
      * intros s0 u0 H0; exact (HxP _ _ (proj1 (cpred_cnf_iff x sigma u Nx Ht s0 u0) H0)).
  - left; exact (natrec_stage_ne phi Gamma C C' s s' lC HG HC HCl Hs delta tau tau' rho rho' Hd G G' E
                   wz wz' x x' Hw Hx sigma t Hz Hsu Ht Ht').
Qed.

End Natrec.

(** * Congruence *)

(** Congruence: related motives, bases, steps and scrutinees give
    related [natrec]s, at the motive's instance at the left
    scrutinee. *)
Theorem csem_natrec phi Gamma C C' z z' s s' n n' :
  csem_ty_eq phi (TNat :: Gamma) C C' ->
  csem_tm_eq phi Gamma z z' (ty_subst1 tzero C) ->
  csem_tm_eq phi (C :: TNat :: Gamma) s s' (natrec_step_ty C) ->
  csem_tm_eq phi Gamma n n' TNat ->
  csem_tm_eq phi Gamma (natrec C z s n) (natrec C' z' s' n') (ty_subst1 n C).
Proof.
  intros HC Hz Hs Hn.
  destruct (proj2 HC) as (l1 & H1); destruct (proj2 (csem_ty_wf_l _ _ _ _ HC)) as (l2 & H2).
  pose proof (csem_ty_lvl_cumu _ _ _ (Nat.max l1 l2) _ _ (Nat.le_max_l _ _) H1) as HCm.
  pose proof (csem_ty_lvl_cumu _ _ _ (Nat.max l1 l2) _ _ (Nat.le_max_r _ _) H2) as HCl.
  pose proof (csem_tm_trans _ _ _ _ _ _ Hn (csem_tm_sym _ _ _ _ _ Hn)) as Hnn.
  pose proof (proj1 (proj1 Hn)) as HG.
  split.
  - split; [exact HG |]; exists (Nat.max l1 l2);
      intros delta tau rho tau' rho' Hd G G' E.
    rewrite !ty_subst_subst1, !ty_subst1_up.
    exact (cmot_scons _ _ _ _ _ _ HCl _ _ _ _ _ _ _ Hd G G' E (proj2 Hnn _ _ _ _ _ Hd G G' E)).
  - intros delta tau rho tau' rho' Hd G G' E.
    rewrite ty_subst_subst1, ty_subst1_up; cbn [tm_subst].
    pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hd) G G' E) as El.
    pose proof (proj2 Hn delta tau rho tau' rho' Hd G G' E) as Hx; cbn [ty_subst] in Hx.
    pose proof (proj2 Hz delta tau rho tau' rho' Hd G G' E) as Hw.
    rewrite ty_subst_subst1, ty_subst1_up in Hw; cbn [tm_subst] in Hw.
    destruct (cper_reg _ _ _ _ _ Hx) as (Rx & Rx').
    pose proof (proj1 (cper_nat_iff _ _ _ _ G) Hx) as (_ & _ & (_ & _ & Wx) & _).
    pose proof (natrec_nwf phi Gamma C C' s s' (Nat.max l1 l2) HG HCm HCl Hs _ Wx delta tau rho tau' rho'
                  _ _ _ _ Hd G G' E Hw Hx (fun _ _ H => H)) as R.
    pose proof (cmot _ _ _ _ _ _ HCl _ _ _ _ _ _ _ Hd G G El (cper_refl _ _ _ _ _ G Hx)) as T.
    assert (Gx : cereg (ccons (ceval (tm_subst tau n) rho delta) rho)) by (apply cereg_ccons; assumption).
    apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gx G T)) in R.
    refine (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_natrec _ _ _ _ _ _ G)) _).
    exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G') (ccof_sym _ _ (ccof_natrec _ _ _ _ _ _ G')) R).
Qed.

(** * Examples *)

(** At the empty context, [natrec] over the constant family [nat] at
    zero, with base zero and the recursive call as its step, is typed
    at the motive's instance. *)
Example csem_natrec_zero_nat :
  csem_has_ty nil nil (natrec TNat tzero (var 0) tzero) (ty_subst1 tzero TNat).
Proof.
  assert (H0 : csem_ctx nil nil) by apply csem_ctx_nil.
  assert (H1 : csem_ctx nil (TNat :: nil)) by (apply csem_ctx_cons; [exact H0 | apply csem_nat, H0]).
  assert (H2 : csem_ctx nil (TNat :: TNat :: nil)) by (apply csem_ctx_cons; [exact H1 | apply csem_nat, H1]).
  apply csem_natrec.
  - apply csem_nat, H1.
  - apply csem_zero, H0.
  - apply csem_var; [exact H2 | constructor].
  - apply csem_zero, H0.
Qed.
