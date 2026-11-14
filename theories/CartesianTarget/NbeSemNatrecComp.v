(** The computation rules of the natural numbers' eliminator in C5's
    completeness model: [natrec] at zero equals its base
    ([csem_natrec_zero]), and at a successor its step under the
    predecessor and the recursive call ([csem_natrec_succ]). The
    evaluated [natrec] is cofinal with [cnatrec] over its evaluated
    scrutinee, which reads zero, or a successor, at every stage, so
    NbeSemNatrecStage.v relates it to its base or to its step; the
    step's two sides are related by its premise at the substitution of
    the predecessor and the recursive call, which [natrec]'s congruence
    relates ([natrec_nwf]), and the predecessor of the evaluated
    successor is cofinal with the evaluated predecessor
    ([ccof_pred_succ]). A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemSumrecInj.v
    ([csem_sumrec_inj]), whose branch is related under the payload
    where [natrec]'s step is related under the predecessor and the
    recursive call. C4 has no natural numbers.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeSemNatrec NbeSemNatrecStage NbeSemNatrecNe NbeNeNatrec NbeNatrecStep
  NbeSemMotive NbeKanNat NbeSemNat Typing.

(** * The predecessor of an evaluated successor *)

Lemma ccof_pred c d : ccof c d -> ccof (cpred c) (cpred d).
Proof.
  intros (H1 & H2); split; intros m; [destruct (H1 m) as (m' & Hm) | destruct (H2 m) as (m' & Hm)];
    exists m'; exact (vle_vpred _ _ Hm).
Qed.

Lemma ccof_pred_succ c : (forall m s, rnfs (c m s)) -> ccof (cpred (csucc c)) c.
Proof.
  intros B; split; intros m; exists m; intros s; cbv [cpred vpred csucc];
    destruct (B m s) as [E | (t & E)]; rewrite E; apply rle_refl.
Qed.

(** * The computation rules *)

(** [natrec] at zero equals its base, at the motive's instance at
    zero. *)
Theorem csem_natrec_zero phi Gamma C z s :
  csem_has_ty phi Gamma z (ty_subst1 tzero C) ->
  csem_tm_eq phi Gamma (natrec C z s tzero) z (ty_subst1 tzero C).
Proof.
  intros Hz; split; [exact (proj1 Hz) |].
  intros delta tau rho tau' rho' Hd G G' E.
  pose proof (proj2 Hz _ _ _ _ _ Hd G G' E) as Pw; destruct (cper_reg _ _ _ _ _ Pw) as (Rz & _).
  cbn [tm_subst].
  assert (Z : forall s', cnf (ceval tzero rho delta) s' tzero)
    by (intros s'; exists 1; intros [| m'] Hm; [inversion Hm | reflexivity]).
  pose proof (cper_cnatrec_zero _ rho delta (ty_subst (up tau) C) (tm_subst (up (up tau)) s) rho delta _ _
                G G Rz (creg_eval _ _ _ G) Z (cper_refl _ _ _ _ _ G Pw)) as L.
  refine (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_natrec _ _ _ _ _ _ G)) _).
  exact (cper_trans _ _ _ _ _ _ G L Pw).
Qed.

(** [natrec] at a successor equals its step under the predecessor and
    the recursive call, at the motive's instance at the successor. *)
Theorem csem_natrec_succ phi Gamma C z s n :
  csem_wf_ty phi (TNat :: Gamma) C ->
  csem_has_ty phi Gamma z (ty_subst1 tzero C) ->
  csem_has_ty phi (C :: TNat :: Gamma) s (natrec_step_ty C) ->
  csem_has_ty phi Gamma n TNat ->
  csem_tm_eq phi Gamma (natrec C z s (tsucc n)) (tm_subst (scons (natrec C z s n) (scons n var)) s)
    (ty_subst1 (tsucc n) C).
Proof.
  intros HC Hz Hs Hn.
  split; [exact (proj1 (csem_natrec _ _ _ _ _ _ _ _ _ _ HC Hz Hs (csem_succ _ _ _ _ Hn))) |].
  intros delta tau rho tau' rho' Hd G G' E.
  pose proof (proj1 (proj1 Hn)) as HG.
  destruct (proj2 HC) as (l & HCl).
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hd) G G' E) as El.
  set (n1 := tm_subst tau n); set (n1' := tm_subst tau' n).
  set (x := ceval (tsucc n1) rho delta).
  pose proof (proj2 Hn _ _ _ _ _ Hd G G' E) as Pn; cbn [ty_subst] in Pn.
  pose proof (proj2 Hz _ _ _ _ _ Hd G G' E) as Pz.
  rewrite ty_subst_subst1, ty_subst1_up in Pz; cbn [tm_subst] in Pz.
  destruct (cper_reg _ _ _ _ _ Pz) as (Rz & _).
  pose proof (proj1 (cper_nat_iff _ _ _ _ G) Pn) as (_ & _ & (Bn & _) & _ & Hnf).
  assert (Rx : creg x) by apply creg_eval, G.
  (* The scrutinee reads a successor at every stage, whose predecessor
     is cofinal with the evaluated [n]. *)
  assert (Hsx : forall s', exists t, cnf x s' (tsucc t)).
  { intros s'; destruct (Hnf s') as (u & Hu & _); exists u.
    apply (cnf_cle (csucc (ceval n1 rho delta)) x s' _ (proj1 Rx) (proj2 (ccof_eval_succ n1 rho delta G))).
    apply cnf_succ; [intros m; apply Bn | exact Hu]. }
  assert (Cp : ccof (cpred x) (ceval n1 rho delta))
    by exact (ccof_trans _ _ _ (ccof_pred _ _ (ccof_eval_succ n1 rho delta G)) (ccof_pred_succ _ Bn)).
  pose proof (creg_cpred _ Rx) as Rp.
  pose proof (cper_l_ccof _ _ _ _ _ _ G Rp (ccof_sym _ _ Cp) Pn) as Pp.
  assert (Gp : cereg (ccons (cpred x) rho)) by (apply cereg_ccons; assumption).
  (* The recursive calls. *)
  pose proof (proj1 (cper_nat_iff _ _ _ _ G) Pp) as (_ & _ & (_ & _ & Wp) & _).
  pose proof (natrec_nwf phi Gamma C C s s l HG HCl HCl Hs _ Wp delta tau rho tau' rho'
                _ _ _ _ Hd G G' E Pz Pp (fun _ _ H => H)) as Rec.
  pose proof (cper_r_ccof _ _ _ _ _ _ Gp (creg_eval _ _ _ G')
                (ccof_sym _ _ (ccof_natrec (ty_subst (up tau') C) (tm_subst tau' z) (tm_subst (up (up tau')) s)
                                 n1' rho' delta G')) Rec) as Rec'.
  destruct (cper_reg _ _ _ _ _ Rec) as (Rr & _).
  set (R := cnatrec (ty_subst (up tau) C) (tm_subst (up (up tau)) s) rho delta (ceval (tm_subst tau z) rho delta)
              (cpred x)) in *.
  set (Es := ccons R (ccons (cpred x) rho)).
  assert (GE : cereg Es) by (apply cereg_ccons; assumption).
  pose proof (csub_per_up_l _ TNat _ _ _ _ _ _ n1' G G' E Pp) as E1.
  pose proof (csub_per_up_l _ C _ _ _ _ _ _ _ Gp G' E1 Rec') as E2.
  pose proof (proj2 Hs _ _ _ _ _ Hd GE G' E2) as W.
  rewrite ty_subst_up_natrec_step in W.
  (* The step's type is the motive at the successor. *)
  assert (Esub : csub_per (TNat :: Gamma) delta (scons (tsucc (var 1)) (fun k => tm_ren S (tm_ren S (tau k)))) Es
                   (scons (tsucc n1) tau) rho).
  { split.
    - apply (csub_per_wk_l _ _ _ _ _ _ _ Gp G Rr).
      exact (csub_per_wk_l _ _ _ _ _ _ _ G G Rp El).
    - change (cper TNat Es delta (ceval (tsucc (var 1)) Es delta) x).
      pose proof (cper_refl _ _ _ _ _ G (proj2 (csem_succ _ _ _ _ Hn) _ _ _ _ _ Hd G G' E)) as Pxx.
      refine (cper_l_ccof _ _ _ _ _ _ GE (creg_eval _ _ _ GE) _
                (proj2 (cper_nat_iff Es delta _ _ GE) (proj1 (cper_nat_iff _ _ _ _ G) Pxx))).
      apply (ccof_trans _ (csucc (ceval n1 rho delta))); [exact (ccof_eval_succ n1 rho delta G) |].
      apply (ccof_trans _ (csucc (cpred x))); [exact (ccof_succ _ _ (ccof_sym _ _ Cp)) |].
      apply (ccof_trans _ (csucc (ceval (var 1) Es delta)));
        [exact (ccof_succ _ _ (ccof_sym _ _ (ccof_var 1 _ delta GE))) |].
      exact (ccof_sym _ _ (ccof_eval_succ _ _ _ GE)). }
  pose proof (HCl _ _ _ _ _ Hd GE G Esub) as TS.
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ GE G TS)) in W.
  pose proof (cper_cnatrec_succ _ rho delta (ty_subst (up tau) C) (tm_subst (up (up tau)) s) rho delta _ x
                G G Rz Rx Hsx (cper_refl _ _ _ _ _ G W)) as L.
  rewrite ty_subst_subst1, ty_subst1_up.
  rewrite (tm_subst_comp s tau' (scons (natrec C z s n) (scons n var))).
  rewrite (tm_subst_ext s _ (scons (tm_subst tau' (natrec C z s n)) (scons n1' tau')))
    by (intros [| [| k]]; reflexivity).
  refine (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_natrec _ _ _ _ _ _ G)) _).
  exact (cper_trans _ _ _ _ _ _ G L W).
Qed.

(** * Examples *)

(** [natrec] over the constant family [nat] at zero, with base zero,
    equals zero. *)
Example csem_natrec_zero_nat :
  csem_tm_eq nil nil (natrec TNat tzero (tsucc (var 0)) tzero) tzero (ty_subst1 tzero TNat).
Proof. apply csem_natrec_zero, csem_zero, csem_ctx_nil. Qed.

(** At one, with the successor of the recursive call as its step, it
    equals that step under zero and the recursive call at zero. *)
Example csem_natrec_succ_nat :
  csem_tm_eq nil nil (natrec TNat tzero (tsucc (var 0)) (tsucc tzero))
    (tm_subst (scons (natrec TNat tzero (tsucc (var 0)) tzero) (scons tzero var)) (tsucc (var 0)))
    (ty_subst1 (tsucc tzero) TNat).
Proof.
  assert (H0 : csem_ctx nil nil) by apply csem_ctx_nil.
  assert (H1 : csem_ctx nil (TNat :: nil)) by (apply csem_ctx_cons; [exact H0 | apply csem_nat, H0]).
  assert (H2 : csem_ctx nil (TNat :: TNat :: nil)) by (apply csem_ctx_cons; [exact H1 | apply csem_nat, H1]).
  apply csem_natrec_succ.
  - apply csem_nat, H1.
  - apply csem_zero, H0.
  - apply csem_succ, csem_var; [exact H2 | constructor].
  - apply csem_zero, H0.
Qed.
