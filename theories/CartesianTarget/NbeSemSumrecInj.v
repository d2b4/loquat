(** Sums' eliminator at an injection in C5's completeness model: at a
    scrutinee reading an injection, an evaluated [sumrec] reads its
    branch under the payload; at a constant injection it is cofinal
    with the branch under the evaluated payload, which gives the
    computation rules (Typing.v's [E_sumrec_inl] and [E_sumrec_inr];
    NbeSemJudg.v states the judgments). Both injections are treated at
    once, by a boolean selecting [inl] and its branch, or [inr] and its
    branch. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeNeIf.v for [if] at a
    constant scrutinee and NbeBeta.v and NbeSemPi.v for β, whose
    argument [sumrec]'s payload plays. C4 has no sums.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianTarget Require Import Typing NbeSemPi NbeComSum EvalStage.
Import ListNotations.

(** * The branch types *)

(** A branch's type under a substitution consing [u] is the motive's
    instance at the injection of [u]. *)
Lemma ty_subst_scons_sumrec_inj (b : bool) u tau C :
  ty_subst (scons u tau) (if b then sumrec_inl_ty C else sumrec_inr_ty C)
  = ty_subst (scons (if b then tinl u else tinr u) tau) C.
Proof.
  destruct b; unfold sumrec_inl_ty, sumrec_inr_ty; rewrite ty_subst_comp; apply ty_subst_ext;
    intros [| n]; reflexivity.
Qed.

Lemma ty_subst1_sumrec_inj (b : bool) u C :
  ty_subst1 u (if b then sumrec_inl_ty C else sumrec_inr_ty C) = ty_subst1 (if b then tinl u else tinr u) C.
Proof. exact (ty_subst_scons_sumrec_inj b u var C). Qed.

(** * Readings at an injection *)

Lemma eval_sumrec n C l r u rho delta sigma :
  eval (S n) (sumrec C l r u) rho delta sigma =
  vsumrec n C l r (venv sigma rho) (dcomp sigma delta) (vshift sigma (eval n u rho delta)).
Proof. reflexivity. Qed.

Lemma vsumrec_inj (b : bool) n C l r rho delta x : (if b then is_rinl else is_rinr) (x dvar) = true ->
  vsumrec (S n) C l r rho delta x = eval n (if b then l else r) (econs (vout x) rho) delta dvar.
Proof. intros H; simpl; destruct b, (x dvar); try discriminate; reflexivity. Qed.

(** A reading above an injection is an injection of the same side. *)
Lemma is_rinj_le (b : bool) a a' : rle a a' ->
  (if b then is_rinl else is_rinr) a = true -> (if b then is_rinl else is_rinr) a' = true.
Proof. intros L; destruct b, a; try discriminate; destruct a'; try contradiction; reflexivity. Qed.

(** From a fuel at which the scrutinee reads an injection at the stage
    [σ], [sumrec] reads there, up to the fuel, its branch under the
    payload shifted to [σ]. *)
Lemma rcof_sumrec_inj (b : bool) C l r u rho delta sigma : cereg rho ->
  (exists m0, forall m, m0 <= m ->
     (if b then is_rinl else is_rinr) (ceval u rho delta m (dcomp dvar sigma)) = true) ->
  rcof (fun m => ceval (sumrec C l r u) rho delta m sigma)
    (fun m => ceval (if b then l else r)
       (ccons (cout (comp_shift sigma (ceval u rho delta))) (cenv_shift sigma rho)) (dcomp sigma delta) m dvar).
Proof.
  intros G (m0 & Hb); pose proof (cereg_mono _ G) as Mr.
  assert (E : forall n, m0 <= S n -> ceval (sumrec C l r u) rho delta (S (S n)) sigma
    = eval n (if b then l else r)
        (econs (vout (vshift sigma (eval (S n) u (cat rho (S (S n))) delta))) (venv sigma (cat rho (S (S n)))))
        (dcomp sigma delta) dvar).
  { intros n Hn; unfold ceval; rewrite eval_sumrec; apply vsumrec_inj.
    apply (is_rinj_le b (eval (S n) u (cat rho (S n)) delta (dcomp dvar sigma))); [| exact (Hb (S n) Hn)].
    apply eval_le; [lia | apply cat_le; [exact G | lia]]. }
  split; intros m; exists (S (S (Nat.max m m0))).
  - eapply rle_trans; [apply (cmono_eval _ _ _ Mr m (S (S (Nat.max m m0)))); lia |].
    rewrite E by lia; unfold ceval; apply eval_le; [lia |].
    intros [| k] s; [| apply rle_refl].
    apply vle_vout; intros s'; apply eval_le; [lia | apply env_le_refl].
  - rewrite E by lia; unfold ceval; apply eval_le; [lia |].
    intros [| k] s.
    + apply vle_vout; intros s'; apply eval_le; [lia | apply cat_le; [exact G | lia]].
    + exact (cat_le rho m (S (S (Nat.max m m0))) G ltac:(lia) k (dcomp s sigma)).
Qed.

(** At a constant injection the fuel is uniform in the stage. *)
Lemma ceval_sumrec_inj (b : bool) C l r t rho delta m sigma :
  ceval (sumrec C l r (if b then tinl t else tinr t)) rho delta (S (S m)) sigma
  = eval m (if b then l else r)
      (econs (vshift sigma (eval m t (cat rho (S (S m))) delta)) (venv sigma (cat rho (S (S m)))))
      (dcomp sigma delta) dvar.
Proof. destruct b; reflexivity. Qed.

(** So [sumrec] at a constant injection is cofinal with its branch
    under the evaluated payload. *)
Lemma ccof_sumrec_inj (b : bool) C l r t rho delta : cereg rho ->
  ccof (ceval (sumrec C l r (if b then tinl t else tinr t)) rho delta)
    (ceval (if b then l else r) (ccons (ceval t rho delta) rho) delta).
Proof.
  intros G; set (a := ceval t rho delta); set (v := if b then l else r).
  assert (Ra : creg a) by apply creg_eval, G.
  assert (C0 : forall m, env_le (cat (ccons a rho) m) (econs (a m) (cat rho m)) /\
                        env_le (econs (a m) (cat rho m)) (cat (ccons a rho) m))
    by (intros m; split; intros [| k] s; apply rle_refl).
  assert (R : forall n, erel (econs (a n) (cat rho n)) (econs (a n) (cat rho n)))
    by (intros n; apply erel_econs; [apply Ra | intros k; exact (proj2 (G k) n)]).
  split; intros m; exists (S (S m)); intros sigma.
  - eapply rle_trans; [apply (cmono_eval _ _ _ (cereg_mono _ G) m (S (S m))); lia |].
    rewrite ceval_sumrec_inj.
    eapply rle_trans;
      [apply (eval_le m (S (S m)) v _ (venv sigma (econs (a (S (S m))) (cat rho (S (S m)))))); [lia |] |].
    2: { eapply rle_trans; [exact (proj2 (rrel_req _ _ (eval_stage _ v _ delta sigma (R _)))) |].
         apply eval_le; [lia | apply C0]. }
    intros [| k] s; [| apply rle_refl].
    exact (eval_le m (S (S m)) t _ _ delta _ ltac:(lia) (env_le_refl _)).
  - eapply rle_trans; [apply eval_le; [apply le_n | apply C0] |].
    eapply rle_trans; [exact (proj1 (rrel_req _ _ (eval_stage _ v _ delta sigma (R _)))) |].
    rewrite ceval_sumrec_inj; apply eval_le; [lia |].
    intros [| k] s; [| exact (cat_le rho m (S (S m)) G ltac:(lia) k (dcomp s sigma))].
    exact (eval_le m m t _ _ delta _ (le_n _) (cat_le rho m (S (S m)) G ltac:(lia))).
Qed.

(** * The computation rules *)

(** [sumrec] at an injection equals its branch at the payload, at the
    motive's instance at the injection. *)
Theorem csem_sumrec_inj (b : bool) phi Gamma A B C l r t :
  csem_has_ty phi ((if b then A else B) :: Gamma) (if b then l else r)
    (if b then sumrec_inl_ty C else sumrec_inr_ty C) ->
  csem_has_ty phi Gamma t (if b then A else B) ->
  csem_tm_eq phi Gamma (sumrec C l r (if b then tinl t else tinr t)) (tm_subst1 t (if b then l else r))
    (ty_subst1 (if b then tinl t else tinr t) C).
Proof.
  intros Hl Ht; split.
  { rewrite <- ty_subst1_sumrec_inj; exact (csem_wf_subst1 _ _ _ _ _ (proj1 Hl) Ht). }
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ (proj1 (proj1 Ht)) Hs) G G' E) as El.
  pose proof (proj2 Ht _ _ _ _ _ Hs G G' E) as Pa; destruct (cper_reg _ _ _ _ _ Pa) as (Ra & _).
  pose proof (proj2 Ht _ _ _ _ _ Hs G G El) as Pl.
  assert (Ga : cereg (ccons (ceval (tm_subst tau t) rho delta) rho)) by (apply cereg_ccons; assumption).
  pose proof (proj2 Hl _ _ _ _ _ Hs Ga G' (csub_per_up_l _ _ _ _ _ _ _ _ _ G G' E Pa)) as P.
  destruct (proj1 Hl) as (_ & lw & Hw).
  pose proof (Hw _ _ _ _ _ Hs Ga G (csub_per_up_l _ _ _ _ _ _ _ _ _ G G El Pl)) as T.
  rewrite ty_subst_scons_sumrec_inj in T.
  rewrite ty_subst_subst1, ty_subst1_up, tm_subst_subst1, tm_subst1_up.
  replace (tm_subst tau (if b then tinl t else tinr t))
    with (if b then tinl (tm_subst tau t) else tinr (tm_subst tau t)) by (destruct b; reflexivity).
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Ga G T)).
  replace (tm_subst tau (sumrec C l r (if b then tinl t else tinr t)))
    with (sumrec (ty_subst (up tau) C) (tm_subst (up tau) l) (tm_subst (up tau) r)
            (if b then tinl (tm_subst tau t) else tinr (tm_subst tau t))) by (destruct b; reflexivity).
  replace (tm_subst (up tau) (if b then l else r))
    with (if b then tm_subst (up tau) l else tm_subst (up tau) r) in P by (destruct b; reflexivity).
  exact (cper_l_ccof _ _ _ _ _ _ Ga (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_sumrec_inj b _ _ _ _ _ _ G)) P).
Qed.

Theorem csem_sumrec_inl phi Gamma A C l r t :
  csem_has_ty phi (A :: Gamma) l (sumrec_inl_ty C) -> csem_has_ty phi Gamma t A ->
  csem_tm_eq phi Gamma (sumrec C l r (tinl t)) (tm_subst1 t l) (ty_subst1 (tinl t) C).
Proof. exact (csem_sumrec_inj true phi Gamma A A C l r t). Qed.

Theorem csem_sumrec_inr phi Gamma B C l r t :
  csem_has_ty phi (B :: Gamma) r (sumrec_inr_ty C) -> csem_has_ty phi Gamma t B ->
  csem_tm_eq phi Gamma (sumrec C l r (tinr t)) (tm_subst1 t r) (ty_subst1 (tinr t) C).
Proof. exact (csem_sumrec_inj false phi Gamma B B C l r t). Qed.

(** * Examples *)

(** [sumrec] at [inl true], over the constant family [bool], with the
    branches the variable and [false], equals [true]. *)
Example csem_sumrec_inl_bool :
  csem_tm_eq [] [] (sumrec TBool (var 0) tfalse (tinl ttrue)) ttrue (ty_subst1 (tinl ttrue) TBool).
Proof.
  assert (HG : csem_ctx [] [TBool])
    by (apply csem_ctx_cons; [apply csem_ctx_nil | apply csem_bool, csem_ctx_nil]).
  apply (csem_sumrec_inl _ _ TBool); [| apply csem_true, csem_ctx_nil].
  apply csem_var; [exact HG | exact (in_here [] TBool)].
Qed.
