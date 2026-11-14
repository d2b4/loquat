(** The semantic rules of C5's completeness model for the codes of sums:
    codes whose parts are equal at a universe are equal there
    (Typing.v's [E_csum]), a code of a sum decodes to the sum of its
    parts' decodings ([TE_El_sum]), and its lift is the code of the
    sum of its parts' lifts. A code of a sum reads back at a universe
    from its parts' codes, read under no binder (Evaluation.v's
    [readback_code]). The rules take the codes' Kan clauses as
    hypotheses ([csem_kan], NbeSemJudg.v). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeUrbCodes.v, NbeSemCodesPi.v
    and NbeSemLiftCodes.v for the codes of [Σ] types. C4 has no sums.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianTarget Require Import NbeSemSum NbeSemLiftCodes.
From Loquat.CartesianTarget Require Export NbeSemCodesPi.
Import ListNotations.

(** * Readback at a universe *)

Lemma eval_csum n a b rho delta : eval (S n) (csum a b) rho delta = vcode (TSum (TEl a) (TEl b)) rho delta.
Proof. reflexivity. Qed.

Lemma rb_csum n l A B rho delta : readback_code (S n) l (TSum A B) rho delta =
  match readback_code n l A rho delta, readback_code n l B rho delta with
  | Some a, Some b => Some (csum a b)
  | _, _ => None
  end.
Proof. reflexivity. Qed.

(** The readback, from the parts' at the shifted environment, which the
    code's decoding holds. *)
Lemma urb_csum_of j a b rho delta ta tb : cereg rho ->
  urb j (ceval a (cenv_shift dvar rho) (dcomp dvar delta)) ta ->
  urb j (ceval b (cenv_shift dvar rho) (dcomp dvar delta)) tb ->
  urb j (ceval (csum a b) rho delta) (csum ta tb).
Proof.
  intros G (ma & Ha) (mb & Hb); exists (S (S (S (Nat.max ma mb)))).
  cbn [readback]; unfold ceval at 1; rewrite eval_csum; unfold vcode; rewrite rb_csum; cbn [readback_code].
  set (n := Nat.max ma mb); set (r := venv dvar (cat rho (S (S (S n))))).
  assert (Hr : forall m, m <= n -> env_le (venv dvar (cat rho m)) r)
    by (intros m Hm; apply env_le_venv; intros i; apply (cereg_mono _ G); lia).
  rewrite (readback_univ_any _ _ _ _ (fun _ => vbot) dvar).
  rewrite (readback_le ma n (TU j) _ _ _ _ _ (eval n a r (dcomp dvar delta)) _ ltac:(lia)
             (env_le_refl _) (seq_refl _) (fun s => eval_le ma n a _ _ _ s ltac:(lia) (Hr ma ltac:(lia))) Ha).
  rewrite (readback_univ_any _ _ _ _ (fun _ => vbot) dvar).
  rewrite (readback_le mb n (TU j) _ _ _ _ _ (eval n b r (dcomp dvar delta)) _ ltac:(lia)
             (env_le_refl _) (seq_refl _) (fun s => eval_le mb n b _ _ _ s ltac:(lia) (Hr mb ltac:(lia))) Hb).
  reflexivity.
Qed.

(** The readback, from the parts' at the code's environment. *)
Lemma urb_csum j a b rho delta ta tb : cereg rho ->
  urb j (ceval a rho delta) ta -> urb j (ceval b rho delta) tb ->
  urb j (ceval (csum a b) rho delta) (csum ta tb).
Proof.
  intros G Ha Hb; pose proof (ceenv_sym _ _ (ceenv_shift_dvar _ G)) as E.
  pose proof (seq_sym _ _ (dcomp_id_l delta)) as Ed.
  apply urb_csum_of; [exact G | |].
  - refine (urb_eq _ _ _ _ (proj1 (creg_eval _ _ _ (cereg_shift _ _ G))) _ Ha).
    apply comp_eq_eval; [exact E | exact Ed].
  - refine (urb_eq _ _ _ _ (proj1 (creg_eval _ _ _ (cereg_shift _ _ G))) _ Hb).
    apply comp_eq_eval; [exact E | exact Ed].
Qed.

(** Codes of sums read back alike at a universe, at every stage and
    renaming, when their parts do. *)
Lemma urb_rel_csum j a b rho delta a' b' rho' delta' : cereg rho -> cereg rho' ->
  urb_rel j (ceval a rho delta) (ceval a' rho' delta') ->
  urb_rel j (ceval b rho delta) (ceval b' rho' delta') ->
  urb_rel j (ceval (csum a b) rho delta) (ceval (csum a' b') rho' delta').
Proof.
  intros G G' Ha Hb xi sigma.
  destruct (Ha xi sigma) as (ta & A1 & A1'); destruct (Hb xi sigma) as (tb & B1 & B1').
  exists (csum ta tb); split.
  - eapply urb_eq; [apply (cmono_at xi sigma), creg_eval, G | apply comp_eq_sym, comp_eq_eval_kripke, G |].
    apply urb_csum; [apply cereg_ren, cereg_shift, G | |].
    + eapply urb_eq; [apply creg_eval, cereg_ren, cereg_shift, G | apply comp_eq_eval_kripke, G | exact A1].
    + eapply urb_eq; [apply creg_eval, cereg_ren, cereg_shift, G | apply comp_eq_eval_kripke, G | exact B1].
  - eapply urb_eq; [apply (cmono_at xi sigma), creg_eval, G' | apply comp_eq_sym, comp_eq_eval_kripke, G' |].
    apply urb_csum; [apply cereg_ren, cereg_shift, G' | |].
    + eapply urb_eq; [apply creg_eval, cereg_ren, cereg_shift, G' | apply comp_eq_eval_kripke, G' | exact A1'].
    + eapply urb_eq; [apply creg_eval, cereg_ren, cereg_shift, G' | apply comp_eq_eval_kripke, G' | exact B1'].
Qed.

(** * The rules *)

Lemma csem_csum phi Gamma l a a' b b' : csem_tm_eq phi Gamma a a' (TU l) ->
  csem_tm_eq phi Gamma b b' (TU l) -> csem_kan phi Gamma l (csum a b) -> csem_kan phi Gamma l (csum a' b') ->
  csem_tm_eq phi Gamma (csum a b) (csum a' b') (TU l).
Proof.
  intros Ha Hb K K'; pose proof (proj1 (proj1 Ha)) as HG.
  apply (csem_code_lvl _ _ _ _ _ (TSum (TEl a) (TEl b)) (TSum (TEl a') (TEl b')) HG);
    [intros tau n rho delta; reflexivity | intros tau n rho delta; reflexivity | | | exact K | exact K'].
  - pose proof (csem_ty_lvl_sum _ _ _ _ _ _ _ _ HG (csem_el_lvl _ _ _ _ _ Ha) (csem_el_lvl _ _ _ _ _ Hb)) as H.
    rewrite Nat.max_id in H; exact H.
  - intros delta tau rho tau' rho' Hs G G' E; cbn [tm_subst].
    pose proof (proj2 Ha _ _ _ _ _ Hs G G' E) as Ua; apply cper_univ_iff in Ua.
    pose proof (proj2 Hb _ _ _ _ _ Hs G G' E) as Ub; apply cper_univ_iff in Ub.
    exact (urb_rel_csum _ _ _ _ _ _ _ _ _ G G' (proj1 (proj2 Ua)) (proj1 (proj2 Ub))).
Qed.

Corollary csem_el_sum phi Gamma a b l : csem_has_ty phi Gamma (csum a b) (TU l) ->
  csem_ty_eq phi Gamma (TEl (csum a b)) (TSum (TEl a) (TEl b)).
Proof. intros H; apply (csem_el_code _ _ _ _ l H); intros tau n rho delta; reflexivity. Qed.

Lemma csem_lift_sum phi Gamma l a b : csem_has_ty phi Gamma a (TU l) -> csem_has_ty phi Gamma b (TU l) ->
  csem_kan phi Gamma l (csum a b) -> csem_kan phi Gamma (S l) (clift (csum a b)) ->
  csem_tm_eq phi Gamma (clift (csum a b)) (csum (clift a) (clift b)) (TU (S l)).
Proof.
  intros Ha Hb K K'; apply (csem_clift_ccon _ _ _ _ (TSum (TEl a) (TEl b)));
    [apply csem_csum; assumption | intros tau n rho delta; reflexivity | intros tau n rho delta; reflexivity
    | assumption].
Qed.

(** * Examples *)

(** In the empty context, the code of [bool + bool] has the type
    [TU 0], given the Kan clauses of the codes, and so its decoding is
    [bool + bool]. *)
Example csem_csum_bool : (forall Gamma, csem_kan [] Gamma 0 (cbool 0)) -> csem_kan [] [] 0 (csum (cbool 0) (cbool 0)) ->
  csem_ty_eq [] [] (TEl (csum (cbool 0) (cbool 0))) (TSum (TEl (cbool 0)) (TEl (cbool 0))).
Proof.
  intros K0 K; assert (Hb : csem_has_ty [] [] (cbool 0) (TU 0)) by (apply csem_cbool; [exact I | exact (K0 _)]).
  apply (csem_el_sum _ _ _ _ 0); apply csem_csum; [exact Hb | exact Hb | exact K | exact K].
Qed.
