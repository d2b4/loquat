(** The readback at a universe of the codes of [Π] and [Σ] in C4's
    completeness model (C4's Norm, part (n3d8e5a), docs/plans/c4-norm.md):
    such a code reads back at [TU j] from the readback of its domain's
    code and of its family's code at the fresh variable, reflected at
    the domain's decoding (Evaluation.v's [readback_code]); and two
    such codes are related by [urb_rel] (NbePer.v), which [urel] asks,
    when their parts are.

    Source: Written here. C3 (CartesianCircle) has no universes; the
    proof follows the readback of [Π] types in NbeRbPi.v's
    [crbty_pi_of], at [readback_code] in place of [readback_ty].

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSemCodes, CartesianUniverses.NbePerLaws,
    CartesianUniverses.NbeNeApp, CartesianUniverses.NbeSubst, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianUniverses Require Export NbeSemCodes.
From Loquat.CartesianUniverses Require Import NbePerLaws NbeNeApp NbeSubst.
Import ListNotations.

(** Readback at a universe reads neither its environment nor its
    stage. *)
Lemma readback_univ_any n j rho delta rho' delta' v :
  readback n (TU j) rho delta v = readback n (TU j) rho' delta' v.
Proof. destruct n; reflexivity. Qed.

(** A code's readback at any fuel, environment and stage, at a
    universe, is its reading there. *)
Lemma urb_read_eq m j rho delta c n u : cmono c ->
  readback m (TU j) rho delta (c m) = Some n -> urb j c u -> n = u.
Proof.
  intros M H U; refine (urb_unique _ _ _ _ M _ U).
  exists m; rewrite (readback_univ_any m j (fun _ => vbot) dvar rho delta); exact H.
Qed.

(** The environment of a family under [ρ], extended by the fresh
    variable reflected at the domain [A]: the environment at which the
    readback of a code of [Π] or [Σ] reads its family's code. *)
Definition cfresh (A : ty) (rho : cenv) (delta : stage) : cenv :=
  ccons (creflect A (cenv_ren S rho) delta (var 0)) (cenv_ren S rho).

(** * Codes with a binder *)

(** A code [code a b] that evaluates to the code of [K (TEl a) (TEl b)]
    and reads back as [k] of its parts, as the codes of [Π] and [Σ]
    do. *)
Section Binder.
  Variables (K : ty -> ty -> ty) (k : tm -> tm -> tm) (code : tm -> tm -> tm).
  Hypothesis eval_code : forall n a b rho delta,
    eval (S n) (code a b) rho delta = vcode (K (TEl a) (TEl b)) rho delta.
  Hypothesis rb_code : forall n l A B rho delta, readback_code (S n) l (K A B) rho delta =
    match readback_code n l A rho delta,
          readback_code n l B (econs (vreflect n A (renv S rho) delta (var 0)) (renv S rho)) delta with
    | Some a, Some b => Some (k a b)
    | _, _ => None
    end.

  (** The readback, from the parts' at the shifted environment, which
      the code's decoding holds. *)
  Lemma urb_bind_of j a b rho delta ta tb : cereg rho ->
    urb j (ceval a (cenv_shift dvar rho) (dcomp dvar delta)) ta ->
    urb j (ceval b (cfresh (TEl a) (cenv_shift dvar rho) (dcomp dvar delta)) (dcomp dvar delta)) tb ->
    urb j (ceval (code a b) rho delta) (k ta tb).
  Proof.
    intros G (ma & Ha) (mb & Hb); exists (S (S (S (Nat.max ma mb)))).
    cbn [readback]; unfold ceval at 1; rewrite eval_code; unfold vcode; rewrite rb_code; cbn [readback_code].
    set (n := Nat.max ma mb); set (r := venv dvar (cat rho (S (S (S n))))).
    assert (Hr : forall m, m <= n -> env_le (venv dvar (cat rho m)) r)
      by (intros m Hm; apply env_le_venv; intros i; apply (cereg_mono _ G); lia).
    rewrite (readback_univ_any _ _ _ _ (fun _ => vbot) dvar).
    rewrite (readback_le ma n (TU j) _ _ _ _ _ (eval n a r (dcomp dvar delta)) _ ltac:(lia)
               (env_le_refl _) (seq_refl _) (fun s => eval_le ma n a _ _ _ s ltac:(lia) (Hr ma ltac:(lia))) Ha).
    rewrite (readback_univ_any _ _ _ _ (fun _ => vbot) dvar).
    assert (Hx : env_le (cat (cfresh (TEl a) (cenv_shift dvar rho) (dcomp dvar delta)) mb)
                   (econs (vreflect (S n) (TEl a) (renv S r) (dcomp dvar delta) (var 0)) (renv S r))).
    { assert (Hs : env_le (cat (cenv_ren S (cenv_shift dvar rho)) mb) (renv S r))
        by (apply env_le_renv, Hr; lia).
      intros [| i]; [| apply Hs].
      exact (vreflect_le mb (S n) (TEl a) _ _ _ _ (var 0) ltac:(lia) Hs (seq_refl _)). }
    rewrite (readback_le mb n (TU j) _ _ _ _ _
               (eval n b (econs (vreflect (S n) (TEl a) (renv S r) (dcomp dvar delta) (var 0)) (renv S r))
                  (dcomp dvar delta)) _ ltac:(lia) (env_le_refl _) (seq_refl _)
               (fun s => eval_le mb n b _ _ _ s ltac:(lia) Hx) Hb).
    reflexivity.
  Qed.

  (** The readback, from the parts' at the code's environment. *)
  Lemma urb_bind j a b rho delta ta tb : cereg rho ->
    urb j (ceval a rho delta) ta ->
    urb j (ceval b (cfresh (TEl a) rho delta) delta) tb ->
    urb j (ceval (code a b) rho delta) (k ta tb).
  Proof.
    intros G Ha Hb; pose proof (ceenv_sym _ _ (ceenv_shift_dvar _ G)) as E.
    pose proof (seq_sym _ _ (dcomp_id_l delta)) as Ed.
    apply urb_bind_of; [exact G | |].
    - refine (urb_eq _ _ _ _ (proj1 (creg_eval _ _ _ (cereg_shift _ _ G))) _ Ha).
      apply comp_eq_eval; [exact E | exact Ed].
    - refine (urb_eq _ _ _ _ (proj1 (creg_eval _ _ _ (cereg_ccons _ _ (creg_reflect _ _ _ _
                (cereg_ren _ _ (cereg_shift _ _ G))) (cereg_ren _ _ (cereg_shift _ _ G))))) _ Hb).
      apply comp_eq_eval; [| exact Ed].
      apply ceenv_ccons; [apply creflect_ext; [apply ceenv_ren, E | exact Ed] | apply ceenv_ren, E].
  Qed.

  (** Two such codes read back alike at every stage and renaming. *)
  Lemma urb_rel_bind j a b rho delta a' b' rho' delta' : cereg rho -> cereg rho' ->
    urb_rel j (ceval a rho delta) (ceval a' rho' delta') ->
    (forall xi sigma, exists tb,
       urb j (ceval b (cfresh (TEl a) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
                (dcomp sigma delta)) tb /\
       urb j (ceval b' (cfresh (TEl a') (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta'))
                (dcomp sigma delta')) tb) ->
    urb_rel j (ceval (code a b) rho delta) (ceval (code a' b') rho' delta').
  Proof.
    intros G G' Ha Hb xi sigma.
    destruct (Ha xi sigma) as (ta & A1 & A1'); destruct (Hb xi sigma) as (tb & B1 & B1').
    exists (k ta tb); split.
    - eapply urb_eq; [apply (cmono_at xi sigma), creg_eval, G | apply comp_eq_sym, comp_eq_eval_kripke, G |].
      apply urb_bind; [apply cereg_ren, cereg_shift, G | | exact B1].
      eapply urb_eq; [apply creg_eval, cereg_ren, cereg_shift, G | apply comp_eq_eval_kripke, G | exact A1].
    - eapply urb_eq; [apply (cmono_at xi sigma), creg_eval, G' | apply comp_eq_sym, comp_eq_eval_kripke, G' |].
      apply urb_bind; [apply cereg_ren, cereg_shift, G' | | exact B1'].
      eapply urb_eq; [apply creg_eval, cereg_ren, cereg_shift, G' | apply comp_eq_eval_kripke, G' | exact A1'].
  Qed.
End Binder.

(** * The codes of [Π] and [Σ] *)

Lemma eval_cpi n a b rho delta : eval (S n) (cpi a b) rho delta = vcode (TPi (TEl a) (TEl b)) rho delta.
Proof. reflexivity. Qed.

Lemma eval_csigma n a b rho delta :
  eval (S n) (csigma a b) rho delta = vcode (TSigma (TEl a) (TEl b)) rho delta.
Proof. reflexivity. Qed.

Lemma rb_cpi n l A B rho delta : readback_code (S n) l (TPi A B) rho delta =
  match readback_code n l A rho delta,
        readback_code n l B (econs (vreflect n A (renv S rho) delta (var 0)) (renv S rho)) delta with
  | Some a, Some b => Some (cpi a b)
  | _, _ => None
  end.
Proof. reflexivity. Qed.

Lemma rb_csigma n l A B rho delta : readback_code (S n) l (TSigma A B) rho delta =
  match readback_code n l A rho delta,
        readback_code n l B (econs (vreflect n A (renv S rho) delta (var 0)) (renv S rho)) delta with
  | Some a, Some b => Some (csigma a b)
  | _, _ => None
  end.
Proof. reflexivity. Qed.

(** Codes of [Π] read back alike at a universe, at every stage and
    renaming, when their domains do, and their families do at the
    fresh variable. *)
Corollary urb_rel_cpi j a b rho delta a' b' rho' delta' : cereg rho -> cereg rho' ->
  urb_rel j (ceval a rho delta) (ceval a' rho' delta') ->
  (forall xi sigma, exists tb,
     urb j (ceval b (cfresh (TEl a) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
              (dcomp sigma delta)) tb /\
     urb j (ceval b' (cfresh (TEl a') (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta'))
              (dcomp sigma delta')) tb) ->
  urb_rel j (ceval (cpi a b) rho delta) (ceval (cpi a' b') rho' delta').
Proof. exact (urb_rel_bind _ _ _ eval_cpi rb_cpi j a b rho delta a' b' rho' delta'). Qed.

Corollary urb_rel_csigma j a b rho delta a' b' rho' delta' : cereg rho -> cereg rho' ->
  urb_rel j (ceval a rho delta) (ceval a' rho' delta') ->
  (forall xi sigma, exists tb,
     urb j (ceval b (cfresh (TEl a) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
              (dcomp sigma delta)) tb /\
     urb j (ceval b' (cfresh (TEl a') (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta'))
              (dcomp sigma delta')) tb) ->
  urb_rel j (ceval (csigma a b) rho delta) (ceval (csigma a' b') rho' delta').
Proof. exact (urb_rel_bind _ _ _ eval_csigma rb_csigma j a b rho delta a' b' rho' delta'). Qed.

(** * Examples *)

(** The code of [bool → bool] reads back at [TU 0] as itself. *)
Example urb_cpi_bool rho delta : cereg rho ->
  urb 0 (ceval (cpi (cbool 0) (cbool 0)) rho delta) (cpi (cbool 0) (cbool 0)).
Proof.
  intros G; apply (urb_bind _ _ _ eval_cpi rb_cpi); [exact G | exists 2; reflexivity | exists 2; reflexivity].
Qed.
