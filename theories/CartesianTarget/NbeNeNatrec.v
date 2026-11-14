(** The natural numbers' eliminator [natrec] in C5's completeness model
    at a scrutinee reading a normal form that is neither zero nor a
    successor: from a fuel at which the scrutinee reads it at a stage,
    and the motive, the base and the step read back (the step under the
    predecessor's variable and the recursive call reflected at the
    motive), [natrec] reads the neutral [natrec] of those readbacks and
    that form, reflected at the motive under the scrutinee
    ([ceval_natrec_ne]), up to the fuel ([rcof_natrec_ne]), and so is a
    neutral of any closure equal to the motive's ([cneu_natrec]). A part
    of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemEmptyrec.v, the empty
    type's eliminator at a normal form, and NbeNeSumrec.v, whose
    branches read back under reflected variables as the base and the
    step do here. C4 has no natural numbers.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianTarget Require Import NbeSemIfStage.

(** * [natrec] at a scrutinee reading a normal form *)

Lemma eval_natrec n C z s u rho delta sigma :
  eval (S n) (natrec C z s u) rho delta sigma =
  vnatrec n C s (venv sigma rho) (dcomp sigma delta) (vshift sigma (eval n z rho delta))
    (vshift sigma (eval n u rho delta)).
Proof. reflexivity. Qed.

(** At a normal form that is neither zero nor a successor, [natrec]
    reads the neutral [natrec] of the readbacks of the motive, the base
    and the step. *)
Lemma vnatrec_ne n C s rho delta wz x e TC tz ts :
  x dvar = RNf e -> e <> tzero -> (forall t, e <> tsucc t) ->
  readback_ty n C (econs vvar0 (renv S rho)) delta = Some TC ->
  readback n C (econs vzero rho) delta wz = Some tz ->
  readback n C (econs (fun _ => RNf (tsucc (var 1))) (renv S (renv S rho))) delta
    (eval n s (econs (vreflect n C (econs (fun _ => RNf (var 1)) (renv S (renv S rho))) delta (var 0))
       (econs (fun _ => RNf (var 1)) (renv S (renv S rho)))) delta) = Some ts ->
  vnatrec (S n) C s rho delta wz x = reflect n C (econs x rho) delta (natrec TC tz ts e).
Proof.
  intros E Hz Hs E0 E1 E2; cbn [vnatrec]; rewrite E.
  unfold vreflect in E2; cbv beta in E2.
  destruct e; try (exfalso; now apply Hz); try (exfalso; eapply Hs; reflexivity);
    rewrite E0, E1, E2; reflexivity.
Qed.

Section Ne.

(** The scrutinee reads [e] at the stage [sigma] from some fuel on;
    the motive reads back under a variable, the base at zero, and the
    step under the predecessor's variable [cvn] and the recursive call
    reflected at the motive, at the successor of that variable. *)

Variables (C : ty) (z s u : tm) (rho : cenv) (delta sigma : stage) (e : tm) (TC : ty) (tz ts : tm).

Local Notation rS := (cenv_shift sigma rho).
Local Notation rS2 := (cenv_ren S (cenv_ren S (cenv_shift sigma rho))).
Local Notation cvn := (fun (_ : nat) (_ : stage) => RNf (var 1)).

Hypotheses (G : cereg rho)
  (Hb : exists m0, forall m, m0 <= m -> ceval u rho delta m (dcomp dvar sigma) = RNf e)
  (Hz : e <> tzero) (Hs : forall t, e <> tsucc t)
  (H0 : crbty C (ccons (fun _ => vvar0) (cenv_ren S rS)) (dcomp sigma delta) TC)
  (H1 : crb C (ccons (fun _ => vzero) rS) (dcomp sigma delta) (comp_shift sigma (ceval z rho delta)) tz)
  (H2 : crb C (ccons (fun _ _ => RNf (tsucc (var 1))) rS2) (dcomp sigma delta)
     (ceval s (ccons (creflect C (ccons cvn rS2) (dcomp sigma delta) (var 0)) (ccons cvn rS2))
        (dcomp sigma delta)) ts).

(** From a fuel at which all of these hold, [natrec] reads the neutral
    [natrec] reflected at the motive under the scrutinee. *)
Lemma ceval_natrec_ne : exists m0, forall n, m0 <= n ->
  ceval (natrec C z s u) rho delta (S (S n)) sigma
  = reflect n C (econs (vshift sigma (eval (S n) u (cat rho (S (S n))) delta))
                  (venv sigma (cat rho (S (S n))))) (dcomp sigma delta) (natrec TC tz ts e).
Proof.
  destruct Hb as (m0 & Hb'); destruct H0 as (k0 & E0); destruct H1 as (k1 & E1);
    destruct H2 as (k2 & E2).
  pose proof (cereg_mono _ G) as Mr.
  exists (Nat.max m0 (Nat.max k0 (Nat.max k1 k2))); intros n Hn.
  assert (HR : forall k, k <= S n -> forall j, vle (cat rS k j) (venv sigma (cat rho (S (S n))) j))
    by (intros k Hk j s'; apply Mr; lia).
  unfold ceval; rewrite eval_natrec; apply vnatrec_ne; [| exact Hz | exact Hs | | |].
  - pose proof (eval_le (S n) (S n) u (cat rho (S n)) (cat rho (S (S n))) delta
      (dcomp dvar sigma) ltac:(lia) (cat_le rho (S n) (S (S n)) G ltac:(lia))) as L.
    unfold ceval in Hb'; rewrite Hb' in L by lia; exact L.
  - revert E0; apply readback_ty_le; [lia | | apply seq_refl].
    intros [| j] s'; [apply rle_refl |]; apply rle_ren, Mr; lia.
  - revert E1; apply readback_le; [lia | | apply seq_refl |].
    + intros [| j] s'; [apply rle_refl | apply HR; lia].
    + intros s'; apply eval_le; [lia | apply cat_le; [exact G | lia]].
  - revert E2; apply readback_le; [lia | | apply seq_refl |].
    + intros [| j] s'; [apply rle_refl |]; apply rle_ren, rle_ren, Mr; lia.
    + intros s'; apply eval_le; [lia |]; intros [| [| j]] s''; [| apply rle_refl |].
      * apply reflect_le; [lia | | apply seq_refl].
        intros [| j] s3; [apply rle_refl |]; apply rle_ren, rle_ren, Mr; lia.
      * apply rle_ren, rle_ren, Mr; lia.
Qed.

(** So at that stage [natrec] reads, up to the fuel, the neutral
    [natrec] reflected at the motive under the scrutinee shifted to
    the stage. *)
Lemma rcof_natrec_ne :
  rcof (fun m => ceval (natrec C z s u) rho delta m sigma)
    (fun m => reflect m C (cat (ccons (comp_shift sigma (ceval u rho delta)) (cenv_shift sigma rho)) m)
       (dcomp sigma delta) (natrec TC tz ts e)).
Proof.
  destruct ceval_natrec_ne as (m0 & E).
  pose proof (cereg_mono _ G) as Mr.
  split; intros m; exists (S (S (Nat.max m m0))).
  - eapply rle_trans; [apply (cmono_eval _ _ _ Mr m (S (S (Nat.max m m0)))); lia |].
    rewrite E by lia; apply reflect_le; [lia | | apply seq_refl].
    intros [| j] s'; [| apply rle_refl]; apply eval_le; [lia | apply env_le_refl].
  - rewrite E by lia; apply reflect_le; [lia | | apply seq_refl].
    intros [| j] s'; [apply eval_le; [lia | apply cat_le; [exact G | lia]] |].
    apply Mr; lia.
Qed.

(** And that closure is equal to [(A, ρ', δ')] at the level [k]. *)
Lemma cneu_natrec k A rho' delta' :
  cteq k A rho' delta' C (ccons (comp_shift sigma (ceval u rho delta)) (cenv_shift sigma rho))
    (dcomp sigma delta) ->
  cneu k (uels k) A rho' delta' (ceval (natrec C z s u) rho delta) sigma (natrec TC tz ts e).
Proof.
  intros (R1 & T).
  exists C, (ccons (comp_shift sigma (ceval u rho delta)) (cenv_shift sigma rho)), (dcomp sigma delta), R1.
  split; [apply cereg_ccons; [apply creg_shift, creg_eval, G | apply cereg_shift, G] |].
  exact (Logic.conj T rcof_natrec_ne).
Qed.

End Ne.

(** * Examples *)

(** At zero, [natrec] reads its base. *)
Example vnatrec_zero n C s rho delta wz x :
  x dvar = RNf tzero -> vnatrec (S n) C s rho delta wz x = wz dvar.
Proof. intros E; cbn [vnatrec]; rewrite E; reflexivity. Qed.
