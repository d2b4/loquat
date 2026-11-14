(** The natural numbers' eliminator [natrec] in C5's completeness model
    over computations of its base and scrutinee ([cnatrec]), cofinal
    with an evaluated [natrec] ([ccof_natrec]) and regular over regular
    computations ([creg_cnatrec]), and at a scrutinee reading a normal
    form that is neither zero nor a successor: from a fuel at which the
    scrutinee reads it at a stage, and the motive, the base and the
    step read back (the step under the predecessor's variable and the
    recursive call reflected at the motive), [cnatrec] reads the
    neutral [natrec] of those readbacks and that form, reflected at the
    motive under the scrutinee ([cnatrec_ne]), up to the fuel
    ([rcof_cnatrec_ne]), and so is a neutral of any closure equal to
    the motive's ([cneu_cnatrec]). Over computations, not terms, since
    [natrec]'s congruence inducts on predecessors, which are no terms'
    values (NbeNatrecStep.v). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemEmptyrec.v, the empty
    type's eliminator at a normal form, and NbeNeSumrec.v, whose
    branches read back under reflected variables as the base and the
    step do here. C4 has no natural numbers.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianTarget Require Import NbeSemIfStage EvalStageExt.

(** * [natrec] over a computation *)

(** The predecessor of a computation, reading by reading. *)
Definition cpred (c : comp) : comp := fun m => vpred (c m).

(** [natrec] with motive [C] and step [s] under [E] and [δ], over the
    base [wz] and the scrutinee [x], each read one fuel below. *)
Definition cnatrec (C : ty) (s : tm) (E : cenv) (delta : stage) (wz x : comp) : comp :=
  fun m sigma =>
    match m with
    | 0 => RBot
    | S n => vnatrec n C s (venv sigma (cat E m)) (dcomp sigma delta) (vshift sigma (wz n)) (vshift sigma (x n))
    end.

(** An evaluated [natrec] reads [vnatrec] one fuel below. *)
Lemma eval_natrec n C z s u rho delta sigma :
  eval (S n) (natrec C z s u) rho delta sigma =
  vnatrec n C s (venv sigma rho) (dcomp sigma delta) (vshift sigma (eval n z rho delta))
    (vshift sigma (eval n u rho delta)).
Proof. reflexivity. Qed.

(** An evaluated [natrec] is cofinal with [natrec] over its evaluated
    base and scrutinee. *)
Lemma ccof_natrec C z s u rho delta : cereg rho ->
  ccof (ceval (natrec C z s u) rho delta) (cnatrec C s rho delta (ceval z rho delta) (ceval u rho delta)).
Proof.
  intros G; split; intros [| n]; [exists 0; intros sigma; exact I | | exists 0; intros sigma; exact I |].
  - exists (S (S n)); intros sigma; unfold ceval; rewrite eval_natrec; cbn [cnatrec].
    apply vnatrec_le; try lia; try apply seq_refl.
    all: first [apply env_le_venv, cat_le; [exact G | lia]
               | apply vle_shift; intros s'; apply eval_le; [lia | apply cat_le; [exact G | lia]]].
  - exists (S n); intros sigma; unfold ceval; rewrite eval_natrec; cbn [cnatrec].
    apply vnatrec_le; try lia; try apply seq_refl.
    all: first [apply env_le_refl
               | apply vle_shift; intros s'; apply eval_le; [lia | apply cat_le; [exact G | lia]]].
Qed.

(** [natrec] over regular computations is regular. *)
Lemma creg_cnatrec C s E delta wz x : cereg E -> creg wz -> creg x -> creg (cnatrec C s E delta wz x).
Proof.
  intros G (Mz & Vz) (Mx & Vx); split.
  - intros [| n] [| n'] Hn sigma; try exact I; [lia |]; cbn [cnatrec].
    apply vnatrec_le; try lia; try apply seq_refl.
    all: first [apply env_le_venv, cat_le; [exact G | lia] | apply vle_shift; first [apply Mz; lia | apply Mx; lia]].
  - intros [| n] sigma sigma' Hs; [reflexivity | cbn [cnatrec]].
    apply (proj1 (proj2 (proj2 (proj2 (proj2 (eval_vrel n)))))); [| apply dcomp_seq; [exact Hs | apply seq_refl] | |].
    + apply erel_venv; [intros k; exact (proj2 (G k) (S n)) | exact Hs].
    + apply vrel_shift; [apply Vz | exact Hs].
    + apply vrel_shift; [apply Vx | exact Hs].
Qed.

(** [natrec] grows with its fuel over monotone computations. *)
Lemma cnatrec_mono C s E delta wz x sigma : cereg E -> cmono wz -> cmono x ->
  forall m m', m <= m' -> rle (cnatrec C s E delta wz x m sigma) (cnatrec C s E delta wz x m' sigma).
Proof.
  intros G Rz Mx m m' Hm; destruct m as [| n]; [exact I |]; destruct m' as [| n']; [lia |]; cbn [cnatrec].
  apply vnatrec_le; try lia; try apply seq_refl.
  all: first [apply env_le_venv, cat_le; [exact G | lia]
             | apply vle_shift; first [apply Rz; lia | apply Mx; lia]].
Qed.

(** * [natrec] at a scrutinee reading a normal form *)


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

(** The scrutinee [x] reads [e] at the stage [sigma] from some fuel on;
    the motive reads back under a variable, the base [wz] at zero, and
    the step under the predecessor's variable [cvn] and the recursive
    call reflected at the motive, at the successor of that variable. *)

Variables (C : ty) (s : tm) (E : cenv) (delta sigma : stage) (wz x : comp) (e : tm) (TC : ty) (tz ts : tm).

Local Notation rS := (cenv_shift sigma E).
Local Notation rS2 := (cenv_ren S (cenv_ren S (cenv_shift sigma E))).
Local Notation cvn := (fun (_ : nat) (_ : stage) => RNf (var 1)).

Hypotheses (G : cereg E) (Mz : cmono wz) (Rx : creg x)
  (Hb : exists m0, forall m, m0 <= m -> x m (dcomp dvar sigma) = RNf e)
  (Hz : e <> tzero) (Hs : forall t, e <> tsucc t)
  (H0 : crbty C (ccons (fun _ => vvar0) (cenv_ren S rS)) (dcomp sigma delta) TC)
  (H1 : crb C (ccons (fun _ => vzero) rS) (dcomp sigma delta) (comp_shift sigma wz) tz)
  (H2 : crb C (ccons (fun _ _ => RNf (tsucc (var 1))) rS2) (dcomp sigma delta)
     (ceval s (ccons (creflect C (ccons cvn rS2) (dcomp sigma delta) (var 0)) (ccons cvn rS2))
        (dcomp sigma delta)) ts).

(** From a fuel at which all of these hold, [natrec] reads the neutral
    [natrec] reflected at the motive under the scrutinee. *)
Lemma cnatrec_ne : exists m0, forall n, m0 <= n ->
  cnatrec C s E delta wz x (S (S n)) sigma
  = reflect n C (econs (vshift sigma (x (S n))) (venv sigma (cat E (S (S n))))) (dcomp sigma delta)
      (natrec TC tz ts e).
Proof.
  destruct Hb as (m0 & Hb'); destruct H0 as (k0 & E0); destruct H1 as (k1 & E1);
    destruct H2 as (k2 & E2).
  pose proof (cereg_mono _ G) as Mr.
  exists (Nat.max m0 (Nat.max k0 (Nat.max k1 k2))); intros n Hn.
  cbn [cnatrec]; apply vnatrec_ne; [apply Hb'; lia | exact Hz | exact Hs | | |].
  - revert E0; apply readback_ty_le; [lia | | apply seq_refl].
    intros [| j] s'; [apply rle_refl |]; apply rle_ren, Mr; lia.
  - revert E1; apply readback_le; [lia | | apply seq_refl |].
    + intros [| j] s'; [apply rle_refl | apply Mr; lia].
    + intros s'; apply Mz; lia.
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
Lemma rcof_cnatrec_ne :
  rcof (fun m => cnatrec C s E delta wz x m sigma)
    (fun m => reflect m C (cat (ccons (comp_shift sigma x) rS) m) (dcomp sigma delta) (natrec TC tz ts e)).
Proof.
  destruct cnatrec_ne as (m0 & Hm).
  pose proof (cereg_mono _ G) as Mr.
  split; intros m; exists (S (S (Nat.max m m0))).
  - eapply rle_trans; [apply (cnatrec_mono C s E delta wz x sigma G Mz (proj1 Rx) m (S (S (Nat.max m m0)))); lia |].
    rewrite Hm by lia; apply reflect_le; [lia | | apply seq_refl].
    intros [| j] s'; [apply (proj1 Rx); lia | apply rle_refl].
  - rewrite Hm by lia; apply reflect_le; [lia | | apply seq_refl].
    intros [| j] s'; [apply (proj1 Rx); lia | apply Mr; lia].
Qed.

(** And that closure is equal to [(A, ρ', δ')] at the level [k]. *)
Lemma cneu_cnatrec k A rho' delta' :
  cteq k A rho' delta' C (ccons (comp_shift sigma x) rS) (dcomp sigma delta) ->
  cneu k (uels k) A rho' delta' (cnatrec C s E delta wz x) sigma (natrec TC tz ts e).
Proof.
  intros (R1 & T).
  exists C, (ccons (comp_shift sigma x) rS), (dcomp sigma delta), R1.
  split; [apply cereg_ccons; [apply creg_shift, Rx | apply cereg_shift, G] |].
  exact (Logic.conj T rcof_cnatrec_ne).
Qed.

End Ne.

(** * Examples *)

(** At zero, [natrec] reads its base. *)
Example vnatrec_zero n C s rho delta wz x :
  x dvar = RNf tzero -> vnatrec (S n) C s rho delta wz x = wz dvar.
Proof. intros E; cbn [vnatrec]; rewrite E; reflexivity. Qed.
