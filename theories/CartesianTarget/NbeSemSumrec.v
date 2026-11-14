(** The semantic rule of sums' eliminator in C5's completeness model:
    congruence ([csem_sumrec]), which with equal sides is its typing
    rule. At each stage both scrutinees read injections into one part
    from then on, where the [sumrec]s are related through their
    branches (NbeSemSumrecBranch.v), or one neutral, where both read
    the neutral [sumrec] of common readbacks (NbeSemSumrecNe.v), so
    reflection relates them ([cper_reflect]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemIf.v ([csem_if]), whose
    scrutinee reads a constant or a neutral normal form at each stage
    where [sumrec]'s reads an injection or a neutral at a sum. C4 has
    no sums.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Arith.
From Loquat.CartesianTarget Require Import NbeSemSumrecNe NbeSemSumrecBranch NbeSemSum
  NbeSemMotive NbeCperStat NbeKanSumLaws NbeRbSum NbeShiftLaws Typing.

(** A value whose renaming by the identity is a neutral is that
    neutral. *)
Lemma rd_ren_id_ne x A rho delta e : rd_ren (fun n => n) x = RNe A rho delta e ->
  exists rho1, x = RNe A rho1 delta e.
Proof. destruct x; cbn; intros H; try discriminate; inversion H; subst; rewrite tm_ren_id; eauto. Qed.

(** A scrutinee that reads an injection into a part at the stage [σ],
    with a head that persists, reads one at every stage after [σ]. *)
Lemma cpart_later (bp : bool) sigma t rho delta : cereg rho ->
  cstab (cren (fun n => n) (comp_shift sigma (ceval t rho delta))) ->
  cpart bp (cren (fun n => n) (comp_shift sigma (ceval t rho delta))) ->
  forall s, cpart bp (comp_shift s (ceval t (cenv_shift sigma rho) (dcomp sigma delta))).
Proof.
  intros G St P s.
  apply (cpart_ext _ (comp_shift s (cren (fun n => n) (comp_shift sigma (ceval t rho delta))))).
  - intros m s'; exact (comp_eq_trans _ _ _ (fun m0 s0 => rd_ren_id _) (comp_eq_shift_eval sigma t rho delta G)
                          m (dcomp s' s)).
  - destruct bp; [exact (proj1 (St s) P) | exact (proj1 (proj2 (St s)) P)].
Qed.

(** Congruence: related motives, branches and scrutinees give related
    [sumrec]s, at the motive's instance at the left scrutinee. *)
Theorem csem_sumrec phi Gamma A B C C' l l' r r' u u' :
  csem_ty_eq phi (TSum A B :: Gamma) C C' ->
  csem_tm_eq phi (A :: Gamma) l l' (sumrec_inl_ty C) -> csem_tm_eq phi (B :: Gamma) r r' (sumrec_inr_ty C) ->
  csem_tm_eq phi Gamma u u' (TSum A B) ->
  csem_tm_eq phi Gamma (sumrec C l r u) (sumrec C' l' r' u') (ty_subst1 u C).
Proof.
  intros HC Hl Hr Hu.
  destruct (proj2 HC) as (l1 & H1); destruct (proj2 (csem_ty_wf_l _ _ _ _ HC)) as (l2 & H2).
  pose proof (csem_ty_lvl_cumu _ _ _ (Nat.max l1 l2) _ _ (Nat.le_max_l _ _) H1) as HCm.
  pose proof (csem_ty_lvl_cumu _ _ _ (Nat.max l1 l2) _ _ (Nat.le_max_r _ _) H2) as HCl.
  pose proof (csem_tm_trans _ _ _ _ _ _ Hu (csem_tm_sym _ _ _ _ _ Hu)) as Huu.
  split.
  - split; [exact (proj1 (proj1 Hu)) |]; exists (Nat.max l1 l2);
      intros delta tau rho tau' rho' Hs G G' E.
    rewrite !ty_subst_subst1, !ty_subst1_up.
    exact (cmot_scons _ _ _ _ _ _ HCl _ _ _ _ _ _ _ Hs G G' E (proj2 Huu _ _ _ _ _ Hs G G' E)).
  - intros delta tau rho tau' rho' Hs G G' E.
    rewrite ty_subst_subst1, ty_subst1_up; cbn [tm_subst].
    pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ (proj1 (proj1 Hu)) Hs) G G' E) as El.
    apply (cper_reflect (Nat.max l1 l2)); [exact G | | apply creg_eval, G | apply creg_eval, G' |].
    { exact (cmot_scons _ _ _ _ _ _ HCl _ _ _ _ _ _ _ Hs G G El (proj2 Huu _ _ _ _ _ Hs G G El)). }
    intros sigma.
    pose proof (proj2 Hu delta tau rho tau' rho' Hs G G' E) as Hx; cbn [ty_subst] in Hx.
    pose proof Hx as (k & R & D & _).
    destruct (proj1 (cper_sum_iff _ _ _ _ _ _ _ _ G D) Hx) as (_ & _ & Sx & _).
    destruct (Sx (fun n => n) sigma) as (St & St' & Hh).
    (* Injections into one part: through the branches, at the stage. *)
    assert (Hinj : forall bp : bool,
      cpart bp (cren (fun n => n) (comp_shift sigma (ceval (tm_subst tau u) rho delta))) ->
      cpart bp (cren (fun n => n) (comp_shift sigma (ceval (tm_subst tau' u') rho' delta))) ->
      cper (ty_subst (scons (tm_subst tau u) tau) C) (cenv_shift sigma rho) (dcomp sigma delta)
        (comp_shift sigma (ceval (sumrec (ty_subst (up tau) C) (tm_subst (up tau) l) (tm_subst (up tau) r)
                                     (tm_subst tau u)) rho delta))
        (comp_shift sigma (ceval (sumrec (ty_subst (up tau') C') (tm_subst (up tau') l') (tm_subst (up tau') r')
                                     (tm_subst tau' u')) rho' delta))).
    { intros bp P P'.
      pose proof (cereg_shift sigma _ G) as G1.
      refine (cper_ext _ _ _ _ _ _ _ G1 (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G))
                (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G')) (creg_shift _ _ (creg_eval _ _ _ G))
                (creg_shift _ _ (creg_eval _ _ _ G'))
                (sumrec_inj _ _ _ _ _ _ _ _ _ _ _ _ _ HCl Hu Hl Hr _ _ _ _ _ (csat_comp _ sigma _ Hs) G1
                   (cereg_shift sigma _ G') (csem_shift _ _ _ _ _ _ _ sigma (proj1 (proj1 Hu)) Hs G G' E) bp
                   (cpart_later bp _ _ _ _ G St P) (cpart_later bp _ _ _ _ G' St' P'))). }
    destruct Hh as [(Il & Il' & _) | [(Ir & Ir' & _) | (e & Ne & Ne')]];
      [right; exact (Hinj true Il Il') | right; exact (Hinj false Ir Ir') | left].
    (* One neutral. *)
    destruct Ne as (m1 & A1 & B1 & N1 & d1 & Eb); destruct Ne' as (m1' & A1' & B1' & N1' & d1' & Eb').
    cbn [cren comp_shift vren vshift] in Eb, Eb'.
    destruct (rd_ren_id_ne _ _ _ _ _ Eb) as (N0 & Eb0); destruct (rd_ren_id_ne _ _ _ _ _ Eb') as (N0' & Eb0').
    exact (sumrec_stage_ne _ _ _ _ _ _ _ _ _ _ _ _ _ HCm HCl Hu Hl Hr _ _ _ _ _ Hs G G' E sigma e
             _ _ _ _ _ _ _ _ _ _ Eb0 Eb0').
Qed.

(** * Examples *)

(** At the empty context, [sumrec] over the constant family [bool] at
    a left injection, with both branches the bound variable, is typed
    at the motive's instance. *)
Example csem_sumrec_inl_bool :
  csem_has_ty nil nil (sumrec TBool (var 0) (var 0) (tinl ttrue)) (ty_subst1 (tinl ttrue) TBool).
Proof.
  assert (H0 : csem_ctx nil nil) by apply csem_ctx_nil.
  assert (HB : csem_wf_ty nil nil TBool) by (apply csem_bool, H0).
  assert (HB1 : csem_ctx nil (TBool :: nil)) by (apply csem_ctx_cons; assumption).
  apply csem_sumrec with (A := TBool) (B := TBool).
  - apply csem_bool, csem_ctx_cons; [exact H0 | apply csem_ty_sum; exact HB].
  - apply csem_var; [exact HB1 | constructor].
  - apply csem_var; [exact HB1 | constructor].
  - apply csem_inl; [exact HB | apply csem_true, H0].
Qed.
