(** The semantic rules of Glue types in C2-Plain's completeness model:
    formation and its congruence ([TE_glue], with [W_glue] as a
    corollary), and a Glue type where its cofibration holds
    ([TE_glue_face]) (NbeSemJudg.v states the judgments). Off the
    cofibration, the relation of Glue closures (NbePerGlue.v's [gteq])
    is built at each later stage, and after each renaming, from the
    premises: those under the cofibration give the parts at [T] and
    both open terms of the equivalences where it holds, and
    NbeUnglueCross.v the interchange of [unglue]s.

    Source: Written here, following C2's NbeSemGlueTy.v (CartesianGlue)
    for the fragment. C2's file follows C1c's NbeSemForm.v
    (CartesianPiSigma), whose rules of [Π] and [Σ] formation build the
    relation of closures from the premises at every later stage, after
    Abel, Normalization by Evaluation: Dependent Types and
    Impredicativity, habilitation thesis, LMU München, §4.4 (p. 46).
    Departures from C2:
    - An equivalence is a pair [qeqv f g] of open terms, judged in the
      context extended by their argument; each relates related
      arguments by the premise at the lifted substitutions (NbeSubst.v's
      [csub_per_up]), as C2's Π rule relates functions, after every
      renaming and at every later stage where the cofibration holds, as
      C2-Plain's [gteq] asks of both.
    - The premises under the cofibration, at [a :: φ], are used at the
      later stages where [a] holds, which satisfy [a :: φ], as in C2.
    - The rule of congruence does not ask Typing.v's premise that the
      left Glue type be well formed, as in C2.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NbeUnglueCross,
    CartesianGlue_Plain.NbeSemForm, CartesianGlue_Plain.Typing,
    CartesianInterval.Decision,
    CartesianInterval.Instances, CartesianInterval.InstanceLaws,
    CartesianGlue.SubstLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Instances InstanceLaws.
From Loquat.CartesianGlue Require Import SubstLaws.
From Loquat.CartesianGlue_Plain Require Import Typing.
From Loquat.CartesianGlue_Plain Require Export NbeUnglueCross NbeSemForm.
Import ListNotations.

(** * Cofibrations that entail each other *)

Lemma decide_entails_iff phi a a' delta : Instances.sat delta phi ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  decide [] (csubst delta a) = decide [] (csubst delta a').
Proof.
  intros Hs H H'.
  destruct (decide [] (csubst delta a)) eqn:E, (decide [] (csubst delta a')) eqn:E';
    try reflexivity; exfalso.
  - rewrite (decide_complete _ _ (sat_entails _ _ _ (sat_cons _ _ _ Hs (decide_sound _ _ E)) H))
      in E'; discriminate.
  - rewrite (decide_complete _ _ (sat_entails _ _ _ (sat_cons _ _ _ Hs (decide_sound _ _ E')) H'))
      in E; discriminate.
Qed.

(** A stage where [a] holds satisfies [a :: φ]. *)
Lemma sat_on phi a delta sigma : Instances.sat delta phi ->
  decide [] (csubst (dcomp sigma delta) a) = true -> Instances.sat (dcomp sigma delta) (a :: phi).
Proof. intros Hs Ed; apply sat_cons; [apply (sat_comp _ sigma _ Hs) | apply decide_sound, Ed]. Qed.

(** * A Glue closure where its cofibration holds *)

Lemma cteq_glue_on_l a T f B rho delta A' rho' delta' : decide [] (csubst delta a) = true ->
  cteq T rho delta A' rho' delta' -> cteq (TGlue a T f B) rho delta A' rho' delta'.
Proof. intros E; simpl; destruct (ty_head A' delta'); rewrite E; exact (fun H => H). Qed.

(** * The open terms of related equivalences *)

(** An open term from [T] to [B], under substitutions lifted past
    related arguments, gives related results. *)
Lemma csem_open_rel phi Gamma T B f f' delta tau rho tau' rho' x x' :
  csem_tm_eq phi (T :: Gamma) f f' (ty_ren S B) -> Instances.sat delta phi ->
  cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  cper (ty_subst tau T) rho delta x x' ->
  cper (ty_subst tau B) rho delta (capply (tm_subst (up tau) f) rho delta x)
    (capply (tm_subst (up tau') f') rho' delta x').
Proof.
  intros (_ & Hf) Hs G G' E Hx; destruct (cper_reg _ _ _ _ _ Hx) as (Rx & Rx').
  assert (Gx : cereg (ccons x rho)) by cregs.
  assert (Gx' : cereg (ccons x' rho')) by cregs.
  pose proof (Hf _ _ _ _ _ Hs Gx Gx' (csub_per_up _ _ _ _ _ _ T _ _ G G' E Hx)) as P.
  rewrite ty_subst_up_shift in P; exact (proj1 (cper_ty_ren _ _ _ _ _ _ Gx) P).
Qed.

Lemma qfun_subst tau f g : qfun (tm_subst tau (qeqv f g)) = tm_subst (up tau) f.
Proof. reflexivity. Qed.

Lemma qinv_subst tau f g : qinv (tm_subst tau (qeqv f g)) = tm_subst (up tau) g.
Proof. reflexivity. Qed.

(** * Glue formation and its congruence *)

Section Formation.

Variables (phi : list cof) (Gamma : list ty) (a a' : cof) (T T' : ty) (f f' g g' : tm)
  (B B' : ty).

Hypotheses (Ha : entails (a :: phi) a') (Ha' : entails (a' :: phi) a)
  (HT : csem_ty_eq (a :: phi) Gamma T T')
  (Hf : csem_tm_eq (a :: phi) (T :: Gamma) f f' (ty_ren S B))
  (Hg : csem_tm_eq (a :: phi) (B :: Gamma) g g' (ty_ren S T))
  (HB : csem_ty_eq phi Gamma B B').

Let e := qeqv f g.
Let e' := qeqv f' g'.

(** At a stage satisfying [φ], under related substitutions, the
    cofibrations hold at the same later stages, the parts at [T] and
    the functions of the equivalences relate where they hold, and so
    the [unglue]s interchange. *)
Lemma csem_glue_stage delta tau rho tau' rho' :
  Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                 = decide [] (csubst (dcomp sigma delta) a')) /\
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     cteq (ty_subst tau T) (cenv_shift sigma rho) (dcomp sigma delta)
       (ty_subst tau' T') (cenv_shift sigma rho') (dcomp sigma delta)) /\
  ich (cper (ty_subst tau B) rho delta) (ctper a (ty_subst tau T) rho delta)
    (cung a (tm_subst tau e) rho delta) (cung a' (tm_subst tau' e') rho' delta).
Proof.
  intros Hs G G' E.
  assert (Es : forall sigma, csub_per Gamma (dcomp sigma delta) tau (cenv_shift sigma rho)
                               tau' (cenv_shift sigma rho'))
    by (intros sigma; apply csub_per_shift; assumption).
  assert (D : forall sigma, decide [] (csubst (dcomp sigma delta) a)
                            = decide [] (csubst (dcomp sigma delta) a'))
    by (intros sigma; apply (decide_entails_iff phi);
        [apply (sat_comp _ sigma _ Hs) | exact Ha | exact Ha']).
  assert (HTs : forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
    cteq (ty_subst tau T) (cenv_shift sigma rho) (dcomp sigma delta)
      (ty_subst tau' T') (cenv_shift sigma rho') (dcomp sigma delta))
    by (intros sigma Ed; apply (proj2 HT);
        [apply sat_on; assumption | apply cereg_shift, G | apply cereg_shift, G' | apply Es]).
  split; [exact D | split; [exact HTs |]].
  refine (ich_cung _ _ _ _ (ty_subst tau T) _ _ _ _ _ _ _ _ G G' (proj2 HB _ _ _ _ _ Hs G G' E) D
            _ _).
  - intros sigma Ed; exact (cteq_refl _ _ _ _ _ _ (HTs sigma Ed)).
  - intros sigma Ed x x' Px; unfold e, e'; rewrite !qfun_subst.
    exact (csem_open_rel _ _ _ _ _ _ _ _ _ _ _ _ _ Hf (sat_on _ _ _ _ Hs Ed)
             (cereg_shift _ _ G) (cereg_shift _ _ G') (Es sigma) Px).
Qed.

Theorem csem_ty_glue : csem_ty_eq phi Gamma (TGlue a T e B) (TGlue a' T' e' B').
Proof.
  split; [exact (proj1 HB) |].
  intros delta tau rho tau' rho' Hs G G' E; cbn [ty_subst].
  destruct (decide [] (csubst delta a)) eqn:Ed.
  - assert (Ed' : decide [] (csubst delta a') = true)
      by (rewrite <- (decide_entails_iff phi a a' delta Hs Ha Ha'); exact Ed).
    apply cteq_glue_on_l; [exact Ed |].
    apply cteq_sym, cteq_glue_on_l; [exact Ed' |]; apply cteq_sym.
    apply (proj2 HT);
      [apply sat_cons; [exact Hs | apply decide_sound, Ed] | exact G | exact G' | exact E].
  - assert (Ed' : decide [] (csubst delta a') = false)
      by (rewrite <- (decide_entails_iff phi a a' delta Hs Ha Ha'); exact Ed).
    apply (proj2 (cteq_glue_off _ _ _ _ _ _ _ _ _ _ _ _ Ed Ed')).
    destruct (csem_glue_stage _ _ _ _ _ Hs G G' E) as (D & HTs & I).
    assert (Hk : forall xi sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
      Instances.sat (dcomp sigma delta) (a :: phi) /\
      cereg (cenv_at xi sigma rho) /\ cereg (cenv_at xi sigma rho') /\
      csub_per Gamma (dcomp sigma delta) tau (cenv_at xi sigma rho) tau' (cenv_at xi sigma rho'))
      by (intros xi sigma Es; unfold cenv_at; split; [apply sat_on; assumption |];
          split; [cregs | split; [cregs | apply csub_per_kripke; assumption]]).
    split; [split; eexists _, _; reflexivity |].
    split; [exact D |].
    split; [exact (proj2 HB _ _ _ _ _ Hs G G' E) |].
    split; [intros sigma; apply (proj2 HB); [apply (sat_comp _ sigma _ Hs) | cregs | cregs |];
            apply csub_per_shift; assumption |].
    split; [exact HTs |].
    split.
    { intros sigma s Es.
      destruct (csem_glue_stage _ _ _ _ _ (sat_comp _ sigma _ Hs) (cereg_shift sigma _ G)
                  (cereg_shift sigma _ G') (csub_per_shift _ _ _ _ _ _ sigma G G' E))
        as (_ & HTs' & _); exact (HTs' s Es). }
    split.
    { intros xi sigma Es; destruct (Hk xi sigma Es) as (Hs1 & G1 & G1' & E1); split.
      - apply (proj2 HB); [exact (sat_tl _ _ _ Hs1) | assumption ..].
      - apply (proj2 HT); assumption. }
    split.
    { intros xi sigma Es x x' Px; destruct (Hk xi sigma Es) as (Hs1 & G1 & G1' & E1).
      unfold e, e'; rewrite !qfun_subst.
      exact (csem_open_rel _ _ _ _ _ _ _ _ _ _ _ _ _ Hf Hs1 G1 G1' E1 Px). }
    split.
    { intros xi sigma Es y y' Py; destruct (Hk xi sigma Es) as (Hs1 & G1 & G1' & E1).
      unfold e, e'; rewrite !qinv_subst.
      exact (csem_open_rel _ _ _ _ _ _ _ _ _ _ _ _ _ Hg Hs1 G1 G1' E1 Py). }
    split; [exact I |].
    intros sigma _.
    exact (proj2 (proj2 (csem_glue_stage _ _ _ _ _ (sat_comp _ sigma _ Hs)
      (cereg_shift sigma _ G) (cereg_shift sigma _ G') (csub_per_shift _ _ _ _ _ _ sigma G G' E)))).
Qed.

End Formation.

Corollary csem_wf_glue phi Gamma a T f g B :
  csem_wf_ty phi Gamma B -> csem_wf_ty (a :: phi) Gamma T ->
  csem_has_ty (a :: phi) (T :: Gamma) f (ty_ren S B) ->
  csem_has_ty (a :: phi) (B :: Gamma) g (ty_ren S T) ->
  csem_wf_ty phi Gamma (TGlue a T (qeqv f g) B).
Proof. intros HB HT Hf Hg; apply csem_ty_glue; first [apply entails_head | assumption]. Qed.

(** * A Glue type where its cofibration holds *)

Theorem csem_ty_glue_face phi Gamma a T e B :
  csem_wf_ty phi Gamma (TGlue a T e B) -> entails phi a ->
  csem_ty_eq phi Gamma (TGlue a T e B) T.
Proof.
  intros (HG & HW) Ha; split; [exact HG |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (HW _ _ _ _ _ Hs G G' E) as W; cbn [ty_subst] in W |- *.
  assert (Ed : decide [] (csubst delta a) = true) by apply decide_complete, (sat_entails _ _ _ Hs Ha).
  apply cteq_glue_on_l; [exact Ed |].
  pose proof (cteq_glue_on _ _ _ _ _ _ _ _ _ Ed W) as W1.
  exact (cteq_sym _ _ _ _ _ _ (cteq_glue_on _ _ _ _ _ _ _ _ _ Ed (cteq_sym _ _ _ _ _ _ W1))).
Qed.
