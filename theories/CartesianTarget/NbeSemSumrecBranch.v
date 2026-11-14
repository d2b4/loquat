(** Sums' eliminator in C5's completeness model where its scrutinee
    reads an injection at every stage: a computation related at a sum
    that reads an injection into one part at every stage is related to
    that injection of its payload ([cper_sum_eta]); a [sumrec] at such
    a scrutinee is related to its branch under the payload
    ([cper_sumrec_branch]); and where both scrutinees read injections
    into one part at every stage, related [sumrec]s are related through
    their branches, at the motive's instance at the left scrutinee
    ([sumrec_inj]), the case of an injection of [sumrec]'s congruence.
    A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeNeIf.v ([cper_if_branch])
    and NbeSemIfStage.v ([if_stage_const]), whose scrutinee reads a
    constant where [sumrec]'s reads an injection with a payload that
    the branch binds. C4 has no sums.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeSemMotive NbeShiftLaws NbeSumGlue NbeKanSumInj NbeSemSum
  NbeCperStat NbeSemSumrecInj Typing NbeSumPart.

(** * An injection's payload *)

Definition cinj (bp : bool) (c : comp) : comp := if bp then cinjl c else cinjr c.

Lemma cper_sum_eta (bp : bool) l A B E D R x x' : cereg E ->
  teq l (TSum A B) E D (TSum A B) E D R -> cper (TSum A B) E D x x' ->
  (forall s, cpart bp (comp_shift s x)) -> cper (TSum A B) E D (cinj bp (cout x)) x.
Proof.
  intros G DS H Hp.
  pose proof (cper_refl _ _ _ _ _ G H) as Hxx.
  destruct (proj1 (cper_sum_iff _ _ _ _ _ _ _ _ G DS) Hxx) as (Rx & _ & Sx & Nx).
  apply (cper_sum_iff _ _ _ _ _ _ _ _ G DS).
  split; [apply (creg_inj bp), creg_out, Rx | split; [exact Rx | split]].
  - intros xi s.
    assert (Ms : cmono (cren xi (comp_shift s x))) by apply creg_ren, creg_shift, Rx.
    destruct (sum_at_part bp _ _ _ _ (Sx xi s) Ms Ms (cpart_ren bp xi _ (Hp s))) as (_ & Hpay).
    assert (Eo : comp_eq (cout (cren xi (comp_shift s x))) (cout (cren xi (comp_shift s (cinj bp (cout x)))))).
    { eapply comp_eq_trans; [apply cout_ren |]; eapply comp_eq_trans; [| apply comp_eq_sym, cout_ren].
      destruct bp; intros m t; apply req_refl. }
    assert (Ro : creg (cout (cren xi (comp_shift s (cinj bp (cout x))))))
      by apply creg_out, creg_ren, creg_shift, (creg_inj bp), creg_out, Rx.
    pose proof (cereg_ren xi _ (cereg_shift s _ G)) as Gx.
    assert (Ro' : creg (cout (cren xi (comp_shift s x)))) by apply creg_out, creg_ren, creg_shift, Rx.
    split; [| split; [exact (proj1 (Sx xi s)) |]].
    + intros s'; destruct bp; split; [| split | | split];
        first [intros _; exists 0; reflexivity | intros (m & Hm); discriminate Hm
              | intros cf (m & p & Hm); discriminate Hm].
    + destruct bp; [left | right; left]; (split; [exists 0; reflexivity | split; [exact (cpart_ren _ xi _ (Hp s)) |]]);
        refine (cper_ext _ _ _ _ _ _ _ Gx Eo (comp_eq_refl _) Ro Ro' Hpay).
  - intros d xi s tau m A2 B2 rho2 delta2 e [-> | ->] Hd e' He.
    + destruct bp; discriminate Hd.
    + exact (Nx x xi s tau m A2 B2 rho2 delta2 e (or_introl eq_refl) Hd e' He).
Qed.

(** * [sumrec] at a scrutinee that reads an injection at every stage *)

(** A computation related to itself is related to a [sumrec] whose
    scrutinee reads, at every stage, an injection into the part that
    selects it: its branch under the payload. *)
Lemma cper_sumrec_branch (bp : bool) X rhoX deltaX C l r u rho delta : cereg rhoX -> cereg rho ->
  (forall s, cpart bp (comp_shift s (ceval u rho delta))) ->
  cper X rhoX deltaX (ceval (if bp then l else r) (ccons (cout (ceval u rho delta)) rho) delta)
    (ceval (if bp then l else r) (ccons (cout (ceval u rho delta)) rho) delta) ->
  cper X rhoX deltaX (ceval (sumrec C l r u) rho delta)
    (ceval (if bp then l else r) (ccons (cout (ceval u rho delta)) rho) delta).
Proof.
  intros GX G Hb Hd; pose proof Hd as (k & R & D & _).
  assert (Gw : cereg (ccons (cout (ceval u rho delta)) rho))
    by (apply cereg_ccons; [apply creg_out, creg_eval, G | exact G]).
  apply (cper_glue k _ _ _ _ _ GX (ex_intro _ R D) (creg_eval _ _ _ G) Hd); intros s.
  eexists; split; [apply cper_shift; [exact GX | exact Hd] |].
  left; eapply rcof_trans; [apply (rcof_sumrec_inj bp); [exact G |] |].
  - assert (H0 : exists m0, (if bp then is_rinl else is_rinr) (ceval u rho delta m0 (dcomp dvar s)) = true)
      by (destruct bp; exact (Hb s)).
    destruct H0 as (m0 & H0); exists m0; intros m Hm.
    exact (is_rinj_le bp _ _ (proj1 (creg_eval _ _ _ G) m0 m Hm (dcomp dvar s)) H0).
  - apply rcof_req; intros m.
    exact (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_shift_eval s _ _ delta Gw)
      (comp_eq_eval _ _ _ _ _ (ceenv_shift_ccons s _ rho) (seq_refl _))) m dvar).
Qed.

Lemma ccof_inj (bp : bool) c d : ccof c d -> ccof (cinj bp c) (cinj bp d).
Proof.
  intros (H1 & H2); split; intros m; [destruct (H1 m) as (m' & Hm) | destruct (H2 m) as (m' & Hm)];
    exists m'; intros s; destruct bp; exact (Hm s).
Qed.

(** The branch types under the lifted substitution. *)
Lemma ty_subst_up_sumrec_inj (bp : bool) tau C :
  ty_subst (up tau) (if bp then sumrec_inl_ty C else sumrec_inr_ty C)
  = ty_subst (scons (if bp then tinl (var 0) else tinr (var 0)) (fun k => tm_ren S (tau k))) C.
Proof.
  destruct bp; unfold sumrec_inl_ty, sumrec_inr_ty; rewrite ty_subst_comp; apply ty_subst_ext;
    intros [| n]; reflexivity.
Qed.

Section Sumrec.

Variables (phi : list cof) (Gamma : list ty) (A B C C' : ty) (u u' l l' r r' : tm) (lC : nat).
Hypotheses (HC : csem_ty_lvl phi (TSum A B :: Gamma) lC C C')
  (HCl : csem_ty_lvl phi (TSum A B :: Gamma) lC C C)
  (Hu : csem_tm_eq phi Gamma u u' (TSum A B))
  (Hl : csem_tm_eq phi (A :: Gamma) l l' (sumrec_inl_ty C))
  (Hr : csem_tm_eq phi (B :: Gamma) r r' (sumrec_inr_ty C)).
Variables (delta : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : csat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').

Local Notation M := (ty_subst (scons (tm_subst tau u) tau) C).
Local Notation b := (ceval (tm_subst tau u) rho delta).
Local Notation b' := (ceval (tm_subst tau' u') rho' delta).
Local Notation c := (ceval (sumrec (ty_subst (up tau) C) (tm_subst (up tau) l) (tm_subst (up tau) r)
                              (tm_subst tau u)) rho delta).
Local Notation c' := (ceval (sumrec (ty_subst (up tau') C') (tm_subst (up tau') l') (tm_subst (up tau') r')
                               (tm_subst tau' u')) rho' delta).

Lemma sumrec_scrut : cper (TSum (ty_subst tau A) (ty_subst tau B)) rho delta b b'.
Proof. exact (proj2 Hu delta tau rho tau' rho' Hs G G' E). Qed.

(** Where both scrutinees read an injection into one part at every
    stage, the [sumrec]s are related through their branches. *)
Lemma sumrec_inj (bp : bool) :
  (forall s, cpart bp (comp_shift s b)) -> (forall s, cpart bp (comp_shift s b')) ->
  cper M rho delta c c'.
Proof.
  intros Hb Hb'.
  pose proof sumrec_scrut as Hx; pose proof Hx as (kS & RS & DS & _).
  pose proof (creg_eval (tm_subst tau u) _ delta G) as Rb.
  pose proof (creg_eval (tm_subst tau' u') _ delta G') as Rb'.
  destruct (cper_sum_part_r bp _ _ _ _ _ _ G Hx (cpart_ext _ _ _ (comp_eq_shift_dvar _ Rb') (Hb' dvar)))
    as (_ & Pp).
  set (p := cout b) in *; set (p' := cout b') in *.
  assert (Rp : creg p) by apply creg_out, Rb. assert (Rp' : creg p') by apply creg_out, Rb'.
  assert (Gp : cereg (ccons p rho)) by (apply cereg_ccons; assumption).
  assert (Gp' : cereg (ccons p' rho')) by (apply cereg_ccons; assumption).
  assert (Hv : csem_tm_eq phi ((if bp then A else B) :: Gamma) (if bp then l else r) (if bp then l' else r')
                 (if bp then sumrec_inl_ty C else sumrec_inr_ty C)) by (destruct bp; assumption).
  assert (Pp1 : cper (ty_subst tau (if bp then A else B)) rho delta p p') by (destruct bp; exact Pp).
  pose proof (proj2 Hv _ _ _ _ _ Hs Gp Gp' (csub_per_up _ _ _ _ _ _ _ _ _ G G' E Pp1)) as W.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ (proj1 (proj1 Hu)) Hs) G G' E) as El.
  assert (T : cteq lC (ty_subst (up tau) (if bp then sumrec_inl_ty C else sumrec_inr_ty C)) (ccons p rho) delta
                M rho delta).
  { rewrite ty_subst_up_sumrec_inj; apply HCl; [exact Hs | exact Gp | exact G |].
    split; [exact (csub_per_wk_l _ _ _ _ _ _ _ G G Rp El) |].
    change (cper (ty_subst (fun k => tm_ren S (tau k)) (TSum A B)) (ccons p rho) delta
      (ceval (if bp then tinl (var 0) else tinr (var 0)) (ccons p rho) delta) b).
    rewrite <- ty_ren_subst; apply cper_ty_ren; [exact Gp |].
    apply (cper_l_ccof _ _ _ (cinj bp p)); [exact G | apply creg_eval, Gp | |].
    - apply ccof_sym; apply (ccof_trans _ (cinj bp (ceval (var 0) (ccons p rho) delta)));
        [destruct bp; [apply ccof_eval_inl | apply ccof_eval_inr]; exact Gp |].
      exact (ccof_inj bp _ _ (ccof_var 0 _ _ Gp)).
    - exact (cper_sum_eta bp kS _ _ rho delta RS b b' G DS Hx Hb). }
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gp G T)) in W.
  pose proof (cper_sumrec_branch bp M rho delta (ty_subst (up tau) C) (tm_subst (up tau) l)
    (tm_subst (up tau) r) (tm_subst tau u) rho delta G G Hb) as L.
  pose proof (cper_sumrec_branch bp M rho delta (ty_subst (up tau') C') (tm_subst (up tau') l')
    (tm_subst (up tau') r') (tm_subst tau' u') rho' delta G G' Hb') as L'.
  replace (if bp then tm_subst (up tau) l else tm_subst (up tau) r)
    with (tm_subst (up tau) (if bp then l else r)) in L by (destruct bp; reflexivity).
  replace (if bp then tm_subst (up tau') l' else tm_subst (up tau') r')
    with (tm_subst (up tau') (if bp then l' else r')) in L' by (destruct bp; reflexivity).
  exact (cper_trans _ _ _ _ _ _ G (L (cper_refl _ _ _ _ _ G W))
           (cper_trans _ _ _ _ _ _ G W (cper_sym _ _ _ _ _ G (L' (cper_refl_r _ _ _ _ _ G W))))).
Qed.

End Sumrec.

(** * Examples *)

(** The left branch's type under the lifted substitution is the
    motive at the left injection of the new variable. *)
Example ty_subst_up_sumrec_inl tau C :
  ty_subst (up tau) (sumrec_inl_ty C) = ty_subst (scons (tinl (var 0)) (fun k => tm_ren S (tau k))) C.
Proof. exact (ty_subst_up_sumrec_inj true tau C). Qed.
