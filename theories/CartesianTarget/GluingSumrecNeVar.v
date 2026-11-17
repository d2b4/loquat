(** The [sumrec] of the variable under a glued substitution whose head,
    at a sum, reads a neutral, of which the head is a neutral form
    (GluingSumrecHead.v's [gsum_head], its second case): it is glued at
    the motive as the reflection of the [sumrec] of the readbacks
    ([sumrec_ih_ne]), stated as GluingSumrecInj.v's [sumrec_ih_inj] is
    for an injection. The rule is read at the context extended by the
    scrutinee, as GluingNatrecIh.v reads [natrec]: the motive and the
    branches weakened under their binders (GluingWeakenUp.v), the
    scrutinee the variable [0], and GluingSumrecNe.v's [gsumrec_ne]
    there. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingNatrecIh.v
    ([natrec_ih_ne], [natrec_ih_inst], [cnf_var0]), whose header gives
    the sources. C4 has no sums.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingSumrecNe GluingSumrecInj GluingWeakenUp GluingWeaken
  NbeNeSumrec.
Import ListNotations.

(** The variable reads a neutral where its entry does. *)
Lemma cneut_sum_var0 X rho delta e : creg X -> cneut_sum X e -> cneut_sum (ceval (var 0) (ccons X rho) delta) e.
Proof.
  intros RX (m & A1 & B1 & r1 & d1 & E0).
  destruct (cne_reads _ _ _ _ _ _ _ (proj1 RX) E0 (S m) (le_S _ _ (le_n m))) as (d' & E' & _).
  exists (S m), A1, B1, (cat (cne_env X dvar) (S m)), d'; exact E'.
Qed.

Section NeVar.

Variables (phi : list cof) (Gamma : list ty) (A B C : ty) (l r : tm).
Hypotheses (HC : wf_ty phi (TSum A B :: Gamma) C) (WA : wf_ty phi Gamma A) (WB : wf_ty phi Gamma B)
  (Tl : has_ty phi (A :: Gamma) l (sumrec_inl_ty C)) (Tr : has_ty phi (B :: Gamma) r (sumrec_inr_ty C))
  (IA : gsem_ty phi Gamma A) (IB : gsem_ty phi Gamma B) (IC : gsem_ty phi (TSum A B :: Gamma) C)
  (Il : gsem_tm phi (A :: Gamma) l (sumrec_inl_ty C)) (Ir : gsem_tm phi (B :: Gamma) r (sumrec_inr_ty C)).

Local Notation C1 := (ty_ren (up_ren S) C).
Local Notation l1 := (tm_ren (up_ren S) l).
Local Notation r1 := (tm_ren (up_ren S) r).
Local Notation N := (sumrec C1 l1 r1 (var 0)).

(** The [sumrec] of the variable, read at a substitution whose head is
    [u], is the rule's [sumrec] of [u]. *)
Lemma sumrec_ne_inst u tau delta :
  ty_subst (up (scons u tau)) (ty_dsubst delta C1) = ty_subst (up tau) (ty_dsubst delta C) /\
  tm_subst (up (scons u tau)) (tm_dsubst delta l1) = tm_subst (up tau) (tm_dsubst delta l) /\
  tm_subst (up (scons u tau)) (tm_dsubst delta r1) = tm_subst (up tau) (tm_dsubst delta r).
Proof.
  split; [rewrite ty_dsubst_ren, ty_subst_ren; apply ty_subst_ext; intros [| n]; reflexivity |].
  split; rewrite tm_dsubst_ren, tm_subst_ren; apply tm_subst_ext; intros [| n]; reflexivity.
Qed.

(** Under a glued substitution whose head reads a neutral, of which the
    head is a neutral form, the [sumrec] of the variable is glued at the
    motive, as the reflection of the [sumrec] of the readbacks. *)
Theorem sumrec_ih_ne Delta u X tau rho delta e :
  genv phi (TSum A B :: Gamma) Delta (scons u tau) (ccons X rho) delta -> cneut_sum X e ->
  ne_of Delta u e (TSum (ty_subst tau (ty_dsubst delta A)) (ty_subst tau (ty_dsubst delta B))) ->
  forall L P E, glu L C (ccons X rho) delta P E ->
  E Delta (ty_subst1 u (ty_subst (up tau) (ty_dsubst delta C)))
    (sumrec (ty_subst (up tau) (ty_dsubst delta C)) (tm_subst (up tau) (tm_dsubst delta l))
      (tm_subst (up tau) (tm_dsubst delta r)) u)
    (ceval N (ccons X rho) delta).
Proof.
  intros Hg Ne Hne L P E D.
  pose proof Hg as (_ & HG1 & _ & Gx & _).
  pose proof (W_sum _ _ _ _ WA WB) as WS.
  (* The rule's parts at the context extended by the scrutinee. *)
  destruct (sumrec_wk_parts _ _ _ _ _ _ _ HC WA WB Tl Tr (TSum A B) WS) as (HC1 & WA1 & WB1 & Tl1 & Tr1).
  pose proof (gsem_ty_wk _ _ (TSum A B) _ WA IA) as IA1.
  pose proof (gsem_ty_wk _ _ (TSum A B) _ WB IB) as IB1.
  pose proof (gsem_ty_up_wk1 _ _ _ (TSum A B) _ WS HC IC) as IC1.
  pose proof (gsem_tm_up_wk1 _ _ _ (TSum A B) _ _ WA Tl Il) as Il1; rewrite ty_ren_sumrec_inl in Il1.
  pose proof (gsem_tm_up_wk1 _ _ _ (TSum A B) _ _ WB Tr Ir) as Ir1; rewrite ty_ren_sumrec_inr in Ir1.
  pose proof (T_var _ _ _ _ HG1 (in_here _ _) : has_ty _ _ (var 0) (TSum (ty_ren S A) (ty_ren S B))) as Tv.
  pose proof (gsem_var phi _ _ _ (in_here Gamma (TSum A B)) : gsem_tm _ _ (var 0) (TSum (ty_ren S A) (ty_ren S B)))
    as Iv.
  (* The scrutinee, the variable, reads the neutral, of which the head is a neutral form. *)
  pose proof (cneut_sum_var0 _ rho delta _ (Gx 0) Ne) as Ne1.
  assert (Hne1 : ne_of Delta (tm_subst (scons u tau) (tm_dsubst delta (var 0))) e
    (TSum (ty_subst (scons u tau) (ty_dsubst delta (ty_ren S A)))
      (ty_subst (scons u tau) (ty_dsubst delta (ty_ren S B)))))
    by (rewrite !ty_dsubst_ren, !ty_subst_ren; exact Hne).
  assert (D1 : glu L (ty_subst1 (var 0) C1) (ccons X rho) delta P E)
    by (rewrite ty_subst1_var0_shift; exact D).
  pose proof (gsumrec_ne _ _ _ _ _ _ _ _ WA1 WB1 HC1 Tl1 Tr1 Tv IA1 IB1 IC1 Il1 Ir1 Iv _ _ _ _ Hg e L P E
    Ne1 Hne1 D1) as R.
  destruct (sumrec_ne_inst u tau delta) as (E1 & E2 & E3).
  rewrite E1, E2, E3 in R; exact R.
Qed.

End NeVar.

(** * Examples *)

(** The motive [bool], weakened under its binder, read at a substitution
    whose head is [true], is [bool]. *)
Example sumrec_ne_inst_bool :
  ty_subst (up (scons ttrue var)) (ty_dsubst dvar (ty_ren (up_ren S) TBool)) = TBool.
Proof.
  destruct (sumrec_ne_inst TBool (var 0) (var 0) ttrue var dvar) as (E1 & _).
  rewrite E1; reflexivity.
Qed.
