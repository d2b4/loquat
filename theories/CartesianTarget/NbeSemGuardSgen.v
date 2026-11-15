(** [sgen_line] in the guarded judgments of C5's completeness model
    (NbeSemGuard.v): the composition [sgen_line] of the paper's
    [scontr], from the data of a pair at every substitution of
    dimensions (NbeSemGuardSdata.v's [cgsdata]), typed, and equal to
    its tube where the tube's cofibration holds, to the path's end at
    [x = 0], to the path at [x = 1], to the end where the pair's
    cofibration holds, and to the end at [y = 1]. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's ScontrLine.v, restated over
    guarded substitutions. Departure: the tube's instance at a
    dimension is typed directly, not as a substitution of dimensions of
    the tube's typing, which a judgment at one context does not give.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeKanLineAll ScontrLine NbeKanValidDsubst.
From Loquat.CartesianTarget Require Export NbeSemGuardSdata NbeSemGuardSplit.
Import ListNotations.

(** * The tube at a dimension *)

Section Tube.

Variables (phi : list cof) (Gamma : list ty) (PT : ty) (cg : cof) (kg : tm)
  (A : ty) (a0 a1 : tm) (a : cof) (p : tm).
Hypothesis D : cgsdata phi Gamma PT cg kg A a0 a1 a p.

Local Notation J psi t u B := (cgsem_tm_eq psi Gamma PT cg kg t u B).
Local Notation inner_at x y := (tsplit (ceq x d1) (papp p y) a (papp p d1)).
Local Notation tube_at x y :=
  (tsplit (ceq x d0) (papp p d1) (cor (ceq x d1) a) (tsplit (ceq x d1) (papp p y) a (papp p d1))).

Lemma cgsem_le_cons psi c : cof_le psi phi -> cof_le (c :: psi) phi.
Proof. intros Hi z Hz; exact (entails_le _ _ _ (Hi z Hz) (cof_le_tl _ _)). Qed.

(** The two branches of the tube at [y]. *)
Lemma cgsem_sgen_inner_at psi x y : cof_le psi phi -> entails psi (cor (ceq x d1) a) ->
  J psi (tsplit (ceq x d1) (papp p y) a (papp p d1)) (tsplit (ceq x d1) (papp p y) a (papp p d1)) A.
Proof.
  intros Hi He; apply cgsem_split; [exact He | exact (cgsem_ty_le _ _ _ _ _ _ _ _ Hi (cgsdata_ty _ _ _ _ _ _ _ _ _ _ D)) | | |].
  - exact (cgsem_tm_le _ _ _ _ _ _ _ _ _ (cgsem_le_cons _ _ Hi) (cgsdata_papp _ _ _ _ _ _ _ _ _ _ D y)).
  - exact (cgsem_tm_le _ _ _ _ _ _ _ _ _ (cgsem_le_cons _ _ Hi) (cgsdata_papp _ _ _ _ _ _ _ _ _ _ D d1)).
  - refine (cgsem_tm_le _ _ _ _ _ _ _ _ _ _ (cgsdata_const2 _ _ _ _ _ _ _ _ _ _ D y d1)).
    apply cof_le_cons, cgsem_le_cons, Hi.
Qed.

Lemma cgsem_sgen_papp_le psi r : cof_le psi phi -> J psi (papp p r) (papp p r) A.
Proof. intros Hi; exact (cgsem_tm_le _ _ _ _ _ _ _ _ _ Hi (cgsdata_papp _ _ _ _ _ _ _ _ _ _ D r)). Qed.

Lemma cgsem_sgen_tube_at psi x y : cof_le psi phi -> entails psi (cor (ceq x d0) (cor (ceq x d1) a)) ->
  J psi (tube_at x y) (tube_at x y) A.
Proof.
  intros Hi He; set (b := cor (ceq x d1) a).
  assert (Hb : entails (b :: ceq x d0 :: psi) b) by (apply E_hyp; now left).
  assert (Li : cof_le (b :: ceq x d0 :: psi) phi) by (apply cgsem_le_cons, cgsem_le_cons, Hi).
  pose proof (cgsem_sgen_inner_at _ x y Li Hb) as HI.
  apply cgsem_split; [exact He | exact (cgsem_ty_le _ _ _ _ _ _ _ _ Hi (cgsdata_ty _ _ _ _ _ _ _ _ _ _ D))
    | exact (cgsem_sgen_papp_le _ d1 (cgsem_le_cons _ _ Hi))
    | exact (cgsem_sgen_inner_at _ x y (cgsem_le_cons _ _ Hi) (E_hyp _ _ (in_eq _ _))) |].
  apply cgsem_tm_sym, (cgsem_split_to _ _ _ _ _ _ _ _ _ _ _ HI Hb).
  - apply cgsem_tm_absurd; [exact (proj1 (proj1 (cgsem_sgen_papp_le _ d1 (cgsem_le_cons _ _ Li)))) |].
    apply (entails_bot01 _ x); apply E_hyp; [right; right; now left | now left].
  - exact (cgsem_sgen_papp_le _ d1 (cgsem_le_cons _ _ Li)).
Qed.

(** The two branches of the tube at [y] read the path at [y] where
    their cofibration holds. *)
Lemma cgsem_sgen_inner_to psi x y : cof_le psi phi -> entails psi (cor (ceq x d1) a) ->
  J psi (inner_at x y) (papp p y) A.
Proof.
  intros Hi He; apply (cgsem_split_to _ _ _ _ _ _ _ _ _ _ _ (cgsem_sgen_inner_at _ x y Hi He) He).
  - exact (cgsem_sgen_papp_le _ y (cgsem_le_cons _ _ Hi)).
  - refine (cgsem_tm_le _ _ _ _ _ _ _ _ _ _ (cgsdata_const2 _ _ _ _ _ _ _ _ _ _ D d1 y)).
    apply cof_le_cons, Hi.
Qed.

(** The tube at [y] where one of its cofibrations holds: the path's
    end at [x = 0], the path at [y] at [x = 1], the end where [α]
    holds. *)
Lemma cgsem_sgen_tube_x0 x y : entails phi (ceq x d0) -> J phi (tube_at x y) (papp p d1) A.
Proof.
  intros Hx; assert (Hc : entails phi (cor (ceq x d0) (cor (ceq x d1) a))) by now apply E_or_l.
  exact (cgsem_split_l _ _ _ _ _ _ _ _ _ _ (cgsem_sgen_tube_at _ x y (fun z Hz => E_hyp _ _ Hz) Hc) Hx).
Qed.

Lemma cgsem_sgen_tube_x1 x y : entails phi (ceq x d1) -> J phi (tube_at x y) (papp p y) A.
Proof.
  intros Hx; assert (Hc : entails phi (cor (ceq x d0) (cor (ceq x d1) a))) by now apply E_or_r, E_or_l.
  assert (Hi : cof_le phi phi) by exact (fun z Hz => E_hyp _ _ Hz).
  apply (cgsem_split_to _ _ _ _ _ _ _ _ _ _ _ (cgsem_sgen_tube_at _ x y Hi Hc) Hc).
  - apply cgsem_tm_absurd; [exact (proj1 (proj1 (cgsem_sgen_papp_le _ y (cof_le_tl _ _)))) |].
    apply (entails_bot01 _ x); [apply E_hyp; now left | exact (entails_le _ _ _ Hx (cof_le_tl _ _))].
  - exact (cgsem_sgen_inner_to _ x y (cof_le_tl _ _) (E_hyp _ _ (in_eq _ _))).
Qed.

Lemma cgsem_sgen_tube_cof x y : entails phi a -> J phi (tube_at x y) (papp p d1) A.
Proof.
  intros Ha; assert (Hc : entails phi (cor (ceq x d0) (cor (ceq x d1) a))) by now apply E_or_r, E_or_r.
  assert (Hi : cof_le phi phi) by exact (fun z Hz => E_hyp _ _ Hz).
  set (b := cor (ceq x d1) a).
  assert (Hb : entails (b :: phi) b) by (apply E_hyp; now left).
  assert (Lb : cof_le (b :: phi) phi) by apply cof_le_tl.
  refine (cgsem_split_to _ _ _ _ _ _ _ _ _ _ _ (cgsem_sgen_tube_at _ x y Hi Hc) Hc _
    (cgsem_split_to _ _ _ _ _ _ _ _ _ _ _ (cgsem_sgen_inner_at _ x y Lb Hb) Hb _ _)).
  - exact (cgsem_sgen_papp_le _ d1 (cof_le_tl _ _)).
  - refine (cgsem_tm_le _ _ _ _ _ _ _ _ _ _ (cgsdata_const2 _ _ _ _ _ _ _ _ _ _ D y d1)).
    apply cof_le_cons_r; [apply (cgsem_le_cons _ _ Lb) | exact (entails_le _ _ _ Ha (cgsem_le_cons _ _ Lb))].
  - exact (cgsem_sgen_papp_le _ d1 (cgsem_le_cons _ _ Lb)).
Qed.

End Tube.

(** * The line *)

Section Line.

Variables (phi : list cof) (Gamma : list ty) (PT : ty) (cg : cof) (kg : tm)
  (A : ty) (a0 a1 : tm) (a : cof) (p : tm).
Hypothesis D : cgsdata phi Gamma PT cg kg A a0 a1 a p.
Hypothesis HU : forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta.
Hypothesis K : ckv phi (PT :: Gamma) A A.

Local Notation J psi t u B := (cgsem_tm_eq psi Gamma PT cg kg t u B).
Local Notation tube_at x y :=
  (tsplit (ceq x d0) (papp p d1) (cor (ceq x d1) a) (tsplit (ceq x d1) (papp p y) a (papp p d1))).

Lemma cgsem_sgen_tube x :
  cgsem_tm_eq (cshift (cor (ceq x d0) (cor (ceq x d1) a)) :: cshift_ctx phi) (dshift_ctx Gamma)
    (ty_dshift PT) (cshift cg) (tm_dshift kg) (sgen_tube x a p) (sgen_tube x a p) (ty_dshift A).
Proof.
  exact (cgsem_sgen_tube_at _ _ _ _ _ _ _ _ _ _ (cgsdata_shift _ _ _ _ _ _ _ _ _ _ D) _ (dshift_dim x) (dvar 0)
    (cof_le_tl _ _) (E_hyp _ _ (in_eq _ _))).
Qed.

(** The tube at [1] is the base where its cofibration holds. *)
Lemma cgsem_sgen_tube1 x :
  J (cor (ceq x d0) (cor (ceq x d1) a) :: phi) (tube_at x d1) (papp p d1) A.
Proof.
  set (c := cor (ceq x d0) (cor (ceq x d1) a)).
  assert (Hc : entails (c :: phi) c) by (apply E_hyp; now left).
  apply (cgsem_split_to _ _ _ _ _ _ _ _ _ _ _
    (cgsem_sgen_tube_at _ _ _ _ _ _ _ _ _ _ D _ x d1 (cof_le_tl _ _) Hc) Hc).
  - exact (cgsem_sgen_papp_le _ _ _ _ _ _ _ _ _ _ D _ d1 (cgsem_le_cons _ _ _ (cof_le_tl _ _))).
  - exact (cgsem_sgen_inner_to _ _ _ _ _ _ _ _ _ _ D _ x d1
      (cgsem_le_cons _ _ _ (cof_le_tl _ _)) (E_hyp _ _ (in_eq _ _))).
Qed.

Lemma cgsem_sgen_base : J phi (papp p d1) (papp p d1) (ty_dsubst1 d1 (ty_dshift A)).
Proof. rewrite ty_dsubst1_shift; exact (cgsdata_papp _ _ _ _ _ _ _ _ _ _ D d1). Qed.

Lemma cgsem_sgen_tube1_at x :
  J (cor (ceq x d0) (cor (ceq x d1) a) :: phi) (tm_dsubst1 d1 (sgen_tube x a p)) (papp p d1)
    (ty_dsubst1 d1 (ty_dshift A)).
Proof. rewrite tm_dsubst1_sgen_tube, ty_dsubst1_shift; exact (cgsem_sgen_tube1 x). Qed.

Lemma cgsem_sgen_line_at x y :
  J phi (sgen_line A x y a p) (sgen_line A x y a p) (ty_dsubst1 y (ty_dshift A)).
Proof.
  exact (cgsem_com _ _ _ _ _ _ _ _ _ _ _ HU (ckv_dshift _ _ _ _ K) (cgsem_sgen_tube x)
    cgsem_sgen_base (cgsem_sgen_tube1_at x)).
Qed.

Lemma cgsem_sgen_line x y : J phi (sgen_line A x y a p) (sgen_line A x y a p) A.
Proof. pose proof (cgsem_sgen_line_at x y) as H; now rewrite ty_dsubst1_shift in H. Qed.

(** * The line where its tube holds, at [x = 0], [x = 1], [α] and [y = 1] *)

Lemma cgsem_sgen_line_tube x y : entails phi (cor (ceq x d0) (cor (ceq x d1) a)) ->
  J phi (sgen_line A x y a p) (tube_at x y) A.
Proof.
  intros Hc; unfold sgen_line.
  pose proof (cgsem_com_tube _ _ _ _ _ _ _ y _ _ _ HU (ckv_dshift _ _ _ _ K) (cgsem_sgen_tube x)
    cgsem_sgen_base (cgsem_sgen_tube1_at x) Hc) as E.
  rewrite tm_dsubst1_sgen_tube, ty_dsubst1_shift in E; exact E.
Qed.

Lemma cgsem_sgen_line_x0 x y : entails phi (ceq x d0) -> J phi (sgen_line A x y a p) (papp p d1) A.
Proof.
  intros Hx; exact (cgsem_tm_trans _ _ _ _ _ _ _ _ _ (cgsem_sgen_line_tube x y (E_or_l _ _ _ Hx))
    (cgsem_sgen_tube_x0 _ _ _ _ _ _ _ _ _ _ D x y Hx)).
Qed.

Lemma cgsem_sgen_line_x1 x y : entails phi (ceq x d1) -> J phi (sgen_line A x y a p) (papp p y) A.
Proof.
  intros Hx; exact (cgsem_tm_trans _ _ _ _ _ _ _ _ _
    (cgsem_sgen_line_tube x y (E_or_r _ _ _ (E_or_l _ _ _ Hx))) (cgsem_sgen_tube_x1 _ _ _ _ _ _ _ _ _ _ D x y Hx)).
Qed.

Lemma cgsem_sgen_line_cof x y : entails phi a -> J phi (sgen_line A x y a p) (papp p d1) A.
Proof.
  intros Ha; exact (cgsem_tm_trans _ _ _ _ _ _ _ _ _
    (cgsem_sgen_line_tube x y (E_or_r _ _ _ (E_or_r _ _ _ Ha))) (cgsem_sgen_tube_cof _ _ _ _ _ _ _ _ _ _ D x y Ha)).
Qed.

Lemma cgsem_sgen_line_y1 x : J phi (sgen_line A x d1 a p) (papp p d1) A.
Proof.
  unfold sgen_line.
  pose proof (cgsem_com_refl _ _ _ _ _ _ _ _ _ _ _ HU (ckv_dshift _ _ _ _ K) (cgsem_sgen_tube x)
    cgsem_sgen_base (cgsem_sgen_tube1_at x) (CartesianInterval_Conj.Entailment.E_refl _ _)) as E.
  rewrite ty_dsubst1_shift in E; exact E.
Qed.

End Line.
