(** The cases of the circle in C4's checker on closures: its formation,
    [base] and [loop] inferred at the circle read at the context's
    closures, and [s1ind] inferred at its motive's instance at its
    scrutinee, read there, from the decisions about its parts: its
    motive formed over the circle, its base branch checked against the
    motive at [base], its loop branch checked at a fresh dimension, at
    the closures moved past it (CheckerShift.v), against the motive at
    [loop], and the loop branch's endpoints compared with the base
    branch by their readings (CheckerTmConv.v). No case reads a type's
    head, so each stands under any hypotheses. Part (e3d3c2) of C4's Dec
    (docs/plans/c4-dec.md).

    Source: Written here, following C3's CheckerS1.v (CartesianCircle),
    its [form_s1], [infer_point] and [infer_s1ind], for closures as
    C4's CheckerBool.v's [infer_if].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Import Presupposition TermInversion CheckerConvFaces CheckerCtxCof
  CheckerCases CheckerSyn CheckerBool CheckerTmConv CheckerShift.
Import ListNotations.

(** * Formation, [base] and [loop] *)

Definition form_s1 phi : forms phi TS1.
Proof. intros D _; left; intros Gamma (HG & _); exact (W_s1 _ _ HG). Defined. (* computes: a decider, run by reduction *)

(** [base] and [loop] infer the circle. *)
Definition infer_point phi t : t = tbase \/ (exists r, t = tloop r) -> infers phi t.
Proof.
  intros Ht D _; left; exists (syn_clo D TS1); intros Gamma HG; exists TS1.
  pose proof (W_s1 _ _ (proj1 HG)) as W.
  split; [split | exact (proj2 (ty_of_syn _ _ _ _ HG W))].
  - destruct Ht as [-> | [r ->]]; constructor; exact (proj1 HG).
  - intros X (Y & HY & E)%has_ty_inv; destruct Ht as [-> | [r ->]]; destruct HY as (_ & ->); exact E.
Defined. (* computes: a decider, run by reduction *)

(** * [s1ind] *)

(** The motive at [loop], under the fresh dimension of the loop
    branch. *)
Lemma wf_motive_loop phi Gamma M : wf_ctx phi Gamma -> wf_ty phi (TS1 :: Gamma) M ->
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_subst1 (tloop (dvar 0)) (ty_dshift M)).
Proof.
  intros HG HM; pose proof (wf_ctx_dshift _ _ HG) as HG'.
  exact (wf_ty_subst1 _ _ _ _ _ HG' (wf_ty_dshift _ _ _ HM) (T_loop _ _ _ HG')).
Qed.

(** The loop branch at an endpoint, typed at the motive at [base]. *)
Lemma has_ty_loop_end phi Gamma M l e : wf_ctx phi Gamma -> wf_ty phi (TS1 :: Gamma) M ->
  entails phi (cor (ceq e d0) (ceq e d1)) ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift M)) ->
  has_ty phi Gamma (tm_dsubst1 e l) (ty_subst1 tbase M).
Proof.
  intros HG HM He Hl.
  exact (proj1 (tm_eq_has_ty _ _ _ _ _ (tm_eq_loop_end _ _ _ _ _ _ HG HM He (Typing.E_refl _ _ _ _ Hl)))).
Qed.

(** An [s1ind] infers its motive's instance at its scrutinee. *)
Definition infer_s1ind phi M b l x : forms phi M -> checks phi b -> checks (cshift_ctx phi) l -> checks phi x ->
  infers phi (s1ind M b l x).
Proof.
  intros fM cb cl cx D Ex.
  pose (WS := fun Gamma (HG : ctx_of phi D Gamma) => W_s1 _ _ (proj1 HG)).
  destruct (fM _ (ex_ctx_of_cons _ _ _ Ex WS)) as [HM | N];
    [| right; intros Gamma HG X (Y & HY & _)%has_ty_inv; exact (N _ (ctx_of_cons _ _ _ _ HG (WS _ HG)) (proj1 HY))].
  pose (WM := fun Gamma (HG : ctx_of phi D Gamma) => HM _ (ctx_of_cons _ _ _ _ HG (WS _ HG))).
  pose (Wb := fun Gamma (HG : ctx_of phi D Gamma) =>
    wf_ty_subst1 _ _ _ _ _ (proj1 HG) (WM _ HG) (T_base _ _ (proj1 HG))).
  destruct (cb _ _ (ex_ty_of_syn _ _ _ Ex Wb)) as [Hb | N];
    [| right; intros Gamma HG X (Y & HY & _)%has_ty_inv;
       exact (N _ _ HG (ty_of_syn _ _ _ _ HG (Wb _ HG)) (proj1 (proj2 HY)))].
  set (D' := map (clo_at dshift) D); set (ML := ty_subst1 (tloop (dvar 0)) (ty_dshift M)).
  pose (Wl := fun Gamma (HG : ctx_of phi D Gamma) => wf_motive_loop _ _ _ (proj1 HG) (WM _ HG)).
  assert (Ex' : exists Gamma' A, ctx_of (cshift_ctx phi) D' Gamma' /\ ty_of (cshift_ctx phi) Gamma' (syn_clo D' ML) A).
  { destruct Ex as (Gamma & HG); pose proof (ctx_of_dshift _ _ _ HG) as HG'.
    exists (dshift_ctx Gamma), ML; split; [exact HG' | exact (ty_of_syn _ _ _ _ HG' (Wl _ HG))]. }
  destruct (cl _ _ Ex') as [Hl0 | N];
    [| right; intros Gamma HG X (Y & HY & _)%has_ty_inv; pose proof (ctx_of_dshift _ _ _ HG) as HG';
       exact (N _ _ HG' (ty_of_syn _ _ _ _ HG' (Wl _ HG)) (proj1 (proj2 (proj2 HY))))].
  pose (Hl := fun Gamma (HG : ctx_of phi D Gamma) =>
    Hl0 _ _ (ctx_of_dshift _ _ _ HG) (ty_of_syn _ _ _ _ (ctx_of_dshift _ _ _ HG) (Wl _ HG))).
  assert (Hle : forall e, entails phi (cor (ceq e d0) (ceq e d1)) ->
    forall Gamma A, ctx_of phi D Gamma -> ty_of phi Gamma (syn_clo D (ty_subst1 tbase M)) A ->
    has_ty phi Gamma (tm_dsubst1 e l) A /\ has_ty phi Gamma b A).
  { intros e He Gamma A HG HA; split; [| exact (Hb _ _ HG HA)].
    apply (T_conv _ _ _ _ _ (has_ty_loop_end _ _ _ _ e (proj1 HG) (WM _ HG) He (Hl _ HG))).
    exact (ty_of_eq _ _ _ _ _ (ty_of_syn _ _ _ _ HG (Wb _ HG)) HA). }
  destruct (tm_eq_closed _ _ _ _ _ _ (cof_le_refl _) (ex_ty_of_syn _ _ _ Ex Wb) (Hle d0 (Entailment.E_or_l _ _ _ (Entailment.E_refl _ _)))) as [H0 | N];
    [| right; intros Gamma HG X (Y & HY & _)%has_ty_inv;
       exact (N _ _ HG (ty_of_syn _ _ _ _ HG (Wb _ HG)) (proj1 (proj2 (proj2 (proj2 HY)))))].
  destruct (tm_eq_closed _ _ _ _ _ _ (cof_le_refl _) (ex_ty_of_syn _ _ _ Ex Wb) (Hle d1 (Entailment.E_or_r _ _ _ (Entailment.E_refl _ _)))) as [H1 | N];
    [| right; intros Gamma HG X (Y & HY & _)%has_ty_inv;
       exact (N _ _ HG (ty_of_syn _ _ _ _ HG (Wb _ HG)) (proj1 (proj2 (proj2 (proj2 (proj2 HY))))))].
  destruct (cx _ _ (ex_ty_of_syn _ _ _ Ex WS)) as [Hx | N];
    [| right; intros Gamma HG X (Y & HY & _)%has_ty_inv;
       exact (N _ _ HG (ty_of_syn _ _ _ _ HG (WS _ HG)) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 HY)))))))].
  left; exists (syn_clo D (ty_subst1 x M)); intros Gamma HG; exists (ty_subst1 x M).
  pose proof (ty_of_syn _ _ _ _ HG (Wb _ HG)) as Tb.
  pose proof (T_s1ind _ _ _ _ _ _ (WM _ HG) (Hb _ _ HG Tb) (Hl _ HG) (H0 _ _ HG Tb) (H1 _ _ HG Tb)
    (Hx _ _ HG (ty_of_syn _ _ _ _ HG (WS _ HG)))) as Ht.
  split; [split; [exact Ht |] | exact (proj2 (ty_of_syn _ _ _ _ HG (has_ty_wf_ty _ _ _ _ Ht)))].
  intros X (Y & (_ & _ & _ & _ & _ & _ & ->) & E)%has_ty_inv; exact E.
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** [base] infers a closure in the empty context, and the circle is
    formed there. *)
Example infer_base :
  if infer_point [] tbase (or_introl eq_refl) [] (ex_intro _ [] (conj (C_nil _) (crel_ctx_cof_nil [] [] I)))
  then True else False.
Proof. vm_compute; exact I. Qed.

Example form_s1_nil :
  if form_s1 [] [] (ex_intro _ [] (conj (C_nil _) (crel_ctx_cof_nil [] [] I))) then True else False.
Proof. vm_compute; exact I. Qed.
