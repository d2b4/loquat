(** The case of path abstractions in C4's checker on closures under
    absurd cofibration hypotheses, and the comparison of ends and the
    parts of a path closure that it takes under none, which the case
    under pointed ones reads at the identity unifier of the empty face
    (CheckerPlamPointed.v's [check_plam_nil]). Under none, a path
    abstraction is checked against a closure by reading the closure
    back: when its normal type is a path type, a search over fuels finds
    a fuel at which it unfolds to a path closure (CheckerPathHead.v's
    [read_path]), whose line, moved past a fresh dimension, is related
    to the line of every path type equal to a type related to the
    closure (CheckerPathHead.v's [crel_path_line]); the body is checked against it at the
    closures moved past the dimension (CheckerShift.v). The body's ends
    are compared with the closure's ends, which are values, not terms:
    a term typed at a path type's end is equal to the type's end exactly
    when it reads back as the closure's end does ([path_end_read]), an
    instance of the same for any term whose value is related to a value
    ([end_read_cper]), which also gives that both read back
    ([end_reads_cper]), and the two readings are compared by searching
    their fuels ([end_read_dec]). When the normal type is not a path type, no type
    related to the closure is one, and the abstraction has none of them.
    Under absurd hypotheses every type is equal to every other, and the
    body is checked at the booleans. Part (e3d3c4b) of C4's Dec
    (docs/plans/c4-dec.md).

    Source: Written here, following C3's CheckerIntro.v
    (CartesianCircle), its [check_plam], whose path head is read off the
    syntax by [whd] and whose ends are compared as terms, here off a
    closure's reading and unfolding, its ends compared by their readings;
    and CheckerLam.v, the case of λ.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Import SyntaxDec NbeSemComplete GluingEnvStage NbePathEnds
  Presupposition TermInversion CheckerCtx CheckerHead CheckerConvFaces CheckerCtxCof CheckerCases
  CheckerSyn CheckerBool CheckerTmConv CheckerShift CheckerPathHead.
Import ListNotations.

(** * The ends of a path closure *)

(** The term [u] at the closures [D] and the value [c] read back alike
    at the closure [(A, ρ, δ)]. *)
Definition end_read D A rho delta u c : Prop :=
  exists v, (exists m, tm_read m D (A, rho, delta) u = Some v) /\ crb A rho delta c v.

(** The closure, the closures [D] and the value [c] are regular, and
    both [u] and [c] read back at the closure, at some fuel. *)
Definition end_reads D A rho delta u c : Prop :=
  cereg rho /\ Forall clo_reg D /\ creg c /\ (exists k v, tm_read k D (A, rho, delta) u = Some v) /\
  exists v, crb A rho delta c v.

(** Two values related at a closure related to a type read back alike
    there. *)
Lemma crel_cper_crb Gamma T A rho delta c0 c : crel_ty Gamma T (A, rho, delta) -> cper A rho delta c0 c ->
  exists w, crb A rho delta c0 w /\ crb A rho delta c w.
Proof.
  intros HC Hc; destruct (crel_ty_id _ _ _ _ _ HC) as (Gr & l & E1).
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as GL.
  pose proof (cteq_trans _ _ _ _ _ _ _ _ _ _ Gr GL Gr (cteq_sym _ _ _ _ _ _ _ GL Gr E1) E1) as E2.
  exact (cper_crb _ _ _ _ _ _ _ _ _ Gr Gr E2 Hc).
Qed.

(** A term typed at a type related to a closure is equal there to a
    term whose value at the closures is related, at the closure, to the
    value [c] exactly when it reads back as [c] does. *)
Theorem end_read_cper Gamma D T A rho delta u x c : crel_ctx Gamma D -> crel_ty Gamma T (A, rho, delta) ->
  has_ty [] Gamma u T -> has_ty [] Gamma x T -> cper A rho delta (ceval x (senv D (fun k => k)) dvar) c ->
  tm_eq [] Gamma u x T <-> end_read D A rho delta u c.
Proof.
  intros HD HC Hu Hx Hc; unfold end_read; rewrite (crel_tm_eq_read _ _ _ _ _ _ Hu Hx HD HC).
  destruct (crel_ty_id _ _ _ _ _ HC) as (Gr & _).
  destruct (crel_cper_crb _ _ _ _ _ _ _ HC Hc) as (w & Rx & Re).
  assert (Hm : forall c v, creg c -> crb A rho delta c w -> crb A rho delta c v -> v = w).
  { intros c0 v Gc R1 R2; exact (crb_unique _ _ _ _ _ _ (cereg_mono _ Gr) (proj1 Gc) R2 R1). }
  split; intros (v & Ru & Rv); exists v; split; [exact Ru | | exact Ru |].
  - rewrite (Hm _ _ (proj1 (cper_reg _ _ _ _ _ Hc)) Rx Rv); exact Re.
  - rewrite (Hm _ _ (proj2 (cper_reg _ _ _ _ _ Hc)) Re Rv); exact Rx.
Qed.

(** And a term typed at the type and a value related at the closure to
    another both read back there. *)
Lemma end_reads_cper Gamma D T A rho delta u c0 c : crel_ctx Gamma D -> crel_ty Gamma T (A, rho, delta) ->
  has_ty [] Gamma u T -> cper A rho delta c0 c -> end_reads D A rho delta u c.
Proof.
  intros HD HC Hu Hc; split; [exact (proj1 (crel_ty_id _ _ _ _ _ HC)) |].
  split; [exact (crel_ctx_reg _ _ HD) | split; [exact (proj2 (cper_reg _ _ _ _ _ Hc)) | split]].
  - destruct (crel_tm_read _ _ _ _ _ Hu HD HC) as (v & (k & Ek) & _); exists k, v; exact Ek.
  - destruct (crel_cper_crb _ _ _ _ _ _ _ HC Hc) as (w & _ & Re); exists w; exact Re.
Qed.

(** A term typed at an end of a path type equal to a type related to a
    closure, unfolded at a fuel to a path closure, is equal to the type's
    end exactly when it reads back as the closure's end does. *)
Theorem path_end_read Gamma D T X x0 x1 A rho delta m A' b0 b1 rho' delta' b u :
  crel_ctx Gamma D -> crel_ty Gamma T (A, rho, delta) -> ty_eq [] Gamma (TPath X x0 x1) T ->
  cwhd m A rho delta = (TPath A' b0 b1, rho', delta') -> has_ty [] Gamma u (ty_dsubst1 (dend b) X) ->
  tm_eq [] Gamma u (tend b x0 x1) (ty_dsubst1 (dend b) X) <->
  end_read D A' rho' (dscons (dend b) delta') u (ceval (tend b b0 b1) rho' delta').
Proof.
  intros HD HC E Ew Hu.
  pose proof (crel_path_dim _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dend b) HC E Ew) as CE.
  destruct (crel_path_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC E Ew) as (Gr & l0 & H).
  pose proof (wf_path_inv _ _ _ _ _ (proj1 (ty_eq_wf_ty _ _ _ _ E))) as (_ & H0 & H1).
  assert (Hx : has_ty [] Gamma (tend b x0 x1) (ty_dsubst1 (dend b) X)) by (destruct b; assumption).
  destruct (crel_ty_id _ _ _ _ _ CE) as (_ & l & E1).
  pose proof (crel_has _ _ _ _ Hx HD (fun k => k)) as Hxv.
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as GL.
  assert (He : cper (ty_dsubst1 (dend b) X) (cenv_id Gamma) dvar (ceval (tend b x0 x1) (cenv_id Gamma) dvar)
    (ceval (tend b b0 b1) rho' delta')).
  { apply (proj2 (cper_ty_dsubst _ _ _ _ _ _ GL)).
    refine (cper_eenv _ _ _ _ _ _ _ GL GL (ceenv_refl _) _
      (cper_r_eq _ _ _ _ _ _ GL (creg_eval _ _ _ Gr) _ (proj2 (H (fun k => k)) b))).
    - intros [| k]; cbn; [destruct b; reflexivity | reflexivity].
    - exact (comp_eq_eval _ _ _ _ _ (ceenv_ren_id _) (seq_refl _)). }
  exact (end_read_cper _ _ _ _ _ _ _ _ _ HD CE Hu Hx (proj1 (cper_teq _ _ _ _ _ _ _ _ _ GL Gr E1)
    (cper_trans _ _ _ _ _ _ GL (cper_sym _ _ _ _ _ GL Hxv) He))).
Qed.

(** Whether a term and a value read back alike at a closure, decided by
    comparing the readings the searches find, when each reads at some
    fuel. *)
Definition end_read_dec D A rho delta u c : cereg rho -> Forall clo_reg D -> creg c ->
  (exists m v, tm_read m D (A, rho, delta) u = Some v) -> (exists v, crb A rho delta c v) ->
  {end_read D A rho delta u c} + {~ end_read D A rho delta u c}.
Proof.
  intros Gr GD Gc X1 X2.
  assert (X2' : exists m v, readback m A (cat rho m) delta (c m) = Some v)
    by (destruct X2 as (v & m & E); exists m, v; exact E).
  destruct (fuel_search _ X1) as [v1 E1], (fuel_search _ X2') as [v2 E2].
  destruct (tm_dec v1 v2) as [<- | NE]; [left; exists v1; exact (conj E1 E2) | right].
  intros (v & (m1 & F1) & F2); apply NE; destruct E1 as (n1 & E1).
  rewrite (tm_read_unique _ _ _ _ _ _ _ _ _ Gr GD E1 F1).
  exact (crb_unique _ _ _ _ _ _ (cereg_mono _ Gr) (proj1 Gc) F2 E2).
Defined. (* computes: a decider, run by reduction *)

(** * Path abstractions at a path type *)

(** A closure related to a type equal to a path type, unfolded at a fuel
    to a path closure: the type is equal to a path type whose line is
    related, past a fresh dimension, to the closure's line at the
    closures moved past it. *)
Theorem plam_parts D A rho delta Gamma T m A' b0 b1 rho' delta' :
  ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T -> (exists X x0 x1, ty_eq [] Gamma T (TPath X x0 x1)) ->
  cwhd m A rho delta = (TPath A' b0 b1, rho', delta') ->
  exists X x0 x1, ty_eq [] Gamma T (TPath X x0 x1) /\ ctx_of [] (map (clo_at dshift) D) (dshift_ctx Gamma) /\
    ty_of [] (dshift_ctx Gamma) (A', cenv_shift dshift rho', dscons (dvar 0) (dcomp dshift delta')) X.
Proof.
  intros HG (_ & HT) (X & x0 & x1 & E) Ew; exists X, x0, x1.
  split; [exact E | split; [exact (ctx_of_dshift _ _ _ HG) |]].
  split; [exact (proj1 (wf_path_inv _ _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E)))) |].
  exact (crel_ty_cof_nil _ _ _
    (crel_path_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ (crel_ty_of_cof_nil _ _ _ HT) (TE_sym _ _ _ _ E) Ew)).
Qed.

(** * Path abstractions *)

(** Under absurd hypotheses, the body at the booleans past a fresh
    dimension. *)
Definition check_plam_absurd phi t : entails phi cbot -> checks (cshift_ctx phi) t -> checks phi (plam t).
Proof.
  intros Hb ct D C Ex; pose proof (entails_cshift_bot _ Hb) as Hb'.
  set (D' := map (clo_at dshift) D).
  pose (WB := fun Gamma' (HG : ctx_of (cshift_ctx phi) D' Gamma') => W_bool _ _ (proj1 HG)).
  assert (Ex' : exists Gamma' T', ctx_of (cshift_ctx phi) D' Gamma' /\
    ty_of (cshift_ctx phi) Gamma' (syn_clo D' TBool) T').
  { destruct Ex as (Gamma & _ & HG & _); pose proof (ctx_of_dshift _ _ _ HG) as HG'.
    exists (dshift_ctx Gamma), TBool; exact (conj HG' (ty_of_syn _ _ _ _ HG' (WB _ HG'))). }
  destruct (ct _ _ Ex') as [Ht | Nb]; [left | right]; intros Gamma T HG (WT & _);
    pose proof (ctx_of_dshift _ _ _ HG) as HG'.
  - pose proof (Ht _ _ HG' (ty_of_syn _ _ _ _ HG' (WB _ HG'))) as Ht1.
    pose proof (T_plam _ _ _ _ _ _ (WB _ HG') Ht1 (Typing.E_refl _ _ _ _ (has_ty_dsubst1 _ _ _ _ d0 Ht1))
      (Typing.E_refl _ _ _ _ (has_ty_dsubst1 _ _ _ _ d1 Ht1))) as Hl.
    exact (T_conv _ _ _ _ _ Hl (TE_absurd _ _ _ _ Hb (has_ty_wf_ty _ _ _ _ Hl) WT)).
  - intros (X & (A0 & a0 & a1 & -> & WA0 & Ht0 & _) & _)%has_ty_inv.
    apply (Nb _ _ HG' (ty_of_syn _ _ _ _ HG' (WB _ HG'))).
    exact (T_conv _ _ _ _ _ Ht0 (TE_absurd _ _ _ _ Hb' WA0 (WB _ HG'))).
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** The constant path at [true], typed at the path type of booleans from
    [true] to [true], has [true] for its body at the booleans. *)
Example plam_true_inv : has_ty [] [] (plam ttrue) (TPath TBool ttrue ttrue) -> has_ty [] [] ttrue TBool.
Proof. intros H; exact (proj1 (plam_inv_cof _ _ _ _ _ _ H)). Qed.
