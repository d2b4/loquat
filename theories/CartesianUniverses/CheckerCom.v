(** The case of compositions in C4's checker on closures, under any
    cofibration hypotheses. A composition's type is read off its syntax,
    its line at the target dimension, so its case reads no closure's
    head: the line is formed past a fresh dimension, the tube checked
    against it there under the shifted hypotheses with the tube's
    cofibration added, at the closures moved along the shift
    (CheckerShift.v), the base checked against the line at the source,
    and the tube at the source compared with the base where the
    cofibration holds (CheckerTmConv.v's [tm_eq_closed]). Part (e3d3c5)
    of C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, following C3's CheckerRules.v
    (CartesianCircle), its [infer_com], whose parts are decided at
    contexts of types, here at contexts related to closures, as
    CheckerPath.v's [form_path] and CheckerSplit.v's [check_split].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import TypingInversion TermInversion CheckerConvFaces CheckerCases
  CheckerSyn CheckerBool CheckerTmConv CheckerShift.
Import ListNotations.

(** * Compositions *)

(** A composition infers its line at the target, read at the closures,
    when its line is formed, its tube and base checked against the line,
    and the tube agrees with the base at the source where its
    cofibration holds. *)
Definition infer_com phi A r r' a t b :
  forms (cshift_ctx phi) A -> checks (cshift a :: cshift_ctx phi) t -> checks phi b ->
  infers phi (com A r r' a t b).
Proof.
  intros fA ct cb D Ex; set (D' := map (clo_at dshift) D).
  pose proof (cof_le_tl (cshift_ctx phi) (cshift a)) as Le.
  assert (Ex' : exists Gamma', ctx_of (cshift_ctx phi) D' Gamma')
    by (destruct Ex as (Gamma & HG); exists (dshift_ctx Gamma); exact (ctx_of_dshift _ _ _ HG)).
  destruct (fA _ Ex') as [HA0 | N];
    [| right; intros Gamma HG X H; exact (N _ (ctx_of_dshift _ _ _ HG) (proj1 (com_inv _ _ _ _ _ _ _ _ _ H)))].
  pose (HA := fun Gamma (HG : ctx_of phi D Gamma) => HA0 _ (ctx_of_dshift _ _ _ HG)).
  pose (L := fun Gamma (HG : ctx_of phi D Gamma) => ctx_of_le _ _ _ _ Le (ctx_of_dshift _ _ _ HG)).
  pose (LA := fun Gamma (HG : ctx_of phi D Gamma) =>
    ty_of_syn _ _ _ _ (L _ HG) (proj1 (proj2 judg_cof_le) _ _ _ (HA _ HG) _ Le)).
  pose (W := fun r0 Gamma (HG : ctx_of phi D Gamma) => wf_ty_dsubst1 _ _ _ r0 (HA _ HG)).
  assert (Ext : exists Gamma' A', ctx_of (cshift a :: cshift_ctx phi) D' Gamma' /\
    ty_of (cshift a :: cshift_ctx phi) Gamma' (syn_clo D' A) A')
    by (destruct Ex as (Gamma & HG); exists (dshift_ctx Gamma), A; exact (conj (L _ HG) (LA _ HG))).
  destruct (ct _ _ Ext) as [Ht | N];
    [| right; intros Gamma HG X H; exact (N _ _ (L _ HG) (LA _ HG) (proj1 (proj2 (com_inv _ _ _ _ _ _ _ _ _ H))))].
  destruct (cb _ _ (ex_ty_of_syn _ _ _ Ex (W r))) as [Hb | N];
    [| right; intros Gamma HG X H;
       exact (N _ _ HG (ty_of_syn _ _ _ _ HG (W r _ HG)) (proj1 (proj2 (proj2 (com_inv _ _ _ _ _ _ _ _ _ H)))))].
  pose (Ht' := fun Gamma (HG : ctx_of phi D Gamma) => Ht _ _ (L _ HG) (LA _ HG)).
  pose (Hb' := fun Gamma (HG : ctx_of phi D Gamma) => Hb _ _ HG (ty_of_syn _ _ _ _ HG (W r _ HG))).
  destruct (tm_eq_closed (a :: phi) phi D (syn_clo D (ty_dsubst1 r A)) (tm_dsubst1 r t) b (cof_le_tl phi a)
    (ex_ty_of_syn _ _ _ Ex (W r)) (fun Gamma A0 HG HA' =>
      let E := proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _
        (ty_of_eq _ _ _ _ _ (ty_of_syn _ _ _ _ HG (W r _ HG)) HA') _ (cof_le_tl phi a) in
      conj (T_conv _ _ _ _ _ (has_ty_dsubst1 (a :: phi) _ _ _ r (Ht' _ HG)) E)
        (T_conv _ _ _ _ _ (has_ty_cof_weaken _ a _ _ _ (Hb' _ HG)) E))) as [E | N].
  - left; exists (syn_clo D (ty_dsubst1 r' A)); intros Gamma HG; exists (ty_dsubst1 r' A).
    split; [split | exact (crel_ty_syn _ _ _ _ (W r' _ HG) (proj2 HG))].
    + exact (T_com _ _ _ _ _ _ _ _ (HA _ HG) (Ht' _ HG) (Hb' _ HG) (E _ _ HG (ty_of_syn _ _ _ _ HG (W r _ HG)))).
    + intros X (Y & [_ ->] & E')%has_ty_inv; exact E'.
  - right; intros Gamma HG X H.
    exact (N _ _ HG (ty_of_syn _ _ _ _ HG (W r _ HG)) (proj2 (proj2 (proj2 (com_inv _ _ _ _ _ _ _ _ _ H))))).
Defined. (* computes: a decider, run by reduction *)
