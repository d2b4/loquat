(** The case of codes of path types in C4's checker on closures. A code
    [cpath a a0 a1] infers the universe that its line's closure is read
    as, the line inferred past a fresh dimension at the closures moved
    along the shift (CheckerShift.v) and read under the shifted
    hypotheses, its ends checked against the line's decodings at [0]
    and [1] ([infer_cpath_by]). Under no hypotheses or absurd ones the
    shifted hypotheses are again such; under hypotheses that entail a
    solved face's equations, the shifted ones entail those of the
    unifier lifted along the shift, which makes them hold, and the
    closure is read at its instance there (CheckerUnivHead.v's
    [read_univ_unifier]). Part (e3d3d2b) of C4's Dec
    (docs/plans/c4-dec.md).

    Source: Written here, after CheckerCodes.v's codes of families and
    CheckerPath.v's [form_path], whose line is formed past a fresh
    dimension.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Unifiers.
From Loquat.CartesianUniverses Require Import Presupposition TermInversion CheckerConvFaces CheckerSyn CheckerCases
  CheckerBool CheckerElim CheckerPointed CheckerShift CheckerUnivHead CheckerCodes.
Import ListNotations.

(** * Over a reading past a fresh dimension *)

(** A code of a path type infers the universe its line's closure is
    read as under the shifted hypotheses, when its ends are checked
    against the line's decodings at the ends of the interval. *)
Definition infer_cpath_by phi
  (rd : forall D A rho delta, (exists Gamma T, ctx_of (cshift_ctx phi) D Gamma /\
    ty_of (cshift_ctx phi) Gamma (A, rho, delta) T) -> univ_reading (cshift_ctx phi) D A rho delta)
  a a0 a1 : infers (cshift_ctx phi) a -> checks phi a0 -> checks phi a1 -> infers phi (cpath a a0 a1).
Proof.
  intros ia c0 c1 D Ex.
  pose (HG' := fun Gamma (HG : ctx_of phi D Gamma) => ctx_of_dshift _ _ _ HG).
  assert (Ex' : exists Gamma', ctx_of (cshift_ctx phi) (map (clo_at dshift) D) Gamma')
    by (destruct Ex as (Gamma & HG); exact (ex_intro _ _ (HG' _ HG))).
  destruct (ia _ Ex') as [[[[A rho] delta] HC] | N];
    [| right; intros Gamma HG X (Y & (l & _ & Ha & _) & _)%has_ty_inv; exact (N _ (HG' _ HG) _ Ha)].
  destruct (rd _ _ _ _ (ex_ty_of_inferred _ _ _ _ Ex' HC)) as [[j Hu] | Hn];
    [| right; intros Gamma HG X (Y & (l & _ & Ha & _) & _)%has_ty_inv; destruct (HC _ (HG' _ HG)) as (T & (HT & Hpr) & H);
       exact (Hn _ _ (HG' _ HG) (conj (has_ty_wf_ty _ _ _ _ HT) H) l (TE_sym _ _ _ _ (Hpr _ Ha)))].
  pose proof (inferred_univ _ _ _ _ _ HC Hu) as Ha.
  pose (W := fun r Gamma (HG : ctx_of phi D Gamma) =>
    W_El _ _ j _ (has_ty_dsubst1 _ _ _ _ r (proj1 (Ha _ (HG' _ HG))))).
  destruct (c0 _ _ (ex_ty_of_syn _ _ _ Ex (W d0))) as [H0 | N];
    [| right; intros Gamma HG X (Y & (l & _ & _ & Hl0 & _) & _)%has_ty_inv;
       exact (N _ _ HG (ty_of_syn _ _ _ _ HG (W d0 _ HG)) Hl0)].
  destruct (c1 _ _ (ex_ty_of_syn _ _ _ Ex (W d1))) as [H1 | N];
    [| right; intros Gamma HG X (Y & (l & _ & _ & _ & Hl1) & _)%has_ty_inv;
       exact (N _ _ HG (ty_of_syn _ _ _ _ HG (W d1 _ HG)) Hl1)].
  left; exists (syn_clo D (TU j)); intros Gamma HG; exists (TU j).
  split; [split | exact (proj2 (ty_of_syn _ _ _ _ HG (W_U _ _ _ (proj1 HG))))].
  - exact (T_cpath _ _ _ _ _ _ (proj1 (Ha _ (HG' _ HG))) (H0 _ _ HG (ty_of_syn _ _ _ _ HG (W d0 _ HG)))
      (H1 _ _ HG (ty_of_syn _ _ _ _ HG (W d1 _ HG)))).
  - intros X (Y & (l & -> & Hal & _) & E)%has_ty_inv.
    exact (TE_trans _ _ _ _ _ (ty_eq_dsubst1 _ _ _ _ d0 (proj2 (Ha _ (HG' _ HG)) _ Hal)) E).
Defined. (* computes: a decider, run by reduction *)

(** * Under no hypotheses or absurd ones *)

(** Hypotheses that are none or absurd stay so past a fresh
    dimension. *)
Lemma shift_nil_absurd phi : phi = [] \/ entails phi cbot -> cshift_ctx phi = [] \/ entails (cshift_ctx phi) cbot.
Proof. intros [-> | Hb]; [left; reflexivity | right; exact (entails_cshift_bot _ Hb)]. Qed.

Definition infer_cpath phi a a0 a1 (Hf : phi = [] \/ entails phi cbot) :
  infers (cshift_ctx phi) a -> checks phi a0 -> checks phi a1 -> infers phi (cpath a a0 a1) :=
  infer_cpath_by phi (read_univ_nil_absurd (cshift_ctx phi) (shift_nil_absurd phi Hf)) a a0 a1.

(** * Under pointed hypotheses *)

(** By the reading of the line's closure at the lifted unifier of a
    solved face whose equations the hypotheses entail. *)
Definition infer_cpath_pointed phi F theta a a0 a1
  (HF : In F (choices (map nf phi))) (Hs : solve dvar F = Some theta) (He : forall e, In e F -> entails phi (eqc e)) :
  infers (cshift_ctx phi) a -> checks phi a0 -> checks phi a1 -> infers phi (cpath a a0 a1) :=
  infer_cpath_by phi (fun D A rho delta => read_univ_unifier (cshift_ctx phi) (dup theta) D A rho delta
    (unifier_shift _ _ (pointed_unifier phi F theta HF Hs He)) (Instances.sat_up _ _ (pointed_sat phi F theta HF Hs)))
    a a0 a1.

(** * Examples *)

(** A path type of codes whose line is [cU 1 1], which has no type,
    infers none at the empty context of closures under no hypotheses. *)
Example infer_cpath_nil Ex : if infer_cpath [] (cU 1 1) ttrue ttrue (or_introl eq_refl) (infer_cU [] 1 1)
  (chk_of_inf _ _ (infer_bool [] ttrue (or_introl eq_refl))) (chk_of_inf _ _ (infer_bool [] ttrue (or_introl eq_refl)))
  [] Ex then False else True.
Proof. exact I. Qed.
