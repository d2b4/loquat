(** The cases of path types in C4's checker on closures: their
    formation, and applications inferred under no cofibration hypotheses
    or absurd ones. A path type is formed when its line is, at a fresh
    dimension and the closures moved past it (CheckerShift.v), and its
    ends are checked against the line's ends read at the closures. Under
    no hypotheses, an application's head infers a closure that is read
    as a path closure (CheckerPathHead.v's [read_path]), and the
    application infers the line at its dimension, related to the line
    of every path type equal to the head's type, there; when it is not
    one, the head has no path type. Under absurd hypotheses every type
    is equal to every other, and an application infers the booleans.
    Part (e3d3c4a) of C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, following C3's CheckerTypes.v and
    CheckerRules.v (CartesianCircle), their [form_path] and
    [infer_papp], whose path head is read off the syntax by [whd], here
    off a closure.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import Presupposition TermInversion Injectivity CheckerConvFaces CheckerCases
  CheckerSyn CheckerBool CheckerElim CheckerShift CheckerPathHead.
Import ListNotations.


(** * Formation *)

(** A path type is formed from its line, at a fresh dimension, and its
    ends, checked against the line's ends. *)
Definition form_path phi A a0 a1 : forms (cshift_ctx phi) A -> checks phi a0 -> checks phi a1 ->
  forms phi (TPath A a0 a1).
Proof.
  intros fA c0 c1 D Ex.
  assert (Ex' : exists Gamma', ctx_of (cshift_ctx phi) (map (clo_at dshift) D) Gamma')
    by (destruct Ex as (Gamma & HG); exists (dshift_ctx Gamma); exact (ctx_of_dshift _ _ _ HG)).
  destruct (fA _ Ex') as [HA0 | N];
    [| right; intros Gamma HG W; exact (N _ (ctx_of_dshift _ _ _ HG) (proj1 (wf_path_inv _ _ _ _ _ W)))].
  pose (HA := fun Gamma (HG : ctx_of phi D Gamma) => HA0 _ (ctx_of_dshift _ _ _ HG)).
  pose (W := fun r Gamma (HG : ctx_of phi D Gamma) => wf_ty_dsubst1 _ _ _ r (HA _ HG)).
  destruct (c0 _ _ (ex_ty_of_syn _ _ _ Ex (W d0))) as [H0 | N];
    [| right; intros Gamma HG HW;
       exact (N _ _ HG (ty_of_syn _ _ _ _ HG (W d0 _ HG)) (proj1 (proj2 (wf_path_inv _ _ _ _ _ HW))))].
  destruct (c1 _ _ (ex_ty_of_syn _ _ _ Ex (W d1))) as [H1 | N]; [left | right]; intros Gamma HG.
  - exact (W_path _ _ _ _ _ (HA _ HG) (H0 _ _ HG (ty_of_syn _ _ _ _ HG (W d0 _ HG)))
      (H1 _ _ HG (ty_of_syn _ _ _ _ HG (W d1 _ HG)))).
  - intros HW; exact (N _ _ HG (ty_of_syn _ _ _ _ HG (W d1 _ HG)) (proj2 (proj2 (wf_path_inv _ _ _ _ _ HW)))).
Defined. (* computes: a decider, run by reduction *)

(** * Applications *)

(** Under no hypotheses, by the reading of the head's closure and its
    path head: the application infers the line at its dimension. *)
Definition infer_papp_nil t r : infers [] t -> infers [] (papp t r).
Proof.
  intros it D Ex.
  destruct (it _ Ex) as [[[[A rho] delta] HC] | N];
    [| right; intros Gamma HG X (Y & (A0 & a0 & a1 & Ht & _) & _)%has_ty_inv; exact (N _ HG _ Ht)].
  destruct (read_path _ _ _ _ (ex_ty_of_inferred _ _ _ _ Ex HC)) as [[[[[[A' b0] b1] rho'] delta'] [Ew Hp]] | Hn];
    [| right; intros Gamma HG X (Y & (A0 & a0 & a1 & Ht & _) & _)%has_ty_inv;
       destruct (HC _ HG) as (T & (HT & Hpr) & H);
       exact (Hn _ _ HG (conj (has_ty_wf_ty _ _ _ _ HT) H) _ _ _ (TE_sym _ _ _ _ (Hpr _ Ht)))].
  left; exists (A', rho', dscons r delta'); intros Gamma HG.
  destruct (HC _ HG) as (T & (HT & Hpr) & H); pose proof (conj (has_ty_wf_ty _ _ _ _ HT) H) as HT'.
  destruct Ew as (m & Ew); destruct (papp_parts _ _ _ _ _ _ _ _ _ _ _ _ HG HT' (Hp _ _ HG HT') Ew) as (X & x0 & x1 & E & HX).
  exists (ty_dsubst1 r X); split; [split |].
  - exact (T_papp _ _ _ _ _ _ r (T_conv _ _ _ _ _ HT E)).
  - intros Z (Z0 & (A0 & a0 & a1 & Ht & ->) & EZ)%has_ty_inv.
    destruct (path_inj _ _ _ _ _ _ _ (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ E) (Hpr _ Ht))) as (EA & _).
    exact (TE_trans _ _ _ _ _ (ty_eq_dsubst1 [] _ _ _ r EA) EZ).
  - exact (proj2 (HX r)).
Defined. (* computes: a decider, run by reduction *)

(** Under absurd hypotheses, at the booleans. *)
Definition infer_papp_absurd phi t r : entails phi cbot -> infers phi t -> infers phi (papp t r).
Proof.
  intros Hb it D Ex.
  pose (WB := fun Gamma (HG : ctx_of phi D Gamma) => W_bool _ _ (proj1 HG)).
  destruct (it _ Ex) as [[C HC] | N];
    [| right; intros Gamma HG X (Y & (A0 & a0 & a1 & Ht & _) & _)%has_ty_inv; exact (N _ HG _ Ht)].
  left; exists (syn_clo D TBool); intros Gamma HG; exists TBool.
  destruct (HC _ HG) as (T & (HT & _) & _); pose proof (wf_path_bool _ _ (proj1 HG)) as WP.
  pose proof (T_papp _ _ _ _ _ _ r (T_conv _ _ _ _ _ HT (TE_absurd _ _ _ _ Hb (has_ty_wf_ty _ _ _ _ HT) WP))) as Ha.
  split; [split; [exact Ha |] | exact (proj2 (ty_of_syn _ _ _ _ HG (WB _ HG)))].
  intros X HX; exact (TE_absurd _ _ _ _ Hb (WB _ HG) (has_ty_wf_ty _ _ _ _ HX)).
Defined. (* computes: a decider, run by reduction *)

(** An application inferred under no hypotheses or absurd ones. *)
Definition infer_papp phi t r : phi = [] \/ entails phi cbot -> infers phi t -> infers phi (papp t r).
Proof.
  intros Hf it; destruct (entails_dec phi cbot) as [Hb | Nb]; [exact (infer_papp_absurd _ _ _ Hb it) |].
  destruct phi as [| c phi']; [exact (infer_papp_nil _ _ it) |].
  exfalso; destruct Hf as [E | Hb]; [discriminate | exact (Nb Hb)].
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** The path type of booleans from [true] to [true] is valid in the
    empty context. *)
Example wf_path_bool_nil : wf_ty [] [] (TPath TBool ttrue ttrue).
Proof. exact (wf_path_bool _ _ (C_nil [])). Qed.
