(** The case of [λ] in C4's checker, under no cofibration hypotheses or
    absurd ones. Under none, a [λ] is checked against a closure by
    reading the closure back: when its normal type is a Π type, the
    types related to it are Π types, and a search over fuels finds
    one at which the closure unfolds to a Π closure (CheckerFormer.v's
    [read_pi]), whose domain extends the context and whose family, at
    the variable reflected at the domain, the body is checked against
    (CheckerParts.v); when it is not, no type related to it is a Π type,
    and the [λ] has none of them (TermInversion.v). Under absurd
    hypotheses every type is equal to every other, and the body is
    checked at the booleans over the booleans. Part (e3d3b3a) of C4's
    Dec (docs/plans/c4-dec.md).

    Source: Written here, following C3's CheckerIntro.v
    (CartesianCircle), its [check_lam], whose Π head is read off the
    syntax by [whd], here off a closure's reading and unfolding.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import GluingParts Presupposition TermInversion CheckerHead
  CheckerParts CheckerCtxCof CheckerCases CheckerSyn CheckerBool CheckerFormer.
Import ListNotations.

(** * The parts of a Π closure *)

(** A closure related to a type equal to a Π type, unfolded at a fuel to
    a Π closure: the context extended by its domain, and its family at
    the variable reflected there, are related to the Π type's parts. *)
Theorem lam_parts D A rho delta Gamma T m A' B' rho' delta' :
  ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T -> (exists X Y, ty_eq [] Gamma T (TPi X Y)) ->
  cwhd m A rho delta = (TPi A' B', rho', delta') ->
  exists X Y, ty_eq [] Gamma T (TPi X Y) /\ ctx_of [] ((A', rho', delta') :: D) (X :: Gamma) /\
    ty_of [] (X :: Gamma) (B', ccons (cvar0 A' rho' delta') (cenv_ren S rho'), delta') Y.
Proof.
  intros (HG & HD) (WT & HT) (X & Y & E) Ew; exists X, Y; split; [exact E |].
  destruct (crel_pi_at _ _ _ _ _ _ _ _ _ _ _ _ (crel_ty_of_cof_nil _ _ _ HT) (TE_sym _ _ _ _ E) Ew) as [HX HY].
  destruct (wf_pi_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E))) as [WX WY].
  split; [split; [exact (C_cons _ _ _ HG WX) |] | split; [exact WY | exact (crel_ty_cof_nil _ _ _ HY)]].
  exact (crel_ctx_cof_cons _ _ _ _ (A', rho', delta') HD (proj1 HX) (crel_ty_cof_nil _ _ _ HX)).
Qed.

(** * [λ] *)

(** Under no hypotheses, by the closure's reading and its Π head. *)
Definition check_lam_nil t : checks [] t -> checks [] (lam t).
Proof.
  intros ct D [[A rho] delta] Ex.
  destruct (read_pi _ _ _ _ Ex) as [[[[[A' B'] rho'] delta'] [Ew Hpi]] | Hn];
    [| right; intros Gamma T HG HT (X0 & (A0 & B0 & -> & _) & E)%has_ty_inv; exact (Hn _ _ HG HT _ _ E)].
  assert (Ex' : exists Gamma' T', ctx_of [] ((A', rho', delta') :: D) Gamma' /\
    ty_of [] Gamma' (B', ccons (cvar0 A' rho' delta') (cenv_ren S rho'), delta') T').
  { destruct Ex as (Gamma & T & HG & HT), Ew as (m & Ew).
    destruct (lam_parts _ _ _ _ _ _ _ _ _ _ _ HG HT (Hpi _ _ HG HT) Ew) as (X & Y & _ & H1 & H2).
    exists (X :: Gamma), Y; exact (conj H1 H2). }
  destruct (ct _ _ Ex') as [Ht | Nb]; [left | right]; intros Gamma T HG HT; destruct Ew as (m & Ew);
    destruct (lam_parts _ _ _ _ _ _ _ _ _ _ _ HG HT (Hpi _ _ HG HT) Ew) as (X & Y & E & H1 & H2).
  - destruct (wf_pi_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E))) as [WX WY].
    exact (T_conv _ _ _ _ _ (T_lam _ _ _ _ _ WX WY (Ht _ _ H1 H2)) (TE_sym _ _ _ _ E)).
  - intros Hl; exact (Nb _ _ H1 H2 (lam_inv_cof _ _ _ _ _ (T_conv _ _ _ _ _ Hl E))).
Defined. (* computes: a decider, run by reduction *)

(** Under absurd hypotheses, at the booleans over the booleans. *)
Definition check_lam_absurd phi t : entails phi cbot -> checks phi t -> checks phi (lam t).
Proof.
  intros Hb ct D C Ex.
  pose (WB := fun Gamma (HG : ctx_of phi D Gamma) => W_bool _ _ (proj1 HG)).
  pose (D' := syn_clo D TBool :: D).
  assert (Ex' : exists Gamma' T', ctx_of phi D' Gamma' /\ ty_of phi Gamma' (syn_clo D' TBool) T').
  { destruct Ex as (Gamma & _ & HG & _); pose proof (ctx_of_cons _ _ _ _ HG (WB _ HG)) as HG'.
    exists (TBool :: Gamma), TBool; split; [exact HG' | exact (ty_of_syn _ _ _ _ HG' (W_bool _ _ (proj1 HG')))]. }
  destruct (ct _ _ Ex') as [Ht | Nb]; [left | right]; intros Gamma T HG (WT & _);
    pose proof (ctx_of_cons _ _ _ _ HG (WB _ HG)) as HG'; pose proof (W_bool _ _ (proj1 HG')) as WB'.
  - pose proof (T_lam _ _ _ _ _ (WB _ HG) WB' (Ht _ _ HG' (ty_of_syn _ _ _ _ HG' WB'))) as Hl.
    exact (T_conv _ _ _ _ _ Hl (TE_absurd _ _ _ _ Hb (has_ty_wf_ty _ _ _ _ Hl) WT)).
  - intros (X & (A0 & B0 & -> & WA0 & _ & Ht0) & _)%has_ty_inv; apply (Nb _ _ HG' (ty_of_syn _ _ _ _ HG' WB')).
    pose proof (has_ty_binder _ _ _ _ (proj1 HG) (WB _ HG) (TE_absurd _ _ _ _ Hb (WB _ HG) WA0) _ _ Ht0) as Ht1.
    exact (T_conv _ _ _ _ _ Ht1 (TE_absurd _ _ _ _ Hb (has_ty_wf_ty _ _ _ _ Ht1) WB')).
Defined. (* computes: a decider, run by reduction *)

(** A [λ] checked under no hypotheses or absurd ones. *)
Definition check_lam phi t : phi = [] \/ entails phi cbot -> checks phi t -> checks phi (lam t).
Proof.
  intros Hf ct; destruct (entails_dec phi cbot) as [Hb | Nb]; [exact (check_lam_absurd _ _ Hb ct) |].
  destruct phi as [| c phi']; [exact (check_lam_nil _ ct) |].
  exfalso; destruct Hf as [E | Hb]; [discriminate | exact (Nb Hb)].
Defined. (* computes: a decider, run by reduction *)
