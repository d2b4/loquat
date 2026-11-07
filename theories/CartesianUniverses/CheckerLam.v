(** The case of [λ] in C4's checker, under no cofibration hypotheses,
    absurd ones or pointed ones. Under none, a [λ] is checked against a closure by
    reading the closure back: when its normal type is a Π type, the
    types related to it are Π types, and a search over fuels finds
    one at which the closure unfolds to a Π closure (CheckerFormer.v's
    [read_pi]), whose domain extends the context and whose family, at
    the variable reflected at the domain, the body is checked against
    (CheckerParts.v); when it is not, no type related to it is a Π type,
    and the [λ] has none of them (TermInversion.v). Under absurd
    hypotheses every type is equal to every other, and the body is
    checked at the booleans over the booleans. Under hypotheses that
    entail the equations of a face that unification solves, the
    closure's instance at the face's unifier is read as under none, and
    the parts it gives are related face by face under the hypotheses
    (CheckerPointed.v), the type's equality to a Π type brought back by
    the unifier's equations (CtxConv.v). Parts (e3d3b3a) and
    (e3d3b3c2a) of C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, following C3's CheckerIntro.v
    (CartesianCircle), its [check_lam], whose Π head is read off the
    syntax by [whd], here off a closure's reading and unfolding.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import CtxConv GluingEnvModel GluingParts Presupposition TermInversion CheckerHead
  CheckerParts CheckerCtxCof CheckerConvFaces CheckerCases CheckerSyn CheckerBool CheckerFormer
  CheckerPointed.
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

(** * Under pointed hypotheses *)

(** A closure related under hypotheses that entail a solved face's
    equations to a type, whose instance at the face's unifier unfolds at
    a fuel to a Π closure, every type related to the instance being equal
    to a Π type: the type is equal under the hypotheses to a Π type whose
    parts are related face by face to the context extended by the
    domain and to the family at the variable reflected there. *)
Theorem lam_parts_pointed phi F theta D A rho delta Gamma T m A' B' rho' delta' :
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  ctx_of phi D Gamma -> ty_of phi Gamma (A, rho, delta) T ->
  (forall Gamma0 T0, ctx_of [] (map (clo_at theta) D) Gamma0 ->
    ty_of [] Gamma0 (A, cenv_shift theta rho, dcomp theta delta) T0 -> exists X Y, ty_eq [] Gamma0 T0 (TPi X Y)) ->
  cwhd m A (cenv_shift theta rho) (dcomp theta delta) = (TPi A' B', rho', delta') ->
  exists X Y, ty_eq phi Gamma T (TPi X Y) /\ ctx_of phi ((A', rho', delta') :: D) (X :: Gamma) /\
    ty_of phi (X :: Gamma) (B', ccons (cvar0 A' rho' delta') (cenv_ren S rho'), delta') Y.
Proof.
  intros HF Hs He HG HT Hpi Ew; pose proof (pointed_unifier _ _ _ HF Hs He) as Hun.
  pose proof (ctx_of_pointed _ _ _ HF Hs He _ _ HG) as HG0; pose proof (ty_of_pointed _ _ _ HF Hs _ _ _ HT) as HT0.
  destruct (Hpi _ _ HG0 HT0) as (X0 & Y0 & E0).
  pose proof (ty_eq_inst _ _ _ _ theta E0 (Instances.sat_nil theta)) as E; cbn [ty_dsubst] in E.
  rewrite (dctx_pointed _ _ Hs), (ty_dsubst_pointed _ _ Hs) in E.
  set (X := ty_dsubst theta X0) in E; set (Y := ty_dsubst theta Y0) in E; exists X, Y.
  assert (Ec : dctx theta (X :: Gamma) = X :: dctx theta Gamma)
    by (cbn [map]; unfold X; rewrite (ty_dsubst_pointed _ _ Hs); reflexivity).
  destruct (wf_pi_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E))) as [WX WY].
  destruct (crel_pi_at _ _ _ _ _ _ _ _ _ _ _ _ (crel_ty_of_cof_nil _ _ _ (proj2 HT0)) (TE_sym _ _ _ _ E) Ew) as [HX HY].
  destruct (crel_ty_cof_unifier _ _ _ HF Hs He _ _ (A', rho', delta') (proj1 HX) (proj1 HG) WX HX) as [WX' HX'].
  split; [exact (TE_trans _ _ _ _ _ (ty_eq_dsubst_conv _ _ _ _ (proj1 HT) Hun) (ty_eq_unifier _ _ _ _ _ Hun (proj1 HG) E)) |].
  pose proof (C_cons _ _ _ (proj1 HG) WX') as HG'.
  split; [exact (conj HG' (crel_ctx_cof_cons _ _ _ _ (A', rho', delta') (proj2 HG) (proj1 HX) HX')) |].
  rewrite <- Ec in WY, HY; exact (crel_ty_cof_unifier _ _ _ HF Hs He _ _ (B', _, _) (proj1 HY) HG' WY HY).
Qed.

(** Under hypotheses that entail a solved face's equations, by the
    reading of the closure's instance at the face's unifier and its Π
    head. *)
Definition check_lam_pointed phi F theta t :
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  checks phi t -> checks phi (lam t).
Proof.
  intros HF Hs He ct D [[A rho] delta] Ex.
  assert (Ex0 : exists Gamma0 T0, ctx_of [] (map (clo_at theta) D) Gamma0 /\
    ty_of [] Gamma0 (A, cenv_shift theta rho, dcomp theta delta) T0).
  { destruct Ex as (Gamma & T & HG & HT); exists (dctx theta Gamma), (ty_dsubst theta T).
    exact (conj (ctx_of_pointed _ _ _ HF Hs He _ _ HG) (ty_of_pointed _ _ _ HF Hs _ _ _ HT)). }
  destruct (read_pi _ _ _ _ Ex0) as [[[[[A' B'] rho'] delta'] [Ew Hpi]] | Hn];
    [| right; intros Gamma T HG HT (X0 & (A0 & B0 & -> & _) & E)%has_ty_inv;
       exact (Hn _ _ (ctx_of_pointed _ _ _ HF Hs He _ _ HG) (ty_of_pointed _ _ _ HF Hs _ _ _ HT) _ _
         (ty_eq_inst _ _ _ _ _ E (pointed_sat _ _ _ HF Hs)))].
  assert (Ex' : exists Gamma' T', ctx_of phi ((A', rho', delta') :: D) Gamma' /\
    ty_of phi Gamma' (B', ccons (cvar0 A' rho' delta') (cenv_ren S rho'), delta') T').
  { destruct Ex as (Gamma & T & HG & HT), Ew as (m & Ew).
    destruct (lam_parts_pointed _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF Hs He HG HT Hpi Ew) as (X & Y & _ & H1 & H2).
    exists (X :: Gamma), Y; exact (conj H1 H2). }
  destruct (ct _ _ Ex') as [Ht | Nb]; [left | right]; intros Gamma T HG HT; destruct Ew as (m & Ew);
    destruct (lam_parts_pointed _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF Hs He HG HT Hpi Ew) as (X & Y & E & H1 & H2).
  - destruct (wf_pi_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E))) as [WX WY].
    exact (T_conv _ _ _ _ _ (T_lam _ _ _ _ _ WX WY (Ht _ _ H1 H2)) (TE_sym _ _ _ _ E)).
  - intros Hl; exact (Nb _ _ H1 H2 (lam_inv_cof _ _ _ _ _ (T_conv _ _ _ _ _ Hl E))).
Defined. (* computes: a decider, run by reduction *)

(** A [λ] checked under no hypotheses or absurd ones. *)
Definition check_lam phi t : phi = [] \/ entails phi cbot -> checks phi t -> checks phi (lam t).
Proof.
  intros Hf ct; destruct (entails_dec phi cbot) as [Hb | Nb]; [exact (check_lam_absurd _ _ Hb ct) |].
  destruct phi as [| c phi']; [exact (check_lam_nil _ ct) |].
  exfalso; destruct Hf as [E | Hb]; [discriminate | exact (Nb Hb)].
Defined. (* computes: a decider, run by reduction *)
