(** The cases of path types in C4's checker on closures: their
    formation, and applications inferred under no cofibration
    hypotheses, absurd ones or pointed ones. A path type is formed when its line is, at a fresh
    dimension and the closures moved past it (CheckerShift.v), and its
    ends are checked against the line's ends read at the closures. Under
    no hypotheses, an application's head infers a closure that is read
    as a path closure (CheckerPathHead.v's [read_path]), and the
    application infers the line at its dimension, related to the line
    of every path type equal to the head's type, there; when it is not
    one, the head has no path type. Under absurd hypotheses every type
    is equal to every other, and an application infers the booleans.
    Under hypotheses that entail the equations of a face that
    unification solves, the head's closure is read at the face's unifier
    (CheckerPathHead.v's [read_path_pointed]), and the line of the path
    closure it gives, at the application's dimension, is related face by
    face under the hypotheses (CheckerPointed.v). Parts (e3d3c4a) and
    (e3d3c4c1) of C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, following C3's CheckerTypes.v and
    CheckerRules.v (CartesianCircle), their [form_path] and
    [infer_papp], whose path head is read off the syntax by [whd], here
    off a closure, under pointed hypotheses after CheckerElimPointed.v's
    [infer_app_pointed].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import CtxConv GluingEnvModel Presupposition TermInversion Injectivity
  InjectivityFaces CheckerConvFaces CheckerCtxCof CheckerCases CheckerSyn CheckerBool CheckerElim CheckerShift
  CheckerPointed CheckerHead CheckerPathHead.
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

(** * Under pointed hypotheses *)

(** A closure related under hypotheses that entail a solved face's
    equations to a type, whose instance at the face's unifier unfolds at
    a fuel to a path closure, every type related to the instance being
    equal to a path type: the type is equal under the hypotheses to a
    path type whose line at every dimension is related face by face to
    the path closure's line there. *)
Theorem papp_parts_pointed phi F theta D A rho delta Gamma T m A' b0 b1 rho' delta' :
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  ctx_of phi D Gamma -> ty_of phi Gamma (A, rho, delta) T ->
  (forall Gamma0 T0, ctx_of [] (map (clo_at theta) D) Gamma0 ->
    ty_of [] Gamma0 (A, cenv_shift theta rho, dcomp theta delta) T0 -> exists X x0 x1, ty_eq [] Gamma0 T0 (TPath X x0 x1)) ->
  cwhd m A (cenv_shift theta rho) (dcomp theta delta) = (TPath A' b0 b1, rho', delta') ->
  exists X x0 x1, ty_eq phi Gamma T (TPath X x0 x1) /\
    forall r, ty_of phi Gamma (A', rho', dscons r delta') (ty_dsubst1 r X).
Proof.
  intros HF Hs He HG HT Hh Ew; pose proof (pointed_unifier _ _ _ HF Hs He) as Hun.
  pose proof (ctx_of_pointed _ _ _ HF Hs He _ _ HG) as HG0; pose proof (ty_of_pointed _ _ _ HF Hs _ _ _ HT) as HT0.
  destruct (Hh _ _ HG0 HT0) as (X0 & y0 & y1 & E0).
  pose proof (ty_eq_inst _ _ _ _ theta E0 (Instances.sat_nil theta)) as E; cbn [ty_dsubst] in E.
  rewrite (dctx_pointed _ _ Hs), (ty_dsubst_pointed _ _ Hs) in E.
  eexists _, _, _; split.
  - exact (TE_trans _ _ _ _ _ (ty_eq_dsubst_conv _ _ _ _ (proj1 HT) Hun) (ty_eq_unifier _ _ _ _ _ Hun (proj1 HG) E)).
  - intros r; pose proof (proj1 (wf_path_inv _ _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E)))) as WX.
    pose proof (crel_path_dim _ _ _ _ _ _ _ _ _ _ _ _ _ _ r (crel_ty_of_cof_nil _ _ _ (proj2 HT0)) (TE_sym _ _ _ _ E) Ew)
      as H.
    exact (crel_ty_cof_unifier _ _ _ HF Hs He _ _ (A', rho', dscons r delta') (proj1 H) (proj1 HG)
      (wf_ty_dsubst1 _ _ _ r WX) H).
Qed.

(** An application under hypotheses that entail a solved face's
    equations, by the reading of the head's closure at the face's
    unifier and its path head: the application infers the line at its
    dimension. *)
Definition infer_papp_pointed phi F theta t r :
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  infers phi t -> infers phi (papp t r).
Proof.
  intros HF Hs He it D Ex.
  destruct (it _ Ex) as [[[[A rho] delta] HC] | N];
    [| right; intros Gamma HG X (Y & (A0 & a0 & a1 & Ht & _) & _)%has_ty_inv; exact (N _ HG _ Ht)].
  destruct (read_path_pointed _ _ _ _ _ _ _ HF Hs He (ex_ty_of_inferred _ _ _ _ Ex HC))
    as [[[[[[A' b0] b1] rho'] delta'] [Ew Hp]] | Hn];
    [| right; intros Gamma HG X (Y & (A0 & a0 & a1 & Ht & _) & _)%has_ty_inv;
       destruct (HC _ HG) as (T & (HT & Hpr) & H);
       exact (Hn _ _ HG (conj (has_ty_wf_ty _ _ _ _ HT) H) _ _ _ (TE_sym _ _ _ _ (Hpr _ Ht)))].
  left; exists (A', rho', dscons r delta'); intros Gamma HG.
  destruct (HC _ HG) as (T & (HT & Hpr) & H); pose proof (conj (has_ty_wf_ty _ _ _ _ HT) H) as HT'.
  destruct Ew as (m & Ew).
  destruct (papp_parts_pointed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF Hs He HG HT' Hp Ew) as (X & x0 & x1 & E & HX).
  exists (ty_dsubst1 r X); split; [split |].
  - exact (T_papp _ _ _ _ _ _ r (T_conv _ _ _ _ _ HT E)).
  - intros Z (Z0 & (A0 & a0 & a1 & Ht & ->) & EZ)%has_ty_inv.
    destruct (path_inj_cof _ _ _ _ _ _ _ _ (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ E) (Hpr _ Ht))) as (EA & _).
    exact (TE_trans _ _ _ _ _ (ty_eq_dsubst1 _ _ _ _ r EA) EZ).
  - exact (proj2 (HX r)).
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** The path type of booleans from [true] to [true] is valid in the
    empty context. *)
Example wf_path_bool_nil : wf_ty [] [] (TPath TBool ttrue ttrue).
Proof. exact (wf_path_bool _ _ (C_nil [])). Qed.
