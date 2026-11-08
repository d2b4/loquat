(** The case of path abstractions in C4's checker on closures, under
    hypotheses that entail the equations of a face that unification
    solves. The closure's instance at the face's unifier is read as
    under none (CheckerPathHead.v's [read_path_pointed]): when its
    normal type is a path type, the type is equal under the hypotheses
    to the path type that the unifier gives, whose line, past a fresh
    dimension, is related under the shifted hypotheses to the instance's
    line there (CheckerShift.v's [crel_ty_cof_unifier_dshift]), and the
    body is checked against it at the closures moved past the dimension.
    The ends, fixed by the unifier, are compared at the unifier's
    instance: a term typed under the hypotheses is equal to an end
    exactly when its instance there is, since the hypotheses entail the
    unifier's equations, and the instance is compared with the
    closure's end by their readings, as under none (CheckerPlam.v's
    [path_end_read]). No hypotheses entail the equations of the empty
    face, whose unifier is the identity, so the case under none is this
    one there ([check_plam_nil]), combined with the one under absurd
    hypotheses ([check_plam]). Part (e3d3c4c2) of C4's Dec
    (docs/plans/c4-dec.md).

    Source: Written here, following C3's CheckerIntro.v
    (CartesianCircle), its [check_plam], whose path head is read off the
    syntax by [whd] and whose ends are compared as terms, here off the
    reading of a closure's instance at a unifier; CheckerPlam.v, the
    case under no hypotheses; and CheckerLam.v's [check_lam_pointed].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import CtxConv GluingEnvModel NbePathEnds
  Presupposition TermInversion CheckerCtx CheckerHead CheckerConvFaces CheckerCtxCof CheckerCases CheckerBool CheckerTmConv
  CheckerShift CheckerPointed CheckerPathHead CheckerPlam.
Import ListNotations.

(** * The parts of a path closure at a unifier *)

(** A closure related under hypotheses that entail a solved face's
    equations to a type, whose instance at the face's unifier unfolds at
    a fuel to a path closure, every type related to the instance being
    equal to a path type: the type is equal under the hypotheses to a
    path type whose line is related under the shifted hypotheses to the
    path closure's line past a fresh dimension, and a term typed at one
    of its ends is equal to the end exactly when its instance at the
    unifier reads back as the closure's end does. *)
Theorem plam_parts_pointed phi F theta D A rho delta Gamma T m A' b0 b1 rho' delta' :
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  ctx_of phi D Gamma -> ty_of phi Gamma (A, rho, delta) T ->
  (forall Gamma0 T0, ctx_of [] (map (clo_at theta) D) Gamma0 ->
    ty_of [] Gamma0 (A, cenv_shift theta rho, dcomp theta delta) T0 -> exists X x0 x1, ty_eq [] Gamma0 T0 (TPath X x0 x1)) ->
  cwhd m A (cenv_shift theta rho) (dcomp theta delta) = (TPath A' b0 b1, rho', delta') ->
  exists X x0 x1, ty_eq phi Gamma T (TPath X x0 x1) /\
    ty_of (cshift_ctx phi) (dshift_ctx Gamma) (A', cenv_shift dshift rho', dscons (dvar 0) (dcomp dshift delta')) X /\
    forall b u, has_ty phi Gamma u (ty_dsubst1 (dend b) X) ->
      tm_eq phi Gamma u (tend b x0 x1) (ty_dsubst1 (dend b) X) <->
      end_read (map (clo_at theta) D) A' rho' (dscons (dend b) delta') (tm_dsubst theta u) (ceval (tend b b0 b1) rho' delta').
Proof.
  intros HF Hs He HG HT Hh Ew; pose proof (pointed_unifier _ _ _ HF Hs He) as Hun.
  pose proof (ctx_of_pointed _ _ _ HF Hs He _ _ HG) as HG0; pose proof (ty_of_pointed _ _ _ HF Hs _ _ _ HT) as HT0.
  destruct (Hh _ _ HG0 HT0) as (X0 & y0 & y1 & E0).
  pose proof (ty_eq_inst _ _ _ _ theta E0 (Instances.sat_nil theta)) as E; cbn [ty_dsubst] in E.
  rewrite (dctx_pointed _ _ Hs), (ty_dsubst_pointed _ _ Hs) in E.
  pose proof (crel_ty_of_cof_nil _ _ _ (proj2 HT0)) as HC0.
  eexists _, _, _; split; [| split].
  - exact (TE_trans _ _ _ _ _ (ty_eq_dsubst_conv _ _ _ _ (proj1 HT) Hun) (ty_eq_unifier _ _ _ _ _ Hun (proj1 HG) E)).
  - apply (crel_ty_cof_unifier_dshift _ _ _ _ _ _ _ _ HF Hs He
      (cereg_shift _ _ (proj1 (crel_path_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC0 (TE_sym _ _ _ _ E) Ew))) (proj1 HG)).
    + exact (proj1 (wf_path_inv _ _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E)))).
    + exact (crel_path_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC0 (TE_sym _ _ _ _ E) Ew).
  - intros b u Hu.
    assert (FX : forall Y, ty_dsubst theta (ty_dsubst1 (dend b) (ty_dsubst (dup theta) Y)) =
      ty_dsubst1 (dend b) (ty_dsubst (dup theta) Y)).
    { intros Y; rewrite !ty_dsubst1_dup, ty_dsubst_comp; apply ty_dsubst_ext; intros [| k]; cbn;
        [destruct b; reflexivity | exact (pointed_idem _ _ Hs k)]. }
    assert (FE : tm_dsubst theta (tend b (tm_dsubst theta y0) (tm_dsubst theta y1)) =
      tend b (tm_dsubst theta y0) (tm_dsubst theta y1)).
    { destruct b; cbn [tend]; rewrite tm_dsubst_comp; apply tm_dsubst_ext; exact (pointed_idem _ _ Hs). }
    pose proof (has_ty_inst _ _ _ _ _ Hu (pointed_sat _ _ _ HF Hs)) as Hu0; rewrite FX in Hu0.
    rewrite <- (path_end_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b _ (crel_ctx_of_cof_nil _ _ (proj2 HG0)) HC0 (TE_sym _ _ _ _ E) Ew Hu0).
    split; intros H.
    + pose proof (tm_eq_inst _ _ _ _ _ _ H (pointed_sat _ _ _ HF Hs)) as H0; rewrite FX, FE in H0; exact H0.
    + exact (E_trans _ _ _ _ _ _ (tm_eq_dsubst_conv _ _ _ _ _ Hu Hun) (tm_eq_unifier _ _ _ _ _ _ Hun (proj1 HG) H)).
Qed.

(** * Path abstractions under pointed hypotheses *)

(** Under hypotheses that entail a solved face's equations, by the
    reading of the closure's instance at the face's unifier and its path
    head: the body checked against the line past a fresh dimension under
    the shifted hypotheses, and its ends' instances at the unifier
    compared with the closure's ends by their readings. *)
Definition check_plam_pointed phi F theta t :
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  checks (cshift_ctx phi) t -> checks phi (plam t).
Proof.
  intros HF Hs He ct D [[A rho] delta] Ex.
  destruct (read_path_pointed _ _ _ _ _ _ _ HF Hs He Ex) as [[[[[[A' b0] b1] rho'] delta'] [Ew Hp]] | Hn];
    [| right; intros Gamma T HG HT (X0 & (A0 & a0 & a1 & -> & _) & E)%has_ty_inv; exact (Hn _ _ HG HT _ _ _ E)].
  set (D0 := map (clo_at theta) D).
  set (L := (A', cenv_shift dshift rho', dscons (dvar 0) (dcomp dshift delta'))).
  assert (Pp : forall Gamma T, ctx_of phi D Gamma -> ty_of phi Gamma (A, rho, delta) T ->
    exists X x0 x1, ty_eq phi Gamma T (TPath X x0 x1) /\ ty_of (cshift_ctx phi) (dshift_ctx Gamma) L X /\
      forall b u, has_ty phi Gamma u (ty_dsubst1 (dend b) X) ->
        tm_eq phi Gamma u (tend b x0 x1) (ty_dsubst1 (dend b) X) <->
        end_read D0 A' rho' (dscons (dend b) delta') (tm_dsubst theta u) (ceval (tend b b0 b1) rho' delta'))
    by (intros Gamma T HG HT; destruct Ew as (m & Ew); exact (plam_parts_pointed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF Hs He HG HT Hp Ew)).
  assert (Ex' : exists Gamma' T', ctx_of (cshift_ctx phi) (map (clo_at dshift) D) Gamma' /\ ty_of (cshift_ctx phi) Gamma' L T').
  { destruct Ex as (Gamma & T & HG & HT); destruct (Pp _ _ HG HT) as (X & x0 & x1 & _ & H2 & _).
    exists (dshift_ctx Gamma), X; exact (conj (ctx_of_dshift _ _ _ HG) H2). }
  destruct (ct _ _ Ex') as [Hb | Nb];
    [| right; intros Gamma T HG HT Hl; destruct (Pp _ _ HG HT) as (X & x0 & x1 & E & H2 & _);
       exact (Nb _ _ (ctx_of_dshift _ _ _ HG) H2 (proj1 (plam_inv_cof _ _ _ _ _ _ (T_conv _ _ _ _ _ Hl E))))].
  assert (Fx : cereg rho' /\ Forall clo_reg D0 /\ forall b,
    (exists k v, tm_read k D0 (A', rho', dscons (dend b) delta') (tm_dsubst theta (tm_dsubst1 (dend b) t)) = Some v) /\
    exists v, crb A' rho' (dscons (dend b) delta') (ceval (tend b b0 b1) rho' delta') v).
  { destruct Ex as (Gamma & T & HG & HT), Ew as (m & Ew); destruct (Pp _ _ HG HT) as (X & x0 & x1 & E & H2 & Pe).
    pose proof (ctx_of_pointed _ _ _ HF Hs He _ _ HG) as HG0; pose proof (ty_of_pointed _ _ _ HF Hs _ _ _ HT) as HT0.
    destruct (Hp _ _ HG0 HT0) as (X1 & y0 & y1 & E1).
    pose proof (crel_ty_of_cof_nil _ _ _ (proj2 HT0)) as HC0.
    split; [exact (proj1 (crel_path_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC0 (TE_sym _ _ _ _ E1) Ew)) |].
    split; [exact (crel_ctx_reg _ _ (crel_ctx_of_cof_nil _ _ (proj2 HG0))) |]; intros b.
    pose proof (has_ty_dsubst1 _ _ _ _ (dend b) (Hb _ _ (ctx_of_dshift _ _ _ HG) H2)) as Hu.
    pose proof (wf_path_inv _ _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E))) as (_ & Hx0 & Hx1).
    assert (Hx : has_ty phi Gamma (tend b x0 x1) (ty_dsubst1 (dend b) X)) by (destruct b; assumption).
    split.
    - pose proof (ty_eq_inst _ _ _ _ _ E (pointed_sat _ _ _ HF Hs)) as Ei; cbn [ty_dsubst] in Ei.
      pose proof (has_ty_inst _ _ _ _ _ Hu (pointed_sat _ _ _ HF Hs)) as Hu0; rewrite ty_dsubst_dsubst1 in Hu0.
      replace (dsubst theta (dend b)) with (dend b) in Hu0 by (destruct b; reflexivity).
      destruct (crel_tm_read _ _ _ _ _ Hu0 (crel_ctx_of_cof_nil _ _ (proj2 HG0))
        (crel_path_dim _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dend b) HC0 (TE_sym _ _ _ _ Ei) Ew)) as (v & (k & Ek) & _).
      exists k, v; exact Ek.
    - destruct (proj1 (Pe b _ Hx) (Typing.E_refl _ _ _ _ Hx)) as (v & _ & R); exists v; exact R. }
  pose (Dec := fun b => end_read_dec D0 A' rho' (dscons (dend b) delta') (tm_dsubst theta (tm_dsubst1 (dend b) t))
    (ceval (tend b b0 b1) rho' delta') (proj1 Fx) (proj1 (proj2 Fx)) (creg_eval _ _ _ (proj1 Fx))
    (proj1 (proj2 (proj2 Fx) b)) (proj2 (proj2 (proj2 Fx) b))).
  destruct (Dec false) as [R0 | N0]; [destruct (Dec true) as [R1 | N1] |].
  - left; intros Gamma T HG HT; destruct (Pp _ _ HG HT) as (X & x0 & x1 & E & H2 & Pe).
    pose proof (Hb _ _ (ctx_of_dshift _ _ _ HG) H2) as Ht.
    refine (T_conv _ _ _ _ _ (T_plam _ _ _ _ _ _ (proj1 H2) Ht _ _) (TE_sym _ _ _ _ E)).
    + exact (proj2 (Pe false _ (has_ty_dsubst1 _ _ _ _ d0 Ht)) R0).
    + exact (proj2 (Pe true _ (has_ty_dsubst1 _ _ _ _ d1 Ht)) R1).
  - right; intros Gamma T HG HT Hl; destruct (Pp _ _ HG HT) as (X & x0 & x1 & E & _ & Pe); apply N1.
    destruct (plam_inv_cof _ _ _ _ _ _ (T_conv _ _ _ _ _ Hl E)) as (Ht & _ & Ht1).
    exact (proj1 (Pe true _ (has_ty_dsubst1 _ _ _ _ d1 Ht)) Ht1).
  - right; intros Gamma T HG HT Hl; destruct (Pp _ _ HG HT) as (X & x0 & x1 & E & _ & Pe); apply N0.
    destruct (plam_inv_cof _ _ _ _ _ _ (T_conv _ _ _ _ _ Hl E)) as (Ht & Ht0 & _).
    exact (proj1 (Pe false _ (has_ty_dsubst1 _ _ _ _ d0 Ht)) Ht0).
Defined. (* computes: a decider, run by reduction *)

(** * Under no hypotheses *)

(** As under pointed ones: no hypotheses entail the equations of the
    empty face, whose unifier is the identity. *)
Definition check_plam_nil t : checks [] t -> checks [] (plam t) :=
  check_plam_pointed [] [] dvar t (or_introl eq_refl) eq_refl (fun e H => match H with end).

(** A path abstraction checked under no hypotheses or absurd ones. *)
Definition check_plam phi t : phi = [] \/ entails phi cbot -> checks (cshift_ctx phi) t -> checks phi (plam t) :=
  nil_or_absurd (fun phi => checks (cshift_ctx phi) t -> checks phi (plam t)) (check_plam_nil t)
    (fun phi => check_plam_absurd phi t) phi.
