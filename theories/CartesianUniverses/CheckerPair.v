(** The case of pairs in C4's checker, under no cofibration hypotheses,
    absurd ones or pointed ones. Under none, a pair is checked against a closure by
    reading the closure back: when its normal type is a Σ type, the
    types related to it are Σ types, and a search over fuels finds
    one at which the closure unfolds to a Σ closure (CheckerFormer.v's
    [read_sigma]); the first component is checked against its domain,
    and the second against its family at the first component's value in
    the context's environment, which is related to the family's
    instance at the first component (CheckerFamily.v's
    [crel_sigma_fst]). When the normal
    type is not a Σ type, no type related to it is a Σ type, and the
    pair has none of them (TermInversion.v). Under absurd hypotheses
    every type is equal to every other, and the components are checked
    at the booleans. Under hypotheses that entail the equations of a
    face that unification solves, the closure's instance at the face's
    unifier is read as under none (CheckerPointed.v), and the second
    component is checked against the family at the value of the first's
    instance there, whose type is equal under the hypotheses to the
    family's instance at the first component (DimConv.v). Parts
    (e3d3b3b) and (e3d3b3c2b) of C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, following C3's CheckerIntro.v
    (CartesianCircle), its [check_pair], whose Σ head is read off the
    syntax by [whd] and whose second component is checked at the
    family's syntactic instance, here at a closure; and CheckerLam.v,
    whose case of [λ] reads its Π head the same way, under pointed
    hypotheses too.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import CtxConv GluingEnvModel Presupposition TermInversion CheckerCtx CheckerHead
  CheckerParts CheckerFamily CheckerCtxCof CheckerConvFaces CheckerCases CheckerSyn CheckerBool CheckerFormer
  CheckerPointed.
Import ListNotations.

(** * The parts of a Σ closure *)

(** Under no hypotheses, for the checker: the domain is related to
    [X], and the family at each term of [X] to [Y]'s instance at it
    (CheckerFormer.v's [former_parts]). *)
Theorem pair_parts D A rho delta Gamma T m A' B' rho' delta' :
  ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T -> (exists X Y, ty_eq [] Gamma T (TSigma X Y)) ->
  cwhd m A rho delta = (TSigma A' B', rho', delta') ->
  exists X Y, ty_eq [] Gamma T (TSigma X Y) /\ ty_of [] Gamma (A', rho', delta') X /\
    forall u, has_ty [] Gamma u X ->
      ty_of [] Gamma (B', ccons (ceval u (senv D (fun k => k)) dvar) rho', delta') (ty_subst1 u Y).
Proof.
  apply former_parts;
    [intros; exact I | exact cteq_sigma_parts | intros Gamma0 A0 B0; apply wf_sigma_inv].
Qed.

(** Under hypotheses that entail a solved face's equations, from a Σ
    closure unfolded from the instance at the face's unifier, every type
    related to the instance being equal to a Σ type: the type is equal
    under the hypotheses to a Σ type whose domain is related to the
    closure's domain, and whose family at each term of the domain is
    equal to its instance at the term's instance at the unifier, to which
    the closure's family is related at that instance's value in the
    environment of the context's closures there. *)
Theorem pair_parts_pointed phi F theta D A rho delta Gamma T m A' B' rho' delta' :
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  ctx_of phi D Gamma -> ty_of phi Gamma (A, rho, delta) T ->
  (forall Gamma0 T0, ctx_of [] (map (clo_at theta) D) Gamma0 ->
    ty_of [] Gamma0 (A, cenv_shift theta rho, dcomp theta delta) T0 -> exists X Y, ty_eq [] Gamma0 T0 (TSigma X Y)) ->
  cwhd m A (cenv_shift theta rho) (dcomp theta delta) = (TSigma A' B', rho', delta') ->
  exists X Y, ty_eq phi Gamma T (TSigma X Y) /\ ty_of phi Gamma (A', rho', delta') X /\
    forall u, has_ty phi Gamma u X -> ty_eq phi Gamma (ty_subst1 u Y) (ty_subst1 (tm_dsubst theta u) Y) /\
      ty_of phi Gamma (B', ccons (ceval (tm_dsubst theta u) (senv (map (clo_at theta) D) (fun k => k)) dvar) rho',
        delta') (ty_subst1 (tm_dsubst theta u) Y).
Proof.
  intros HF Hs He HG HT Hsg Ew; pose proof (pointed_unifier _ _ _ HF Hs He) as Hun.
  pose proof (ctx_of_pointed _ _ _ HF Hs He _ _ HG) as HG0; pose proof (ty_of_pointed _ _ _ HF Hs _ _ _ HT) as HT0.
  destruct (Hsg _ _ HG0 HT0) as (X0 & Y0 & E0).
  pose proof (ty_eq_inst _ _ _ _ theta E0 (Instances.sat_nil theta)) as E; cbn [ty_dsubst] in E.
  rewrite (dctx_pointed _ _ Hs), (ty_dsubst_pointed _ _ Hs) in E.
  set (X := ty_dsubst theta X0) in E; set (Y := ty_dsubst theta Y0) in E; exists X, Y.
  destruct (wf_sigma_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E))) as [WX WY].
  pose proof (crel_ty_of_cof_nil _ _ _ (proj2 HT0)) as HC.
  pose proof (proj1 (crel_sigma_at _ _ _ _ _ _ _ _ _ _ _ _ HC (TE_sym _ _ _ _ E) Ew)) as HX.
  destruct (crel_ty_cof_unifier _ _ _ HF Hs He _ _ (A', rho', delta') (proj1 HX) (proj1 HG) WX HX) as [WX' HX'].
  pose proof (TE_trans _ _ _ _ _ (ty_eq_dsubst_conv _ _ _ _ (proj1 HT) Hun) (ty_eq_unifier _ _ _ _ _ Hun (proj1 HG) E))
    as ET.
  split; [exact ET |]; split; [exact (conj WX' HX') |]; intros u Hu.
  pose proof (has_ty_inst _ _ _ _ _ Hu (pointed_sat _ _ _ HF Hs)) as Hu0.
  unfold X in Hu0; rewrite (ty_dsubst_pointed _ _ Hs) in Hu0; fold X in Hu0; split.
  - destruct (wf_sigma_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ ET))) as [_ WY'].
    exact (ty_eq_subst1_arg _ _ _ _ _ _ (proj1 HG) WY' Hu (proj1 (proj2 (proj2 judg_dsubst_conv)) _ _ _ _ Hu _ Hun)).
  - pose proof (crel_sigma_fst _ _ _ _ _ _ _ _ _ _ _ _ _ _ (crel_ctx_of_cof_nil _ _ (proj2 HG0)) HC
      (TE_sym _ _ _ _ E) Ew Hu0) as Hf.
    exact (crel_ty_cof_unifier _ _ _ HF Hs He _ _ (B', _, _) (proj1 Hf) (proj1 HG)
      (wf_ty_subst1 _ _ _ _ _ (proj1 HG0) WY Hu0) Hf).
Qed.

(** * Pairs *)

(** Under no hypotheses, by the closure's reading and its Σ head. *)
Definition check_pair_nil u v : checks [] u -> checks [] v -> checks [] (pair u v).
Proof.
  intros cu cv D [[A rho] delta] Ex.
  destruct (read_sigma _ _ _ _ Ex) as [[[[[A' B'] rho'] delta'] [Ew Hs]] | Hn];
    [| right; intros Gamma T HG HT (X0 & (A0 & B0 & -> & _) & E)%has_ty_inv; exact (Hn _ _ HG HT _ _ E)].
  assert (Ex1 : exists Gamma X, ctx_of [] D Gamma /\ ty_of [] Gamma (A', rho', delta') X).
  { destruct Ex as (Gamma & T & HG & HT), Ew as (m & Ew).
    destruct (pair_parts _ _ _ _ _ _ _ _ _ _ _ HG HT (Hs _ _ HG HT) Ew) as (X & _ & _ & H1 & _).
    exists Gamma, X; exact (conj HG H1). }
  destruct (cu _ _ Ex1) as [Hu | Nu];
    [| right; intros Gamma T HG HT Hp; destruct Ew as (m & Ew);
       destruct (pair_parts _ _ _ _ _ _ _ _ _ _ _ HG HT (Hs _ _ HG HT) Ew) as (X & Y & E & H1 & _);
       exact (Nu _ _ HG H1 (proj1 (pair_inv_cof _ _ _ _ _ _ (T_conv _ _ _ _ _ Hp E))))].
  assert (Ex2 : exists Gamma Z, ctx_of [] D Gamma /\
    ty_of [] Gamma (B', ccons (ceval u (senv D (fun k => k)) dvar) rho', delta') Z).
  { destruct Ex as (Gamma & T & HG & HT), Ew as (m & Ew).
    destruct (pair_parts _ _ _ _ _ _ _ _ _ _ _ HG HT (Hs _ _ HG HT) Ew) as (X & Y & _ & H1 & H2).
    exists Gamma, (ty_subst1 u Y); exact (conj HG (H2 _ (Hu _ _ HG H1))). }
  destruct (cv _ _ Ex2) as [Hv | Nv]; [left | right]; intros Gamma T HG HT; destruct Ew as (m & Ew);
    destruct (pair_parts _ _ _ _ _ _ _ _ _ _ _ HG HT (Hs _ _ HG HT) Ew) as (X & Y & E & H1 & H2);
    pose proof (Hu _ _ HG H1) as Hu'.
  - destruct (wf_sigma_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E))) as [WX WY].
    exact (T_conv _ _ _ _ _ (T_pair _ _ _ _ _ _ WX WY Hu' (Hv _ _ HG (H2 _ Hu'))) (TE_sym _ _ _ _ E)).
  - intros Hp; exact (Nv _ _ HG (H2 _ Hu') (proj2 (pair_inv_cof _ _ _ _ _ _ (T_conv _ _ _ _ _ Hp E)))).
Defined. (* computes: a decider, run by reduction *)

(** Under absurd hypotheses, at the booleans and the booleans. *)
Definition check_pair_absurd phi u v : entails phi cbot -> checks phi u -> checks phi v -> checks phi (pair u v).
Proof.
  intros Hb cu cv D C Ex.
  pose (WB := fun Gamma (HG : ctx_of phi D Gamma) => W_bool _ _ (proj1 HG)).
  pose (WS := fun Gamma (HG : ctx_of phi D Gamma) =>
    W_sigma _ _ _ _ (WB _ HG) (W_bool _ _ (C_cons _ _ _ (proj1 HG) (WB _ HG)))).
  assert (Ex0 : exists Gamma, ctx_of phi D Gamma) by (destruct Ex as (Gamma & _ & HG & _); exists Gamma; exact HG).
  destruct (cu _ _ (ex_ty_of_syn _ _ _ Ex0 WB)) as [Hu | Nu];
    [| right; intros Gamma T HG (WT & _) Hp; apply (Nu _ _ HG (ty_of_syn _ _ _ _ HG (WB _ HG)));
       exact (proj1 (pair_inv_cof _ _ _ _ _ _ (T_conv _ _ _ _ _ Hp (TE_absurd _ _ _ _ Hb WT (WS _ HG)))))].
  destruct (cv _ _ (ex_ty_of_syn _ _ _ Ex0 WB)) as [Hv | Nv]; [left | right]; intros Gamma T HG (WT & _).
  - pose proof (T_pair _ _ _ _ _ _ (WB _ HG) (W_bool _ _ (C_cons _ _ _ (proj1 HG) (WB _ HG)))
      (Hu _ _ HG (ty_of_syn _ _ _ _ HG (WB _ HG))) (Hv _ _ HG (ty_of_syn _ _ _ _ HG (WB _ HG)))) as Hp.
    exact (T_conv _ _ _ _ _ Hp (TE_absurd _ _ _ _ Hb (WS _ HG) WT)).
  - intros Hp; apply (Nv _ _ HG (ty_of_syn _ _ _ _ HG (WB _ HG))).
    exact (proj2 (pair_inv_cof _ _ _ _ _ _ (T_conv _ _ _ _ _ Hp (TE_absurd _ _ _ _ Hb WT (WS _ HG))))).
Defined. (* computes: a decider, run by reduction *)

(** Under hypotheses that entail a solved face's equations, by the
    reading of the closure's instance at the face's unifier and its Σ
    head, the second component checked against the family at the value
    of the first's instance there. *)
Definition check_pair_pointed phi F theta u v :
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  checks phi u -> checks phi v -> checks phi (pair u v).
Proof.
  intros HF Hs He cu cv D [[A rho] delta] Ex.
  assert (Ex0 : exists Gamma0 T0, ctx_of [] (map (clo_at theta) D) Gamma0 /\
    ty_of [] Gamma0 (A, cenv_shift theta rho, dcomp theta delta) T0).
  { destruct Ex as (Gamma & T & HG & HT); exists (dctx theta Gamma), (ty_dsubst theta T).
    exact (conj (ctx_of_pointed _ _ _ HF Hs He _ _ HG) (ty_of_pointed _ _ _ HF Hs _ _ _ HT)). }
  destruct (read_sigma _ _ _ _ Ex0) as [[[[[A' B'] rho'] delta'] [Ew Hsg]] | Hn];
    [| right; intros Gamma T HG HT (X0 & (A0 & B0 & -> & _) & E)%has_ty_inv;
       exact (Hn _ _ (ctx_of_pointed _ _ _ HF Hs He _ _ HG) (ty_of_pointed _ _ _ HF Hs _ _ _ HT) _ _
         (ty_eq_inst _ _ _ _ _ E (pointed_sat _ _ _ HF Hs)))].
  assert (Ex1 : exists Gamma X, ctx_of phi D Gamma /\ ty_of phi Gamma (A', rho', delta') X).
  { destruct Ex as (Gamma & T & HG & HT), Ew as (m & Ew).
    destruct (pair_parts_pointed _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF Hs He HG HT Hsg Ew) as (X & _ & _ & H1 & _).
    exists Gamma, X; exact (conj HG H1). }
  destruct (cu _ _ Ex1) as [Hu | Nu];
    [| right; intros Gamma T HG HT Hp; destruct Ew as (m & Ew);
       destruct (pair_parts_pointed _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF Hs He HG HT Hsg Ew) as (X & Y & E & H1 & _);
       exact (Nu _ _ HG H1 (proj1 (pair_inv_cof _ _ _ _ _ _ (T_conv _ _ _ _ _ Hp E))))].
  assert (Ex2 : exists Gamma Z, ctx_of phi D Gamma /\
    ty_of phi Gamma (B', ccons (ceval (tm_dsubst theta u) (senv (map (clo_at theta) D) (fun k => k)) dvar) rho',
      delta') Z).
  { destruct Ex as (Gamma & T & HG & HT), Ew as (m & Ew).
    destruct (pair_parts_pointed _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF Hs He HG HT Hsg Ew) as (X & Y & _ & H1 & H2).
    exists Gamma, (ty_subst1 (tm_dsubst theta u) Y); exact (conj HG (proj2 (H2 _ (Hu _ _ HG H1)))). }
  destruct (cv _ _ Ex2) as [Hv | Nv]; [left | right]; intros Gamma T HG HT; destruct Ew as (m & Ew);
    destruct (pair_parts_pointed _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF Hs He HG HT Hsg Ew) as (X & Y & E & H1 & H2);
    pose proof (Hu _ _ HG H1) as Hu'; destruct (H2 _ Hu') as [Eu H2'].
  - destruct (wf_sigma_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E))) as [WX WY].
    exact (T_conv _ _ _ _ _ (T_pair _ _ _ _ _ _ WX WY Hu' (T_conv _ _ _ _ _ (Hv _ _ HG H2') (TE_sym _ _ _ _ Eu)))
      (TE_sym _ _ _ _ E)).
  - intros Hp; exact (Nv _ _ HG H2' (T_conv _ _ _ _ _ (proj2 (pair_inv_cof _ _ _ _ _ _ (T_conv _ _ _ _ _ Hp E))) Eu)).
Defined. (* computes: a decider, run by reduction *)

(** A pair checked under no hypotheses or absurd ones. *)
Definition check_pair phi u v : phi = [] \/ entails phi cbot -> checks phi u -> checks phi v ->
  checks phi (pair u v).
Proof.
  intros Hf cu cv; destruct (entails_dec phi cbot) as [Hb | Nb]; [exact (check_pair_absurd _ _ _ Hb cu cv) |].
  destruct phi as [| c phi']; [exact (check_pair_nil _ _ cu cv) |].
  exfalso; destruct Hf as [E | Hb]; [discriminate | exact (Nb Hb)].
Defined. (* computes: a decider, run by reduction *)
