(** The cases of applications and projections in C4's checker under
    pointed cofibration hypotheses: hypotheses that entail the equations
    of a face that unification solves. The head's inferred closure is
    read at the face's unifier under no hypotheses, as under none
    (CheckerFormer.v's [read_pi_pointed] and [read_sigma_pointed],
    once for both formers by [read_inferred_pointed]), and the parts it gives are related
    face by face under the hypotheses (CheckerFormer.v's
    [former_parts_pointed]). An application's closure is the family at
    the value of the argument's instance at the unifier, and a second
    projection's the family at the value of the first's; their types
    are equal under the hypotheses to the family's instances at the
    argument and at the first projection (DimConv.v), and the types of
    the eliminations to these by the injectivity of Π and Σ under
    hypotheses (InjectivityFaces.v). No hypotheses entail the equations
    of the empty face, whose unifier is the identity, so the cases under
    none are the pointed ones there ([infer_app_nil], [infer_fst_nil],
    [infer_snd_nil]), combined with those under absurd hypotheses
    ([infer_app], [infer_fst], [infer_snd]). Part (e3d3b4b) of C4's Dec
    (docs/plans/c4-dec.md).

    Source: Written here, following CheckerElim.v's parts of a head's
    closure under no hypotheses, after CheckerPair.v's [check_pair_pointed], which reads
    a Σ head at the unifier the same way.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import GluingEnvModel Presupposition TermInversion
  InjectivityFaces CheckerCtx CheckerHead CheckerParts CheckerConvFaces CheckerCases CheckerFormer CheckerPair
  CheckerBool CheckerElim.
Import ListNotations.

(** * The parts of a Π closure at the unifier *)

(** The same as CheckerPair.v's [pair_parts_pointed], for Π. *)
Theorem app_parts_pointed phi F theta D A rho delta Gamma T m A' B' rho' delta' :
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  ctx_of phi D Gamma -> ty_of phi Gamma (A, rho, delta) T ->
  (forall Gamma0 T0, ctx_of [] (map (clo_at theta) D) Gamma0 ->
    ty_of [] Gamma0 (A, cenv_shift theta rho, dcomp theta delta) T0 -> exists X Y, ty_eq [] Gamma0 T0 (TPi X Y)) ->
  cwhd m A (cenv_shift theta rho) (dcomp theta delta) = (TPi A' B', rho', delta') ->
  exists X Y, ty_eq phi Gamma T (TPi X Y) /\ ty_of phi Gamma (A', rho', delta') X /\
    forall u, has_ty phi Gamma u X -> ty_eq phi Gamma (ty_subst1 u Y) (ty_subst1 (tm_dsubst theta u) Y) /\
      ty_of phi Gamma (B', ccons (ceval (tm_dsubst theta u) (senv (map (clo_at theta) D) (fun k => k)) dvar) rho',
        delta') (ty_subst1 (tm_dsubst theta u) Y).
Proof.
  apply former_parts_pointed; [intros; exact I | exact cteq_pi_dom_parts | exact wf_pi_inv | reflexivity].
Qed.

(** * The parts of an inferred closure at the unifier *)

Section Pointed.

(** A former whose closures' parts, read at the unifier of a face that
    hypotheses entail, are related to the parts of types equal under
    them to one with the former at its head, as [pair_parts_pointed]
    and [app_parts_pointed] say. *)
Variable K : ty -> ty -> ty.
Hypothesis Hparts : forall phi F theta D A rho delta Gamma T m A' B' rho' delta',
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  ctx_of phi D Gamma -> ty_of phi Gamma (A, rho, delta) T ->
  (forall Gamma0 T0, ctx_of [] (map (clo_at theta) D) Gamma0 ->
    ty_of [] Gamma0 (A, cenv_shift theta rho, dcomp theta delta) T0 -> exists X Y, ty_eq [] Gamma0 T0 (K X Y)) ->
  cwhd m A (cenv_shift theta rho) (dcomp theta delta) = (K A' B', rho', delta') ->
  exists X Y, ty_eq phi Gamma T (K X Y) /\ ty_of phi Gamma (A', rho', delta') X /\
    forall u, has_ty phi Gamma u X -> ty_eq phi Gamma (ty_subst1 u Y) (ty_subst1 (tm_dsubst theta u) Y) /\
      ty_of phi Gamma (B', ccons (ceval (tm_dsubst theta u) (senv (map (clo_at theta) D) (fun k => k)) dvar) rho',
        delta') (ty_subst1 (tm_dsubst theta u) Y).

(** A reading of a closure's head at the former at the face's unifier,
    as CheckerFormer.v's [read_former_pointed] gives. *)
Variable read : forall phi F theta D A rho delta,
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  (exists Gamma T, ctx_of phi D Gamma /\ ty_of phi Gamma (A, rho, delta) T) ->
  {p : ty * ty * cenv * stage | let '(A', B', rho', delta') := p in
    (exists m, cwhd m A (cenv_shift theta rho) (dcomp theta delta) = (K A' B', rho', delta')) /\
    forall Gamma0 T0, ctx_of [] (map (clo_at theta) D) Gamma0 ->
      ty_of [] Gamma0 (A, cenv_shift theta rho, dcomp theta delta) T0 -> exists X Y, ty_eq [] Gamma0 T0 (K X Y)}
  + {forall Gamma T, ctx_of phi D Gamma -> ty_of phi Gamma (A, rho, delta) T -> forall X Y, ~ ty_eq phi Gamma (K X Y) T}.

(** As CheckerElim.v's [read_inferred], under the hypotheses, the
    closure read at the face's unifier. *)
Definition read_inferred_pointed phi F theta t D :
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  infers phi t -> (exists Gamma, ctx_of phi D Gamma) ->
  {p : ty * ty * cenv * stage | let '(A', B', rho', delta') := p in
    (exists Gamma X, ctx_of phi D Gamma /\ ty_of phi Gamma (A', rho', delta') X) /\
    forall Gamma, ctx_of phi D Gamma -> exists T X Y, principal phi Gamma t T /\ ty_eq phi Gamma T (K X Y) /\
      ty_of phi Gamma (A', rho', delta') X /\
      forall u, has_ty phi Gamma u X -> ty_eq phi Gamma (ty_subst1 u Y) (ty_subst1 (tm_dsubst theta u) Y) /\
        ty_of phi Gamma (B', ccons (ceval (tm_dsubst theta u) (senv (map (clo_at theta) D) (fun k => k)) dvar) rho',
          delta') (ty_subst1 (tm_dsubst theta u) Y)}
  + {forall Gamma, ctx_of phi D Gamma -> forall X Y, ~ has_ty phi Gamma t (K X Y)}.
Proof.
  intros HF Hs He it Ex.
  destruct (it _ Ex) as [[[[A rho] delta] HC] | N]; [| right; intros Gamma HG X Y Ht; exact (N _ HG _ Ht)].
  destruct (read _ _ _ _ _ _ _ HF Hs He (ex_ty_of_inferred _ _ _ _ Ex HC)) as [[[[[A' B'] rho'] delta'] [Ew HK]] | Hn];
    [| right; intros Gamma HG X Y Ht; destruct (HC _ HG) as (T & (HT & Hp) & H);
       exact (Hn _ _ HG (conj (has_ty_wf_ty _ _ _ _ HT) H) _ _ (TE_sym _ _ _ _ (Hp _ Ht)))].
  assert (Hq : forall Gamma, ctx_of phi D Gamma -> exists T X Y, principal phi Gamma t T /\ ty_eq phi Gamma T (K X Y) /\
    ty_of phi Gamma (A', rho', delta') X /\
    forall u, has_ty phi Gamma u X -> ty_eq phi Gamma (ty_subst1 u Y) (ty_subst1 (tm_dsubst theta u) Y) /\
      ty_of phi Gamma (B', ccons (ceval (tm_dsubst theta u) (senv (map (clo_at theta) D) (fun k => k)) dvar) rho',
        delta') (ty_subst1 (tm_dsubst theta u) Y)).
  { intros Gamma HG; destruct Ew as (m & Ew), (HC _ HG) as (T & Hpr & H).
    pose proof (conj (has_ty_wf_ty _ _ _ _ (proj1 Hpr)) H) as HT.
    destruct (Hparts _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF Hs He HG HT HK Ew) as (X & Y & E & H1 & H2).
    exists T, X, Y; exact (conj Hpr (conj E (conj H1 H2))). }
  left; exists (A', B', rho', delta'); split; [| exact Hq].
  destruct Ex as (Gamma & HG); destruct (Hq _ HG) as (T & X & Y & _ & _ & H1 & _).
  exists Gamma, X; exact (conj HG H1).
Defined. (* computes: a decider, run by reduction *)

End Pointed.

(** * Applications and projections *)

(** An application under hypotheses that entail a solved face's
    equations, by the reading of the head's closure at the face's
    unifier and its Π head: the result's closure is the family at the
    value of the argument's instance there. *)
Definition infer_app_pointed phi F theta t u :
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  infers phi t -> checks phi u -> infers phi (app t u).
Proof.
  intros HF Hs He it cu D Ex.
  destruct (read_inferred_pointed _ app_parts_pointed read_pi_pointed _ _ _ _ _ HF Hs He it Ex)
    as [[[[[A' B'] rho'] delta'] [Ex1 Hq]] | N];
    [| right; intros Gamma HG X (Y & (A0 & B0 & Ht & _) & _)%has_ty_inv; exact (N _ HG _ _ Ht)].
  destruct (cu _ _ Ex1) as [Hu | Nu];
    [| right; intros Gamma HG Z (Z0 & (A0 & B0 & Ht & Hu0 & _) & _)%has_ty_inv;
       destruct (Hq _ HG) as (T & X & Y & (_ & Hp) & E & H1 & _);
       destruct (pi_inj_cof _ _ _ _ _ _ (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ E) (Hp _ Ht))) as [EA _];
       exact (Nu _ _ HG H1 (T_conv _ _ _ _ _ Hu0 (TE_sym _ _ _ _ EA)))].
  left; exists (B', ccons (ceval (tm_dsubst theta u) (senv (map (clo_at theta) D) (fun k => k)) dvar) rho', delta').
  intros Gamma HG; destruct (Hq _ HG) as (T & X & Y & (HT & Hp) & E & H1 & H2).
  pose proof (Hu _ _ HG H1) as Hu'; destruct (H2 _ Hu') as [Eu H2'].
  exists (ty_subst1 (tm_dsubst theta u) Y); split; [split |].
  - exact (T_conv _ _ _ _ _ (T_app _ _ _ _ _ _ (T_conv _ _ _ _ _ HT E) Hu') Eu).
  - intros Z (Z0 & (A0 & B0 & Ht & _ & ->) & EZ)%has_ty_inv.
    destruct (pi_inj_cof _ _ _ _ _ _ (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ E) (Hp _ Ht))) as [_ EB].
    exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ Eu) (TE_trans _ _ _ _ _ (ty_eq_subst1 _ _ _ _ _ _ (proj1 HG) EB Hu') EZ)).
  - exact (proj2 H2').
Defined. (* computes: a decider, run by reduction *)

(** Projections under such hypotheses, by the reading of the head's
    closure at the face's unifier and its Σ head: the first infers the
    domain. *)
Definition infer_fst_pointed phi F theta t :
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  infers phi t -> infers phi (fst t).
Proof.
  intros HF Hs He it D Ex.
  destruct (read_inferred_pointed _ pair_parts_pointed read_sigma_pointed _ _ _ _ _ HF Hs He it Ex)
    as [[[[[A' B'] rho'] delta'] [_ Hq]] | N];
    [| right; intros Gamma HG X (Y & (B0 & Ht) & _)%has_ty_inv; exact (N _ HG _ _ Ht)].
  left; exists (A', rho', delta'); intros Gamma HG.
  destruct (Hq _ HG) as (T & X & Y & (HT & Hp) & E & H1 & _).
  exists X; split; [split |].
  - exact (T_fst _ _ _ _ _ (T_conv _ _ _ _ _ HT E)).
  - intros Z (Z0 & (B0 & Ht) & EZ)%has_ty_inv.
    refine (TE_trans _ _ _ _ _ (proj1 (sigma_inj_cof _ _ _ _ _ _ _)) EZ).
    exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ E) (Hp _ Ht)).
  - exact (proj2 H1).
Defined. (* computes: a decider, run by reduction *)

(** The second infers the family at the value of the first's instance
    at the unifier. *)
Definition infer_snd_pointed phi F theta t :
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  infers phi t -> infers phi (snd t).
Proof.
  intros HF Hs He it D Ex.
  destruct (read_inferred_pointed _ pair_parts_pointed read_sigma_pointed _ _ _ _ _ HF Hs He it Ex)
    as [[[[[A' B'] rho'] delta'] [_ Hq]] | N];
    [| right; intros Gamma HG X (Y & (A0 & B0 & Ht & _) & _)%has_ty_inv; exact (N _ HG _ _ Ht)].
  left; exists (B', ccons (ceval (tm_dsubst theta (fst t)) (senv (map (clo_at theta) D) (fun k => k)) dvar) rho',
    delta').
  intros Gamma HG; destruct (Hq _ HG) as (T & X & Y & (HT & Hp) & E & _ & H2).
  pose proof (T_conv _ _ _ _ _ HT E) as HT'; pose proof (T_fst _ _ _ _ _ HT') as Hf.
  destruct (H2 _ Hf) as [Eu H2'].
  exists (ty_subst1 (tm_dsubst theta (fst t)) Y); split; [split |].
  - exact (T_conv _ _ _ _ _ (T_snd _ _ _ _ _ HT') Eu).
  - intros Z (Z0 & (A0 & B0 & Ht & ->) & EZ)%has_ty_inv.
    destruct (sigma_inj_cof _ _ _ _ _ _ (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ E) (Hp _ Ht))) as [_ EB].
    exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ Eu) (TE_trans _ _ _ _ _ (ty_eq_subst1 _ _ _ _ _ _ (proj1 HG) EB Hf) EZ)).
  - exact (proj2 H2').
Defined. (* computes: a decider, run by reduction *)

(** * Under no hypotheses *)

(** As under pointed ones: no hypotheses entail the equations of the
    empty face, whose unifier is the identity. *)
Definition infer_app_nil t u : infers [] t -> checks [] u -> infers [] (app t u) :=
  infer_app_pointed [] [] dvar t u (or_introl eq_refl) eq_refl (fun e H => match H with end).

Definition infer_fst_nil t : infers [] t -> infers [] (fst t) :=
  infer_fst_pointed [] [] dvar t (or_introl eq_refl) eq_refl (fun e H => match H with end).

Definition infer_snd_nil t : infers [] t -> infers [] (snd t) :=
  infer_snd_pointed [] [] dvar t (or_introl eq_refl) eq_refl (fun e H => match H with end).

(** An application inferred under no hypotheses or absurd ones. *)
Definition infer_app phi t u : phi = [] \/ entails phi cbot -> infers phi t -> checks phi u ->
  infers phi (app t u) :=
  nil_or_absurd (fun phi => infers phi t -> checks phi u -> infers phi (app t u)) (infer_app_nil t u)
    (fun phi => infer_app_absurd phi t u) phi.

(** Projections inferred under no hypotheses or absurd ones. *)
Definition infer_fst phi t : phi = [] \/ entails phi cbot -> infers phi t -> infers phi (fst t) :=
  nil_or_absurd (fun phi => infers phi t -> infers phi (fst t)) (infer_fst_nil t)
    (fun phi Hb it => Datatypes.fst (infer_proj_absurd phi t Hb it)) phi.

Definition infer_snd phi t : phi = [] \/ entails phi cbot -> infers phi t -> infers phi (snd t) :=
  nil_or_absurd (fun phi => infers phi t -> infers phi (snd t)) (infer_snd_nil t)
    (fun phi Hb it => Datatypes.snd (infer_proj_absurd phi t Hb it)) phi.
