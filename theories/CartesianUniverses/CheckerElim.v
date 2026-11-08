(** The cases of applications and projections in C4's checker under
    absurd cofibration hypotheses, and the parts of their head's closure
    under none, which the cases under pointed ones read at the identity
    unifier of the empty face (CheckerElimPointed.v's [infer_app_nil]).
    Under none, the head's inferred closure is read back: when its normal type is a Π or Σ
    type, the head's principal type is equal to one, and a search over
    fuels finds a fuel at which the closure unfolds to a Π or Σ closure
    (CheckerFormer.v's [read_pi] and [read_sigma]), the reading stated
    once for both formers ([read_inferred]). An application
    checks its argument against the domain and infers the family at the
    argument's value in the context's environment, which is related to
    the family's instance at the argument (CheckerFormer.v's
    [former_parts]); a first projection infers the domain, and a second
    the family at the value of the first. Types of the eliminations are
    equal to these by the injectivity of Π and Σ (Injectivity.v). When
    the normal type is neither, no type of the head is a Π or Σ type.
    Under absurd hypotheses every type is equal to every other, and the
    eliminations infer the booleans. Part (e3d3b4a) of C4's Dec
    (docs/plans/c4-dec.md).

    Source: Written here, following C3's CheckerRules.v
    (CartesianCircle), its [infer_app], [infer_fst] and [infer_snd],
    whose heads are read off the syntax by [whd], here off a closure;
    and CheckerPair.v, whose pairs read their Σ head the same way.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Import GluingParts Presupposition TermInversion Injectivity CheckerCtx
  CheckerHead CheckerParts CheckerConvFaces CheckerCases CheckerSyn CheckerBool CheckerFormer.
Import ListNotations.

(** * The parts of an inferred closure *)

(** The same as CheckerPair.v's [pair_parts], for Π. *)
Theorem app_parts D A rho delta Gamma T m A' B' rho' delta' :
  ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T -> (exists X Y, ty_eq [] Gamma T (TPi X Y)) ->
  cwhd m A rho delta = (TPi A' B', rho', delta') ->
  exists X Y, ty_eq [] Gamma T (TPi X Y) /\ ty_of [] Gamma (A', rho', delta') X /\
    forall u, has_ty [] Gamma u X ->
      ty_of [] Gamma (B', ccons (ceval u (senv D (fun k => k)) dvar) rho', delta') (ty_subst1 u Y).
Proof.
  apply former_parts; [intros; exact I | exact cteq_pi_dom_parts | exact wf_pi_inv].
Qed.

(** A closure inferred for a term is related to a type at a context
    related to the closures, when there is one. *)
Lemma ex_ty_of_inferred phi D t C : (exists Gamma, ctx_of phi D Gamma) ->
  (forall Gamma, ctx_of phi D Gamma -> exists T, principal phi Gamma t T /\ crel_ty_cof phi Gamma T C) ->
  exists Gamma T, ctx_of phi D Gamma /\ ty_of phi Gamma C T.
Proof.
  intros (Gamma & HG) HC; destruct (HC _ HG) as (T & (Ht & _) & H); exists Gamma, T.
  exact (conj HG (conj (has_ty_wf_ty _ _ _ _ Ht) H)).
Qed.

Section Former.

(** A former whose closures' parts are related to the parts of types
    equal to one with the former at its head, as [pair_parts] and
    [app_parts] say. *)
Variable K : ty -> ty -> ty.
Hypothesis Hparts : forall D A rho delta Gamma T m A' B' rho' delta',
  ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T -> (exists X Y, ty_eq [] Gamma T (K X Y)) ->
  cwhd m A rho delta = (K A' B', rho', delta') ->
  exists X Y, ty_eq [] Gamma T (K X Y) /\ ty_of [] Gamma (A', rho', delta') X /\
    forall u, has_ty [] Gamma u X ->
      ty_of [] Gamma (B', ccons (ceval u (senv D (fun k => k)) dvar) rho', delta') (ty_subst1 u Y).

(** A reading of a closure's head at the former, as CheckerFormer.v's
    [read_former] gives. *)
Variable read : forall D A rho delta, (exists Gamma T, ctx_of [] D Gamma /\ ty_of [] Gamma (A, rho, delta) T) ->
  {p : ty * ty * cenv * stage | let '(A', B', rho', delta') := p in
    (exists m, cwhd m A rho delta = (K A' B', rho', delta')) /\
    forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T -> exists X Y, ty_eq [] Gamma T (K X Y)}
  + {forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T -> forall X Y, ~ ty_eq [] Gamma (K X Y) T}.

(** The head of a term's inferred closure read under no hypotheses:
    either a closure whose domain is related to a type at a context
    related to the closures, and whose parts are related, at each such
    context, to those of a type with the former at its head equal to
    the term's principal type; or at no context related to the closures
    has the term a type with the former at its head. *)
Definition read_inferred t D : infers [] t -> (exists Gamma, ctx_of [] D Gamma) ->
  {p : ty * ty * cenv * stage | let '(A', B', rho', delta') := p in
    (exists Gamma X, ctx_of [] D Gamma /\ ty_of [] Gamma (A', rho', delta') X) /\
    forall Gamma, ctx_of [] D Gamma -> exists T X Y, principal [] Gamma t T /\ ty_eq [] Gamma T (K X Y) /\
      ty_of [] Gamma (A', rho', delta') X /\
      forall u, has_ty [] Gamma u X ->
        ty_of [] Gamma (B', ccons (ceval u (senv D (fun k => k)) dvar) rho', delta') (ty_subst1 u Y)}
  + {forall Gamma, ctx_of [] D Gamma -> forall X Y, ~ has_ty [] Gamma t (K X Y)}.
Proof.
  intros it Ex.
  destruct (it _ Ex) as [[[[A rho] delta] HC] | N]; [| right; intros Gamma HG X Y Ht; exact (N _ HG _ Ht)].
  destruct (read _ _ _ _ (ex_ty_of_inferred _ _ _ _ Ex HC)) as [[[[[A' B'] rho'] delta'] [Ew HK]] | Hn];
    [| right; intros Gamma HG X Y Ht; destruct (HC _ HG) as (T & (HT & Hp) & H);
       exact (Hn _ _ HG (conj (has_ty_wf_ty _ _ _ _ HT) H) _ _ (TE_sym _ _ _ _ (Hp _ Ht)))].
  assert (Hq : forall Gamma, ctx_of [] D Gamma -> exists T X Y, principal [] Gamma t T /\ ty_eq [] Gamma T (K X Y) /\
    ty_of [] Gamma (A', rho', delta') X /\
    forall u, has_ty [] Gamma u X ->
      ty_of [] Gamma (B', ccons (ceval u (senv D (fun k => k)) dvar) rho', delta') (ty_subst1 u Y)).
  { intros Gamma HG; destruct Ew as (m & Ew), (HC _ HG) as (T & Hpr & H).
    pose proof (conj (has_ty_wf_ty _ _ _ _ (proj1 Hpr)) H) as HT.
    destruct (Hparts _ _ _ _ _ _ _ _ _ _ _ HG HT (HK _ _ HG HT) Ew) as (X & Y & E & H1 & H2).
    exists T, X, Y; exact (conj Hpr (conj E (conj H1 H2))). }
  left; exists (A', B', rho', delta'); split; [| exact Hq].
  destruct Ex as (Gamma & HG); destruct (Hq _ HG) as (T & X & Y & _ & _ & H1 & _).
  exists Gamma, X; exact (conj HG H1).
Defined. (* computes: a decider, run by reduction *)

End Former.

(** * Applications *)

(** Under absurd hypotheses, at the booleans. *)
Definition infer_app_absurd phi t u : entails phi cbot -> infers phi t -> checks phi u -> infers phi (app t u).
Proof.
  intros Hb it cu D Ex.
  pose (WB := fun Gamma (HG : ctx_of phi D Gamma) => W_bool _ _ (proj1 HG)).
  destruct (it _ Ex) as [[C HC] | N];
    [| right; intros Gamma HG X (Y & (A0 & B0 & Ht & _) & _)%has_ty_inv; exact (N _ HG _ Ht)].
  destruct (cu _ _ (ex_ty_of_syn _ _ _ Ex WB)) as [Hu | Nu];
    [| right; intros Gamma HG X (Y & (A0 & B0 & Ht & Hu0 & _) & _)%has_ty_inv;
       apply (Nu _ _ HG (ty_of_syn _ _ _ _ HG (WB _ HG)));
       exact (T_conv _ _ _ _ _ Hu0 (TE_absurd _ _ _ _ Hb (has_ty_wf_ty _ _ _ _ Hu0) (WB _ HG)))].
  left; exists (syn_clo D TBool); intros Gamma HG; exists TBool.
  destruct (HC _ HG) as (T & (HT & _) & _).
  pose proof (W_pi _ _ _ _ (WB _ HG) (W_bool _ _ (C_cons _ _ _ (proj1 HG) (WB _ HG)))) as WP.
  pose proof (T_app _ _ _ _ _ _ (T_conv _ _ _ _ _ HT (TE_absurd _ _ _ _ Hb (has_ty_wf_ty _ _ _ _ HT) WP))
    (Hu _ _ HG (ty_of_syn _ _ _ _ HG (WB _ HG)))) as Ha.
  split; [split; [exact Ha |] | exact (proj2 (ty_of_syn _ _ _ _ HG (WB _ HG)))].
  intros X HX; exact (TE_absurd _ _ _ _ Hb (WB _ HG) (has_ty_wf_ty _ _ _ _ HX)).
Defined. (* computes: a decider, run by reduction *)

(** * Projections *)

(** Under absurd hypotheses, at the booleans. *)
Definition infer_proj_absurd phi t : entails phi cbot -> infers phi t -> infers phi (fst t) * infers phi (snd t).
Proof.
  intros Hb it; split; intros D Ex; (destruct (it _ Ex) as [[C HC] | N]; [left | right]).
  2: intros Gamma HG X (Y & (B0 & Ht) & _)%has_ty_inv; exact (N _ HG _ Ht).
  3: intros Gamma HG X (Y & (A0 & B0 & Ht & _) & _)%has_ty_inv; exact (N _ HG _ Ht).
  all: exists (syn_clo D TBool); intros Gamma HG; exists TBool.
  all: pose proof (W_bool _ _ (proj1 HG)) as WB; destruct (HC _ HG) as (T & (HT & _) & _).
  all: pose proof (W_sigma _ _ _ _ WB (W_bool _ _ (C_cons _ _ _ (proj1 HG) WB))) as WS.
  all: pose proof (T_conv _ _ _ _ _ HT (TE_absurd _ _ _ _ Hb (has_ty_wf_ty _ _ _ _ HT) WS)) as HT'.
  all: split; [split; [| intros X HX; exact (TE_absurd _ _ _ _ Hb WB (has_ty_wf_ty _ _ _ _ HX))] |
    exact (proj2 (ty_of_syn _ _ _ _ HG WB))].
  - exact (T_fst _ _ _ _ _ HT').
  - exact (T_snd _ _ _ _ _ HT').
Defined. (* computes: a decider, run by reduction *)
