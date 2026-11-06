(** The clauses of C4's gluing family (Gluing.v): the relations that it
    holds at each type former, as definitions over the relations at the
    former's parts, and the sameness of relations that it holds them up
    to.

    Source: Written here, following C3's Gluing.v (CartesianCircle) for
    the clauses; the departures are those of Gluing.v's header. Part
    (n4b) of C4's Norm (docs/plans/c4-norm.md).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingEquivNf,
    CartesianUniverses.GluingS1, CartesianUniverses.GluingTie,
    CartesianUniverses.NbeCtx,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingEquivNf GluingS1 GluingTie.
From Loquat.CartesianUniverses Require Import NbeCtx.
Import ListNotations.

(** * The clauses *)

(** A reading that [bool]'s elimination reads as a constant or a
    neutral: a normal form, or out of fuel. *)
Definition rnormal (a : rd) : Prop := match a with RNf _ | RBot => True | _ => False end.

(** [c] reads at the identity stage as normal forms, each of them one of
    [u] at [T]. *)
Definition gnf (Gamma : list ty) (T : ty) (u : tm) (c : comp) : Prop :=
  forall m, rnormal (c m dvar) /\ forall t, rnfo (c m dvar) = Some t -> nf_of Gamma T u t.

(** [T] is related to the normal type that [(A, ρ, δ)] reads as, and
    reads as it in the environment of [Γ]. *)
Definition tyof (A : ty) (rho : cenv) (delta : stage) (Gamma : list ty) (T : ty) : Prop :=
  exists N, (exists m, readback_ty m A (cat rho m) delta = Some N) /\
    nfty_of Gamma T N /\ nbety Gamma T N.

(** What every clause of a term asks: [c] is regular, [u] has type [T],
    and [T] is related to the closure. *)
Definition gbase (A : ty) (rho : cenv) (delta : stage) (Gamma : list ty) (T : ty) (u : tm)
    (c : comp) : Prop :=
  creg c /\ has_ty [] Gamma u T /\ tyof A rho delta Gamma T.

(** The relations a closure defines. *)
Definition gtype : Type := list ty -> ty -> Prop.
Definition gterm : Type := list ty -> ty -> tm -> comp -> Prop.

(** [x] is glued to [b] at the closure's renaming [ξ] and stage [σ], at
    every later stage. *)
Definition gout (EA : (nat -> nat) -> stage -> gterm) (xi : nat -> nat) (sigma : stage)
    (Delta : list ty) (T : ty) (b : tm) (x : comp) : Prop :=
  forall tau, EA xi (dcomp tau sigma) (dctx tau Delta) (ty_dsubst tau T) (tm_dsubst tau b)
    (comp_shift tau x).

(** A Π or Σ type's parts, glued to the closures of [A] and of the family
    at each argument, at every renaming and stage: a neutral's readback
    reads them under a binder at every stage, where the clause's own
    existential at that stage names other parts, which no inversion of
    type equality relates to these. The domain is related to the closure in
    the completeness model ([gty_rel]), which gluing does not say through
    normal forms and which decides the relation of an argument to its term.
    An argument is related to its computation in that model too ([gtie]), for
    the reification of a neutral's argument, which reads it. *)
Definition gfam (A : ty) (rho : cenv) (delta : stage) (PA : (nat -> nat) -> stage -> gtype)
    (EA : (nat -> nat) -> stage -> gterm) (PB : (nat -> nat) -> stage -> comp -> gtype)
    (Gamma : list ty) (T1 T2 : ty) : Prop :=
  gty_rel Gamma T1 A rho delta /\
  forall sigma xi Delta, ren_ok xi (dctx sigma Gamma) Delta -> wf_ctx [] Delta ->
  PA xi sigma Delta (ty_ren xi (ty_dsubst sigma T1)) /\
  forall b x, cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) x x ->
    gout EA xi sigma Delta (ty_ren xi (ty_dsubst sigma T1)) b x ->
    gtie Delta (ty_ren xi (ty_dsubst sigma T1)) b x ->
    PB xi sigma x Delta (ty_subst1 b (ty_ren (up_ren xi) (ty_dsubst sigma T2))).

Definition gpair_ty (K : ty -> ty -> ty) A rho delta PA EA PB (C : ty) : gtype :=
  fun Gamma T => tyof C rho delta Gamma T /\
    exists T1 T2, ty_eq [] Gamma T (K T1 T2) /\ gfam A rho delta PA EA PB Gamma T1 T2.

Definition gpi_tm A B rho delta PA EA PB (EB : (nat -> nat) -> stage -> comp -> gterm) : gterm :=
  fun Gamma T u c => gbase (TPi A B) rho delta Gamma T u c /\
    exists T1 T2, ty_eq [] Gamma T (TPi T1 T2) /\ gfam A rho delta PA EA PB Gamma T1 T2 /\
    forall xi Delta, ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
    forall b x, cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) x x ->
      gout EA xi dvar Delta (ty_ren xi T1) b x ->
      gtie Delta (ty_ren xi T1) b x ->
      EB xi dvar x Delta (ty_subst1 b (ty_ren (up_ren xi) T2)) (app (tm_ren xi u) b)
        (capp (cren xi c) x).

(** The first projection is asked in the completeness model at every
    renaming: that model has no closure under renaming of a closure's
    derivation, so a renamed [c] could not supply it otherwise. The
    second is asked given the first glued at every later stage, at every
    renaming, as [gout] at a renamed context does not rename back: a
    neutral's first projection is known at the identity stage alone. Its
    argument is any computation pointwise equal to the renamed first
    projection, so that the family's index needs no move. *)
Definition gsigma_tm A B rho delta PA EA PB (EB : (nat -> nat) -> stage -> comp -> gterm) : gterm :=
  fun Gamma T u c => gbase (TSigma A B) rho delta Gamma T u c /\
    exists T1 T2, ty_eq [] Gamma T (TSigma T1 T2) /\ gfam A rho delta PA EA PB Gamma T1 T2 /\
    (forall xi, cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) (cren xi (cfst c)) (cren xi (cfst c))) /\
    EA (fun n => n) dvar Gamma T1 (fst u) (cfst c) /\
    forall xi Delta, ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
    forall x, cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) x x ->
      comp_eq x (cren xi (cfst c)) ->
      gout EA xi dvar Delta (ty_ren xi T1) (fst (tm_ren xi u)) x ->
      gtie Delta (ty_ren xi T1) (fst (tm_ren xi u)) x ->
      EB xi dvar x Delta (ty_subst1 (fst (tm_ren xi u)) (ty_ren (up_ren xi) T2)) (snd (tm_ren xi u))
        (cren xi (csnd c)).

(** A path type's parts, [PA σ r] and [EA σ r] at the closure of its line
    at [r] and the stage [σ]; the line at every stage, for its normal type
    under a fresh dimension. *)
Definition gpath_parts a0 a1 rho delta (PA : stage -> dim -> gtype) (EA : stage -> dim -> gterm)
    (Gamma : list ty) (T1 : ty) (t0 t1 : tm) : Prop :=
  (forall sigma r, PA sigma r (dctx sigma Gamma) (ty_dsubst (dscons r sigma) T1)) /\
  EA dvar d0 Gamma (ty_dsubst1 d0 T1) t0 (ceval a0 rho delta) /\
  EA dvar d1 Gamma (ty_dsubst1 d1 T1) t1 (ceval a1 rho delta).

Definition gpath_ty A a0 a1 rho delta PA EA : gtype :=
  fun Gamma T => tyof (TPath A a0 a1) rho delta Gamma T /\
    exists T1 t0 t1, ty_eq [] Gamma T (TPath T1 t0 t1) /\ gpath_parts a0 a1 rho delta PA EA Gamma T1 t0 t1.

Definition gpath_tm A a0 a1 rho delta PA EA : gterm :=
  fun Gamma T u c => gbase (TPath A a0 a1) rho delta Gamma T u c /\
    exists T1 t0 t1, ty_eq [] Gamma T (TPath T1 t0 t1) /\ gpath_parts a0 a1 rho delta PA EA Gamma T1 t0 t1 /\
    forall r, EA dvar r Gamma (ty_dsubst1 r T1) (papp u r) (cpapp c r).

(** A Glue type's parts, off its cofibration: the cofibration, that of the
    closure; its [B] at every stage; and at each stage where its
    cofibration holds, its [T], its equivalence and its function, the last
    related to the closure's in the completeness model, which [unglue]'s
    relation crosses through ([gfun_tie]), and the equivalence's normal form
    ([gequiv_nf]), which a normal Glue type keeps at its faces. *)
Definition gglue_parts a T f B rho delta (PB : stage -> gtype) (PT : stage -> gtype) (EF : stage -> gterm)
    (Gamma : list ty) (a' : cof) (T' : ty) (f' : tm) (B' : ty) : Prop :=
  entails [a'] (csubst delta a) /\ entails [csubst delta a] a' /\
  (forall sigma, PB sigma (dctx sigma Gamma) (ty_dsubst sigma B')) /\
  forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
    PT sigma (dctx sigma Gamma) (ty_dsubst sigma T') /\
    EF sigma (dctx sigma Gamma) (ty_dsubst sigma (equiv T' B')) (tm_dsubst sigma f')
      (ceval f (cenv_shift sigma rho) (dcomp sigma delta)) /\
    gfun_tie T f B (cenv_shift sigma rho) (dcomp sigma delta) (dctx sigma Gamma)
      (ty_dsubst sigma (TPi T' (ty_ren S B'))) (tm_dsubst sigma (fst f')) /\
    gequiv_nf T f B (cenv_shift sigma rho) (dcomp sigma delta) (dctx sigma Gamma)
      (ty_dsubst sigma (equiv T' B')) (tm_dsubst sigma f').

Definition gglue_ty a T f B rho delta PB PT EF : gtype :=
  fun Gamma X => tyof (TGlue a T f B) rho delta Gamma X /\
    exists a' T' f' B', ty_eq [] Gamma X (TGlue a' T' f' B') /\
      gglue_parts a T f B rho delta PB PT EF Gamma a' T' f' B'.

Definition gglue_tm a T f B rho delta PB (EB : stage -> gterm) PT EF : gterm :=
  fun Gamma X u c => gbase (TGlue a T f B) rho delta Gamma X u c /\
    exists a' T' f' B', ty_eq [] Gamma X (TGlue a' T' f' B') /\
      gglue_parts a T f B rho delta PB PT EF Gamma a' T' f' B' /\
      EB dvar Gamma B' (unglue a' f' u) (cunglue a rho delta (ceval f rho delta) c).

(** A code is related to its readback, and its decoding is glued, at a
    level below, to [TEl] of it. *)
Definition guniv_tm (G : nat -> ty -> cenv -> stage -> gtype) j rho delta : gterm :=
  fun Gamma T u c => gbase (TU j) rho delta Gamma T u c /\
    (forall m t, readback m (TU j) (cat rho m) delta (c m) = Some t -> nf_of Gamma (TU j) u t) /\
    (forall A' delta', ccode c dvar A' delta' -> G j A' (ccode_env c dvar) delta' Gamma (TEl u)) /\
    (forall e, ccne c dvar e -> nfty_of Gamma (TEl u) (TEl (unlift e))).

(** Two relations are the same. *)
Definition gty_same (P Q : gtype) : Prop := forall Gamma T, P Gamma T <-> Q Gamma T.
Definition gtm_same (E F : gterm) : Prop := forall Gamma T u c, E Gamma T u c <-> F Gamma T u c.

Lemma gty_same_refl P : gty_same P P.
Proof. intros Gamma T; reflexivity. Qed.

Lemma gtm_same_refl E : gtm_same E E.
Proof. intros Gamma T u c; reflexivity. Qed.

