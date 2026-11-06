(** A Kripke gluing relation between C4's terms, judged under no
    cofibration hypotheses, and the computations of their evaluation
    (Computations.v), toward the soundness of normalization by
    evaluation. As the completeness model's [teq_] (NbePer.v) it is an
    inductive family over a type closure [(A, ρ, δ)], with the relations
    it defines as indices: [glu_ l G A ρ δ P E] says that at the closure
    a type [T] is glued when [P Γ T], and a term [u] of type [T] is glued
    to the computation [c] when [E Γ T u c], each at the identity stage.
    [gl] and [gty] ask them at every stage. [gl] names the type, as C3's
    [rglued] does; a clause holds a type's parts as an existential
    (the type equals a Π type of some [T1] and [T2]), so it needs no
    inversion of type equality. Each clause holds [tyof]: the closure
    reads as a normal type that the type is related to (NfOf.v) and that
    it reads as in the environment of its context ([nbety]), and two
    types related to one closure are equal by the uniqueness of
    NfOfUnique.v. Here: the relations, and the levels of the universes.

    Source: Written here, following McTT,
    theories/Core/Soundness/LogicalRelation/Definitions.v at commit
    2643df3 (MIT), whose [glu_univ_elem_core] carries its relations as
    indices, and C3's Gluing.v (CartesianCircle) for its clauses. By the
    decision of 2026-11-05 in docs/process/decisions.md that reverses a
    step-indexed form, which cannot carry reflection. Departures:
    - Closures and values are computations, as in the completeness model:
      at one fuel a closure may not read at all, when its environment is
      out of fuel at a variable it decodes, and [tyof] asks that it read.
    - A family is asked only at arguments of the completeness model
      ([cper]), as [teq_pi]'s is at its [RA], and McTT's at [IR].
    - No equation is stated at the normal type, since a normal Glue
      type's chain is not well typed: normal forms are by the relation of
      NfOf.v, by the decision of 2026-11-05 in docs/process/decisions.md.
    - A code's clause holds its decoding's glued type, at a lower level.
    - [TEl t] is one stage's reading of [t], a code or a neutral code, and
      a Glue type's is one stage's reading of its cofibration: [teq_]'s
      clauses across stages are [gl]'s quantifier over stages here.
    Part (n4b) of C4's Norm (docs/plans/c4-norm.md).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingS1, CartesianUniverses.NfOf,
    CartesianUniverses.NbeCtx, CartesianUniverses.NbePer,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingS1.
From Loquat.CartesianUniverses Require Import NfOf NbePer NbeCtx.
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

(** [x] is glued to [b] at the closure's renaming [ξ], at every stage. *)
Definition gout (EA : (nat -> nat) -> stage -> gterm) (xi : nat -> nat) (Delta : list ty) (T : ty)
    (b : tm) (x : comp) : Prop :=
  forall tau, EA xi tau (dctx tau Delta) (ty_dsubst tau T) (tm_dsubst tau b) (comp_shift tau x).

(** A Π or Σ type's parts, glued to the closures of [A] and of the family
    at each argument. *)
Definition gfam (A : ty) (rho : cenv) (delta : stage) (PA : (nat -> nat) -> stage -> gtype)
    (EA : (nat -> nat) -> stage -> gterm) (PB : (nat -> nat) -> stage -> comp -> gtype)
    (Gamma : list ty) (T1 T2 : ty) : Prop :=
  forall xi Delta, ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  PA xi dvar Delta (ty_ren xi T1) /\
  forall b x, cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) x x ->
    gout EA xi Delta (ty_ren xi T1) b x ->
    PB xi dvar x Delta (ty_subst1 b (ty_ren (up_ren xi) T2)).

Definition gpair_ty (K : ty -> ty -> ty) A rho delta PA EA PB (C : ty) : gtype :=
  fun Gamma T => tyof C rho delta Gamma T /\
    exists T1 T2, ty_eq [] Gamma T (K T1 T2) /\ gfam A rho delta PA EA PB Gamma T1 T2.

Definition gpi_tm A B rho delta PA EA PB (EB : (nat -> nat) -> stage -> comp -> gterm) : gterm :=
  fun Gamma T u c => gbase (TPi A B) rho delta Gamma T u c /\
    exists T1 T2, ty_eq [] Gamma T (TPi T1 T2) /\ gfam A rho delta PA EA PB Gamma T1 T2 /\
    forall xi Delta, ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
    forall b x, cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) x x ->
      gout EA xi Delta (ty_ren xi T1) b x ->
      EB xi dvar x Delta (ty_subst1 b (ty_ren (up_ren xi) T2)) (app (tm_ren xi u) b)
        (capp (cren xi c) x).

Definition gsigma_tm A B rho delta PA EA PB (EB : (nat -> nat) -> stage -> comp -> gterm) : gterm :=
  fun Gamma T u c => gbase (TSigma A B) rho delta Gamma T u c /\
    exists T1 T2, ty_eq [] Gamma T (TSigma T1 T2) /\ gfam A rho delta PA EA PB Gamma T1 T2 /\
    cper A (cenv_ren (fun n => n) (cenv_shift dvar rho)) (dcomp dvar delta) (cfst c) (cfst c) /\
    EA (fun n => n) dvar Gamma T1 (fst u) (cfst c) /\
    EB (fun n => n) dvar (cfst c) Gamma (ty_subst1 (fst u) T2) (snd u) (csnd c).

(** A path type's parts, [PA σ r] and [EA σ r] at the closure of its line
    at [r] and the stage [σ]. *)
Definition gpath_parts a0 a1 rho delta (PA : stage -> dim -> gtype) (EA : stage -> dim -> gterm)
    (Gamma : list ty) (T1 : ty) (t0 t1 : tm) : Prop :=
  (forall r, PA dvar r Gamma (ty_dsubst1 r T1)) /\
  EA dvar d0 Gamma (ty_dsubst1 d0 T1) t0 (ceval a0 rho delta) /\
  EA dvar d1 Gamma (ty_dsubst1 d1 T1) t1 (ceval a1 rho delta).

Definition gpath_ty A a0 a1 rho delta PA EA : gtype :=
  fun Gamma T => tyof (TPath A a0 a1) rho delta Gamma T /\
    exists T1 t0 t1, ty_eq [] Gamma T (TPath T1 t0 t1) /\ gpath_parts a0 a1 rho delta PA EA Gamma T1 t0 t1.

Definition gpath_tm A a0 a1 rho delta PA EA : gterm :=
  fun Gamma T u c => gbase (TPath A a0 a1) rho delta Gamma T u c /\
    exists T1 t0 t1, ty_eq [] Gamma T (TPath T1 t0 t1) /\ gpath_parts a0 a1 rho delta PA EA Gamma T1 t0 t1 /\
    forall r, EA dvar r Gamma (ty_dsubst1 r T1) (papp u r) (cpapp c r).

(** A Glue type's parts, off its cofibration: its [B], and at each stage
    where its cofibration holds, its [T] and its equivalence. *)
Definition gglue_parts a f rho delta (PB : gtype) (PT : stage -> gtype) (EF : stage -> gterm)
    (Gamma : list ty) (T' : ty) (f' : tm) (B' : ty) : Prop :=
  PB Gamma B' /\
  forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
    PT sigma (dctx sigma Gamma) (ty_dsubst sigma T') /\
    EF sigma (dctx sigma Gamma) (ty_dsubst sigma (equiv T' B')) (tm_dsubst sigma f')
      (ceval f (cenv_shift sigma rho) (dcomp sigma delta)).

Definition gglue_ty a T f B rho delta PB PT EF : gtype :=
  fun Gamma X => tyof (TGlue a T f B) rho delta Gamma X /\
    exists a' T' f' B', ty_eq [] Gamma X (TGlue a' T' f' B') /\
      gglue_parts a f rho delta PB PT EF Gamma T' f' B'.

Definition gglue_tm a T f B rho delta PB (EB : gterm) PT EF : gterm :=
  fun Gamma X u c => gbase (TGlue a T f B) rho delta Gamma X u c /\
    exists a' T' f' B', ty_eq [] Gamma X (TGlue a' T' f' B') /\
      gglue_parts a f rho delta PB PT EF Gamma T' f' B' /\
      EB Gamma B' (unglue a' f' u) (cunglue a rho delta (ceval f rho delta) c).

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

(** * The family *)

Inductive glu_ (l : nat) (G : nat -> ty -> cenv -> stage -> gtype)
  : ty -> cenv -> stage -> gtype -> gterm -> Prop :=
| glu_bool rho delta P E :
    gty_same P (tyof TBool rho delta) ->
    gtm_same E (fun Gamma T u c => gbase TBool rho delta Gamma T u c /\
      gnf Gamma TBool u c) ->
    glu_ l G TBool rho delta P E
| glu_s1 rho delta P E :
    gty_same P (tyof TS1 rho delta) ->
    gtm_same E (fun Gamma T u c => gbase TS1 rho delta Gamma T u c /\
      forall m, gs1 Gamma u (c m dvar)) ->
    glu_ l G TS1 rho delta P E
| glu_univ j rho delta P E :
    j < l -> gty_same P (tyof (TU j) rho delta) -> gtm_same E (guniv_tm G j rho delta) ->
    glu_ l G (TU j) rho delta P E
| glu_pi A B rho delta (PA : (nat -> nat) -> stage -> gtype) (EA : (nat -> nat) -> stage -> gterm)
    (PB : (nat -> nat) -> stage -> comp -> gtype) (EB : (nat -> nat) -> stage -> comp -> gterm) P E :
    (forall xi sigma, glu_ l G A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
                        (PA xi sigma) (EA xi sigma)) ->
    (forall xi sigma x, cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) x x ->
       glu_ l G B (ccons x (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
         (PB xi sigma x) (EB xi sigma x)) ->
    gty_same P (gpair_ty TPi A rho delta PA EA PB (TPi A B)) ->
    gtm_same E (gpi_tm A B rho delta PA EA PB EB) ->
    glu_ l G (TPi A B) rho delta P E
| glu_sigma A B rho delta (PA : (nat -> nat) -> stage -> gtype) (EA : (nat -> nat) -> stage -> gterm)
    (PB : (nat -> nat) -> stage -> comp -> gtype) (EB : (nat -> nat) -> stage -> comp -> gterm) P E :
    (forall xi sigma, glu_ l G A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
                        (PA xi sigma) (EA xi sigma)) ->
    (forall xi sigma x, cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) x x ->
       glu_ l G B (ccons x (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
         (PB xi sigma x) (EB xi sigma x)) ->
    gty_same P (gpair_ty TSigma A rho delta PA EA PB (TSigma A B)) ->
    gtm_same E (gsigma_tm A B rho delta PA EA PB EB) ->
    glu_ l G (TSigma A B) rho delta P E
| glu_path A a0 a1 rho delta (PA : stage -> dim -> gtype) (EA : stage -> dim -> gterm) P E :
    (forall sigma r, glu_ l G A (cenv_shift sigma rho) (dscons r (dcomp sigma delta))
                       (PA sigma r) (EA sigma r)) ->
    gty_same P (gpath_ty A a0 a1 rho delta PA EA) ->
    gtm_same E (gpath_tm A a0 a1 rho delta PA EA) ->
    glu_ l G (TPath A a0 a1) rho delta P E
| glu_glue a T f B rho delta (PB : gtype) (EB : gterm) (PT : stage -> gtype) (ET : stage -> gterm)
    (PF : stage -> gtype) (EF : stage -> gterm) P E :
    decide [] (csubst delta a) = false ->
    glu_ l G B rho delta PB EB ->
    (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
       glu_ l G T (cenv_shift sigma rho) (dcomp sigma delta) (PT sigma) (ET sigma)) ->
    (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
       glu_ l G (equiv T B) (cenv_shift sigma rho) (dcomp sigma delta) (PF sigma) (EF sigma)) ->
    gty_same P (gglue_ty a T f B rho delta PB PT EF) ->
    gtm_same E (gglue_tm a T f B rho delta PB EB PT EF) ->
    glu_ l G (TGlue a T f B) rho delta P E
| glu_glue_on a T f B rho delta P E :
    decide [] (csubst delta a) = true -> glu_ l G T rho delta P E ->
    glu_ l G (TGlue a T f B) rho delta P E
| glu_el t rho delta A1 delta1 P E :
    ccode (ceval t rho delta) dvar A1 delta1 ->
    glu_ l G A1 (ccode_env (ceval t rho delta) dvar) delta1 P E ->
    glu_ l G (TEl t) rho delta P E
| glu_ne t rho delta e P E :
    ccne (ceval t rho delta) dvar e ->
    gty_same P (tyof (TEl t) rho delta) ->
    gtm_same E (fun Gamma T u c => gbase (TEl t) rho delta Gamma T u c /\
      gnf Gamma T u c) ->
    glu_ l G (TEl t) rho delta P E.

(** * The levels *)

(** [gels l j]: the glued types of a closure at the universe [TU j], for
    [j] below [l], as [uels]. *)
Fixpoint gels (l : nat) : nat -> ty -> cenv -> stage -> gtype :=
  match l with
  | 0 => fun _ _ _ _ _ _ => False
  | S l' => fun j A rho delta Gamma T =>
      if Nat.eqb j l'
      then exists P E, glu_ l' (gels l') A rho delta P E /\ P Gamma T
      else gels l' j A rho delta Gamma T
  end.

Definition glu (l : nat) : ty -> cenv -> stage -> gtype -> gterm -> Prop := glu_ l (gels l).

(** A type glued to the closure, and a term of it glued to a computation,
    at every stage. *)
Definition gty (l : nat) (A : ty) (rho : cenv) (delta : stage) (Gamma : list ty) (T : ty) : Prop :=
  forall sigma, exists P E, glu l A (cenv_shift sigma rho) (dcomp sigma delta) P E /\
    P (dctx sigma Gamma) (ty_dsubst sigma T).

Definition gl (l : nat) (A : ty) (rho : cenv) (delta : stage) (Gamma : list ty) (T : ty)
    (u : tm) (c : comp) : Prop :=
  forall sigma, exists P E, glu l A (cenv_shift sigma rho) (dcomp sigma delta) P E /\
    E (dctx sigma Gamma) (ty_dsubst sigma T) (tm_dsubst sigma u) (comp_shift sigma c).

(** * Examples *)

(** At [bool], [true] is glued to a computation that reads as it. *)
Example gl_true l : gl l TBool (fun _ _ _ => RBot) dvar [] TBool ttrue (fun _ _ => RNf ttrue).
Proof.
  intros sigma; exists (tyof TBool (cenv_shift sigma (fun _ _ _ => RBot)) (dcomp sigma dvar)).
  eexists; split; [apply glu_bool; [apply gty_same_refl | apply gtm_same_refl] |]; cbn.
  split; [split; [| split] | ].
  - split; [intros m m' _ s; apply rle_refl | intros m s s' _; reflexivity].
  - apply T_true, C_nil.
  - exists TBool; split; [exists 1; reflexivity | split; [apply nt_bool, C_nil | exists 1; reflexivity]].
  - intros m; split; [exact I |]; intros t Ht; injection Ht as <-; exact nf_of_true.
Qed.

(** The type [bool] is glued to its own closure. *)
Example gty_bool l : gty l TBool (fun _ _ _ => RBot) dvar [] TBool.
Proof.
  intros sigma; exists (tyof TBool (cenv_shift sigma (fun _ _ _ => RBot)) (dcomp sigma dvar)).
  eexists; split; [apply glu_bool; [apply gty_same_refl | apply gtm_same_refl] |]; cbn.
  exists TBool; split; [exists 1; reflexivity | split; [apply nt_bool, C_nil | exists 1; reflexivity]].
Qed.
