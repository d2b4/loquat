(** Normal forms of C2-Plain's terms and types, as a relation between a
    term or type, judged under no cofibration hypotheses, and a normal
    form of the shape (a′)'s readback writes (Evaluation.v), toward the
    soundness of that readback. Part (q3) of the experiment "Soundness
    of (a′) on C2-Plain" (docs/experiments/plainness-soundness.md).

    At a Glue type whose cofibration does not hold, a [glue]'s part is
    a system whose entry at each face is a normal form of the term's
    instance at the face's unifier, and its base a normal form of the
    term's [unglue], as C2's. Unlike C2's, a normal Glue type keeps its
    parts: its [T] is a chain of Glue types over [bool], one for each
    face, whose entry at a face is a normal form of [T]'s instance at
    the face's unifier ([nftysys_of], as [rbsys_ty] writes it), and the
    open terms of its equivalence are systems of normal forms of their
    instances, under the binder of their argument ([nfsys_of] in the
    extended context, as [readback_open] reads them). An [if] motive is
    any normal type, Glue types included. A neutral [unglue] keeps
    readback's placeholder [abort] for its equivalence. Each relation is
    closed under judgmental equality and conversion. Here: the
    relations and their typing; renaming is NfOfRen.v.

    Source: Written here, following C2's NfOf.v (CartesianGlue) for the
    fragment. Sterling and Angiuli, Normalization for Cubical Type
    Theory, LICS 2021, arXiv 2101.11479v2, write a Glue type's parts as
    partial normal forms (Fig. 7, p. 9), as the systems here write them.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.Presupposition,
    CartesianInterval.Faces, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.CartesianGlue_Plain Require Export Presupposition.
Import ListNotations.

(** * The relations *)

(** [ne_of Γ u e A]: [e] is a neutral normal form of [u], of type [A];
    [nf_of Γ A u t]: [t] is a normal form of [u] at [A];
    [nfty_of Γ C C']: [C'] is a normal form of the type [C];
    [nfsys_of Γ T u es s]: [s] is a system over [es] whose entry at [e]
    is a normal form of [u]'s instance at [e]'s unifier;
    [nftysys_of Γ T es S]: [S] is a chain of Glue types over [bool]
    whose entry at [e] is a normal form of [T]'s instance at [e]'s
    unifier. *)
Inductive ne_of : list ty -> tm -> tm -> ty -> Prop :=
| no_var Gamma n A : has_ty [] Gamma (var n) A -> ne_of Gamma (var n) (var n) A
| no_if Gamma C C' u e v1 t1 v2 t2 :
    nfty_of (TBool :: Gamma) C C' -> ne_of Gamma u e TBool ->
    nf_of Gamma (ty_subst1 ttrue C) v1 t1 -> nf_of Gamma (ty_subst1 tfalse C) v2 t2 ->
    ne_of Gamma (tif C u v1 v2) (tif C' e t1 t2) (ty_subst1 u C)
| no_unglue Gamma c T f g B u e a :
    ne_of Gamma u e (TGlue c T (qeqv f g) B) -> ~ entails [] c ->
    entails [c] a -> entails [a] c ->
    ne_of Gamma (unglue c (qeqv f g) u) (unglue a abort e) B
| no_conv Gamma u u' e A A' :
    ne_of Gamma u e A -> tm_eq [] Gamma u u' A -> ty_eq [] Gamma A A' -> ne_of Gamma u' e A'

with nf_of : list ty -> ty -> tm -> tm -> Prop :=
| nf_ne Gamma u e : ne_of Gamma u e TBool -> nf_of Gamma TBool u e
| nf_true Gamma u : tm_eq [] Gamma u ttrue TBool -> nf_of Gamma TBool u ttrue
| nf_false Gamma u : tm_eq [] Gamma u tfalse TBool -> nf_of Gamma TBool u tfalse
| nf_glue Gamma c T f g B u es s b :
    has_ty [] Gamma u (TGlue c T (qeqv f g) B) -> ~ entails [] c ->
    entails [c] (disj es) -> entails [disj es] c ->
    nfsys_of Gamma T u es s -> nf_of Gamma B (unglue c (qeqv f g) u) b ->
    nf_of Gamma (TGlue c T (qeqv f g) B) u (glue (disj es) s b)
| nf_conv Gamma A A' u u' t :
    nf_of Gamma A u t -> tm_eq [] Gamma u u' A -> ty_eq [] Gamma A A' -> nf_of Gamma A' u' t

with nfty_of : list ty -> ty -> ty -> Prop :=
| nt_bool Gamma : wf_ctx [] Gamma -> nfty_of Gamma TBool TBool
| nt_glue Gamma c T f g B es T' f' g' B' :
    wf_ty [] Gamma (TGlue c T (qeqv f g) B) -> ~ entails [] c ->
    entails [c] (disj es) -> entails [disj es] c ->
    nftysys_of Gamma T es T' ->
    nfsys_of (T :: Gamma) (ty_ren S B) f es f' ->
    nfsys_of (B :: Gamma) (ty_ren S T) g es g' ->
    nfty_of Gamma B B' ->
    nfty_of Gamma (TGlue c T (qeqv f g) B) (TGlue (disj es) T' (qeqv f' g') B')
| nt_conv Gamma C C2 C' : nfty_of Gamma C C' -> ty_eq [] Gamma C C2 -> nfty_of Gamma C2 C'

with nfsys_of : list ty -> ty -> tm -> list eqn -> tm -> Prop :=
| ns_nil Gamma T u : nfsys_of Gamma T u [] abort
| ns_cons Gamma T u e es n s :
    proper e = true ->
    nf_of (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) T) (tm_dsubst (face_mgu e) u) n ->
    nfsys_of Gamma T u es s ->
    nfsys_of Gamma T u (e :: es) (tsplit (eqc e) n (disj es) s)

with nftysys_of : list ty -> ty -> list eqn -> ty -> Prop :=
| nts_nil Gamma T : nftysys_of Gamma T [] TBool
| nts_cons Gamma T e es T0 S0 :
    proper e = true ->
    nfty_of (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) T) T0 ->
    nftysys_of Gamma T es S0 ->
    nftysys_of Gamma T (e :: es) (TGlue (eqc e) T0 abort S0).

Scheme ne_of_mut := Induction for ne_of Sort Prop
  with nf_of_mut := Induction for nf_of Sort Prop
  with nfty_of_mut := Induction for nfty_of Sort Prop
  with nfsys_of_mut := Induction for nfsys_of Sort Prop
  with nftysys_of_mut := Induction for nftysys_of Sort Prop.
Combined Scheme nf_of_all_mut from ne_of_mut, nf_of_mut, nfty_of_mut, nfsys_of_mut,
  nftysys_of_mut.

(** * Typing *)

Theorem nf_of_typed_all :
  (forall Gamma u e A, ne_of Gamma u e A -> has_ty [] Gamma u A) /\
  (forall Gamma A u t, nf_of Gamma A u t -> has_ty [] Gamma u A) /\
  (forall Gamma C C', nfty_of Gamma C C' -> wf_ty [] Gamma C) /\
  (forall Gamma T u es s, nfsys_of Gamma T u es s -> True) /\
  (forall Gamma T es S, nftysys_of Gamma T es S -> True).
Proof.
  apply nf_of_all_mut; intros; try exact I; try assumption.
  - now apply T_if.
  - exact (T_unglue _ _ _ _ _ _ _ _ (has_ty_wf_ty _ _ _ _ H) H).
  - exact (T_conv _ _ _ _ _ (proj2 (tm_eq_has_ty _ _ _ _ _ t)) t0).
  - exact (proj1 (tm_eq_has_ty _ _ _ _ _ t)).
  - exact (proj1 (tm_eq_has_ty _ _ _ _ _ t)).
  - exact (T_conv _ _ _ _ _ (proj2 (tm_eq_has_ty _ _ _ _ _ t0)) t1).
  - now apply W_bool.
  - exact (proj2 (ty_eq_wf_ty _ _ _ _ t)).
Qed.

Definition ne_of_typed Gamma u e A := proj1 nf_of_typed_all Gamma u e A.
Definition nf_of_typed Gamma A u t := proj1 (proj2 nf_of_typed_all) Gamma A u t.
Definition nfty_of_wf Gamma C C' := proj1 (proj2 (proj2 nf_of_typed_all)) Gamma C C'.

(** * Examples *)

(** [true] is its own normal form at [bool]. *)
Example nf_of_true : nf_of [] TBool ttrue ttrue.
Proof. apply nf_true, E_refl, T_true, C_nil. Qed.

(** The variable of a context of [bool] is a neutral normal form. *)
Example ne_of_var : ne_of [TBool] (var 0) (var 0) TBool.
Proof. apply no_var, (T_var _ _ _ TBool); [apply wf_ctx_cons_bool, C_nil | apply (in_here _ TBool)]. Qed.

(** The Glue type over [bool] along [i = 0], with the identity for both
    parts of its equivalence, has a normal form: on the one face, [T]
    is [bool] and each open term the variable. *)
Example nfty_of_glue :
  exists C', nfty_of [] (TGlue (ceq (dvar 0) d0) TBool (qeqv (var 0) (var 0)) TBool) C'.
Proof.
  assert (HG : wf_ctx [] [TBool]) by (apply C_cons; [apply C_nil | apply W_bool, C_nil]).
  assert (Hv : has_ty [] [TBool] (var 0) TBool) by (apply T_var; [exact HG | apply (in_here _ TBool)]).
  eexists; apply (nt_glue _ _ _ _ _ _ (faces (ceq (dvar 0) d0))).
  - apply W_glue; cbn; [apply W_bool, C_nil | apply W_bool, C_nil | |];
      apply has_ty_cof_weaken, Hv.
  - intros H; apply decide_complete in H; vm_compute in H; discriminate H.
  - apply decide_sound; vm_compute; reflexivity.
  - apply decide_sound; vm_compute; reflexivity.
  - vm_compute faces; apply nts_cons; [reflexivity | apply nt_bool, C_nil | apply nts_nil].
  - vm_compute faces; apply ns_cons; [reflexivity | apply nf_ne, no_var, Hv | apply ns_nil].
  - vm_compute faces; apply ns_cons; [reflexivity | apply nf_ne, no_var, Hv | apply ns_nil].
  - apply nt_bool, C_nil.
Qed.
