(** Normal forms of C3's terms, as a relation between a term, judged
    under no cofibration hypotheses, and a normal form of the shape
    readback writes (Evaluation.v), toward the soundness of
    normalization by evaluation. A normal form at Π, Σ and path types
    is related to a term through its eliminations, as readback reads
    them: a [lam] through the application to the bound variable, a
    [pair] through the projections, a [plam] through the application
    to the bound dimension. At a Glue type whose cofibration does not
    hold, [glue]'s part is a system whose entry at each face is a
    normal form of the term's instance at the face's unifier, and its
    base a normal form of the term's [unglue]; readback reads the part
    so, at the faces' stages ([rbsys]). A neutral [unglue] keeps
    readback's placeholder [abort] for its equivalence. A normal Glue
    type keeps its [T] as a chain of normal types at the faces of its
    cofibration and its equivalence as a system of normal forms at
    [equiv T B], as readback writes them since part (l2) of
    docs/plans/c3-plainness.md (part (l3)). At the circle, [base], [loop] at a dimension variable and neutrals are
    normal forms, and so is a stuck composition, its tube a system of
    normal forms at the faces under the binder of the direction, as a
    stuck composition at [bool] is a neutral one; a neutral [s1ind]
    has a normal type for its motive, as [if] has, and its branch at [loop] is read under the binder of its
    dimension. Each relation is closed under judgmental equality and
    conversion. Here: the relations and their typing. The inversion
    of a derivation by the head of its normal form is NfOfInv.v,
    conversion of the context NfOfCtx.v. Part (d6a) of C3's Dec
    (docs/plans/c3-dec.md).

    Source: Written here, following C2's NfOf.v (CartesianGlue), with
    the circle's normal forms as C3's NormalForms.v and Evaluation.v
    write them, after Sterling and Angiuli, Normalization for Cubical
    Type Theory, LICS 2021, arXiv 2101.11479v2, Figs. 10 and 11
    (p. 21), whose [fhcom] is the stuck composition here.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.Inversion, CartesianInterval.Faces,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.CartesianCircle Require Export Inversion.
Import ListNotations.

(** * The relations *)

(** [ne_of Γ u e A]: [e] is a neutral normal form of [u], of type [A];
    [nf_of Γ A u t]: [t] is a normal form of [u] at [A]; [nfty_of Γ C C']:
    [C'] is a normal form of the type [C];
    [nfsys_of Γ T u k θ es s]: [s] is a system over [es], with
    cofibrations written by [k], whose entry at [e] is a normal form of
    [u]'s instance at [θ e]. A [glue]'s part is one with [k] the
    identity and [θ] the faces' unifiers; a stuck composition's tube,
    under the binder of the direction, one with [k] the weakening and
    [θ] the unifiers under that binder, as is a stuck composition's
    in the circle; [nftysys_of Γ T es S']: [S'] is a chain of Glue
    types over [bool], one along each face [e] of [es], whose [T] is a
    normal type of [T]'s instance at [e]'s unifier, as readback writes
    a Glue type's [T] (Evaluation.v's [rbsys_ty]). A normal Glue type
    keeps its [T] so, and its equivalence as a system at
    [equiv T B]. *)
Inductive ne_of : list ty -> tm -> tm -> ty -> Prop :=
| no_var Gamma n A : has_ty [] Gamma (var n) A -> ne_of Gamma (var n) (var n) A
| no_app Gamma u e v t A B :
    ne_of Gamma u e (TPi A B) -> nf_of Gamma A v t ->
    ne_of Gamma (app u v) (app e t) (ty_subst1 v B)
| no_fst Gamma u e A B : ne_of Gamma u e (TSigma A B) -> ne_of Gamma (fst u) (fst e) A
| no_snd Gamma u e A B :
    ne_of Gamma u e (TSigma A B) -> ne_of Gamma (snd u) (snd e) (ty_subst1 (fst u) B)
| no_papp Gamma u e A a0 a1 i :
    ne_of Gamma u e (TPath A a0 a1) ->
    ne_of Gamma (papp u (dvar i)) (papp e (dvar i)) (ty_dsubst1 (dvar i) A)
| no_if Gamma C C' u e v1 t1 v2 t2 :
    nfty_of (TBool :: Gamma) C C' -> ne_of Gamma u e TBool ->
    nf_of Gamma (ty_subst1 ttrue C) v1 t1 -> nf_of Gamma (ty_subst1 tfalse C) v2 t2 ->
    ne_of Gamma (tif C u v1 v2) (tif C' e t1 t2) (ty_subst1 u C)
| no_com Gamma r r' a t b es s bn :
    has_ty [] Gamma (com TBool r r' a t b) TBool ->
    entails [a] (disj es) -> entails [disj es] a ->
    nfsys_of (dshift_ctx Gamma) TBool t cshift (fun e => dup (face_mgu e)) es s ->
    nf_of Gamma TBool b bn ->
    ne_of Gamma (com TBool r r' a t b) (com TBool r r' (disj es) s bn) TBool
| no_s1ind Gamma C C' b tb l tl u e :
    has_ty [] Gamma (s1ind C b l u) (ty_subst1 u C) ->
    nfty_of (TS1 :: Gamma) C C' -> ne_of Gamma u e TS1 ->
    nf_of Gamma (ty_subst1 tbase C) b tb ->
    nf_of (dshift_ctx Gamma) (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) l tl ->
    ne_of Gamma (s1ind C b l u) (s1ind C' tb tl e) (ty_subst1 u C)
| no_unglue Gamma c T f B u e a :
    ne_of Gamma u e (TGlue c T f B) -> ~ entails [] c ->
    entails [c] a -> entails [a] c ->
    ne_of Gamma (unglue c f u) (unglue a abort e) B
| no_conv Gamma u u' e A A' :
    ne_of Gamma u e A -> tm_eq [] Gamma u u' A -> ty_eq [] Gamma A A' -> ne_of Gamma u' e A'

with nf_of : list ty -> ty -> tm -> tm -> Prop :=
| nf_ne Gamma u e : ne_of Gamma u e TBool -> nf_of Gamma TBool u e
| nf_true Gamma u : tm_eq [] Gamma u ttrue TBool -> nf_of Gamma TBool u ttrue
| nf_false Gamma u : tm_eq [] Gamma u tfalse TBool -> nf_of Gamma TBool u tfalse
| nf_lam Gamma A B u t :
    has_ty [] Gamma u (TPi A B) -> nf_of (A :: Gamma) B (app (tm_ren S u) (var 0)) t ->
    nf_of Gamma (TPi A B) u (lam t)
| nf_pair Gamma A B u t1 t2 :
    has_ty [] Gamma u (TSigma A B) -> nf_of Gamma A (fst u) t1 ->
    nf_of Gamma (ty_subst1 (fst u) B) (snd u) t2 -> nf_of Gamma (TSigma A B) u (pair t1 t2)
| nf_plam Gamma A a0 a1 u t :
    has_ty [] Gamma u (TPath A a0 a1) ->
    nf_of (dshift_ctx Gamma) A (papp (tm_dshift u) (dvar 0)) t ->
    nf_of Gamma (TPath A a0 a1) u (plam t)
| nf_glue Gamma c T f B u es s b :
    has_ty [] Gamma u (TGlue c T f B) -> ~ entails [] c ->
    entails [c] (disj es) -> entails [disj es] c ->
    nfsys_of Gamma T u (fun c => c) face_mgu es s -> nf_of Gamma B (unglue c f u) b ->
    nf_of Gamma (TGlue c T f B) u (glue (disj es) s b)
| nf_ne_s1 Gamma u e : ne_of Gamma u e TS1 -> nf_of Gamma TS1 u e
| nf_base Gamma u : tm_eq [] Gamma u tbase TS1 -> nf_of Gamma TS1 u tbase
| nf_loop Gamma u i : tm_eq [] Gamma u (tloop (dvar i)) TS1 -> nf_of Gamma TS1 u (tloop (dvar i))
| nf_fhcom Gamma r r' a t b es s bn :
    has_ty [] Gamma (com TS1 r r' a t b) TS1 ->
    entails [a] (disj es) -> entails [disj es] a ->
    nfsys_of (dshift_ctx Gamma) TS1 t cshift (fun e => dup (face_mgu e)) es s ->
    nf_of Gamma TS1 b bn ->
    nf_of Gamma TS1 (com TS1 r r' a t b) (com TS1 r r' (disj es) s bn)
| nf_conv Gamma A A' u u' t :
    nf_of Gamma A u t -> tm_eq [] Gamma u u' A -> ty_eq [] Gamma A A' -> nf_of Gamma A' u' t

with nfty_of : list ty -> ty -> ty -> Prop :=
| nt_bool Gamma : wf_ctx [] Gamma -> nfty_of Gamma TBool TBool
| nt_s1 Gamma : wf_ctx [] Gamma -> nfty_of Gamma TS1 TS1
| nt_pi Gamma A A' B B' :
    nfty_of Gamma A A' -> nfty_of (A :: Gamma) B B' -> nfty_of Gamma (TPi A B) (TPi A' B')
| nt_sigma Gamma A A' B B' :
    nfty_of Gamma A A' -> nfty_of (A :: Gamma) B B' ->
    nfty_of Gamma (TSigma A B) (TSigma A' B')
| nt_path Gamma A A' a0 t0 a1 t1 :
    nfty_of (dshift_ctx Gamma) A A' ->
    nf_of Gamma (ty_dsubst1 d0 A) a0 t0 -> nf_of Gamma (ty_dsubst1 d1 A) a1 t1 ->
    nfty_of Gamma (TPath A a0 a1) (TPath A' t0 t1)
| nt_glue Gamma c T f B es T' f' B' :
    wf_ty [] Gamma (TGlue c T f B) -> ~ entails [] c ->
    entails [c] (disj es) -> entails [disj es] c ->
    nftysys_of Gamma T es T' -> nfsys_of Gamma (equiv T B) f (fun c => c) face_mgu es f' ->
    nfty_of Gamma B B' -> nfty_of Gamma (TGlue c T f B) (TGlue (disj es) T' f' B')
| nt_conv Gamma C C2 C' : nfty_of Gamma C C' -> ty_eq [] Gamma C C2 -> nfty_of Gamma C2 C'

with nfsys_of :
    list ty -> ty -> tm -> (cof -> cof) -> (eqn -> nat -> dim) -> list eqn -> tm -> Prop :=
| ns_nil Gamma T u k th : nfsys_of Gamma T u k th [] abort
| ns_cons Gamma T u k th e es n s :
    proper e = true ->
    nf_of (dctx (th e) Gamma) (ty_dsubst (th e) T) (tm_dsubst (th e) u) n ->
    nfsys_of Gamma T u k th es s ->
    nfsys_of Gamma T u k th (e :: es) (tsplit (k (eqc e)) n (k (disj es)) s)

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
Combined Scheme nf_of_all_mut from ne_of_mut, nf_of_mut, nfty_of_mut, nfsys_of_mut, nftysys_of_mut.

(** * Typing *)

Theorem nf_of_typed_all :
  (forall Gamma u e A, ne_of Gamma u e A -> has_ty [] Gamma u A) /\
  (forall Gamma A u t, nf_of Gamma A u t -> has_ty [] Gamma u A) /\
  (forall Gamma C C', nfty_of Gamma C C' -> wf_ty [] Gamma C) /\
  (forall Gamma T u k th es s, nfsys_of Gamma T u k th es s -> True) /\
  (forall Gamma T es S', nftysys_of Gamma T es S' -> True).
Proof.
  apply nf_of_all_mut; intros; try exact I; try assumption.
  - now apply T_app with A.
  - now apply T_fst with B.
  - now apply T_snd with A.
  - now apply T_papp with a0 a1.
  - now apply T_if.
  - pose proof (has_ty_wf_ty _ _ _ _ H) as HW.
    destruct (wf_glue_inv _ _ _ _ _ _ HW) as (_ & _ & Hf).
    now apply T_unglue with T.
  - exact (T_conv _ _ _ _ _ (proj2 (tm_eq_has_ty _ _ _ _ _ t)) t0).
  - exact (proj1 (tm_eq_has_ty _ _ _ _ _ t)).
  - exact (proj1 (tm_eq_has_ty _ _ _ _ _ t)).
  - exact (proj1 (tm_eq_has_ty _ _ _ _ _ t)).
  - exact (proj1 (tm_eq_has_ty _ _ _ _ _ t)).
  - exact (T_conv _ _ _ _ _ (proj2 (tm_eq_has_ty _ _ _ _ _ t0)) t1).
  - now apply W_bool.
  - now apply W_s1.
  - now apply W_pi.
  - now apply W_sigma.
  - now apply W_path.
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

(** [base] is its own normal form at the circle, and [loop] at a
    dimension variable is its own. *)
Example nf_of_base : nf_of [] TS1 tbase tbase.
Proof. apply nf_base, E_refl, T_base, C_nil. Qed.

Example nf_of_loop : nf_of [] TS1 (tloop (dvar 0)) (tloop (dvar 0)).
Proof. apply nf_loop, E_refl, T_loop, C_nil. Qed.
