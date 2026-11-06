(** Normal forms of C4's terms, as a relation between a term, judged
    under no cofibration hypotheses, and a normal form of the shape
    readback writes (Evaluation.v), toward the soundness of
    normalization by evaluation. As C3's: a normal form at Π, Σ and path
    types is related to a term through its eliminations; [glue]'s part,
    a Glue code's parts and a stuck composition's tube are systems whose
    entries are normal forms of the instances at the faces; a normal
    Glue type keeps its [T] as a chain at the faces and its equivalence
    as a system at [equiv T B], and a neutral [unglue] keeps readback's
    placeholder [abort]. Normal Glue types, whose chains are not well
    typed, are why this is a relation and not an equation with a normal
    form, and why it is stated for C4 at all (docs/plans/c4-norm.md).
    Each relation is closed under judgmental equality and conversion.

    Added to C3's clauses: normal codes, by the congruences of the code
    formers, and neutrals at the decoding of a code, including a stuck
    composition. C4 has no inversion of type equality before soundness,
    which C3's uniqueness reads, so a clause that reads the parts of a
    Π, Σ, path or Glue type also relates them to the parts of that
    type's reading ([nbety]): two types equal in a context read alike,
    by the completeness of normalization by evaluation (NfOfNbe.v), so
    their parts are related to one normal type and are equal
    (NfOfUnique.v). A Glue type's parts are collected in [nfglue_of].
    Here: the relations and their typing. The inversion of a derivation
    by the head of its normal form is NfOfInv.v, conversion of the
    context NfOfCtx.v. Part (n4b) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's NfOf.v (CartesianCircle), with
    the codes after C4-SNe's Computability.v
    (CartesianUniverses_SNe), whose relation states them as equations
    at the normal type. Clauses reading their type's reading depart
    from both. After Sterling and Angiuli, Normalization for Cubical
    Type Theory, LICS 2021, arXiv 2101.11479v2, Figs. 10 and 11 (p. 21),
    through C3's.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.Inversion,
    CartesianUniverses.Evaluation, CartesianUniverses.Presupposition,
    CartesianUniverses.ContextLaws, CartesianInterval.Faces, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.CartesianUniverses Require Export Inversion.
From Loquat.CartesianUniverses Require Import Evaluation Presupposition ContextLaws.
Import ListNotations.

(** * The relations *)

(** [A] reads, at some fuel, in the environment of [Γ], as the normal
    type [N]. *)
Definition nbety (Gamma : list ty) (A N : ty) : Prop := exists n, normty n Gamma A = Some N.

(** [ne_of Γ u e A]: [e] is a neutral normal form of [u], of type [A];
    [nf_of Γ A u t]: [t] is a normal form of [u] at [A]; [nfty_of Γ C C']:
    [C'] is a normal form of the type [C];
    [nfsys_of Γ T u k θ es s]: [s] is a system over [es], with
    cofibrations written by [k], whose entry at [e] is a normal form of
    [u]'s instance at [θ e]. A [glue]'s part is one with [k] the
    identity and [θ] the faces' unifiers; a stuck composition's tube,
    under the binder of the direction, one with [k] the weakening and
    [θ] the unifiers under that binder; [nftysys_of Γ T es S']: [S'] is a
    chain of Glue types over [bool], one along each face [e] of [es],
    whose [T] is a normal type of [T]'s instance at [e]'s unifier, as
    readback writes a Glue type's [T] (Evaluation.v's [rbsys_ty]);
    [nfglue_of Γ c T f B es T' f' B']: the normal parts of a Glue type
    whose cofibration does not hold, along the faces [es] of [c]. *)
Inductive ne_of : list ty -> tm -> tm -> ty -> Prop :=
| no_var Gamma n A : has_ty [] Gamma (var n) A -> ne_of Gamma (var n) (var n) A
| no_app Gamma u e v t A B NA NB :
    ne_of Gamma u e (TPi A B) -> nfty_of Gamma A NA -> nfty_of (A :: Gamma) B NB ->
    nbety Gamma (TPi A B) (TPi NA NB) -> nf_of Gamma A v t ->
    ne_of Gamma (app u v) (app e t) (ty_subst1 v B)
| no_fst Gamma u e A B NA NB :
    ne_of Gamma u e (TSigma A B) -> nfty_of Gamma A NA -> nfty_of (A :: Gamma) B NB ->
    nbety Gamma (TSigma A B) (TSigma NA NB) -> ne_of Gamma (fst u) (fst e) A
| no_snd Gamma u e A B NA NB :
    ne_of Gamma u e (TSigma A B) -> nfty_of Gamma A NA -> nfty_of (A :: Gamma) B NB ->
    nbety Gamma (TSigma A B) (TSigma NA NB) ->
    ne_of Gamma (snd u) (snd e) (ty_subst1 (fst u) B)
| no_papp Gamma u e A a0 a1 i NA t0 t1 :
    ne_of Gamma u e (TPath A a0 a1) -> nfty_of (dshift_ctx Gamma) A NA ->
    nbety Gamma (TPath A a0 a1) (TPath NA t0 t1) ->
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
(** A composition at a line of decodings of neutral codes. *)
| no_com_el Gamma A e r r' a t b es s bn :
    has_ty [] Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    nfty_of (dshift_ctx Gamma) A (TEl e) ->
    entails [a] (disj es) -> entails [disj es] a ->
    nfsys_of (dshift_ctx Gamma) A t cshift (fun e => dup (face_mgu e)) es s ->
    nf_of Gamma (ty_dsubst1 r A) b bn ->
    ne_of Gamma (com A r r' a t b) (com (TEl e) r r' (disj es) s bn) (ty_dsubst1 r' A)
| no_s1ind Gamma C C' b tb l tl u e :
    has_ty [] Gamma (s1ind C b l u) (ty_subst1 u C) ->
    nfty_of (TS1 :: Gamma) C C' -> ne_of Gamma u e TS1 ->
    nf_of Gamma (ty_subst1 tbase C) b tb ->
    nf_of (dshift_ctx Gamma) (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) l tl ->
    ne_of Gamma (s1ind C b l u) (s1ind C' tb tl e) (ty_subst1 u C)
| no_unglue Gamma c T f B u e a es T' f' B' :
    ne_of Gamma u e (TGlue c T f B) -> nfglue_of Gamma c T f B es T' f' B' ->
    nbety Gamma (TGlue c T f B) (TGlue (disj es) T' f' B') ->
    entails [c] a -> entails [a] c ->
    ne_of Gamma (unglue c f u) (unglue a abort e) B
| no_conv Gamma u u' e A A' :
    ne_of Gamma u e A -> tm_eq [] Gamma u u' A -> ty_eq [] Gamma A A' -> ne_of Gamma u' e A'

with nf_of : list ty -> ty -> tm -> tm -> Prop :=
| nf_ne Gamma u e : ne_of Gamma u e TBool -> nf_of Gamma TBool u e
| nf_true Gamma u : tm_eq [] Gamma u ttrue TBool -> nf_of Gamma TBool u ttrue
| nf_false Gamma u : tm_eq [] Gamma u tfalse TBool -> nf_of Gamma TBool u tfalse
| nf_lam Gamma A B u t NA NB :
    has_ty [] Gamma u (TPi A B) -> nfty_of Gamma A NA -> nfty_of (A :: Gamma) B NB ->
    nbety Gamma (TPi A B) (TPi NA NB) ->
    nf_of (A :: Gamma) B (app (tm_ren S u) (var 0)) t ->
    nf_of Gamma (TPi A B) u (lam t)
| nf_pair Gamma A B u t1 t2 NA NB :
    has_ty [] Gamma u (TSigma A B) -> nfty_of Gamma A NA -> nfty_of (A :: Gamma) B NB ->
    nbety Gamma (TSigma A B) (TSigma NA NB) -> nf_of Gamma A (fst u) t1 ->
    nf_of Gamma (ty_subst1 (fst u) B) (snd u) t2 -> nf_of Gamma (TSigma A B) u (pair t1 t2)
| nf_plam Gamma A a0 a1 u t NA t0 t1 :
    has_ty [] Gamma u (TPath A a0 a1) -> nfty_of (dshift_ctx Gamma) A NA ->
    nbety Gamma (TPath A a0 a1) (TPath NA t0 t1) ->
    nf_of (dshift_ctx Gamma) A (papp (tm_dshift u) (dvar 0)) t ->
    nf_of Gamma (TPath A a0 a1) u (plam t)
| nf_glue Gamma c T f B u es s b T' f' B' :
    has_ty [] Gamma u (TGlue c T f B) -> nfglue_of Gamma c T f B es T' f' B' ->
    nbety Gamma (TGlue c T f B) (TGlue (disj es) T' f' B') ->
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
(** At a universe: neutrals and normal codes. *)
| nf_ne_u Gamma l u e : ne_of Gamma u e (TU l) -> nf_of Gamma (TU l) u e
| nf_cU Gamma u l j : tm_eq [] Gamma u (cU l j) (TU l) -> nf_of Gamma (TU l) u (cU l j)
| nf_cbool Gamma u l : tm_eq [] Gamma u (cbool l) (TU l) -> nf_of Gamma (TU l) u (cbool l)
| nf_cs1 Gamma u l : tm_eq [] Gamma u (cs1 l) (TU l) -> nf_of Gamma (TU l) u (cs1 l)
| nf_cpi Gamma l u a b a' b' :
    tm_eq [] Gamma u (cpi a b) (TU l) -> nf_of Gamma (TU l) a a' ->
    nf_of (TEl a :: Gamma) (TU l) b b' -> nf_of Gamma (TU l) u (cpi a' b')
| nf_csigma Gamma l u a b a' b' :
    tm_eq [] Gamma u (csigma a b) (TU l) -> nf_of Gamma (TU l) a a' ->
    nf_of (TEl a :: Gamma) (TU l) b b' -> nf_of Gamma (TU l) u (csigma a' b')
| nf_cpath Gamma l u a a0 a1 a' t0 t1 :
    tm_eq [] Gamma u (cpath a a0 a1) (TU l) -> nf_of (dshift_ctx Gamma) (TU l) a a' ->
    nf_of Gamma (TEl (tm_dsubst1 d0 a)) a0 t0 -> nf_of Gamma (TEl (tm_dsubst1 d1 a)) a1 t1 ->
    nf_of Gamma (TU l) u (cpath a' t0 t1)
| nf_cglue Gamma l u c t f b es t' f' b' :
    tm_eq [] Gamma u (cglue c t f b) (TU l) -> ~ entails [] c ->
    entails [c] (disj es) -> entails [disj es] c ->
    nfsys_of Gamma (TU l) t (fun c => c) face_mgu es t' ->
    nfsys_of Gamma (equiv (TEl t) (TEl b)) f (fun c => c) face_mgu es f' ->
    nf_of Gamma (TU l) b b' -> nf_of Gamma (TU l) u (cglue (disj es) t' f' b')
| nf_clift Gamma l u a a' :
    tm_eq [] Gamma u (clift a) (TU (S l)) -> nf_of Gamma (TU l) a a' ->
    nf_of Gamma (TU (S l)) u (clift a')
(** At the decoding of a code: neutrals. *)
| nf_ne_el Gamma c u e : ne_of Gamma u e (TEl c) -> nf_of Gamma (TEl c) u e
| nf_conv Gamma A A' u u' t :
    nf_of Gamma A u t -> tm_eq [] Gamma u u' A -> ty_eq [] Gamma A A' -> nf_of Gamma A' u' t

with nfty_of : list ty -> ty -> ty -> Prop :=
| nt_bool Gamma : wf_ctx [] Gamma -> nfty_of Gamma TBool TBool
| nt_s1 Gamma : wf_ctx [] Gamma -> nfty_of Gamma TS1 TS1
| nt_U Gamma l : wf_ctx [] Gamma -> nfty_of Gamma (TU l) (TU l)
| nt_el Gamma l c e : ne_of Gamma c e (TU l) -> nfty_of Gamma (TEl c) (TEl e)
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
    nfglue_of Gamma c T f B es T' f' B' ->
    nfty_of Gamma (TGlue c T f B) (TGlue (disj es) T' f' B')
| nt_conv Gamma C C2 C' : nfty_of Gamma C C' -> ty_eq [] Gamma C C2 -> nfty_of Gamma C2 C'

with nfglue_of :
    list ty -> cof -> ty -> tm -> ty -> list eqn -> ty -> tm -> ty -> Prop :=
| ng_parts Gamma c T f B es T' f' B' :
    wf_ty [] Gamma (TGlue c T f B) -> ~ entails [] c ->
    entails [c] (disj es) -> entails [disj es] c ->
    nftysys_of Gamma T es T' -> nfsys_of Gamma (equiv T B) f (fun c => c) face_mgu es f' ->
    nfty_of Gamma B B' -> nfglue_of Gamma c T f B es T' f' B'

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
  with nfglue_of_mut := Induction for nfglue_of Sort Prop
  with nfsys_of_mut := Induction for nfsys_of Sort Prop
  with nftysys_of_mut := Induction for nftysys_of Sort Prop.
Combined Scheme nf_of_all_mut from ne_of_mut, nf_of_mut, nfty_of_mut, nfglue_of_mut,
  nfsys_of_mut, nftysys_of_mut.

(** * Typing *)

Theorem nf_of_typed_all :
  (forall Gamma u e A, ne_of Gamma u e A -> has_ty [] Gamma u A) /\
  (forall Gamma A u t, nf_of Gamma A u t -> has_ty [] Gamma u A) /\
  (forall Gamma C C', nfty_of Gamma C C' -> wf_ty [] Gamma C) /\
  (forall Gamma c T f B es T' f' B', nfglue_of Gamma c T f B es T' f' B' ->
     wf_ty [] Gamma (TGlue c T f B)) /\
  (forall Gamma T u k th es s, nfsys_of Gamma T u k th es s -> True) /\
  (forall Gamma T es S', nftysys_of Gamma T es S' -> True).
Proof.
  apply nf_of_all_mut; intros; try exact I; try assumption.
  all: try match goal with
       | E : tm_eq [] _ ?u _ _ |- has_ty [] _ ?u _ => exact (proj1 (tm_eq_has_ty _ _ _ _ _ E))
       | E : tm_eq [] _ _ ?u ?A, HA : ty_eq [] _ ?A ?A' |- has_ty [] _ ?u ?A' =>
           exact (T_conv _ _ _ _ _ (proj2 (tm_eq_has_ty _ _ _ _ _ E)) HA)
       | E : ty_eq [] _ _ ?C |- wf_ty [] _ ?C => exact (proj2 (ty_eq_wf_ty _ _ _ _ E))
       end.
  all: try solve [constructor; assumption].
  - now apply T_app with A.
  - now apply T_fst with B.
  - now apply T_snd with A.
  - now apply T_papp with a0 a1.
  - pose proof (has_ty_wf_ty _ _ _ _ H) as HW.
    destruct (wf_glue_inv _ _ _ _ _ _ HW) as (_ & _ & Hf).
    now apply T_unglue with T.
  - now apply W_El with l.
Qed.

Definition ne_of_typed Gamma u e A := proj1 nf_of_typed_all Gamma u e A.
Definition nf_of_typed Gamma A u t := proj1 (proj2 nf_of_typed_all) Gamma A u t.
Definition nfty_of_wf Gamma C C' := proj1 (proj2 (proj2 nf_of_typed_all)) Gamma C C'.

(** * Examples *)

(** [true] is its own normal form at [bool]. *)
Example nf_of_true : nf_of [] TBool ttrue ttrue.
Proof. apply nf_true, Typing.E_refl, T_true, C_nil. Qed.

(** The variable of a context of [bool] is a neutral normal form. *)
Example ne_of_var : ne_of [TBool] (var 0) (var 0) TBool.
Proof. apply no_var, (T_var _ _ _ TBool); [apply wf_ctx_cons_bool, C_nil | apply (in_here _ TBool)]. Qed.

(** A code of [bool] is its own normal form at its universe, and the
    universe's type its own normal type. *)
Example nf_of_cbool : nf_of [] (TU 0) (cbool 0) (cbool 0).
Proof. apply nf_cbool, Typing.E_refl, T_cbool, C_nil. Qed.

Example nfty_of_U : nfty_of [] (TU 0) (TU 0).
Proof. apply nt_U, C_nil. Qed.
