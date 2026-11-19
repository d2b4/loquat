(** Normal forms of C5's terms, as a relation between a term, judged
    under no cofibration hypotheses, and a normal form of the shape
    readback writes (Evaluation.v), toward the soundness of
    normalization by evaluation: C4's relations, with C5's systems over
    clauses and the clauses of C5's new types. Part (n5a) of C5's Norm
    (docs/plans/c5-norm.md).

    A system is read over a list of clauses (C1a-Conj's faces), an
    entry the normal form of the instance at the clause's unifier
    ([face_mgu]), and [abort] at an absurd clause ([ns_absurd]), as
    [rsys] (DomainCom.v) writes it; a stuck composition's tube is read
    over the clauses of its shifted cofibration, [face_mgu] acting under
    the direction's binder, so no weakening of cofibrations or lift of
    unifiers is a parameter, as C4's are. New clauses: [natrec],
    [emptyrec], [sumrec] and [idJ] on a neutral, with their motives and
    branches; a stuck composition at [nat], the empty type, a sum and an
    identity type; [zero], [succ], [star], the injections and a pair of
    an identity type, the latter two relating their type's parts to the
    parts of its reading ([nbety]) as C4's clauses at Σ do, the pair
    also its type's endpoints to normal forms, since its path's type
    names them, with its path constant under its cofibration, the
    premise of its typing rule, which no inversion of a typing reads
    before soundness; the codes of
    the new types; and the normal types of the new types. The
    composition at the new types is related only where it is stuck, so
    no side condition of NormalForms.v's [ne_com_nat] is stated: the
    relation needs none to be unique.

    Source: Written here, following C4's NfOf.v (CartesianUniverses),
    whose header gives the sources, with the clauses of C5's new types
    after C5's readback (Evaluation.v).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Export Inversion.
From Loquat.CartesianTarget Require Import Evaluation Presupposition.
Import ListNotations.

(** * The relations *)

(** [A] reads, at some fuel, in the environment of [Γ], as the normal
    type [N]. *)
Definition nbety (Gamma : list ty) (A N : ty) : Prop := exists n, normty n Gamma A = Some N.

(** [ne_of Γ u e A]: [e] is a neutral normal form of [u], of type [A];
    [nf_of Γ A u t]: [t] is a normal form of [u] at [A]; [nfty_of Γ C C']:
    [C'] is a normal form of the type [C];
    [nfsys_of Γ T u Cs s]: [s] is a system over the clauses [Cs] whose
    entry at a consistent clause [C] is a normal form of [u]'s instance
    at [face_mgu C], and [abort] at an absurd one. A [glue]'s part is
    one over the faces of its cofibration; a stuck composition's tube,
    under the binder of the direction, one over the clauses of its
    shifted cofibration; [nftysys_of Γ T Cs S']: [S'] is a chain of Glue
    types over [bool], one along each clause [C] of [Cs], whose [T] is a
    normal type of [T]'s instance at [C]'s unifier, as readback writes
    a Glue type's [T] (Evaluation.v's [rbsys_ty]);
    [nfglue_of Γ c T f B Cs T' f' B']: the normal parts of a Glue type
    whose cofibration does not hold, along the clauses [Cs] of [c]. *)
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
| no_com Gamma r r' a t b c s bn :
    has_ty [] Gamma (com TBool r r' a t b) TBool ->
    entails [a] c -> entails [c] a ->
    nfsys_of (dshift_ctx Gamma) TBool t (CartesianInterval_Conj.Normal.nf (cshift c)) s ->
    nf_of Gamma TBool b bn ->
    ne_of Gamma (com TBool r r' a t b) (com TBool r r' c s bn) TBool
(** A composition at a line of decodings of neutral codes. *)
| no_com_el Gamma A e r r' a t b c s bn :
    has_ty [] Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    nfty_of (dshift_ctx Gamma) A (TEl e) ->
    entails [a] c -> entails [c] a ->
    nfsys_of (dshift_ctx Gamma) A t (CartesianInterval_Conj.Normal.nf (cshift c)) s ->
    nf_of Gamma (ty_dsubst1 r A) b bn ->
    ne_of Gamma (com A r r' a t b) (com (TEl e) r r' c s bn) (ty_dsubst1 r' A)
| no_s1ind Gamma C C' b tb l tl u e :
    has_ty [] Gamma (s1ind C b l u) (ty_subst1 u C) ->
    nfty_of (TS1 :: Gamma) C C' -> ne_of Gamma u e TS1 ->
    nf_of Gamma (ty_subst1 tbase C) b tb ->
    nf_of (dshift_ctx Gamma) (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) l tl ->
    ne_of Gamma (s1ind C b l u) (s1ind C' tb tl e) (ty_subst1 u C)
| no_unglue Gamma c T f B u e a Cs T' f' B' :
    ne_of Gamma u e (TGlue c T f B) -> nfglue_of Gamma c T f B Cs T' f' B' ->
    nbety Gamma (TGlue c T f B) (TGlue (dnf Cs) T' f' B') ->
    entails [c] a -> entails [a] c ->
    ne_of Gamma (unglue c f u) (unglue a abort e) B
(** The eliminators of the new types on a neutral. *)
| no_natrec Gamma C C' z tz s ts u e :
    nfty_of (TNat :: Gamma) C C' -> ne_of Gamma u e TNat ->
    nf_of Gamma (ty_subst1 tzero C) z tz -> nf_of (C :: TNat :: Gamma) (natrec_step_ty C) s ts ->
    ne_of Gamma (natrec C z s u) (natrec C' tz ts e) (ty_subst1 u C)
| no_emptyrec Gamma C C' u e :
    nfty_of (TEmpty :: Gamma) C C' -> ne_of Gamma u e TEmpty ->
    ne_of Gamma (emptyrec C u) (emptyrec C' e) (ty_subst1 u C)
| no_sumrec Gamma A B C C' l tl r tr u e NA NB :
    ne_of Gamma u e (TSum A B) -> nfty_of Gamma A NA -> nfty_of Gamma B NB ->
    nbety Gamma (TSum A B) (TSum NA NB) -> nfty_of (TSum A B :: Gamma) C C' ->
    nf_of (A :: Gamma) (sumrec_inl_ty C) l tl -> nf_of (B :: Gamma) (sumrec_inr_ty C) r tr ->
    ne_of Gamma (sumrec C l r u) (sumrec C' tl tr e) (ty_subst1 u C)
| no_idJ Gamma A a0 a1 C C' c tc p e NA t0 t1 :
    has_ty [] Gamma (idJ A C c p) (ty_subst1 (pair a0 p) C) ->
    ne_of Gamma p e (TId A a0 a1) -> nfty_of Gamma A NA ->
    nbety Gamma (TId A a0 a1) (TId NA t0 t1) ->
    nf_of Gamma A a0 t0 -> nf_of Gamma A a1 t1 ->
    nfty_of (singleton A a1 :: Gamma) C C' ->
    nf_of Gamma (ty_subst1 (pair a1 (trefl a1)) C) c tc ->
    ne_of Gamma (idJ A C c p) (idJ NA C' tc e) (ty_subst1 (pair a0 p) C)
(** Compositions stuck at the new types. *)
| no_com_nat Gamma r r' a t b c s bn :
    has_ty [] Gamma (com TNat r r' a t b) TNat ->
    entails [a] c -> entails [c] a ->
    nfsys_of (dshift_ctx Gamma) TNat t (CartesianInterval_Conj.Normal.nf (cshift c)) s ->
    nf_of Gamma TNat b bn ->
    ne_of Gamma (com TNat r r' a t b) (com TNat r r' c s bn) TNat
| no_com_empty Gamma r r' a t b c s bn :
    has_ty [] Gamma (com TEmpty r r' a t b) TEmpty ->
    entails [a] c -> entails [c] a ->
    nfsys_of (dshift_ctx Gamma) TEmpty t (CartesianInterval_Conj.Normal.nf (cshift c)) s ->
    nf_of Gamma TEmpty b bn ->
    ne_of Gamma (com TEmpty r r' a t b) (com TEmpty r r' c s bn) TEmpty
| no_com_sum Gamma A B NA NB r r' a t b c s bn :
    has_ty [] Gamma (com (TSum A B) r r' a t b) (ty_dsubst1 r' (TSum A B)) ->
    nfty_of (dshift_ctx Gamma) A NA -> nfty_of (dshift_ctx Gamma) B NB ->
    entails [a] c -> entails [c] a ->
    nfsys_of (dshift_ctx Gamma) (TSum A B) t (CartesianInterval_Conj.Normal.nf (cshift c)) s ->
    nf_of Gamma (ty_dsubst1 r (TSum A B)) b bn ->
    ne_of Gamma (com (TSum A B) r r' a t b) (com (TSum NA NB) r r' c s bn)
      (ty_dsubst1 r' (TSum A B))
| no_com_id Gamma A a0 a1 NA t0 t1 r r' a t b c s bn :
    has_ty [] Gamma (com (TId A a0 a1) r r' a t b) (ty_dsubst1 r' (TId A a0 a1)) ->
    nfty_of (dshift_ctx Gamma) A NA ->
    nf_of (dshift_ctx Gamma) A a0 t0 -> nf_of (dshift_ctx Gamma) A a1 t1 ->
    entails [a] c -> entails [c] a ->
    nfsys_of (dshift_ctx Gamma) (TId A a0 a1) t (CartesianInterval_Conj.Normal.nf (cshift c)) s ->
    nf_of Gamma (ty_dsubst1 r (TId A a0 a1)) b bn ->
    ne_of Gamma (com (TId A a0 a1) r r' a t b) (com (TId NA t0 t1) r r' c s bn)
      (ty_dsubst1 r' (TId A a0 a1))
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
| nf_glue Gamma c T f B u Cs s b T' f' B' :
    has_ty [] Gamma u (TGlue c T f B) -> nfglue_of Gamma c T f B Cs T' f' B' ->
    nbety Gamma (TGlue c T f B) (TGlue (dnf Cs) T' f' B') ->
    nfsys_of Gamma T u Cs s -> nf_of Gamma B (unglue c f u) b ->
    nf_of Gamma (TGlue c T f B) u (glue (dnf Cs) s b)
| nf_ne_s1 Gamma u e : ne_of Gamma u e TS1 -> nf_of Gamma TS1 u e
| nf_base Gamma u : tm_eq [] Gamma u tbase TS1 -> nf_of Gamma TS1 u tbase
| nf_loop Gamma u i : tm_eq [] Gamma u (tloop (dvar i)) TS1 -> nf_of Gamma TS1 u (tloop (dvar i))
| nf_fhcom Gamma r r' a t b c s bn :
    has_ty [] Gamma (com TS1 r r' a t b) TS1 ->
    entails [a] c -> entails [c] a ->
    nfsys_of (dshift_ctx Gamma) TS1 t (CartesianInterval_Conj.Normal.nf (cshift c)) s ->
    nf_of Gamma TS1 b bn ->
    nf_of Gamma TS1 (com TS1 r r' a t b) (com TS1 r r' c s bn)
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
| nf_cglue Gamma l u c t f b Cs t' f' b' :
    tm_eq [] Gamma u (cglue c t f b) (TU l) -> ~ entails [] c ->
    entails [c] (dnf Cs) -> entails [dnf Cs] c ->
    nfsys_of Gamma (TU l) t Cs t' ->
    nfsys_of Gamma (equiv (TEl t) (TEl b)) f Cs f' ->
    nf_of Gamma (TU l) b b' -> nf_of Gamma (TU l) u (cglue (dnf Cs) t' f' b')
| nf_clift Gamma l u a a' :
    tm_eq [] Gamma u (clift a) (TU (S l)) -> nf_of Gamma (TU l) a a' ->
    nf_of Gamma (TU (S l)) u (clift a')
| nf_cnat Gamma u l : tm_eq [] Gamma u (cnat l) (TU l) -> nf_of Gamma (TU l) u (cnat l)
| nf_cempty Gamma u l : tm_eq [] Gamma u (cempty l) (TU l) -> nf_of Gamma (TU l) u (cempty l)
| nf_cunit Gamma u l : tm_eq [] Gamma u (cunit l) (TU l) -> nf_of Gamma (TU l) u (cunit l)
| nf_csum Gamma l u a b a' b' :
    tm_eq [] Gamma u (csum a b) (TU l) -> nf_of Gamma (TU l) a a' ->
    nf_of Gamma (TU l) b b' -> nf_of Gamma (TU l) u (csum a' b')
| nf_cid Gamma l u a a0 a1 a' t0 t1 :
    tm_eq [] Gamma u (cid a a0 a1) (TU l) -> nf_of Gamma (TU l) a a' ->
    nf_of Gamma (TEl a) a0 t0 -> nf_of Gamma (TEl a) a1 t1 ->
    nf_of Gamma (TU l) u (cid a' t0 t1)
(** At the decoding of a code: neutrals. *)
| nf_ne_el Gamma c u e : ne_of Gamma u e (TEl c) -> nf_of Gamma (TEl c) u e
(** At the new types. *)
| nf_zero Gamma u : tm_eq [] Gamma u tzero TNat -> nf_of Gamma TNat u tzero
| nf_succ Gamma u v t :
    tm_eq [] Gamma u (tsucc v) TNat -> nf_of Gamma TNat v t -> nf_of Gamma TNat u (tsucc t)
| nf_ne_nat Gamma u e : ne_of Gamma u e TNat -> nf_of Gamma TNat u e
| nf_ne_empty Gamma u e : ne_of Gamma u e TEmpty -> nf_of Gamma TEmpty u e
| nf_star Gamma u : has_ty [] Gamma u TUnit -> nf_of Gamma TUnit u tstar
| nf_inl Gamma A B u v t NA NB :
    tm_eq [] Gamma u (tinl v) (TSum A B) -> nfty_of Gamma A NA -> nfty_of Gamma B NB ->
    nbety Gamma (TSum A B) (TSum NA NB) -> nf_of Gamma A v t ->
    nf_of Gamma (TSum A B) u (tinl t)
| nf_inr Gamma A B u v t NA NB :
    tm_eq [] Gamma u (tinr v) (TSum A B) -> nfty_of Gamma A NA -> nfty_of Gamma B NB ->
    nbety Gamma (TSum A B) (TSum NA NB) -> nf_of Gamma B v t ->
    nf_of Gamma (TSum A B) u (tinr t)
| nf_ne_sum Gamma A B u e : ne_of Gamma u e (TSum A B) -> nf_of Gamma (TSum A B) u e
| nf_idpair Gamma A a0 a1 u c p t NA t0 t1 :
    tm_eq [] Gamma u (idpair c p) (TId A a0 a1) ->
    tm_eq [c] Gamma p (plam (tm_dshift a0)) (TPath (ty_dshift A) a0 a1) ->
    nfty_of Gamma A NA -> nbety Gamma (TId A a0 a1) (TId NA t0 t1) ->
    nf_of Gamma A a0 t0 -> nf_of Gamma A a1 t1 ->
    nf_of Gamma (TPath (ty_dshift A) a0 a1) p t ->
    nf_of Gamma (TId A a0 a1) u (idpair c t)
| nf_ne_id Gamma A a0 a1 u e : ne_of Gamma u e (TId A a0 a1) -> nf_of Gamma (TId A a0 a1) u e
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
| nt_glue Gamma c T f B Cs T' f' B' :
    nfglue_of Gamma c T f B Cs T' f' B' ->
    nfty_of Gamma (TGlue c T f B) (TGlue (dnf Cs) T' f' B')
| nt_nat Gamma : wf_ctx [] Gamma -> nfty_of Gamma TNat TNat
| nt_empty Gamma : wf_ctx [] Gamma -> nfty_of Gamma TEmpty TEmpty
| nt_unit Gamma : wf_ctx [] Gamma -> nfty_of Gamma TUnit TUnit
| nt_sum Gamma A A' B B' :
    nfty_of Gamma A A' -> nfty_of Gamma B B' -> nfty_of Gamma (TSum A B) (TSum A' B')
| nt_id Gamma A A' a0 t0 a1 t1 :
    nfty_of Gamma A A' -> nf_of Gamma A a0 t0 -> nf_of Gamma A a1 t1 ->
    nfty_of Gamma (TId A a0 a1) (TId A' t0 t1)
| nt_conv Gamma C C2 C' : nfty_of Gamma C C' -> ty_eq [] Gamma C C2 -> nfty_of Gamma C2 C'

with nfglue_of :
    list ty -> cof -> ty -> tm -> ty -> list (list eqn) -> ty -> tm -> ty -> Prop :=
| ng_parts Gamma c T f B Cs T' f' B' :
    wf_ty [] Gamma (TGlue c T f B) -> ~ entails [] c ->
    entails [c] (dnf Cs) -> entails [dnf Cs] c ->
    nftysys_of Gamma T Cs T' -> nfsys_of Gamma (equiv T B) f Cs f' ->
    nfty_of Gamma B B' -> nfglue_of Gamma c T f B Cs T' f' B'

with nfsys_of : list ty -> ty -> tm -> list (list eqn) -> tm -> Prop :=
| ns_nil Gamma T u : nfsys_of Gamma T u [] abort
| ns_cons Gamma T u C Cs n s :
    clause_ok C = true ->
    nf_of (dctx (face_mgu C) Gamma) (ty_dsubst (face_mgu C) T) (tm_dsubst (face_mgu C) u) n ->
    nfsys_of Gamma T u Cs s ->
    nfsys_of Gamma T u (C :: Cs) (tsplit (conj C) n (dnf Cs) s)
| ns_absurd Gamma T u C Cs s :
    clause_ok C = false -> nfsys_of Gamma T u Cs s ->
    nfsys_of Gamma T u (C :: Cs) (tsplit (conj C) abort (dnf Cs) s)

with nftysys_of : list ty -> ty -> list (list eqn) -> ty -> Prop :=
| nts_nil Gamma T : nftysys_of Gamma T [] TBool
| nts_cons Gamma T C Cs T0 S0 :
    clause_ok C = true ->
    nfty_of (dctx (face_mgu C) Gamma) (ty_dsubst (face_mgu C) T) T0 ->
    nftysys_of Gamma T Cs S0 ->
    nftysys_of Gamma T (C :: Cs) (TGlue (conj C) T0 abort S0).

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
  (forall Gamma c T f B Cs T' f' B', nfglue_of Gamma c T f B Cs T' f' B' ->
     wf_ty [] Gamma (TGlue c T f B)) /\
  (forall Gamma T u Cs s, nfsys_of Gamma T u Cs s -> True) /\
  (forall Gamma T Cs S', nftysys_of Gamma T Cs S' -> True).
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
  - now apply T_sumrec with A B.
  - now apply W_El with l.
Qed.

Definition ne_of_typed Gamma u e A := proj1 nf_of_typed_all Gamma u e A.
Definition nf_of_typed Gamma A u t := proj1 (proj2 nf_of_typed_all) Gamma A u t.
Definition nfty_of_wf Gamma C C' := proj1 (proj2 (proj2 nf_of_typed_all)) Gamma C C'.

(** A normal form at the type its derivation converts to. *)
Lemma nf_of_ty Gamma A A' u t : nf_of Gamma A u t -> ty_eq [] Gamma A A' -> nf_of Gamma A' u t.
Proof. intros H E; exact (nf_conv _ _ _ _ _ _ H (Typing.E_refl _ _ _ _ (nf_of_typed _ _ _ _ H)) E). Qed.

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

(** The successor of [zero] is its own normal form at [nat]. *)
Example nf_of_succ_zero : nf_of [] TNat (tsucc tzero) (tsucc tzero).
Proof.
  apply (nf_succ _ _ tzero); [apply Typing.E_refl, T_succ, T_zero, C_nil |].
  apply nf_zero, Typing.E_refl, T_zero, C_nil.
Qed.
