(** Normal and neutral forms of C5, η-long at Π, Σ, path and Glue
    types and at unit: C4's, with the forms of its new types, a system
    of normal forms over a disjunction of conjunctions of equations (C5
    has C1a-Conj's cofibrations), and the composition at the new types
    as a neutral form where no equation of [Typing.v] applies. Shapes of
    types are in Shapes.v, the side conditions of a neutral composition
    in ConstSystems.v, and examples in NormalExamples.v.

    Source: Written here, following C4's NormalForms.v
    (CartesianUniverses), whose forms and departures this file keeps,
    with the new forms of natural numbers, sums and identity types,
    under the equations of C5's [Typing.v]. Departures:
    - Unit has η ([E_unit_eta]), so [tstar] is its only normal form.
    - The composition at [nat], a sum and an identity type is a
      constructor of values when its tube and base have the heads that
      the equations [E_com_zero], [E_com_succ], [E_com_inl], [E_com_inr]
      and [E_com_id] read, and neutral otherwise: the side conditions
      of [ne_com_nat], [ne_com_sum] and [ne_com_id] exclude those heads,
      as [ne_com] excludes a constant boolean. At the empty type the
      composition is neutral; at unit it equals [tstar].
    - A normal element of an identity type is a pair of a cofibration,
      left as given, and a normal path: no equation identifies pairs
      but through their cofibrations' equality.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Export Shapes ConstSystems.
Import ListNotations.

(** * Normal and neutral forms *)

(** A clause with no satisfying substitution of dimensions. *)
Definition clause_absurd (C : list eqn) : Prop := entails [conj C] cbot.

Inductive ne : tm -> Prop :=
| ne_var n : ne (var n)
| ne_app s e v : ne e -> nf_tm s v -> ne (app e v)
| ne_fst e : ne e -> ne (fst e)
| ne_snd e : ne e -> ne (snd e)
| ne_papp e i : ne e -> ne (papp e (dvar i))
| ne_if C e v1 v2 :
    nfty C -> ne e -> nf_tm (shape_of C) v1 -> nf_tm (shape_of C) v2 ->
    ne (tif C e v1 v2)
| ne_com r r' a T b :
    r <> r' -> ~ entails [] a ->
    nf_sys SBool (CartesianInterval_Conj.Normal.nf (cshift a)) T -> nf_tm SBool b ->
    ~ (is_bool b /\ sys_const b T) ->
    ne (com TBool r r' a T b)
(** A composition at the decoding of a neutral code. *)
| ne_com_el e r r' a T b :
    ne e -> r <> r' -> ~ entails [] a ->
    nf_sys SEl (CartesianInterval_Conj.Normal.nf (cshift a)) T -> nf_tm SEl b ->
    ne (com (TEl e) r r' a T b)
| ne_unglue a f e : ~ entails [] a -> ne e -> ne (unglue a f e)
| ne_s1ind C b l e :
    nfty C -> nf_tm (shape_of C) b -> nf_tm (shape_of (ty_dshift C)) l -> ne e ->
    ne (s1ind C b l e)
| ne_natrec C z s e :
    nfty C -> nf_tm (shape_of C) z -> nf_tm (shape_of C) s -> ne e ->
    ne (natrec C z s e)
| ne_emptyrec C e : nfty C -> ne e -> ne (emptyrec C e)
| ne_sumrec C l r e :
    nfty C -> nf_tm (shape_of C) l -> nf_tm (shape_of C) r -> ne e ->
    ne (sumrec C l r e)
| ne_idJ A C c p :
    nfty A -> nfty C -> nf_tm (shape_of C) c -> ne p -> ne (idJ A C c p)
(** Compositions stuck at the new types. *)
| ne_com_nat r r' a T b :
    r <> r' -> ~ entails [] a ->
    nf_sys SNat (CartesianInterval_Conj.Normal.nf (cshift a)) T -> nf_tm SNat b ->
    ~ (b = tzero /\ sys_const tzero T) ->
    ~ (is_succ b /\ sys_all is_succ T) ->
    ne (com TNat r r' a T b)
| ne_com_empty r r' a T b :
    r <> r' -> ~ entails [] a ->
    nf_sys SEmpty (CartesianInterval_Conj.Normal.nf (cshift a)) T -> nf_tm SEmpty b ->
    ne (com TEmpty r r' a T b)
| ne_com_sum A B r r' a T b :
    nfty (TSum A B) -> r <> r' -> ~ entails [] a ->
    nf_sys (shape_of (TSum A B)) (CartesianInterval_Conj.Normal.nf (cshift a)) T ->
    nf_tm (shape_of (TSum A B)) b ->
    ~ (is_inl b /\ sys_all is_inl T) ->
    ~ (is_inr b /\ sys_all is_inr T) ->
    ne (com (TSum A B) r r' a T b)
| ne_com_id A a0 a1 r r' a T b :
    nfty (TId A a0 a1) -> r <> r' -> ~ entails [] a ->
    nf_sys (shape_of (TId A a0 a1)) (CartesianInterval_Conj.Normal.nf (cshift a)) T ->
    nf_tm (shape_of (TId A a0 a1)) b ->
    ~ (is_idpair b /\ sys_all is_idpair T) ->
    ne (com (TId A a0 a1) r r' a T b)

with nf_tm : shape -> tm -> Prop :=
| nf_true : nf_tm SBool ttrue
| nf_false : nf_tm SBool tfalse
| nf_ne e : ne e -> nf_tm SBool e
| nf_lam s1 s2 t : nf_tm s2 t -> nf_tm (SPi s1 s2) (lam t)
| nf_pair s1 s2 t u :
    nf_tm s1 t -> nf_tm s2 u -> nf_tm (SSigma s1 s2) (pair t u)
| nf_plam s t : nf_tm s t -> nf_tm (SPath s) (plam t)
| nf_glue a s1 s2 t b :
    ~ entails [] a -> nf_tm s2 b -> nf_tm (SGlue a s1 s2) (glue a t b)
(** The boundary of [englue]: where the cofibration holds, a normal
    form of the type under it. *)
| nf_glue_face a s1 s2 v :
    entails [] a -> nf_tm s1 v -> nf_tm (SGlue a s1 s2) v
| nf_ne_s1 e : ne e -> nf_tm SS1 e
| nf_base : nf_tm SS1 tbase
| nf_loop i : nf_tm SS1 (tloop (dvar i))
(** Sterling and Angiuli's [fhcom]. *)
| nf_fhcom r r' a T b :
    r <> r' -> ~ entails [] a ->
    nf_sys SS1 (CartesianInterval_Conj.Normal.nf (cshift a)) T -> nf_tm SS1 b ->
    nf_tm SS1 (com TS1 r r' a T b)
(** Normal codes. *)
| nf_ne_u e : ne e -> nf_tm SU e
| nf_cU l j : nf_tm SU (cU l j)
| nf_cbool l : nf_tm SU (cbool l)
| nf_cs1 l : nf_tm SU (cs1 l)
| nf_cpi a b : nf_tm SU a -> nf_tm SU b -> nf_tm SU (cpi a b)
| nf_csigma a b : nf_tm SU a -> nf_tm SU b -> nf_tm SU (csigma a b)
| nf_cpath a a0 a1 :
    nf_tm SU a -> nf_tm (code_shape (tm_dsubst1 d0 a)) a0 ->
    nf_tm (code_shape (tm_dsubst1 d1 a)) a1 ->
    nf_tm SU (cpath a a0 a1)
| nf_cglue c t f b : ~ entails [] c -> nf_tm SU b -> nf_tm SU (cglue c t f b)
| nf_clift e : ne e -> nf_tm SU (clift e)
| nf_clift_lift a : nf_tm SU (clift a) -> nf_tm SU (clift (clift a))
(** At the decoding of a code of no type former, a normal form of any
    shape. *)
| nf_el s v : nf_tm s v -> nf_tm SEl v
| nf_zero : nf_tm SNat tzero
| nf_succ u : nf_tm SNat u -> nf_tm SNat (tsucc u)
| nf_ne_nat e : ne e -> nf_tm SNat e
| nf_ne_empty e : ne e -> nf_tm SEmpty e
| nf_star : nf_tm SUnit tstar
| nf_inl s1 s2 u : nf_tm s1 u -> nf_tm (SSum s1 s2) (tinl u)
| nf_inr s1 s2 u : nf_tm s2 u -> nf_tm (SSum s1 s2) (tinr u)
| nf_ne_sum s1 s2 e : ne e -> nf_tm (SSum s1 s2) e
(** The pair of a cofibration and a normal path, at the shape of the
    path's line, [s] shifted past the path's binder. *)
| nf_idpair s a p :
    nf_tm (SPath (shape_dsubst dshift s)) p -> nf_tm (SId s) (idpair a p)
| nf_ne_id s e : ne e -> nf_tm (SId s) e
| nf_cnat l : nf_tm SU (cnat l)
| nf_cempty l : nf_tm SU (cempty l)
| nf_cunit l : nf_tm SU (cunit l)
| nf_csum a b : nf_tm SU a -> nf_tm SU b -> nf_tm SU (csum a b)
| nf_cid a a0 a1 :
    nf_tm SU a -> nf_tm (code_shape a) a0 -> nf_tm (code_shape a) a1 ->
    nf_tm SU (cid a a0 a1)

with nfty : ty -> Prop :=
| nfty_bool : nfty TBool
| nfty_pi A B : nfty A -> nfty B -> nfty (TPi A B)
| nfty_sigma A B : nfty A -> nfty B -> nfty (TSigma A B)
| nfty_path A a0 a1 :
    nfty A -> nf_tm (shape_of (ty_dsubst1 d0 A)) a0 ->
    nf_tm (shape_of (ty_dsubst1 d1 A)) a1 ->
    nfty (TPath A a0 a1)
| nfty_glue a T f B : ~ entails [] a -> nfty B -> nfty (TGlue a T f B)
| nfty_s1 : nfty TS1
| nfty_U l : nfty (TU l)
| nfty_El e : ne e -> nfty (TEl e)
| nfty_nat : nfty TNat
| nfty_empty : nfty TEmpty
| nfty_unit : nfty TUnit
| nfty_sum A B : nfty A -> nfty B -> nfty (TSum A B)
| nfty_id A a0 a1 :
    nfty A -> nf_tm (shape_of A) a0 -> nf_tm (shape_of A) a1 -> nfty (TId A a0 a1)

(** A system of normal forms of shape [s] over a list of clauses. *)
with nf_sys : shape -> list (list eqn) -> tm -> Prop :=
| nfs_nil s : nf_sys s [] abort
| nfs_cons s C Cs n T :
    nf_tm s n -> nf_sys s Cs T ->
    nf_sys s (C :: Cs) (tsplit (conj C) n (dnf Cs) T)
| nfs_absurd s C Cs T :
    clause_absurd C -> nf_sys s Cs T ->
    nf_sys s (C :: Cs) (tsplit (conj C) abort (dnf Cs) T).

Scheme ne_mut := Induction for ne Sort Prop
  with nf_mut := Induction for nf_tm Sort Prop
  with nfty_mut := Induction for nfty Sort Prop
  with nf_sys_mut := Induction for nf_sys Sort Prop.
Combined Scheme normal_mut from ne_mut, nf_mut, nfty_mut, nf_sys_mut.

(** * Renaming *)

Theorem normal_ren :
  (forall e, ne e -> forall xi, ne (tm_ren xi e)) /\
  (forall s t, nf_tm s t -> forall xi, nf_tm s (tm_ren xi t)) /\
  (forall A, nfty A -> forall xi, nfty (ty_ren xi A)) /\
  (forall s es T, nf_sys s es T -> forall xi, nf_sys s es (tm_ren xi T)).
Proof.
  apply normal_mut; intros; cbn [tm_ren ty_ren]; try now econstructor.
  all: try (constructor; rewrite ?shape_of_ren, ?code_shape_ren; solve [auto]).
  - constructor; auto.
    intros [Hb HT]; match goal with H : ~ (is_bool _ /\ _) |- _ => apply H end.
    apply is_bool_ren in Hb as [Hb Hb'].
    rewrite Hb in HT; split; [exact Hb' | exact (sys_const_ren _ _ _ Hb' HT)].
  - constructor; rewrite ?shape_of_ren, <- ?ty_ren_dshift, ?shape_of_ren; auto.
  - constructor; auto.
    + intros [Hb HT]; match goal with H : ~ (_ = tzero /\ _) |- _ => apply H end.
      split; [now apply (tm_ren_tzero xi) | now apply (sys_const_zero_ren xi)].
    + intros [Hb HT]; match goal with H : ~ (is_succ _ /\ _) |- _ => apply H end.
      split; [now apply (is_succ_ren xi) | exact (sys_all_ren xi _ _ _ (is_succ_ren xi) HT)].
  - assert (Hsum := H xi); cbn [ty_ren] in Hsum.
    constructor; cbn [shape_of] in *; rewrite ?shape_of_ren; auto.
    + intros [Hb HT]; match goal with H : ~ (is_inl _ /\ _) |- _ => apply H end.
      split; [now apply (is_inl_ren xi) | exact (sys_all_ren xi _ _ _ (is_inl_ren xi) HT)].
    + intros [Hb HT]; match goal with H : ~ (is_inr _ /\ _) |- _ => apply H end.
      split; [now apply (is_inr_ren xi) | exact (sys_all_ren xi _ _ _ (is_inr_ren xi) HT)].
  - assert (Hid := H xi); cbn [ty_ren] in Hid.
    constructor; cbn [shape_of] in *; rewrite ?shape_of_ren; auto.
    intros [Hb HT]; match goal with H : ~ (is_idpair _ /\ _) |- _ => apply H end.
    split; [now apply (is_idpair_ren xi) | exact (sys_all_ren xi _ _ _ (is_idpair_ren xi) HT)].
  - apply nf_cpath; unfold tm_dsubst1 in *; rewrite ?tm_dsubst_ren, ?code_shape_ren; auto.
  - apply nf_clift_lift, (H xi).
  - constructor; unfold ty_dsubst1 in *; rewrite ?ty_dsubst_ren, ?shape_of_ren; auto.
Qed.

Corollary ne_ren xi e : ne e -> ne (tm_ren xi e).
Proof. intros H; now apply normal_ren. Qed.

Corollary nf_ren xi s t : nf_tm s t -> nf_tm s (tm_ren xi t).
Proof. intros H; now apply normal_ren. Qed.

Corollary nfty_ren xi A : nfty A -> nfty (ty_ren xi A).
Proof. intros H; now apply normal_ren. Qed.
