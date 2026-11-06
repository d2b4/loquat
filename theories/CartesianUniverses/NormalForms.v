(** Normal and neutral forms of C4, η-long at Π, Σ, path and Glue
    types: C3's, with normal codes, the universes and the decodings of
    neutral codes as normal types, and the composition at such a
    decoding as a neutral form; and the systems of normal forms that a
    neutral or normal composition carries as its tube. Shapes of types,
    now read off the codes they decode, are in Shapes.v, and the side
    conditions of a neutral composition in ConstSystems.v.

    Source: Written here, following C3's NormalForms.v
    (CartesianCircle), whose forms and departures this file keeps, and
    through it C2's and C1c's, and Sterling and Angiuli, Normalization
    for Cubical Type Theory, LICS 2021, arXiv 2101.11479v2, Fig. 10
    (p. 21), for the circle's. Departures for the universes:
    - The shape of [TEl a] is the shape of the type the code [a]
      decodes to, read off its head, and [SEl] when [a] is not a code
      of a type former, as a neutral is. A type that is not normal,
      such as [TEl] of a path of codes at an endpoint, can decode to a
      type of any shape, so at [SEl] a normal form of any shape is
      normal, as at a Glue type whose cofibration holds a normal form
      of its part under it is.
    - A normal code is a code of a type former with normal parts, a
      neutral, or a lift of a neutral, since the lifts commute with the
      codes of the type formers and of the universes ([E_lift_U] to
      [E_lift_glue]). As C3's normal Glue types, a normal code of a
      Glue type normalizes only its base, and its cofibration does not
      hold: where it holds, the code equals its part ([E_cglue_face]).
    - [TEl] of a code does not reduce (Reduction.v), so a composition at
      [TEl e], for a neutral [e], is stuck between distinct dimensions
      and under a cofibration that does not hold, as at [bool].
    C3's size of types, which bounds the fuel of its computability, is
    left out: C4's computability recurs on the level of the universe,
    as D3's relation does, since the decoding of a code is not smaller
    than the code's type.

    System: CartesianUniverses. Layer: semantic metatheory.
    Dependencies: CartesianUniverses.Shapes,
    CartesianUniverses.ConstSystems, CartesianUniverses.Presupposition,
    CartesianInterval.Normal, CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Normal Semantics.
From Loquat.CartesianUniverses Require Export Presupposition Shapes ConstSystems.
Import ListNotations.

(** * Normal and neutral forms *)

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
    nf_sys SBool (Normal.nf (cshift a)) T -> nf_tm SBool b ->
    ~ (is_bool b /\ sys_const b T) ->
    ne (com TBool r r' a T b)
(** A composition at the decoding of a neutral code. *)
| ne_com_el e r r' a T b :
    ne e -> r <> r' -> ~ entails [] a ->
    nf_sys SEl (Normal.nf (cshift a)) T -> nf_tm SEl b ->
    ne (com (TEl e) r r' a T b)
| ne_unglue a f e : ~ entails [] a -> ne e -> ne (unglue a f e)
| ne_s1ind C b l e :
    nfty C -> nf_tm (shape_of C) b -> nf_tm (shape_of (ty_dshift C)) l -> ne e ->
    ne (s1ind C b l e)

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
    nf_sys SS1 (Normal.nf (cshift a)) T -> nf_tm SS1 b ->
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

(** A system of normal forms of shape [s] over a list of equations. *)
with nf_sys : shape -> list eqn -> tm -> Prop :=
| nfs_nil s : nf_sys s [] abort
| nfs_cons s e es n T :
    nf_tm s n -> nf_sys s es T ->
    nf_sys s (e :: es) (tsplit (eqc e) n (disj es) T)
| nfs_absurd s e es T :
    eqn_absurd e -> nf_sys s es T ->
    nf_sys s (e :: es) (tsplit (eqc e) abort (disj es) T).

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
  - constructor; rewrite ?shape_of_ren; auto.
  - constructor; auto.
    intros [Hb HT]; match goal with H : ~ (is_bool _ /\ _) |- _ => apply H end.
    apply is_bool_ren in Hb as [Hb Hb'].
    rewrite Hb in HT; split; [exact Hb' | exact (sys_const_ren _ _ _ Hb' HT)].
  - constructor; rewrite ?shape_of_ren, <- ?ty_ren_dshift, ?shape_of_ren; auto.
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

(** * Examples *)

(** The η-long normal form of a variable of [bool → bool]. *)
Example nf_eta_pi_example :
  nf_tm (SPi SBool SBool) (lam (app (var 1) (var 0))).
Proof. repeat econstructor. Qed.

Example nfty_example : nfty (TPi TBool (TPath TBool (var 0) ttrue)).
Proof. repeat constructor. Qed.

(** A Glue type over [bool] along [x = 0], whatever its parts there. *)
Example nfty_glue_example f : nfty (TGlue (ceq (dvar 0) d0) TBool f TBool).
Proof. constructor; [(intros H%Decision.entails_nil_eq; discriminate) | constructor]. Qed.

(** Where the cofibration holds, a normal form of [T] is one of the Glue
    type. *)
Example nf_glue_face_example :
  nf_tm (SGlue (ceq (dvar 0) (dvar 0)) SBool SBool) ttrue.
Proof. constructor; [apply Entailment.E_refl | constructor]. Qed.

(** A stuck composition from [x] to [1] under [y = 0], whose tube is
    [p z] there and whose base is [true]; under the binder of the tube,
    [y] is index 2. *)
Example ne_com_example :
  ne (com TBool (dvar 0) d1 (ceq (dvar 1) d0)
        (tsplit (ceq (dvar 2) d0) (papp (var 0) (dvar 0)) cbot abort) ttrue).
Proof.
  constructor.
  - discriminate.
  - intros H; apply entails_sound in H.
    specialize (H (fun _ => d1) (fun _ Hc => match Hc with end)); discriminate.
  - apply (nfs_cons SBool (dvar 2, d0) []); repeat constructor.
  - constructor.
  - intros [_ [[H | H] _]]; discriminate.
Qed.

(** The eliminator of the circle into [bool], on a variable, is
    neutral. *)
Example ne_s1ind_example : ne (s1ind TBool ttrue ttrue (var 0)).
Proof. repeat constructor. Qed.

(** The code of the type of functions from a variable code to [bool],
    lifted one level: the lift is not normal, the code it equals is
    ([E_lift_pi], [E_lift_bool]). *)
Example nf_cpi_example : nf_tm SU (cpi (clift (var 0)) (cbool 1)).
Proof. apply nf_cpi; [apply nf_clift, ne_var | apply nf_cbool]. Qed.

(** The code of the type of paths in a line of codes [p x] from [true]
    to [false]: at the endpoints of the line, the decoding has no
    known shape, so any normal form is normal there. *)
Example nf_cpath_example :
  nf_tm SU (cpath (papp (var 0) (dvar 0)) ttrue tfalse).
Proof.
  apply nf_cpath; [apply nf_ne_u, ne_papp, ne_var | |];
    apply (nf_el SBool); constructor.
Qed.

(** A variable of the decoding of a variable code is a normal type's
    neutral, and so is a stuck composition in that decoding. *)
Example ne_com_el_example :
  ne (com (TEl (var 1)) (dvar 0) d1 (ceq (dvar 1) d0)
        (tsplit (ceq (dvar 2) d0) (var 0) cbot abort) (var 0)).
Proof.
  constructor.
  - constructor.
  - discriminate.
  - intros H; apply entails_sound in H.
    specialize (H (fun _ => d1) (fun _ Hc => match Hc with end)); discriminate.
  - apply (nfs_cons SEl (dvar 2, d0) []); repeat econstructor.
  - repeat econstructor.
Qed.
