(** Normal and neutral forms of C2, η-long at Π, Σ, path and Glue
    types, with the systems of normal forms that the tube of a neutral
    Kan composition at [bool] carries. The size and the shape of a type
    are in Shapes.v, and the side conditions of a neutral composition
    in ConstSystems.v.

    Source: Written here, following Sterling and Angiuli, Normalization
    for Cubical Type Theory, LICS 2021, arXiv 2101.11479v2: the normal
    and neutral forms of Glue types (Fig. 7, p. 9), and their explicit
    inductive definition, with the boundaries of the Glue type and of
    [englue] (Appendix C, Fig. 12, p. 22); and C1c's NormalForms.v
    (CartesianPiSigma), whose forms this file extends with Glue,
    keeping its departures (neutral forms are raw terms stable at the
    stage where they are used, [com] is neutral only at [bool], with a
    system of normal forms as its tube, and normal forms are not
    claimed unique). Departures for Glue:
    - The shape of a Glue type records its cofibration, so that the
      boundary of Sterling and Angiuli's [glue] and [englue], which
      says that where the cofibration holds a normal form of the type
      or element under it is one of the Glue type, can ask that the
      cofibration be entailed. A substitution of dimensions acts on
      shapes ([shape_dsubst]); renaming and substitution of terms do
      not.
    - The type [T] and equivalence [f] of a normal Glue type, and the
      part [t] of a normal [glue a t b], live under the cofibration [a],
      and are left as they are: Sterling and Angiuli's are partial
      normal forms, defined on [a], which C2's types, having no
      systems, cannot always show in one raw type, since a part may be
      normal on each face of [a] in a different way.
    - [unglue a f e] is neutral when [e] is and [a] is not entailed;
      its [f] lives under [a], where the form is not neutral, and is
      left as it is.
    Equal types need not have one shape, as they do in C1c: a Glue type
    whose cofibration is entailed is equal to its [T].

    System: CartesianGlue. Layer: semantic metatheory.
    Dependencies: CartesianGlue.Shapes,
    CartesianGlue.ConstSystems, CartesianGlue.Injectivity, CartesianInterval.Normal,
    CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Normal Semantics.
From Loquat.CartesianGlue Require Export Injectivity Shapes ConstSystems.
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
    nf_sys (Normal.nf (cshift a)) T -> nf_tm SBool b ->
    ~ (is_bool b /\ sys_const b T) ->
    ne (com TBool r r' a T b)
| ne_unglue a f e : ~ entails [] a -> ne e -> ne (unglue a f e)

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

with nfty : ty -> Prop :=
| nfty_bool : nfty TBool
| nfty_pi A B : nfty A -> nfty B -> nfty (TPi A B)
| nfty_sigma A B : nfty A -> nfty B -> nfty (TSigma A B)
| nfty_path A a0 a1 :
    nfty A -> nf_tm (shape_of (ty_dsubst1 d0 A)) a0 ->
    nf_tm (shape_of (ty_dsubst1 d1 A)) a1 ->
    nfty (TPath A a0 a1)
| nfty_glue a T f B : ~ entails [] a -> nfty B -> nfty (TGlue a T f B)

(** A system of normal forms over a list of equations. *)
with nf_sys : list eqn -> tm -> Prop :=
| nfs_nil : nf_sys [] abort
| nfs_cons e es n T :
    nf_tm SBool n -> nf_sys es T ->
    nf_sys (e :: es) (tsplit (eqc e) n (disj es) T)
| nfs_absurd e es T :
    eqn_absurd e -> nf_sys es T ->
    nf_sys (e :: es) (tsplit (eqc e) abort (disj es) T).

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
  (forall es T, nf_sys es T -> forall xi, nf_sys es (tm_ren xi T)).
Proof.
  apply normal_mut; intros; cbn [tm_ren ty_ren]; try now econstructor.
  - constructor; rewrite ?shape_of_ren; auto.
  - constructor; auto.
    intros [Hb HT]; match goal with H : ~ (is_bool _ /\ _) |- _ => apply H end.
    apply is_bool_ren in Hb as [Hb Hb'].
    rewrite Hb in HT; split; [exact Hb' | exact (sys_const_ren _ _ _ Hb' HT)].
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

(** The η-long normal form of a variable of that Glue type, and the
    neutral [unglue] in it. *)
Example nf_glue_example f :
  nf_tm (SGlue (ceq (dvar 0) d0) SBool SBool)
    (glue (ceq (dvar 0) d0) (var 0) (unglue (ceq (dvar 0) d0) f (var 0))).
Proof.
  constructor; [(intros H%Decision.entails_nil_eq; discriminate) |].
  do 2 constructor; [(intros H%Decision.entails_nil_eq; discriminate) | constructor].
Qed.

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
  - apply (nfs_cons (dvar 2, d0) []); repeat constructor.
  - constructor.
  - intros [_ [[H | H] _]]; discriminate.
Qed.
