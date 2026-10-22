(** Normal and neutral forms of C3, η-long at Π, Σ, path and Glue
    types, with the circle's, the systems of normal forms that the tube
    of a neutral Kan composition at [bool] or of a normal one in the
    circle carries, and the size of a type, which bounds the fuel of
    the computability predicates.

    Source: Written here, following C2's NormalForms.v (CartesianGlue),
    whose forms this file extends with the circle, keeping its
    departures, and through it C1c's; and Sterling and Angiuli,
    Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Fig. 10 (p. 21), the normal and neutral forms of the
    circle: [base]; [loop] at a dimension variable, since at an
    endpoint it is [base]; their [fhcom], a composition in the circle
    with a system of normal forms as its tube, between two distinct
    dimensions and under a cofibration not entailed; and [ind_S1] on a
    neutral, with normal motive, [base] case and [loop] case.
    Departures for the circle:
    - Systems of normal forms carry the shape of their branches, the
      circle's or [bool]'s, since both a neutral composition in [bool]
      and a normal one in the circle have one as tube.
    - The tube of a normal composition in the circle and its base are
      separate, as in C3's [com]; Sterling and Angiuli's [fhcom] takes
      one line, defined where [i = r] or the cofibration holds.
    - A neutral is a normal form at the circle as at [bool], with no
      counterpart of their [lift], which glues a neutral to a normal
      form on a cofibration: here a neutral is stable at the stage
      where it is used.

    System: CartesianCircle. Layer: semantic metatheory.
    Dependencies: CartesianCircle.Injectivity, CartesianInterval.Normal,
    CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Normal Semantics.
From Loquat.CartesianCircle Require Export Injectivity.
Import ListNotations.

(** * The size of a type *)

Fixpoint ty_size (A : ty) : nat :=
  match A with
  | TBool => 1
  | TPi A B | TSigma A B => S (ty_size A + ty_size B)
  | TPath A _ _ => S (ty_size A)
  | TGlue _ T _ B => S (ty_size T + ty_size B)
  | TS1 => 1
  end.

Lemma ty_size_pos A : 0 < ty_size A.
Proof. destruct A; simpl; lia. Qed.

Lemma ty_size_dsubst sigma A : ty_size (ty_dsubst sigma A) = ty_size A.
Proof. revert sigma; induction A; intros sigma; simpl; auto. Qed.

Lemma ty_size_subst tau A : ty_size (ty_subst tau A) = ty_size A.
Proof. revert tau; induction A; intros tau; simpl; auto. Qed.

Lemma ty_size_ren xi A : ty_size (ty_ren xi A) = ty_size A.
Proof. revert xi; induction A; intros xi; simpl; auto. Qed.

Lemma ty_size_dsubst1 r A : ty_size (ty_dsubst1 r A) = ty_size A.
Proof. apply ty_size_dsubst. Qed.

Lemma ty_size_subst1 u A : ty_size (ty_subst1 u A) = ty_size A.
Proof. apply ty_size_subst. Qed.

Lemma ty_size_ind (P : ty -> Prop) :
  (forall A, (forall B, ty_size B < ty_size A -> P B) -> P A) ->
  forall A, P A.
Proof.
  intros H A; remember (ty_size A) as n eqn:E; revert A E.
  induction n as [n IH] using lt_wf_ind; intros A ->.
  apply H; intros B HB; exact (IH _ HB B eq_refl).
Qed.

(** * Shapes *)

(** The shape of a type: the nesting of its type formers, without the
    terms it mentions, and with the cofibrations of its Glue types. *)
Inductive shape : Type :=
| SBool : shape
| SPi : shape -> shape -> shape
| SSigma : shape -> shape -> shape
| SPath : shape -> shape
| SGlue : cof -> shape -> shape -> shape
| SS1 : shape.

Fixpoint shape_of (A : ty) : shape :=
  match A with
  | TBool => SBool
  | TPi A B => SPi (shape_of A) (shape_of B)
  | TSigma A B => SSigma (shape_of A) (shape_of B)
  | TPath A _ _ => SPath (shape_of A)
  | TGlue a T _ B => SGlue a (shape_of T) (shape_of B)
  | TS1 => SS1
  end.

(** A substitution of dimensions acting on a shape; the shape of a path
    type's line is under a binder of a dimension. *)
Fixpoint shape_dsubst (sigma : nat -> dim) (s : shape) : shape :=
  match s with
  | SBool => SBool
  | SPi s1 s2 => SPi (shape_dsubst sigma s1) (shape_dsubst sigma s2)
  | SSigma s1 s2 => SSigma (shape_dsubst sigma s1) (shape_dsubst sigma s2)
  | SPath s => SPath (shape_dsubst (dup sigma) s)
  | SGlue a s1 s2 => SGlue (csubst sigma a) (shape_dsubst sigma s1) (shape_dsubst sigma s2)
  | SS1 => SS1
  end.

Lemma shape_of_dsubst sigma A :
  shape_of (ty_dsubst sigma A) = shape_dsubst sigma (shape_of A).
Proof. revert sigma; induction A; intros sigma; simpl; f_equal; auto. Qed.

Lemma shape_of_ren xi A : shape_of (ty_ren xi A) = shape_of A.
Proof. revert xi; induction A; intros xi; simpl; f_equal; auto. Qed.

Lemma shape_of_subst tau A : shape_of (ty_subst tau A) = shape_of A.
Proof. revert tau; induction A; intros tau; simpl; f_equal; auto. Qed.

Lemma shape_of_subst1 u B : shape_of (ty_subst1 u B) = shape_of B.
Proof. apply shape_of_subst. Qed.

Lemma shape_of_dsubst1 r A :
  shape_of (ty_dsubst1 r A) = shape_dsubst (dscons r dvar) (shape_of A).
Proof. apply shape_of_dsubst. Qed.

(** * Systems all of whose branches are one constant *)

Definition is_bool (c : tm) : Prop := c = ttrue \/ c = tfalse.

(** [sys_const c T]: each branch of the system [T] is [c], or [abort]. *)
Fixpoint sys_const (c T : tm) : Prop :=
  match T with
  | abort => True
  | tsplit _ n _ T' => (n = c \/ n = abort) /\ sys_const c T'
  | _ => False
  end.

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

Lemma is_bool_ren xi b : is_bool (tm_ren xi b) -> tm_ren xi b = b /\ is_bool b.
Proof. destruct b; cbn; intros [H | H]; try discriminate; unfold is_bool; auto. Qed.

Lemma sys_const_ren xi c T :
  is_bool c -> sys_const c (tm_ren xi T) -> sys_const c T.
Proof.
  intros Hc; induction T; cbn; try easy.
  intros [Hn HT]; split; [| auto].
  match goal with |- ?n = c \/ _ => destruct Hn as [Hn | Hn]; [left | right] end.
  - destruct Hc as [-> | ->]; match goal with |- ?n = _ => destruct n end;
      cbn in Hn; congruence.
  - match goal with |- ?n = _ => destruct n end; cbn in Hn; congruence.
Qed.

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
  - constructor; unfold ty_dsubst1 in *; rewrite ?ty_dsubst_ren, ?shape_of_ren; auto.
Qed.

Corollary ne_ren xi e : ne e -> ne (tm_ren xi e).
Proof. intros H; now apply normal_ren. Qed.

Corollary nf_ren xi s t : nf_tm s t -> nf_tm s (tm_ren xi t).
Proof. intros H; now apply normal_ren. Qed.

Corollary nfty_ren xi A : nfty A -> nfty (ty_ren xi A).
Proof. intros H; now apply normal_ren. Qed.

(** * Deciding the side conditions of a neutral [com] *)

Lemma sys_const_dec c T :
  (forall n, {n = c} + {n <> c}) -> {sys_const c T} + {~ sys_const c T}.
Proof.
  intros Hc; induction T as [| | | | | | | | | | | | | a n _ b T' IHT | | | | |]; cbn;
    try (now left); try (now right).
  destruct IHT as [H | H]; [| right; intros [_ H']; contradiction].
  assert (Hn : {n = c \/ n = abort} + {~ (n = c \/ n = abort)}).
  { destruct (Hc n) as [-> | Hnc]; [now left; left |].
    destruct n; try (now left; right); right; intros [H' | H']; congruence. }
  destruct Hn as [Hn | Hn]; [now left | right; intros [Hn' _]; contradiction].
Qed.

Lemma tm_eq_true_dec n : {n = ttrue} + {n <> ttrue}.
Proof. destruct n; (now left) || (now right). Qed.

Lemma tm_eq_false_dec n : {n = tfalse} + {n <> tfalse}.
Proof. destruct n; (now left) || (now right). Qed.

Lemma is_bool_dec c : {is_bool c} + {~ is_bool c}.
Proof.
  unfold is_bool; destruct c; try (now left; left); try (now left; right);
    right; intros [H | H]; discriminate.
Qed.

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
  - apply (nfs_cons SBool (dvar 2, d0) []); repeat constructor.
  - constructor.
  - intros [_ [[H | H] _]]; discriminate.
Qed.

(** A composition in the circle from [x] to [1] under [y = 0], whose
    tube is [loop z] there and whose base is [base], is normal: their
    [fhcom]. *)
Example nf_fhcom_example :
  nf_tm SS1
    (com TS1 (dvar 0) d1 (ceq (dvar 1) d0)
       (tsplit (ceq (dvar 2) d0) (tloop (dvar 0)) cbot abort) tbase).
Proof.
  apply nf_fhcom.
  - discriminate.
  - intros H; apply entails_sound in H.
    specialize (H (fun _ => d1) (fun _ Hc => match Hc with end)); discriminate.
  - apply (nfs_cons SS1 (dvar 2, d0) []); [apply nf_loop | constructor].
  - apply nf_base.
Qed.

(** The eliminator of the circle into [bool], on a variable, is
    neutral. *)
Example ne_s1ind_example : ne (s1ind TBool ttrue ttrue (var 0)).
Proof. repeat constructor. Qed.
