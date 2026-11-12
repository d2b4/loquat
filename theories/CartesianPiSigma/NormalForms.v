(** Normal and neutral forms of C1c, η-long at Π, Σ and path types,
    with the systems of normal forms that the tube of a neutral Kan
    composition at [bool] carries.

    Source: Written here, following Sterling and Angiuli, Normalization
    for Cubical Type Theory, LICS 2021, arXiv 2101.11479v2: the normal
    and neutral forms of path types (Fig. 6, p. 9), and the explicit
    inductive definition of all of them, those of Π and Σ types
    included (Appendix C, Fig. 12, p. 22); and
    C1b's NormalForms.v (CartesianPaths), whose forms this file extends
    with Π and Σ, keeping its departures:
    - A neutral form is a raw term, stable at the stage where it is
      used: a path application in one has a dimension variable as
      argument.
    - [com] at [bool] computes only when its tube and base are both
      [true] or both [false]; otherwise it is stuck, and a neutral form.
      At Π, Σ and path types [com] always computes, so it is never
      neutral there.
    - The base of a stuck [com] is a normal form of its own, and its
      tube, which the paper's [fhcom] in the circle holds with the base
      in one family on [i = r ∨ φ], a system: a nested [tsplit], one
      branch for each equation of the normal form of its cofibration
      (CartesianInterval.Normal), each a normal form, or [abort] for an
      equation that entails [0 = 1].
    - Normal forms are not claimed unique.
    The argument of a neutral application is normal at some shape, which
    the form does not record.

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Normal.
From Loquat.CartesianPiSigma Require Export Model.
Import ListNotations.

(** * Shapes *)

(** The shape of a type: the nesting of its type formers, without the
    terms it mentions. *)
Inductive shape : Type :=
| SBool : shape
| SPi : shape -> shape -> shape
| SSigma : shape -> shape -> shape
| SPath : shape -> shape.

Fixpoint shape_of (A : ty) : shape :=
  match A with
  | TBool => SBool
  | TPi A B => SPi (shape_of A) (shape_of B)
  | TSigma A B => SSigma (shape_of A) (shape_of B)
  | TPath A _ _ => SPath (shape_of A)
  end.

Lemma shape_of_dsubst sigma A : shape_of (ty_dsubst sigma A) = shape_of A.
Proof. revert sigma; induction A; intros sigma; simpl; f_equal; auto. Qed.

Lemma shape_of_ren xi A : shape_of (ty_ren xi A) = shape_of A.
Proof. revert xi; induction A; intros xi; simpl; f_equal; auto. Qed.

Lemma shape_of_subst tau A : shape_of (ty_subst tau A) = shape_of A.
Proof. revert tau; induction A; intros tau; simpl; f_equal; auto. Qed.

Lemma shape_of_subst1 u B : shape_of (ty_subst1 u B) = shape_of B.
Proof. apply shape_of_subst. Qed.

Lemma shape_of_dsubst1 r A : shape_of (ty_dsubst1 r A) = shape_of A.
Proof. apply shape_of_dsubst. Qed.

(** Equal types have one shape, unless the cofibrations of the context
    are inconsistent. *)
Lemma ty_eq_shape phi Gamma A B :
  ty_eq phi Gamma A B -> entails phi cbot \/ shape_of A = shape_of B.
Proof.
  induction 1; try (now left); try (now right);
    repeat match goal with H : _ \/ _ |- _ => destruct H end; try (now left);
    try (right; simpl; congruence).
  - left; now apply Stability.entails_unshift.
  - left; now apply (E_or_elim _ a b).
Qed.

(** * Systems all of whose branches are one constant *)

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
    nf_sys (Normal.nf (cshift a)) T -> nf_tm SBool b ->
    ~ (is_bool b /\ sys_const b T) ->
    ne (com TBool r r' a T b)

with nf_tm : shape -> tm -> Prop :=
| nf_true : nf_tm SBool ttrue
| nf_false : nf_tm SBool tfalse
| nf_ne e : ne e -> nf_tm SBool e
| nf_lam s1 s2 t : nf_tm s2 t -> nf_tm (SPi s1 s2) (lam t)
| nf_pair s1 s2 t u :
    nf_tm s1 t -> nf_tm s2 u -> nf_tm (SSigma s1 s2) (pair t u)
| nf_plam s t : nf_tm s t -> nf_tm (SPath s) (plam t)

with nfty : ty -> Prop :=
| nfty_bool : nfty TBool
| nfty_pi A B : nfty A -> nfty B -> nfty (TPi A B)
| nfty_sigma A B : nfty A -> nfty B -> nfty (TSigma A B)
| nfty_path A a0 a1 :
    nfty A -> nf_tm (shape_of A) a0 -> nf_tm (shape_of A) a1 ->
    nfty (TPath A a0 a1)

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

Lemma is_bool_ren xi b : is_bool (tm_ren xi b) -> tm_ren xi b = b /\ is_bool b.
Proof. destruct b; cbn; intros [H | H]; try discriminate; unfold is_bool; auto. Qed.

Lemma sys_const_ren xi c T :
  is_bool c -> sys_const c (tm_ren xi T) -> sys_const c T.
Proof.
  intros Hc; induction T as [| | | | | | | | | | | | | a n _ b T' IHT]; cbn;
    try easy.
  intros [Hn HT]; split; [| auto].
  destruct Hn as [Hn | Hn]; [left | right].
  - destruct Hc as [-> | ->]; destruct n; cbn in Hn; congruence.
  - destruct n; cbn in Hn; congruence.
Qed.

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
  - constructor; rewrite ?shape_of_ren; auto.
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
  intros Hc; induction T as [| | | | | | | | | | | | | a n _ b T' IHT]; cbn;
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

(** The η-long normal form of a variable of [Σ (_ : bool). bool]. *)
Example nf_eta_sigma_example :
  nf_tm (SSigma SBool SBool) (pair (fst (var 0)) (snd (var 0))).
Proof. repeat constructor. Qed.

Example nfty_example : nfty (TPi TBool (TPath TBool (var 0) ttrue)).
Proof. repeat constructor. Qed.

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
