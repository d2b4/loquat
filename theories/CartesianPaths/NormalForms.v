(** Normal and neutral forms of C1b, with the systems of normal forms
    that the tube of a neutral Kan composition at [bool] carries, and
    the shapes of types that index them.

    Source: Written here, following Sterling and Angiuli, Normalization
    for Cubical Type Theory, LICS 2021, arXiv 2101.11479v2: the normal
    and neutral forms of path types (Fig. 6, p. 9) and their explicit
    inductive definition (Appendix C, Fig. 12, p. 22), whose formal
    composition [fhcom] in the circle carries a tube of normal forms
    defined where its cofibration holds; and CartesianPaths_SNe's
    NormalForms.v (C1b-SNe), which this file extends. Departures:
    - As in C1b-SNe, a neutral form is a raw term, stable at the stage
      where it is used: a path application in one has a dimension
      variable as argument.
    - C1b's booleans take the second option of Angiuli et al., MSCS
      2021, §2.13, so [com] at [bool] computes only when its tube and
      base are both [true] or both [false] (Typing.v). Otherwise it is
      stuck, and a stuck [com] is a neutral form here, where the paper
      makes [fhcom] a normal form of the circle: C1b's eliminator [if]
      does not compute on it, so an [if] on it is stuck too.
    - The paper's tube [Π z : [φ]. Nf(a(z))] is a system of C1b: a
      nested [tsplit], one branch for each equation of the normal form
      of the tube's cofibration (CartesianInterval.Normal), each branch
      a normal form, or [abort] for an equation that entails [0 = 1].
    - Normal forms are not claimed unique: a branch is not required to
      be stable under the unifier of its equation.

    System: CartesianPaths. Layer: semantic metatheory.
    Dependencies: CartesianPaths.Computability,
    CartesianInterval.Normal, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Normal.
From Loquat.CartesianPaths Require Export Computability.
Import ListNotations.

(** * Shapes *)

(** The shape of a type: the nesting of its path types. *)
Inductive shape : Type :=
| SBool : shape
| SPath : shape -> shape.

Fixpoint shape_of (A : ty) : shape :=
  match A with
  | TBool => SBool
  | TPath A _ _ => SPath (shape_of A)
  end.

Lemma shape_of_dsubst sigma A : shape_of (ty_dsubst sigma A) = shape_of A.
Proof. revert sigma; induction A; intros sigma; simpl; f_equal; auto. Qed.

Lemma shape_of_ren xi A : shape_of (ty_ren xi A) = shape_of A.
Proof. induction A; simpl; f_equal; auto. Qed.

Lemma shape_of_subst tau A : shape_of (ty_subst tau A) = shape_of A.
Proof. revert tau; induction A; intros tau; simpl; f_equal; auto. Qed.

(** * Systems all of whose branches are one constant *)

(** [sys_const c T]: each branch of the system [T] is [c], or [abort]. *)
Fixpoint sys_const (c T : tm) : Prop :=
  match T with
  | abort => True
  | tsplit _ n _ T' => (n = c \/ n = abort) /\ sys_const c T'
  | _ => False
  end.

(** An equation that entails [0 = 1]. *)
Definition eqn_absurd (e : eqn) : Prop := entails [eqc e] cbot.

(** * Normal and neutral forms *)

Inductive ne : tm -> Prop :=
| ne_var n : ne (var n)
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
| nf_plam s t : nf_tm s t -> nf_tm (SPath s) (plam t)

with nfty : ty -> Prop :=
| nfty_bool : nfty TBool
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
  intros Hc; induction T as [| | | | | | | | a n _ b T' IHT]; cbn; try easy.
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
  apply normal_mut; intros; cbn [tm_ren ty_ren]; try now constructor.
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

Lemma dim_eq_dec (r s : dim) : {r = s} + {r <> s}.
Proof. decide equality; apply PeanoNat.Nat.eq_dec. Qed.

Lemma sys_const_dec c T :
  (forall n, {n = c} + {n <> c}) -> {sys_const c T} + {~ sys_const c T}.
Proof.
  intros Hc; induction T as [| | | | | | | | a n _ b T' IHT]; cbn;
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

(** The η-long normal form of a variable of a path type. *)
Example nf_eta_example : nf_tm (SPath SBool) (plam (papp (var 0) (dvar 0))).
Proof. repeat constructor. Qed.

Example nfty_example : nfty (TPath TBool ttrue tfalse).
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
