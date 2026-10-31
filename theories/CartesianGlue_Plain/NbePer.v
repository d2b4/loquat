(** The relations of C2-Plain's completeness model on computations, by
    recursion on types: [cper], a relation on the computations of one
    type closure (a type, an environment of computations and a stage),
    and [cteq], an equality of type closures, defined together; and the
    head of a type at a stage, which strips the Glue types whose
    cofibration holds there. Their laws are in NbePerLaws.v.

    Source: Written here, following C2's NbePer.v (CartesianGlue) for
    the fragment, after Abel, Normalization by Evaluation: Dependent
    Types and Impredicativity, habilitation thesis, LMU München, §4.4
    (p. 46), and Sterling and Angiuli, Normalization for Cubical Type
    Theory, LICS 2021, arXiv 2101.11479v2, Fig. 7 (p. 9). C2's clauses
    at [bool] and at Glue types stay, but the equality of two Glue
    closures off their cofibrations, which C2 asks only of the
    functions of their equivalences, here asks, as variant (a′) of
    the experiment "Lifting plainness from C2's Dec" reads back both:
    - that both equivalences be pairs [qeqv f g] of open terms, the
      only form that readback writes;
    - that both open terms send related arguments to related results,
      [f] from [T] to [B] and [g] from [B] to [T], after every renaming
      of term variables and at every later stage where the cofibration
      holds, as C2's Π clause relates functions, since readback reads
      them under the binder of their argument; and
    - that [B] and [T] be equal there too, after every renaming, so
      that their relations at those closures are partial equivalences.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.Computations,
    CartesianGlue_Plain.StageLaws, CartesianGlue_Plain.Typing,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianGlue_Plain Require Import Typing.
From Loquat.CartesianGlue_Plain Require Export StageLaws Computations.
Import ListNotations.

(** * Normal forms at [bool] *)

(** [g] reads the normal form [x] from some fuel on. *)
Definition evnf (g : nat -> rd) (x : tm) : Prop :=
  exists m, forall m', m <= m' -> rnfo (g m') = Some x.

Lemma evnf_ext f g x : (forall n, rnfo (f n) = rnfo (g n)) -> evnf f x -> evnf g x.
Proof. intros E (m & H); exists m; intros m' Hm; rewrite <- E; apply H, Hm. Qed.

Lemma evnf_unique g x y : evnf g x -> evnf g y -> x = y.
Proof.
  intros (m & H) (m' & H').
  pose proof (H _ (Nat.le_max_l m m')) as E; rewrite (H' _ (Nat.le_max_r m m')) in E.
  congruence.
Qed.

(** [c] reads [t] at the stage [σ] with every fuel from some fuel on. *)
Definition cnf (c : comp) (sigma : stage) (t : tm) : Prop := evnf (fun m => c m sigma) t.

Lemma cnf_unique c sigma t t' : cnf c sigma t -> cnf c sigma t' -> t = t'.
Proof. apply evnf_unique. Qed.

Lemma cnf_mono c sigma m t : cmono c -> rnfo (c m sigma) = Some t -> cnf c sigma t.
Proof. intros Hc H. exists m; intros m' Hm. eapply rnfo_le; [apply Hc, Hm | exact H]. Qed.

(** * The head of a type *)

(** At the stage [δ], a Glue type whose cofibration holds is its [T]. *)
Fixpoint ty_head (A : ty) (delta : stage) : ty :=
  match A with
  | TGlue a T _ _ => if decide [] (csubst delta a) then ty_head T delta else A
  | _ => A
  end.

(** * The relations *)

(** A computation is regular when it is monotone in the fuel and at
    each fuel reads pointwise equal stages alike (StageLaws.v), as
    evaluation's values do. *)
Definition creg (c : comp) : Prop := cmono c /\ forall m, vrel (c m) (c m).

(** A computation is stable at [bool] when it reads [true] or [false]
    at a stage only if it reads it at every later stage. *)
Definition cstable (c : comp) : Prop :=
  forall sigma s t, t = ttrue \/ t = tfalse -> cnf c sigma t -> cnf c (dcomp s sigma) t.

(** A reading at [bool] is a normal form, or undefined. *)
Definition rnfs (a : rd) : Prop := a = RBot \/ exists t, a = RNf t.

Definition cbool (c : comp) : Prop := (forall m sigma, rnfs (c m sigma)) /\ cstable c.

(** The equivalence of a Glue type is a pair of open terms. *)
Definition qform (e : tm) : Prop := exists f g, e = qeqv f g.

(** [cper A ρ δ c c']: [c] and [c'] are equal at [A]'s instance under
    [ρ] and [δ]; both are regular. Without C2's Σ, it does not read
    [cteq], which is defined after it. *)
Fixpoint cper (A : ty) (rho : cenv) (delta : stage) (c c' : comp) {struct A} : Prop :=
  creg c /\ creg c' /\
  match A with
  | TBool => cbool c /\ cbool c' /\ forall sigma, exists t, cnf c sigma t /\ cnf c' sigma t
  | TGlue a T e B =>
      if decide [] (csubst delta a) then cper T rho delta c c'
      else
        cper B rho delta (cunglue a e rho delta c) (cunglue a e rho delta c') /\
        forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
          cper T (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma c)
            (comp_shift sigma c')
  | _ => False
  end.

(** [cteq A ρ δ A' ρ' δ']: the closures are equal types. *)
Fixpoint cteq (A : ty) (rho : cenv) (delta : stage) (A' : ty) (rho' : cenv)
  (delta' : stage) {struct A} : Prop :=
  match A, ty_head A' delta' with
  | TBool, TBool => True
  | TGlue a T e B, TGlue a' T' e' B' =>
      if decide [] (csubst delta a) then cteq T rho delta A' rho' delta'
      else
        (qform e /\ qform e') /\
        (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                       = decide [] (csubst (dcomp sigma delta') a')) /\
        cteq B rho delta B' rho' delta' /\
        (forall sigma,
           cteq B (cenv_shift sigma rho) (dcomp sigma delta)
             B' (cenv_shift sigma rho') (dcomp sigma delta')) /\
        (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
           cteq T (cenv_shift sigma rho) (dcomp sigma delta)
             T' (cenv_shift sigma rho') (dcomp sigma delta')) /\
        (forall sigma s, decide [] (csubst (dcomp s (dcomp sigma delta)) a) = true ->
           cteq T (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta))
             T' (cenv_shift s (cenv_shift sigma rho')) (dcomp s (dcomp sigma delta'))) /\
        (forall xi sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
           cteq B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
             B' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') /\
           cteq T (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
             T' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta')) /\
        (forall xi sigma, decide [] (csubst (dcomp sigma delta) a) = true -> forall x x',
           cper T (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) x x' ->
           cper B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
             (capply (qfun e) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) x)
             (capply (qfun e') (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') x')) /\
        (forall xi sigma, decide [] (csubst (dcomp sigma delta) a) = true -> forall y y',
           cper B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) y y' ->
           cper T (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
             (capply (qinv e) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) y)
             (capply (qinv e') (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') y')) /\
        (forall c c', creg c -> creg c' ->
           cper B rho delta (cunglue a e rho delta c) (cunglue a e rho delta c') ->
           (forall s, decide [] (csubst (dcomp s delta) a) = true ->
              cper T (cenv_shift s rho) (dcomp s delta) (comp_shift s c) (comp_shift s c')) ->
           cper B rho delta (cunglue a e rho delta c) (cunglue a' e' rho' delta' c')) /\
        (forall c c', creg c -> creg c' ->
           cper B rho delta (cunglue a' e' rho' delta' c) (cunglue a' e' rho' delta' c') ->
           (forall s, decide [] (csubst (dcomp s delta) a) = true ->
              cper T (cenv_shift s rho) (dcomp s delta) (comp_shift s c) (comp_shift s c')) ->
           cper B rho delta (cunglue a e rho delta c) (cunglue a' e' rho' delta' c')) /\
        (forall sigma c c', decide [] (csubst (dcomp sigma delta) a) = false ->
           creg c -> creg c' ->
           cper B (cenv_shift sigma rho) (dcomp sigma delta)
             (cunglue a e (cenv_shift sigma rho) (dcomp sigma delta) c)
             (cunglue a e (cenv_shift sigma rho) (dcomp sigma delta) c') ->
           (forall s, decide [] (csubst (dcomp s (dcomp sigma delta)) a) = true ->
              cper T (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta))
                (comp_shift s c) (comp_shift s c')) ->
           cper B (cenv_shift sigma rho) (dcomp sigma delta)
             (cunglue a e (cenv_shift sigma rho) (dcomp sigma delta) c)
             (cunglue a' e' (cenv_shift sigma rho') (dcomp sigma delta') c')) /\
        (forall sigma c c', decide [] (csubst (dcomp sigma delta) a) = false ->
           creg c -> creg c' ->
           cper B (cenv_shift sigma rho) (dcomp sigma delta)
             (cunglue a' e' (cenv_shift sigma rho') (dcomp sigma delta') c)
             (cunglue a' e' (cenv_shift sigma rho') (dcomp sigma delta') c') ->
           (forall s, decide [] (csubst (dcomp s (dcomp sigma delta)) a) = true ->
              cper T (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta))
                (comp_shift s c) (comp_shift s c')) ->
           cper B (cenv_shift sigma rho) (dcomp sigma delta)
             (cunglue a e (cenv_shift sigma rho) (dcomp sigma delta) c)
             (cunglue a' e' (cenv_shift sigma rho') (dcomp sigma delta') c'))
  | TGlue a T _ _, _ =>
      if decide [] (csubst delta a) then cteq T rho delta A' rho' delta' else False
  | _, _ => False
  end.

(** * The head of a closure *)

Lemma ty_head_idem A delta : ty_head (ty_head A delta) delta = ty_head A delta.
Proof.
  induction A; simpl; try reflexivity.
  destruct (decide _ _) eqn:E; [exact IHA1 | simpl; rewrite E; reflexivity].
Qed.

(** A head that is a Glue type is off its cofibration. *)
Lemma ty_head_off A delta a T f B :
  ty_head A delta = TGlue a T f B -> decide [] (csubst delta a) = false.
Proof.
  induction A; simpl; try discriminate.
  destruct (decide [] (csubst delta c)) eqn:E; [exact IHA1 |].
  intros H; injection H as -> _ _ _; exact E.
Qed.

Lemma cper_reg A rho delta c c' : cper A rho delta c c' -> creg c /\ creg c'.
Proof. destruct A; intros (H1 & H2 & _); split; assumption. Qed.

(** A closure relates as its head. *)
Lemma cper_head A rho delta c c' : cper A rho delta c c' <-> cper (ty_head A delta) rho delta c c'.
Proof.
  induction A; simpl; try reflexivity.
  destruct (decide _ _) eqn:E; [| simpl; rewrite E; reflexivity].
  rewrite <- IHA1; split; [intros (_ & _ & H); exact H |].
  intros H; destruct (cper_reg _ _ _ _ _ H) as (R & R'); exact (conj R (conj R' H)).
Qed.

Lemma cteq_head_l A rho delta A' rho' delta' :
  cteq A rho delta A' rho' delta' <-> cteq (ty_head A delta) rho delta A' rho' delta'.
Proof.
  induction A; simpl; try reflexivity.
  destruct (decide _ _) eqn:E; [| simpl; rewrite E; reflexivity].
  rewrite <- IHA1; destruct (ty_head A' delta'); reflexivity.
Qed.

Lemma cteq_head_r A : forall rho delta A' rho' delta',
  cteq A rho delta A' rho' delta' <-> cteq A rho delta (ty_head A' delta') rho' delta'.
Proof.
  induction A; intros rho delta A' rho' delta'; simpl; rewrite ?ty_head_idem; try reflexivity.
  destruct (decide [] (csubst delta c)); [| reflexivity].
  pose proof (IHA1 rho delta A' rho' delta') as I.
  destruct (ty_head A' delta') eqn:E; rewrite <- E in I |- *; exact I.
Qed.

(** * Examples *)

(** The constant [true] relates to itself at [bool], at every closure. *)
Example cper_true rho delta : cper TBool rho delta (fun _ => vtrue) (fun _ => vtrue).
Proof.
  assert (R : creg (fun _ => vtrue))
    by (split; [intros m m' _ sigma; apply rle_refl | intros m; apply (vrel_nf ttrue)]).
  assert (S : cbool (fun _ => vtrue))
    by (split; [intros m sigma; right; exists ttrue; reflexivity
               | intros sigma s t _ (m & H); exists m; exact H]).
  split; [exact R | split; [exact R |]]. split; [exact S | split; [exact S |]].
  intros sigma; exists ttrue; split; exists 0; reflexivity.
Qed.

(** A Glue type along [0 = 0] relates as its [T]. *)
Example cper_glue_face rho delta e :
  cper (TGlue (ceq d0 d0) TBool e TBool) rho delta (fun _ => vtrue) (fun _ => vtrue).
Proof. apply cper_head; exact (cper_true rho delta). Qed.
