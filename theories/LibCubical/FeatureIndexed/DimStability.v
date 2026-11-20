(** Stability of the feature pilot's judgments at stage 1 under the
    substitution of dimension terms, at every feature set, given the
    laws of its interval: how a substitution meets the typing rules'
    single substitutions, the shift past a dimension binder, a
    variable's type in a context, filling, Π's composition and the
    types of [sumrec]'s branches, each proved once over the indexed
    syntax; the five judgments' statements of stability (a judgment
    holds of its image under any substitution [σ], in the images of its
    contexts), and their proof by one induction over the judgments, each
    rule's case by the rule itself, its guards those of the conclusion;
    and the second of the two facts of contexts that the renaming takes
    as hypotheses, a context well formed past a dimension binder.

    Source: Written here, following C5's [DimStability.v]
    (CartesianTarget), its [judg_dsubst] at these formers, its [dnorm],
    [dprep] and [wf_ctx_dshift], the laws of its [SyntaxLaws.v] and
    [TypingLaws.v] and of C1a's [SyntaxLaws.v] (CartesianInterval) that
    [dnorm] rewrites with, and its [ComLaws.v], whose [tm_dsubst_fill]
    and [tm_dsubst_com_pi] these are; Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science 31,
    2021, published version, §2.3 (the admissible weakening, exchange
    and substitution for the dimension context, p. 436). Part (p4) of
    the reuse plan, version (iii): one syntax indexed by a feature
    record.

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical.FeatureIndexed Require Export IntervalLaws Renaming.
Import Ops IndexLaws.

(** In a module of its own, since version (ii)'s functors state lemmas
    of the same names. *)
Module IndexDim.

Section DimStability.
Context {F : Features} (L : IntervalLaws (fint F)).
Local Notation ty := (ty F).
Local Notation tm := (tm F).
Local Notation dim := (fdim F).
Local Notation cof := (fcof F).

(** * The interval *)

Lemma dup_S (sigma : nat -> dim) n : dup sigma (S n) = dsubst dshift (sigma n).
Proof. now rewrite <- dup_shift, (dshift_dvar L), (dsubst_dvar L). Qed.

(** A substitution, then one for index 0, is the one for index 0, then
    the lifted substitution. *)
Lemma dscons_comp (sigma : nat -> dim) r n :
  dsubst sigma (dscons r dvar n) = dsubst (dscons (dsubst sigma r) dvar) (dup sigma n).
Proof.
  destruct n as [|n]; cbn [dscons]; [now rewrite (dup_0 L), (dsubst_dvar L) |].
  rewrite (dsubst_dvar L), dup_S, dsubst_comp.
  rewrite (dsubst_ext _ dvar (sigma n)); [symmetry; apply dsubst_id |].
  intros m; now rewrite (dshift_dvar L), (dsubst_dvar L).
Qed.

Lemma csubst_up_shift (sigma : nat -> dim) (a : cof) :
  csubst (dup sigma) (cshift a) = cshift (csubst sigma a).
Proof. unfold cshift; rewrite !csubst_comp; apply csubst_ext; intros n; apply dup_shift. Qed.

Lemma cshift_ctx_dsubst (sigma : nat -> dim) phi :
  map (csubst (dup sigma)) (cshift_ctx phi) = cshift_ctx (map (csubst sigma) phi).
Proof.
  unfold cshift_ctx; induction phi as [|a phi IH]; cbn [map]; [reflexivity |].
  now rewrite csubst_up_shift, IH.
Qed.

(** * The syntax *)

Lemma ty_dsubst_dsubst1 sigma r (A : ty) :
  ty_dsubst sigma (ty_dsubst1 r A) = ty_dsubst1 (dsubst sigma r) (ty_dsubst (dup sigma) A).
Proof.
  unfold ty_dsubst1; rewrite (ty_dsubst_comp A), (ty_dsubst_comp A).
  apply ty_dsubst_ext; apply dscons_comp.
Qed.

Lemma tm_dsubst_dsubst1 sigma r (t : tm) :
  tm_dsubst sigma (tm_dsubst1 r t) = tm_dsubst1 (dsubst sigma r) (tm_dsubst (dup sigma) t).
Proof.
  unfold tm_dsubst1; rewrite (tm_dsubst_comp t), (tm_dsubst_comp t).
  apply tm_dsubst_ext; apply dscons_comp.
Qed.

Lemma ty_dsubst_subst1 sigma u (C : ty) :
  ty_dsubst sigma (ty_subst1 u C) = ty_subst1 (tm_dsubst sigma u) (ty_dsubst sigma C).
Proof.
  unfold ty_subst1; rewrite (ty_dsubst_subst C).
  apply ty_subst_ext; intros [|n]; reflexivity.
Qed.

Lemma tm_dsubst_subst1 sigma u (t : tm) :
  tm_dsubst sigma (tm_subst1 u t) = tm_subst1 (tm_dsubst sigma u) (tm_dsubst sigma t).
Proof.
  unfold tm_subst1; rewrite (tm_dsubst_subst t).
  apply tm_subst_ext; intros [|n]; reflexivity.
Qed.

Lemma dshift_ctx_dsubst (sigma : nat -> dim) (Gamma : list ty) :
  map (ty_dsubst (dup sigma)) (dshift_ctx Gamma) = dshift_ctx (map (ty_dsubst sigma) Gamma).
Proof.
  unfold dshift_ctx, ty_dshift; induction Gamma as [|A Gamma IH]; cbn [map];
    [reflexivity |].
  rewrite IH, (ty_dsubst_comp A), (ty_dsubst_comp A); f_equal.
  apply ty_dsubst_ext; intros n; apply dup_shift.
Qed.

Lemma in_ctx_dsubst (sigma : nat -> dim) Gamma n (A : ty) :
  in_ctx Gamma n A -> in_ctx (map (ty_dsubst sigma) Gamma) n (ty_dsubst sigma A).
Proof. induction 1; cbn [map]; rewrite ty_dsubst_ren; constructor; auto. Qed.

(** Past two dimension binders, the substitution lifted twice, then the
    shift under one, is the shift under one, then the substitution
    lifted once. *)
Lemma dup_dup_shift (sigma : nat -> dim) n :
  dsubst (dup (dup sigma)) (dup dshift n) = dsubst (dup dshift) (dup sigma n).
Proof. rewrite !dup_comp; apply dup_ext; intros m; apply dup_shift. Qed.

Lemma tm_dsubst_fill sigma (A : ty) r a t b :
  tm_dsubst (dup sigma) (fill A r a t b)
  = fill (ty_dsubst (dup sigma) A) (dsubst sigma r) (csubst sigma a)
      (tm_dsubst (dup sigma) t) (tm_dsubst sigma b).
Proof.
  unfold fill, dshift_dim; cbn [tm_dsubst].
  rewrite csubst_up_shift, (dsubst_dvar L), (dup_0 L).
  rewrite (ty_dsubst_comp A), (ty_dsubst_comp A), (tm_dsubst_comp t), (tm_dsubst_comp t),
    (tm_dsubst_comp b), (tm_dsubst_comp b), !dsubst_comp.
  rewrite (ty_dsubst_ext A _ _ (dup_dup_shift sigma)),
    (tm_dsubst_ext t _ _ (dup_dup_shift sigma)),
    (tm_dsubst_ext b _ _ (dup_shift sigma)),
    (dsubst_ext _ _ r (dup_shift sigma)).
  reflexivity.
Qed.

Lemma tm_dsubst_com_pi (g : On (has_pi F)) sigma (A B0 : ty) r r' a t b :
  tm_dsubst sigma (com_pi g A B0 r r' a t b)
  = com_pi g (ty_dsubst (dup sigma) A) (ty_dsubst (dup sigma) B0) (dsubst sigma r)
      (dsubst sigma r') (csubst sigma a) (tm_dsubst (dup sigma) t) (tm_dsubst sigma b).
Proof.
  unfold com_pi, coe; cbv zeta; cbn [tm_dsubst].
  rewrite (ty_dsubst_subst B0), tm_dsubst_fill, !tm_dsubst_ren, !ty_dsubst_ren,
    (csubst_cbot L).
  do 2 f_equal.
  apply ty_subst_ext; intros [|n]; cbn [scons]; [| reflexivity].
  now rewrite tm_dsubst_fill, ty_dsubst_ren, (csubst_cbot L).
Qed.

(** Under [sumrec]'s binder, the types of its branches. *)
Lemma ty_dsubst_sumrec_inl (g : On (has_sum F)) sigma (C : ty) :
  ty_dsubst sigma (sumrec_inl_ty g C) = sumrec_inl_ty g (ty_dsubst sigma C).
Proof.
  unfold sumrec_inl_ty; rewrite (ty_dsubst_subst C).
  apply ty_subst_ext; intros [|n]; reflexivity.
Qed.

Lemma ty_dsubst_sumrec_inr (g : On (has_sum F)) sigma (C : ty) :
  ty_dsubst sigma (sumrec_inr_ty g C) = sumrec_inr_ty g (ty_dsubst sigma C).
Proof.
  unfold sumrec_inr_ty; rewrite (ty_dsubst_subst C).
  apply ty_subst_ext; intros [|n]; reflexivity.
Qed.

(** * The statements of stability *)

Definition ds_wf_ctx phi Gamma := forall sigma,
  wf_ctx F (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma).
Definition ds_wf_ty phi Gamma (A : ty) := forall sigma,
  wf_ty F (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma) (ty_dsubst sigma A).
Definition ds_has_ty phi Gamma (t : tm) A := forall sigma,
  has_ty F (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma) (tm_dsubst sigma t)
    (ty_dsubst sigma A).
Definition ds_ty_eq phi Gamma (A A1 : ty) := forall sigma,
  ty_eq F (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma) (ty_dsubst sigma A)
    (ty_dsubst sigma A1).
Definition ds_tm_eq phi Gamma (t u : tm) A := forall sigma,
  tm_eq F (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma) (tm_dsubst sigma t)
    (tm_dsubst sigma u) (ty_dsubst sigma A).

(** * Stability under dimension substitutions

    Each rule's case: instantiate the hypothesis of each premise at [σ]
    and at [σ] lifted past a dimension binder, and each entailment at
    [σ]; reduce the images, and rewrite with the equations above, so
    that the images of the premises and of the conclusion meet; apply
    the rule, and close its premises with the hypotheses. *)

#[local] Hint Unfold ds_wf_ctx ds_wf_ty ds_has_ty ds_ty_eq ds_tm_eq : ds_motives.
#[local] Hint Rewrite (@ty_dsubst_ren F) (@tm_dsubst_ren F) ty_dsubst_dsubst1
  tm_dsubst_dsubst1 ty_dsubst_subst1 tm_dsubst_subst1 csubst_up_shift cshift_ctx_dsubst
  dshift_ctx_dsubst (csubst_ceq L) (csubst_cbot L) (csubst_cor L) tm_dsubst_com_pi
  ty_dsubst_sumrec_inl ty_dsubst_sumrec_inr : ds_eqs.
#[local] Hint Resolve in_ctx_dsubst : ds_hints.

Local Ltac dnorm :=
  repeat progress (cbn [List.map ty_dsubst tm_dsubst] in *; autorewrite with ds_eqs in *).

Local Ltac dcase R :=
  intros; autounfold with ds_motives in *;
  let sigma := fresh "sigma" in intros sigma;
  repeat match goal with
  | IH : forall s : nat -> _, _ |- _ => generalize (IH sigma) (IH (dup sigma)); clear IH
  | H : _ |- _ => generalize (entails_subst L _ _ H sigma); clear H
  end;
  intros; dnorm; eapply R; eauto with ds_hints.

Theorem judg_dsubst :
  (forall phi Gamma, wf_ctx F phi Gamma -> ds_wf_ctx phi Gamma) /\
  (forall phi Gamma A, wf_ty F phi Gamma A -> ds_wf_ty phi Gamma A) /\
  (forall phi Gamma t A, has_ty F phi Gamma t A -> ds_has_ty phi Gamma t A) /\
  (forall phi Gamma A B, ty_eq F phi Gamma A B -> ds_ty_eq phi Gamma A B) /\
  (forall phi Gamma t u A, tm_eq F phi Gamma t u A -> ds_tm_eq phi Gamma t u A).
Proof.
  apply judg_mut; [>
    dcase C_nil | dcase C_cons |
    dcase W_bool | dcase W_pi | dcase W_U | dcase W_El | dcase W_sum |
    dcase T_var | dcase T_true | dcase T_false | dcase T_if | dcase T_lam |
    dcase T_app | dcase T_com | dcase T_abort | dcase T_split | dcase T_conv |
    dcase T_cU | dcase T_cbool | dcase T_cpi | dcase T_clift | dcase T_inl |
    dcase T_inr | dcase T_sumrec | dcase T_csum |
    dcase TE_refl | dcase TE_sym | dcase TE_trans | dcase TE_pi | dcase TE_absurd |
    dcase TE_split | dcase TE_El | dcase TE_El_U | dcase TE_El_bool | dcase TE_El_pi |
    dcase TE_El_lift | dcase TE_sum | dcase TE_El_sum |
    dcase E_refl | dcase E_sym | dcase E_trans | dcase E_conv | dcase E_if |
    dcase E_lam | dcase E_app | dcase E_com | dcase E_split | dcase E_cpi |
    dcase E_clift | dcase E_inl | dcase E_inr | dcase E_sumrec | dcase E_csum |
    dcase E_if_true | dcase E_if_false | dcase E_sumrec_inl | dcase E_sumrec_inr |
    dcase E_app_beta | dcase E_lam_eta | dcase E_com_refl | dcase E_com_tube |
    dcase E_com_true | dcase E_com_false | dcase E_com_inl | dcase E_com_inr |
    dcase E_com_pi | dcase E_lift_U | dcase E_lift_bool | dcase E_lift_pi |
    dcase E_lift_sum | dcase E_absurd | dcase E_split_l | dcase E_split_r |
    dcase E_split_eta ].
Qed.

(** A context stays well formed past a dimension binder: the second
    hypothesis of the renaming. *)
Corollary wf_ctx_dshift : IndexRen.dshift_stable (F := F).
Proof. intros phi Delta H; exact (proj1 judg_dsubst _ _ H dshift). Qed.

End DimStability.

End IndexDim.
