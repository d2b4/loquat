(** Guarded semantic judgments of C5's completeness model: the
    judgments of NbeSemJudg.v at a context [P :: Γ] whose head, under
    each substitution, is related to the term [k] at every later stage
    where the cofibration [a] holds ([cguard]). [idJ] at a pair
    evaluates [idJ_pair] with the pair's path as the variable of such a
    context, constant at [a0] where the pair's cofibration holds
    (Typing.v's [T_idpair]), and [idJ_pair]'s typing uses that
    constancy (TransportTyping.v's [has_ty_idJ_pair]); judgments over
    every related substitution cannot state it (decisions.md,
    2026-11-14). Here: the definitions; guarded substitutions at later stages,
    reversed, and under a dimension binder; the guard as an equation of
    the head ([cgsem_head]); and the guarded substitutions that cons a
    term constant where [a] holds ([cgsub_scons]). NbeSemGuardEquiv.v
    has the judgments' rules of equivalence and conversion. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemJudg.v for the
    judgments and their rules, restated over guarded substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeCsemSubst.
From Loquat.CartesianTarget Require Import NbeKanLine SubstLaws.
Import ListNotations.

(** * Guarded substitutions *)

(** [τ] under [ρ] is guarded by [a] and [k] at [δ]: at each later stage
    where [a] holds, [τ] is related at [P :: Γ] to the substitution
    whose head is [k] and whose tail is [τ]'s. *)
Definition cguard (Gamma : list ty) (P : ty) (a : cof) (k : tm) (delta : stage)
  (tau : nat -> tm) (rho : cenv) : Prop :=
  forall sigma, csat (dcomp sigma delta) [a] ->
    csub_per (P :: Gamma) (dcomp sigma delta) tau (cenv_shift sigma rho)
      (scons (tm_subst (stl tau) k) (stl tau)) (cenv_shift sigma rho).

(** Substitutions related at [P :: Γ], each guarded. *)
Definition cgsub Gamma P a k delta tau rho tau' rho' : Prop :=
  csub_per (P :: Gamma) delta tau rho tau' rho' /\
  cguard Gamma P a k delta tau rho /\ cguard Gamma P a k delta tau' rho'.

(** * Guarded judgments *)

Definition cgsem_ty_eq phi Gamma P a k (A B : ty) : Prop :=
  csem_ctx phi (P :: Gamma) /\
  exists l, forall delta tau rho tau' rho', csat delta phi -> cereg rho -> cereg rho' ->
    cgsub Gamma P a k delta tau rho tau' rho' ->
    cteq l (ty_subst tau A) rho delta (ty_subst tau' B) rho' delta.

Definition cgsem_tm_eq phi Gamma P a k (t u : tm) (A : ty) : Prop :=
  cgsem_ty_eq phi Gamma P a k A A /\
  forall delta tau rho tau' rho', csat delta phi -> cereg rho -> cereg rho' ->
    cgsub Gamma P a k delta tau rho tau' rho' ->
    cper (ty_subst tau A) rho delta (ceval (tm_subst tau t) rho delta)
      (ceval (tm_subst tau' u) rho' delta).

(** * Later stages and symmetry *)

Lemma cguard_shift Gamma P a k delta tau rho s : cereg rho ->
  cguard Gamma P a k delta tau rho -> cguard Gamma P a k (dcomp s delta) tau (cenv_shift s rho).
Proof.
  intros G H sigma Hs.
  assert (Q : seq (dcomp (dcomp sigma s) delta) (dcomp sigma (dcomp s delta))) by apply dcomp_assoc.
  assert (G1 : cereg (cenv_shift (dcomp sigma s) rho)) by (apply cereg_shift, G).
  assert (G2 : cereg (cenv_shift sigma (cenv_shift s rho))) by (apply cereg_shift, cereg_shift, G).
  assert (E : ceenv (cenv_shift (dcomp sigma s) rho) (cenv_shift sigma (cenv_shift s rho)))
    by (apply ceenv_sym, ceenv_shift_comp, G).
  exact (csub_per_ext _ _ _ _ _ _ _ _ _ G1 G2 G1 G2 E E Q
    (H _ (csat_seq _ _ _ (seq_sym _ _ Q) Hs))).
Qed.

Lemma cgsub_shift phi Gamma P a k delta tau rho tau' rho' sigma : csem_ctx phi (P :: Gamma) ->
  csat delta phi -> cereg rho -> cereg rho' -> cgsub Gamma P a k delta tau rho tau' rho' ->
  cgsub Gamma P a k (dcomp sigma delta) tau (cenv_shift sigma rho) tau' (cenv_shift sigma rho').
Proof.
  intros HG Hs G G' (E & K & K'); split; [exact (csem_shift _ _ _ _ _ _ _ _ HG Hs G G' E) |].
  split; apply cguard_shift; assumption.
Qed.

Lemma cgsub_sym phi Gamma P a k delta tau rho tau' rho' : csem_ctx phi (P :: Gamma) ->
  csat delta phi -> cereg rho -> cereg rho' -> cgsub Gamma P a k delta tau rho tau' rho' ->
  cgsub Gamma P a k delta tau' rho' tau rho.
Proof.
  intros HG Hs G G' (E & K & K'); split; [| split; assumption].
  exact (csub_per_sym _ _ (csem_ctx_csctx _ _ _ HG Hs) _ _ _ _ G G' E).
Qed.

Lemma cgsub_refl_l phi Gamma P a k delta tau rho tau' rho' : csem_ctx phi (P :: Gamma) ->
  csat delta phi -> cereg rho -> cereg rho' -> cgsub Gamma P a k delta tau rho tau' rho' ->
  cgsub Gamma P a k delta tau rho tau rho.
Proof.
  intros HG Hs G G' (E & K & K'); split; [| split; assumption].
  exact (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hs) G G' E).
Qed.

Lemma cgsub_refl_r phi Gamma P a k delta tau rho tau' rho' : csem_ctx phi (P :: Gamma) ->
  csat delta phi -> cereg rho -> cereg rho' -> cgsub Gamma P a k delta tau rho tau' rho' ->
  cgsub Gamma P a k delta tau' rho' tau' rho'.
Proof.
  intros HG Hs G G' (E & K & K'); split; [| split; assumption].
  exact (csub_per_refl_r _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hs) G G' E).
Qed.

(** * The guard *)

(** The guard at the stage itself. *)
Lemma cguard_here Gamma P a k delta tau rho : cereg rho -> cguard Gamma P a k delta tau rho ->
  csat delta [a] ->
  csub_per (P :: Gamma) delta tau rho (scons (tm_subst (stl tau) k) (stl tau)) rho.
Proof.
  intros G K Hs.
  assert (Q : seq (dcomp dvar delta) delta) by apply dcomp_id_l.
  assert (G1 : cereg (cenv_shift dvar rho)) by (apply cereg_shift, G).
  exact (csub_per_ext _ _ _ _ _ _ _ _ _ G1 G G1 G (ceenv_shift_dvar _ G) (ceenv_shift_dvar _ G) Q
    (K _ (csat_seq _ _ _ (seq_sym _ _ Q) Hs))).
Qed.

(** Where the guard's cofibration holds, the head is related to [k]:
    each side's head is related to [k] under its own guard, so [k]
    needs no typing of its own. *)
Theorem cgsem_head phi Gamma P a k : csem_ctx (a :: phi) (P :: Gamma) ->
  csem_wf_ty (a :: phi) Gamma P ->
  cgsem_tm_eq (a :: phi) Gamma P a k (var 0) (tm_ren S k) (ty_ren S P).
Proof.
  intros HG (_ & l & HP); split.
  { split; [exact HG |]; exists l; intros delta tau rho tau' rho' Hs G G' ((E & _) & _).
    rewrite !ty_subst_ren; exact (HP _ _ _ _ _ Hs G G' E). }
  intros delta tau rho tau' rho' Hs G G' ((E & H0) & _ & K').
  rewrite ty_subst_ren, tm_subst_ren; cbn [tm_subst].
  assert (Ha : csat delta [a]) by (apply csat_cons; [apply csat_nil | apply Hs; left; reflexivity]).
  destruct (cguard_here _ _ _ _ _ _ _ G' K' Ha) as (_ & Hh).
  exact (cper_trans _ _ _ _ _ _ G H0 (proj2 (cper_teq _ _ _ _ _ _ _ _ _ G G' (HP _ _ _ _ _ Hs G G' E)) Hh)).
Qed.

(** A term related at [P] and to [k] where [a] holds instantiates the
    head: the substitutions consing its instances are guarded. *)
Lemma cguard_scons phi Gamma P a k p delta tau rho : csem_ctx phi Gamma ->
  csem_tm_eq (a :: phi) Gamma p k P -> csat delta phi -> cereg rho ->
  csub_per Gamma delta tau rho tau rho ->
  cguard Gamma P a k delta (scons (tm_subst tau p) tau) rho.
Proof.
  intros HG Hp Hs G E sigma Ha.
  assert (Hs1 : csat (dcomp sigma delta) (a :: phi)).
  { apply csat_cons; [exact (csat_comp _ _ _ Hs) | apply Ha; left; reflexivity]. }
  pose proof (csem_shift _ _ _ _ _ _ _ sigma HG Hs G G E) as E1.
  split; [exact E1 |]; exact (proj2 Hp _ _ _ _ _ Hs1 (cereg_shift _ _ G) (cereg_shift _ _ G) E1).
Qed.

Lemma cgsub_scons phi Gamma P a k p p' delta tau rho tau' rho' :
  csem_tm_eq phi Gamma p p' P ->
  csem_tm_eq (a :: phi) Gamma p k P -> csem_tm_eq (a :: phi) Gamma p' k P ->
  csat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  cgsub Gamma P a k delta (scons (tm_subst tau p) tau) rho (scons (tm_subst tau' p') tau') rho'.
Proof.
  intros Hp Hk Hk' Hs G G' E; pose proof (proj1 (proj1 Hp)) as HG.
  pose proof (csem_ctx_csctx _ _ _ HG Hs) as HC.
  split; [split; [exact E | exact (proj2 Hp _ _ _ _ _ Hs G G' E)] |]; split.
  - exact (cguard_scons _ _ _ _ _ _ _ _ _ HG Hk Hs G (csub_per_refl_l _ _ _ _ _ _ HC G G' E)).
  - exact (cguard_scons _ _ _ _ _ _ _ _ _ HG Hk' Hs G' (csub_per_refl_r _ _ _ _ _ _ HC G G' E)).
Qed.

(** * Under a dimension binder *)

Lemma cguard_dlift Gamma P a k delta tau rho x : cereg rho -> cguard Gamma P a k delta tau rho ->
  cguard (dshift_ctx Gamma) (ty_dshift P) (cshift a) (tm_dshift k) (dscons x delta) (dlift tau) rho.
Proof.
  intros G K sigma Hs.
  assert (Q : seq (dscons (dsubst sigma x) (dcomp sigma delta)) (dcomp sigma (dscons x delta)))
    by (intros [| n]; reflexivity).
  assert (Ha : csat (dcomp sigma delta) [a]).
  { apply csat_cons; [apply csat_nil |].
    pose proof (Hs _ (or_introl eq_refl)) as H; unfold cshift in H.
    exact (proj1 (CartesianInterval_Conj.Semantics.sat_csubst _ _ _) H). }
  assert (G1 : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  pose proof (csub_per_dlift _ _ _ _ _ _ (dsubst sigma x) G1 G1 (K _ Ha)) as H.
  pose proof (csub_per_ext _ _ _ _ _ _ _ _ _ G1 G1 G1 G1 (ceenv_refl _) (ceenv_refl _) Q H) as H'.
  refine (csub_per_sext _ _ _ _ _ _ _ _ (fun n => eq_refl) _ H').
  intros [| n]; [| reflexivity]; symmetry; apply tm_subst_dshift.
Qed.

Lemma cgsub_dlift Gamma P a k delta tau rho tau' rho' x : cereg rho -> cereg rho' ->
  cgsub Gamma P a k delta tau rho tau' rho' ->
  cgsub (dshift_ctx Gamma) (ty_dshift P) (cshift a) (tm_dshift k) (dscons x delta)
    (dlift tau) rho (dlift tau') rho'.
Proof.
  intros G G' (E & K & K'); split; [exact (csub_per_dlift (P :: Gamma) _ _ _ _ _ x G G' E) |].
  split; apply cguard_dlift; assumption.
Qed.

Lemma cgsub_line phi Gamma P a k delta tau rho tau' rho' : csem_ctx phi (P :: Gamma) ->
  csat delta phi -> cereg rho -> cereg rho' -> cgsub Gamma P a k delta tau rho tau' rho' ->
  forall sigma x, cgsub (dshift_ctx Gamma) (ty_dshift P) (cshift a) (tm_dshift k)
    (dscons x (dcomp sigma delta)) (dlift tau) (cenv_shift sigma rho) (dlift tau') (cenv_shift sigma rho').
Proof.
  intros HG Hs G G' E sigma x; apply cgsub_dlift; [apply cereg_shift, G | apply cereg_shift, G' |].
  exact (cgsub_shift _ _ _ _ _ _ _ _ _ _ _ HG Hs G G' E).
Qed.

(** * Examples *)

(** Under a boolean guarded by [true] where [⊤] holds, the variable
    equals [true]: over every related substitution it would not. *)
Example cgsem_head_true : cgsem_tm_eq [ctop] [] TBool ctop ttrue (var 0) ttrue TBool.
Proof.
  assert (H0 : csem_ctx [ctop] []) by apply csem_ctx_nil.
  exact (cgsem_head [] [] TBool ctop ttrue
    (csem_ctx_cons _ _ _ H0 (csem_bool _ _ H0)) (csem_bool _ _ H0)).
Qed.
