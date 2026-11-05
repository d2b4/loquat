(** The semantic judgments of C4's completeness model under
    cofibration hypotheses (C4's Norm, part (n3d8c),
    docs/plans/c4-norm.md): types equal at a level chosen, at each
    stage, before the related substitutions, and terms related at the
    substituted type; their rules of equivalence and conversion, under
    stronger hypotheses; the empty and the extended context; and the
    rule of variables. A valid context and a type equality choose
    their levels once, before the stages and the related
    substitutions. Part (n3d8g7c5b2b2b) adds the Kan clause at the
    values of a term's instances ([csem_kan]), which the semantic rules
    of the codes take.

    Source: Written here, following C3's NbeSemJudg.v and NbeSemVar.v
    (CartesianCircle), their judgments and rules named above, and McTT
    (theories/Core/Completeness/LogicalRelation/Definitions.v at
    2643df3, MIT), [rel_exp_under_ctx], whose level is chosen before
    the related environments. Departures: C3's types are equal at no
    level; C4's are equal at a level chosen before the stages that
    satisfy the hypotheses, since the relation at [Π] (NbePer.v) asks
    one level at every shifted stage. So a valid context is a
    fixpoint choosing each type's level likewise, as McTT's
    [per_ctx_env], and gives the validity of NbeSubst.v at each such
    stage ([csem_ctx_csctx]). Terms are related at the substituted
    type by [cper], at no level, since a relation at a closure does
    not depend on its derivation's level ([cper_iff]). Cumulativity is
    the choice of a larger level ([cteq_cumu]). C3's completeness from
    semantic equality is in NbeSemComplete.v.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Instances, CartesianInterval.InstanceLaws,
    CartesianInterval.Stability, CartesianUniverses.NbeSubstWk,
    CartesianUniverses.SubstLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.CartesianInterval Require Instances InstanceLaws Stability.
From Loquat.CartesianUniverses Require Export NbeSubstWk.
From Loquat.CartesianUniverses Require Import SubstLaws.
Import ListNotations.

(** * Semantic judgments *)

(** [Γ] is valid under [φ]: each type, substituted by related
    substitutions of the context before it at a stage that satisfies
    [φ], gives equal closures at a level chosen before the stages. *)
Fixpoint csem_ctx (phi : list cof) (Gamma : list ty) : Prop :=
  match Gamma with
  | nil => True
  | A :: Gamma =>
      csem_ctx phi Gamma /\
      exists l, forall delta tau rho tau' rho', Instances.sat delta phi -> cereg rho -> cereg rho' ->
        csub_per Gamma delta tau rho tau' rho' ->
        cteq l (ty_subst tau A) rho delta (ty_subst tau' A) rho' delta
  end.

(** [A] and [B] are equal at [Γ] under [φ], at a level chosen before
    the stages that satisfy [φ] and the related substitutions. *)
Definition csem_ty_eq (phi : list cof) (Gamma : list ty) (A B : ty) : Prop :=
  csem_ctx phi Gamma /\
  exists l, forall delta tau rho tau' rho', Instances.sat delta phi -> cereg rho -> cereg rho' ->
    csub_per Gamma delta tau rho tau' rho' ->
    cteq l (ty_subst tau A) rho delta (ty_subst tau' B) rho' delta.

(** [A] and [B] are equal at [Γ] under [φ] at the level [l]: the second
    part of [csem_ty_eq] at that level. *)
Definition csem_ty_lvl (phi : list cof) (Gamma : list ty) (l : nat) (A B : ty) : Prop :=
  forall delta tau rho tau' rho', Instances.sat delta phi -> cereg rho -> cereg rho' ->
    csub_per Gamma delta tau rho tau' rho' ->
    cteq l (ty_subst tau A) rho delta (ty_subst tau' B) rho' delta.

Definition csem_wf_ty (phi : list cof) (Gamma : list ty) (A : ty) : Prop :=
  csem_ty_eq phi Gamma A A.

Definition csem_tm_eq (phi : list cof) (Gamma : list ty) (t u : tm) (A : ty) : Prop :=
  csem_wf_ty phi Gamma A /\
  forall delta tau rho tau' rho', Instances.sat delta phi -> cereg rho -> cereg rho' ->
    csub_per Gamma delta tau rho tau' rho' ->
    cper (ty_subst tau A) rho delta (ceval (tm_subst tau t) rho delta)
      (ceval (tm_subst tau' u) rho' delta).

Definition csem_has_ty (phi : list cof) (Gamma : list ty) (t : tm) (A : ty) : Prop :=
  csem_tm_eq phi Gamma t t A.

(** [csem_kan phi Gamma l t]: the Kan clause at the level [l] ([ukel],
    NbeKanClause.v) holds of the value of the instance of [t] under
    each substitution related by [Gamma], at each stage that satisfies
    [phi]. The semantic rules of the codes take it as a hypothesis,
    since the relation at a universe asks it ([urel], NbePer.v), and
    the fundamental lemma is to discharge it; a code with parts reads
    the clause of its parts, which only related environments give (the
    decision of 2026-11-05 on where the clause is asked). *)
Definition csem_kan (phi : list cof) (Gamma : list ty) (l : nat) (t : tm) : Prop :=
  forall delta tau rho tau' rho', Instances.sat delta phi -> cereg rho -> cereg rho' ->
    csub_per Gamma delta tau rho tau' rho' -> ukel (teq l) (ceval (tm_subst tau t) rho delta).

(** * Contexts *)

(** A valid context is valid for related substitutions at each stage
    that satisfies its hypotheses. *)
Lemma csem_ctx_csctx phi Gamma delta : csem_ctx phi Gamma -> Instances.sat delta phi ->
  csctx Gamma delta.
Proof.
  induction Gamma as [| A Gamma IH]; intros HG Hs; [exact I |].
  destruct HG as (HG & l & HA); split; [exact (IH HG Hs) |].
  exists l; intros tau rho tau' rho'; apply HA, Hs.
Qed.

Lemma csem_ctx_nil phi : csem_ctx phi [].
Proof. exact I. Qed.

Lemma csem_ctx_cons phi Gamma A :
  csem_ctx phi Gamma -> csem_wf_ty phi Gamma A -> csem_ctx phi (A :: Gamma).
Proof. intros HG (_ & HA); split; [exact HG | exact HA]. Qed.

(** * Equivalence and conversion *)

Lemma csem_ty_sym phi Gamma A B : csem_ty_eq phi Gamma A B -> csem_ty_eq phi Gamma B A.
Proof.
  intros (HG & l & H); split; [exact HG |]; exists l; intros delta tau rho tau' rho' Hs Gr Gr' E.
  apply (cteq_sym _ _ _ _ _ _ _ Gr' Gr), H;
    [exact Hs | exact Gr' | exact Gr | apply csub_per_sym; [exact (csem_ctx_csctx _ _ _ HG Hs) | ..]];
    assumption.
Qed.

Lemma csem_ty_trans phi Gamma A B C :
  csem_ty_eq phi Gamma A B -> csem_ty_eq phi Gamma B C -> csem_ty_eq phi Gamma A C.
Proof.
  intros (HG & l & H) (_ & l' & H'); split; [exact HG |].
  exists (max l l'); intros delta tau rho tau' rho' Hs Gr Gr' E.
  apply (cteq_trans _ _ _ _ (ty_subst tau' B) rho' delta _ _ _ Gr Gr' Gr').
  - exact (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_l l l') (H _ _ _ _ _ Hs Gr Gr' E)).
  - apply (cteq_cumu l'); [apply Nat.le_max_r |].
    apply H'; [exact Hs | exact Gr' | exact Gr' |
      apply (csub_per_refl_r _ _ tau rho); [exact (csem_ctx_csctx _ _ _ HG Hs) | ..]]; assumption.
Qed.

Lemma csem_ty_wf_l phi Gamma A B : csem_ty_eq phi Gamma A B -> csem_wf_ty phi Gamma A.
Proof. intros H; eapply csem_ty_trans; [exact H | apply csem_ty_sym, H]. Qed.

Lemma csem_ty_wf_r phi Gamma A B : csem_ty_eq phi Gamma A B -> csem_wf_ty phi Gamma B.
Proof. intros H; eapply csem_ty_trans; [apply csem_ty_sym, H | exact H]. Qed.

(** The type of an equation, read under the right pair, equals it read
    under the left. *)
Lemma csem_wf_lr phi Gamma A delta tau rho tau' rho' : csem_wf_ty phi Gamma A ->
  Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  exists l, cteq l (ty_subst tau' A) rho' delta (ty_subst tau A) rho delta.
Proof.
  intros (HG & l & H) Hs Gr Gr' E; exists l.
  apply H; [exact Hs | exact Gr' | exact Gr | apply csub_per_sym; [exact (csem_ctx_csctx _ _ _ HG Hs) | ..]];
    assumption.
Qed.

Lemma csem_tm_sym phi Gamma t u A : csem_tm_eq phi Gamma t u A -> csem_tm_eq phi Gamma u t A.
Proof.
  intros (HA & H); split; [exact HA |]; intros delta tau rho tau' rho' Hs Gr Gr' E.
  destruct (csem_wf_lr _ _ _ _ _ _ _ _ HA Hs Gr Gr' E) as (l & T).
  apply (cper_sym _ _ _ _ _ Gr), (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gr' Gr T)), H;
    [exact Hs | exact Gr' | exact Gr |
     apply csub_per_sym; [exact (csem_ctx_csctx _ _ _ (proj1 HA) Hs) | ..]]; assumption.
Qed.

Lemma csem_tm_trans phi Gamma t u v A :
  csem_tm_eq phi Gamma t u A -> csem_tm_eq phi Gamma u v A -> csem_tm_eq phi Gamma t v A.
Proof.
  intros (HA & H) (_ & H'); split; [exact HA |]; intros delta tau rho tau' rho' Hs Gr Gr' E.
  destruct (csem_wf_lr _ _ _ _ _ _ _ _ HA Hs Gr Gr' E) as (l & T).
  apply (cper_trans _ _ _ _ _ _ Gr (H _ _ _ _ _ Hs Gr Gr' E)).
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gr' Gr T)), H';
    [exact Hs | exact Gr' | exact Gr' |
     apply (csub_per_refl_r _ _ tau rho); [exact (csem_ctx_csctx _ _ _ (proj1 HA) Hs) | ..]];
    assumption.
Qed.

Lemma csem_tm_conv phi Gamma t u A B :
  csem_tm_eq phi Gamma t u A -> csem_ty_eq phi Gamma A B -> csem_tm_eq phi Gamma t u B.
Proof.
  intros (HA & H) HB; split; [apply (csem_ty_wf_r _ _ _ _ HB) |].
  intros delta tau rho tau' rho' Hs Gr Gr' E.
  destruct HB as (HG & l & Hl).
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gr Gr
           (Hl _ _ _ _ _ Hs Gr Gr (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hs) Gr Gr' E)))), H;
    assumption.
Qed.

(** * Stronger hypotheses *)

(** A judgment under hypotheses holds under any that entail them. *)
Lemma csem_ctx_le psi phi Gamma :
  Stability.cof_le psi phi -> csem_ctx phi Gamma -> csem_ctx psi Gamma.
Proof.
  intros Hle; induction Gamma as [| A Gamma IH]; intros HG; [exact I |].
  destruct HG as (HG & l & HA); split; [exact (IH HG) |].
  exists l; intros delta tau rho tau' rho' Hs; exact (HA _ _ _ _ _ (InstanceLaws.sat_cof_le _ _ _ Hle Hs)).
Qed.

Lemma csem_ty_le psi phi Gamma A B :
  Stability.cof_le psi phi -> csem_ty_eq phi Gamma A B -> csem_ty_eq psi Gamma A B.
Proof.
  intros Hle (HG & l & H); split; [exact (csem_ctx_le _ _ _ Hle HG) |].
  exists l; intros delta tau rho tau' rho' Hs; exact (H _ _ _ _ _ (InstanceLaws.sat_cof_le _ _ _ Hle Hs)).
Qed.

Lemma csem_tm_le psi phi Gamma t u A :
  Stability.cof_le psi phi -> csem_tm_eq phi Gamma t u A -> csem_tm_eq psi Gamma t u A.
Proof.
  intros Hle (HA & H); split; [exact (csem_ty_le _ _ _ _ _ Hle HA) |].
  intros delta tau rho tau' rho' Hs; exact (H _ _ _ _ _ (InstanceLaws.sat_cof_le _ _ _ Hle Hs)).
Qed.

(** * Variables *)

(** The variable [n] of [Γ], under related substitutions, is related
    at its type. *)
Lemma csub_per_var Gamma n A delta : in_ctx Gamma n A ->
  forall tau rho tau' rho', csub_per Gamma delta tau rho tau' rho' ->
    cper (ty_subst tau A) rho delta (ceval (tau n) rho delta) (ceval (tau' n) rho' delta).
Proof.
  induction 1 as [Gamma A | Gamma A B n _ IH]; intros tau rho tau' rho' (H & HA);
    rewrite ty_subst_ren.
  - exact HA.
  - exact (IH _ _ _ _ H).
Qed.

(** The type of the variable [n] of a valid [Γ], under related
    substitutions, is equal at the level the context chose for it. *)
Lemma csem_ctx_var phi Gamma n A : in_ctx Gamma n A -> csem_ctx phi Gamma ->
  exists l, forall delta tau rho tau' rho', Instances.sat delta phi -> cereg rho -> cereg rho' ->
    csub_per Gamma delta tau rho tau' rho' ->
    cteq l (ty_subst tau A) rho delta (ty_subst tau' A) rho' delta.
Proof.
  induction 1 as [Gamma A | Gamma A B n _ IH]; intros (HG & l & HA).
  - exists l; intros delta tau rho tau' rho' Hs G G' (H & _); rewrite !ty_subst_ren.
    exact (HA _ _ _ _ _ Hs G G' H).
  - destruct (IH HG) as (l' & HA'); exists l'; intros delta tau rho tau' rho' Hs G G' (H & _).
    rewrite !ty_subst_ren; exact (HA' _ _ _ _ _ Hs G G' H).
Qed.

Theorem csem_var phi Gamma n A : csem_ctx phi Gamma -> in_ctx Gamma n A ->
  csem_has_ty phi Gamma (var n) A.
Proof.
  intros HG Hn.
  split; [split; [exact HG | exact (csem_ctx_var _ _ _ _ Hn HG)] |].
  intros delta tau rho tau' rho' Hs G G' H; exact (csub_per_var _ _ _ _ Hn _ _ _ _ H).
Qed.

(** * Examples *)

(** [bool] is a type in the empty context. *)
Example csem_wf_bool_nil : csem_wf_ty [] [] TBool.
Proof.
  split; [apply csem_ctx_nil |]; exists 0; intros delta tau rho tau' rho' _ G G' _.
  exists bool_rel; apply teq_bool; intros c c'; reflexivity.
Qed.
