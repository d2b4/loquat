(** The semantic judgments of C3's completeness model under
    cofibration hypotheses, their rules of equivalence and conversion,
    the environment of a context, which is related to itself at a valid
    context, and completeness from semantic equality: semantically equal
    terms, and types, normalize alike.

    Source: Written here, following C2's NbeSemJudg.v (CartesianGlue),
    with reflection's neutral reading neither [base] nor [loop]
    (NbeGlue.v), and through it C1c's NbeSemJudg.v (CartesianPiSigma),
    unchanged but for its imports. C1c's file follows Abel, Normalization by
    Evaluation: Dependent Types and Impredicativity, habilitation
    thesis, LMU München: §4.4 (p. 46), the semantic judgments [Γ ⊨ T]
    and [Γ ⊨ t = t' : T] over related environments, here over related
    substitutions and environments (NbeSubst.v); §4.5 (p. 48), the
    environment of reflected variables related to itself and
    completeness from the soundness of term equality. Departures:
    - A judgment holds at each stage that satisfies its cofibration
      hypotheses; a stage that satisfies none, as under [0 = 1], asks
      nothing.
    - The environments are regular, as the model's laws ask.
    - A judgment is closed under substitution, as the validity of
      LogRel-Coq's logical relation is (NbeSubst.v): it relates [t[τ]]
      under [ρ] to [u[τ']] under [ρ'] at [A[τ]] under [ρ]. Completeness
      takes the identity substitution.
    - Normalization is by a fuel, so completeness gives a fuel at which
      each side reads back to the common normal form.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianInterval.Instances, CartesianInterval.InstanceLaws,
    CartesianInterval.Stability,
    CartesianCircle.NbeReify,
    CartesianCircle.NbeSubst, CartesianCircle.SubstLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances InstanceLaws Stability.
From Loquat.CartesianCircle Require Export NbeReify NbeSubst.
From Loquat.CartesianCircle Require Import SubstLaws.
Import ListNotations.

(** * Semantic judgments *)

(** [Γ] is valid at each stage that satisfies [φ]. *)
Definition csem_ctx (phi : list cof) (Gamma : list ty) : Prop :=
  forall delta, Instances.sat delta phi -> csctx Gamma delta.

Definition csem_ty_eq (phi : list cof) (Gamma : list ty) (A B : ty) : Prop :=
  csem_ctx phi Gamma /\
  forall delta tau rho tau' rho', Instances.sat delta phi -> cereg rho -> cereg rho' ->
    csub_per Gamma delta tau rho tau' rho' ->
    cteq (ty_subst tau A) rho delta (ty_subst tau' B) rho' delta.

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

(** [bool] is a type in the empty context. *)
Example csem_wf_bool_nil : csem_wf_ty [] [] TBool.
Proof. split; [intros delta _; exact I | intros; exact I]. Qed.

(** * Equivalence and conversion *)

Lemma csem_ty_sym phi Gamma A B : csem_ty_eq phi Gamma A B -> csem_ty_eq phi Gamma B A.
Proof.
  intros (HG & H); split; [exact HG |]; intros delta tau rho tau' rho' Hs Gr Gr' E.
  apply cteq_sym, H; [exact Hs | exact Gr' | exact Gr | apply csub_per_sym; [apply HG, Hs | ..]];
    assumption.
Qed.

Lemma csem_ty_trans phi Gamma A B C :
  csem_ty_eq phi Gamma A B -> csem_ty_eq phi Gamma B C -> csem_ty_eq phi Gamma A C.
Proof.
  intros (HG & H) (_ & H'); split; [exact HG |]; intros delta tau rho tau' rho' Hs Gr Gr' E.
  eapply cteq_trans; [apply H; eassumption |].
  apply H'; [exact Hs | exact Gr' | exact Gr' |
    apply (csub_per_refl_r _ _ tau rho); [apply HG, Hs | ..]]; assumption.
Qed.

Lemma csem_ty_wf_l phi Gamma A B : csem_ty_eq phi Gamma A B -> csem_wf_ty phi Gamma A.
Proof. intros H; eapply csem_ty_trans; [exact H | apply csem_ty_sym, H]. Qed.

Lemma csem_ty_wf_r phi Gamma A B : csem_ty_eq phi Gamma A B -> csem_wf_ty phi Gamma B.
Proof. intros H; eapply csem_ty_trans; [apply csem_ty_sym, H | exact H]. Qed.

(** The type of an equation, read under the right pair, equals it read
    under the left. *)
Lemma csem_wf_lr phi Gamma A delta tau rho tau' rho' : csem_wf_ty phi Gamma A ->
  Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  cteq (ty_subst tau' A) rho' delta (ty_subst tau A) rho delta.
Proof.
  intros (HG & H) Hs Gr Gr' E.
  apply H; [exact Hs | exact Gr' | exact Gr | apply csub_per_sym; [apply HG, Hs | ..]];
    assumption.
Qed.

Lemma csem_tm_sym phi Gamma t u A : csem_tm_eq phi Gamma t u A -> csem_tm_eq phi Gamma u t A.
Proof.
  intros (HA & H); split; [exact HA |]; intros delta tau rho tau' rho' Hs Gr Gr' E.
  pose proof (csem_wf_lr _ _ _ _ _ _ _ _ HA Hs Gr Gr' E) as T.
  apply (cper_teq _ _ _ _ _ _ _ _ T), (cper_sym _ _ _ _ _ _ _ _ T), H;
    [exact Hs | exact Gr' | exact Gr | apply csub_per_sym; [apply (proj1 HA), Hs | ..]];
    assumption.
Qed.

Lemma csem_tm_trans phi Gamma t u v A :
  csem_tm_eq phi Gamma t u A -> csem_tm_eq phi Gamma u v A -> csem_tm_eq phi Gamma t v A.
Proof.
  intros (HA & H) (_ & H'); split; [exact HA |]; intros delta tau rho tau' rho' Hs Gr Gr' E.
  pose proof (csem_wf_lr _ _ _ _ _ _ _ _ HA Hs Gr Gr' E) as T.
  eapply (cper_trans _ _ _ _ _ _ _ _ _ (cteq_sym _ _ _ _ _ _ T)); [apply H; eassumption |].
  apply (cper_teq _ _ _ _ _ _ _ _ T), H';
    [exact Hs | exact Gr' | exact Gr' |
     apply (csub_per_refl_r _ _ tau rho); [apply (proj1 HA), Hs | ..]]; assumption.
Qed.

Lemma csem_tm_conv phi Gamma t u A B :
  csem_tm_eq phi Gamma t u A -> csem_ty_eq phi Gamma A B -> csem_tm_eq phi Gamma t u B.
Proof.
  intros (HA & H) HB; split; [apply (csem_ty_wf_r _ _ _ _ HB) |].
  intros delta tau rho tau' rho' Hs Gr Gr' E.
  apply (cper_teq _ _ _ _ _ _ _ _ (proj2 HB _ _ _ _ _ Hs Gr Gr
                                     (csub_per_refl_l _ _ _ _ _ _ (proj1 HA _ Hs) Gr Gr' E))), H;
    assumption.
Qed.

(** * Stronger hypotheses *)

(** A judgment under hypotheses holds under any that entail them. *)
Lemma csem_ctx_le psi phi Gamma :
  Stability.cof_le psi phi -> csem_ctx phi Gamma -> csem_ctx psi Gamma.
Proof. intros Hle H delta Hs; exact (H _ (InstanceLaws.sat_cof_le _ _ _ Hle Hs)). Qed.

Lemma csem_ty_le psi phi Gamma A B :
  Stability.cof_le psi phi -> csem_ty_eq phi Gamma A B -> csem_ty_eq psi Gamma A B.
Proof.
  intros Hle (HG & H); split; [exact (csem_ctx_le _ _ _ Hle HG) |].
  intros delta tau rho tau' rho' Hs; exact (H _ _ _ _ _ (InstanceLaws.sat_cof_le _ _ _ Hle Hs)).
Qed.

Lemma csem_tm_le psi phi Gamma t u A :
  Stability.cof_le psi phi -> csem_tm_eq phi Gamma t u A -> csem_tm_eq psi Gamma t u A.
Proof.
  intros Hle (HA & H); split; [exact (csem_ty_le _ _ _ _ _ Hle HA) |].
  intros delta tau rho tau' rho' Hs; exact (H _ _ _ _ _ (InstanceLaws.sat_cof_le _ _ _ Hle Hs)).
Qed.

(** * The environment of a context *)

(** A value environment, constant in the fuel. *)
Definition cconst (rho : nat -> val) : cenv := fun k _ => rho k.

Lemma erel_env Gamma : forall xi, erel (env Gamma xi) (env Gamma xi).
Proof.
  induction Gamma as [| A Gamma IH]; intros xi k.
  - intros sigma sigma' _; reflexivity.
  - destruct k as [| k]; [apply vrel_reflect; [apply IH | apply seq_refl] | apply IH].
Qed.

Lemma cereg_cconst rho : erel rho rho -> cereg (cconst rho).
Proof. intros H k; split; [intros m m' _; apply vle_refl | intros m; apply H]. Qed.

(** The variables of a context, reflected at their types, are related
    to themselves at a context valid at the identity stage. *)
Theorem cenv_per_env Gamma : cctx Gamma dvar ->
  forall xi, cenv_per Gamma dvar (cconst (env Gamma xi)) (cconst (env Gamma xi)).
Proof.
  induction Gamma as [| A Gamma IH]; intros HG xi; [exact I |].
  destruct HG as (HG & HA).
  pose proof (IH HG (fun k => xi (S k))) as E.
  assert (Gr : cereg (cconst (env Gamma (fun k => xi (S k))))) by apply cereg_cconst, erel_env.
  assert (Rc : creg (fun _ : nat => vreflect A (env Gamma (fun k => xi (S k))) dvar (var (xi 0))))
    by (apply (cereg_cconst _ (erel_env (A :: Gamma) xi) 0)).
  split; [exact E |].
  apply (crefl A); [exact Gr | exact (HA _ _ Gr Gr E) | exact Rc | exact Rc |].
  intros sigma; left; exists (var (xi 0)).
  assert (C : cneu A (cenv_shift sigma (cconst (env Gamma (fun k => xi (S k))))) (dcomp sigma dvar)
                (fun _ : nat => vreflect A (env Gamma (fun k => xi (S k))) dvar (var (xi 0)))
                sigma (var (xi 0))).
  { exists A, (cenv_shift sigma (cconst (env Gamma (fun k => xi (S k))))), (dcomp sigma dvar).
    split; [apply cereg_shift, Gr |].
    split; [exact (cteq_shift _ _ _ _ _ _ sigma Gr Gr (HA _ _ Gr Gr E)) |].
    exact (rcof_refl _). }
  split; [intros [He | He]; discriminate |]; split; [intros [He | (? & He)]; discriminate |]; split; exact C.
Qed.

(** * Completeness from semantic equality *)

(** The identity substitution, under the environment of a valid
    context, is related to itself. *)
Lemma csub_per_env Gamma : csctx Gamma dvar ->
  csub_per Gamma dvar var (cconst (env Gamma (fun k => k))) var (cconst (env Gamma (fun k => k))).
Proof.
  intros HG.
  assert (Gr : cereg (cconst (env Gamma (fun k => k)))) by apply cereg_cconst, erel_env.
  exact (csub_per_cenv _ _ _ _ Gr Gr (fun k => k) (cenv_per_env _ (csctx_cctx _ _ HG) _)).
Qed.

Theorem csem_complete Gamma t u A : csem_tm_eq [] Gamma t u A ->
  exists v, (exists n, norm n Gamma A t = Some v) /\ (exists n, norm n Gamma A u = Some v).
Proof.
  intros ((HG & HA) & H).
  set (rho := cconst (env Gamma (fun k => k))).
  assert (Hs : Instances.sat dvar []) by apply Instances.sat_nil.
  assert (Gr : cereg rho) by apply cereg_cconst, erel_env.
  pose proof (csub_per_env _ (HG _ Hs)) as E.
  pose proof (HA _ _ _ _ _ Hs Gr Gr E) as T; pose proof (H _ _ _ _ _ Hs Gr Gr E) as R.
  rewrite ty_subst_id in T, R; rewrite !tm_subst_id in R.
  destruct (crb_rel A rho dvar A rho dvar (ceval t rho dvar) (ceval u rho dvar) Gr Gr T R)
    as (v & (n & Hn) & (n' & Hn')).
  exists v; split; [exists n; exact Hn | exists n'; exact Hn'].
Qed.

Theorem csem_complete_ty Gamma A B : csem_ty_eq [] Gamma A B ->
  exists T, (exists n, normty n Gamma A = Some T) /\ (exists n, normty n Gamma B = Some T).
Proof.
  intros (HG & H).
  set (rho := cconst (env Gamma (fun k => k))).
  assert (Hs : Instances.sat dvar []) by apply Instances.sat_nil.
  assert (Gr : cereg rho) by apply cereg_cconst, erel_env.
  pose proof (H _ _ _ _ _ Hs Gr Gr (csub_per_env _ (HG _ Hs))) as T.
  rewrite !ty_subst_id in T.
  destruct (crbty_rel A rho dvar B rho dvar Gr Gr T) as (T' & (n & Hn) & (n' & Hn')).
  exists T'; split; [exists n; exact Hn | exists n'; exact Hn'].
Qed.
