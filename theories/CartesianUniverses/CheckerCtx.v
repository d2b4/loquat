(** Contexts of closures for C4's checker.
    The checker reads types as closures of the completeness model
    (NbeCtx.v), not as syntax (decisions.md, 2026-11-07, part (e3c)):
    a context of closures has an environment of variables reflected at
    them ([senv]), as [cenv_ctx] (NbeSemComplete.v) has for a context of
    types, and a context of types related to it, type by type at every
    renaming, has its environment related to that one, so that the
    model's fundamental lemma relates a typed term to its reading at the
    closures. The head of a closure is CheckerHead.v. Part (e3d1a) of
    C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, for C4's model (NbePer.v's [teq_]), its
    environments after NbeSemComplete.v's [cenv_ctx] and [cenv_per_env],
    its unfolding after [teq_]'s constructors [teq_glue_r] and
    [teq_el_r], which unfold the right side of an equality.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Import Typing NbeSemComplete NbePerLeft GluingTieEval NbeRenLaws.
Import ListNotations.

(** * Closures and their contexts *)

(** A type closure: a type, an environment of computations and a
    stage. *)
Definition clo : Type := (ty * cenv * stage)%type.

(** The environment of a context of closures, its variable [k] named
    [ξ k] and reflected at its closure, whose environment is renamed
    into the names of the context before it, as [cenv_ctx] names the
    variables of a context of types. *)
Fixpoint senv (D : list clo) (xi : nat -> nat) : cenv :=
  match D with
  | [] => cenv_ctx [] xi
  | (A, rho, delta) :: D =>
      ccons (creflect A (cenv_ren (fun k => xi (S k)) rho) delta (var (xi 0)))
        (senv D (fun k => xi (S k)))
  end.

(** [A] at the context [Γ] is related to the closure [C]: equal to it
    at every renaming of the context's variables, at one level. *)
Definition crel_ty (Gamma : list ty) (A : ty) (C : clo) : Prop :=
  let '(B, rho, delta) := C in
  cereg rho /\ exists l, forall xi, cteq l A (cenv_ctx Gamma xi) dvar B (cenv_ren xi rho) delta.

(** A context of types related to one of closures, type by type, each
    at the context before it. *)
Fixpoint crel_ctx (Gamma : list ty) (D : list clo) : Prop :=
  match Gamma, D with
  | [], [] => True
  | A :: Gamma, C :: D => crel_ctx Gamma D /\ crel_ty Gamma A C
  | _, _ => False
  end.

(** A closure's environment is regular. *)
Definition clo_reg (C : clo) : Prop := let '(_, rho, _) := C in cereg rho.

(** The closures related to a context of types have regular
    environments. *)
Lemma crel_ctx_reg Gamma D : crel_ctx Gamma D -> Forall clo_reg D.
Proof.
  revert D; induction Gamma as [| A Gamma IH]; intros [| [[B rho] delta] D] H; try contradiction;
    constructor; [exact (proj1 (proj2 H)) | exact (IH _ (proj1 H))].
Qed.

(** The environment of closures with regular environments is regular. *)
Lemma cereg_senv_reg D : Forall clo_reg D -> forall xi, cereg (senv D xi).
Proof.
  induction D as [| [[A rho] delta] D IH]; intros HD xi; [apply cereg_cenv_ctx |].
  apply cereg_ccons; [apply creg_reflect, cereg_ren, (Forall_inv HD) | exact (IH (Forall_inv_tail HD) _)].
Qed.

(** The environment of the context of types is related to that of the
    closures, each variable reflected at its type and at its closure. *)
Theorem senv_per Gamma D : crel_ctx Gamma D ->
  forall xi, cenv_per Gamma dvar (cenv_ctx Gamma xi) (senv D xi).
Proof.
  revert D; induction Gamma as [| A Gamma IH]; intros [| [[B rho] delta] D] H xi; try contradiction.
  - exact I.
  - destruct H as (H & Gr & l & HA); split; [exact (IH _ H _) |].
    pose proof (cereg_cenv_ctx Gamma (fun k => xi (S k))) as GE.
    pose proof (cereg_ren (fun k => xi (S k)) _ Gr) as Gr'.
    change (cper A (cenv_ctx Gamma (fun k => xi (S k))) dvar
      (creflect A (cenv_ctx Gamma (fun k => xi (S k))) dvar (var (xi 0)))
      (creflect B (cenv_ren (fun k => xi (S k)) rho) delta (var (xi 0)))).
    exact (creflect_rel_lvl _ _ _ _ _ _ _ _ _ GE Gr' (nterm_var _)
      (cteq_cper _ _ _ _ _ _ _ GE Gr' (HA _))).
Qed.

Lemma csub_senv Gamma D : crel_ctx Gamma D ->
  forall xi, csub_per Gamma dvar var (cenv_ctx Gamma xi) var (senv D xi).
Proof.
  intros H xi.
  exact (csub_per_cenv _ _ _ _ (cereg_cenv_ctx _ _) (cereg_senv_reg _ (crel_ctx_reg _ _ H) _) (fun k => k) (senv_per _ _ H xi)).
Qed.

(** * Judgments at the closures *)

(** A valid type is equal to itself read at the context's closures. *)
Theorem crel_wf Gamma D T : wf_ty [] Gamma T -> crel_ctx Gamma D ->
  exists l, forall xi, cteq l T (cenv_ctx Gamma xi) dvar T (senv D xi) dvar.
Proof.
  intros HT H; destruct (csem_of_wf _ _ HT) as (_ & l & Hl); exists l; intros xi.
  pose proof (Hl _ _ _ _ _ (Instances.sat_nil dvar) (cereg_cenv_ctx _ _) (cereg_senv_reg _ (crel_ctx_reg _ _ H) _)
    (csub_senv _ _ H xi)) as D'.
  rewrite ty_subst_id in D'; exact D'.
Qed.

(** A typed term is related to itself read at the context's closures. *)
Theorem crel_has Gamma D t T : has_ty [] Gamma t T -> crel_ctx Gamma D ->
  forall xi, cper T (cenv_ctx Gamma xi) dvar (ceval t (cenv_ctx Gamma xi) dvar) (ceval t (senv D xi) dvar).
Proof.
  intros Ht H xi; pose proof (proj2 (csem_of_has _ _ _ Ht)) as Hs.
  pose proof (Hs _ _ _ _ _ (Instances.sat_nil dvar) (cereg_cenv_ctx _ _) (cereg_senv_reg _ (crel_ctx_reg _ _ H) _)
    (csub_senv _ _ H xi)) as P.
  rewrite ty_subst_id, tm_subst_id in P; exact P.
Qed.

(** * Renaming *)

(** The environment of a context of closures, renamed, is the one
    whose names are renamed. *)
Lemma senv_ren Gamma D : crel_ctx Gamma D ->
  forall xi zeta, ceenv (cenv_ren xi (senv D zeta)) (senv D (fun k => xi (zeta k))).
Proof.
  revert D; induction Gamma as [| A Gamma IH]; intros [| [[B rho] delta] D] H xi zeta; try contradiction.
  - exact (cenv_ctx_ren xi [] zeta).
  - destruct H as (H & Gr & _); intros [| k]; [| exact (IH _ H xi _ k)].
    eapply comp_eq_trans; [apply comp_eq_ren_reflect |].
    apply creflect_ext; [apply ceenv_ren_comp | apply seq_refl].
Qed.

(** A closure related to a type, at the identity renaming: its own
    environment, regular, against the type at the context's. *)
Lemma crel_ty_id Gamma T A rho delta : crel_ty Gamma T (A, rho, delta) ->
  cereg rho /\ exists l, cteq l T (cenv_ctx Gamma (fun k => k)) dvar A rho delta.
Proof.
  intros (Gr & l & HP); split; [exact Gr |]; exists l; pose proof (cereg_cenv_ctx Gamma (fun k => k)) as G0.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G0 (cereg_ren _ _ Gr) G0 Gr (fun k => comp_eq_refl _) (seq_refl _)
    (ceenv_ren_id _) (seq_refl _) (HP (fun k => k))).
Qed.

(** A valid type read at the context's closures is a closure related
    to it, so it extends the related contexts. *)
Theorem crel_ty_wf Gamma D T : wf_ty [] Gamma T -> crel_ctx Gamma D ->
  crel_ty Gamma T (T, senv D (fun k => k), dvar).
Proof.
  intros HT H; split; [exact (cereg_senv_reg _ (crel_ctx_reg _ _ H) _) |].
  destruct (crel_wf _ _ _ HT H) as (l & Hl); exists l; intros xi.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_cenv_ctx _ _) (cereg_senv_reg _ (crel_ctx_reg _ _ H) _) (cereg_cenv_ctx _ _)
    (cereg_ren _ _ (cereg_senv_reg _ (crel_ctx_reg _ _ H) _)) (fun k => comp_eq_refl _) (seq_refl _)
    (ceenv_sym _ _ (senv_ren _ _ H xi (fun k => k))) (seq_refl _) (Hl xi)).
Qed.

(** The closures of a valid context, each type read at the closures of
    the context before it. *)
Fixpoint ctx_clo (Gamma : list ty) : list clo :=
  match Gamma with
  | [] => []
  | A :: Gamma => (A, senv (ctx_clo Gamma) (fun k => k), dvar) :: ctx_clo Gamma
  end.

Theorem crel_ctx_clo Gamma : wf_ctx [] Gamma -> crel_ctx Gamma (ctx_clo Gamma).
Proof.
  induction Gamma as [| A Gamma IH]; intros HG; [exact I |].
  inversion HG as [| ? ? ? HG' HA]; subst.
  pose proof (IH HG') as H; split; [exact H | exact (crel_ty_wf _ _ _ HA H)].
Qed.

(** * Examples *)

(** A context of one boolean, related to its closures. *)
Example crel_ctx_bool : crel_ctx [TBool] (ctx_clo [TBool]).
Proof. apply crel_ctx_clo; constructor; [constructor | apply W_bool; constructor]. Qed.
