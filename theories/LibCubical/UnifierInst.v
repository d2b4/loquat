(** Judgments of the cubical rows at an instance by a unifier, generic
    over the terms and the judgments: under cofibrations that entail
    [x = θ(x)] for every dimension variable [x], a judgment made without
    hypotheses in the context's image under [θ] holds in the context
    itself, and an equality made under hypotheses that those
    cofibrations entail likewise. As in [TermSubst.v], each lemma takes
    the row's operations, judgments and the rules and laws its proof
    uses as arguments, every one of them in the order of the section
    below, so that a row takes a lemma as [gen x] with a notation [gen]
    that supplies them.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C1c's to C4's [CtxConv.v] (CartesianPiSigma,
    CartesianGlue, CartesianCircle, CartesianUniverses), which follow
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, Mathematical Structures
    in Computer Science 31, 2021, published version, §2.5 (equality
    reflection for dimensions, pp. 440–441): each variable is substituted
    for itself, typed through the equality of its type with the type's
    image under [θ].

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section UnifierInst.

  (** C1a's cofibrations, their order and its unifiers, and the row's
      syntax, operations and judgments. *)
  Variables (dim cof : Type) (cof_le : list cof -> list cof -> Prop)
    (entails_unifier : list cof -> (nat -> dim) -> Prop)
    (ty tm : Type) (var : nat -> tm)
    (ty_subst : (nat -> tm) -> ty -> ty) (tm_subst : (nat -> tm) -> tm -> tm)
    (ty_dsubst : (nat -> dim) -> ty -> ty)
    (in_ctx : list ty -> nat -> ty -> Prop)
    (wf_ctx : list cof -> list ty -> Prop)
    (wf_ty : list cof -> list ty -> ty -> Prop)
    (has_ty : list cof -> list ty -> tm -> ty -> Prop)
    (ty_eq : list cof -> list ty -> ty -> ty -> Prop)
    (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop)
    (subst_ok : list cof -> (nat -> tm) -> list ty -> list ty -> Prop).

  (** C1a's least cofibrations, the row's definition of [subst_ok], which
      it proves by [eq_refl], and the rules and laws the proofs use. *)
  Hypotheses
    (cof_le_nil : forall psi, cof_le psi [])
    (subst_ok_def : forall phi tau Gamma Delta, subst_ok phi tau Gamma Delta =
      forall n A, in_ctx Gamma n A -> has_ty phi Delta (tau n) (ty_subst tau A))
    (ty_subst_id : forall A, ty_subst var A = A)
    (tm_subst_id : forall t, tm_subst var t = t)
    (in_ctx_dsubst_inv : forall sigma Gamma n B,
      in_ctx (map (ty_dsubst sigma) Gamma) n B ->
      exists A, in_ctx Gamma n A /\ B = ty_dsubst sigma A)
    (in_ctx_wf : forall phi Gamma n A,
      wf_ctx phi Gamma -> in_ctx Gamma n A -> wf_ty phi Gamma A)
    (T_var : forall phi Gamma n A,
      wf_ctx phi Gamma -> in_ctx Gamma n A -> has_ty phi Gamma (var n) A)
    (T_conv : forall phi Gamma t A B,
      has_ty phi Gamma t A -> ty_eq phi Gamma A B -> has_ty phi Gamma t B)
    (ty_eq_dsubst_conv : forall phi Gamma A sigma, wf_ty phi Gamma A ->
      entails_unifier phi sigma -> ty_eq phi Gamma A (ty_dsubst sigma A))
    (has_ty_cof_le : forall phi Gamma t A, has_ty phi Gamma t A ->
      forall psi, cof_le psi phi -> has_ty psi Gamma t A)
    (ty_eq_cof_le : forall phi Gamma A B, ty_eq phi Gamma A B ->
      forall psi, cof_le psi phi -> ty_eq psi Gamma A B)
    (tm_eq_cof_le : forall phi Gamma t u A, tm_eq phi Gamma t u A ->
      forall psi, cof_le psi phi -> tm_eq psi Gamma t u A)
    (has_ty_subst : forall phi Gamma t A, has_ty phi Gamma t A ->
      forall tau Delta, subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
      has_ty phi Delta (tm_subst tau t) (ty_subst tau A))
    (ty_eq_subst : forall phi Gamma A B, ty_eq phi Gamma A B ->
      forall tau Delta, subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
      ty_eq phi Delta (ty_subst tau A) (ty_subst tau B))
    (tm_eq_subst : forall phi Gamma t u A, tm_eq phi Gamma t u A ->
      forall tau Delta, subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
      tm_eq phi Delta (tm_subst tau t) (tm_subst tau u) (ty_subst tau A)).

  (** Each variable of [Γ], at the image of its type under [θ]. *)
  Lemma subst_ok_unifier psi theta Gamma :
    entails_unifier psi theta -> wf_ctx psi Gamma ->
    subst_ok psi var (map (ty_dsubst theta) Gamma) Gamma.
  Proof.
    rewrite subst_ok_def; intros Hth HG n B Hn.
    apply in_ctx_dsubst_inv in Hn as (A & HA & ->).
    rewrite ty_subst_id; apply T_conv with A; [now apply T_var |].
    apply ty_eq_dsubst_conv; [exact (in_ctx_wf _ _ _ _ HG HA) | exact Hth].
  Qed.

  Lemma has_ty_unifier psi theta Gamma t A :
    entails_unifier psi theta -> wf_ctx psi Gamma ->
    has_ty [] (map (ty_dsubst theta) Gamma) t A -> has_ty psi Gamma t A.
  Proof.
    intros Hth HG H.
    pose proof (has_ty_subst _ _ _ _ (has_ty_cof_le _ _ _ _ H psi (cof_le_nil psi))
                  _ _ (subst_ok_unifier _ _ _ Hth HG) HG) as H'.
    now rewrite tm_subst_id, ty_subst_id in H'.
  Qed.

  (** Likewise for equalities made under hypotheses that those of the
      context entail. *)
  Lemma ty_eq_unifier_le psi chi theta Gamma A B :
    entails_unifier psi theta -> wf_ctx psi Gamma -> cof_le psi chi ->
    ty_eq chi (map (ty_dsubst theta) Gamma) A B -> ty_eq psi Gamma A B.
  Proof.
    intros Hth HG Hle H.
    pose proof (ty_eq_subst _ _ _ _ (ty_eq_cof_le _ _ _ _ H psi Hle)
                  _ _ (subst_ok_unifier _ _ _ Hth HG) HG) as H'.
    now rewrite !ty_subst_id in H'.
  Qed.

  Lemma tm_eq_unifier_le psi chi theta Gamma t u A :
    entails_unifier psi theta -> wf_ctx psi Gamma -> cof_le psi chi ->
    tm_eq chi (map (ty_dsubst theta) Gamma) t u A -> tm_eq psi Gamma t u A.
  Proof.
    intros Hth HG Hle H.
    pose proof (tm_eq_subst _ _ _ _ _ (tm_eq_cof_le _ _ _ _ _ H psi Hle)
                  _ _ (subst_ok_unifier _ _ _ Hth HG) HG) as H'.
    now rewrite !tm_subst_id, ty_subst_id in H'.
  Qed.

  Lemma ty_eq_unifier psi theta Gamma A B :
    entails_unifier psi theta -> wf_ctx psi Gamma ->
    ty_eq [] (map (ty_dsubst theta) Gamma) A B -> ty_eq psi Gamma A B.
  Proof. intros Hth HG; exact (ty_eq_unifier_le _ _ _ _ _ _ Hth HG (cof_le_nil psi)). Qed.

  Lemma tm_eq_unifier psi theta Gamma t u A :
    entails_unifier psi theta -> wf_ctx psi Gamma ->
    tm_eq [] (map (ty_dsubst theta) Gamma) t u A -> tm_eq psi Gamma t u A.
  Proof. intros Hth HG; exact (tm_eq_unifier_le _ _ _ _ _ _ _ Hth HG (cof_le_nil psi)). Qed.

End UnifierInst.
