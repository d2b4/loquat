(** Normalization under cofibration hypotheses, generic over the types
    and the judgments: every term judged under hypotheses is
    judgmentally equal under them to a normal tree, nested systems that
    split over each disjunction of the hypotheses' normal forms in turn,
    with a normal form at each leaf, or [abort] where the face of the
    leaf is inconsistent; and every type has a normal form on each face
    of the hypotheses. A module type [NormalTreesJudgments] extends
    `RestrictionRow.v`'s [RestrictionJudgments] with C1a's dimensions
    and the laws of its order and unifiers, and the row's shapes, normal
    forms, normalization at an instance and rules of systems; a functor
    [Make] over it defines the trees and proves the theorems. A rung's
    `RowNormalTrees.v` gives the fields, and its `NormalTrees.v`
    includes [Make] at that row.

    Source: Written here, for the shared cubical library; the
    definitions and proofs are those of C2's and C3's [NormalTrees.v]
    (CartesianGlue, CartesianCircle), which follow C1c's
    [NormalTrees.v] (CartesianPiSigma), and through it Huber, Canonicity
    for Cubical Type Theory, arXiv 1607.04156v2, Remark 4.18 (p. 23),
    where a judgment under a cofibration follows from the judgment at
    each irreducible face below it, obtained at the face's substitution
    and substituted back. The example's inconsistent face is refuted by
    [entails_bot01], not decided by computation as the rungs did. The
    module type and functor follow the reuse pilot
    (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical Require RestrictionRow.
Import ListNotations.

(** The fields of [RestrictionJudgments], with C1a's dimensions, the
    laws of its order and unifiers and the equivalence of a cofibration
    with its normal form, and the row's shapes, normal forms,
    normalization at an instance and rules of systems. *)
Module Type NormalTreesJudgments.
  Include Loquat.LibCubical.RestrictionRow.RestrictionJudgments.
  Parameter Inline d0 d1 : dim.
  Parameter Inline dvar : nat -> dim.
  Parameter Inline ceq : dim -> dim -> cof.

  (** ** C1a's laws *)
  Parameter Inline cof_le_def : forall psi phi,
    cof_le psi phi = (forall c, In c phi -> entails psi c).
  Parameter Inline entails_unifier_def : forall phi theta,
    entails_unifier phi theta = forall n, entails phi (ceq (dvar n) (theta n)).
  Parameter Inline cof_le_refl : forall phi, cof_le phi phi.
  Parameter Inline cof_le_tl : forall phi a, cof_le (a :: phi) phi.
  Parameter Inline entails_le : forall phi psi a,
    entails phi a -> cof_le psi phi -> entails psi a.
  Parameter Inline entails_bot01 : forall psi r,
    entails psi (ceq r d0) -> entails psi (ceq r d1) -> entails psi cbot.
  Parameter Inline nf_equiv : forall a phi,
    (entails phi a -> entails phi (disj (nf a))) /\
    (entails phi (disj (nf a)) -> entails phi a).

  (** ** The row's systems, shapes and normal forms *)
  Parameter Inline tsplit : cof -> tm -> cof -> tm -> tm.
  Parameter Inline shape : Type.
  Parameter Inline SBool : shape.
  Parameter Inline shape_dsubst : (nat -> dim) -> shape -> shape.
  Parameter Inline shape_of : ty -> shape.
  Parameter Inline shape_of_TBool : shape_of TBool = SBool.
  Parameter Inline nf_tm : shape -> tm -> Prop.
  Parameter Inline nfty : ty -> Prop.

  (** ** The row's normalization at an instance, rules and lemmas *)
  Parameter Inline normalization_inst : forall phi Gamma t A rho,
    has_ty phi Gamma t A -> sat rho phi ->
    exists v, nf_tm (shape_dsubst rho (shape_of A)) v /\
      tm_eq [] (map (ty_dsubst rho) Gamma) (tm_dsubst rho t) v (ty_dsubst rho A).
  Parameter Inline normalization_ty : forall Gamma A,
    wf_ty [] Gamma A -> exists N, nfty N /\ ty_eq [] Gamma A N.
  Parameter Inline wf_ty_inst : forall phi Gamma A rho,
    wf_ty phi Gamma A -> sat rho phi -> wf_ty [] (map (ty_dsubst rho) Gamma) (ty_dsubst rho A).
  Parameter Inline has_ty_wf_ctx : forall phi Gamma t A, has_ty phi Gamma t A -> wf_ctx phi Gamma.
  Parameter Inline E_refl : forall phi Gamma t A, has_ty phi Gamma t A -> tm_eq phi Gamma t t A.
  Parameter Inline T_split : forall phi Gamma A a t b u, entails phi (cor a b) ->
    wf_ty phi Gamma A -> has_ty (a :: phi) Gamma t A -> has_ty (b :: phi) Gamma u A ->
    tm_eq (b :: a :: phi) Gamma t u A -> has_ty phi Gamma (tsplit a t b u) A.
  Parameter Inline E_split_eta : forall phi Gamma A a t b,
    has_ty phi Gamma t A -> entails phi (cor a b) -> tm_eq phi Gamma t (tsplit a t b t) A.
  Parameter Inline E_split : forall phi Gamma A a a' t t' b b' u u',
    has_ty phi Gamma (tsplit a t b u) A ->
    entails (a :: phi) a' -> entails (a' :: phi) a ->
    entails (b :: phi) b' -> entails (b' :: phi) b ->
    tm_eq (a :: phi) Gamma t t' A -> tm_eq (b :: phi) Gamma u u' A ->
    tm_eq phi Gamma (tsplit a t b u) (tsplit a' t' b' u') A.
End NormalTreesJudgments.

Module Make (Import R : NormalTreesJudgments).

(** * Normal trees *)

(** [nf_tree s psi Ds T]: under [psi], [T] splits over each
    disjunction of [Ds] in turn, its leaves normal forms of shape [s]
    at a unifier that the leaf's face entails,
    or [abort] where the hypotheses gathered are inconsistent. *)
Inductive nf_tree (s : shape) : list cof -> list (list eqn) -> tm -> Prop :=
| nft_leaf psi theta v :
    entails_unifier psi theta -> nf_tm (shape_dsubst theta s) v -> nf_tree s psi [] v
| nft_absurd psi Ds : entails psi cbot -> nf_tree s psi Ds abort
| nft_node psi D Ds T : nf_branches s psi D Ds T -> nf_tree s psi (D :: Ds) T

(** [nf_branches s psi es Ds T]: a system over the equations [es],
    each branch a normal tree over [Ds]. *)
with nf_branches (s : shape) : list cof -> list eqn -> list (list eqn) -> tm -> Prop :=
| nfb_nil psi Ds : nf_branches s psi [] Ds abort
| nfb_cons psi e es Ds n T :
    nf_tree s (eqc e :: psi) Ds n -> nf_branches s (disj es :: psi) es Ds T ->
    nf_branches s psi (e :: es) Ds (tsplit (eqc e) n (disj es) T).

(** * Faces *)

(** A term has a normal form on each face of its hypotheses. *)
Theorem face_nf phi Gamma t A C :
  wf_ty phi Gamma A -> has_ty phi Gamma t A -> In C (choices (map nf phi)) ->
  entails (map eqc C ++ phi) cbot \/
  exists theta v, entails_unifier (map eqc C ++ phi) theta /\
    nf_tm (shape_dsubst theta (shape_of A)) v /\ tm_eq (map eqc C ++ phi) Gamma t v A.
Proof.
  intros HA Ht HC; set (psi := map eqc C ++ phi).
  destruct (face_unifier phi C HC) as [Hbot | (theta & Hsat & Hth)]; [now left | right].
  destruct (normalization_inst phi Gamma t A theta Ht Hsat) as (v & Hv & Htv).
  exists theta, v; split; [exact Hth | split; [exact Hv |]].
  pose proof (wf_ty_cof_le _ _ _ HA psi (cof_le_app phi C)) as HA'.
  pose proof (has_ty_cof_le _ _ _ _ Ht psi (cof_le_app phi C)) as Ht'.
  apply (E_trans _ _ _ (tm_dsubst theta t)); [now apply tm_eq_dsubst_conv |].
  apply E_conv with (ty_dsubst theta A); [| apply TE_sym; now apply ty_eq_dsubst_conv].
  apply (tm_eq_unifier psi theta); [exact Hth | exact (has_ty_wf_ctx _ _ _ _ Ht') | exact Htv].
Qed.

(** A type has a normal form on each face of its hypotheses. *)
Theorem face_nf_ty phi Gamma A C :
  wf_ty phi Gamma A -> In C (choices (map nf phi)) ->
  entails (map eqc C ++ phi) cbot \/
  exists N, nfty N /\ ty_eq (map eqc C ++ phi) Gamma A N.
Proof.
  intros HA HC; set (psi := map eqc C ++ phi).
  destruct (face_unifier phi C HC) as [Hbot | (theta & Hsat & Hth)]; [now left | right].
  destruct (normalization_ty _ _ (wf_ty_inst phi Gamma A theta HA Hsat)) as (N & HN & HAN).
  exists N; split; [exact HN |].
  pose proof (wf_ty_cof_le _ _ _ HA psi (cof_le_app phi C)) as HA'.
  apply (TE_trans _ _ _ (ty_dsubst theta A)); [now apply ty_eq_dsubst_conv |].
  apply (ty_eq_unifier psi theta); [exact Hth | exact (wf_ty_wf_ctx _ _ _ HA') | exact HAN].
Qed.

(** * Building a normal tree *)

Section Build.
  Variables (Gamma : list ty) (A : ty) (t : tm) (s : shape).

  Lemma has_ty_le phi psi : has_ty phi Gamma t A -> cof_le psi phi -> has_ty psi Gamma t A.
  Proof. intros H; exact (has_ty_cof_le _ _ _ _ H psi). Qed.

  Lemma wf_ty_le phi psi : wf_ty phi Gamma A -> cof_le psi phi -> wf_ty psi Gamma A.
  Proof. intros H; exact (wf_ty_cof_le _ _ _ H psi). Qed.

  (** A system over [es], from a normal tree for each branch. *)
  Lemma branches_build Ds :
    forall es psi, entails psi (disj es) -> wf_ty psi Gamma A -> has_ty psi Gamma t A ->
    (forall e psi', In e es -> cof_le psi' psi ->
       exists n, nf_tree s (eqc e :: psi') Ds n /\ tm_eq (eqc e :: psi') Gamma t n A) ->
    exists T, nf_branches s psi es Ds T /\ tm_eq psi Gamma t T A.
  Proof.
    induction es as [| e es IH]; intros psi Hdisj HA Ht Hbr.
    - rewrite disj_nil in Hdisj; exists abort; split; [constructor | now apply E_absurd].
    - rewrite disj_cons in Hdisj; destruct (IH (disj es :: psi) ltac:(apply E_hyp; now left)
                  (wf_ty_le _ _ HA (cof_le_tl _ _)) (has_ty_le _ _ Ht (cof_le_tl _ _)))
        as (T & HT & HtT).
      { intros e' psi' He' Hle'; apply Hbr; [now right |].
        rewrite cof_le_def; intros c Hc.
        exact (entails_le _ _ _ (E_hyp _ _ (in_cons _ _ _ Hc)) Hle'). }
      destruct (Hbr e psi (or_introl eq_refl) (cof_le_refl psi)) as (n & Hn & Htn).
      exists (tsplit (eqc e) n (disj es) T); split; [now constructor |].
      apply (E_trans _ _ _ (tsplit (eqc e) t (disj es) t)); [now apply E_split_eta |].
      apply E_split; try (apply E_hyp; now left); [| exact Htn | exact HtT].
      apply T_split; [exact Hdisj | exact HA | apply (has_ty_le _ _ Ht (cof_le_tl _ _)) |
        apply (has_ty_le _ _ Ht (cof_le_tl _ _)) |].
      apply E_refl, (has_ty_le _ _ Ht).
      apply cof_le_incl, incl_tl, incl_tl, incl_refl.
  Qed.

  (** A normal tree over [Ds], from a normal form, or inconsistency,
      on each face. *)
  Theorem tree_build Ds :
    forall phi, wf_ty phi Gamma A -> has_ty phi Gamma t A ->
    (forall D, In D Ds -> entails phi (disj D)) ->
    (forall C, In C (choices Ds) ->
       entails (map eqc C ++ phi) cbot \/
       exists theta v, entails_unifier (map eqc C ++ phi) theta /\
         nf_tm (shape_dsubst theta s) v /\ tm_eq (map eqc C ++ phi) Gamma t v A) ->
    exists T, nf_tree s phi Ds T /\ tm_eq phi Gamma t T A.
  Proof.
    induction Ds as [| D Ds IH]; intros phi HA Ht HD Hface.
    - destruct (Hface [] ltac:(rewrite choices_nil; now left))
        as [Hbot | (theta & v & Hth & Hv & Htv)].
      + exists abort; split; [now constructor | now apply E_absurd].
      + exists v; split; [now apply (nft_leaf _ _ theta) | exact Htv].
    - destruct (branches_build Ds D phi (HD D (or_introl eq_refl)) HA Ht)
        as (T & HT & HtT); [| exists T; split; [now constructor | exact HtT]].
      intros e psi He Hle.
      assert (Hle' : cof_le (eqc e :: psi) phi).
      { rewrite cof_le_def in Hle |- *; intros c Hc.
        apply (entails_le _ _ _ (Hle c Hc)), cof_le_tl. }
      apply IH; [apply (wf_ty_le _ _ HA Hle') | apply (has_ty_le _ _ Ht Hle') | |].
      + intros D' HD'; apply (entails_le _ _ _ (HD D' (or_intror HD')) Hle').
      + intros C HC.
        assert (HleC : cof_le (map eqc C ++ eqc e :: psi) (map eqc (e :: C) ++ phi)).
        { rewrite cof_le_def in Hle' |- *; intros c Hc; simpl in Hc; destruct Hc as [<- | Hc].
          - apply E_hyp, in_app_iff; right; now left.
          - apply in_app_iff in Hc as [Hc | Hc].
            + apply E_hyp, in_app_iff; now left.
            + apply (entails_le _ _ _ (Hle' c Hc)).
              apply cof_le_incl; intros c' Hc'; apply in_app_iff; now right. }
        destruct (Hface (e :: C) (choices_cons _ _ _ _ He HC))
          as [Hbot | (theta & v & Hth & Hv & Htv)].
        * left; exact (entails_le _ _ _ Hbot HleC).
        * right; exists theta, v; split.
          { rewrite entails_unifier_def in Hth |- *; intros n.
            exact (entails_le _ _ _ (Hth n) HleC). }
          split; [exact Hv | exact (tm_eq_cof_le _ _ _ _ _ _ Htv HleC)].
  Qed.
End Build.

(** * Normalization under hypotheses *)

(** Every term judged under cofibration hypotheses equals under them a
    normal tree over the normal forms of the hypotheses. *)
Theorem normalization_hyp phi Gamma t A :
  wf_ty phi Gamma A -> has_ty phi Gamma t A ->
  exists T, nf_tree (shape_of A) phi (map nf phi) T /\ tm_eq phi Gamma t T A.
Proof.
  intros HA Ht; apply tree_build; [exact HA | exact Ht | |].
  - intros D HD; apply in_map_iff in HD as (c & <- & Hc).
    apply (proj1 (nf_equiv c phi)), E_hyp, Hc.
  - intros C HC; exact (face_nf phi Gamma t A C HA Ht HC).
Qed.

(** * Examples *)

(** The system [true] where [x = 0] and [false] where [x = 1], under
    [x = 0 ∨ x = 1], has a normal tree: [x] is index 0. *)
Example normalization_hyp_split :
  let phi := [cor (ceq (dvar 0) d0) (ceq (dvar 0) d1)] in
  exists T, nf_tree SBool phi (map nf phi) T /\
    tm_eq phi [] (tsplit (ceq (dvar 0) d0) ttrue (ceq (dvar 0) d1) tfalse) T TBool.
Proof.
  intros phi; rewrite <- shape_of_TBool.
  apply (normalization_hyp phi [] _ TBool); [apply W_bool, C_nil |].
  apply T_split; [apply E_hyp; now left | apply W_bool, C_nil |
    apply T_true, C_nil | apply T_false, C_nil |].
  apply (E_trans _ _ _ abort); [| apply E_sym]; apply E_absurd;
    solve [eapply entails_bot01; apply E_hyp; [right; now left | now left] |
      apply T_true, C_nil | apply T_false, C_nil].
Qed.

End Make.
