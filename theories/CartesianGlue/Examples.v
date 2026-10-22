(** Examples of the judgments of C2 that C1c does not have: the type of
    equivalences of [bool] with itself is a type, and the Glue type of
    [bool] along the cofibration [0 = 1], where any term is an
    equivalence, has its introduction, elimination, β, η and boundary.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (pp. 442–443) and §2.11 (p. 447), whose
    rules [Typing.v] states; C1c's [Examples.v] has examples of the
    rules C2 shares with C1c.

    System: CartesianGlue. Layer: specification.
    Dependencies: CartesianGlue.Typing, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue Require Export Typing.
Import ListNotations.

(** * Typing by computation *)

(** A variable, and an application, at a type that its rule's type
    computes to. *)
Lemma var_at phi Gamma n A B :
  wf_ctx phi Gamma -> in_ctx Gamma n A -> A = B -> has_ty phi Gamma (var n) B.
Proof. intros HG Hn <-; now apply T_var. Qed.

Lemma app_at phi Gamma A B C t u :
  has_ty phi Gamma t (TPi A B) -> has_ty phi Gamma u A -> ty_subst1 u B = C ->
  has_ty phi Gamma (app t u) C.
Proof. intros Ht Hu <-; now apply (T_app _ _ A). Qed.

(** Well-formedness of types built from [bool], [Π], [Σ] and paths,
    and of the variables and applications in them. *)
Ltac wf_auto :=
  repeat (cbn [dshift_ctx map ty_dshift tm_dshift ty_dsubst1 tm_dsubst1 ty_dsubst tm_dsubst];
  match goal with
  | |- wf_ctx _ [] => apply C_nil
  | |- wf_ctx _ (_ :: _) => apply C_cons
  | |- wf_ty _ _ TBool => apply W_bool
  | |- wf_ty _ _ (TPi _ _) => apply W_pi
  | |- wf_ty _ _ (TSigma _ _) => apply W_sigma
  | |- wf_ty _ _ (TPath _ _ _) => apply W_path
  | |- has_ty _ _ (var _) _ => eapply var_at; [| repeat constructor | reflexivity]
  | |- has_ty _ _ (app _ _) _ => eapply app_at
  | |- _ = _ => reflexivity
  end).

(** * Equivalences *)

Example equiv_bool_typed phi : wf_ty phi [] (equiv TBool TBool).
Proof. unfold equiv, contractible, hfiber; cbn; wf_auto. Qed.

(** * Glue along [0 = 1] *)

(** Under [0 = 1], [abort] is an equivalence, so [bool] glued to
    itself along [0 = 1] is a type, whose elements are those of
    [bool]. *)
Definition glue_bot : ty := TGlue cbot TBool abort TBool.

Lemma cbot_hyp phi : entails (cbot :: phi) cbot.
Proof. apply E_hyp; now left. Qed.

Lemma abort_equiv phi : has_ty (cbot :: phi) [] abort (equiv TBool TBool).
Proof. apply T_abort; [apply cbot_hyp | apply equiv_bool_typed]. Qed.

Example glue_bot_typed phi : wf_ty phi [] glue_bot.
Proof. apply W_glue; [wf_auto | wf_auto | apply abort_equiv]. Qed.

(** Under [0 = 1] any two terms of a type are equal. *)
Lemma tm_eq_absurd phi Gamma t u A :
  entails phi cbot -> has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  tm_eq phi Gamma t u A.
Proof.
  intros Hbot Ht Hu. apply E_trans with abort.
  - now apply E_absurd.
  - now apply E_sym, E_absurd.
Qed.

(** [glue (0 = 1 ↦ abort)(true)], an element of the Glue type. *)
Definition glue_true : tm := glue cbot abort ttrue.

Example glue_true_typed phi : has_ty phi [] glue_true glue_bot.
Proof.
  apply T_glue; [apply glue_bot_typed | apply T_true, C_nil | |].
  - apply T_abort; [apply cbot_hyp | wf_auto].
  - apply tm_eq_absurd; [apply cbot_hyp | | apply T_true, C_nil].
    eapply app_at; [apply (T_fst _ _ _ _ _ (abort_equiv phi)) | | reflexivity].
    apply T_abort; [apply cbot_hyp | wf_auto].
Qed.

(** [unglue] of it is [true], by β. *)
Example glue_true_unglue :
  tm_eq [] [] (unglue cbot abort glue_true) ttrue TBool.
Proof. exact (E_unglue_beta _ _ _ _ _ _ _ _ (glue_true_typed [])). Qed.

(** η: it is the [glue] of its own [unglue]. *)
Example glue_true_eta :
  tm_eq [] [] glue_true (glue cbot glue_true (unglue cbot abort glue_true)) glue_bot.
Proof. exact (E_glue_eta _ _ _ _ _ _ _ (glue_true_typed [])). Qed.

(** On its cofibration the Glue type is its partial type, and its
    elements are their partial elements. *)
Example glue_bot_face : ty_eq [cbot] [] glue_bot TBool.
Proof. apply TE_glue_face; [apply glue_bot_typed | apply cbot_hyp]. Qed.

Example glue_true_face : tm_eq [cbot] [] glue_true abort glue_bot.
Proof. apply E_glue_face; [apply glue_true_typed | apply cbot_hyp]. Qed.

(** [unglue] at an element of the Glue type is a boolean. *)
Example unglue_typed phi : has_ty phi [] (unglue cbot abort glue_true) TBool.
Proof. exact (T_unglue _ _ _ _ _ _ _ (glue_true_typed phi)). Qed.
