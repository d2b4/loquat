(** Examples of the judgments of C1c that C1b does not have: the
    identity function on [bool] and its β, a dependent pair of a
    boolean and a path and its projections, η for functions, coercion
    in a Σ type computing to a pair, and the equation of coercion in a Π
    type, whose right side is typed.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §§2.7–2.10, whose rules [Typing.v] states; C1b's
    [Examples.v] has examples of the rules C1c shares with C1b.

    System: CartesianPiSigma. Layer: specification.
    Dependencies: CartesianPiSigma.Typing, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export Typing.
Import ListNotations.

Lemma ctx_bool phi : wf_ctx phi [TBool].
Proof. apply C_cons; [apply C_nil | apply W_bool, C_nil]. Qed.

Lemma ty_bool_closed phi : wf_ty phi [] TBool.
Proof. apply W_bool, C_nil. Qed.

Lemma true_closed phi : has_ty phi [] ttrue TBool.
Proof. apply T_true, C_nil. Qed.

Lemma false_closed phi : has_ty phi [] tfalse TBool.
Proof. apply T_false, C_nil. Qed.

Lemma cbot_hyp phi : entails (cbot :: phi) cbot.
Proof. apply E_hyp; now left. Qed.

(** Under [0 = 1] any two terms of a type are equal. *)
Lemma tm_eq_absurd phi Gamma t u A :
  entails phi cbot -> has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  tm_eq phi Gamma t u A.
Proof.
  intros Hbot Ht Hu. apply E_trans with abort.
  - now apply E_absurd.
  - now apply E_sym, E_absurd.
Qed.

(** * Functions *)

(** The identity function on [bool], [λx.x]. *)
Definition id_bool : tm := lam (var 0).

Example id_bool_typed phi : has_ty phi [] id_bool (TPi TBool TBool).
Proof.
  apply T_lam; [apply ty_bool_closed|].
  apply T_var; [apply ctx_bool | exact (in_here [] TBool)].
Qed.

Lemma ty_pi_bool phi : wf_ty phi [] (TPi TBool TBool).
Proof. apply W_pi; [apply ty_bool_closed | apply W_bool, ctx_bool]. Qed.

(** [(λx.x) true ≡ true], by β. *)
Example id_bool_beta : tm_eq [] [] (app id_bool ttrue) ttrue TBool.
Proof.
  exact (E_app_beta [] [] TBool TBool (var 0) ttrue (ty_bool_closed [])
           (T_var _ _ 0 _ (ctx_bool []) (in_here [] TBool)) (true_closed [])).
Qed.

(** η: [λx.x ≡ λy.(λx.x) y]. *)
Example id_bool_eta :
  tm_eq [] [] id_bool (lam (app id_bool (var 0))) (TPi TBool TBool).
Proof. exact (E_lam_eta _ _ TBool TBool id_bool (id_bool_typed [])). Qed.

(** * Pairs *)

(** The type [Σx:bool.Path_{_.bool}(x, x)] and its element
    [(true, Λ_.true)]. *)
Definition sigma_refl : ty := TSigma TBool (TPath TBool (var 0) (var 0)).
Definition pair_refl : tm := pair ttrue (plam ttrue).

Lemma var0_bool phi : has_ty phi [TBool] (var 0) TBool.
Proof. apply T_var; [apply ctx_bool | exact (in_here [] TBool)]. Qed.

Lemma path_var_typed : wf_ty [] [TBool] (TPath TBool (var 0) (var 0)).
Proof. apply W_path; [apply W_bool, ctx_bool | apply var0_bool | apply var0_bool]. Qed.

Example sigma_refl_typed : wf_ty [] [] sigma_refl.
Proof. apply W_sigma; [apply ty_bool_closed | apply path_var_typed]. Qed.

Lemma refl_true_typed : has_ty [] [] (plam ttrue) (TPath TBool ttrue ttrue).
Proof.
  apply T_plam; [apply true_closed | |]; apply E_refl, true_closed.
Qed.

Example pair_refl_typed : has_ty [] [] pair_refl sigma_refl.
Proof.
  apply T_pair; [apply ty_bool_closed | apply path_var_typed | apply true_closed | apply refl_true_typed].
Qed.

Example pair_refl_fst : tm_eq [] [] (fst pair_refl) ttrue TBool.
Proof.
  exact (E_fst_beta _ _ TBool _ ttrue (plam ttrue) (ty_bool_closed _) path_var_typed
           (true_closed []) refl_true_typed).
Qed.

Example pair_refl_snd :
  tm_eq [] [] (snd pair_refl) (plam ttrue) (TPath TBool ttrue ttrue).
Proof.
  exact (E_snd_beta _ _ TBool _ ttrue (plam ttrue) (ty_bool_closed _) path_var_typed
           (true_closed []) refl_true_typed).
Qed.

(** * Kan operations *)

Definition sigma_bool : ty := TSigma TBool TBool.

Lemma ty_sigma_bool phi : wf_ty phi [] sigma_bool.
Proof. apply W_sigma; [apply ty_bool_closed | apply W_bool, ctx_bool]. Qed.

Lemma pair_tf_typed phi : has_ty phi [] (pair ttrue tfalse) sigma_bool.
Proof.
  apply T_pair; [apply ty_bool_closed | apply W_bool, ctx_bool | apply true_closed | apply false_closed].
Qed.

(** Coercion along the constant line [bool × bool] from 0 to 1 is
    typed. *)
Example coe_sigma_typed :
  has_ty [] [] (coe sigma_bool d0 d1 (pair ttrue tfalse)) sigma_bool.
Proof.
  apply (T_com [] [] sigma_bool d0 d1 cbot abort).
  - apply ty_sigma_bool.
  - apply T_abort; [apply cbot_hyp | apply ty_sigma_bool].
  - apply pair_tf_typed.
  - apply tm_eq_absurd; [apply cbot_hyp | | apply pair_tf_typed].
    apply T_abort; [apply cbot_hyp | apply ty_sigma_bool].
Qed.

(** A component of the tube [abort] of a coercion in [bool × bool] is
    a boolean under [0 = 1]. *)
Lemma fst_abort phi : has_ty (cbot :: phi) [] (fst abort) TBool.
Proof.
  apply (T_fst _ _ _ TBool), T_abort; [apply cbot_hyp | apply ty_sigma_bool].
Qed.

Lemma snd_abort phi : has_ty (cbot :: phi) [] (snd abort) TBool.
Proof.
  apply (T_snd _ _ TBool TBool), T_abort; [apply cbot_hyp | apply ty_sigma_bool].
Qed.

(** Coercion of [(true, false)] in [bool × bool] computes, through the
    equation of [com] in Σ types, to [(true, false)]. *)
Example coe_sigma :
  tm_eq [] [] (coe sigma_bool d0 d1 (pair ttrue tfalse)) (pair ttrue tfalse)
    sigma_bool.
Proof.
  apply E_trans with (com_sigma TBool TBool d0 d1 cbot abort (pair ttrue tfalse)).
  { exact (E_com_sigma _ _ TBool TBool d0 d1 cbot abort _ coe_sigma_typed). }
  assert (Hfst : tm_eq [] [] (fst (pair ttrue tfalse)) ttrue TBool).
  { exact (E_fst_beta _ _ TBool TBool ttrue tfalse (ty_bool_closed _)
             (W_bool _ _ (ctx_bool _))
             (true_closed _) (false_closed _)). }
  assert (Hsnd : tm_eq [] [] (snd (pair ttrue tfalse)) tfalse TBool).
  { exact (E_snd_beta _ _ TBool TBool ttrue tfalse (ty_bool_closed _)
             (W_bool _ _ (ctx_bool _))
             (true_closed _) (false_closed _)). }
  apply E_pair; [apply ty_bool_closed | apply W_bool, ctx_bool | |].
  - apply E_com_true; [| |exact Hfst].
    + apply T_com.
      * apply ty_bool_closed.
      * apply fst_abort.
      * apply (T_fst _ _ _ TBool), pair_tf_typed.
      * apply tm_eq_absurd; [apply cbot_hyp | apply fst_abort |].
        apply (T_fst _ _ _ TBool), pair_tf_typed.
    + apply tm_eq_absurd; [apply cbot_hyp | apply fst_abort | apply true_closed].
  - apply E_com_false; [| |exact Hsnd].
    + apply T_com.
      * apply ty_bool_closed.
      * apply snd_abort.
      * apply (T_snd _ _ TBool TBool), pair_tf_typed.
      * apply tm_eq_absurd; [apply cbot_hyp | apply snd_abort |].
        apply (T_snd _ _ TBool TBool), pair_tf_typed.
    + apply tm_eq_absurd; [apply cbot_hyp | apply snd_abort | apply false_closed].
Qed.

(** Coercion of the identity along the constant line [bool → bool]
    is typed, and equals the paper's λ-term for [com] in Π types. *)
Example coe_pi_typed :
  has_ty [] [] (coe (TPi TBool TBool) d0 d1 id_bool) (TPi TBool TBool).
Proof.
  apply (T_com [] [] (TPi TBool TBool) d0 d1 cbot abort).
  - apply ty_pi_bool.
  - apply T_abort; [apply cbot_hyp | apply ty_pi_bool].
  - apply id_bool_typed.
  - apply tm_eq_absurd; [apply cbot_hyp | | apply id_bool_typed].
    apply T_abort; [apply cbot_hyp | apply ty_pi_bool].
Qed.

Example coe_pi :
  tm_eq [] [] (coe (TPi TBool TBool) d0 d1 id_bool)
    (com_pi TBool TBool d0 d1 cbot abort id_bool) (TPi TBool TBool).
Proof. exact (E_com_pi _ _ TBool TBool d0 d1 cbot abort _ coe_pi_typed). Qed.

(** Coercion of a boolean variable along the constant line [bool] is
    typed under any cofibrations. *)
Lemma coe_var_typed phi r r' :
  has_ty phi [TBool] (coe TBool r r' (var 0)) TBool.
Proof.
  apply (T_com _ _ TBool r r' cbot abort).
  - apply W_bool, ctx_bool.
  - apply T_abort; [apply cbot_hyp | apply W_bool, ctx_bool].
  - apply var0_bool.
  - apply tm_eq_absurd; [apply cbot_hyp | | apply var0_bool].
    apply T_abort; [apply cbot_hyp | apply W_bool, ctx_bool].
Qed.

Lemma id_bool_typed1 phi : has_ty phi [TBool] id_bool (TPi TBool TBool).
Proof.
  apply T_lam; [apply W_bool, ctx_bool|].
  apply T_var; [apply C_cons; [apply ctx_bool | apply W_bool, ctx_bool]|].
  exact (in_here [TBool] TBool).
Qed.

(** The right side of [coe_pi] is itself typed. *)
Example com_pi_typed :
  has_ty [] [] (com_pi TBool TBool d0 d1 cbot abort id_bool) (TPi TBool TBool).
Proof.
  assert (Habort : has_ty [cbot] [TBool] abort (TPi TBool TBool)).
  { apply T_abort; [apply cbot_hyp|].
    apply W_pi; apply W_bool;
      [apply ctx_bool | apply C_cons; [apply ctx_bool | apply W_bool, ctx_bool]]. }
  assert (Htube : forall r, has_ty [cbot] [TBool]
                    (app abort (coe TBool d1 r (var 0))) TBool).
  { intros r. apply (T_app _ _ TBool TBool);
      [exact Habort | apply coe_var_typed]. }
  assert (Hbase : forall phi, has_ty phi [TBool]
                    (app id_bool (coe TBool d1 d0 (var 0))) TBool).
  { intros phi. apply (T_app _ _ TBool TBool);
      [apply id_bool_typed1 | apply coe_var_typed]. }
  apply T_lam; [apply ty_bool_closed|].
  apply (T_com _ _ TBool d0 d1 cbot);
    [apply W_bool, ctx_bool | apply Htube | apply Hbase |].
  apply tm_eq_absurd; [apply cbot_hyp | apply Htube | apply Hbase].
Qed.
