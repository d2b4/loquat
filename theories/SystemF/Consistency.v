(** Consistency of System F, read as a logic: no closed term has type
    [∀X. X]. Canonicity for the Church booleans: a closed term of type
    [∀X. X → X → X] selects one of its two arguments.

    Source: Written here. Both are corollaries of the candidate
    interpretation of `SystemF/LogicalRelation.v`, obtained by choosing
    the candidate for the bound type variable: the empty set for
    consistency, and the set of the two arguments for canonicity, as in
    Reynolds's parametricity (Types, Abstraction and Parametric
    Polymorphism, IFIP Congress 1983). The quantification over
    candidates at a universal type is that of Girard, Lafont and Taylor,
    Proofs and Types, 1989, reprinted for the Web 2003, chapter 14
    (§14.1, pp. 114–115); their candidates satisfy (CR 1–3) and so are
    never empty (p. 115), so the empty candidate used here for
    consistency is available only because this file's candidates need no
    closure conditions. The book derives consistency, of second-order
    arithmetic, from normalisation, in chapter 15 (p. 113).

    System: SystemF. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.LibSteps Require Import Steps.
From Loquat.SystemF Require Import
  Syntax Typing Substitution LogicalRelation Normalization.
Import ListNotations.

(** * Consistency *)

Theorem consistency t : ~ has_type [] t (TAll (TVar 0)).
Proof.
  intros Ht.
  destruct (fundamental_closed _ _ Ht (fun _ _ => True))
    as [f [_ [_ [_ [b [_ Hb]]]]]].
  destruct (Hb (TAll (TVar 0)) (fun _ => False)) as [w [_ [_ [_ []]]]].
Qed.

(** * Canonicity for the Church booleans *)

Definition bool_ty : ty := TAll (TArr (TVar 0) (TArr (TVar 0) (TVar 0))).
Definition ctru : tm := tlam (lam (TVar 0) (lam (TVar 0) (var 1))).
Definition cfls : tm := tlam (lam (TVar 0) (lam (TVar 0) (var 0))).

Example ctru_typed : has_type [] ctru bool_ty.
Proof. repeat econstructor. Qed.

Example cfls_typed : has_type [] cfls bool_ty.
Proof. repeat econstructor. Qed.

Theorem canonicity_bool t B u1 u2 :
  has_type [] t bool_ty ->
  has_type [] u1 B -> value u1 -> has_type [] u2 B -> value u2 ->
  steps (app (app (tapp t B) u1) u2) u1 \/
  steps (app (app (tapp t B) u1) u2) u2.
Proof.
  intros Ht Hu1 Hv1 Hu2 Hv2.
  set (R := fun w => w = u1 \/ w = u2).
  assert (HR : forall rho u, (u = u1 \/ u = u2) ->
                 V (TVar 0) (scons R rho) u).
  { intros rho u [-> | ->]; simpl; unfold R;
      repeat split; auto; intros tau; eapply closed_subst; eassumption. }
  destruct (fundamental_closed _ _ Ht (fun _ _ => True))
    as [f [Hf [_ [_ [b [-> Hb]]]]]].
  destruct (Hb B R) as [g [Hg [_ [_ [C [c [-> Hc]]]]]]].
  destruct (Hc u1 (HR _ _ (or_introl eq_refl)))
    as [h [Hh [_ [_ [C' [d [-> Hd]]]]]]].
  destruct (Hd u2 (HR _ _ (or_intror eq_refl))) as [w [Hw [_ [_ Hr]]]].
  assert (Hs : steps (app (app (tapp t B) u1) u2) w).
  { eapply steps_trans;
      [cong (fun x => app (app (tapp x B) u1) u2); exact Hf |].
    econstructor 2; [apply S_app1, S_app1, S_tbeta |].
    eapply steps_trans; [cong (fun x => app (app x u1) u2); exact Hg |].
    econstructor 2; [apply S_app1, S_beta, Hv1 |].
    eapply steps_trans; [cong (fun x => app x u2); exact Hh |].
    econstructor 2; [apply S_beta, Hv2 | exact Hw]. }
  destruct Hr as [-> | ->]; auto.
Qed.

Example canonicity_example :
  steps (app (app (tapp cfls bool_ty) ctru) cfls) cfls.
Proof.
  econstructor 2; [apply S_app1, S_app1, S_tbeta | cbn].
  econstructor 2; [apply S_app1, S_beta; constructor | cbn].
  econstructor 2; [apply S_beta; constructor | constructor].
Qed.
