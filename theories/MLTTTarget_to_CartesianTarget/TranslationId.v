(** Part (t4a) of docs/plans/d4-d5-cons.md: two of the five
    hypotheses of TranslationTyping.v's [tr_decl] hold, the induction's
    cases at D5's rules of reflexivity. D5's [tRefl A x] goes to C5's
    [trefl x], the pair of the true cofibration and the constant path
    at [x], typed at C5's identity type by TransportTyping.v's
    [has_ty_trefl] ([tr_refl_case]); two such pairs at convertible
    ends are convertible, by C5's rule of the pairs' congruence
    ([tr_refl_cong_case]). The cases at J's rules hold by TranslationJ.v.

    Source: Written here, by the route of the owner's decision of
    2026-11-16 (docs/process/decisions-archive.md): D4's and D5's Cons
    under univalence by a translation into C5.

    System: MLTTTarget_to_CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Typing Presupposition TransportTyping ScontrData KanSystems.
From Loquat.MLTTTarget_to_CartesianTarget Require Import Translation TranslationForms TranslationTyping.

Module T := Loquat.CartesianTarget.Typing.
Module K := Loquat.CartesianTarget.KanSystems.

(** D5's reflexivity is typed in C5 at its identity type. *)
Lemma tr_refl_case phi : refl_case phi.
Proof.
  intros Γ A x HA [_ Hx]; split; [reflexivity |].
  exact (TransportTyping.has_ty_trefl _ _ _ _ HA Hx).
Qed.

(** D5's reflexivities at convertible types and ends are convertible
    in C5: the same cofibration, and constant paths at convertible
    ends. *)
Lemma tr_refl_cong_case phi : refl_cong_case phi.
Proof.
  intros Γ A A' x x' HAA' [_ [_ Hxx']]; split; [reflexivity | split; [reflexivity |]].
  unfold PtyEq in HAA'; cbn [tr_tm tr_ty].
  destruct (Presupposition.ty_eq_wf_ty _ _ _ _ HAA') as [HA _].
  destruct (Presupposition.tm_eq_has_ty _ _ _ _ _ Hxx') as [Hx _].
  assert (Hp : forall psi, incl phi psi ->
    T.has_ty psi (tr_ctx Γ) (C.plam (C.tm_dshift (tr_tm x)))
      (C.TPath (C.ty_dshift (tr_ty A)) (tr_tm x) (tr_tm x))).
  { intros psi Hi.
    apply TransportTyping.refl_path_typed;
      [exact (K.wf_ty_incl _ _ _ _ HA Hi) | exact (K.has_ty_incl _ _ _ _ _ Hx Hi) |].
    apply T.E_refl, (K.has_ty_incl _ _ _ _ _ Hx Hi). }
  apply T.E_idpair;
    [exact (TransportTyping.has_ty_trefl _ _ _ _ HA Hx) | apply Loquat.CartesianInterval_Conj.CofEquality.cof_eq_refl | |].
  - apply T.E_plam; [apply Hp; now intros z Hz |].
    exact (ScontrData.tm_eq_dshift _ _ _ _ _ Hxx').
  - apply T.E_refl, Hp; intros z Hz; now right.
Qed.
