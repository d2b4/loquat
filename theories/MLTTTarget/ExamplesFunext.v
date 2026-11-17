(** Examples of function extensionality in D5, at the declarative
    instance: the context that assumes it is well formed, the axiom is a
    variable of its type, also after a local variable, and applied to
    the code of ℕ, the constant family of the code of unit and a proof
    that each member of that family is contractible, it gives the
    contractibility of the type of sections, a term of D5 typed in a
    context that assumes function extensionality and not univalence.

    Source: Written here, following the HoTT book (Univalent Foundations
    Program, Homotopy Type Theory: Univalent Foundations of Mathematics,
    first edition, the online build held here), §4.9, Definition 4.9.1
    (p. 146), for the statement of MLTTTarget.Funext.

    System: MLTTTarget. Layer: specification.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericTyping DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import DeclarativeProperties
  WeakDeclarativeInstance.
From Loquat.MLTTTarget Require Import Axioms Funext.
Import DeclarativeTypingData WeakDeclarativeTypingProperties.

(** The context assuming function extensionality at levels 0 and 1. *)
Example wf_funext_axioms_1 : [ |-[ de ] funext_axioms 1 ].
Proof. apply wfc_funext_axioms. Qed.

(** Function extensionality at level 0 is the variable of
    [funext_axioms 0]. *)
Example ty_funext_var : [ funext_axioms 0 |-[ de ] tRel 0 : Funext 0 ].
Proof.
  rewrite <- (Funext_ren 0 ↑) at 1.
  refine (wfVar _ (in_here _ _)).
  exact (wfc_funext_axioms 0).
Qed.

(** After a local variable of type ℕ, function extensionality at level
    0 of [funext_axioms 1] is the variable 2. *)
Example ty_funext_axiom_nat : [ funext_axioms 1 ,, tNat |-[ de ] tRel 2 : Funext 0 ].
Proof.
  refine (ty_funext_axiom
    (FunextContext_cons tNat (funext_axioms_FunextContext 1)) 0 _ _).
  - cbn; auto.
  - apply concons; [exact (wfc_funext_axioms 1) | apply wfTypeNat; exact (wfc_funext_axioms 1)].
Qed.

(** ** Function extensionality applied *)

(** The constant family of the code of unit over the code of ℕ. *)
Definition unit_family : term := tLambda (tEl (cNat 0)) (cUnit 0).

(** Each member of the family is contractible: its centre is [tTt],
    and every [y] is equal to it by [tRefl], since [y] is [tTt] by the
    η-law of unit. *)
Definition unit_family_contr : term :=
  tLambda (tEl (cNat 0))
    (tPair (tEl (cUnit 0))
      (tProd (tEl (cUnit 0)) (tId (tEl (cUnit 0)) (tRel 1) (tRel 0)))
      tTt (tLambda (tEl (cUnit 0)) (tRefl (tEl (cUnit 0)) tTt))).

Example ty_funext_unit_family :
  [ funext_axioms 0 |-[ de ]
      tApp (tApp (tApp (tRel 0) (cNat 0)) unit_family) unit_family_contr
    : isContr (tProd (tEl (cNat 0)) (tEl (tApp unit_family (tRel 0)))) ].
Proof.
  pose proof (wfc_funext_axioms (ta := de) 0) as HΓ.
  assert (H1 := wfTermApp ty_funext_var (wfTermcNat (l := 0) HΓ)).
  unfold Funext in H1; cbn in H1; rewrite !isContr_subst in H1; cbn in H1.
  assert (HA : [funext_axioms 0 |-[de] tEl (cNat 0)])
    by (eapply wfTypeEl, wfTermcNat; exact HΓ).
  assert (HΓA : [|-[de] funext_axioms 0 ,, tEl (cNat 0)]) by (apply concons; assumption).
  assert (HP : [funext_axioms 0 |-[de] unit_family : tProd (tEl (cNat 0)) (U 0)]).
  { unfold unit_family; apply wfTermLam; [exact HA|]. apply wfTermcUnit; exact HΓA. }
  assert (H2 := wfTermApp H1 HP).
  cbn in H2; rewrite !isContr_subst in H2; cbn in H2.
  set (Δ := funext_axioms 0 ,, tEl (cNat 0)) in *.
  assert (HUn : [Δ |-[de] tEl (cUnit 0)]) by (eapply wfTypeEl, wfTermcUnit; exact HΓA).
  assert (HΔU : [|-[de] Δ ,, tEl (cUnit 0)]) by (apply concons; assumption).
  assert (HUn' : [Δ ,, tEl (cUnit 0) |-[de] tEl (cUnit 0)])
    by (eapply wfTypeEl, wfTermcUnit; exact HΔU).
  assert (HElU : forall Θ, [|-[de] Θ] -> [Θ |-[de] tEl (cUnit 0) ≅ tUnit])
    by (intros; now apply TypeElUnit).
  (* The member of the family at [x] is contractible. *)
  assert (Hc : [Δ |-[de] tPair (tEl (cUnit 0))
      (tProd (tEl (cUnit 0)) (tId (tEl (cUnit 0)) (tRel 1) (tRel 0)))
      tTt (tLambda (tEl (cUnit 0)) (tRefl (tEl (cUnit 0)) tTt))
      : isContr (tEl (cUnit 0))]).
  { unfold isContr; cbn. apply wfTermPair; [exact HUn| | |].
    - apply wfTypeProd; [exact HUn'|]. apply wftTypeId.
      + eapply wfTypeEl, wfTermcUnit; apply concons; assumption.
      + refine (wfVar _ (in_there _ _ _ _ (in_here _ _))); apply concons; assumption.
      + refine (wfVar _ (in_here _ _)); apply concons; assumption.
    - eapply wfTermConv; [apply wfTermTt; exact HΓA|]. apply TypeSym, HElU, HΓA.
    - cbn. apply wfTermLam; [exact HUn|].
      eapply wfTermConv; [apply wfTermRefl; [exact HUn'|]|].
      + eapply wfTermConv; [apply wfTermTt; exact HΔU|]. apply TypeSym, HElU, HΔU.
      + apply TypeIdCong; [now apply TypeRefl| |].
        all: eapply TermConv; [|apply TypeSym, HElU, HΔU]; apply TermUnitEta.
        all: try (eapply wfTermConv; [apply wfTermTt; exact HΔU|];
          apply TypeRefl; apply wfTypeUnit; exact HΔU).
        all: eapply wfTermConv; [refine (wfVar HΔU (in_here _ _))|]; cbn;
          apply HElU, HΔU. }
  (* That member is the decoding of the family applied to [x], up to β. *)
  assert (HB : forall Θ k, [|-[de] Θ] -> [Θ |-[de] tRel k : tEl (cNat 0)] ->
    [Θ |-[de] tEl (cUnit 0) ≅ tEl (tApp (tLambda (tEl (cNat 0)) (cUnit 0)) (tRel k))]).
  { intros Θ k HΘ Hk; apply (TypeElCong (l := 0)), TermSym.
    assert (HN : [Θ |-[de] tEl (cNat 0)]) by (eapply wfTypeEl, wfTermcNat; exact HΘ).
    refine (TermBRed (B := U 0) HN _ Hk).
    apply wfTermcUnit, concons; assumption. }
  assert (Hconv : [Δ |-[de] isContr (tEl (cUnit 0))
    ≅ isContr (tEl (tApp (tLambda (tEl (cNat 0)) (cUnit 0)) (tRel 0)))]).
  { unfold isContr; cbn. apply TypeSigCong; [exact HUn| |].
    - apply HB; [exact HΓA|]. refine (wfVar HΓA (in_here _ _)).
    - apply TypePiCong; [exact HUn'| |].
      + apply HB; [exact HΔU|]. refine (wfVar HΔU (in_there _ _ _ _ (in_here _ _))).
      + assert (HΔUU : [|-[de] Δ ,, tEl (cUnit 0) ,, tEl (cUnit 0)])
          by (apply concons; assumption).
        apply TypeIdCong.
        * apply HB; [exact HΔUU|].
          refine (wfVar HΔUU (in_there _ _ _ _ (in_there _ _ _ _ (in_here _ _)))).
        * apply TermRefl; refine (wfVar HΔUU (in_there _ _ _ _ (in_here _ _))).
        * apply TermRefl; refine (wfVar HΔUU (in_here _ _)). }
  assert (Hh : [funext_axioms 0 |-[de] unit_family_contr
    : tProd (tEl (cNat 0)) (isContr (tEl (tApp (tLambda (tEl (cNat 0)) (cUnit 0)) (tRel 0))))]).
  { unfold unit_family_contr; apply wfTermLam; [exact HA|].
    eapply wfTermConv; [exact Hc | exact Hconv]. }
  pose proof (wfTermApp H2 Hh) as H3.
  rewrite isContr_subst in H3; cbn in H3. exact H3.
Qed.
