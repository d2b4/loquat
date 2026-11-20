(** The fibres of the constant map from the code of unit, in D5, at the
    declarative instance (part (m3) of docs/plans/d5-lem.md, with
    ExcludedMiddlePaths.v and ExcludedMiddleUnit.v): the map
    [unit_fun l x], constant at [x], applied computes to [x]
    ([conv_unit_fun_app]); its fibre over [y], [unit_fib l X x y], is
    well formed ([wft_unit_fib]), with the element [(tt, q)] for
    [q : Id X x y] ([unit_pair], [ty_unit_pair]) and the centre
    [(tt, g(x)⁻¹·g(y))] ([unit_centre], [ty_unit_centre]); and every
    element [w] of it is [(tt, snd w)], by the η-laws of Σ and unit
    ([conv_unit_pair_eta]).

    Source: Written here, following the HoTT book (Univalent Foundations
    Program, Homotopy Type Theory: Univalent Foundations of Mathematics,
    first edition, the online build held here), whose fibres
    LibLogRel.UnivalenceAxioms states.

    System: MLTTTarget. Layer: specification.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericTyping DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import WeakDeclarativeInstance.
From Loquat.MLTTTarget.TypingProperties Require DeclarativeBoundaries.
From Loquat.LibLogRel Require SigIdGenericDerived UnivalenceAxioms.

From Loquat.MLTTTarget Require Import ExcludedMiddlePaths.

Import DeclarativeTypingData WeakDeclarativeTypingProperties.

(** ** The fibre's terms *)

(** The constant map at [x], [λ (_ : El (cUnit l)), x]. *)
Definition unit_fun (l : nat) (x : term) : term := tLambda (tEl (cUnit l)) x⟨↑⟩.

(** The fibre's family over the decoding of the unit code. *)
Definition unit_fam (l : nat) (X x y : term) : term :=
  tId X⟨↑⟩ (tApp (unit_fun l x)⟨↑⟩ (tRel 0)) y⟨↑⟩.

(** The fibre of [unit_fun l x] over [y]. *)
Definition unit_fib (l : nat) (X x y : term) : term := tSig (tEl (cUnit l)) (unit_fam l X x y).

(** The element [(tt, q)] of the fibre over [y], for [q : Id X x y]. *)
Definition unit_pair (l : nat) (X x y q : term) : term :=
  tPair (tEl (cUnit l)) (unit_fam l X x y) tTt q.

(** The centre of the fibre over [y]. *)
Definition unit_centre (l : nat) (X p x y : term) : term := unit_pair l X x y (pnorm X p x y).

Lemma unit_fun_ren l x ρ : (unit_fun l x)⟨ρ⟩ = unit_fun l x⟨ρ⟩.
Proof. unfold unit_fun; cbn; f_equal; now asimpl. Qed.

Lemma unit_fib_subst l X x y σ : (unit_fib l X x y)[σ] = unit_fib l X[σ] x[σ] y[σ].
Proof. unfold unit_fib, unit_fam, unit_fun; cbn; f_equal; now asimpl. Qed.

Lemma unit_pair_subst l X x y q σ :
  (unit_pair l X x y q)[σ] = unit_pair l X[σ] x[σ] y[σ] q[σ].
Proof. unfold unit_pair, unit_fam, unit_fun; cbn; f_equal; now asimpl. Qed.

Lemma unit_centre_subst l X p x y σ :
  (unit_centre l X p x y)[σ] = unit_centre l X[σ] p[σ] x[σ] y[σ].
Proof. unfold unit_centre; now rewrite unit_pair_subst, pnorm_subst. Qed.

(** ** Typing *)

(** Equations between substituted terms, by the substitution laws. *)
Ltac subst_eq := first
  [ cbn - [unit_fib unit_centre unit_pair pnorm pcomp pcomp_inv];
    rewrite ?unit_fib_subst, ?unit_centre_subst, ?unit_pair_subst, ?pnorm_subst,
      ?pcomp_subst, ?pcomp_inv_subst;
    asimpl; rewrite ?rinstInst'_term; reflexivity
  | rewrite ?rinstInst'_term;
    rewrite ?unit_fib_subst, ?unit_centre_subst, ?unit_pair_subst, ?pnorm_subst,
      ?pcomp_subst, ?pcomp_inv_subst;
    asimpl; rewrite ?rinstInst'_term; reflexivity
  | unfold pcomp_inv, pcomp, pnorm, papp, unit_centre, unit_pair, unit_fib, unit_fam, unit_fun,
      UnivalenceAxioms.isContr, UnivalenceAxioms.isProp, UnivalenceAxioms.fiber,
      UnivalenceAxioms.isEquiv;
    asimpl; rewrite ?rinstInst'_term; reflexivity ].

Lemma wft_El_unit {Γ} l : [|-[de] Γ] -> [Γ |-[de] tEl (cUnit l)].
Proof. intros HΓ; apply (wfTypeEl (l := l)), wfTermcUnit, HΓ. Qed.

Lemma ty_tt_El {Γ} l : [|-[de] Γ] -> [Γ |-[de] tTt : tEl (cUnit l)].
Proof. intros HΓ; eapply wfTermConv; [now apply wfTermTt | apply TypeSym; now apply TypeElUnit]. Qed.

Lemma ty_unit_fun {Γ} l X x : [Γ |-[de] X] -> [Γ |-[de] x : X] ->
  [Γ |-[de] unit_fun l x : tProd (tEl (cUnit l)) X⟨↑⟩].
Proof.
  intros HX Hx; pose proof (wft_El_unit l (DeclarativeBoundaries.boundary_ty_ctx HX)) as HE.
  apply wfTermLam; [exact HE |]; now apply SigIdGenericDerived.ty_wk1.
Qed.

(** The constant map applied computes. *)
Lemma conv_unit_fun_app {Γ} l X x u : [Γ |-[de] X] -> [Γ |-[de] x : X] ->
  [Γ |-[de] u : tEl (cUnit l)] -> [Γ |-[de] tApp (unit_fun l x) u ≅ x : X].
Proof.
  intros HX Hx Hu; pose proof (wft_El_unit l (DeclarativeBoundaries.boundary_ty_ctx HX)) as HE.
  pose proof (TermBRed HE (SigIdGenericDerived.ty_wk1 HE Hx) Hu) as H.
  replace (x⟨↑⟩[u..]) with x in H by subst_eq.
  replace (X⟨↑⟩[u..]) with X in H by subst_eq.
  exact H.
Qed.

Lemma wft_unit_fam {Γ} l X x y : [Γ |-[de] X] -> [Γ |-[de] x : X] -> [Γ |-[de] y : X] ->
  [Γ ,, tEl (cUnit l) |-[de] unit_fam l X x y].
Proof.
  intros HX Hx Hy; pose proof (wft_El_unit l (DeclarativeBoundaries.boundary_ty_ctx HX)) as HE.
  assert [Γ ,, tEl (cUnit l) |-[de] (unit_fun l x)⟨↑⟩ : tProd (tEl (cUnit l)) X⟨↑⟩⟨↑⟩] as Hf.
  { refine (ty_eq (SigIdGenericDerived.ty_wk1 HE (ty_unit_fun l X x HX Hx)) _); subst_eq. }
  assert [Γ ,, tEl (cUnit l) |-[de] tRel 0 : tEl (cUnit l)] as Hv.
  { refine (ty_eq (SigIdGenericDerived.ty_var0 HE) _); subst_eq. }
  apply wftTypeId; [now apply SigIdGenericDerived.wft_wk1 | | now apply SigIdGenericDerived.ty_wk1].
  refine (ty_eq (wfTermApp Hf Hv) _); subst_eq.
Qed.

Lemma wft_unit_fib {Γ} l X x y : [Γ |-[de] X] -> [Γ |-[de] x : X] -> [Γ |-[de] y : X] ->
  [Γ |-[de] unit_fib l X x y].
Proof.
  intros HX Hx Hy; apply wfTypeSig; [apply wft_El_unit, (DeclarativeBoundaries.boundary_ty_ctx HX) |].
  now apply wft_unit_fam.
Qed.

(** The fibre's family at an element of the unit code is [Id X x y]. *)
Lemma conv_unit_fam_inst {Γ} l X x y u : [Γ |-[de] X] -> [Γ |-[de] x : X] -> [Γ |-[de] y : X] ->
  [Γ |-[de] u : tEl (cUnit l)] -> [Γ |-[de] (unit_fam l X x y)[u..] ≅ tId X x y].
Proof.
  intros HX Hx Hy Hu.
  replace ((unit_fam l X x y)[u..]) with (tId X (tApp (unit_fun l x) u) y) by subst_eq.
  apply TypeIdCong; [now apply TypeRefl | now apply conv_unit_fun_app | now apply TermRefl].
Qed.

Lemma ty_unit_pair {Γ} l X x y q : [Γ |-[de] X] -> [Γ |-[de] x : X] -> [Γ |-[de] y : X] ->
  [Γ |-[de] q : tId X x y] -> [Γ |-[de] unit_pair l X x y q : unit_fib l X x y].
Proof.
  intros HX Hx Hy Hq; pose proof (DeclarativeBoundaries.boundary_ty_ctx HX) as HΓ.
  apply wfTermPair; [now apply wft_El_unit | now apply wft_unit_fam | now apply ty_tt_El |].
  eapply wfTermConv; [exact Hq |]; apply TypeSym, conv_unit_fam_inst; tea.
  now apply ty_tt_El.
Qed.

Lemma ty_unit_centre {Γ} l X p x y : [Γ |-[de] X] -> [Γ |-[de] p : UnivalenceAxioms.isProp X] ->
  [Γ |-[de] x : X] -> [Γ |-[de] y : X] -> [Γ |-[de] unit_centre l X p x y : unit_fib l X x y].
Proof. intros HX Hp Hx Hy; apply ty_unit_pair; tea; now apply ty_pnorm. Qed.

(** Every element of the fibre is [(tt, q)], by the η-laws of Σ and unit. *)
Lemma conv_unit_pair_eta {Γ} l X x y w : [Γ |-[de] X] -> [Γ |-[de] x : X] -> [Γ |-[de] y : X] ->
  [Γ |-[de] w : unit_fib l X x y] -> [Γ |-[de] unit_pair l X x y (tSnd w) ≅ w : unit_fib l X x y].
Proof.
  intros HX Hx Hy Hw; pose proof (DeclarativeBoundaries.boundary_ty_ctx HX) as HΓ.
  pose proof (wft_El_unit l HΓ) as HE; pose proof (wft_unit_fam l X x y HX Hx Hy) as HF.
  pose proof (wfTermFst Hw) as H1; pose proof (wfTermSnd Hw) as H2.
  eapply TermTrans; [| exact (TermPairEta Hw)].
  apply TermPairCong; [exact HE | now apply TypeRefl | now apply TypeRefl | now apply TypeRefl
    | now apply TypeRefl | |].
  - eapply TermConv; [| apply TypeSym; now apply TypeElUnit].
    apply TermUnitEta; [eapply wfTermConv; [now apply (ty_tt_El l) | now apply TypeElUnit] |].
    eapply wfTermConv; [exact H1 | now apply TypeElUnit].
  - apply TermRefl; eapply wfTermConv; [exact H2 |].
    eapply TypeTrans; [now apply conv_unit_fam_inst |].
    apply TypeSym, conv_unit_fam_inst; tea; now apply ty_tt_El.
Qed.

