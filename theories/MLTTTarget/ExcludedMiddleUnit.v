(** The code of unit is equivalent to a proposition with an element, in
    D5, at the declarative instance (part (m3) of docs/plans/d5-lem.md,
    with ExcludedMiddlePaths.v and ExcludedMiddleUnitFibre.v): for a type
    [X] with [p : isProp X] and [x : X], [unit_equiv l X p x] is an
    element of [Equiv (El (cUnit l)) X] ([ty_unit_equiv]), in every
    well-formed context. The map is constant at [x]. The fibre over [y]
    is contractible ([ty_unit_contr]): its centre is [(tt, g(x)⁻¹·g(y))],
    and the path from it to [(tt, q)] is by J on [q] ([unit_contr_at]),
    whose case at [refl] carries the path [g(x)⁻¹·g(x) = refl] into the
    fibre by J ([unit_base]); every element of the fibre is of the form
    [(tt, q)] by the η-laws.

    Source: Written here, following the HoTT book (Univalent Foundations
    Program, Homotopy Type Theory: Univalent Foundations of Mathematics,
    first edition, the online build held here), whose equivalences
    and contractible fibres LibLogRel.UnivalenceAxioms states: Lemma
    3.3.2 (p. 112), a mere proposition [P] with [x₀ : P] is equivalent to
    [1], stated here from [1] to [P] with the book's map [g], and proved
    by contractible fibres, not by the book's quasi-inverses (Lemma
    3.3.3); the centre is the path [g(x)⁻¹·g(y)] of one step of the proof
    of Lemma 3.3.4 (p. 112).

    System: MLTTTarget. Layer: specification.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericTyping DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import WeakDeclarativeInstance.
From Loquat.MLTTTarget.TypingProperties Require DeclarativeBoundaries.
From Loquat.MLTTTarget Require Import ExcludedMiddlePaths ExcludedMiddleUnitFibre.
From Loquat.LibLogRel Require SigIdGenericDerived UnivalenceAxioms UnivalenceAxiomsTyping.
From Loquat.LibLogRel.Syntax Require PiLaws.

Import DeclarativeTypingData WeakDeclarativeTypingProperties.

(** ** The terms *)

(** The path from the centre to [(tt, refl)] in the fibre over [x], by
    J on [pcomp_inv]. *)
Definition unit_base (l : nat) (X p x : term) : term :=
  tIdElim (tId X x x) (pnorm X p x x)
    (tId (unit_fib l X⟨↑⟩⟨↑⟩ x⟨↑⟩⟨↑⟩ x⟨↑⟩⟨↑⟩) (unit_centre l X⟨↑⟩⟨↑⟩ p⟨↑⟩⟨↑⟩ x⟨↑⟩⟨↑⟩ x⟨↑⟩⟨↑⟩)
      (unit_pair l X⟨↑⟩⟨↑⟩ x⟨↑⟩⟨↑⟩ x⟨↑⟩⟨↑⟩ (tRel 1)))
    (tRefl (unit_fib l X x x) (unit_centre l X p x x))
    (tRefl X x) (pcomp_inv X x x (papp p x x)).

(** The path from the centre to [(tt, q)] in the fibre over [y], by J
    on [q]. *)
Definition unit_contr_at (l : nat) (X p x y q : term) : term :=
  tIdElim X x
    (tId (unit_fib l X⟨↑⟩⟨↑⟩ x⟨↑⟩⟨↑⟩ (tRel 1)) (unit_centre l X⟨↑⟩⟨↑⟩ p⟨↑⟩⟨↑⟩ x⟨↑⟩⟨↑⟩ (tRel 1))
      (unit_pair l X⟨↑⟩⟨↑⟩ x⟨↑⟩⟨↑⟩ (tRel 1) (tRel 0)))
    (unit_base l X p x) y q.

(** The fibre over [y] is contractible. *)
Definition unit_contr (l : nat) (X p x y : term) : term :=
  tPair (unit_fib l X x y)
    (tProd (unit_fib l X x y)⟨↑⟩ (tId (unit_fib l X x y)⟨↑⟩⟨↑⟩ (tRel 1) (tRel 0)))
    (unit_centre l X p x y)
    (tLambda (unit_fib l X x y) (unit_contr_at l X⟨↑⟩ p⟨↑⟩ x⟨↑⟩ y⟨↑⟩ (tSnd (tRel 0)))).

(** Each fibre of [unit_fun l x] is contractible. *)
Definition unit_isEquiv (l : nat) (X p x : term) : term :=
  tLambda X (unit_contr l X⟨↑⟩ p⟨↑⟩ x⟨↑⟩ (tRel 0)).

(** The equivalence, the map with the proof that it is one. *)
Definition unit_equiv (l : nat) (X p x : term) : term :=
  tPair (tProd (tEl (cUnit l)) X⟨↑⟩) (UnivalenceAxioms.isEquiv (tEl (cUnit l))⟨↑⟩ X⟨↑⟩ (tRel 0))
    (unit_fun l x) (unit_isEquiv l X p x).

(** ** Contractibility of the fibres *)

Lemma ty_unit_base {Γ} l X p x : [Γ |-[de] X] -> [Γ |-[de] p : UnivalenceAxioms.isProp X] ->
  [Γ |-[de] x : X] ->
  [Γ |-[de] unit_base l X p x
    : tId (unit_fib l X x x) (unit_centre l X p x x) (unit_pair l X x x (tRefl X x))].
Proof.
  intros HX Hp Hx; pose proof (DeclarativeBoundaries.boundary_ty_ctx HX) as HΓ.
  assert [Γ |-[de] tId X x x] as HI by now apply wftTypeId.
  assert [Γ |-[de] pnorm X p x x : tId X x x] as Hn by now apply ty_pnorm.
  pose proof (wft_J_ctx HI Hn) as HJ.
  assert [Γ ,, tId X x x ,, tId (tId X x x)⟨↑⟩ (pnorm X p x x)⟨↑⟩ (tRel 0) |-[de] X⟨↑⟩⟨↑⟩]
    as HX2 by now apply wft_wk2.
  assert [Γ ,, tId X x x ,, tId (tId X x x)⟨↑⟩ (pnorm X p x x)⟨↑⟩ (tRel 0) |-[de] x⟨↑⟩⟨↑⟩ : X⟨↑⟩⟨↑⟩]
    as Hx2 by now apply ty_wk2.
  assert [Γ ,, tId X x x ,, tId (tId X x x)⟨↑⟩ (pnorm X p x x)⟨↑⟩ (tRel 0)
    |-[de] p⟨↑⟩⟨↑⟩ : UnivalenceAxioms.isProp X⟨↑⟩⟨↑⟩] as Hp2.
  { rewrite <- !UnivalenceAxioms.isProp_ren; now apply ty_wk2. }
  eapply ty_J; [exact HI | exact Hn | | | now apply wfTermRefl | | subst_eq].
  - apply wftTypeId; [now apply wft_unit_fib | now apply ty_unit_centre | apply ty_unit_pair; tea].
    refine (ty_eq (SigIdGenericDerived.ty_var1 HI HJ) _); subst_eq.
  - refine (ty_eq (wfTermRefl (wft_unit_fib l X x x HX Hx Hx) (ty_unit_centre l X p x x HX Hp Hx Hx)) _).
    subst_eq.
  - exact (ty_pcomp_inv HX Hx Hx (ty_papp HX Hp Hx Hx)).
Qed.

Lemma ty_unit_contr_at {Γ} l X p x y q : [Γ |-[de] X] -> [Γ |-[de] p : UnivalenceAxioms.isProp X] ->
  [Γ |-[de] x : X] -> [Γ |-[de] y : X] -> [Γ |-[de] q : tId X x y] ->
  [Γ |-[de] unit_contr_at l X p x y q
    : tId (unit_fib l X x y) (unit_centre l X p x y) (unit_pair l X x y q)].
Proof.
  intros HX Hp Hx Hy Hq; pose proof (wft_J_ctx HX Hx) as HJ.
  assert [Γ ,, X ,, tId X⟨↑⟩ x⟨↑⟩ (tRel 0) |-[de] X⟨↑⟩⟨↑⟩] as HX2 by now apply wft_wk2.
  assert [Γ ,, X ,, tId X⟨↑⟩ x⟨↑⟩ (tRel 0) |-[de] x⟨↑⟩⟨↑⟩ : X⟨↑⟩⟨↑⟩] as Hx2 by now apply ty_wk2.
  assert [Γ ,, X ,, tId X⟨↑⟩ x⟨↑⟩ (tRel 0) |-[de] p⟨↑⟩⟨↑⟩ : UnivalenceAxioms.isProp X⟨↑⟩⟨↑⟩] as Hp2.
  { rewrite <- !UnivalenceAxioms.isProp_ren; now apply ty_wk2. }
  assert [Γ ,, X ,, tId X⟨↑⟩ x⟨↑⟩ (tRel 0) |-[de] tRel 1 : X⟨↑⟩⟨↑⟩] as Hv1
    by now apply SigIdGenericDerived.ty_var1.
  eapply ty_J; [exact HX | exact Hx | | | exact Hy | exact Hq | subst_eq].
  - apply wftTypeId; [now apply wft_unit_fib | now apply ty_unit_centre | apply ty_unit_pair; tea].
    refine (ty_eq (SigIdGenericDerived.ty_var0 HJ) _); subst_eq.
  - refine (ty_eq (ty_unit_base l X p x HX Hp Hx) _); subst_eq.
Qed.

(** The path from the centre to any element [w] of the fibre. *)
Lemma ty_unit_contr_w {Γ} l X p x y w : [Γ |-[de] X] -> [Γ |-[de] p : UnivalenceAxioms.isProp X] ->
  [Γ |-[de] x : X] -> [Γ |-[de] y : X] -> [Γ |-[de] w : unit_fib l X x y] ->
  [Γ |-[de] unit_contr_at l X p x y (tSnd w) : tId (unit_fib l X x y) (unit_centre l X p x y) w].
Proof.
  intros HX Hp Hx Hy Hw.
  assert [Γ |-[de] tSnd w : tId X x y] as Hs.
  { eapply wfTermConv; [exact (wfTermSnd Hw) |]; apply conv_unit_fam_inst; tea.
    exact (wfTermFst Hw). }
  eapply wfTermConv; [now apply ty_unit_contr_at |].
  apply TypeIdCong; [now apply TypeRefl, wft_unit_fib | now apply TermRefl, ty_unit_centre |].
  now apply conv_unit_pair_eta.
Qed.

Lemma ty_unit_contr {Γ} l X p x y : [Γ |-[de] X] -> [Γ |-[de] p : UnivalenceAxioms.isProp X] ->
  [Γ |-[de] x : X] -> [Γ |-[de] y : X] ->
  [Γ |-[de] unit_contr l X p x y : UnivalenceAxioms.isContr (unit_fib l X x y)].
Proof.
  intros HX Hp Hx Hy; pose proof (wft_unit_fib l X x y HX Hx Hy) as HF.
  assert [Γ ,, unit_fib l X x y |-[de] (unit_fib l X x y)⟨↑⟩] as HF1
    by now apply SigIdGenericDerived.wft_wk1.
  assert [Γ ,, unit_fib l X x y |-[de] X⟨↑⟩] as HX1 by now apply SigIdGenericDerived.wft_wk1.
  assert [Γ ,, unit_fib l X x y |-[de] x⟨↑⟩ : X⟨↑⟩] as Hx1 by now apply SigIdGenericDerived.ty_wk1.
  assert [Γ ,, unit_fib l X x y |-[de] y⟨↑⟩ : X⟨↑⟩] as Hy1 by now apply SigIdGenericDerived.ty_wk1.
  assert [Γ ,, unit_fib l X x y |-[de] p⟨↑⟩ : UnivalenceAxioms.isProp X⟨↑⟩] as Hp1.
  { rewrite <- UnivalenceAxioms.isProp_ren; now apply SigIdGenericDerived.ty_wk1. }
  assert [Γ ,, unit_fib l X x y |-[de] tRel 0 : unit_fib l X⟨↑⟩ x⟨↑⟩ y⟨↑⟩] as Hv.
  { refine (ty_eq (SigIdGenericDerived.ty_var0 HF) _); subst_eq. }
  unfold unit_contr; refine (ty_eq (wfTermPair HF _ (ty_unit_centre l X p x y HX Hp Hx Hy) _) _).
  - apply wfTypeProd; [exact HF1 |]; apply wftTypeId.
    + now apply SigIdGenericDerived.wft_wk1.
    + now apply SigIdGenericDerived.ty_var1.
    + now apply SigIdGenericDerived.ty_var0.
  - refine (ty_eq (wfTermLam (B := tId (unit_fib l X x y)⟨↑⟩ (unit_centre l X p x y)⟨↑⟩ (tRel 0))
      HF _) _).
    + refine (ty_eq (ty_unit_contr_w l _ _ _ _ _ HX1 Hp1 Hx1 Hy1 Hv) _); subst_eq.
    + subst_eq.
  - reflexivity.
Qed.

(** ** The equivalence *)

Lemma ty_unit_isEquiv {Γ} l X p x : [Γ |-[de] X] -> [Γ |-[de] p : UnivalenceAxioms.isProp X] ->
  [Γ |-[de] x : X] ->
  [Γ |-[de] unit_isEquiv l X p x : UnivalenceAxioms.isEquiv (tEl (cUnit l)) X (unit_fun l x)].
Proof.
  intros HX Hp Hx.
  assert [Γ ,, X |-[de] X⟨↑⟩] as HX1 by now apply SigIdGenericDerived.wft_wk1.
  assert [Γ ,, X |-[de] x⟨↑⟩ : X⟨↑⟩] as Hx1 by now apply SigIdGenericDerived.ty_wk1.
  assert [Γ ,, X |-[de] p⟨↑⟩ : UnivalenceAxioms.isProp X⟨↑⟩] as Hp1.
  { rewrite <- UnivalenceAxioms.isProp_ren; now apply SigIdGenericDerived.ty_wk1. }
  pose proof (ty_unit_contr l X⟨↑⟩ p⟨↑⟩ x⟨↑⟩ (tRel 0) HX1 Hp1 Hx1
    (SigIdGenericDerived.ty_var0 HX)) as Hc.
  unfold unit_isEquiv, UnivalenceAxioms.isEquiv; rewrite unit_fun_ren.
  exact (wfTermLam HX Hc).
Qed.

(** The equivalence, in every well-formed context. *)
Theorem ty_unit_equiv {Γ} l X p x : [Γ |-[de] X] -> [Γ |-[de] p : UnivalenceAxioms.isProp X] ->
  [Γ |-[de] x : X] -> [Γ |-[de] unit_equiv l X p x : UnivalenceAxioms.Equiv (tEl (cUnit l)) X].
Proof.
  intros HX Hp Hx; pose proof (wft_El_unit l (DeclarativeBoundaries.boundary_ty_ctx HX)) as HE.
  pose proof (ty_unit_fun l X x HX Hx) as Hf.
  assert [Γ |-[de] tProd (tEl (cUnit l)) X⟨↑⟩] as HP.
  { apply wfTypeProd; [exact HE | now apply SigIdGenericDerived.wft_wk1]. }
  unfold UnivalenceAxioms.Equiv, unit_equiv; apply wfTermPair; [exact HP | | exact Hf |].
  - apply UnivalenceAxiomsTyping.wft_isEquiv.
    + now apply SigIdGenericDerived.wft_wk1.
    + now apply SigIdGenericDerived.wft_wk1.
    + pose proof (SigIdGenericDerived.ty_var0 HP) as Hv; rewrite PiLaws.arr_ren in Hv; exact Hv.
  - pose proof (ty_unit_isEquiv l X p x HX Hp Hx) as Hi.
    refine (ty_eq Hi _); rewrite UnivalenceAxioms.isEquiv_subst; f_equal; now asimpl.
Qed.

