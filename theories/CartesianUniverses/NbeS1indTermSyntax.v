(** The right side of C4's rule [E_s1ind_com] read past the four
    entries of [cs1envp] at the scrutinee's stage: the filler of a
    composition in the circle as the filler of its parts read there
    ([s1t_fill_eq]), and the term [s1ind_com] as the term composition
    along the line of NbeS1indLine.v's [s1line_eq], from the term
    side's tube and base read there ([s1t_com_term]), the composition
    that NbeS1indTermCom.v's [s1t_com_at] relates at every stage.

    Source: Written here, following C3's NbeS1indTermSyntax.v (CartesianCircle),
    unchanged but for C4's module of [s1ind_com]
    (part (n3d8d4b4e) of C4's Norm, docs/plans/c4-norm.md).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.KanEquations,
    CartesianUniverses.NbeS1indLine, CartesianUniverses.SubstLaws,
    CartesianUniverses.SyntaxLaws.

    License: MIT. *)

From Loquat.CartesianUniverses Require Import KanEquations NbeS1indLine SubstLaws SyntaxLaws.

(** The filler of a composition in the circle read past the four
    entries of [cs1envp] at the stage [d], as the filler of its parts
    read there. *)
Lemma s1t_fill_eq d tau r0 a0 t u :
  tm_ren (fun k => 4 + k) (tm_dsubst (dup d) (tm_subst (dlift tau) (fill TS1 r0 a0 t u))) =
  fill TS1 (dsubst d r0) (csubst d a0) (tm_ren (fun k => 4 + k) (tm_dsubst (dup d) (tm_subst (dlift tau) t)))
    (tm_ren (fun k => 4 + k) (tm_dsubst d (tm_subst tau u))).
Proof.
  unfold fill; cbn [tm_subst tm_dsubst tm_ren ty_subst ty_dsubst ty_ren]; f_equal.
  - destruct r0; reflexivity.
  - unfold cshift; rewrite !csubst_comp; apply csubst_ext; intros n; reflexivity.
  - rewrite tm_dsubst_ren; f_equal; rewrite !tm_dsubst_subst, !tm_dsubst_comp.
    rewrite (tm_dsubst_ext t (fun n => dsubst (dup (dup d)) (dup dshift n)) (fun n => dsubst (dup dshift) (dup d n)))
      by (intros [| n]; cbn; [reflexivity | destruct (d n); reflexivity]).
    apply tm_subst_ext; intros n; unfold dlift, tm_dshift; rewrite !tm_dsubst_comp.
    apply tm_dsubst_ext; intros m; cbn; destruct (d m); reflexivity.
  - rewrite tm_subst_dshift; unfold tm_dshift; rewrite tm_dsubst_ren; f_equal; rewrite !tm_dsubst_comp.
    apply tm_dsubst_ext; intros n; cbn; destruct (d n); reflexivity.
Qed.

Section TermSyntax.

Variables (delta sigma : stage) (tau' : nat -> tm) (C' : ty) (b' l' u' t' : tm).

Local Notation d := (dcomp sigma delta).
Local Notation zeta := (dcomp dshift (dcomp sigma delta)).
Local Notation R4 v := (tm_ren (fun k => 4 + k) (tm_dsubst d v)).
Local Notation R4t v := (tm_ren (fun k => 4 + k) (tm_dsubst (dup d) v)).
Local Notation xt := (R4t (tm_subst (dlift tau') t')).
Local Notation ut := (R4 (tm_subst tau' u')).
Local Notation L C0 tau0 F0 := (ty_subst1 F0 (ty_dshift (ty_ren (up_ren (fun k => 4 + k))
  (ty_dsubst (dcomp sigma delta) (ty_subst (up tau0) C0))))).

(** As in NbeS1indTermInst.v: the term side's tube and base, as the
    [s1ind]s of the terms read past the four entries. *)
Local Notation Tt := (R4t (tm_subst (dlift tau') (s1ind (ty_dshift C') (tm_dshift b') (tm_dsubst (dup dshift) l') t'))).
Local Notation Ut := (R4 (tm_subst tau' (s1ind C' b' l' u'))).

(** The term [s1ind_com] of the rule [E_s1ind_com], read past the four
    entries, is the composition along the line at the scrutinee's
    dimensions and cofibration read at the stage. *)
Lemma s1t_com_term r0 r0' a0 :
  R4 (tm_subst tau' (s1ind_com C' b' l' r0 r0' a0 t' u')) =
  com (L C' tau' (fill TS1 (dsubst d r0) (csubst d a0) xt ut)) (dsubst d r0) (dsubst d r0') (csubst d a0) Tt Ut.
Proof.
  unfold s1ind_com; cbn [tm_subst tm_dsubst tm_ren]; f_equal.
  rewrite <- s1t_fill_eq, s1line_eq; unfold ty_subst1, ty_dshift.
  rewrite ty_subst_comp, ty_dsubst_subst, ty_ren_subst, ty_dsubst_comp.
  rewrite (ty_dsubst_ext C' (fun n => dsubst (dup d) (dshift n)) zeta) by (intros n; reflexivity).
  apply ty_subst_ext; intros [| k]; cbn; [reflexivity |].
  unfold dlift, tm_dshift, s1line_rest; rewrite tm_dsubst_comp; reflexivity.
Qed.

End TermSyntax.
