(** Substitution, dimension substitution and renaming commuted past
    the equivalences of `Equivalences.v` and the steps of the
    composition in Glue types of `ComGlue.v`, over any rung's syntax.
    A functor over the module type [LawsSyntax] of
    `ComGlueLawsSyntax.v`, the names and laws its proofs use, and the
    rung's own [Equivalences] and [ComGlue] modules; a rung's
    `RowLaws.v` gives the fields, and its `ComGlueLaws.v` includes
    [Make] at that row.

    Each proof is the rungs' own, but for one change: where a rung's
    proof computes a substitution with [cbn], here [comp] rewrites with
    the computation rules until none applies, and a proof that ended in
    [now] ends in [comp] and [reflexivity].

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.3 (dimension substitution, p. 436), §2.6
    (term substitution, p. 441) and §2.11 (the Kan operation of Glue
    types, pp. 448–449); the lemmas of C2's to C5's [ComGlueLaws.v],
    and the module type and functor of the reuse pilot
    (`docs/experiments/cubical-reuse.md`, "`ComGlueLaws.v` whole, with
    `ComGlue.v`").

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Loquat.LibRen Require Import Renamings.
From Loquat.LibCubical Require Equivalences ComGlue ComGlueLawsSyntax.


Module Make (Import R : Loquat.LibCubical.ComGlueLawsSyntax.LawsSyntax)
  (Import E : Loquat.LibCubical.Equivalences.EquivDefs R)
  (Import G : Loquat.LibCubical.ComGlue.GlueDefs R E).

(** What [cbn] computes in the rungs' proofs: each substitution at
    each former, until none applies. *)
Local Ltac comp :=
  repeat progress rewrite ?hcom_def, ?dsubst_d0, ?dsubst_d1, ?dsubst_dvar, ?dup_0,
    ?csubst_ceq, ?csubst_cor, ?csubst_call, ?up_0, ?up_S,
    ?ty_dsubst_TSigma, ?ty_dsubst_TPi, ?ty_dsubst_TPath, ?tm_dsubst_var,
    ?tm_dsubst_app, ?tm_dsubst_pair, ?tm_dsubst_fst, ?tm_dsubst_snd,
    ?tm_dsubst_plam, ?tm_dsubst_papp, ?tm_dsubst_com, ?tm_dsubst_tsplit,
    ?tm_dsubst_glue, ?tm_dsubst_unglue,
    ?ty_ren_TSigma, ?ty_ren_TPi, ?ty_ren_TPath, ?tm_ren_var, ?tm_ren_app,
    ?tm_ren_pair, ?tm_ren_fst, ?tm_ren_snd, ?tm_ren_plam, ?tm_ren_papp,
    ?tm_ren_com, ?tm_ren_tsplit, ?tm_ren_glue, ?tm_ren_unglue,
    ?ty_subst_TSigma, ?ty_subst_TPi, ?ty_subst_TPath, ?tm_subst_var,
    ?tm_subst_app, ?tm_subst_pair, ?tm_subst_fst, ?tm_subst_snd,
    ?tm_subst_plam, ?tm_subst_papp, ?tm_subst_com, ?tm_subst_tsplit,
    ?tm_subst_glue, ?tm_subst_unglue.

(** * Equivalences *)

(** A term weakened past a bound variable, then renamed under it, as
    [ContextLaws.v]'s [ty_ren_up_shift] for types. *)
Lemma tm_ren_up_shift xi t :
  tm_ren (up_ren xi) (tm_ren S t) = tm_ren S (tm_ren xi t).
Proof. rewrite !tm_ren_comp; comp; reflexivity. Qed.

Lemma ty_dsubst_contractible sigma A :
  ty_dsubst sigma (contractible A) = contractible (ty_dsubst sigma A).
Proof.
  unfold contractible; comp.
  rewrite !ty_dsubst_ren, ty_dsubst_up_shift, !ty_dsubst_ren; comp; reflexivity.
Qed.

Lemma ty_ren_contractible xi A :
  ty_ren xi (contractible A) = contractible (ty_ren xi A).
Proof.
  unfold contractible; comp.
  rewrite ty_ren_dshift, !ty_ren_up_shift; comp; reflexivity.
Qed.

Lemma ty_subst_contractible tau A :
  ty_subst tau (contractible A) = contractible (ty_subst tau A).
Proof.
  unfold contractible; comp.
  rewrite ty_subst_dshift, !ty_subst_up_shift; comp; reflexivity.
Qed.

Lemma ty_dsubst_hfiber sigma T B f b :
  ty_dsubst sigma (hfiber T B f b)
  = hfiber (ty_dsubst sigma T) (ty_dsubst sigma B) (tm_dsubst sigma f)
      (tm_dsubst sigma b).
Proof.
  unfold hfiber; comp.
  rewrite ty_dsubst_up_shift, !ty_dsubst_ren, !tm_dsubst_ren; comp; reflexivity.
Qed.

Lemma ty_ren_hfiber xi T B f b :
  ty_ren xi (hfiber T B f b)
  = hfiber (ty_ren xi T) (ty_ren xi B) (tm_ren xi f) (tm_ren xi b).
Proof.
  unfold hfiber; comp.
  rewrite ty_ren_dshift, ty_ren_up_shift, !tm_ren_up_shift; comp; reflexivity.
Qed.

Lemma ty_subst_hfiber tau T B f b :
  ty_subst tau (hfiber T B f b)
  = hfiber (ty_subst tau T) (ty_subst tau B) (tm_subst tau f) (tm_subst tau b).
Proof.
  unfold hfiber; comp.
  rewrite ty_subst_dshift, ty_subst_up_shift, !tm_subst_up_shift; comp; reflexivity.
Qed.

Lemma ty_dsubst_equiv sigma T B :
  ty_dsubst sigma (equiv T B) = equiv (ty_dsubst sigma T) (ty_dsubst sigma B).
Proof.
  unfold equiv; comp.
  rewrite ty_dsubst_contractible, ty_dsubst_hfiber, !ty_dsubst_ren; comp; reflexivity.
Qed.

Lemma ty_ren_equiv xi T B :
  ty_ren xi (equiv T B) = equiv (ty_ren xi T) (ty_ren xi B).
Proof.
  unfold equiv; comp.
  rewrite ty_ren_contractible, ty_ren_hfiber, !ty_ren_up_shift; comp; reflexivity.
Qed.

Lemma ty_subst_equiv tau T B :
  ty_subst tau (equiv T B) = equiv (ty_subst tau T) (ty_subst tau B).
Proof.
  unfold equiv; comp.
  rewrite ty_subst_contractible, ty_subst_hfiber, !ty_subst_up_shift; comp; reflexivity.
Qed.

(** * The steps of the composition in Glue types *)

Lemma tm_dsubst_glue_to_fiber sigma a f g :
  tm_dsubst sigma (glue_to_fiber a f g)
  = glue_to_fiber (csubst sigma a) (tm_dsubst sigma f) (tm_dsubst sigma g).
Proof. unfold glue_to_fiber; comp; rewrite tm_dsubst_up_shift; comp; reflexivity. Qed.

Lemma tm_ren_glue_to_fiber xi a f g :
  tm_ren xi (glue_to_fiber a f g)
  = glue_to_fiber a (tm_ren xi f) (tm_ren xi g).
Proof. unfold glue_to_fiber; comp; rewrite tm_ren_dshift; comp; reflexivity. Qed.

Lemma tm_subst_glue_to_fiber tau a f g :
  tm_subst tau (glue_to_fiber a f g)
  = glue_to_fiber a (tm_subst tau f) (tm_subst tau g).
Proof. unfold glue_to_fiber; comp; rewrite tm_subst_dshift; comp; reflexivity. Qed.

Lemma tm_dsubst_contr_extend sigma A c b x :
  tm_dsubst sigma (contr_extend A c b x)
  = contr_extend (ty_dsubst sigma A) (tm_dsubst sigma c) (csubst sigma b)
      (tm_dsubst sigma x).
Proof.
  unfold contr_extend; comp.
  rewrite ty_dsubst_up_shift, !tm_dsubst_up_shift; comp; reflexivity.
Qed.

Lemma tm_ren_contr_extend xi A c b x :
  tm_ren xi (contr_extend A c b x)
  = contr_extend (ty_ren xi A) (tm_ren xi c) b (tm_ren xi x).
Proof.
  unfold contr_extend; comp.
  rewrite ty_ren_dshift, !tm_ren_dshift; comp; reflexivity.
Qed.

Lemma tm_subst_contr_extend tau A c b x :
  tm_subst tau (contr_extend A c b x)
  = contr_extend (ty_subst tau A) (tm_subst tau c) b (tm_subst tau x).
Proof.
  unfold contr_extend; comp.
  rewrite ty_subst_dshift, !tm_subst_dshift; comp; reflexivity.
Qed.

Lemma tm_dsubst_wglue sigma a f B h b c g :
  tm_dsubst sigma (wglue a f B h b c g)
  = wglue (csubst sigma a) (tm_dsubst sigma f) (ty_dsubst sigma B)
      (tm_dsubst sigma h) (tm_dsubst sigma b) (csubst sigma c) (tm_dsubst sigma g).
Proof.
  unfold wglue; comp.
  rewrite ty_dsubst_up_shift, !csubst_up_shift, !tm_dsubst_up_shift; comp; reflexivity.
Qed.

Lemma tm_ren_wglue xi a f B h b c g :
  tm_ren xi (wglue a f B h b c g)
  = wglue a (tm_ren xi f) (ty_ren xi B) (tm_ren xi h) (tm_ren xi b) c
      (tm_ren xi g).
Proof.
  unfold wglue; comp.
  rewrite ty_ren_dshift, !tm_ren_dshift; comp; reflexivity.
Qed.

Lemma tm_subst_wglue tau a f B h b c g :
  tm_subst tau (wglue a f B h b c g)
  = wglue a (tm_subst tau f) (ty_subst tau B) (tm_subst tau h) (tm_subst tau b) c
      (tm_subst tau g).
Proof.
  unfold wglue; comp.
  rewrite ty_subst_dshift, !tm_subst_dshift; comp; reflexivity.
Qed.

Lemma tm_dsubst_icom_glue sigma a T f B r r' c t b :
  tm_dsubst sigma (icom_glue a T f B r r' c t b)
  = icom_glue (csubst (dup sigma) a) (ty_dsubst (dup sigma) T)
      (tm_dsubst (dup sigma) f) (ty_dsubst (dup sigma) B) (dsubst sigma r)
      (dsubst sigma r') (csubst sigma c) (tm_dsubst (dup sigma) t)
      (tm_dsubst sigma b).
Proof.
  unfold icom_glue, equiv_fun.
  rewrite tm_dsubst_wglue, tm_dsubst_contr_extend, tm_dsubst_glue_to_fiber,
    ty_dsubst_hfiber; comp.
  rewrite !csubst_csubst1, !tm_dsubst_dsubst1, !ty_dsubst_dsubst1; comp; reflexivity.
Qed.

Lemma tm_ren_icom_glue xi a T f B r r' c t b :
  tm_ren xi (icom_glue a T f B r r' c t b)
  = icom_glue a (ty_ren xi T) (tm_ren xi f) (ty_ren xi B) r r' c
      (tm_ren xi t) (tm_ren xi b).
Proof.
  unfold icom_glue, equiv_fun.
  rewrite tm_ren_wglue, tm_ren_contr_extend, tm_ren_glue_to_fiber,
    ty_ren_hfiber; comp.
  rewrite !tm_ren_dsubst1, !ty_ren_dsubst1; comp; reflexivity.
Qed.

Lemma tm_subst_icom_glue tau a T f B r r' c t b :
  tm_subst tau (icom_glue a T f B r r' c t b)
  = icom_glue a (ty_subst (dlift tau) T) (tm_subst (dlift tau) f)
      (ty_subst (dlift tau) B) r r' c (tm_subst (dlift tau) t) (tm_subst tau b).
Proof.
  unfold icom_glue, equiv_fun.
  rewrite tm_subst_wglue, tm_subst_contr_extend, tm_subst_glue_to_fiber,
    ty_subst_hfiber; comp.
  rewrite !tm_subst_dsubst1, !ty_subst_dsubst1; comp; reflexivity.
Qed.

(** * The composition in Glue types *)

Lemma tm_dsubst_com_glue sigma a T f B r r' c t b :
  tm_dsubst sigma (com_glue a T f B r r' c t b)
  = com_glue (csubst (dup sigma) a) (ty_dsubst (dup sigma) T)
      (tm_dsubst (dup sigma) f) (ty_dsubst (dup sigma) B) (dsubst sigma r)
      (dsubst sigma r') (csubst sigma c) (tm_dsubst (dup sigma) t)
      (tm_dsubst sigma b).
Proof.
  unfold com_glue; rewrite tm_dsubst_icom_glue; comp.
  rewrite tm_dsubst_fill, !csubst_up_shift; comp; reflexivity.
Qed.

Lemma tm_ren_com_glue xi a T f B r r' c t b :
  tm_ren xi (com_glue a T f B r r' c t b)
  = com_glue a (ty_ren xi T) (tm_ren xi f) (ty_ren xi B) r r' c
      (tm_ren xi t) (tm_ren xi b).
Proof.
  unfold com_glue; rewrite tm_ren_icom_glue; comp.
  rewrite tm_ren_fill; comp; reflexivity.
Qed.

Lemma tm_subst_com_glue tau a T f B r r' c t b :
  tm_subst tau (com_glue a T f B r r' c t b)
  = com_glue a (ty_subst (dlift tau) T) (tm_subst (dlift tau) f)
      (ty_subst (dlift tau) B) r r' c (tm_subst (dlift tau) t) (tm_subst tau b).
Proof.
  unfold com_glue; rewrite tm_subst_icom_glue; comp.
  rewrite tm_subst_fill; comp; reflexivity.
Qed.

End Make.

(** The lemmas of [Make] at a row, as a module type, so that a functor
    over it takes a rung's own [ComGlueLaws] module. *)
Module Type LawsDefs (R : Loquat.LibCubical.ComGlueLawsSyntax.LawsSyntax)
  (E : Loquat.LibCubical.Equivalences.EquivDefs R)
  (G : Loquat.LibCubical.ComGlue.GlueDefs R E).
  Include Make R E G.
End LawsDefs.
