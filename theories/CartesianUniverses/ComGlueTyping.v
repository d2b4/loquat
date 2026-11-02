(** The typing of the right side of C4's Kan equation of Glue types:
    when the left side has the premises of a [com], the incoherent
    composition [icom_glue] and the aligned composition [com_glue] have
    the type of the left side.

    Source: Written here, following C3's ComGlueTyping.v
    (CartesianCircle), whose statements and proofs hold unchanged over
    C4's judgments, and through it C2's ComGlueTyping.v (CartesianGlue),
    itself written for the equation of Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science 31,
    2021, published version, §2.7 ([adjust_com], p. 443) and §2.11 (pp.
    448–449), which states it with the typing of its left side only. The
    tube of the incoherent composition is the left side's tube at [r']
    and its base where [r = r']; there the [unglue]s of the base at [r]
    and at [r'] are equal, by [TypingInversion.v]'s argument for a term
    under the line's cofibration. Where [∀z.α] holds, the line is [T]
    all along. The proofs are LibCubical.ComGlueTyping's, taken at this
    row's judgments.

    System: CartesianUniverses. Layer: syntactic metatheory.
    Dependencies: CartesianUniverses.WeakGlueTyping,
    CartesianUniverses.TypingInversion, CartesianUniverses.ComGlueLaws,
    CartesianInterval.Stability, CartesianInterval.NormalEquiv,
    CartesianInterval.Entailment, LibCubical.ComGlueTyping, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability NormalEquiv Entailment.
From Loquat.CartesianUniverses Require Export WeakGlueTyping TypingInversion.
From Loquat.CartesianUniverses Require Import ComGlueLaws.
From Loquat.LibCubical Require ComGlueTyping.
Import ListNotations.

(** Where [∀z.α] holds, [α] holds at the fresh dimension. *)
Lemma entails_all_shift a psi : entails (cshift (call a) :: psi) a.
Proof.
  pose proof (E_all_elim (cshift (call a) :: psi) (csubst (dup dshift) a) (dvar 0)
    (E_hyp _ _ (in_eq _ _))) as H.
  now rewrite csubst1_var0_up_shift in H.
Qed.

(** The lemmas below are proved by LibCubical.ComGlueTyping's, taken at
    C1a's and this row's syntax, judgments, definitions and rules:
    [gen x] applies the library's [x] to them. *)

Local Notation gen x := (x dim cof ceq cor call cshift csubst1 cshift_ctx entails cof_le
  ty tm ty_dsubst1 tm_dsubst1 dshift_ctx TGlue app snd unglue tsplit com fill
  contractible hfiber equiv equiv_fun glue_to_fiber contr_extend wglue icom_glue com_glue
  wf_ty has_ty ty_eq tm_eq kan_ok
  (fun _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ _ _ _ => eq_refl)
  (fun _ _ _ _ => eq_refl) (fun _ _ _ _ _ _ _ _ => eq_refl)
  (fun _ _ _ _ _ _ _ _ _ => eq_refl) (fun _ _ _ _ _ _ _ _ _ => eq_refl)
  Entailment.E_hyp E_all_elim E_transport dim_conv_sym cof_le_tl cof_le_cons_r
  cof_le_incl entails_le entails_all_shift (fun r => ty_dsubst_equiv _) tm_dsubst1_split
  T_conv T_unglue T_split TE_sym TE_glue_face Typing.E_refl E_sym E_trans E_conv
  E_unglue E_split_l E_split_r E_com_tube E_com_refl
  wf_ty_dsubst1 has_ty_dsubst1 (proj1 (proj2 judg_cof_le)) wf_ty_incl has_ty_incl
  tm_eq_incl tm_eq_or ty_eq_dim tm_eq_dim tm_eq_dim_cof wf_glue_inv has_ty_kan
  has_ty_fill fill_tube fill_base
  (fun phi Gamma T B f b HT HB Hf Hb => hfiber_wf phi Gamma T B _ b HT HB (T_fst _ _ _ _ _ Hf) Hb)
  has_ty_contr_extend has_ty_glue_to_fiber has_ty_equiv_contr has_ty_wglue).

(** * The incoherent composition *)

(** The premises of the steps of the incoherent composition: the
    [com] of the [unglue]s, the tube [g] and its [unglue], and the
    fiber of [g]. *)
Lemma icom_glue_parts phi Gamma a T f B r r' c t b :
  kan_ok phi Gamma (TGlue a T f B) r r' c t b ->
  kan_ok phi Gamma B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b) /\
  has_ty (cor c (ceq r r') :: phi) Gamma (tsplit c (tm_dsubst1 r' t) (ceq r r') b)
    (TGlue (csubst1 r' a) (ty_dsubst1 r' T) (tm_dsubst1 r' f) (ty_dsubst1 r' B)) /\
  tm_eq (cor c (ceq r r') :: phi) Gamma
    (unglue (csubst1 r' a) (tm_dsubst1 r' f) (tsplit c (tm_dsubst1 r' t) (ceq r r') b))
    (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)) (ty_dsubst1 r' B) /\
  has_ty (cor c (ceq r r') :: csubst1 r' a :: phi) Gamma
    (glue_to_fiber (csubst1 r' a) (tm_dsubst1 r' f) (tsplit c (tm_dsubst1 r' t) (ceq r r') b))
    (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f))
       (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b))).
Proof. apply (gen LibCubical.ComGlueTyping.icom_glue_parts). Qed.

(** The incoherent composition has the type of the composition. *)
Lemma has_ty_icom_glue phi Gamma a T f B r r' c t b :
  kan_ok phi Gamma (TGlue a T f B) r r' c t b ->
  has_ty phi Gamma (icom_glue a T f B r r' c t b) (ty_dsubst1 r' (TGlue a T f B)).
Proof. apply (gen LibCubical.ComGlueTyping.has_ty_icom_glue). Qed.

(** * The aligned composition *)

(** Where [∀z.α] holds, the line is [T] all along, and the composition's
    premises hold in [T]. *)
Lemma kan_ok_glue_line phi Gamma a T f B r r' c t b :
  kan_ok phi Gamma (TGlue a T f B) r r' c t b -> kan_ok (call a :: phi) Gamma T r r' c t b.
Proof. apply (gen LibCubical.ComGlueTyping.kan_ok_glue_line). Qed.

(** The premises of the incoherent composition that [com_glue] is: the
    tube's second part is [T]'s filler where [∀z.α] holds, in the Glue
    type by its face rule. *)
Lemma kan_ok_com_glue phi Gamma a T f B r r' c t b :
  kan_ok phi Gamma (TGlue a T f B) r r' c t b ->
  kan_ok phi Gamma (TGlue a T f B) r r' (cor c (call a))
    (tsplit (cshift c) t (cshift (call a)) (fill T r c t b)) b.
Proof. apply (gen LibCubical.ComGlueTyping.kan_ok_com_glue). Qed.

(** The right side of the Kan equation of Glue types has the type of
    its left side. *)
Theorem has_ty_com_glue phi Gamma a T f B r r' c t b :
  kan_ok phi Gamma (TGlue a T f B) r r' c t b ->
  has_ty phi Gamma (com_glue a T f B r r' c t b) (ty_dsubst1 r' (TGlue a T f B)).
Proof. apply (gen LibCubical.ComGlueTyping.has_ty_com_glue). Qed.
