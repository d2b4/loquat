(** The combined induction over the five judgments of C4, which its
    stability proofs share, as C3's.

    Source: Written here, for the judgments of [Typing.v]; C3's
    [Induction.v] (CartesianCircle), whose laws of filling and of the
    right sides of the Kan equations under the three substitutions are
    C4's [ComLaws.v] and [ComGlueLaws.v].

    System: CartesianUniverses. Layer: syntactic metatheory.
    Dependencies: CartesianUniverses.Typing,
    CartesianUniverses.ComGlueLaws.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export Typing ComGlueLaws.

Scheme wf_ctx_mut := Induction for wf_ctx Sort Prop
  with wf_ty_mut := Induction for wf_ty Sort Prop
  with has_ty_mut := Induction for has_ty Sort Prop
  with ty_eq_mut := Induction for ty_eq Sort Prop
  with tm_eq_mut := Induction for tm_eq Sort Prop.
Combined Scheme judg_mut from wf_ctx_mut, wf_ty_mut, has_ty_mut, ty_eq_mut,
  tm_eq_mut.
