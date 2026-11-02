(** Typing of C4's weak glue: [wglue (α ↦ h) (b) (β ↦ g)] is in the
    Glue type when [h] is in the fiber over [b] where [α] holds, [g] is
    in the Glue type with [unglue g] equal to [b] where [β] holds, and
    [h] is [g]'s fiber where both hold.

    Source: Written here, following C3's WeakGlueTyping.v
    (CartesianCircle), whose statements and proofs hold unchanged over
    C4's judgments, and through it C2's WeakGlueTyping.v
    (CartesianGlue), itself written for the weak glue of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.11 (p. 448), which
    says that it is in the Glue type (where [α] holds, the composition
    in [B] is [f(fst h)] at its end) without a derivation.
    The proofs of the lemmas on [wglue] are LibCubical.WeakGlueTyping's,
    taken at this row's judgments.

    System: CartesianUniverses. Layer: syntactic metatheory.
    Dependencies: CartesianUniverses.FiberTyping,
    CartesianInterval.Stability, CartesianInterval.Entailment,
    LibCubical.WeakGlueTyping, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability Entailment.
From Loquat.CartesianUniverses Require Export FiberTyping.
From Loquat.LibCubical Require WeakGlueTyping.
Import ListNotations.

(** * Weak glue *)

Lemma papp_shift_plam psi Gamma B x y u :
  has_ty psi Gamma (plam (tm_dshift u)) (TPath (ty_dshift B) x y) -> has_ty psi Gamma u B ->
  tm_eq (cshift_ctx psi) (dshift_ctx Gamma) (papp (tm_dshift (plam (tm_dshift u))) (dvar 0))
    (tm_dshift u) (ty_dshift B).
Proof.
  intros H Hu; assert (Hb : has_ty (cshift_ctx (cshift_ctx psi)) (dshift_ctx (dshift_ctx Gamma))
    (tm_dsubst (dup dshift) (tm_dshift u)) (ty_dsubst (dup dshift) (ty_dshift B))).
  { rewrite tm_dsubst_up_shift, ty_dsubst_up_shift.
    exact (has_ty_dshift _ _ _ _ (has_ty_dshift _ _ _ _ Hu)). }
  pose proof (E_path_beta _ _ _ _ _ _ (dvar 0) (has_ty_dshift _ _ _ _ H) Hb) as E.
  now rewrite tm_dsubst1_fill_tube, ty_dsubst1_fill in E.
Qed.

Lemma tm_dsubst1_split r a t b u :
  tm_dsubst1 r (tsplit (cshift a) t (cshift b) u) =
  tsplit a (tm_dsubst1 r t) b (tm_dsubst1 r u).
Proof.
  unfold tm_dsubst1; cbn; fold (csubst1 r (cshift a)) (csubst1 r (cshift b)).
  now rewrite !csubst1_shift.
Qed.

(** Close an inclusion of cofibration contexts. *)
Ltac inc := intros ? ?; simpl in *; tauto.

(** The lemmas below are proved by LibCubical.WeakGlueTyping's, taken
    at C1a's and this row's syntax, judgments, definitions and rules:
    [gen x] applies the library's [x] to them. *)

Local Notation gen x := (x dim cof dvar d0 d1 cor cshift cshift_ctx entails cof_le
  ty tm ty_dsubst1 tm_dsubst1 ty_dshift tm_dshift dshift_ctx ty_ren tm_ren
  ty_subst1 TSigma TPath TGlue var app fst snd plam papp glue unglue tsplit
  com hcom hfiber equiv equiv_fun glue_to_fiber wglue wf_ty has_ty tm_eq kan_ok
  (fun _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ _ _ _ _ => eq_refl)
  (fun _ _ _ _ => eq_refl) (fun _ _ _ _ _ _ _ => eq_refl)
  (fun _ _ _ _ _ _ _ _ => eq_refl)
  Entailment.E_hyp Entailment.E_or_l cof_le_tl cof_le_cons_r ty_dsubst1_shift
  tm_dsubst1_shift papp_shift_end tm_dsubst1_split hfiber_path_ty
  T_fst T_snd T_papp T_glue T_unglue T_split E_sym E_trans E_papp0 E_papp1
  E_split_l E_split_r E_com_tube
  (fun phi Gamma A H => proj1 (proj2 judg_dsubst) phi Gamma A H dshift)
  has_ty_dshift has_ty_dsubst1 has_ty_cof_weaken
  (proj1 (proj2 (proj2 judg_cof_le))) wf_ty_incl has_ty_incl tm_eq_incl
  tm_eq_or wf_glue_inv has_ty_kan has_ty_papp_shift tm_eq_papp_shift
  papp_shift_plam glue_to_fiber_parts fiber_snd_eq).

(** The premises of the [com] of [wglue]. *)
Lemma kan_ok_wglue phi Gamma a T f B h b c g :
  wf_ty phi Gamma (TGlue a T f B) ->
  has_ty (a :: phi) Gamma h (hfiber T B (equiv_fun f) b) ->
  has_ty phi Gamma b B ->
  has_ty (c :: phi) Gamma g (TGlue a T f B) ->
  tm_eq (c :: phi) Gamma (unglue a f g) b B ->
  tm_eq (c :: a :: phi) Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) b) ->
  kan_ok phi Gamma (ty_dshift B) d1 d0 (cor a c)
    (tsplit (cshift a) (papp (tm_dshift (snd h)) (dvar 0)) (cshift c) (tm_dshift (unglue a f g)))
    b.
Proof. apply (gen LibCubical.WeakGlueTyping.kan_ok_wglue). Qed.

(** Where [α] holds, the equivalence takes the first component of [h]
    to the base of [wglue]: its [com] is the tube there, the fiber's
    path at [0], which ends at the image of the first component. *)
Lemma wglue_fun_eq phi Gamma a T f B h b c g :
  wf_ty phi Gamma (TGlue a T f B) ->
  has_ty (a :: phi) Gamma h (hfiber T B (equiv_fun f) b) ->
  has_ty phi Gamma b B ->
  has_ty (c :: phi) Gamma g (TGlue a T f B) ->
  tm_eq (c :: phi) Gamma (unglue a f g) b B ->
  tm_eq (c :: a :: phi) Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) b) ->
  tm_eq (a :: phi) Gamma (app (equiv_fun f) (fst h))
    (hcom B d1 d0 (cor a c)
       (tsplit (cshift a) (papp (tm_dshift (snd h)) (dvar 0))
          (cshift c) (tm_dshift (unglue a f g)))
       b) B.
Proof. apply (gen LibCubical.WeakGlueTyping.wglue_fun_eq). Qed.

(** [wglue (α ↦ h) (b) (β ↦ g)] is in the Glue type when [h] is in the
    fiber over [b] where [α] holds, [g] is in the Glue type with
    [unglue g] equal to [b] where [β] holds, and [h] is [g]'s fiber
    where both hold. *)
Lemma has_ty_wglue phi Gamma a T f B h b c g :
  wf_ty phi Gamma (TGlue a T f B) ->
  has_ty (a :: phi) Gamma h (hfiber T B (equiv_fun f) b) ->
  has_ty phi Gamma b B ->
  has_ty (c :: phi) Gamma g (TGlue a T f B) ->
  tm_eq (c :: phi) Gamma (unglue a f g) b B ->
  tm_eq (c :: a :: phi) Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) b) ->
  has_ty phi Gamma (wglue a f B h b c g) (TGlue a T f B).
Proof. apply (gen LibCubical.WeakGlueTyping.has_ty_wglue). Qed.
