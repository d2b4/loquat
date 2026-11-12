(** The typing of the right side of the composition in C5's universes:
    when [com (TU l) r r' α t b] has the premises of a [com], [com_u]
    of [ComU.v] has type [TU l]. Its system of codes is [t⟨r'/z⟩] under
    [α] and [b] under [r = r'], which agree where both hold; its system
    of equivalences is the coercion of the line [El t] from [r'] to [r]
    with the paper's [e] under [α], and the identity equivalence under
    [r = r'], which agree where both hold: there the coercion is the
    identity, and [e] the identity's proof [e'].

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.12 (p. 450), where [e] is [e'] transported
    along the line of [isEquiv(λx.coe^{z:r'→z'}_T(x))], "which agrees
    with [e'] under [r = r'] as required".

    C4's [ComUTyping.v] (CartesianUniverses) holds unchanged over C5's
    judgments.

    The proofs are LibCubical.ComUTyping's, taken at this row's judgments;
    the row keeps the laws of its syntax that the library takes.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export IsEquivTyping TypingInversion FillTyping.
From Loquat.LibCubical Require ComUTyping.
Import ListNotations.

(** * Laws of this row's syntax, which the library takes *)

Lemma tm_dsubst1_dshift_line r t :
  tm_dsubst1 (dshift_dim r) (tm_dsubst (dup dshift) t) = tm_dshift (tm_dsubst1 r t).
Proof. dext. Qed.

(** The line of [is_equiv] along which [coe_is_equiv] coerces, at [s]. *)
Lemma ty_dsubst1_is_equiv_line t r' s :
  ty_dsubst1 s (is_equiv (TEl (tm_dshift (tm_dsubst1 r' t))) (TEl t)
    (coe_fun (tm_dsubst (dup dshift) t) (dshift_dim r') (dvar 0)))
  = is_equiv (TEl (tm_dsubst1 r' t)) (TEl (tm_dsubst1 s t)) (coe_fun t r' s).
Proof.
  unfold ty_dsubst1; rewrite ty_dsubst_is_equiv, tm_dsubst_coe_fun; cbn [ty_dsubst].
  f_equal; [f_equal; apply tm_dsubst1_shift |]; f_equal; [| apply dsubst_shift_dim].
  rewrite tm_dsubst_comp; etransitivity; [| apply tm_dsubst_id].
  apply tm_dsubst_ext; intros [|n]; reflexivity.
Qed.

(** A line of codes along [z], shifted under a fresh dimension. *)
Lemma line_El_wf psi Gamma t :
  wf_ty (cshift_ctx psi) (dshift_ctx Gamma) (TEl t) ->
  wf_ty (cshift_ctx (cshift_ctx psi)) (dshift_ctx (dshift_ctx Gamma))
    (TEl (tm_dsubst (dup dshift) t)).
Proof.
  intros Ht; pose proof (proj1 (proj2 judg_dsubst) _ _ _ Ht (dup dshift)) as H.
  rewrite <- cshift_ctx_dsubst, <- dshift_ctx_dsubst in H; exact H.
Qed.

(** The lemmas below are LibCubical.ComUTyping's, taken at this row's
    syntax, judgments, definitions, rules and lemmas: [gen x] applies
    the library's [x] to them. *)

Local Notation gen x := (x dim cof dvar dshift dup dshift_dim cshift cshift_ctx csubst1 ceq cor
  entails ty tm ty_dshift tm_dshift tm_dsubst ty_dsubst1 tm_dsubst1 dshift_ctx ty_ren tm_ren
  ty_subst1 TPi TSigma TU TEl equiv is_equiv var lam pair coe coe_fun coe_is_equiv id_fun
  id_is_equiv id_equiv tsplit cglue com_u in_ctx wf_ctx wf_ty has_ty ty_eq tm_eq kan_ok
  (fun _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ => eq_refl) eq_refl (fun _ => eq_refl)
  (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ _ _ => eq_refl)
  (fun _ _ _ _ _ _ _ _ => eq_refl)
  tm_ren_dsubst1 tm_dsubst1_fill_tube tm_dsubst1_dshift_line csubst1_shift is_equiv_subst1
  ty_dsubst1_is_equiv_line
  CartesianInterval_Conj.Entailment.E_hyp CartesianInterval_Conj.Entailment.E_refl dim_conv_sym
  in_here C_cons W_U W_El W_pi T_var T_lam T_conv T_split T_cglue TE_refl TE_sym TE_trans
  TE_pi TE_El E_sym E_trans E_conv E_lam E_pair E_split_l E_split_r
  wf_ty_wf_ctx (proj1 (proj2 (proj2 judg_wf_ctx))) wf_ctx_dshift wf_ctx_cof_weaken
  has_ty_cof_weaken has_ty_incl tm_eq_incl wf_ty_weaken ty_eq_weaken wf_ty_dshift wf_ty_dsubst1
  has_ty_dsubst1 tm_eq_dim_cof line_El_wf has_ty_coe
  (fun phi Gamma A r r' b H E => E_com_refl phi Gamma A r r' cbot abort b H E)
  equiv_wf equiv_eq id_fun_typed id_is_equiv_typed id_equiv_typed is_equiv_fam_wf is_equiv_wf
  pair_equiv_typed is_equiv_eq_fun is_equiv_eq_ty is_equiv_eq id_is_equiv_code_eq).

(** * Coercion along a line of codes *)

Lemma ty_dsubst1_El_ren r t :
  ty_dsubst1 r (TEl (tm_ren S t)) = ty_ren S (TEl (tm_dsubst1 r t)).
Proof. apply (gen LibCubical.ComUTyping.ty_dsubst1_El_ren). Qed.

Lemma coe_body_typed psi Gamma t r r' :
  wf_ty (cshift_ctx psi) (dshift_ctx Gamma) (TEl t) ->
  has_ty psi (TEl (tm_dsubst1 r t) :: Gamma) (coe (TEl (tm_ren S t)) r r' (var 0))
    (ty_ren S (TEl (tm_dsubst1 r' t))).
Proof. apply (gen LibCubical.ComUTyping.coe_body_typed). Qed.

Lemma coe_fun_typed psi Gamma t r r' :
  wf_ty (cshift_ctx psi) (dshift_ctx Gamma) (TEl t) ->
  has_ty psi Gamma (coe_fun t r r') (TPi (TEl (tm_dsubst1 r t)) (ty_ren S (TEl (tm_dsubst1 r' t)))).
Proof. apply (gen LibCubical.ComUTyping.coe_fun_typed). Qed.

(** Where [r = r'], the coercion is the identity. *)
Lemma coe_fun_refl psi Gamma t r r' :
  wf_ty (cshift_ctx psi) (dshift_ctx Gamma) (TEl t) -> entails psi (ceq r r') ->
  tm_eq psi Gamma (coe_fun t r r') id_fun
    (TPi (TEl (tm_dsubst1 r t)) (ty_ren S (TEl (tm_dsubst1 r' t)))).
Proof. apply (gen LibCubical.ComUTyping.coe_fun_refl). Qed.

(** The line of [is_equiv] types along which [coe_is_equiv] coerces. *)
Lemma is_equiv_line_wf psi Gamma t r' :
  wf_ty (cshift_ctx psi) (dshift_ctx Gamma) (TEl t) ->
  wf_ty (cshift_ctx psi) (dshift_ctx Gamma)
    (is_equiv (TEl (tm_dshift (tm_dsubst1 r' t))) (TEl t)
       (coe_fun (tm_dsubst (dup dshift) t) (dshift_dim r') (dvar 0))).
Proof. apply (gen LibCubical.ComUTyping.is_equiv_line_wf). Qed.

(** The paper's [e], typed: the identity's proof coerced along the line
    of [isEquiv(λx.coe^{z:r'→z'}_T(x))] from [r'] to [r]. *)
Lemma coe_is_equiv_typed psi Gamma t r r' :
  wf_ty (cshift_ctx psi) (dshift_ctx Gamma) (TEl t) ->
  has_ty psi Gamma (coe_is_equiv t r r')
    (is_equiv (TEl (tm_dsubst1 r' t)) (TEl (tm_dsubst1 r t)) (coe_fun t r' r)).
Proof. apply (gen LibCubical.ComUTyping.coe_is_equiv_typed). Qed.

(** * The typing of [com_u] *)

Theorem has_ty_com_u phi Gamma l r r' a t b :
  kan_ok phi Gamma (TU l) r r' a t b -> has_ty phi Gamma (com_u r r' a t b) (TU l).
Proof. apply (gen LibCubical.ComUTyping.has_ty_com_u). Qed.
