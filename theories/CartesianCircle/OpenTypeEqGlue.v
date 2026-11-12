(** The clause of C3's fundamental lemma of open terms for an equality
    of types, for path and Glue types: the computability of the two
    sides at every instance and computable substitution ([ofund_ty])
    passes between them, given it for the parts of the equality, and
    for its terms the term clause [ofund_tm].

    Source: Written here, following C2's OpenTypeEqGlue.v
    (CartesianGlue), whose statements and proofs hold unchanged over
    C3's judgments; through it, beside Huber, Canonicity for Cubical
    Type Theory, arXiv 1607.04156v2, Theorem 4.3 (Soundness, p. 17),
    whose [Γ ⊨ a : A] includes the computability of [A] (Remark 4.2 (5),
    p. 17), as [ofund_tm] does, and which relates the images under two
    substitutions forced equal (Definition 4.1, p. 16), where
    [ofund_tm] is unary, at one computable substitution; and
    OpenTypeEq.v, whose cases for Π and
    Σ types these complete. The proofs are LibCubical.OpenTypeEqPath's and
    OpenTypeEqGlue's, taken at this row's syntax, judgments and
    computability.

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export OpenTypeEq.
From Loquat.CartesianInterval Require InstanceLaws.
From Loquat.LibCubical Require OpenTypeEqPath OpenTypeEqGlue.
Import ListNotations.

(** * The term clause *)

(** [ofund_tm φ Γ t A]: at every instance satisfying [φ] and every
    computable substitution, the type is computable and the term is
    computable in it. *)
Definition ofund_tm (phi : list cof) (Gamma : list ty) (t : tm) (A : ty) : Prop :=
  forall rho tau Delta, sat rho phi -> osub tau (dctx rho Gamma) Delta ->
  ocompty Delta (ty_subst tau (ty_dsubst rho A)) /\
  ocomp Delta (ty_subst tau (ty_dsubst rho A)) (tm_subst tau (tm_dsubst rho t)).

(** The lemmas below are proved by LibCubical.OpenTypeEqPath's and
    LibCubical.OpenTypeEqGlue's, taken at C1a's and this row's syntax,
    judgments, computability, definitions and rules: [gen_path x] and
    [gen_glue x] apply the library's [x] to them. *)

Local Notation gen_path x := (x dim cof dvar d0 d1 dsubst dscons dup cshift_ctx sat
  ty tm TPath ty_dsubst tm_dsubst ty_subst tm_subst ty_dsubst1 dshift_ctx dlift in_ctx
  wf_ctx wf_ty ty_eq tm_eq subst_ok ocompty ocomp osub ofund_ty ofund_tm
  (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
  (fun _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ _ => eq_refl)
  (fun _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl)
  dsubst_id InstanceLaws.sat_unshift InstanceLaws.sat_seq
  dctx_id dctx_dscons_dshift ty_dsubst_ext tm_dsubst_id ty_subst_ext ty_dsubst_dsubst1
  ty_subst_dsubst1 ty_binder_inst
  TE_sym TE_trans TE_path ty_eq_wf_ty ty_eq_dsubst1 ocompty_path ocomp_conv osub_ok
  binder_inst wf_ty_os ty_eq_os).

Local Notation gen_glue x := (x dim cof dvar dsubst csubst entails cof_le sat
  ty tm TGlue equiv ty_dsubst tm_dsubst ty_subst tm_subst in_ctx wf_ctx wf_ty has_ty ty_eq
  tm_eq subst_ok ocompty ocomp osub ofund_ty ofund_tm
  (fun _ _ _ _ _ => eq_refl) (fun _ _ _ _ _ => eq_refl) (fun _ _ _ => eq_refl)
  (fun _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl)
  csubst_id csubst_comp (fun _ _ _ Hs => Hs _ (or_introl eq_refl)) InstanceLaws.sat_tl
  sat_cons sat_entails sat_comp cof_le_tl
  dctx_id dctx_comp ty_dsubst_id ty_dsubst_comp tm_dsubst_comp ty_dsubst_subst
  tm_dsubst_subst ty_dsubst_equiv ty_subst_equiv
  TE_glue ty_eq_wf_ty wf_glue_inv wf_ty_cof_cons ty_eq_cof_le equiv_eq ocompty_glue
  ocompty_dsubst ocomp_conv osub_ok osub_dsubst wf_ty_os ty_eq_os).

(** * Path types *)

(** The line of a computable path type is computable under the
    dimension's binder. *)
Lemma ofund_ty_path_line phi Gamma A a0 a1 :
  ofund_ty phi Gamma (TPath A a0 a1) -> ofund_ty (cshift_ctx phi) (dshift_ctx Gamma) A.
Proof. apply (gen_path LibCubical.OpenTypeEqPath.ofund_ty_path_line). Qed.

(** Computability passes from a path type to an equal one whose line
    it passes to, with endpoints computable at types equal to its. *)
Lemma ofund_ty_path_conv phi Gamma A A' a0 a0' a1 a1' X0 X1 :
  ty_eq phi Gamma (TPath A a0 a1) (TPath A' a0' a1') ->
  (ofund_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
   ofund_ty (cshift_ctx phi) (dshift_ctx Gamma) A') ->
  ofund_tm phi Gamma a0' X0 -> ty_eq phi Gamma X0 (ty_dsubst1 d0 A') ->
  ofund_tm phi Gamma a1' X1 -> ty_eq phi Gamma X1 (ty_dsubst1 d1 A') ->
  ofund_ty phi Gamma (TPath A a0 a1) -> ofund_ty phi Gamma (TPath A' a0' a1').
Proof. apply (gen_path LibCubical.OpenTypeEqPath.ofund_ty_path_conv). Qed.

(** Two path types equal by [TE_path]'s premises, whose lines pass
    computability both ways and whose endpoints are computable, pass
    it both ways. *)
Theorem ofund_ty_path_eq phi Gamma A A' a0 a0' a1 a1' :
  ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  tm_eq phi Gamma a0 a0' (ty_dsubst1 d0 A) -> tm_eq phi Gamma a1 a1' (ty_dsubst1 d1 A) ->
  (ofund_ty (cshift_ctx phi) (dshift_ctx Gamma) A <->
   ofund_ty (cshift_ctx phi) (dshift_ctx Gamma) A') ->
  ofund_tm phi Gamma a0 (ty_dsubst1 d0 A) -> ofund_tm phi Gamma a0' (ty_dsubst1 d0 A) ->
  ofund_tm phi Gamma a1 (ty_dsubst1 d1 A) -> ofund_tm phi Gamma a1' (ty_dsubst1 d1 A) ->
  ofund_ty phi Gamma (TPath A a0 a1) <-> ofund_ty phi Gamma (TPath A' a0' a1').
Proof. apply (gen_path LibCubical.OpenTypeEqPath.ofund_ty_path_eq). Qed.

(** * Glue types *)

(** A computable Glue type's base and partial type are computable. *)
Lemma ofund_ty_glue_parts phi Gamma a T f B :
  ofund_ty phi Gamma (TGlue a T f B) ->
  ofund_ty phi Gamma B /\ ofund_ty (a :: phi) Gamma T.
Proof. apply (gen_glue LibCubical.OpenTypeEqGlue.ofund_ty_glue_parts). Qed.

(** An instance and a computable substitution followed by [ρ'], as the
    instance [ρ'∘ρ] and a computable substitution. *)
Lemma osub_dstage rho tau Gamma Delta rho' :
  osub tau (dctx rho Gamma) Delta ->
  osub (fun n => tm_dsubst rho' (tau n)) (dctx (fun m => dsubst rho' (rho m)) Gamma)
    (dctx rho' Delta).
Proof. apply (gen_glue LibCubical.OpenTypeEqGlue.osub_dstage). Qed.

Lemma ofund_ty_stage phi Gamma A rho tau Delta rho' :
  ofund_ty phi Gamma A -> sat (fun m => dsubst rho' (rho m)) phi ->
  osub tau (dctx rho Gamma) Delta ->
  ocompty (dctx rho' Delta) (ty_dsubst rho' (ty_subst tau (ty_dsubst rho A))).
Proof. apply (gen_glue LibCubical.OpenTypeEqGlue.ofund_ty_stage). Qed.

Lemma ofund_ty_glue_conv phi Gamma a a' T T' f f' B B' :
  ty_eq phi Gamma (TGlue a T f B) (TGlue a' T' f' B') ->
  entails (a' :: phi) a -> ty_eq (a :: phi) Gamma T T' -> ty_eq phi Gamma B B' ->
  (ofund_ty (a :: phi) Gamma T -> ofund_ty (a :: phi) Gamma T') ->
  (ofund_ty phi Gamma B -> ofund_ty phi Gamma B') ->
  ofund_tm (a :: phi) Gamma f' (equiv T B) ->
  ofund_ty phi Gamma (TGlue a T f B) -> ofund_ty phi Gamma (TGlue a' T' f' B').
Proof. apply (gen_glue LibCubical.OpenTypeEqGlue.ofund_ty_glue_conv). Qed.

(** Two Glue types equal by [TE_glue]'s premises, the first computable,
    whose parts pass computability and whose second equivalence is
    computable, pass it both ways. *)
Theorem ofund_ty_glue_eq phi Gamma a a' T T' f f' B B' :
  wf_ty phi Gamma (TGlue a T f B) ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  ty_eq (a :: phi) Gamma T T' -> tm_eq (a :: phi) Gamma f f' (equiv T B) ->
  ty_eq phi Gamma B B' ->
  (ofund_ty (a :: phi) Gamma T <-> ofund_ty (a :: phi) Gamma T') ->
  (ofund_ty phi Gamma B <-> ofund_ty phi Gamma B') ->
  ofund_tm (a :: phi) Gamma f' (equiv T B) ->
  ofund_ty phi Gamma (TGlue a T f B) ->
  ofund_ty phi Gamma (TGlue a T f B) <-> ofund_ty phi Gamma (TGlue a' T' f' B').
Proof. apply (gen_glue LibCubical.OpenTypeEqGlue.ofund_ty_glue_eq). Qed.

(** A computable Glue type whose cofibration holds and its partial
    type pass computability both ways. *)
Theorem ofund_ty_glue_face phi Gamma a T f B :
  entails phi a -> ofund_ty phi Gamma (TGlue a T f B) ->
  ofund_ty phi Gamma (TGlue a T f B) <-> ofund_ty phi Gamma T.
Proof. apply (gen_glue LibCubical.OpenTypeEqGlue.ofund_ty_glue_face). Qed.
