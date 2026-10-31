(** The rules of the circle in the semantic judgments of C3's gluing
    relation (GluingSemantic.v): its formation, [base], [loop] and the
    rule [T_com] at the line [TS1]. The relation's clause at the circle
    is GluingS1.v's [gs1]. [base] reads as itself and [loop] at a
    dimension term as itself at a variable and as [base] at an endpoint
    ([E_loop_end]). Evaluation reads a [com] in the circle (Evaluation.v)
    as its base at its boundary, as its tube at the target where its
    cofibration holds, and otherwise as the stuck composition [RHcom]
    of its tube's and base's values, which [gs1_hcom] glues to the
    [com] itself, its tube where the cofibration holds and its base at
    every stage. Part (d6d2) of C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, beside C2's GluingComBool.v (CartesianGlue)
    and its rules of [bool] in GluingSemantic.v, with the circle's rules
    after Sterling and Angiuli, Normalization for Cubical Type Theory,
    LICS 2021, arXiv 2101.11479v2, Fig. 11 (p. 21), whose [fhcom] is the
    stuck composition here. Departure from C2's composition at [bool]:
    the stuck composition is glued by [gs1]'s clause, through the parts
    of the [com] itself, not related to a normal form, so no system of
    normal forms of the tube is read.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingComBool, CartesianCircle.GluingConv,
    CartesianCircle.OpenInstances, CartesianInterval.Faces,
    CartesianInterval.Entailment, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.CartesianInterval Require Entailment.
From Loquat.CartesianCircle Require Export GluingComBool.
From Loquat.CartesianCircle Require Import GluingConv OpenInstances.
Import ListNotations.

(** * Formation, [base] and [loop] *)

Lemma glued_W_s1 phi Gamma : glued_wf_ty phi Gamma TS1.
Proof.
  apply glued_wf_ty_intro; intros Delta tau rho delta (_ & HD & _).
  split; [apply W_s1, HD | exact I].
Qed.

Lemma glued_T_base phi Gamma : glued_has_ty phi Gamma tbase TS1.
Proof.
  apply glued_has_ty_intro; intros Delta tau rho delta (_ & HD & _) [| n];
    split; try apply T_base, HD; [apply gs1_bot, T_base, HD |].
  apply gs1_nf; [exact I |]; apply NfOf.nf_base, E_refl, T_base, HD.
Qed.

Lemma glued_T_loop phi Gamma r : glued_has_ty phi Gamma (tloop r) TS1.
Proof.
  apply glued_has_ty_intro; intros Delta tau rho delta (_ & HD & _) [| n];
    split; try apply T_loop, HD; [apply gs1_bot, T_loop, HD |].
  cbn [eval tm_dsubst tm_subst]; rewrite dsubst_id.
  destruct (dsubst delta r) as [| | j]; cbn [rloop];
    [| | apply gs1_nf; [exact I |]; apply NfOf.nf_loop, E_refl, T_loop, HD].
  all: apply gs1_nf; [exact I |]; apply NfOf.nf_base, E_loop_end; [exact HD |].
  - apply Entailment.E_or_l, Entailment.E_refl.
  - apply Entailment.E_or_r, Entailment.E_refl.
Qed.

(** * Composition in the circle *)

Section Stage.

Variables (Delta : list ty) (r r' : dim) (a : cof) (t b : tm) (tv bv : val).
Hypotheses (HK : kan_ok [] Delta TS1 r r' a t b)
  (Ht : forall theta, entails [] (csubst theta (cshift a)) ->
     gs1 (dctx theta (dshift_ctx Delta)) (tm_dsubst theta t) (tv theta))
  (Hb : forall sigma, gs1 (dctx sigma Delta) (tm_dsubst sigma b) (bv sigma)).

Lemma gs1_com :
  gs1 Delta (com TS1 r r' a t b)
    (if dim_eqb r r' then bv dvar
     else if decide [] a then tv (dscons r' dvar)
     else RHcom r r' a tv bv).
Proof.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  change (ty_dsubst1 r' TS1) with TS1 in Hcom.
  destruct (dim_eqb r r') eqn:Er; [apply dim_eqb_spec in Er; subst r' |].
  { (* The boundary: the base. *)
    pose proof (Hb dvar) as G; rewrite dctx_id, tm_dsubst_id in G.
    exact (gs1_tm_eq _ _ _ _ G (E_sym _ _ _ _ _ (E_com_refl _ _ TS1 r r a t b Hcom
      (Entailment.E_refl _ _)))). }
  destruct (decide [] a) eqn:Ea.
  { (* The cofibration holds: the tube at the target. *)
    assert (Ha : entails [] (csubst (dscons r' dvar) (cshift a))).
    { change (entails [] (csubst1 r' (cshift a))); rewrite csubst1_shift.
      now apply decide_sound. }
    pose proof (Ht _ Ha) as G; rewrite dctx_dscons_dshift, dctx_id in G.
    exact (gs1_tm_eq _ _ _ _ G (E_sym _ _ _ _ _
      (E_com_tube _ _ TS1 r r' a t b Hcom (decide_sound _ _ Ea)))). }
  (* Otherwise the stuck composition, through the [com] itself. *)
  apply (gs1_hcom _ _ _ _ _ _ _ t b Ea (E_refl _ _ _ _ Hcom)); [| exact Hb].
  intros sigma Hs; exact (Ht sigma (decide_sound _ _ Hs)).
Qed.

End Stage.

(** * The rule at the line [TS1] *)

Lemma glued_T_com_s1 phi Gamma r r' a t b :
  kan_ok phi Gamma TS1 r r' a t b ->
  glued_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t TS1 ->
  glued_has_ty phi Gamma b TS1 ->
  glued_has_ty phi Gamma (com TS1 r r' a t b) TS1.
Proof.
  intros HK Gt Gb; pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  change (ty_dsubst1 r' TS1) with TS1 in Hcom.
  apply glued_has_ty_intro; intros Delta tau rho delta Hg [| n];
    [exact (glued_at_bot _ _ _ _ _ _ _ _ _ Hg Hcom) |].
  pose proof Hg as (Hs & HD & _).
  pose proof (kan_ok_subst _ _ _ _ _ _ _ _ _
    (kan_ok_inst_ctx _ _ _ _ _ _ _ _ delta HK Hs) (glued_env_ok _ _ _ _ _ _ Hg) HD) as HK'.
  change (eval (S n) (com TS1 r r' a t b) rho delta dvar) with
    (let d := dcomp dvar delta in
     let T := eval n t (venv dshift (venv dvar rho)) (dup d) in
     if dim_eqb (dsubst d r) (dsubst d r') then eval n b rho delta dvar
     else if decide [] (csubst d a) then T (dscons (dsubst d r') dvar)
     else RHcom (dsubst d r) (dsubst d r') (csubst d a) T (vshift dvar (eval n b rho delta))).
  cbv zeta; rewrite !(dsubst_ext (dcomp dvar delta) delta), (csubst_ext (dcomp dvar delta) delta)
    by (intros i; apply dsubst_id).
  cbn [shape_of ty_dsubst ty_subst tm_dsubst tm_subst rglued].
  split; [exact (has_ty_kan _ _ _ _ _ _ _ _ HK') |].
  refine (gs1_com _ _ _ _ _ _ _ (vshift dvar (eval n b rho delta)) HK' _ _).
  - intros theta Hth; exact (proj2 (glued_tube _ _ _ _ _ _ _ _ TS1 theta n Gt Hg Hth)).
  - intros sigma; exact (proj2 (Gb _ _ _ _ Hg n sigma)).
Qed.

(** * Examples *)

(** [loop] at a variable is glued to its value in the empty context. *)
Example glued_loop_nil n :
  glued SS1 [] TS1 (tloop (dvar 0)) (eval n (tloop (dvar 0)) (fun _ => vtrue) dvar).
Proof. exact (glued_T_loop [] [] (dvar 0) _ _ _ _ glued_env_nil n). Qed.
