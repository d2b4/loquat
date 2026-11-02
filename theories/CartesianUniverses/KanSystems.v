(** Typing of systems in C4 that join a path to its endpoints: a
    system whose part on [α] applies a path to a dimension term [e], and
    whose parts on [e = 0] and [e = 1] are the endpoints of that path,
    is typed, is that endpoint where [e] is one, and equals any path
    that agrees with the first part on [α], applied to [e].

    Source: Written here, following C3's KanSystems.v
    (CartesianCircle), and through it C2's (CartesianGlue) and C1c's
    (CartesianPiSigma), whose statements and proofs hold unchanged over
    C4's judgments, for the tube of the Kan equation of path types of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, Mathematical Structures
    in Computer Science 31, 2021, published version, §2.10 (p. 447),
    whose system [[α ↦ z.t x, (x = 0) ↦ z.a0, (x = 1) ↦ z.a1]] is binary
    here: [α] against a system of the two endpoints.
    The proofs are LibCubical.KanSystems's, taken at this row's
    judgments.

    System: CartesianUniverses. Layer: syntactic metatheory.
    Dependencies: CartesianUniverses.Inversion,
    CartesianUniverses.CofStability,
    LibCubical.KanSystems, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export Inversion CofStability.
From Loquat.LibCubical Require KanSystems.
Import ListNotations.

(** * Weakening the cofibrations *)

(** Close an entailment by a hypothesis. *)
Ltac hyp := apply E_hyp; simpl; tauto.

Lemma tm_eq_cof_le phi psi Gamma t u A :
  tm_eq phi Gamma t u A -> cof_le psi phi -> tm_eq psi Gamma t u A.
Proof. intros H; apply (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ H). Qed.

(** The lemmas below are LibCubical.KanSystems's, taken at C1a's and
    this row's syntax, judgments and rules: [gen x] applies the
    library's [x] to them. *)

Local Notation gen x := (x dim cof d0 d1 ceq cor cbot entails cof_le
  ty tm ty_dsubst1 TPath papp tsplit abort wf_ty has_ty ty_eq tm_eq
  E_hyp Entailment.E_refl E_or_l E_or_r entails_bot01 entails_weaken
  cof_le_incl (proj1 (proj2 judg_cof_le))
  (proj1 (proj2 (proj2 judg_cof_le))) tm_eq_cof_le has_ty_cof_cut tm_eq_or
  T_conv T_papp T_split Typing.E_refl E_sym E_trans E_conv E_papp E_papp0
  E_papp1 Typing.E_absurd E_split_l E_split_r).

Definition has_ty_incl := gen LibCubical.KanSystems.has_ty_incl.
Definition wf_ty_incl := gen LibCubical.KanSystems.wf_ty_incl.
Definition tm_eq_incl := gen LibCubical.KanSystems.tm_eq_incl.

(** * A path and its endpoints

    A system of three parts, typed at [A']: on [α], a path [t'] in the
    line [D] applied to [e]; on [e = 0] and [e = 1], the endpoints of
    that path. Each lemma takes [psi Gamma al e A' D t' a0' a1'] and the
    hypotheses of LibCubical.KanSystems's section [Split] on them. *)

Definition ends_typed := gen LibCubical.KanSystems.ends_typed.
Definition ends_split_typed := gen LibCubical.KanSystems.ends_split_typed.
Definition app_typed := gen LibCubical.KanSystems.app_typed.

(** A path in [D] applied to [e] is its endpoint where [e] is one. *)
Definition app_ends := gen LibCubical.KanSystems.app_ends.

(** Where [e] is one, the system of the two endpoints is the endpoint. *)
Definition split_ends := gen LibCubical.KanSystems.split_ends.

Definition split3_typed := gen LibCubical.KanSystems.split3_typed.

(** Where [e] is one, the system is the endpoint. *)
Definition split3_ends := gen LibCubical.KanSystems.split3_ends.

(** The system equals [b'] applied to [e], when [b'] is a path in [D]
    equal to [t'] on [α]. *)
Definition split3_eq := gen LibCubical.KanSystems.split3_eq.
