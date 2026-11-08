(** The cases of universes, decodings and lifts in C4's checker on
    closures. A universe is formed under any hypotheses. A decoding is
    formed, and a lift inferred, from the closure its code infers, whose
    head is read as a universe at the hypotheses (CheckerUnivHead.v's
    [univ_reading]), once for every reading ([form_el_by],
    [infer_clift_by]): under no hypotheses by its reading, under
    hypotheses that entail the equations of a face that unification
    solves by the reading of its instance at the face's unifier, and
    under absurd hypotheses, where every type is equal to every other,
    as the lowest universe. A lift infers the universe one level above
    its code's, since equal universes have one level under hypotheses
    that some stage makes hold ([univ_level_cof]). Part (e3d3d1) of
    C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, after C4-SNe's Checker.v
    (CartesianUniverses_SNe), its cases of [TU] and [TEl], with C4's
    lifts and levels, at closures as CheckerPath.v's applications.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import GluingEnvModel NbeDistinct Presupposition TermInversion CheckerSyn
  CheckerCases CheckerBool CheckerElim CheckerPointed CheckerUnivHead.
Import ListNotations.

(** * Inversions *)

(** A valid decoding decodes a code in a universe. *)
Lemma wf_el_inv phi Gamma a : wf_ty phi Gamma (TEl a) -> exists l, has_ty phi Gamma a (TU l).
Proof. intros H; inversion H; subst; eexists; eassumption. Qed.

(** Universes equal under hypotheses that a stage makes hold have one
    level. *)
Lemma univ_level_cof phi Gamma sigma j l : Instances.sat sigma phi -> ty_eq phi Gamma (TU j) (TU l) -> j = l.
Proof. intros Hs E; exact (ty_eq_U_level _ _ _ (ty_eq_inst _ _ _ _ _ E Hs)). Qed.

(** Universes one level above universes equal under hypotheses that a
    stage makes hold are equal under them. *)
Lemma univ_succ_cof phi Gamma sigma j l : Instances.sat sigma phi -> wf_ctx phi Gamma ->
  ty_eq phi Gamma (TU j) (TU l) -> ty_eq phi Gamma (TU (S j)) (TU (S l)).
Proof. intros Hs HG E; rewrite (univ_level_cof _ _ _ _ _ Hs E); exact (TE_refl _ _ _ (W_U _ _ _ HG)). Qed.

(** * Universes *)

Definition form_univ phi l : forms phi (TU l).
Proof. intros D _; left; intros Gamma HG; exact (W_U _ _ l (proj1 HG)). Defined. (* computes: a decider, run by reduction *)

(** * Decodings and lifts over a reading *)

Section Reading.

(** Hypotheses at which the closure a code infers is read as a
    universe (CheckerUnivHead.v's [univ_reading]), and at which
    universes one level above equal ones are equal. *)
Variable phi : list cof.
Variable rd : forall D A rho delta, (exists Gamma T, ctx_of phi D Gamma /\ ty_of phi Gamma (A, rho, delta) T) ->
  univ_reading phi D A rho delta.
Hypothesis Hl : forall Gamma j l, wf_ctx phi Gamma -> ty_eq phi Gamma (TU j) (TU l) -> ty_eq phi Gamma (TU (S j)) (TU (S l)).

(** A decoding is formed when its code's closure is read as a universe. *)
Definition form_el_by a : infers phi a -> forms phi (TEl a).
Proof.
  intros ia D Ex.
  destruct (ia _ Ex) as [[[[A rho] delta] HC] | N]; [| right; intros Gamma HG (l & Ha)%wf_el_inv; exact (N _ HG _ Ha)].
  destruct (rd _ _ _ _ (ex_ty_of_inferred _ _ _ _ Ex HC)) as [[j Hu] | Hn]; [left | right];
    intros Gamma HG; destruct (HC _ HG) as (T & (HT & Hpr) & H); pose proof (conj (has_ty_wf_ty _ _ _ _ HT) H) as HT'.
  - exact (W_El _ _ j _ (T_conv _ _ _ _ _ HT (Hu _ _ HG HT'))).
  - intros (l & Ha)%wf_el_inv; exact (Hn _ _ HG HT' l (TE_sym _ _ _ _ (Hpr _ Ha))).
Defined. (* computes: a decider, run by reduction *)

(** A lift infers the universe one level above its code's. *)
Definition infer_clift_by a : infers phi a -> infers phi (clift a).
Proof.
  intros ia D Ex.
  destruct (ia _ Ex) as [[[[A rho] delta] HC] | N];
    [| right; intros Gamma HG X (Y & (l & _ & Ha) & _)%has_ty_inv; exact (N _ HG _ Ha)].
  destruct (rd _ _ _ _ (ex_ty_of_inferred _ _ _ _ Ex HC)) as [[j Hu] | Hn];
    [left; exists (syn_clo D (TU (S j))) | right];
    intros Gamma HG; destruct (HC _ HG) as (T & (HT & Hpr) & H); pose proof (conj (has_ty_wf_ty _ _ _ _ HT) H) as HT'.
  - exists (TU (S j)); split; [split | exact (proj2 (ty_of_syn _ _ _ _ HG (W_U _ _ _ (proj1 HG))))].
    + exact (T_clift _ _ _ _ (T_conv _ _ _ _ _ HT (Hu _ _ HG HT'))).
    + intros X (Y & (l & -> & Ha) & E)%has_ty_inv.
      exact (TE_trans _ _ _ _ _ (Hl _ _ _ (proj1 HG) (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ (Hu _ _ HG HT')) (Hpr _ Ha))) E).
  - intros X (Y & (l & _ & Ha) & _)%has_ty_inv; exact (Hn _ _ HG HT' l (TE_sym _ _ _ _ (Hpr _ Ha))).
Defined. (* computes: a decider, run by reduction *)

End Reading.

(** Under absurd hypotheses every closure is read as the lowest
    universe, and every two types are equal. *)
Definition read_univ_absurd phi D A rho delta : entails phi cbot -> univ_reading phi D A rho delta.
Proof. intros Hb; left; exists 0; intros Gamma T HG HT; exact (TE_absurd _ _ _ _ Hb (proj1 HT) (W_U _ _ 0 (proj1 HG))). Defined. (* computes: a decider, run by reduction *)

Lemma univ_succ_absurd phi Gamma j l : entails phi cbot -> wf_ctx phi Gamma ->
  ty_eq phi Gamma (TU j) (TU l) -> ty_eq phi Gamma (TU (S j)) (TU (S l)).
Proof. intros Hb HG _; exact (TE_absurd _ _ _ _ Hb (W_U _ _ _ HG) (W_U _ _ _ HG)). Qed.

(** * Decodings *)

(** Under no hypotheses, by the reading of the code's closure. *)
Definition form_el_nil a : infers [] a -> forms [] (TEl a) := form_el_by [] read_univ_at a.

(** Under absurd hypotheses, at the lowest universe. *)
Definition form_el_absurd phi a (Hb : entails phi cbot) : infers phi a -> forms phi (TEl a) :=
  form_el_by phi (fun D A rho delta _ => read_univ_absurd phi D A rho delta Hb) a.

(** Under hypotheses that entail a solved face's equations, by the
    reading of the code's closure at the face's unifier. *)
Definition form_el_pointed phi F theta a
  (HF : In F (choices (map nf phi))) (Hs : solve dvar F = Some theta) (He : forall e, In e F -> entails phi (eqc e)) :
  infers phi a -> forms phi (TEl a) := form_el_by phi (fun D A rho delta => read_univ_pointed_at phi F theta D A rho delta HF Hs He) a.

(** A decoding formed under no hypotheses or absurd ones. *)
Definition form_el phi a : phi = [] \/ entails phi cbot -> infers phi a -> forms phi (TEl a).
Proof.
  intros Hf ia; destruct (entails_dec phi cbot) as [Hb | Nb]; [exact (form_el_absurd _ _ Hb ia) |].
  destruct phi as [| c phi']; [exact (form_el_nil _ ia) |].
  exfalso; destruct Hf as [E | Hb]; [discriminate | exact (Nb Hb)].
Defined. (* computes: a decider, run by reduction *)

(** * Lifts *)

(** Under no hypotheses, by the reading of the code's closure: the
    universe one level above it. *)
Definition infer_clift_nil a : infers [] a -> infers [] (clift a) :=
  infer_clift_by [] read_univ_at (fun Gamma j l => univ_succ_cof [] Gamma dvar j l (Instances.sat_nil dvar)) a.

(** Under absurd hypotheses, the universe above the lowest. *)
Definition infer_clift_absurd phi a (Hb : entails phi cbot) : infers phi a -> infers phi (clift a) :=
  infer_clift_by phi (fun D A rho delta _ => read_univ_absurd phi D A rho delta Hb)
    (fun Gamma j l => univ_succ_absurd phi Gamma j l Hb) a.

(** Under hypotheses that entail a solved face's equations, by the
    reading of the code's closure at the face's unifier. *)
Definition infer_clift_pointed phi F theta a
  (HF : In F (choices (map nf phi))) (Hs : solve dvar F = Some theta) (He : forall e, In e F -> entails phi (eqc e)) :
  infers phi a -> infers phi (clift a) :=
  infer_clift_by phi (fun D A rho delta => read_univ_pointed_at phi F theta D A rho delta HF Hs He)
    (fun Gamma j l => univ_succ_cof phi Gamma theta j l (pointed_sat _ _ _ HF Hs)) a.

(** A lift inferred under no hypotheses or absurd ones. *)
Definition infer_clift phi a : phi = [] \/ entails phi cbot -> infers phi a -> infers phi (clift a).
Proof.
  intros Hf ia; destruct (entails_dec phi cbot) as [Hb | Nb]; [exact (infer_clift_absurd _ _ Hb ia) |].
  destruct phi as [| c phi']; [exact (infer_clift_nil _ ia) |].
  exfalso; destruct Hf as [E | Hb]; [discriminate | exact (Nb Hb)].
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** The universe at level 2 is formed at the empty context of closures
    under no hypotheses. *)
Example form_univ_nil Ex : if form_univ [] 2 [] Ex then True else False.
Proof. exact I. Qed.
