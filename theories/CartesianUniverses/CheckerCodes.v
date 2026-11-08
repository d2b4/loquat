(** The cases of codes in C4's checker on closures. The codes of the
    universes, the booleans and the circle infer their universe under
    any hypotheses, [cU l j] when [j < l]. A code of a Π or Σ type
    infers the universe that its domain's closure is read as
    (CheckerUnivHead.v's [univ_reading]), its family checked against
    that universe at the context extended by the domain's decoding
    ([infer_cfam_by]); a code of a Glue type infers its base's, its
    fiber checked against that universe and its equivalence against the
    equivalences of the decodings, under the hypotheses with its
    cofibration added ([infer_cglue_by]). Each is stated once over a
    reading, with instances under no hypotheses or absurd ones and under
    pointed ones, as CheckerUniv.v's decodings and lifts. Part (e3d3d2a)
    of C4's Dec (docs/plans/c4-dec.md); codes of path types, whose line
    stands past a fresh dimension, are in CheckerCodePath.v.

    Source: Written here, after C4-SNe's Checker.v
    (CartesianUniverses_SNe), its case of [cbool], with C4's levels and
    codes, at closures as CheckerUniv.v's decodings.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Compare_dec.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import Presupposition TermInversion Restriction
  CheckerConvFaces CheckerSyn CheckerCases CheckerBool CheckerElim CheckerShift CheckerUnivHead CheckerUniv.
Import ListNotations.

(** * Codes of base types *)

(** A code of a universe infers the universe above it when its level
    is below. *)
Definition infer_cU phi l j : infers phi (cU l j).
Proof.
  intros D Ex; destruct (lt_dec j l) as [Hj | Hj];
    [left; exists (syn_clo D (TU l)) | right; intros Gamma HG X (Y & (_ & Hj' & _) & _)%has_ty_inv; exact (Hj Hj')].
  intros Gamma HG; exists (TU l); split; [split | exact (proj2 (ty_of_syn _ _ _ _ HG (W_U _ _ _ (proj1 HG))))].
  - exact (T_cU _ _ _ _ (proj1 HG) Hj).
  - intros X (Y & (_ & _ & ->) & E)%has_ty_inv; exact E.
Defined. (* computes: a decider, run by reduction *)

Definition infer_cbool phi l : infers phi (cbool l).
Proof.
  intros D Ex; left; exists (syn_clo D (TU l)); intros Gamma HG; exists (TU l).
  split; [split | exact (proj2 (ty_of_syn _ _ _ _ HG (W_U _ _ _ (proj1 HG))))].
  - exact (T_cbool _ _ _ (proj1 HG)).
  - intros X (Y & (_ & ->) & E)%has_ty_inv; exact E.
Defined. (* computes: a decider, run by reduction *)

Definition infer_cs1 phi l : infers phi (cs1 l).
Proof.
  intros D Ex; left; exists (syn_clo D (TU l)); intros Gamma HG; exists (TU l).
  split; [split | exact (proj2 (ty_of_syn _ _ _ _ HG (W_U _ _ _ (proj1 HG))))].
  - exact (T_cs1 _ _ _ (proj1 HG)).
  - intros X (Y & (_ & ->) & E)%has_ty_inv; exact E.
Defined. (* computes: a decider, run by reduction *)

(** A code whose closure is read as a universe has that universe, and
    is equal to every universe it has. *)
Lemma inferred_univ phi D a C j :
  (forall Gamma, ctx_of phi D Gamma -> exists T, principal phi Gamma a T /\ crel_ty_cof phi Gamma T C) ->
  (forall Gamma T, ctx_of phi D Gamma -> ty_of phi Gamma C T -> ty_eq phi Gamma T (TU j)) ->
  forall Gamma, ctx_of phi D Gamma ->
    has_ty phi Gamma a (TU j) /\ forall l, has_ty phi Gamma a (TU l) -> ty_eq phi Gamma (TU j) (TU l).
Proof.
  intros HC Hu Gamma HG; destruct (HC _ HG) as (T & (HT & Hpr) & H).
  pose proof (Hu _ _ HG (conj (has_ty_wf_ty _ _ _ _ HT) H)) as E.
  split; [exact (T_conv _ _ _ _ _ HT E) | intros l Hl; exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ E) (Hpr _ Hl))].
Qed.

(** * Codes over a reading *)

Section Reading.

(** Hypotheses at which the closure a code infers is read as a
    universe. *)
Variable phi : list cof.
Variable rd : forall D A rho delta, (exists Gamma T, ctx_of phi D Gamma /\ ty_of phi Gamma (A, rho, delta) T) ->
  univ_reading phi D A rho delta.

Section Family.

(** A code of a type family, with its typing rule and its inversion. *)
Variable K : tm -> tm -> tm.
Hypothesis HK : forall Gamma l a b, has_ty phi Gamma a (TU l) -> has_ty phi (TEl a :: Gamma) b (TU l) ->
  has_ty phi Gamma (K a b) (TU l).
Hypothesis HI : forall Gamma a b X, has_ty phi Gamma (K a b) X ->
  exists l, ty_eq phi Gamma (TU l) X /\ has_ty phi Gamma a (TU l) /\ has_ty phi (TEl a :: Gamma) b (TU l).

(** A code of a family infers the universe of its domain, read off the
    domain's closure, when its family is checked against that universe
    at the context extended by the domain's decoding. *)
Definition infer_cfam_by a b : infers phi a -> checks phi b -> infers phi (K a b).
Proof.
  intros ia cb D Ex.
  destruct (ia _ Ex) as [[[[A rho] delta] HC] | N]; [| right; intros Gamma HG X (l & _ & Ha & _)%HI; exact (N _ HG _ Ha)].
  destruct (rd _ _ _ _ (ex_ty_of_inferred _ _ _ _ Ex HC)) as [[j Hu] | Hn];
    [| right; intros Gamma HG X (l & _ & Ha & _)%HI; destruct (HC _ HG) as (T & (HT & Hpr) & H);
       exact (Hn _ _ HG (conj (has_ty_wf_ty _ _ _ _ HT) H) l (TE_sym _ _ _ _ (Hpr _ Ha)))].
  pose proof (inferred_univ _ _ _ _ _ HC Hu) as Ha.
  set (D' := syn_clo D (TEl a) :: D).
  pose (HG' := fun Gamma (HG : ctx_of phi D Gamma) => ctx_of_cons _ _ _ _ HG (W_El _ _ _ _ (proj1 (Ha _ HG)))).
  pose (HU := fun Gamma (HG : ctx_of phi D Gamma) => ty_of_syn _ _ _ _ (HG' _ HG) (W_U _ _ j (proj1 (HG' _ HG)))).
  assert (Ex' : exists Gamma' A', ctx_of phi D' Gamma' /\ ty_of phi Gamma' (syn_clo D' (TU j)) A')
    by (destruct Ex as (Gamma & HG); exact (ex_intro _ _ (ex_intro _ _ (conj (HG' _ HG) (HU _ HG))))).
  destruct (cb _ _ Ex') as [Hb | Nb]; [left; exists (syn_clo D (TU j)) | right].
  - intros Gamma HG; exists (TU j); split; [split | exact (proj2 (ty_of_syn _ _ _ _ HG (W_U _ _ _ (proj1 HG))))].
    + exact (HK _ _ _ _ (proj1 (Ha _ HG)) (Hb _ _ (HG' _ HG) (HU _ HG))).
    + intros X (l & E & Hal & _)%HI; exact (TE_trans _ _ _ _ _ (proj2 (Ha _ HG) _ Hal) E).
  - intros Gamma HG X (l & _ & Hal & Hbl)%HI; apply (Nb _ _ (HG' _ HG) (HU _ HG)).
    exact (T_conv _ _ _ _ _ Hbl (TE_sym _ _ _ _ (ty_eq_weaken _ _ _ _ _ (proj1 (HG' _ HG)) (proj2 (Ha _ HG) _ Hal)))).
Defined. (* computes: a decider, run by reduction *)

End Family.

(** A code of a Glue type infers its base's universe, read off the
    base's closure, when its fiber is checked against that universe and
    its equivalence against the equivalences of the fiber's and the
    base's decodings, both under the hypotheses with the cofibration
    added. *)
Definition infer_cglue_by c t f b : checks (c :: phi) t -> checks (c :: phi) f -> infers phi b ->
  infers phi (cglue c t f b).
Proof.
  intros ct cf ib D Ex.
  destruct (ib _ Ex) as [[[[A rho] delta] HC] | N];
    [| right; intros Gamma HG X (Y & (l & _ & Hbl & _) & _)%has_ty_inv; exact (N _ HG _ Hbl)].
  destruct (rd _ _ _ _ (ex_ty_of_inferred _ _ _ _ Ex HC)) as [[j Hu] | Hn];
    [| right; intros Gamma HG X (Y & (l & _ & Hbl & _) & _)%has_ty_inv; destruct (HC _ HG) as (T & (HT & Hpr) & H);
       exact (Hn _ _ HG (conj (has_ty_wf_ty _ _ _ _ HT) H) l (TE_sym _ _ _ _ (Hpr _ Hbl)))].
  pose proof (inferred_univ _ _ _ _ _ HC Hu) as Hb; pose proof (cof_le_tl phi c) as Le.
  pose (L := fun Gamma (HG : ctx_of phi D Gamma) => ctx_of_le _ _ _ _ Le HG).
  pose (HU := fun Gamma (HG : ctx_of phi D Gamma) => ty_of_syn _ _ _ _ (L _ HG) (W_U _ _ j (proj1 (L _ HG)))).
  assert (Ex1 : exists Gamma A', ctx_of (c :: phi) D Gamma /\ ty_of (c :: phi) Gamma (syn_clo D (TU j)) A')
    by (destruct Ex as (Gamma & HG); exact (ex_intro _ _ (ex_intro _ _ (conj (L _ HG) (HU _ HG))))).
  destruct (ct _ _ Ex1) as [Ht | Nt];
    [| right; intros Gamma HG X (Y & (l & _ & Hbl & Htl & _) & _)%has_ty_inv; apply (Nt _ _ (L _ HG) (HU _ HG));
       exact (T_conv _ _ _ _ _ Htl (TE_sym _ _ _ _ (ty_eq_cof_le _ _ _ _ _ (proj2 (Hb _ HG) _ Hbl) Le)))].
  pose (Ht' := fun Gamma (HG : ctx_of phi D Gamma) => Ht _ _ (L _ HG) (HU _ HG)).
  pose (WT := fun Gamma (HG : ctx_of phi D Gamma) => W_El _ _ _ _ (Ht' _ HG)).
  pose (WB := fun Gamma (HG : ctx_of phi D Gamma) => W_El _ _ _ _ (has_ty_cof_weaken _ c _ _ _ (proj1 (Hb _ HG)))).
  pose (HE := fun Gamma (HG : ctx_of phi D Gamma) => ty_of_syn _ _ _ _ (L _ HG)
    (proj1 (ty_eq_wf_ty _ _ _ _ (equiv_eq _ _ _ _ _ _ (WT _ HG) (WB _ HG) (TE_refl _ _ _ (WT _ HG)) (TE_refl _ _ _ (WB _ HG)))))).
  assert (Ex2 : exists Gamma A', ctx_of (c :: phi) D Gamma /\
    ty_of (c :: phi) Gamma (syn_clo D (equiv (TEl t) (TEl b))) A')
    by (destruct Ex as (Gamma & HG); exact (ex_intro _ _ (ex_intro _ _ (conj (L _ HG) (HE _ HG))))).
  destruct (cf _ _ Ex2) as [Hf | Nf];
    [| right; intros Gamma HG X (Y & (l & _ & _ & _ & Hfl) & _)%has_ty_inv; exact (Nf _ _ (L _ HG) (HE _ HG) Hfl)].
  left; exists (syn_clo D (TU j)); intros Gamma HG; exists (TU j).
  split; [split | exact (proj2 (ty_of_syn _ _ _ _ HG (W_U _ _ _ (proj1 HG))))].
  - exact (T_cglue _ _ _ _ _ _ _ (proj1 (Hb _ HG)) (Ht' _ HG) (Hf _ _ (L _ HG) (HE _ HG))).
  - intros X (Y & (l & -> & Hbl & _) & E)%has_ty_inv; exact (TE_trans _ _ _ _ _ (proj2 (Hb _ HG) _ Hbl) E).
Defined. (* computes: a decider, run by reduction *)

End Reading.

(** The inversions of codes of Π and Σ types, with the equation of
    their universe to the type. *)
Lemma cpi_inv_univ phi Gamma a b X : has_ty phi Gamma (cpi a b) X ->
  exists l, ty_eq phi Gamma (TU l) X /\ has_ty phi Gamma a (TU l) /\ has_ty phi (TEl a :: Gamma) b (TU l).
Proof. intros (Y & (l & -> & Ha & Hb) & E)%has_ty_inv; exists l; exact (conj E (conj Ha Hb)). Qed.

Lemma csigma_inv_univ phi Gamma a b X : has_ty phi Gamma (csigma a b) X ->
  exists l, ty_eq phi Gamma (TU l) X /\ has_ty phi Gamma a (TU l) /\ has_ty phi (TEl a :: Gamma) b (TU l).
Proof. intros (Y & (l & -> & Ha & Hb) & E)%has_ty_inv; exists l; exact (conj E (conj Ha Hb)). Qed.

(** * Codes under no hypotheses or absurd ones *)

(** A closure read as a universe under no hypotheses or absurd ones. *)
Definition read_univ_nil_absurd phi : phi = [] \/ entails phi cbot -> forall D A rho delta,
  (exists Gamma T, ctx_of phi D Gamma /\ ty_of phi Gamma (A, rho, delta) T) -> univ_reading phi D A rho delta.
Proof.
  intros Hf D A rho delta Ex; destruct (entails_dec phi cbot) as [Hb | Nb]; [exact (read_univ_absurd _ _ _ _ _ Hb) |].
  destruct phi as [| c phi']; [exact (read_univ_at _ _ _ _ Ex) |].
  exfalso; destruct Hf as [E | Hb]; [discriminate | exact (Nb Hb)].
Defined. (* computes: a decider, run by reduction *)

Definition infer_cpi phi a b (Hf : phi = [] \/ entails phi cbot) : infers phi a -> checks phi b -> infers phi (cpi a b) :=
  infer_cfam_by phi (read_univ_nil_absurd phi Hf) cpi (T_cpi phi) (cpi_inv_univ phi) a b.

Definition infer_csigma phi a b (Hf : phi = [] \/ entails phi cbot) :
  infers phi a -> checks phi b -> infers phi (csigma a b) :=
  infer_cfam_by phi (read_univ_nil_absurd phi Hf) csigma (T_csigma phi) (csigma_inv_univ phi) a b.

Definition infer_cglue phi c t f b (Hf : phi = [] \/ entails phi cbot) :
  checks (c :: phi) t -> checks (c :: phi) f -> infers phi b -> infers phi (cglue c t f b) :=
  infer_cglue_by phi (read_univ_nil_absurd phi Hf) c t f b.

(** * Codes under pointed hypotheses *)

(** Under hypotheses that entail a solved face's equations, by the
    reading of the closure's instance at the face's unifier. *)
Definition infer_cpi_pointed phi F theta a b
  (HF : In F (choices (map nf phi))) (Hs : solve dvar F = Some theta) (He : forall e, In e F -> entails phi (eqc e)) :
  infers phi a -> checks phi b -> infers phi (cpi a b) :=
  infer_cfam_by phi (fun D A rho delta => read_univ_pointed_at phi F theta D A rho delta HF Hs He)
    cpi (T_cpi phi) (cpi_inv_univ phi) a b.

Definition infer_csigma_pointed phi F theta a b
  (HF : In F (choices (map nf phi))) (Hs : solve dvar F = Some theta) (He : forall e, In e F -> entails phi (eqc e)) :
  infers phi a -> checks phi b -> infers phi (csigma a b) :=
  infer_cfam_by phi (fun D A rho delta => read_univ_pointed_at phi F theta D A rho delta HF Hs He)
    csigma (T_csigma phi) (csigma_inv_univ phi) a b.

Definition infer_cglue_pointed phi F theta c t f b
  (HF : In F (choices (map nf phi))) (Hs : solve dvar F = Some theta) (He : forall e, In e F -> entails phi (eqc e)) :
  checks (c :: phi) t -> checks (c :: phi) f -> infers phi b -> infers phi (cglue c t f b) :=
  infer_cglue_by phi (fun D A rho delta => read_univ_pointed_at phi F theta D A rho delta HF Hs He) c t f b.

(** * Examples *)

(** The code of the booleans at level 1 infers its universe at the
    empty context of closures under no hypotheses, and [cU 1 1] none. *)
Example infer_cbool_nil Ex : if infer_cbool [] 1 [] Ex then True else False.
Proof. exact I. Qed.

Example infer_cU_nil Ex : if infer_cU [] 1 1 [] Ex then False else True.
Proof. exact I. Qed.
