(** The data of the paper's singleton contractibility in C5: a path
    [p] from [a0] to [a1] constant under [α], with the facts about it
    that [ScontrLine.v] and [ScontrTyping.v] use, and case analysis on
    a disjunction of cofibrations. The hypothesis that [Λ_.a0] is a
    path from [a0] to [a1] under [α] stands for the presupposition of
    [T_idpair]'s equation, which is not available at this stage: a
    presupposition proof can discharge it from its induction hypothesis
    on that premise.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.16, p. 454 (the definition of [scontr] and
    its [s]).

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require Import Entailment.
From Loquat.CartesianTarget Require Export Functionality.
From Loquat.CartesianTarget Require Import KanSystems.
Import ListNotations.

(** * Case analysis on a disjunction of cofibrations *)

Lemma tm_eq_cases phi Gamma a b t u A :
  entails phi (cor a b) -> wf_ty phi Gamma A ->
  has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  tm_eq (a :: phi) Gamma t u A -> tm_eq (b :: phi) Gamma t u A -> tm_eq phi Gamma t u A.
Proof.
  intros Hc HA Ht Hu Ea Eb.
  assert (Hta : has_ty (a :: phi) Gamma t A) by now apply has_ty_cof_weaken.
  assert (Htb : has_ty (b :: phi) Gamma t A) by now apply has_ty_cof_weaken.
  apply E_trans with (tsplit a t b t); [now apply E_split_eta |].
  apply E_trans with (tsplit a u b u); [| now apply E_sym, E_split_eta].
  apply E_split; try assumption; try (apply E_hyp; now left).
  apply T_split; try assumption.
  apply Typing.E_refl; now apply has_ty_cof_weaken.
Qed.

(** * The path's data *)

(** What [scontr] takes: a path from [a0] to [a1], constant under [α];
    the last component is the presupposition of the equation before
    it. *)
Definition sdata phi Gamma A a0 a1 a p : Prop :=
  wf_ty phi Gamma A /\ has_ty phi Gamma a0 A /\ has_ty phi Gamma a1 A /\
  has_ty phi Gamma p (TPath (ty_dshift A) a0 a1) /\
  tm_eq (a :: phi) Gamma p (plam (tm_dshift a0)) (TPath (ty_dshift A) a0 a1) /\
  has_ty (a :: phi) Gamma (plam (tm_dshift a0)) (TPath (ty_dshift A) a0 a1).

Lemma tm_eq_dshift phi Gamma t u A :
  tm_eq phi Gamma t u A ->
  tm_eq (cshift_ctx phi) (dshift_ctx Gamma) (tm_dshift t) (tm_dshift u) (ty_dshift A).
Proof. intros H; exact (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ H dshift). Qed.

Lemma ty_dshift_path A a0 a1 :
  ty_dshift (TPath (ty_dshift A) a0 a1)
  = TPath (ty_dshift (ty_dshift A)) (tm_dshift a0) (tm_dshift a1).
Proof. unfold ty_dshift at 1; cbn [ty_dsubst]; now rewrite ty_dsubst_up_shift. Qed.

Lemma tm_dshift_plam_shift a :
  tm_dshift (plam (tm_dshift a)) = plam (tm_dshift (tm_dshift a)).
Proof. unfold tm_dshift at 1; cbn [tm_dsubst]; now rewrite tm_dsubst_up_shift. Qed.

Lemma sdata_shift phi Gamma A a0 a1 a p :
  sdata phi Gamma A a0 a1 a p ->
  sdata (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A) (tm_dshift a0) (tm_dshift a1)
    (cshift a) (tm_dshift p).
Proof.
  intros (HA & H0 & H1 & Hp & E & Hc).
  pose proof (has_ty_dshift _ _ _ _ Hp) as Hp'.
  pose proof (tm_eq_dshift _ _ _ _ _ E) as E'.
  pose proof (has_ty_dshift _ _ _ _ Hc) as Hc'.
  rewrite ty_dshift_path in Hp', E', Hc'; rewrite tm_dshift_plam_shift in E', Hc'.
  repeat split; first [now apply wf_ty_dshift | now apply has_ty_dshift | assumption].
Qed.

Lemma sdata_papp phi Gamma A a0 a1 a p r :
  sdata phi Gamma A a0 a1 a p -> has_ty phi Gamma (papp p r) A.
Proof.
  intros (_ & _ & _ & Hp & _); pose proof (T_papp _ _ _ _ _ _ r Hp) as H.
  now rewrite ty_dsubst1_shift in H.
Qed.

Lemma sdata_end0 phi Gamma A a0 a1 a p :
  sdata phi Gamma A a0 a1 a p -> tm_eq phi Gamma (papp p d0) a0 A.
Proof.
  intros (_ & _ & _ & Hp & _); pose proof (E_papp0 _ _ _ _ _ _ Hp) as H.
  now rewrite ty_dsubst1_shift in H.
Qed.

Lemma sdata_end1 phi Gamma A a0 a1 a p :
  sdata phi Gamma A a0 a1 a p -> tm_eq phi Gamma (papp p d1) a1 A.
Proof.
  intros (_ & _ & _ & Hp & _); pose proof (E_papp1 _ _ _ _ _ _ Hp) as H.
  now rewrite ty_dsubst1_shift in H.
Qed.

(** Under [α], the path is constant at [a0]. *)
Lemma sdata_const phi Gamma A a0 a1 a p r :
  sdata phi Gamma A a0 a1 a p -> tm_eq (a :: phi) Gamma (papp p r) a0 A.
Proof.
  intros (HA & H0 & H1 & Hp & E & Hc).
  assert (H0' : has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (tm_dshift a0) (ty_dshift A))
    by now apply has_ty_cof_weaken, has_ty_dshift.
  pose proof (E_papp _ _ _ _ _ _ _ r r E (Entailment.E_refl _ _)) as E1.
  pose proof (E_path_beta _ _ _ _ _ _ r Hc H0') as E2.
  rewrite ty_dsubst1_shift in E1, E2; rewrite tm_dsubst1_shift in E2.
  exact (E_trans _ _ _ _ _ _ E1 E2).
Qed.

Lemma sdata_incl phi psi Gamma A a0 a1 a p :
  sdata phi Gamma A a0 a1 a p -> incl phi psi -> sdata psi Gamma A a0 a1 a p.
Proof.
  intros (HA & H0 & H1 & Hp & E & Hc) Hi.
  assert (Hi2 : incl (a :: phi) (a :: psi)) by (intros z [<- | Hz]; [now left | right; now apply Hi]).
  repeat split;
    first [exact (wf_ty_incl _ _ _ _ HA Hi) | exact (has_ty_incl _ _ _ _ _ H0 Hi)
          | exact (has_ty_incl _ _ _ _ _ H1 Hi) | exact (has_ty_incl _ _ _ _ _ Hp Hi)
          | exact (tm_eq_incl _ _ _ _ _ _ E Hi2) | exact (has_ty_incl _ _ _ _ _ Hc Hi2)].
Qed.

Lemma has_ty_by_entails phi Gamma a t A :
  entails phi a -> has_ty (a :: phi) Gamma t A -> has_ty phi Gamma t A.
Proof.
  intros Ha H; apply (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ H).
  intros c [<- | Hc]; [exact Ha | now apply E_hyp].
Qed.
