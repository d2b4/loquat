(** Inversion of the judgmental equality of types of C2-Plain, under
    cofibrations that are consistent and have the disjunction property,
    those of no hypotheses among them: a Glue type whose cofibration
    they entail is read as its partial type; then two equal Glue types
    have equivalent cofibrations, equal bases, and on the cofibration
    equal partial types and equal open terms of their equivalences, and
    types of different heads are not equal. The closure of the gluing
    relation under judgmental equality (GluingConv.v) reads it. Part
    (q4) of the experiment "Soundness of (a′) on C2-Plain"
    (docs/experiments/plainness-soundness.md).

    Source: Written here, following C2's Injectivity.v (CartesianGlue)
    for the fragment, and Huber, Canonicity for Cubical Type Theory,
    arXiv 1607.04156v2, §3 (p. 7), rule Gl-E, from which it differs as
    C2's file does: Gl-E is a rule of Huber's forcing relation, at one
    cofibration [φ ≠ 1] on both sides, whose premises also ask the two
    Glue types forced equal on [φ]; here the judgmental equality is
    inverted, of two Glue types whose cofibrations entail each other,
    and gives their partial types equal on the cofibration in that
    premise's place. Departure from C2: an
    equivalence is a pair [qeqv f g] of open terms, so two equal Glue
    types have equal open terms, each in the context extended by the
    type of its argument, where C2's have equal equivalences.

    System: CartesianGlue_Plain. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Decision.
From Loquat.CartesianGlue_Plain Require Export Presupposition.
From Loquat.CartesianGlue_Plain Require Import Stability.
Import ListNotations.

(** * The view of an equality of types *)

(** A type read under [ψ]: a Glue type whose cofibration [ψ] entails
    is read as its partial type. *)
Fixpoint whd (psi : list cof) (A : ty) : ty :=
  match A with
  | TGlue a T _ _ => if Decision.entails_dec psi a then whd psi T else A
  | _ => A
  end.

(** What an equality of two Glue types gives: equivalent cofibrations,
    equal bases, and on the cofibration equal partial types and equal
    open terms of the equivalences. *)
Definition glue_eq (psi : list cof) (Gamma : list ty) (a : cof) (T : ty) (e : tm)
  (B : ty) (a' : cof) (T' : ty) (e' : tm) (B' : ty) : Prop :=
  entails (a :: psi) a' /\ entails (a' :: psi) a /\
  ty_eq psi Gamma B B' /\ ty_eq (a :: psi) Gamma T T' /\
  exists f g f' g', e = qeqv f g /\ e' = qeqv f' g' /\
    tm_eq (a :: psi) (T :: Gamma) f f' (ty_ren S B) /\
    tm_eq (a :: psi) (B :: Gamma) g g' (ty_ren S T).

(** What an equality of types gives, by the heads they are read with. *)
Definition head_eq (psi : list cof) (Gamma : list ty) (A B : ty) : Prop :=
  match whd psi A, whd psi B with
  | TBool, TBool => True
  | TGlue a T e B, TGlue a' T' e' B' => glue_eq psi Gamma a T e B a' T' e' B'
  | _, _ => False
  end.

(** * Inversion of well-formedness *)

Lemma wf_glue_inv_any phi Gamma a T e B :
  wf_ty phi Gamma (TGlue a T e B) ->
  exists f g, e = qeqv f g /\ wf_ty phi Gamma B /\ wf_ty (a :: phi) Gamma T /\
    has_ty (a :: phi) (T :: Gamma) f (ty_ren S B) /\
    has_ty (a :: phi) (B :: Gamma) g (ty_ren S T).
Proof. intros H; inversion H; subst; now exists f, g. Qed.

(** * The view of Glue types is an equivalence *)

Section Move.

Let Lwf := proj1 (proj2 judg_cof_le).
Let Lty := proj1 (proj2 (proj2 (proj2 judg_cof_le))).
Let Ltm := proj2 (proj2 (proj2 (proj2 judg_cof_le))).

(** An open term's equation moved to an equivalent cofibration, an
    equal type of its argument and an equal type of its result. *)
Lemma open_eq_move psi Gamma a a' T T' B B' f f' :
  entails (a :: psi) a' -> wf_ty (a :: psi) Gamma T -> ty_eq (a :: psi) Gamma T T' ->
  ty_eq (a :: psi) Gamma B B' ->
  tm_eq (a' :: psi) (T' :: Gamma) f f' (ty_ren S B') ->
  tm_eq (a :: psi) (T :: Gamma) f f' (ty_ren S B).
Proof.
  intros Ha HT ET EB H.
  pose proof (Ltm _ _ _ _ _ H _ (cof_le_swap _ _ _ Ha)) as H1.
  pose proof (wf_ty_wf_ctx _ _ _ HT) as HG.
  pose proof (tm_eq_binder _ _ _ _ HG HT ET _ _ _ H1) as H2.
  apply E_conv with (ty_ren S B'); [exact H2 |].
  apply ty_eq_weaken; [exact (C_cons _ _ _ HG HT) | exact (TE_sym _ _ _ _ EB)].
Qed.

Lemma glue_eq_refl psi Gamma a T e B :
  wf_ty psi Gamma (TGlue a T e B) -> glue_eq psi Gamma a T e B a T e B.
Proof.
  intros (f & g & -> & HB & HT & Hf & Hg)%wf_glue_inv_any.
  repeat split; auto using entails_head, TE_refl.
  exists f, g, f, g; repeat split; now apply E_refl.
Qed.

Lemma glue_eq_sym psi Gamma a T e B a' T' e' B' :
  glue_eq psi Gamma a T e B a' T' e' B' -> glue_eq psi Gamma a' T' e' B' a T e B.
Proof.
  intros (Ha & Ha' & EB & ET & f & g & f' & g' & -> & -> & Ef & Eg).
  pose proof (Lty _ _ _ _ ET _ (cof_le_swap _ _ _ Ha')) as ET'.
  pose proof (Lty _ _ _ _ EB _ (cof_le_tl psi a')) as EB'.
  repeat split; [exact Ha' | exact Ha | now apply TE_sym | now apply TE_sym |].
  exists f', g', f, g; repeat split; apply E_sym.
  - exact (open_eq_move _ _ _ _ _ _ _ _ _ _ Ha' (proj2 (ty_eq_wf_ty _ _ _ _ ET'))
      (TE_sym _ _ _ _ ET') (TE_sym _ _ _ _ EB') Ef).
  - exact (open_eq_move _ _ _ _ _ _ _ _ _ _ Ha' (proj2 (ty_eq_wf_ty _ _ _ _ EB'))
      (TE_sym _ _ _ _ EB') (TE_sym _ _ _ _ ET') Eg).
Qed.

Lemma glue_eq_trans psi Gamma a T e B a' T' e' B' a'' T'' e'' B'' :
  glue_eq psi Gamma a T e B a' T' e' B' -> glue_eq psi Gamma a' T' e' B' a'' T'' e'' B'' ->
  glue_eq psi Gamma a T e B a'' T'' e'' B''.
Proof.
  intros (Ha & Ha' & EB & ET & f & g & f' & g' & -> & E1 & Ef & Eg)
    (Hb & Hb' & EB2 & ET2 & f2 & g2 & f'' & g'' & E2 & -> & Ef' & Eg').
  rewrite E1 in E2; injection E2 as <- <-.
  pose proof (cof_le_swap _ _ _ Ha) as Hle.
  pose proof (cof_le_swap _ _ _ Hb') as Hle'.
  pose proof (Lty _ _ _ _ EB _ (cof_le_tl psi a)) as EBa.
  pose proof (proj1 (ty_eq_wf_ty _ _ _ _ ET)) as HT.
  pose proof (proj1 (ty_eq_wf_ty _ _ _ _ EBa)) as HB.
  repeat split.
  - exact (entails_le _ _ _ Hb Hle).
  - exact (entails_le _ _ _ Ha' Hle').
  - now apply TE_trans with B'.
  - apply TE_trans with T'; [exact ET | exact (Lty _ _ _ _ ET2 _ Hle)].
  - exists f, g, f'', g''; repeat split.
    + apply E_trans with f'; [exact Ef |].
      exact (open_eq_move _ _ _ _ _ _ _ _ _ _ Ha HT ET EBa Ef').
    + apply E_trans with g'; [exact Eg |].
      exact (open_eq_move _ _ _ _ _ _ _ _ _ _ Ha HB EBa ET Eg').
Qed.

End Move.

(** * Inversion *)

Lemma whd_glue_in psi a T e B :
  entails psi a -> whd psi (TGlue a T e B) = whd psi T.
Proof. intros H; cbn; now destruct (Decision.entails_dec psi a). Qed.

Lemma whd_glue_out psi a T e B :
  ~ entails psi a -> whd psi (TGlue a T e B) = TGlue a T e B.
Proof. intros H; cbn; now destruct (Decision.entails_dec psi a). Qed.

Lemma head_eq_refl psi Gamma A : wf_ty psi Gamma A -> head_eq psi Gamma A A.
Proof.
  unfold head_eq; induction A as [| | | | a T IHT e B _]; intros HA; cbn;
    try solve [exact I | inversion HA].
  destruct (Decision.entails_dec psi a) as [Ha | Ha]; [| now apply glue_eq_refl].
  destruct (wf_glue_inv_any _ _ _ _ _ _ HA) as (f & g & _ & _ & HT & _); apply IHT.
  exact (proj1 (proj2 judg_cof_le) _ _ _ HT _ (cof_le_cut _ _ Ha)).
Qed.

Lemma head_eq_sym psi Gamma A B : head_eq psi Gamma A B -> head_eq psi Gamma B A.
Proof.
  unfold head_eq; destruct (whd psi A), (whd psi B); intros H;
    try contradiction; try exact I; now apply glue_eq_sym.
Qed.

Lemma head_eq_trans psi Gamma A B C :
  head_eq psi Gamma A B -> head_eq psi Gamma B C -> head_eq psi Gamma A C.
Proof.
  unfold head_eq; destruct (whd psi A), (whd psi B), (whd psi C); intros H1 H2;
    cbn in H1, H2 |- *; try contradiction; try exact I.
  eapply glue_eq_trans; [exact H1 | exact H2].
Qed.

Theorem ty_eq_inv phi Gamma A B :
  ty_eq phi Gamma A B ->
  forall psi, Decision.cof_prime psi -> cof_le psi phi -> head_eq psi Gamma A B.
Proof.
  pose proof (proj1 (proj2 judg_cof_le)) as Lwf.
  pose proof (proj1 (proj2 (proj2 (proj2 judg_cof_le)))) as Lty.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_cof_le)))) as Ltm.
  induction 1 as [phi Gamma A HA | phi Gamma A B _ IH
    | phi Gamma A B C _ IH1 _ IH2
    | phi Gamma a a' T T' f f' g g' B B' HG Ha Ha' HT IHT Hf Hg HB _
    | phi Gamma a T e B HG Ha | phi Gamma A B Hbot _ _
    | phi Gamma A B a b Hab HA HB _ IHa _ IHb];
    intros psi Hp Hle.
  - exact (head_eq_refl _ _ _ (Lwf _ _ _ HA _ Hle)).
  - exact (head_eq_sym _ _ _ _ (IH _ Hp Hle)).
  - exact (head_eq_trans _ _ _ _ _ (IH1 _ Hp Hle) (IH2 _ Hp Hle)).
  - destruct (Decision.entails_dec psi a) as [Hpa | Hpa].
    + assert (Hpa' : entails psi a').
      { exact (entails_le _ _ _ Ha (cof_le_cons_r _ _ _ Hle Hpa)). }
      unfold head_eq; rewrite (whd_glue_in _ _ _ _ _ Hpa), (whd_glue_in _ _ _ _ _ Hpa').
      exact (IHT _ Hp (cof_le_cons_r _ _ _ Hle Hpa)).
    + assert (Hpa' : ~ entails psi a').
      { intros Hpa'; apply Hpa; exact (entails_le _ _ _ Ha' (cof_le_cons_r _ _ _ Hle Hpa')). }
      unfold head_eq; rewrite (whd_glue_out _ _ _ _ _ Hpa), (whd_glue_out _ _ _ _ _ Hpa').
      pose proof (cof_le_cons _ _ a Hle) as Hle'.
      repeat split.
      * exact (entails_le _ _ _ Ha Hle').
      * exact (entails_le _ _ _ Ha' (cof_le_cons _ _ a' Hle)).
      * exact (Lty _ _ _ _ HB _ Hle).
      * exact (Lty _ _ _ _ HT _ Hle').
      * exists f, g, f', g'; repeat split; [exact (Ltm _ _ _ _ _ Hf _ Hle') |].
        exact (Ltm _ _ _ _ _ Hg _ Hle').
  - assert (Hpa : entails psi a) by exact (entails_le _ _ _ Ha Hle).
    unfold head_eq; rewrite (whd_glue_in _ _ _ _ _ Hpa).
    destruct (wf_glue_inv_any _ _ _ _ _ _ HG) as (f & g & _ & _ & HT & _).
    exact (head_eq_refl psi Gamma T (Lwf _ _ _ HT _ (cof_le_cons_r _ _ _ Hle Hpa))).
  - exfalso; exact (proj1 Hp (entails_le _ _ _ Hbot Hle)).
  - destruct (proj2 Hp a b (entails_le _ _ _ Hab Hle)) as [Hpa | Hpb].
    + exact (IHa _ Hp (cof_le_cons_r _ _ _ Hle Hpa)).
    + exact (IHb _ Hp (cof_le_cons_r _ _ _ Hle Hpb)).
Qed.

(** * Without hypotheses *)

Corollary ty_eq_head Gamma A B : ty_eq [] Gamma A B -> head_eq [] Gamma A B.
Proof. intros H; exact (ty_eq_inv _ _ _ _ H _ Decision.cof_prime_nil (cof_le_refl _)). Qed.

Corollary glue_eq_inv Gamma a T e B a' T' e' B' :
  ~ entails [] a -> ~ entails [] a' ->
  ty_eq [] Gamma (TGlue a T e B) (TGlue a' T' e' B') ->
  glue_eq [] Gamma a T e B a' T' e' B'.
Proof.
  intros Ha Ha' H; pose proof (ty_eq_head _ _ _ H) as E; unfold head_eq in E.
  now rewrite (whd_glue_out _ _ _ _ _ Ha), (whd_glue_out _ _ _ _ _ Ha') in E.
Qed.
