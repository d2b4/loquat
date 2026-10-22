(** Inversion of the judgmental equality of types of C2, under
    cofibrations that are consistent and have the disjunction property,
    those of no hypotheses among them: a Glue type whose cofibration
    they entail is read as its partial type; then two equal Π or Σ
    types have equal domains and families equal at every typed
    argument, two equal path types have equal lines and endpoints, two
    equal Glue types have equivalent cofibrations, equal bases, and
    equal partial types, types of equivalences and equivalences on the
    cofibration, and types of different heads are not equal.

    Source: Written here, following C1c's [Injectivity.v]
    (CartesianPiSigma) and Huber, Canonicity for Cubical Type Theory,
    arXiv 1607.04156v2, §3 (p. 7), whose forced equality of Glue types
    (rule Gl-E), at a cofibration other than 1, asks for equal bases,
    and for equal types of equivalences and equal equivalences on the
    cofibration. Departure from C1c: under arbitrary hypotheses two
    equal Glue types may have bases that differ where the cofibration
    holds (a case split can put the cofibration on one side), so the
    inversion is stated under cofibrations [ψ] with the disjunction
    property, where the rule [TE_split] is inverted through the side
    that [ψ] entails, with no case analysis on a disjunction; no
    hypotheses have it, by the generic point of the cube model
    (CartesianInterval's [entails_nil_or]).

    System: CartesianGlue. Layer: syntactic metatheory.
    Dependencies: CartesianGlue.EquivTyping,
    CartesianInterval.Semantics, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Semantics Decision.
From Loquat.CartesianGlue Require Export EquivTyping.
Import ListNotations.

(** * One substitution *)

Lemma wf_ty_subst1 phi Gamma A B v :
  wf_ctx phi Gamma -> wf_ty phi (A :: Gamma) B -> has_ty phi Gamma v A ->
  wf_ty phi Gamma (ty_subst1 v B).
Proof.
  intros HG HB Hv.
  exact (proj1 (proj2 judg_subst) _ _ _ HB _ _ (subst_ok_one _ _ _ _ HG Hv) HG).
Qed.

Lemma ty_eq_subst1 phi Gamma A B B' v :
  wf_ctx phi Gamma -> ty_eq phi (A :: Gamma) B B' -> has_ty phi Gamma v A ->
  ty_eq phi Gamma (ty_subst1 v B) (ty_subst1 v B').
Proof.
  intros HG HB Hv.
  exact (proj1 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ HB _ _
    (subst_ok_one _ _ _ _ HG Hv) HG).
Qed.

(** * Cofibrations that decide their disjunctions *)

(** Consistent cofibrations that entail a side of each disjunction
    they entail. *)
Definition cof_prime (psi : list cof) : Prop :=
  ~ entails psi cbot /\
  forall a b, entails psi (cor a b) -> entails psi a \/ entails psi b.

Lemma cof_prime_nil : cof_prime [].
Proof. split; [exact Semantics.consistent | exact Decision.entails_nil_or]. Qed.

Lemma cof_le_cons_r psi phi a : cof_le psi phi -> entails psi a -> cof_le psi (a :: phi).
Proof. intros H Ha c [<- | Hc]; [exact Ha | exact (H c Hc)]. Qed.

(** * The view of an equality of types *)

(** A type read under [ψ]: a Glue type whose cofibration [ψ] entails
    is read as its partial type. *)
Fixpoint whd (psi : list cof) (A : ty) : ty :=
  match A with
  | TGlue a T _ _ => if Decision.entails_dec psi a then whd psi T else A
  | _ => A
  end.

(** What an equality of two Π or two Σ types gives: equal domains, and
    families equal at each argument. *)
Definition fam_eq (psi : list cof) (Gamma : list ty) (A B A' B' : ty) : Prop :=
  ty_eq psi Gamma A A' /\
  forall v, wf_ctx psi Gamma -> has_ty psi Gamma v A ->
    ty_eq psi Gamma (ty_subst1 v B) (ty_subst1 v B').

(** What an equality of two path types gives: equal lines and
    endpoints. *)
Definition path_eq (psi : list cof) (Gamma : list ty) (A : ty) (a0 a1 : tm)
  (B : ty) (b0 b1 : tm) : Prop :=
  ty_eq (cshift_ctx psi) (dshift_ctx Gamma) A B /\
  tm_eq psi Gamma a0 b0 (ty_dsubst1 d0 A) /\
  tm_eq psi Gamma a1 b1 (ty_dsubst1 d1 A).

(** What an equality of two Glue types gives, as Huber's rule Gl-E:
    equivalent cofibrations, equal bases, and on the cofibration equal
    partial types, types of equivalences and equivalences. *)
Definition glue_eq (psi : list cof) (Gamma : list ty) (a : cof) (T : ty) (f : tm)
  (B : ty) (a' : cof) (T' : ty) (f' : tm) (B' : ty) : Prop :=
  entails (a :: psi) a' /\ entails (a' :: psi) a /\
  ty_eq psi Gamma B B' /\ ty_eq (a :: psi) Gamma T T' /\
  ty_eq (a :: psi) Gamma (equiv T B) (equiv T' B') /\
  tm_eq (a :: psi) Gamma f f' (equiv T B).

(** What an equality of types gives, by the heads they are read with. *)
Definition head_eq (psi : list cof) (Gamma : list ty) (A B : ty) : Prop :=
  match whd psi A, whd psi B with
  | TBool, TBool => True
  | TPi A B, TPi A' B' => fam_eq psi Gamma A B A' B'
  | TSigma A B, TSigma A' B' => fam_eq psi Gamma A B A' B'
  | TPath A a0 a1, TPath B b0 b1 => path_eq psi Gamma A a0 a1 B b0 b1
  | TGlue a T f B, TGlue a' T' f' B' => glue_eq psi Gamma a T f B a' T' f' B'
  | _, _ => False
  end.

(** * Inversion of well-formedness *)

Lemma wf_pi_inv phi Gamma A B :
  wf_ty phi Gamma (TPi A B) -> wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B.
Proof. intros H; inversion H; subst; auto. Qed.

Lemma wf_sigma_inv phi Gamma A B :
  wf_ty phi Gamma (TSigma A B) -> wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B.
Proof. intros H; inversion H; subst; auto. Qed.

Lemma wf_path_inv phi Gamma A a0 a1 :
  wf_ty phi Gamma (TPath A a0 a1) ->
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
  has_ty phi Gamma a0 (ty_dsubst1 d0 A) /\ has_ty phi Gamma a1 (ty_dsubst1 d1 A).
Proof. intros H; inversion H; subst; auto. Qed.

Lemma wf_glue_inv phi Gamma a T f B :
  wf_ty phi Gamma (TGlue a T f B) ->
  wf_ty phi Gamma B /\ wf_ty (a :: phi) Gamma T /\ has_ty (a :: phi) Gamma f (equiv T B).
Proof. intros H; inversion H; subst; auto. Qed.

(** * The three views *)

Lemma fam_eq_refl psi Gamma A B :
  wf_ty psi Gamma A -> wf_ty psi (A :: Gamma) B -> fam_eq psi Gamma A B A B.
Proof.
  intros HA HB; split; [now apply TE_refl |].
  intros v HG Hv; apply TE_refl; exact (wf_ty_subst1 _ _ _ _ _ HG HB Hv).
Qed.

Lemma fam_eq_sym psi Gamma A B A' B' :
  fam_eq psi Gamma A B A' B' -> fam_eq psi Gamma A' B' A B.
Proof.
  intros [HA HB]; split; [now apply TE_sym |].
  intros v HG Hv; apply TE_sym, HB; [exact HG |].
  apply (T_conv _ _ _ A'); [exact Hv | now apply TE_sym].
Qed.

Lemma fam_eq_trans psi Gamma A B A' B' A'' B'' :
  fam_eq psi Gamma A B A' B' -> fam_eq psi Gamma A' B' A'' B'' ->
  fam_eq psi Gamma A B A'' B''.
Proof.
  intros [HA HB] [HA' HB']; split; [now apply TE_trans with A' |].
  intros v HG Hv; apply TE_trans with (ty_subst1 v B'); [now apply HB |].
  apply HB'; [exact HG | now apply (T_conv _ _ _ A)].
Qed.

Lemma path_eq_refl psi Gamma A a0 a1 :
  wf_ty psi Gamma (TPath A a0 a1) -> path_eq psi Gamma A a0 a1 A a0 a1.
Proof.
  intros (HA & H0 & H1)%wf_path_inv.
  repeat split; auto using TE_refl, Typing.E_refl.
Qed.

Lemma path_eq_sym psi Gamma A a0 a1 B b0 b1 :
  path_eq psi Gamma A a0 a1 B b0 b1 -> path_eq psi Gamma B b0 b1 A a0 a1.
Proof.
  intros (HAB & H0 & H1); repeat split; [now apply TE_sym | |];
    eapply E_conv; [apply E_sym, H0 | | apply E_sym, H1 |];
    now apply ty_eq_dsubst1.
Qed.

Lemma path_eq_trans psi Gamma A a0 a1 B b0 b1 C c0 c1 :
  path_eq psi Gamma A a0 a1 B b0 b1 -> path_eq psi Gamma B b0 b1 C c0 c1 ->
  path_eq psi Gamma A a0 a1 C c0 c1.
Proof.
  intros (HAB & HA0 & HA1) (HBC & HB0 & HB1); repeat split.
  - now apply TE_trans with B.
  - apply E_trans with b0; [assumption |].
    apply E_conv with (ty_dsubst1 d0 B); [assumption |].
    now apply ty_eq_dsubst1, TE_sym.
  - apply E_trans with b1; [assumption |].
    apply E_conv with (ty_dsubst1 d1 B); [assumption |].
    now apply ty_eq_dsubst1, TE_sym.
Qed.

Lemma glue_eq_refl psi Gamma a T f B :
  wf_ty psi Gamma (TGlue a T f B) -> glue_eq psi Gamma a T f B a T f B.
Proof.
  intros (HB & HT & Hf)%wf_glue_inv.
  pose proof (proj1 (proj2 judg_cof_le) _ _ _ HB _ (cof_le_tl psi a)) as HBa.
  repeat split; auto using entails_head, TE_refl, Typing.E_refl.
  apply equiv_eq; auto using TE_refl.
Qed.

Lemma glue_eq_sym psi Gamma a T f B a' T' f' B' :
  glue_eq psi Gamma a T f B a' T' f' B' -> glue_eq psi Gamma a' T' f' B' a T f B.
Proof.
  intros (Ha & Ha' & EB & ET & EE & Ef).
  pose proof (cof_le_swap _ _ _ Ha') as Hle.
  repeat split; [exact Ha' | exact Ha | now apply TE_sym | | |].
  - apply (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ (TE_sym _ _ _ _ ET) _ Hle).
  - apply (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ (TE_sym _ _ _ _ EE) _ Hle).
  - apply (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _
      (E_conv _ _ _ _ _ _ (E_sym _ _ _ _ _ Ef) EE) _ Hle).
Qed.

Lemma glue_eq_trans psi Gamma a T f B a' T' f' B' a'' T'' f'' B'' :
  glue_eq psi Gamma a T f B a' T' f' B' -> glue_eq psi Gamma a' T' f' B' a'' T'' f'' B'' ->
  glue_eq psi Gamma a T f B a'' T'' f'' B''.
Proof.
  intros (Ha & Ha' & EB & ET & EE & Ef) (Hb & Hb' & EB' & ET' & EE' & Ef').
  pose proof (cof_le_swap _ _ _ Ha) as Hle.
  pose proof (cof_le_swap _ _ _ Hb') as Hle'.
  pose proof (proj1 (proj2 (proj2 (proj2 judg_cof_le)))) as Lty.
  repeat split.
  - exact (entails_le _ _ _ Hb Hle).
  - exact (entails_le _ _ _ Ha' Hle').
  - now apply TE_trans with B'.
  - apply TE_trans with T'; [exact ET | exact (Lty _ _ _ _ ET' _ Hle)].
  - apply TE_trans with (equiv T' B'); [exact EE | exact (Lty _ _ _ _ EE' _ Hle)].
  - apply E_trans with f'; [exact Ef |].
    apply E_conv with (equiv T' B'); [| now apply TE_sym].
    exact (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ Ef' _ Hle).
Qed.

(** * Inversion *)

Lemma whd_glue_in psi a T f B :
  entails psi a -> whd psi (TGlue a T f B) = whd psi T.
Proof. intros H; cbn; now destruct (Decision.entails_dec psi a). Qed.

Lemma whd_glue_out psi a T f B :
  ~ entails psi a -> whd psi (TGlue a T f B) = TGlue a T f B.
Proof. intros H; cbn; now destruct (Decision.entails_dec psi a). Qed.

Lemma head_eq_refl psi Gamma A : wf_ty psi Gamma A -> head_eq psi Gamma A A.
Proof.
  unfold head_eq; induction A as [| A _ B _ | A _ B _ | A _ a0 a1 | a T IHT f B _];
    intros HA; cbn.
  - exact I.
  - apply wf_pi_inv in HA as [? ?]; now apply fam_eq_refl.
  - apply wf_sigma_inv in HA as [? ?]; now apply fam_eq_refl.
  - now apply path_eq_refl.
  - destruct (Decision.entails_dec psi a) as [Ha | Ha]; [| now apply glue_eq_refl].
    apply wf_glue_inv in HA as (_ & HT & _); apply IHT.
    exact (proj1 (proj2 judg_cof_le) _ _ _ HT _ (cof_le_cut _ _ Ha)).
Qed.

Lemma head_eq_sym psi Gamma A B : head_eq psi Gamma A B -> head_eq psi Gamma B A.
Proof.
  unfold head_eq; destruct (whd psi A), (whd psi B); intros H;
    try contradiction; try exact I;
    first [ now apply fam_eq_sym | now apply path_eq_sym | now apply glue_eq_sym ].
Qed.

Lemma head_eq_trans psi Gamma A B C :
  head_eq psi Gamma A B -> head_eq psi Gamma B C -> head_eq psi Gamma A C.
Proof.
  unfold head_eq; destruct (whd psi A), (whd psi B), (whd psi C); intros H1 H2;
    cbn in H1, H2 |- *; try contradiction; try exact I;
    first [ eapply fam_eq_trans; [exact H1 | exact H2]
          | eapply path_eq_trans; [exact H1 | exact H2]
          | eapply glue_eq_trans; [exact H1 | exact H2] ].
Qed.

Theorem ty_eq_inv phi Gamma A B :
  ty_eq phi Gamma A B -> forall psi, cof_prime psi -> cof_le psi phi -> head_eq psi Gamma A B.
Proof.
  pose proof (proj1 (proj2 judg_cof_le)) as Lwf.
  pose proof (proj1 (proj2 (proj2 (proj2 judg_cof_le)))) as Lty.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_cof_le)))) as Ltm.
  induction 1 as [phi Gamma A HA | phi Gamma A B _ IH
    | phi Gamma A B C _ IH1 _ IH2 | phi Gamma A A' B B' HA HAA' _ HBB' _
    | phi Gamma A A' B B' HA HAA' _ HBB' _
    | phi Gamma A A' a0 a0' a1 a1' HAA' _ H0 H1
    | phi Gamma a a' T T' f f' B B' HG Ha Ha' HT IHT Hf HB _
    | phi Gamma a T f B HG Ha | phi Gamma A B Hbot _ _
    | phi Gamma A B a b Hab HA HB _ IHa _ IHb];
    intros psi Hp Hle.
  - exact (head_eq_refl _ _ _ (Lwf _ _ _ HA _ Hle)).
  - exact (head_eq_sym _ _ _ _ (IH _ Hp Hle)).
  - exact (head_eq_trans _ _ _ _ _ (IH1 _ Hp Hle) (IH2 _ Hp Hle)).
  - unfold head_eq; cbn; split; [exact (Lty _ _ _ _ HAA' _ Hle) |].
    intros v HG Hv; exact (ty_eq_subst1 _ _ _ _ _ _ HG (Lty _ _ _ _ HBB' _ Hle) Hv).
  - unfold head_eq; cbn; split; [exact (Lty _ _ _ _ HAA' _ Hle) |].
    intros v HG Hv; exact (ty_eq_subst1 _ _ _ _ _ _ HG (Lty _ _ _ _ HBB' _ Hle) Hv).
  - unfold head_eq; cbn; repeat split.
    + exact (Lty _ _ _ _ HAA' _ (cof_le_shift _ _ Hle)).
    + exact (Ltm _ _ _ _ _ H0 _ Hle).
    + exact (Ltm _ _ _ _ _ H1 _ Hle).
  - destruct (Decision.entails_dec psi a) as [Hpa | Hpa].
    + assert (Hpa' : entails psi a').
      { exact (entails_le _ _ _ Ha (cof_le_cons_r _ _ _ Hle Hpa)). }
      unfold head_eq; rewrite (whd_glue_in _ _ _ _ _ Hpa), (whd_glue_in _ _ _ _ _ Hpa').
      exact (IHT _ Hp (cof_le_cons_r _ _ _ Hle Hpa)).
    + assert (Hpa' : ~ entails psi a').
      { intros Hpa'; apply Hpa; exact (entails_le _ _ _ Ha' (cof_le_cons_r _ _ _ Hle Hpa')). }
      unfold head_eq; rewrite (whd_glue_out _ _ _ _ _ Hpa), (whd_glue_out _ _ _ _ _ Hpa').
      pose proof (cof_le_cons _ _ a Hle) as Hle'.
      apply wf_glue_inv in HG as (HB0 & HT0 & _).
      repeat split.
      * exact (entails_le _ _ _ Ha Hle').
      * exact (entails_le _ _ _ Ha' (cof_le_cons _ _ a' Hle)).
      * exact (Lty _ _ _ _ HB _ Hle).
      * exact (Lty _ _ _ _ HT _ Hle').
      * apply equiv_eq; [exact (Lwf _ _ _ HT0 _ Hle') | | exact (Lty _ _ _ _ HT _ Hle') |].
        -- exact (Lwf _ _ _ HB0 _ (fun c Hc => entails_le _ _ _ (Hle c Hc) (cof_le_tl _ _))).
        -- exact (Lty _ _ _ _ HB _ (fun c Hc => entails_le _ _ _ (Hle c Hc) (cof_le_tl _ _))).
      * exact (Ltm _ _ _ _ _ Hf _ Hle').
  - assert (Hpa : entails psi a) by exact (entails_le _ _ _ Ha Hle).
    unfold head_eq; rewrite (whd_glue_in _ _ _ _ _ Hpa).
    apply wf_glue_inv in HG as (_ & HT & _).
    exact (head_eq_refl psi Gamma T (Lwf _ _ _ HT _ (cof_le_cons_r _ _ _ Hle Hpa))).
  - exfalso; exact (proj1 Hp (entails_le _ _ _ Hbot Hle)).
  - destruct (proj2 Hp a b (entails_le _ _ _ Hab Hle)) as [Hpa | Hpb].
    + exact (IHa _ Hp (cof_le_cons_r _ _ _ Hle Hpa)).
    + exact (IHb _ Hp (cof_le_cons_r _ _ _ Hle Hpb)).
Qed.

(** * Without hypotheses *)

Corollary pi_eq_inv Gamma A B A' B' :
  ty_eq [] Gamma (TPi A B) (TPi A' B') -> fam_eq [] Gamma A B A' B'.
Proof. intros H; exact (ty_eq_inv _ _ _ _ H _ cof_prime_nil (cof_le_refl _)). Qed.

Corollary sigma_eq_inv Gamma A B A' B' :
  ty_eq [] Gamma (TSigma A B) (TSigma A' B') -> fam_eq [] Gamma A B A' B'.
Proof. intros H; exact (ty_eq_inv _ _ _ _ H _ cof_prime_nil (cof_le_refl _)). Qed.

Corollary path_eq_inv Gamma A a0 a1 B b0 b1 :
  ty_eq [] Gamma (TPath A a0 a1) (TPath B b0 b1) -> path_eq [] Gamma A a0 a1 B b0 b1.
Proof. intros H; exact (ty_eq_inv _ _ _ _ H _ cof_prime_nil (cof_le_refl _)). Qed.

Corollary glue_eq_inv Gamma a T f B a' T' f' B' :
  ~ entails [] a -> ~ entails [] a' ->
  ty_eq [] Gamma (TGlue a T f B) (TGlue a' T' f' B') ->
  glue_eq [] Gamma a T f B a' T' f' B'.
Proof.
  intros Ha Ha' H; pose proof (ty_eq_inv _ _ _ _ H _ cof_prime_nil (cof_le_refl _)) as H'.
  unfold head_eq in H'; now rewrite (whd_glue_out _ _ _ _ _ Ha), (whd_glue_out _ _ _ _ _ Ha') in H'.
Qed.

(** A Glue type on a cofibration that holds is its partial type, so it
    has the partial type's head; on one that does not, it is a type of
    its own head. *)
Example glue_pi_neq a T f B A0 B0 :
  ~ entails [] a -> ~ ty_eq [] [] (TGlue a T f B) (TPi A0 B0).
Proof.
  intros Ha H; pose proof (ty_eq_inv _ _ _ _ H _ cof_prime_nil (cof_le_refl _)) as H'.
  unfold head_eq in H'; rewrite (whd_glue_out _ _ _ _ _ Ha) in H'; exact H'.
Qed.
