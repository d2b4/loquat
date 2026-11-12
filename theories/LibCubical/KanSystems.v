(** Typing of systems that join a path to its endpoints, generic over
    the terms and the judgments of the cubical rows: a system whose part
    on [α] applies a path to a dimension term [e], and whose parts on
    [e = 0] and [e = 1] are the endpoints of that path, is typed, is that
    endpoint where [e] is one, and equals any path that agrees with the
    first part on [α], applied to [e]. As in [UnifierInst.v], each lemma
    takes C1a's dimensions and cofibrations, the row's syntax and
    judgments, and the rules and laws its proof uses as arguments, every
    one of them in the order of the section below, so that a row takes a
    lemma as [gen x] with a notation [gen] that supplies them.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C1b's to C4's [KanSystems.v]
    (CartesianPaths, CartesianPiSigma, CartesianGlue, CartesianCircle,
    CartesianUniverses), written for the tube of the Kan equation of
    path types of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.10 (p. 447), whose system
    [[α ↦ z.t x, (x = 0) ↦ _.a0, (x = 1) ↦ _.a1]] is binary here: [α]
    against a system of the two endpoints, whose faces bind [z], as [a0]
    and [a1] may depend on it.

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section KanSystems.

(** C1a's dimensions, cofibrations, entailment and order, and the row's
    path types, path application, systems and judgments. *)
Variables (dim cof : Type) (d0 d1 : dim) (ceq : dim -> dim -> cof)
  (cor : cof -> cof -> cof) (cbot : cof)
  (entails : list cof -> cof -> Prop)
  (cof_le : list cof -> list cof -> Prop)
  (ty tm : Type) (ty_dsubst1 : dim -> ty -> ty)
  (TPath : ty -> tm -> tm -> ty) (papp : tm -> dim -> tm)
  (tsplit : cof -> tm -> cof -> tm -> tm) (abort : tm)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (ty_eq : list cof -> list ty -> ty -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop).

(** C1a's rules and laws of entailment and order. *)
Hypotheses
  (E_hyp : forall phi a, In a phi -> entails phi a)
  (entails_refl : forall phi r, entails phi (ceq r r))
  (E_or_l : forall phi a b, entails phi a -> entails phi (cor a b))
  (E_or_r : forall phi a b, entails phi b -> entails phi (cor a b))
  (entails_bot01 : forall psi r,
    entails psi (ceq r d0) -> entails psi (ceq r d1) -> entails psi cbot)
  (entails_weaken : forall phi a, entails phi a ->
    forall psi, incl phi psi -> entails psi a)
  (cof_le_incl : forall phi psi, incl phi psi -> cof_le psi phi).

(** The row's rules and laws that the proofs use. *)
Hypotheses
  (wf_ty_cof_le : forall phi Gamma A, wf_ty phi Gamma A ->
    forall psi, cof_le psi phi -> wf_ty psi Gamma A)
  (has_ty_cof_le : forall phi Gamma t A, has_ty phi Gamma t A ->
    forall psi, cof_le psi phi -> has_ty psi Gamma t A)
  (tm_eq_cof_le : forall phi psi Gamma t u A,
    tm_eq phi Gamma t u A -> cof_le psi phi -> tm_eq psi Gamma t u A)
  (has_ty_cof_cut : forall phi a Gamma t A,
    entails phi a -> has_ty (a :: phi) Gamma t A -> has_ty phi Gamma t A)
  (tm_eq_or : forall phi Gamma a b t u A,
    entails phi (cor a b) -> wf_ty phi Gamma A ->
    has_ty phi Gamma t A -> has_ty phi Gamma u A ->
    tm_eq (a :: phi) Gamma t u A -> tm_eq (b :: phi) Gamma t u A ->
    tm_eq phi Gamma t u A)
  (T_conv : forall phi Gamma t A B,
    has_ty phi Gamma t A -> ty_eq phi Gamma A B -> has_ty phi Gamma t B)
  (T_papp : forall phi Gamma A a0 a1 t r,
    has_ty phi Gamma t (TPath A a0 a1) ->
    has_ty phi Gamma (papp t r) (ty_dsubst1 r A))
  (T_split : forall phi Gamma A a t b u,
    entails phi (cor a b) -> wf_ty phi Gamma A ->
    has_ty (a :: phi) Gamma t A -> has_ty (b :: phi) Gamma u A ->
    tm_eq (b :: a :: phi) Gamma t u A ->
    has_ty phi Gamma (tsplit a t b u) A)
  (E_refl : forall phi Gamma t A, has_ty phi Gamma t A -> tm_eq phi Gamma t t A)
  (E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A)
  (E_trans : forall phi Gamma t u v A,
    tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A -> tm_eq phi Gamma t v A)
  (E_conv : forall phi Gamma t u A B,
    tm_eq phi Gamma t u A -> ty_eq phi Gamma A B -> tm_eq phi Gamma t u B)
  (E_papp : forall phi Gamma A a0 a1 t t' r r',
    tm_eq phi Gamma t t' (TPath A a0 a1) -> entails phi (ceq r r') ->
    tm_eq phi Gamma (papp t r) (papp t' r') (ty_dsubst1 r A))
  (E_papp0 : forall phi Gamma A a0 a1 t,
    has_ty phi Gamma t (TPath A a0 a1) ->
    tm_eq phi Gamma (papp t d0) a0 (ty_dsubst1 d0 A))
  (E_papp1 : forall phi Gamma A a0 a1 t,
    has_ty phi Gamma t (TPath A a0 a1) ->
    tm_eq phi Gamma (papp t d1) a1 (ty_dsubst1 d1 A))
  (E_absurd : forall phi Gamma t A,
    entails phi cbot -> has_ty phi Gamma t A -> tm_eq phi Gamma t abort A)
  (E_split_l : forall phi Gamma A a t b u,
    has_ty phi Gamma (tsplit a t b u) A -> entails phi a ->
    tm_eq phi Gamma (tsplit a t b u) t A)
  (E_split_r : forall phi Gamma A a t b u,
    has_ty phi Gamma (tsplit a t b u) A -> entails phi b ->
    tm_eq phi Gamma (tsplit a t b u) u A).

(** Close an entailment by a hypothesis. *)
Local Ltac hyp := apply E_hyp; simpl; tauto.

(** * Weakening the cofibrations *)

Lemma has_ty_incl phi psi Gamma t A :
  has_ty phi Gamma t A -> incl phi psi -> has_ty psi Gamma t A.
Proof. intros H Hi; apply (has_ty_cof_le _ _ _ _ H); now apply cof_le_incl. Qed.

Lemma wf_ty_incl phi psi Gamma A :
  wf_ty phi Gamma A -> incl phi psi -> wf_ty psi Gamma A.
Proof. intros H Hi; apply (wf_ty_cof_le _ _ _ H); now apply cof_le_incl. Qed.

Lemma tm_eq_incl phi psi Gamma t u A :
  tm_eq phi Gamma t u A -> incl phi psi -> tm_eq psi Gamma t u A.
Proof. intros H Hi; apply (tm_eq_cof_le _ _ _ _ _ _ H); now apply cof_le_incl. Qed.

(** * A path and its endpoints *)

Section Split.

(** A system of three parts, typed at [A']: on [α], a path [t'] in the
    line [D] applied to [e]; on [e = 0] and [e = 1], the endpoints of
    that path. *)
Variables (psi : list cof) (Gamma : list ty) (al : cof) (e : dim)
  (A' D : ty) (t' a0' a1' : tm).

Let c0 := ceq e d0.
Let c1 := ceq e d1.

Hypothesis HA : wf_ty psi Gamma A'.
Hypothesis HD : ty_dsubst1 e D = A'.
Hypothesis HD0 : forall psi', incl psi psi' -> entails psi' c0 ->
  ty_eq psi' Gamma (ty_dsubst1 d0 D) A'.
Hypothesis HD1 : forall psi', incl psi psi' -> entails psi' c1 ->
  ty_eq psi' Gamma (ty_dsubst1 d1 D) A'.
Hypothesis Ht : has_ty (al :: psi) Gamma t' (TPath D a0' a1').
Hypothesis Ha0 : has_ty psi Gamma a0' (ty_dsubst1 d0 D).
Hypothesis Ha1 : has_ty psi Gamma a1' (ty_dsubst1 d1 D).

Lemma ends_typed psi' : incl psi psi' ->
  (entails psi' c0 -> has_ty psi' Gamma a0' A') /\
  (entails psi' c1 -> has_ty psi' Gamma a1' A').
Proof.
  intros Hi; split; intros Hc; eapply T_conv;
    [eapply has_ty_incl; [exact Ha0 | exact Hi] | now apply HD0
    | eapply has_ty_incl; [exact Ha1 | exact Hi] | now apply HD1].
Qed.

Lemma ends_split_typed psi' : incl psi psi' ->
  has_ty (cor c0 c1 :: psi') Gamma (tsplit c0 a0' c1 a1') A'.
Proof.
  intros Hi; apply T_split; [hyp | eapply wf_ty_incl; [exact HA | now apply incl_tl] | | |].
  - apply (ends_typed _ (incl_tl _ (incl_tl _ Hi))); hyp.
  - apply (ends_typed _ (incl_tl _ (incl_tl _ Hi))); hyp.
  - apply E_trans with abort; [| apply E_sym]; apply E_absurd;
      try (apply (entails_bot01 _ e); hyp).
    + apply (ends_typed (c1 :: c0 :: cor c0 c1 :: psi')); [| hyp].
      intros z Hz; do 3 right; auto.
    + apply (ends_typed (c1 :: c0 :: cor c0 c1 :: psi')); [| hyp].
      intros z Hz; do 3 right; auto.
Qed.

Lemma app_typed u psi' : has_ty psi' Gamma u (TPath D a0' a1') ->
  has_ty psi' Gamma (papp u e) A'.
Proof. intros Hu; rewrite <- HD; eapply T_papp; exact Hu. Qed.

(** A path in [D] applied to [e] is its endpoint where [e] is one. *)
Lemma app_ends u psi' : incl psi psi' -> has_ty psi' Gamma u (TPath D a0' a1') ->
  (entails psi' c0 -> tm_eq psi' Gamma (papp u e) a0' A') /\
  (entails psi' c1 -> tm_eq psi' Gamma (papp u e) a1' A').
Proof.
  intros Hi Hu; split; intros Hc.
  - apply E_trans with (papp u d0).
    + rewrite <- HD; eapply E_papp; [apply E_refl, Hu | exact Hc].
    + apply E_conv with (ty_dsubst1 d0 D); [eapply E_papp0, Hu | now apply HD0].
  - apply E_trans with (papp u d1).
    + rewrite <- HD; eapply E_papp; [apply E_refl, Hu | exact Hc].
    + apply E_conv with (ty_dsubst1 d1 D); [eapply E_papp1, Hu | now apply HD1].
Qed.

(** Where [e] is one, the system is the endpoint. *)
Lemma split_ends psi' : incl psi psi' ->
  (entails psi' c0 -> tm_eq (cor c0 c1 :: psi') Gamma (tsplit c0 a0' c1 a1') a0' A') /\
  (entails psi' c1 -> tm_eq (cor c0 c1 :: psi') Gamma (tsplit c0 a0' c1 a1') a1' A').
Proof.
  intros Hi; split; intros Hc.
  - apply E_split_l; [now apply ends_split_typed |].
    apply (entails_weaken psi'); [exact Hc | apply incl_tl, incl_refl].
  - apply E_split_r; [now apply ends_split_typed |].
    apply (entails_weaken psi'); [exact Hc | apply incl_tl, incl_refl].
Qed.

Let X := cor al (cor c0 c1).
Let S3 := tsplit al (papp t' e) (cor c0 c1) (tsplit c0 a0' c1 a1').

Lemma split3_typed : has_ty (X :: psi) Gamma S3 A'.
Proof.
  set (psi3 := cor c0 c1 :: al :: X :: psi).
  assert (Hi : incl psi psi3) by (intros z Hz; simpl; auto).
  assert (Ht3 : has_ty psi3 Gamma t' (TPath D a0' a1'))
    by (eapply has_ty_incl; [exact Ht | intros z [<- | Hz]; simpl; auto]).
  apply T_split; [hyp | eapply wf_ty_incl; [exact HA | apply incl_tl, incl_refl]
    | apply app_typed; eapply has_ty_incl; [exact Ht | intros z [<- | Hz]; simpl; auto]
    | apply ends_split_typed, incl_tl, incl_refl |].
  apply (tm_eq_or _ _ c0 c1); [hyp | eapply wf_ty_incl; [exact HA | exact Hi]
    | now apply app_typed | apply ends_split_typed; intros z Hz; simpl; auto | |].
  - apply E_trans with a0'.
    + apply (app_ends t' (c0 :: psi3)); [intros z Hz; right; auto | eapply has_ty_incl; [exact Ht3 | apply incl_tl, incl_refl] | hyp].
    + apply E_sym, E_split_l; [| hyp].
      eapply has_ty_incl; [apply (ends_split_typed (al :: X :: psi)); intros z Hz; simpl; auto
        | apply incl_tl, incl_refl].
  - apply E_trans with a1'.
    + apply (app_ends t' (c1 :: psi3)); [intros z Hz; right; auto | eapply has_ty_incl; [exact Ht3 | apply incl_tl, incl_refl] | hyp].
    + apply E_sym, E_split_r; [| hyp].
      eapply has_ty_incl; [apply (ends_split_typed (al :: X :: psi)); intros z Hz; simpl; auto
        | apply incl_tl, incl_refl].
Qed.

(** Where [e] is one, the system is the endpoint. *)
Lemma split3_ends :
  tm_eq (c0 :: X :: psi) Gamma S3 a0' A' /\ tm_eq (c1 :: X :: psi) Gamma S3 a1' A'.
Proof.
  split; (apply E_trans with (tsplit c0 a0' c1 a1');
    [apply E_split_r; [eapply has_ty_incl; [exact split3_typed | apply incl_tl, incl_refl]
       | first [apply E_or_l; hyp | apply E_or_r; hyp]] |]).
  - apply E_split_l; [| hyp].
    apply (has_ty_cof_cut _ (cor c0 c1)); [apply E_or_l; hyp |].
    apply ends_split_typed; intros z Hz; simpl; auto.
  - apply E_split_r; [| hyp].
    apply (has_ty_cof_cut _ (cor c0 c1)); [apply E_or_r; hyp |].
    apply ends_split_typed; intros z Hz; simpl; auto.
Qed.

(** The system equals [b'] applied to [e], when [b'] is a path in [D]
    equal to [t'] on [α]. *)
Lemma split3_eq b' :
  has_ty psi Gamma b' (TPath D a0' a1') ->
  tm_eq (al :: psi) Gamma t' b' (TPath D a0' a1') ->
  tm_eq (X :: psi) Gamma S3 (papp b' e) A'.
Proof.
  intros Hb Htb.
  assert (HbX : forall psi', incl psi psi' -> has_ty psi' Gamma b' (TPath D a0' a1'))
    by (intros psi' Hi; eapply has_ty_incl; [exact Hb | exact Hi]).
  apply (tm_eq_or _ _ al (cor c0 c1)); [hyp | eapply wf_ty_incl; [exact HA | apply incl_tl, incl_refl]
    | exact split3_typed | apply app_typed, HbX, incl_tl, incl_refl | |].
  - apply E_trans with (papp t' e).
    + apply E_split_l; [| hyp].
      eapply has_ty_incl; [exact split3_typed | apply incl_tl, incl_refl].
    + rewrite <- HD; eapply E_papp; [| apply entails_refl].
      eapply tm_eq_incl; [exact Htb | intros z [<- | Hz]; simpl; auto].
  - set (psi4 := cor c0 c1 :: X :: psi).
    apply E_trans with (tsplit c0 a0' c1 a1').
    + apply E_split_r; [| hyp].
      eapply has_ty_incl; [exact split3_typed | apply incl_tl, incl_refl].
    + apply (tm_eq_or _ _ c0 c1); [hyp | eapply wf_ty_incl; [exact HA | intros z Hz; simpl; auto]
        | apply ends_split_typed, incl_tl, incl_refl
        | apply app_typed, HbX; intros z Hz; simpl; auto | |].
      * apply E_trans with a0'.
        -- eapply tm_eq_incl; [apply (split_ends (c0 :: X :: psi)); [intros z Hz; simpl; auto | hyp] |].
           intros z Hz; simpl in *; intuition.
        -- apply E_sym, (app_ends b' (_ :: psi4)); [intros z Hz; simpl; auto | apply HbX; intros z Hz; simpl; auto | hyp].
      * apply E_trans with a1'.
        -- eapply tm_eq_incl; [apply (split_ends (c1 :: X :: psi)); [intros z Hz; simpl; auto | hyp] |].
           intros z Hz; simpl in *; intuition.
        -- apply E_sym, (app_ends b' (_ :: psi4)); [intros z Hz; simpl; auto | apply HbX; intros z Hz; simpl; auto | hyp].
Qed.

End Split.

End KanSystems.
