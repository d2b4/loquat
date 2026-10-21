(** Completeness of C1b's type checker: it accepts every well-formed
    type, infers a type for every typed term, and checks a typed term
    against each well-formed type it has.

    Source: Written here, for the rules of [Typing.v], which follow
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version,
    §§2.4–2.13. Each case inverts the typing derivation (Inversion.v);
    two path types are equal through Injectivity.v unless the
    cofibrations are inconsistent, where [has_ty_absurd] retypes. An
    inferred type is equal to the given one, or the cofibrations are
    inconsistent: then the type [bool] that [abort] infers stands for
    any.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.CheckerSound, CartesianPaths.Normalization,
    CartesianInterval.Decision, CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Decision Stability.
From Loquat.CartesianPaths Require Export CheckerSound.
From Loquat.CartesianPaths Require Import Normalization.
Import ListNotations.

(** * Equal or judgmentally equal *)

Lemma rc_trans phi Gamma X Y B :
  ty_eq phi Gamma X Y -> ty_eq_rc phi Gamma Y B -> ty_eq_rc phi Gamma X B.
Proof. intros H [<- | H']; right; [exact H | exact (TE_trans _ _ _ _ _ H H')]. Qed.

Lemma has_ty_rc phi Gamma t X B :
  has_ty phi Gamma t X -> ty_eq_rc phi Gamma X B -> has_ty phi Gamma t B.
Proof. intros Ht [<- | H]; [exact Ht | exact (T_conv _ _ _ _ _ Ht H)]. Qed.

Lemma rc_cof_le phi psi Gamma X B :
  ty_eq_rc phi Gamma X B -> cof_le psi phi -> ty_eq_rc psi Gamma X B.
Proof. intros [<- | H] Hle; [now left | right; exact (ty_eq_cof_le _ _ _ _ _ H Hle)]. Qed.

Lemma rc_to_eq phi Gamma T X :
  wf_ty phi Gamma T -> wf_ty phi Gamma X ->
  entails phi cbot \/ ty_eq_rc phi Gamma T X -> ty_eq phi Gamma T X.
Proof.
  intros HT HX [Hbot | [<- | H]];
    [exact (TE_absurd _ _ _ _ Hbot HT HX) | exact (TE_refl _ _ _ HT) | exact H].
Qed.

Lemma rc_path phi Gamma A a0 a1 C c0 c1 :
  wf_ty phi Gamma (TPath C c0 c1) -> ty_eq_rc phi Gamma (TPath A a0 a1) (TPath C c0 c1) ->
  entails phi cbot \/ path_eq phi Gamma A a0 a1 C c0 c1.
Proof.
  intros HC [E | H]; [injection E as -> -> ->; right; exact (path_eq_refl _ _ _ _ _ HC) |].
  destruct (ty_eq_inv _ _ _ _ H) as [Hbot | Hh]; [now left | now right].
Qed.

(** * Inconsistent cofibrations *)

Lemma entails_unshift phi : entails (cshift_ctx phi) cbot -> entails phi cbot.
Proof.
  intros H; pose proof (entails_subst _ _ H (dscons d0 dvar)) as H'.
  rewrite cshift_ctx_dsubst1 in H'; exact H'.
Qed.

Lemma tm_eq_absurd phi Gamma t u A :
  entails phi cbot -> has_ty phi Gamma t A -> has_ty phi Gamma u A -> tm_eq phi Gamma t u A.
Proof.
  intros Hbot Ht Hu; apply (E_trans _ _ _ abort); [now apply E_absurd |].
  apply E_sym; now apply E_absurd.
Qed.

Lemma tm_eq_rc phi Gamma t u X B :
  tm_eq phi Gamma t u X -> ty_eq_rc phi Gamma X B -> tm_eq phi Gamma t u B.
Proof. intros Ht [<- | H]; [exact Ht | exact (E_conv _ _ _ _ _ _ Ht H)]. Qed.

Lemma cof_le_tl2 phi a b : cof_le (b :: a :: phi) phi.
Proof. apply cof_le_incl, incl_tl, incl_tl, incl_refl. Qed.

(** * Completeness *)

Definition tc_complete t : Prop :=
  (forall phi Gamma B, has_ty phi Gamma t B ->
     exists T, tc phi Gamma t None = Some T /\ (entails phi cbot \/ ty_eq_rc phi Gamma T B)) /\
  (forall phi Gamma A, has_ty phi Gamma t A -> wf_ty phi Gamma A ->
     tc phi Gamma t (Some A) = Some A).

Lemma finish_complete phi Gamma X B :
  wf_ty phi Gamma X -> wf_ty phi Gamma B -> entails phi cbot \/ ty_eq_rc phi Gamma X B ->
  finish phi Gamma X (Some B) = Some B.
Proof.
  intros HX HB H; simpl.
  now rewrite (proj2 (conv_ty_spec _ _ _ _ HX HB) (rc_to_eq _ _ _ _ HX HB H)).
Qed.

(** A term whose type is inferred by its own rule. *)
Lemma tc_complete_of t :
  (forall phi Gamma B, has_ty phi Gamma t B -> exists X, wf_ty phi Gamma X /\
     (entails phi cbot \/ ty_eq_rc phi Gamma X B) /\
     forall mode, tc phi Gamma t mode = finish phi Gamma X mode) ->
  tc_complete t.
Proof.
  intros H; split.
  - intros phi Gamma B Ht; destruct (H _ _ _ Ht) as (X & _ & HXB & Htc).
    exists X; now rewrite Htc.
  - intros phi Gamma A Ht HA; destruct (H _ _ _ Ht) as (X & HX & HXA & Htc).
    rewrite Htc; exact (finish_complete _ _ _ _ HX HA HXA).
Qed.

Theorem checker_complete :
  (forall A phi Gamma, wf_ty phi Gamma A -> check_ty phi Gamma A = true) /\
  (forall t, tc_complete t).
Proof.
  pose proof (proj2 checker_sound) as S.
  apply ty_tm_mut.
  - intros; reflexivity.
  - intros A IHA a0 IH0 a1 IH1 phi Gamma (HA & H0 & H1)%wf_path_inv; cbn [check_ty].
    rewrite (IHA _ _ HA), (proj2 IH0 _ _ _ H0 (wf_ty_dsubst1 _ _ _ _ HA)),
      (proj2 IH1 _ _ _ H1 (wf_ty_dsubst1 _ _ _ _ HA)); reflexivity.
  - intros n; apply tc_complete_of; intros phi Gamma B Ht.
    destruct (has_ty_inv _ _ _ _ Ht) as (X & [HG Hn] & HXB).
    exists X; split; [exact (in_ctx_wf _ _ _ _ HG Hn) | split; [now right |]].
    intros mode; cbn [tc]; now rewrite (proj2 (lookup_in_ctx _ _ _) Hn).
  - apply tc_complete_of; intros phi Gamma B Ht.
    destruct (has_ty_inv _ _ _ _ Ht) as (X & [HG ->] & HXB).
    exists TBool; split; [apply W_bool, HG | split; [now right | reflexivity]].
  - apply tc_complete_of; intros phi Gamma B Ht.
    destruct (has_ty_inv _ _ _ _ Ht) as (X & [HG ->] & HXB).
    exists TBool; split; [apply W_bool, HG | split; [now right | reflexivity]].
  - intros C IHC u IHu v1 IH1 v2 IH2; apply tc_complete_of; intros phi Gamma B Ht.
    destruct (has_ty_inv _ _ _ _ Ht) as (X & (HC & Hu & H1 & H2 & ->) & HXB).
    pose proof (has_ty_wf_ctx _ _ _ _ Hu) as HG.
    exists (ty_subst1 u C); split; [exact (wf_ty_subst1 _ _ _ _ HC Hu) | split; [now right |]].
    intros mode; cbn [tc].
    rewrite (IHC _ _ HC), (proj2 IHu _ _ _ Hu (W_bool _ _ HG)),
      (proj2 IH1 _ _ _ H1 (wf_ty_subst1 _ _ _ _ HC (T_true _ _ HG))),
      (proj2 IH2 _ _ _ H2 (wf_ty_subst1 _ _ _ _ HC (T_false _ _ HG))); reflexivity.
  - intros t IHt; split.
    + intros phi Gamma B Ht.
      destruct (has_ty_inv _ _ _ _ Ht) as (X & (A & a0 & a1 & -> & HtA & H0 & H1) & HXB).
      pose proof (has_ty_wf_ctx _ _ _ _ HtA) as HG'.
      destruct (proj1 IHt _ _ _ HtA) as (T' & E & HT').
      destruct (S t _ _ None _ HG' I E) as (Ht' & HwT' & _).
      exists (TPath T' (tm_dsubst1 d0 t) (tm_dsubst1 d1 t)); split; [cbn [tc]; now rewrite E |].
      destruct HT' as [Hbot | HT'A]; [left; exact (entails_unshift _ Hbot) |].
      assert (HTA : ty_eq (cshift_ctx phi) (dshift_ctx Gamma) T' A)
        by (destruct HT'A as [<- | H]; [exact (TE_refl _ _ _ HwT') | exact H]).
      right; apply (rc_trans _ _ _ (TPath A a0 a1)); [| exact HXB].
      apply TE_path; [exact HTA | |].
      * apply (E_conv _ _ _ _ (ty_dsubst1 d0 A)); [exact H0 |].
        apply TE_sym, ty_eq_dsubst1, HTA.
      * apply (E_conv _ _ _ _ (ty_dsubst1 d1 A)); [exact H1 |].
        apply TE_sym, ty_eq_dsubst1, HTA.
    + intros phi Gamma A0 Ht HA0.
      destruct (has_ty_inv _ _ _ _ Ht) as (X & (A & a0 & a1 & -> & HtA & H0 & H1) & HXB).
      pose proof (has_ty_wf_ctx _ _ _ _ HtA) as HG'.
      destruct A0 as [| C c0 c1].
      * assert (Hbot : entails phi cbot).
        { destruct HXB as [E | E]; [discriminate |].
          destruct (ty_eq_inv _ _ _ _ E) as [H | H]; [exact H | destruct H]. }
        pose proof (has_ty_absurd _ _ _ _ _ (entails_cshift_bot _ Hbot) HtA (W_bool _ _ HG'))
          as HtB.
        cbn [tc]; rewrite (decide_complete _ _ Hbot), (proj2 IHt _ _ _ HtB (W_bool _ _ HG')).
        reflexivity.
      * pose proof HA0 as (HC & Hc0 & Hc1)%wf_path_inv.
        assert (HtC : has_ty (cshift_ctx phi) (dshift_ctx Gamma) t C /\
          tm_eq phi Gamma (tm_dsubst1 d0 t) c0 (ty_dsubst1 d0 C) /\
          tm_eq phi Gamma (tm_dsubst1 d1 t) c1 (ty_dsubst1 d1 C)).
        { destruct (rc_path _ _ _ _ _ _ _ _ HA0 HXB) as [Hbot | (HAC & Ha0 & Ha1)].
          - pose proof (has_ty_absurd _ _ _ _ _ (entails_cshift_bot _ Hbot) HtA HC) as HtC.
            split; [exact HtC | split; apply tm_eq_absurd; auto using has_ty_dsubst1].
          - split; [exact (T_conv _ _ _ _ _ HtA HAC) | split].
            + apply (E_conv _ _ _ _ (ty_dsubst1 d0 A)); [exact (E_trans _ _ _ _ _ _ H0 Ha0) |].
              exact (ty_eq_dsubst1 _ _ _ _ _ HAC).
            + apply (E_conv _ _ _ _ (ty_dsubst1 d1 A)); [exact (E_trans _ _ _ _ _ _ H1 Ha1) |].
              exact (ty_eq_dsubst1 _ _ _ _ _ HAC). }
        destruct HtC as (HtC & Hc0' & Hc1').
        cbn [tc]; rewrite (proj2 IHt _ _ _ HtC HC).
        rewrite (proj2 (conv_tm_spec _ _ _ _ _ (wf_ty_dsubst1 _ _ _ _ HC)
          (has_ty_dsubst1 _ _ _ _ _ HtC) Hc0) Hc0').
        rewrite (proj2 (conv_tm_spec _ _ _ _ _ (wf_ty_dsubst1 _ _ _ _ HC)
          (has_ty_dsubst1 _ _ _ _ _ HtC) Hc1) Hc1').
        reflexivity.
  - intros t IHt r; apply tc_complete_of; intros phi Gamma B Ht.
    destruct (has_ty_inv _ _ _ _ Ht) as (X & (A & a0 & a1 & HtP & ->) & HXB).
    pose proof (has_ty_wf_ctx _ _ _ _ HtP) as HG.
    destruct (proj1 IHt _ _ _ HtP) as (T & E & HT).
    destruct (S t _ _ None _ HG I E) as (_ & HwT & _).
    destruct T as [| A' x0 x1].
    + assert (Hbot : entails phi cbot).
      { destruct HT as [H | [E' | E']]; [exact H | discriminate |].
        destruct (ty_eq_inv _ _ _ _ E') as [H | H]; [exact H | destruct H]. }
      exists TBool; split; [apply W_bool, HG | split; [now left |]].
      intros mode; cbn [tc]; rewrite E, (decide_complete _ _ Hbot); reflexivity.
    + exists (ty_dsubst1 r A'); split;
        [apply wf_ty_dsubst1; exact (proj1 (wf_path_inv _ _ _ _ _ HwT)) | split].
      * destruct HT as [Hbot | [E' | E']]; [now left | injection E' as -> -> ->; now right |].
        destruct (ty_eq_inv _ _ _ _ E') as [Hbot | (HAA & _ & _)]; [now left |].
        right; exact (rc_trans _ _ _ _ _ (ty_eq_dsubst1 _ _ _ _ _ HAA) HXB).
      * intros mode; cbn [tc]; now rewrite E.
  - intros A IHA r r' a t IHt b IHb; apply tc_complete_of; intros phi Gamma B Ht.
    destruct (has_ty_inv _ _ _ _ Ht) as (X & ((HA & HtA & Hb & Htb) & ->) & HXB).
    exists (ty_dsubst1 r' A); split; [exact (wf_ty_dsubst1 _ _ _ _ HA) | split; [now right |]].
    intros mode; cbn [tc].
    rewrite (IHA _ _ HA), (proj2 IHt _ _ _ HtA (wf_ty_cof_cons _ _ _ _ HA)),
      (proj2 IHb _ _ _ Hb (wf_ty_dsubst1 _ _ _ _ HA)).
    rewrite (proj2 (conv_tm_spec _ _ _ _ _ (wf_ty_cof_cons _ _ _ _ (wf_ty_dsubst1 _ _ _ r HA))
      (has_ty_dsubst1 (a :: phi) _ _ _ r HtA) (has_ty_cof_weaken _ _ _ _ _ Hb)) Htb).
    reflexivity.
  - split.
    + intros phi Gamma B Ht; destruct (has_ty_inv _ _ _ _ Ht) as (X & [Hbot _] & _).
      exists TBool; split; [cbn [tc]; now rewrite (decide_complete _ _ Hbot) | now left].
    + intros phi Gamma A Ht HA; destruct (has_ty_inv _ _ _ _ Ht) as (X & [Hbot _] & _).
      cbn [tc]; now rewrite (decide_complete _ _ Hbot).
  - intros a t IHt b u IHu; split.
    + intros phi Gamma B Ht.
      destruct (has_ty_inv _ _ _ _ Ht) as (X & (Hab & HX & HtX & HuX & Htu) & HXB).
      pose proof (has_ty_wf_ctx _ _ _ _ HtX) as HGa; pose proof (has_ty_wf_ctx _ _ _ _ HuX) as HGb.
      destruct (proj1 IHt _ _ _ HtX) as (T1 & E1 & H1).
      destruct (proj1 IHu _ _ _ HuX) as (T2 & E2 & H2).
      destruct (S t _ _ None _ HGa I E1) as (Ht1 & HT1 & _).
      destruct (S u _ _ None _ HGb I E2) as (Hu2 & HT2 & _).
      pose proof (rc_to_eq _ _ _ _ HT1 (wf_ty_cof_cons _ _ _ _ HX) H1) as HT1X.
      pose proof (rc_to_eq _ _ _ _ HT2 (wf_ty_cof_cons _ _ _ _ HX) H2) as HT2X.
      pose proof (split_check_complete _ _ _ _ _ _ _ Hab HX HT1 HT2 HT1X HT2X) as Hs.
      destruct (ty_split_correct _ _ _ _ _ _ _ Hab HX HT1 HT2 HT1X HT2X) as [HT HTX].
      assert (HXT : ty_eq (b :: a :: phi) Gamma X (ty_split phi a T1 b T2))
        by exact (ty_eq_cof_le _ _ _ _ _ (TE_sym _ _ _ _ HTX) (cof_le_tl2 _ _ _)).
      assert (Hc : conv_tm (b :: a :: phi) Gamma (ty_split phi a T1 b T2) t u = true).
      { apply conv_tm_spec; [now apply wf_ty_cof_cons, wf_ty_cof_cons | | |
          exact (E_conv _ _ _ _ _ _ Htu HXT)].
        - exact (T_conv _ _ _ _ _ (has_ty_cof_weaken _ _ _ _ _ HtX) HXT).
        - exact (T_conv _ _ _ _ _ (has_ty_cof_mid _ _ _ _ _ _ HuX) HXT). }
      exists (ty_split phi a T1 b T2); split; [| right; exact (rc_trans _ _ _ _ _ HTX HXB)].
      cbn [tc]; rewrite (decide_complete _ _ Hab), E1, E2, Hs, Hc; reflexivity.
    + intros phi Gamma A Ht HA.
      destruct (has_ty_inv _ _ _ _ Ht) as (X & (Hab & HX & HtX & HuX & Htu) & HXA).
      pose proof (has_ty_rc _ _ _ _ _ HtX (rc_cof_le _ _ _ _ _ HXA (cof_le_tl _ _))) as HtA.
      pose proof (has_ty_rc _ _ _ _ _ HuX (rc_cof_le _ _ _ _ _ HXA (cof_le_tl _ _))) as HuA.
      cbn [tc]; rewrite (decide_complete _ _ Hab).
      rewrite (proj2 IHt _ _ _ HtA (wf_ty_cof_cons _ _ _ _ HA)),
        (proj2 IHu _ _ _ HuA (wf_ty_cof_cons _ _ _ _ HA)).
      rewrite (proj2 (conv_tm_spec _ _ _ _ _ (wf_ty_cof_cons _ _ _ _ (wf_ty_cof_cons _ _ _ _ HA))
        (has_ty_cof_weaken _ _ _ _ _ HtA) (has_ty_cof_mid _ _ _ _ _ _ HuA))
        (tm_eq_rc _ _ _ _ _ _ Htu (rc_cof_le _ _ _ _ _ HXA (cof_le_tl2 _ _ _)))).
      reflexivity.
Qed.
