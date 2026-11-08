(** The order of FuelOrder.v on C5's readings is a preorder and its
    symmetric part [req] an equivalence; renaming of readings is
    extensional, has an identity and composes, up to [req].

    Source: Written here, following C4's ReadingReq.v
    (CartesianUniverses), with the readings [RInl], [RInr] and
    [RIdPair].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Export FuelLaws.
From Loquat.CartesianTarget Require Import ContextLaws.

(** * The order is a preorder *)

Lemma rle_trans a b c : rle a b -> rle b c -> rle a c.
Proof.
  revert b c; induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' ca t IHt u IHu
                   | A rho IH delta | a IH | a IH | ca2 a IH |];
    intros b c Hab Hbc; simpl in *.
  - subst; exact Hbc.
  - destruct b; try contradiction; destruct c; try contradiction.
    destruct Hab as (-> & Hd1 & -> & H1), Hbc as (-> & Hd2 & -> & H2).
    repeat split; [intros i; now rewrite Hd1 | intros k sigma; eapply IH; eauto].
  - destruct b; try contradiction; destruct c; try contradiction.
    destruct Hab as (-> & Hd1 & H1), Hbc as (-> & Hd2 & H2).
    repeat split; [intros i; now rewrite Hd1 | intros k sigma; eapply IH; eauto].
  - destruct b; try contradiction; destruct c; try contradiction.
    destruct Hab, Hbc; split; eauto.
  - destruct b; try contradiction; destruct c; try contradiction; eauto.
  - destruct b; try contradiction; destruct c; try contradiction; eauto.
  - destruct b; try contradiction; destruct c; try contradiction.
    destruct Hab as (-> & -> & -> & Ht1 & Hu1), Hbc as (-> & -> & -> & Ht2 & Hu2).
    repeat split; intros sigma; [eapply IHt | eapply IHu]; eauto.
  - destruct b; try contradiction; destruct c; try contradiction.
    destruct Hab as (-> & Hd1 & H1), Hbc as (-> & Hd2 & H2).
    repeat split; [intros i; now rewrite Hd1 | intros k sigma; eapply IH; eauto].
  - destruct b; try contradiction; destruct c; try contradiction; eauto.
  - destruct b; try contradiction; destruct c; try contradiction; eauto.
  - destruct b; try contradiction; destruct c; try contradiction.
    destruct Hab as (-> & H1), Hbc as (-> & H2); split; eauto.
  - exact I.
Qed.

(** Readings equal but for the pointwise equality of their stages and
    functions. *)
Definition req (a b : rd) : Prop := rle a b /\ rle b a.

Lemma req_refl a : req a a.
Proof. split; apply rle_refl. Qed.

Lemma req_sym a b : req a b -> req b a.
Proof. intros []; split; assumption. Qed.

Lemma req_trans a b c : req a b -> req b c -> req a c.
Proof. intros [] []; split; eapply rle_trans; eauto. Qed.

(** * Renaming *)

Lemma rd_ren_comp xi zeta a :
  req (rd_ren xi (rd_ren zeta a)) (rd_ren (fun n => xi (zeta n)) a).
Proof.
  induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' ca t IHt u IHu
                   | A rho IH delta | a IH | a IH | ca2 a IH |]; simpl.
  - rewrite tm_ren_comp; apply req_refl.
  - rewrite tm_ren_comp; split; simpl; repeat split; auto;
      intros k sigma; apply IH.
  - split; simpl; repeat split; auto; intros k sigma; apply IH.
  - destruct IH1, IH2; split; simpl; auto.
  - split; simpl; intros r; apply IH.
  - destruct IH; split; simpl; auto.
  - split; simpl; repeat split; intros sigma; first [apply IHt | apply IHu].
  - split; simpl; repeat split; auto; intros k sigma; apply IH.
  - destruct IH; split; simpl; auto.
  - destruct IH; split; simpl; auto.
  - destruct IH; split; simpl; repeat split; auto.
  - apply req_refl.
Qed.

Lemma rd_ren_ext xi zeta a : (forall n, xi n = zeta n) -> req (rd_ren xi a) (rd_ren zeta a).
Proof.
  intros H.
  induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' ca t IHt u IHu
                   | A rho IH delta | a IH | a IH | ca2 a IH |]; simpl.
  - rewrite (tm_ren_ext t xi zeta H); apply req_refl.
  - rewrite (tm_ren_ext e xi zeta H); split; simpl; repeat split; auto;
      intros k sigma; apply IH.
  - split; simpl; repeat split; auto; intros k sigma; apply IH.
  - destruct IH1, IH2; split; simpl; auto.
  - split; simpl; intros r; apply IH.
  - destruct IH; split; simpl; auto.
  - split; simpl; repeat split; intros sigma; first [apply IHt | apply IHu].
  - split; simpl; repeat split; auto; intros k sigma; apply IH.
  - destruct IH; split; simpl; auto.
  - destruct IH; split; simpl; auto.
  - destruct IH; split; simpl; repeat split; auto.
  - apply req_refl.
Qed.

Lemma rd_ren_id a : req (rd_ren (fun n => n) a) a.
Proof.
  induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' ca t IHt u IHu
                   | A rho IH delta | a IH | a IH | ca2 a IH |]; simpl.
  - rewrite tm_ren_id; apply req_refl.
  - rewrite tm_ren_id; split; simpl; repeat split; auto; intros k sigma; apply IH.
  - split; simpl; repeat split; auto; intros k sigma; apply IH.
  - destruct IH1, IH2; split; simpl; auto.
  - split; simpl; intros r; apply IH.
  - destruct IH; split; simpl; auto.
  - split; simpl; repeat split; intros sigma; first [apply IHt | apply IHu].
  - split; simpl; repeat split; auto; intros k sigma; apply IH.
  - destruct IH; split; simpl; auto.
  - destruct IH; split; simpl; auto.
  - destruct IH; split; simpl; repeat split; auto.
  - apply req_refl.
Qed.

