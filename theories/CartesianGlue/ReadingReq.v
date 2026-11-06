(** The order of FuelOrder.v on C2's readings is a preorder and its
    symmetric part [req] an equivalence; renaming of readings is
    extensional, has an identity and composes, up to [req].

    Source: Written here, following C1c's ReadingLaws.v
    (CartesianPiSigma), with the readings of Glue types, and C1b's
    ReadingLaws.v (CartesianPaths), whose pointwise equality of readings [req]
    restates: readings hold Coq functions and no function
    extensionality is assumed, so readings are compared as a setoid.
    Here [req] is the order in both directions, so that it equates
    [RBot] only with itself.

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.Fuel, CartesianGlue.ContextLaws.

    License: MIT. *)

From Loquat.CartesianGlue Require Export Fuel.
From Loquat.CartesianGlue Require Import ContextLaws.

(** * The order is a preorder *)

Lemma rle_trans a b c : rle a b -> rle b c -> rle a c.
Proof.
  revert b c; induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH |];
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
  induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH |]; simpl.
  - rewrite tm_ren_comp; apply req_refl.
  - rewrite tm_ren_comp; split; simpl; repeat split; auto;
      intros k sigma; apply IH.
  - split; simpl; repeat split; auto; intros k sigma; apply IH.
  - destruct IH1, IH2; split; simpl; auto.
  - split; simpl; intros r; apply IH.
  - destruct IH; split; simpl; auto.
  - apply req_refl.
Qed.

Lemma rd_ren_ext xi zeta a : (forall n, xi n = zeta n) -> req (rd_ren xi a) (rd_ren zeta a).
Proof.
  intros H.
  induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH |]; simpl.
  - rewrite (tm_ren_ext t xi zeta H); apply req_refl.
  - rewrite (tm_ren_ext e xi zeta H); split; simpl; repeat split; auto;
      intros k sigma; apply IH.
  - split; simpl; repeat split; auto; intros k sigma; apply IH.
  - destruct IH1, IH2; split; simpl; auto.
  - split; simpl; intros r; apply IH.
  - destruct IH; split; simpl; auto.
  - apply req_refl.
Qed.

Lemma rd_ren_id a : req (rd_ren (fun n => n) a) a.
Proof.
  induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH |]; simpl.
  - rewrite tm_ren_id; apply req_refl.
  - rewrite tm_ren_id; split; simpl; repeat split; auto; intros k sigma; apply IH.
  - split; simpl; repeat split; auto; intros k sigma; apply IH.
  - destruct IH1, IH2; split; simpl; auto.
  - split; simpl; intros r; apply IH.
  - destruct IH; split; simpl; auto.
  - apply req_refl.
Qed.

