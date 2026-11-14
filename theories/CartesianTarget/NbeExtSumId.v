(** The extensionality of the clauses of C5's completeness model at
    sums and identity types (NbePer.v): [sum_at], [id_at] and what they
    read are preserved by pointwise equality [comp_eq], and the payload
    of an injection and the path of an element of an identity type are
    regular when the computation is. With them, [cresp] and [cext],
    what it means that a relation respects an equality between
    computations. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here. [cresp] and [cext] are C4's, from its
    NbePerExt.v (CartesianUniverses); the rest is new with C5's types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import ReadingLaws FuelOrder.
From Loquat.CartesianTarget Require Export NbeExtReadings.

(** A relation respects a relation [S] between computations when it
    holds of regular computations that [S] relates to related ones. *)
Definition cresp (S : comp -> comp -> Prop) (R : crel) : Prop := forall c c' d d',
  R c c' -> S c d -> S c' d' -> creg d -> creg d' -> R d d'.

Lemma cresp_releq S R R' : releq R R' -> cresp S R' -> cresp S R.
Proof. intros E H c c' d d' Hc Ec Ec' Cd Cd'; apply E; apply E in Hc; exact (H _ _ _ _ Hc Ec Ec' Cd Cd'). Qed.

(** A relation is extensional when it holds of regular computations
    pointwise equal to related ones. *)
Definition cext (R : crel) : Prop := cresp comp_eq R.

(** * Payloads and paths *)

Lemma comp_eq_out c d : comp_eq c d -> comp_eq (cout c) (cout d).
Proof.
  intros E m sigma; split; apply (ord_out rle_order); intros s;
    [apply (proj1 (E m s)) | apply (proj2 (E m s))].
Qed.

Lemma comp_eq_idpath c d : comp_eq c d -> comp_eq (cidpath c) (cidpath d).
Proof.
  intros E m sigma; split; apply (ord_idpath rle_order); intros s;
    [apply (proj1 (E m s)) | apply (proj2 (E m s))].
Qed.

Lemma creg_out c : creg c -> creg (cout c).
Proof.
  intros (M & H); split; [intros m m' Hm sigma; apply (ord_out rle_order), M, Hm |].
  intros m; apply vrel_out, H.
Qed.

Lemma creg_idpath c : creg c -> creg (cidpath c).
Proof.
  intros (M & H); split; [intros m m' Hm sigma; apply (ord_idpath rle_order), M, Hm |].
  intros m; apply vrel_idpath, H.
Qed.

(** * Heads *)

Lemma cinl_ext c d : comp_eq c d -> cinl c -> cinl d.
Proof.
  intros E (m & H); exists m; pose proof (E m dvar) as Q.
  destruct (c m dvar); cbn [is_rinl] in H; try discriminate.
  destruct (req_inl_inv _ _ Q) as (x & -> & _); reflexivity.
Qed.

Lemma cinr_ext c d : comp_eq c d -> cinr c -> cinr d.
Proof.
  intros E (m & H); exists m; pose proof (E m dvar) as Q.
  destruct (c m dvar); cbn [is_rinr] in H; try discriminate.
  destruct (req_inr_inv _ _ Q) as (x & -> & _); reflexivity.
Qed.

Lemma cidp_ext c d cf : comp_eq c d -> cidp c cf -> cidp d cf.
Proof.
  intros E (m & p & H); pose proof (E m dvar) as Q; rewrite H in Q.
  destruct (req_idpair_inv _ _ _ Q) as (p' & Hp & _); exists m, p'; exact Hp.
Qed.

Lemma cneut_ext c d e : comp_eq c d -> cneut c e -> cneut d e.
Proof.
  intros E (m & A & rho & delta & H); pose proof (E m dvar) as Q; rewrite H in Q.
  destruct (req_ne_inv _ _ _ _ _ Q) as (rho' & delta' & Hd & _); exists m, A, rho', delta'; exact Hd.
Qed.

Lemma cneut_sum_ext c d e : comp_eq c d -> cneut_sum c e -> cneut_sum d e.
Proof.
  intros E (m & A & B & rho & delta & H); pose proof (E m dvar) as Q; rewrite H in Q.
  destruct (req_ne_inv _ _ _ _ _ Q) as (rho' & delta' & Hd & _); exists m, A, B, rho', delta'; exact Hd.
Qed.

Lemma cneut_id_ext c d e : comp_eq c d -> cneut_id c e -> cneut_id d e.
Proof.
  intros E (m & A & a0 & a1 & rho & delta & H); pose proof (E m dvar) as Q; rewrite H in Q.
  destruct (req_ne_inv _ _ _ _ _ Q) as (rho' & delta' & Hd & _); exists m, A, a0, a1, rho', delta'; exact Hd.
Qed.

Lemma cstab_ext c d : comp_eq c d -> cstab c -> cstab d.
Proof.
  intros E H s; pose proof (comp_eq_sym _ _ E) as F; destruct (H s) as (L & R & I); split; [| split].
  - intros X; apply (cinl_ext (comp_shift s c)); [apply comp_eq_shift, E | exact (L (cinl_ext _ _ F X))].
  - intros X; apply (cinr_ext (comp_shift s c)); [apply comp_eq_shift, E | exact (R (cinr_ext _ _ F X))].
  - intros cf X; destruct (I cf (cidp_ext _ _ _ F X)) as (cf' & Hc & Hs).
    exists cf'; split; [exact (cidp_ext _ _ _ (comp_eq_shift _ _ _ E) Hc) | exact Hs].
Qed.

(** * The clauses *)

Lemma sum_at_ext RA RB c c' d d' :
  cext RA -> cext RB -> sum_at RA RB c c' -> comp_eq c d -> comp_eq c' d' ->
  creg d -> creg d' -> sum_at RA RB d d'.
Proof.
  intros XA XB (Sc & Sc' & H) E E' Rd Rd'.
  split; [exact (cstab_ext _ _ E Sc) | split; [exact (cstab_ext _ _ E' Sc') |]].
  destruct H as [(L & L' & Ha) | [(L & L' & Ha) | (e & N & N')]].
  - left; split; [exact (cinl_ext _ _ E L) | split; [exact (cinl_ext _ _ E' L') |]].
    apply (XA _ _ _ _ Ha); [apply comp_eq_out, E | apply comp_eq_out, E' | apply creg_out, Rd | apply creg_out, Rd'].
  - right; left; split; [exact (cinr_ext _ _ E L) | split; [exact (cinr_ext _ _ E' L') |]].
    apply (XB _ _ _ _ Ha); [apply comp_eq_out, E | apply comp_eq_out, E' | apply creg_out, Rd | apply creg_out, Rd'].
  - right; right; exists e; split; [exact (cneut_sum_ext _ _ _ E N) | exact (cneut_sum_ext _ _ _ E' N')].
Qed.

Lemma id_at_ext RP c c' d d' :
  cext RP -> id_at RP c c' -> comp_eq c d -> comp_eq c' d' ->
  creg d -> creg d' -> id_at RP d d'.
Proof.
  intros XP (Sc & Sc' & H) E E' Rd Rd'.
  split; [exact (cstab_ext _ _ E Sc) | split; [exact (cstab_ext _ _ E' Sc') |]].
  destruct H as [(cf & cf' & L & L' & Hs & Ha) | (e & N & N')].
  - left; exists cf, cf'; split; [exact (cidp_ext _ _ _ E L) | split; [exact (cidp_ext _ _ _ E' L') | split; [exact Hs |]]].
    apply (XP _ _ _ _ Ha); [apply comp_eq_idpath, E | apply comp_eq_idpath, E' | apply creg_idpath, Rd | apply creg_idpath, Rd'].
  - right; exists e; split; [exact (cneut_id_ext _ _ _ E N) | exact (cneut_id_ext _ _ _ E' N')].
Qed.
