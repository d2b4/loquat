(** The environments of the readings of C4's computations: those of the
    neutral readings ([cne_env] of NbePer.v) and of the codes
    ([ccode_env]) of a computation are regular ([cereg] of
    NbeKanClause.v) when the computation is, and respect [comp_eq]; and
    the laws they rest on, that the environment of a reading is monotone
    and respects pointwise equality in the reading. Moved from
    NbeRegular.v, as part (n3d5a) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's NbeRegular.v (CartesianCircle).
    Departure: the environment of a code read, which C3 does not have,
    has the laws of that of a neutral reading.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Arith.
From Loquat.CartesianUniverses Require Import NbeRegular.

(** * The environments of neutral readings and of codes *)

Lemma rd_env_rle a b k x : rle a b -> rle (rd_env a k x) (rd_env b k x).
Proof.
  intros H; destruct a, b; simpl in *; try contradiction; try discriminate; try exact I.
  destruct H as (_ & _ & _ & H); apply H.
Qed.

Lemma rd_env_req a b k x : req a b -> req (rd_env a k x) (rd_env b k x).
Proof. intros (H1 & H2); split; apply rd_env_rle; assumption. Qed.

Lemma rd_env_rrel a b k x x' : rrel a b -> seq x x' -> rrel (rd_env a k x) (rd_env b k x').
Proof.
  intros H Hs; destruct a, b; simpl in *; try contradiction; try discriminate; try reflexivity.
  destruct H as (_ & _ & _ & H); apply H, Hs.
Qed.

Lemma rd_cenv_rle a b k x : rle a b -> rle (rd_cenv a k x) (rd_cenv b k x).
Proof.
  intros H; destruct a, b; simpl in *; try contradiction; try discriminate; try exact I.
  destruct H as (_ & _ & H); apply H.
Qed.

Lemma rd_cenv_req a b k x : req a b -> req (rd_cenv a k x) (rd_cenv b k x).
Proof. intros (H1 & H2); split; apply rd_cenv_rle; assumption. Qed.

Lemma rd_cenv_rrel a b k x x' : rrel a b -> seq x x' -> rrel (rd_cenv a k x) (rd_cenv b k x').
Proof.
  intros H Hs; destruct a, b; simpl in *; try contradiction; try discriminate; try reflexivity.
  destruct H as (_ & _ & H); apply H, Hs.
Qed.

(** A neutral reading is below only a neutral reading of the same type
    and term, at a pointwise equal stage. *)
Lemma rle_ne_inv A rho delta e b : rle (RNe A rho delta e) b ->
  exists rho' delta', b = RNe A rho' delta' e /\ seq delta delta'.
Proof.
  destruct b as [| A' rho' delta' e' | | | | | | |]; simpl; try contradiction.
  intros (-> & Hd & -> & _). exists rho', delta'; split; [reflexivity | exact Hd].
Qed.

(** A code is below only a code of the same decoding, at a pointwise
    equal stage. *)
Lemma rle_code_inv A rho delta b : rle (RCode A rho delta) b ->
  exists rho' delta', b = RCode A rho' delta' /\ seq delta delta'.
Proof.
  destruct b as [| | | | | | | A' rho' delta' |]; simpl; try contradiction.
  intros (-> & Hd & _). exists rho', delta'; split; [reflexivity | exact Hd].
Qed.

Lemma cereg_cne c sigma : creg c -> cereg (cne_env c sigma).
Proof.
  intros (Hm & Hr) k; split.
  - intros m m' Hl s; apply rd_env_rle, Hm, Hl.
  - intros m s s' Hs; apply rd_env_rrel; [apply Hr, seq_refl | exact Hs].
Qed.

Lemma ceenv_cne c d sigma : comp_eq c d -> ceenv (cne_env c sigma) (cne_env d sigma).
Proof. intros H k m s; apply rd_env_req, H. Qed.

Lemma ceenv_cne_ren xi c sigma :
  ceenv (cne_env (cren xi c) sigma) (cenv_ren xi (cne_env c sigma)).
Proof. intros k m s; cbv [cne_env cenv_ren cren vren]; destruct (c m sigma); apply req_refl. Qed.

Lemma cereg_code c sigma : creg c -> cereg (ccode_env c sigma).
Proof.
  intros (Hm & Hr) k; split.
  - intros m m' Hl s; apply rd_cenv_rle, Hm, Hl.
  - intros m s s' Hs; apply rd_cenv_rrel; [apply Hr, seq_refl | exact Hs].
Qed.

Lemma ceenv_code c d sigma : comp_eq c d -> ceenv (ccode_env c sigma) (ccode_env d sigma).
Proof. intros H k m s; apply rd_cenv_req, H. Qed.

(** * Examples *)

(** Two codes that a regular computation reads at a stage, at two fuels,
    have the same decoding at pointwise equal stages. *)
Example ccode_seq c sigma A1 delta1 A2 delta2 :
  creg c -> ccode c sigma A1 delta1 -> ccode c sigma A2 delta2 -> A1 = A2 /\ seq delta1 delta2.
Proof.
  intros (Hm & _) (m1 & rho1 & E1) (m2 & rho2 & E2).
  destruct (Nat.le_ge_cases m1 m2) as [Hl | Hl]; pose proof (Hm _ _ Hl sigma) as H;
    rewrite E1, E2 in H; destruct (rle_code_inv _ _ _ _ H) as (? & ? & E & Hd);
    injection E as -> _ <-; split; [reflexivity | exact Hd | reflexivity | apply seq_sym, Hd].
Qed.
