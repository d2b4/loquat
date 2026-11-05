(** The Kan clause at the decodings of C4's completeness model glues
    along the stages (C4's Norm, part (n3d8h1d2), docs/plans/c4-norm.md):
    a regular computation that at each stage reads a neutral code, or
    agrees there, up to the fuel, with a computation that has the
    clause ([ukel], NbeKanClause.v) read at the identity stage, has the
    clause ([ukel_stages]), over every family of derivations. The
    clause at a computation reads it only at the identity stage
    ([ucl]), where cofinal readings have the same codes with cofinally
    equivalent environments ([ucl_rcof]), so no induction across the
    stages is needed, as the decision of 2026-11-05 on how gluing at a
    universe gets the clause expected; [ukel_stages] has the premises
    of the clause's former condition in NbePer.v's [urel], which part
    (n3d8h1c3) dropped.

    Source: Written here, from C4's NbeCofReadings.v's [ucl_cof]; C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeAgree, CartesianUniverses.NbeNeApp,
    CartesianUniverses.NbeRenLaws, CartesianUniverses.NbePerIrrel,
    CartesianUniverses.NbeRegular.

    License: MIT. *)

From Loquat.CartesianUniverses Require Import NbeAgree NbeNeApp NbeRenLaws NbePerIrrel NbeRegular.

(** * The clause at the identity stage *)

(** The clause at the decodings moves along computations whose
    readings at the identity stage are cofinal. *)
Lemma ucl_rcof E c d : creg c -> creg d -> rcof (fun m => c m dvar) (fun m => d m dvar) ->
  ucl E c -> ucl E d.
Proof.
  intros Cc Cd Q K A1 d1 (m & rho & Hd) A rho0 delta S.
  destruct (proj2 Q m) as (m' & L); rewrite Hd in L.
  destruct (rle_code_inv _ _ _ _ L) as (rho' & d' & Hc & Hs).
  apply (K A1 d' (ex_intro _ m' (ex_intro _ rho' Hc))).
  exact (clsame_trans _ _ _ _ _ _ _ _ _ (clsame_cof _ _ _ _ _ (cereg_code _ _ Cc) (cereg_code _ _ Cd)
    (rcof_cenv _ _ Q) (seq_sym _ _ Hs)) S).
Qed.

(** * Gluing along the stages *)

(** The clause at the decodings holds of a regular computation that at
    each stage reads a neutral code or agrees, up to the fuel, with a
    regular computation that has the clause, read at the identity
    stage. *)
Theorem ukel_stages E c : creg c ->
  (forall sigma, (exists e, ccne c sigma e) \/
     exists x, creg x /\ ukel E x /\
       (forall m, exists m', rle (c m sigma) (x m' dvar)) /\
       (forall m, exists m', rle (x m dvar) (c m' sigma))) ->
  ukel E c.
Proof.
  intros Cc H xi s; destruct (H s) as [(e & Ne) | (x & Cx & Kx & L1 & L2)].
  - intros A1 d1 Hc; apply ccode_ren in Hc; destruct Hc as (m & rho & Hc).
    destruct (proj2 (rcof_shift_id c s Cc) m) as (m' & L); rewrite Hc in L.
    destruct (rle_code_inv _ _ _ _ L) as (rho' & d' & Hc' & _).
    destruct (ccne_ccode _ _ _ _ _ (proj1 Cc) Ne (ex_intro _ m' (ex_intro _ rho' Hc'))).
  - refine (ucl_rcof _ _ _ (creg_ren _ _ (creg_shift _ _ Cx)) (creg_ren _ _ (creg_shift _ _ Cc)) _ (Kx xi dvar)).
    apply (rcof_ren xi (fun m => comp_shift dvar x m dvar) (fun m => comp_shift s c m dvar)).
    refine (rcof_trans _ _ _ (rcof_sym _ _ (rcof_shift_id x dvar Cx)) _).
    exact (rcof_trans _ _ _ (conj L2 L1) (rcof_shift_id c s Cc)).
Qed.

(** * Examples *)

(** A regular computation that reads a neutral code at every stage has
    the clause. *)
Example ukel_all_ne E c : creg c -> (forall sigma, exists e, ccne c sigma e) -> ukel E c.
Proof. intros Cc H; apply (ukel_stages _ _ Cc); intros sigma; left; apply H. Qed.

(** A regular computation has the clause where it agrees, at every
    stage, with its shift there, which has it. *)
Example ukel_of_shifts E c : creg c -> (forall sigma, ukel E (comp_shift sigma c)) -> ukel E c.
Proof.
  intros Cc H; apply (ukel_stages _ _ Cc); intros sigma; right.
  exists (comp_shift sigma c); split; [apply creg_shift, Cc | split; [apply H |]].
  exact (rcof_shift_id c sigma Cc).
Qed.
