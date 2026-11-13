(** Examples of C5's normalization by evaluation (Evaluation.v), by
    computation, for the type formers C5 adds to C4: the recursors of
    natural numbers, sums and the empty type on constructors and
    neutrals, unit's η, and composition and J at their types.

    Source: Written here, following C4's EvalExamples.v
    (CartesianUniverses), with the equations of C5's Typing.v
    ([E_natrec_succ], [E_sumrec_inl], [E_unit_eta], [E_com_zero],
    [E_com_succ], [E_idJ_pair]).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import Evaluation.
Import ListNotations.

Example norm_natrec_succ :
  norm 20 [] TNat (natrec TNat tzero (tsucc (var 0)) (tsucc (tsucc tzero)))
  = Some (tsucc (tsucc tzero)).
Proof. reflexivity. Qed.

Example norm_natrec_neutral :
  norm 20 [TNat] TNat (natrec TNat tzero (tsucc (var 0)) (var 0))
  = Some (natrec TNat tzero (tsucc (var 0)) (var 0)).
Proof. reflexivity. Qed.

Example norm_unit_eta : norm 5 [TUnit] TUnit (var 0) = Some tstar.
Proof. reflexivity. Qed.

Example norm_sumrec_inl :
  norm 20 [] TNat (sumrec TNat (tsucc (var 0)) (var 0) (tinl tzero)) = Some (tsucc tzero).
Proof. reflexivity. Qed.

(** The neutral holds its summands, which read the branch's variable. *)
Example norm_sumrec_neutral :
  norm 30 [TSum TNat TBool] TNat (sumrec TNat (tsucc (var 0)) tzero (var 0))
  = Some (sumrec TNat (tsucc (var 0)) tzero (var 0)).
Proof. reflexivity. Qed.

Example norm_emptyrec :
  norm 20 [TEmpty] TBool (emptyrec TBool (var 0)) = Some (emptyrec TBool (var 0)).
Proof. reflexivity. Qed.

Example norm_com_zero :
  norm 20 [] TNat (com TNat d0 d1 (ceq (dvar 0) d0) tzero tzero) = Some tzero.
Proof. reflexivity. Qed.

Example norm_com_succ :
  norm 20 [] TNat (com TNat d0 d1 (ceq (dvar 0) d0) (tsucc tzero) (tsucc tzero))
  = Some (tsucc tzero).
Proof. reflexivity. Qed.

(** Cofibrations are read canonically: a true one by [ctop]. *)
Example norm_idpair_canon :
  norm 20 [] (TId TNat tzero tzero) (idpair (cand ctop ctop) (plam tzero))
  = Some (idpair ctop (plam tzero)).
Proof. reflexivity. Qed.

Example norm_id_neutral :
  norm 20 [TId TNat tzero tzero] (TId TNat tzero tzero) (var 0) = Some (var 0).
Proof. reflexivity. Qed.

Example norm_idJ_pair :
  norm 60 [] TNat (idJ TNat TNat tzero (idpair ctop (plam tzero))) = Some tzero.
Proof. reflexivity. Qed.

(** A composition with a neutral face is stuck, its system written over
    the clauses of the normal form of the canonical cofibration, the
    absurd last one holding [abort], as [nf_sys] reads it. *)
Example norm_com_nat_stuck :
  norm 30 [TNat] TNat (com TNat d0 d1 (ceq (dvar 0) d1) (var 0) tzero)
  = Some (com TNat d0 d1 (cor (cand (ceq (dvar 0) d1) (ceq d0 d0)) (ceq d0 d1))
            (tsplit (cand (ceq (dvar 1) d1) (cand (ceq d0 d0) (ceq d0 d0))) (var 0)
               (cor (cand (ceq d0 d1) (ceq d0 d0)) (ceq d0 d1))
               (tsplit (cand (ceq d0 d1) (ceq d0 d0)) abort (ceq d0 d1) abort))
            tzero).
Proof. reflexivity. Qed.

Example norm_com_inl :
  norm 30 [] (TSum TNat TBool)
    (com (TSum TNat TBool) d0 d1 (ceq (dvar 0) d0) (tinl tzero) (tinl tzero))
  = Some (tinl tzero).
Proof. reflexivity. Qed.

(** The cofibration of [E_com_id], read canonically. *)
Example norm_com_id :
  norm 80 [] (TId TNat tzero tzero)
    (com (TId TNat tzero tzero) d0 d1 (ceq (dvar 0) d0)
       (idpair ctop (plam tzero)) (idpair ctop (plam tzero)))
  = Some (idpair (cor (cand (ceq (dvar 0) d0) (ceq d0 d0)) (ceq d0 d1)) (plam tzero)).
Proof. reflexivity. Qed.

(** At a variable target [j], the tube's cofibration [z = 0] is read at
    [j]: [(i = 0 ∧ j = 0) ∨ (0 = j ∧ ⊤)], which is [j = 0]. *)
Example norm_com_id_target :
  norm 80 [] (TId TNat tzero tzero)
    (com (TId TNat tzero tzero) d0 (dvar 1) (ceq (dvar 0) d0)
       (idpair (ceq (dvar 0) d0) (plam tzero)) (idpair ctop (plam tzero)))
  = Some (idpair (cor (cand (ceq (dvar 1) d0) (ceq d0 d0)) (ceq d0 d1)) (plam tzero)).
Proof. reflexivity. Qed.

Example norm_csum_cid :
  norm 20 [] (TU 0) (csum (cnat 0) (cid (cunit 0) tstar tstar))
  = Some (csum (cnat 0) (cid (cunit 0) tstar tstar)).
Proof. reflexivity. Qed.

Example norm_clift_nat : norm 20 [] (TU 1) (clift (cnat 0)) = Some (cnat 1).
Proof. reflexivity. Qed.

Example normty_el_sum :
  normty 20 [] (TEl (csum (cnat 0) (cempty 0))) = Some (TSum TNat TEmpty).
Proof. reflexivity. Qed.
