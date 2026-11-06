(** Examples of C4's normalization by evaluation (Evaluation.v), by
    computation: C3's, at Π, Glue types and the circle, and those of
    codes, lifts, decodings and composition along the decoding of a
    code.

    Source: Written here, following C3's examples in its Evaluation.v
    (CartesianCircle), with the universes' equations of C4's Typing.v:
    [E_lift_pi], [E_lift_bool], [TE_El_pi], [TE_El_lift] and [E_com],
    and the lift of a code with a neutral part.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.Evaluation,
    CartesianInterval.FacesCanon, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import FacesCanon.
From Loquat.CartesianUniverses Require Import Evaluation.
Import ListNotations.

(** * C3's examples *)

(** β, with fuel to spare and with too little. *)
Example norm_beta : norm 3 [] TBool (app (lam (var 0)) ttrue) = Some ttrue.
Proof. reflexivity. Qed.

Example norm_beta_fuel : norm 2 [] TBool (app (lam (var 0)) ttrue) = None.
Proof. reflexivity. Qed.

(** A variable of a Π type is read back η-long. *)
Example norm_eta_pi :
  norm 5 [TPi TBool TBool] (TPi TBool TBool) (var 0) = Some (lam (app (var 1) (var 0))).
Proof. reflexivity. Qed.

(** A Glue type along [x = 0] over [bool], with the identity's
    equivalence [e] (any term here; the examples do not type it). *)
Definition glue_x0 (e : tm) : ty := TGlue (ceq (dvar 0) d0) TBool e TBool.

(** A variable of a Glue type is read back η-long, [glue] of its
    [unglue], the cofibration written by its faces; the part under it
    is the system of the variable read at its face [x = 0], and
    [unglue]'s equivalence is replaced by [abort]. *)
Example norm_eta_glue e :
  norm 5 [glue_x0 e] (glue_x0 e) (var 0)
  = Some (glue (ccanon (ceq (dvar 0) d0)) (tsplit (ceq (dvar 0) d0) (var 0) cbot abort)
            (unglue (ccanon (ceq (dvar 0) d0)) abort (var 0))).
Proof. reflexivity. Qed.

(** Cofibrations that entail each other are written alike. *)
Example ccanon_or : ccanon (cor (ceq (dvar 0) d0) (ceq d0 (dvar 0))) = ccanon (ceq (dvar 0) d0).
Proof. reflexivity. Qed.

(** [unglue] of [glue] is the base. *)
Example norm_unglue_beta e :
  norm 5 [] TBool (unglue (ceq (dvar 0) d0) e (glue (ceq (dvar 0) d0) tfalse ttrue))
  = Some ttrue.
Proof. reflexivity. Qed.

(** Where the cofibration holds, [glue] is its part, and [unglue]
    applies the equivalence's function. *)
Example norm_glue_face :
  norm 5 [] TBool (glue (ceq d0 d0) tfalse ttrue) = Some tfalse.
Proof. reflexivity. Qed.

Example norm_unglue_face :
  norm 5 [] TBool (unglue (ceq d0 d0) (pair (lam (var 0)) abort) tfalse) = Some tfalse.
Proof. reflexivity. Qed.

(** A Glue type is read back with its [T] and its equivalence at each
    face of its cofibration, and as its [T] where its cofibration
    holds. Here the equivalence is [abort], read at [equiv bool bool]
    by its η-expansion. *)
Example normty_glue :
  normty 30 [] (glue_x0 abort)
  = Some (TGlue (ccanon (ceq (dvar 0) d0)) (TGlue (ceq (dvar 0) d0) TBool abort TBool)
            (tsplit (ceq (dvar 0) d0)
               (pair (lam abort) (lam (pair (pair abort (plam abort)) (lam (plam (pair abort (plam abort)))))))
               (ceq d0 d1) abort)
            TBool).
Proof. reflexivity. Qed.

Example normty_glue_face e :
  normty 5 [] (TGlue (ceq d1 d1) (TPi TBool TBool) e TBool) = Some (TPi TBool TBool).
Proof. reflexivity. Qed.

(** [loop] is [base] at an endpoint, and [s1ind] selects a branch at
    [base] and at [loop]. *)
Example norm_loop_end : norm 3 [] TS1 (tloop d1) = Some tbase.
Proof. reflexivity. Qed.

Example norm_s1ind_base :
  norm 5 [] TBool (s1ind TBool ttrue (papp (plam ttrue) (dvar 0)) tbase) = Some ttrue.
Proof. reflexivity. Qed.

Example norm_s1ind_loop :
  norm 5 [] TS1 (s1ind TS1 tbase (tloop (dvar 0)) (tloop (dvar 3))) = Some (tloop (dvar 3)).
Proof. reflexivity. Qed.

(** [s1ind] on a variable of the circle is neutral, its motive and
    branches read back. *)
Example norm_s1ind_ne :
  norm 5 [TS1] TS1 (s1ind TS1 tbase (tloop (dvar 0)) (var 0))
  = Some (s1ind TS1 tbase (tloop (dvar 0)) (var 0)).
Proof. reflexivity. Qed.

(** A composition in the circle from [0] to [1] along [x = 0], whose
    tube is [loop] at its direction: stuck, and read back with its tube
    at the face [x = 0]. *)
Definition hcom_x0 : tm := com TS1 d0 d1 (ceq (dvar 0) d0) (tloop (dvar 0)) tbase.

Example norm_hcom :
  norm 5 [] TS1 hcom_x0
  = Some (com TS1 d0 d1 (ccanon (ceq (dvar 0) d0))
            (tsplit (cshift (ceq (dvar 0) d0)) (tloop (dvar 0)) (cshift cbot) abort) tbase).
Proof. reflexivity. Qed.

(** The identity of the circle by [s1ind] keeps that composition, by
    [s1ind_com]; into [bool], with constant branches, it is the
    composition of constant booleans, so the constant. *)
Example norm_s1ind_hcom :
  norm 20 [] TS1 (s1ind TS1 tbase (tloop (dvar 0)) hcom_x0) = norm 5 [] TS1 hcom_x0.
Proof. reflexivity. Qed.

Example norm_s1ind_hcom_bool :
  norm 20 [] TBool (s1ind TBool ttrue ttrue hcom_x0) = Some ttrue.
Proof. reflexivity. Qed.

(** * Codes *)

(** A code of Π between booleans, its lift, read at the higher level
    by [E_lift_pi] and [E_lift_bool], and its decoding. *)
Definition pib : tm := cpi (cbool 0) (cbool 0).

Example norm_code : norm 6 [] (TU 0) pib = Some pib.
Proof. reflexivity. Qed.

Example norm_lift : norm 6 [] (TU 1) (clift pib) = Some (cpi (cbool 1) (cbool 1)).
Proof. reflexivity. Qed.

Example normty_El : normty 6 [] (TEl pib) = Some (TPi TBool TBool).
Proof. reflexivity. Qed.

(** The lift of a neutral code is neutral, and its decoding is the
    decoding of the neutral, by [TE_El_lift]. *)
Example norm_lift_ne : norm 6 [TU 0] (TU 1) (clift (var 0)) = Some (clift (var 0)).
Proof. reflexivity. Qed.

Example normty_El_lift_ne : normty 6 [TU 0] (TEl (clift (var 0))) = Some (TEl (var 0)).
Proof. reflexivity. Qed.

(** The lift of a code with a neutral part lifts the part: both sides
    of [E_lift_pi] read back alike, at the higher level. *)
Example norm_lift_ne_part :
  norm 8 [TU 0] (TU 1) (clift (cpi (var 0) (cbool 0))) = Some (cpi (clift (var 0)) (cbool 1)).
Proof. reflexivity. Qed.

Example norm_lift_pushed :
  norm 8 [TU 0] (TU 1) (cpi (clift (var 0)) (clift (cbool 0))) = Some (cpi (clift (var 0)) (cbool 1)).
Proof. reflexivity. Qed.

(** A variable of a decoded Π type is read back η-long, and one of the
    decoding of a neutral code as itself. *)
Example norm_eta_El : norm 8 [TEl pib] (TEl pib) (var 0) = Some (lam (app (var 1) (var 0))).
Proof. reflexivity. Qed.

Example norm_El_ne : norm 8 [TEl (var 0); TU 0] (TEl (var 1)) (var 0) = Some (var 0).
Proof. reflexivity. Qed.

(** A code of a Glue type, off its cofibration and where it holds. *)
Example norm_cglue :
  norm 30 [] (TU 0) (cglue (ceq (dvar 0) d0) (cs1 0) abort (cbool 0))
  = Some (cglue (ccanon (ceq (dvar 0) d0)) (tsplit (ceq (dvar 0) d0) (cs1 0) (ceq d0 d1) abort)
            (tsplit (ceq (dvar 0) d0)
               (pair (lam abort) (lam (pair (pair abort (plam abort)) (lam (plam (pair abort (plam abort)))))))
               (ceq d0 d1) abort)
            (cbool 0)).
Proof. reflexivity. Qed.

Example norm_cglue_face :
  norm 8 [] (TU 0) (cglue (ceq d0 d0) (cs1 0) abort (cbool 0))
  = Some (cs1 0).
Proof. reflexivity. Qed.

(** Coercion along the decoding of a code, written as the code or as a
    variable valued by it, at [bool] and at Π: the two agree, the
    second through the decoding of the variable's value. *)
Example norm_coe_El : norm 8 [] TBool (coe (TEl (cbool 0)) d0 d1 ttrue) = Some ttrue.
Proof. reflexivity. Qed.

Example norm_coe_El_var :
  norm 10 [] TBool (app (lam (coe (TEl (var 0)) d0 d1 ttrue)) (cbool 0)) = Some ttrue.
Proof. reflexivity. Qed.

Example norm_coe_El_pi :
  norm 14 [TPi TBool TBool] (TPi TBool TBool)
    (app (lam (coe (TEl (var 0)) d0 d1 (var 1))) pib)
  = norm 12 [TPi TBool TBool] (TPi TBool TBool) (coe (TPi TBool TBool) d0 d1 (var 0)).
Proof. reflexivity. Qed.

(** A composition at the decoding of a neutral code is neutral, with
    its tube read at the faces of its cofibration. *)
Example norm_com_El_ne :
  norm 10 [TEl (var 0); TU 0] (TEl (var 1))
    (com (TEl (var 1)) d0 d1 (ceq (dvar 0) d0) (var 0) (var 0))
  = Some (com (TEl (var 1)) d0 d1 (ccanon (ceq (dvar 0) d0))
            (tsplit (cshift (ceq (dvar 0) d0)) (var 0) (cshift cbot) abort) (var 0)).
Proof. reflexivity. Qed.

(** The lift of a neutral code that is a code former reads back at the
    universe above as the code former lifted, as the lift of the code
    it names does. *)
Example readback_lift_nf :
  readback 1 (TU 1) (fun _ => vbot) dvar (fun _ => rlift (RNf (cbool 0))) = Some (cbool 1).
Proof. reflexivity. Qed.
