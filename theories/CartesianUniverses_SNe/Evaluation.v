(** Normalization by evaluation for C4-SNe: evaluation of terms and
    types into the domain of Domain.v, in which a code evaluates to the
    reading of the type it decodes to and [TEl a] to the decoding of
    [a]'s value; the environment of a context, and the normalization
    function, which reads back the value of a term at the value of its
    type.

    Source: Written here, following CartesianPaths_SNe.Evaluation
    (C1b-SNe), which follows Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §5, and
    Sterling and Angiuli, Normalization for Cubical Type Theory, LICS
    2021, arXiv 2101.11479v2, Fig. 6, where a neutral of a path type
    applied to [0] or [1] is its endpoint. Departures from C1b-SNe:
    - Codes evaluate to the readings of the types they code, and the
      universe to [RTU]: a value of the universe is a type, as in
      McTT's domain, so that a neutral line of codes decodes at [0] and
      [1] to the types of its endpoints.
    - Readback takes the value of the type, not its syntax, with the
      fuel of Domain.v.
    - Terms and types outside the fragment evaluate to [abort] and to
      the neutral type [RTNe abort].

    System: CartesianUniverses_SNe. Layer: algorithms.
    Dependencies: CartesianUniverses_SNe.Domain, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses_SNe Require Export Domain.
Import ListNotations.

(** * Evaluation *)

(** [eval t ρ δ]: [t]'s term variables valued by [ρ], its dimension
    variables by the terms [δ] of the current stage. The motive of an
    [if] binds a term variable that it does not use. A stuck [if] reads
    back its motive and branches with the fuel of the motive and of the
    branches' readings. *)
Fixpoint eval (t : tm) (rho : nat -> val) (delta : stage) : val :=
  match t with
  | var n => rho n
  | ttrue => fun _ => RNf ttrue
  | tfalse => fun _ => RNf tfalse
  | tif C u v1 v2 =>
      let T := evalty C (econs vdummy rho) delta in
      let b := eval u rho delta in
      let w1 := eval v1 rho delta in
      let w2 := eval v2 rho delta in
      fun sigma => rif (b sigma) (w1 sigma) (w2 sigma) (ifneu T w1 w2 sigma)
  | plam t =>
      fun sigma =>
        RPath (fun r => eval t (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)
  | papp t r =>
      fun sigma => rapp (eval t rho delta sigma) (dsubst sigma (dsubst delta r))
  | cbool _ => fun _ => RCode RTBool
  | cpath a a0 a1 =>
      fun sigma =>
        RCode (RTPath
          (fun r => decode (eval a (venv sigma rho) (dscons r (dcomp sigma delta)) dvar))
          (eval a0 rho delta sigma) (eval a1 rho delta sigma))
  | _ => fun _ => RNf abort
  end

with evalty (A : ty) (rho : nat -> val) (delta : stage) : tval :=
  match A with
  | TBool => fun _ => RTBool
  | TPath A a0 a1 =>
      fun sigma =>
        RTPath
          (fun r => evalty A (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)
          (eval a0 rho delta sigma) (eval a1 rho delta sigma)
  | TU _ => fun _ => RTU
  | TEl a => fun sigma => decode (eval a rho delta sigma)
  | _ => fun _ => RTNe abort
  end.

(** The environment of a context, whose variable [n] is the neutral
    [var (ξ n)] reflected at its type. *)
Fixpoint env (Gamma : list ty) (xi : nat -> nat) : nat -> val :=
  match Gamma with
  | [] => fun n _ => RNf (var (xi n))
  | A :: Gamma =>
      econs
        (fun sigma =>
           rreflect (evalty A (env Gamma (fun n => xi (S n))) dvar sigma) (var (xi 0)))
        (env Gamma (fun n => xi (S n)))
  end.

(** * The normalization function *)

Definition norm (Gamma : list ty) (A : ty) (t : tm) : tm :=
  let T := evalty A (env Gamma (fun n => n)) dvar in
  let v := eval t (env Gamma (fun n => n)) dvar in
  readback (fuel T v) T v.

Definition normty (Gamma : list ty) (A : ty) : ty :=
  let T := evalty A (env Gamma (fun n => n)) dvar in
  readback_ty (tfuel T) T.

(** * Examples *)

(** The variable [p] of [ctx_p], a path in the universe from [bool]'s
    code to [cpath_tf], is [bool]'s code at [0]. *)
Example norm_papp0 : norm ctx_p (TU 0) (papp (var 0) d0) = cbool 0.
Proof. reflexivity. Qed.

(** Its decoding at [0] is [bool], at [1] the path type from [true] to
    [false], and at a variable a neutral type. *)
Example normty_El_p0 : normty ctx_p (TEl (papp (var 0) d0)) = TBool.
Proof. reflexivity. Qed.

Example normty_El_p1 :
  normty ctx_p (TEl (papp (var 0) d1)) = TPath TBool ttrue tfalse.
Proof. reflexivity. Qed.

Example normty_El_px :
  normty ctx_p (TEl (papp (var 0) (dvar 0))) = TEl (papp (var 0) (dvar 0)).
Proof. reflexivity. Qed.

(** The line of [p] is η-expanded as a path of codes. *)
Example norm_eta :
  norm ctx_p (TPath (TU 0) (cbool 0) cpath_tf) (var 0)
  = plam (papp (var 0) (dvar 0)).
Proof. reflexivity. Qed.

(** A code reached by β normalizes to the code. *)
Example norm_beta :
  norm [] (TU 0) (papp (plam cpath_tf) (dvar 0)) = cpath_tf.
Proof. reflexivity. Qed.

(** A variable of the universe is a neutral code, read back as itself. *)
Example norm_var_U : norm [TU 0] (TU 0) (var 0) = var 0.
Proof. reflexivity. Qed.
