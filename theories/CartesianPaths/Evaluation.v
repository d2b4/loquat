(** Normalization by evaluation for C1b: evaluation of terms and types
    into the values of Domain.v, a semantic Kan composition by
    recursion on shape, and the normalization function.

    Source: Written here, following CartesianPaths_SNe's Evaluation.v
    (C1b-SNe), which this file extends to C1b, and whose sources are
    Hu, Jang and Pientka, JFP 33, 2023, §5, and Sterling and Angiuli,
    arXiv 2101.11479v2, Fig. 6. Departures from C1b-SNe:
    - A system is evaluated by deciding, at the stage, which of its
      cofibrations holds (CartesianInterval's Decision.v); [abort] is
      never read at a stage that satisfies the hypotheses.
    - Kan composition is evaluated by [vcom], by recursion on the
      shape of its type: at a path type by the equation of Typing.v's
      [com_path], read semantically, and at [bool] by C1b's rules,
      stuck when neither the direction is trivial, nor the tube's
      cofibration holds, nor the tube and the base are one boolean.
    - A stuck composition reads as a neutral whose cofibration is the
      disjunction of its faces (CartesianInterval's Faces.v) and whose
      tube is a system with one branch per face, read at the face's
      unifier. Both depend only on the cofibration up to entailment and
      on the tube where it is defined, which is what makes normal forms
      unique; C1b's NormalForms.v asks neither.
    - A stuck [if] reads its motive under the binder of its variable,
      with the other values renamed.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.Domain, CartesianInterval.Faces,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.CartesianPaths Require Export Domain.
Import ListNotations.

(** * Kan composition *)

(** [bool_eqb c t]: [c] and [t] are the same boolean. *)
Definition bool_eqb (c t : tm) : bool :=
  match c, t with
  | ttrue, ttrue | tfalse, tfalse => true
  | _, _ => false
  end.

(** The system of the branches [f e], one for each face [e] of [F],
    under the binder of the direction of composition. *)
Fixpoint rsys (F : list eqn) (f : eqn -> tm) : tm :=
  match F with
  | [] => abort
  | e :: F' => tsplit (cshift (eqc e)) (f e) (cshift (disj F')) (rsys F' f)
  end.

(** A composition at [bool] whose direction is not trivial and whose
    cofibration [a] does not hold: its tube [t] is read at each face of
    [a], under the binder [z], at the face's unifier. *)
Definition rstuck (r r' : dim) (a : cof) (t : val) (bn : tm) : rd :=
  let F := faces a in
  let f := fun e => rnf (t (dup (face_mgu e))) in
  if bool_eqb bn bn && forallb (fun e => bool_eqb bn (f e)) F then RNf bn
  else RNf (com TBool r r' (disj F) (rsys F f) bn).

(** [vcom s T r r' a t b]: the composition from [r] to [r'] in the line
    of types [T] of shape [s], with tube [t] where [a] holds and base
    [b], read at the current stage. [T] and [t] are values at stages
    of the direction [z] (index [0]) and the current dimensions; [r],
    [r'] and [a] are already at the current stage. *)
Fixpoint vcom (s : shape) (T : tval) (r r' : dim) (a : cof) (t b : val) : rd :=
  match s with
  | SBool =>
      if dim_eqb r r' then b dvar
      else if decide [] a then t (dscons r' dvar)
      else rstuck r r' a t (rnf (b dvar))
  | SPath s =>
      RPath (fun x =>
        let x' := dshift_dim x in
        vcom s (fun tau => rline (T tau) (dsubst tau x')) r r'
          (cor a (cor (ceq x d0) (ceq x d1)))
          (fun tau =>
             if decide [] (csubst tau (cshift a)) then rapp (t tau) (dsubst tau x')
             else if decide [] (csubst tau (ceq x' d0)) then rend0 (T tau)
             else rend1 (T tau))
          (fun tau => rapp (b tau) (dsubst tau x)))
  end.

(** * Evaluation *)

(** [if] on a reading: a neutral scrutinee [e] gives [neu e]. *)
Definition rif (b a1 a2 : rd) (neu : tm -> rd) : rd :=
  match b with
  | RNf ttrue => a1
  | RNf tfalse => a2
  | RNf e => neu e
  | RPath _ => RNf abort
  end.

(** [eval t ρ δ]: [t]'s term variables valued by [ρ], its dimension
    variables by the terms [δ] of the current stage. The motive of a
    stuck [if] is read with its variable as the neutral [var 0]. *)
Fixpoint eval (t : tm) (rho : nat -> val) (delta : stage) : val :=
  match t with
  | var n => rho n
  | ttrue => fun _ => RNf ttrue
  | tfalse => fun _ => RNf tfalse
  | tif C u v1 v2 =>
      let b := eval u rho delta in
      let w1 := eval v1 rho delta in
      let w2 := eval v2 rho delta in
      let T := evalty C (econs b rho) delta in
      let M := evalty C (econs vvar0 (fun n => vren S (rho n))) delta in
      fun sigma =>
        rif (b sigma) (w1 sigma) (w2 sigma) (fun e =>
          rreflect (T sigma)
            (tif (readback_ty (shape_of C) (tshift sigma M)) e
               (readback (shape_of C) (vshift sigma w1))
               (readback (shape_of C) (vshift sigma w2))))
  | plam t =>
      fun sigma =>
        RPath (fun r => eval t (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)
  | papp t r =>
      fun sigma => rapp (eval t rho delta sigma) (dsubst sigma (dsubst delta r))
  | com A r r' a t b =>
      let w := eval b rho delta in
      fun sigma =>
        vcom (shape_of A)
          (evalty A (venv dshift (venv sigma rho)) (dup (dcomp sigma delta)))
          (dsubst sigma (dsubst delta r)) (dsubst sigma (dsubst delta r'))
          (csubst (dcomp sigma delta) a)
          (eval t (venv dshift (venv sigma rho)) (dup (dcomp sigma delta)))
          (vshift sigma w)
  | abort => vdummy
  | tsplit a t b u =>
      let w1 := eval t rho delta in
      let w2 := eval u rho delta in
      fun sigma => if decide [] (csubst (dcomp sigma delta) a) then w1 sigma else w2 sigma
  end

with evalty (A : ty) (rho : nat -> val) (delta : stage) : tval :=
  match A with
  | TBool => fun _ => RTBool
  | TPath A a0 a1 =>
      fun sigma =>
        RTPath
          (fun r => evalty A (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)
          (eval a0 rho delta sigma) (eval a1 rho delta sigma)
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
  readback (shape_of A) (eval t (env Gamma (fun n => n)) dvar).

Definition normty (Gamma : list ty) (A : ty) : ty :=
  readback_ty (shape_of A) (evalty A (env Gamma (fun n => n)) dvar).

(** * Examples *)

(** A variable [p] of [Path bool true true]. *)
Definition ctx_p : list ty := [TPath TBool ttrue ttrue].

(** Coercion in [bool], from [0] to [x], is the identity on [true]. *)
Example norm_coe_true : norm [] TBool (coe TBool d0 (dvar 0) ttrue) = ttrue.
Proof. reflexivity. Qed.

(** A composition from [0] to [x] under [y = 0] with tube [p z] and
    base [true] is stuck ([x] is index 0, [y] index 1); its tube is
    read at the face [y = 0], where it is [p z]. *)
Example norm_com_stuck :
  norm ctx_p TBool (com TBool d0 (dvar 0) (ceq (dvar 1) d0) (papp (var 0) (dvar 0)) ttrue)
  = com TBool d0 (dvar 0) (cor (ceq (dvar 1) d0) cbot)
      (tsplit (ceq (dvar 2) d0) (papp (var 0) (dvar 0)) cbot abort) ttrue.
Proof. reflexivity. Qed.

(** The same composition with tube [true] is [true]. *)
Example norm_com_true :
  norm ctx_p TBool (com TBool d0 (dvar 0) (ceq (dvar 1) d0) ttrue ttrue) = ttrue.
Proof. reflexivity. Qed.

(** Where the cofibration holds, the composition is its tube at the
    target. *)
Example norm_com_tube :
  norm ctx_p TBool (com TBool d0 (dvar 0) ctop (papp (var 0) (dvar 0)) ttrue)
  = papp (var 0) (dvar 0).
Proof. reflexivity. Qed.

(** Coercion of [p] along the constant line [Path bool true true] is a
    path whose composition at [bool] is stuck, with tube [true] on
    both faces of its variable. *)
Example norm_coe_path :
  norm ctx_p (TPath TBool ttrue ttrue)
    (coe (TPath TBool ttrue ttrue) d0 d1 (var 0))
  = plam (com TBool d0 d1 (cor (ceq (dvar 0) d0) (cor (ceq (dvar 0) d1) cbot))
      (tsplit (ceq (dvar 1) d0) ttrue (cor (ceq (dvar 1) d1) cbot)
         (tsplit (ceq (dvar 1) d1) ttrue cbot abort))
      (papp (var 0) (dvar 0))).
Proof. reflexivity. Qed.

(** A system reads the branch whose cofibration holds. *)
Example norm_split :
  norm [] TBool (tsplit (ceq (dvar 0) (dvar 0)) ttrue cbot tfalse) = ttrue.
Proof. reflexivity. Qed.
