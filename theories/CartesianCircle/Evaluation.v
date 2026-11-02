(** Normalization by evaluation for C3: C2's evaluation of terms into
    the readings of Domain.v, application and projection of readings,
    readback of values and of types and the normalization function, by
    recursion on a fuel, with the cases of the circle.

    Source: Written here, following C2's Evaluation.v (CartesianGlue),
    and through it C1c's, and, for the circle, Sterling and Angiuli,
    Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Fig. 10 (p. 21), for its reification of [fhcom], and
    Fig. 11 (p. 21), for the implementation of [ind_S1]. C2's
    departures stay, among them its readback of a Glue type off its
    cofibration with its [T] and equivalence read at the faces of the
    cofibration, as variant (a′) reads them
    (docs/plans/c3-plainness.md, part (l2)). Departures for the
    circle:
    - A composition in the circle between distinct dimensions and off
      its cofibration is Domain.v's [RHcom] of its tube and base,
      unread, and is read back as a composition in the circle with its
      tube read at the faces of its cofibration, as C1b's stuck
      composition at [bool] is.
    - [s1ind] on [RHcom] evaluates the right side of [E_s1ind_com],
      [s1ind_com], whose tube and base are variables valued by the
      tube, as a path ([vtube]), and the base, and whose branches are
      variables valued by theirs, the loop's as a path. Its motive and
      dimensions are read at the current stage before evaluation, so
      that it is evaluated at the identity stage: the composition's
      dimensions and cofibration are already of the current stage.
      Sterling and Angiuli implement [ind_S1] on [fhcom] by the same
      composition (Fig. 11).
    - [s1ind] on a neutral gives a neutral, whose motive and branches
      are read back, the loop's under the binder of its dimension, as
      [if] on a neutral does.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.Domain, CartesianCircle.Typing,
    CartesianInterval.FacesCanon, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import FacesCanon Decision.
From Loquat.CartesianCircle Require Import Typing.
From Loquat.CartesianCircle Require Export Domain.
Import ListNotations.

(** * Systems at faces *)

(** The system of the terms [rb e] at the faces [es]: a [tsplit] on
    each face, [abort] for none; [None] when one of them is. Readback
    writes with it the part of an element of a Glue type under the
    cofibration, read at the stages of the cofibration's faces. *)
Fixpoint rbsys (rb : eqn -> option tm) (es : list eqn) : option tm :=
  match es with
  | [] => Some abort
  | e :: es =>
      match rb e, rbsys rb es with
      | Some t, Some s => Some (tsplit (eqc e) t (disj es) s)
      | _, _ => None
      end
  end.

Lemma rbsys_ext (rb rb' : eqn -> option tm) es :
  (forall e, rb e = rb' e) -> rbsys rb es = rbsys rb' es.
Proof. intros H; induction es as [| e es IH]; simpl; [reflexivity | rewrite H, IH; reflexivity]. Qed.

(** The chain of the types [rb e] at the faces [es], C2-Plain's: a Glue
    type over [bool] along each face, with [rb e] for its [T]; [None]
    when one of them is. It stands for a system of types, which C2's
    syntax lacks, in a Glue type read back off its cofibration. *)
Fixpoint rbsys_ty (rb : eqn -> option ty) (es : list eqn) : option ty :=
  match es with
  | [] => Some TBool
  | e :: es =>
      match rb e, rbsys_ty rb es with
      | Some T, Some S' => Some (TGlue (eqc e) T abort S')
      | _, _ => None
      end
  end.

Lemma rbsys_ty_ext (rb rb' : eqn -> option ty) es :
  (forall e, rb e = rb' e) -> rbsys_ty rb es = rbsys_ty rb' es.
Proof. intros H; induction es as [| e es IH]; simpl; [reflexivity | rewrite H, IH; reflexivity]. Qed.

(** * Evaluation *)

(** [eval n t ρ δ]: [t]'s term variables valued by [ρ], its dimension
    variables by the terms [δ] of the current stage. [vapp], [vpapp] and
    [vif] eliminate readings at the current stage; [readback n A ρ δ v]
    reads back [v] at [A]'s instance under [ρ] and [δ]. *)
Fixpoint eval (n : nat) (t : tm) (rho : nat -> val) (delta : stage) {struct n} : val :=
  match n with
  | 0 => vbot
  | S n =>
      match t with
      | var k => rho k
      | ttrue => vtrue
      | tfalse => vfalse
      | tif C u v1 v2 =>
          let b := eval n u rho delta in
          let w1 := eval n v1 rho delta in
          let w2 := eval n v2 rho delta in
          fun sigma =>
            vif n C (venv sigma rho) (dcomp sigma delta) (vshift sigma b)
              (vshift sigma w1) (vshift sigma w2)
      | lam t => fun sigma => RLam t (venv sigma rho) (dcomp sigma delta)
      | app t u =>
          let f := eval n t rho delta in
          let a := eval n u rho delta in
          fun sigma => vapp n (f sigma) (vshift sigma a)
      | pair t u =>
          let a := eval n t rho delta in
          let b := eval n u rho delta in
          fun sigma => RPair (a sigma) (b sigma)
      | fst t => let a := eval n t rho delta in fun sigma => vfst (a sigma)
      | snd t =>
          let a := eval n t rho delta in
          fun sigma => vsnd (a sigma) (vshift sigma (fun s => vfst (a s)))
      | plam t =>
          fun sigma =>
            RPath (fun r => eval n t (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)
      | papp t r =>
          let a := eval n t rho delta in
          fun sigma => vpapp n (a sigma) (dsubst sigma (dsubst delta r))
      | com A r r' a t b =>
          match A with
          | TBool =>
              let w := eval n b rho delta in
              fun sigma =>
                let d := dcomp sigma delta in
                let T := eval n t (venv dshift (venv sigma rho)) (dup d) in
                if dim_eqb (dsubst d r) (dsubst d r') then w sigma
                else if decide [] (csubst d a) then T (dscons (dsubst d r') dvar)
                else rstuck (dsubst d r) (dsubst d r') (csubst d a) T (w sigma)
          | TPi A B => eval n (com_pi A B r r' a t b) rho delta
          | TSigma A B => eval n (com_sigma A B r r' a t b) rho delta
          | TPath A a0 a1 => eval n (com_path A a0 a1 r r' a t b) rho delta
          | TS1 =>
              let w := eval n b rho delta in
              fun sigma =>
                let d := dcomp sigma delta in
                let T := eval n t (venv dshift (venv sigma rho)) (dup d) in
                if dim_eqb (dsubst d r) (dsubst d r') then w sigma
                else if decide [] (csubst d a) then T (dscons (dsubst d r') dvar)
                else RHcom (dsubst d r) (dsubst d r') (csubst d a) T (vshift sigma w)
          | TGlue c T f B =>
              let w1 := eval n (com T r r' a t b) rho delta in
              let w2 := eval n (com_glue c T f B r r' a t b) rho delta in
              fun sigma =>
                if decide [] (csubst (dcomp sigma delta) (call c)) then w1 sigma else w2 sigma
          end
      | abort => vdummy
      | tsplit a t b u =>
          let w1 := eval n t rho delta in
          let w2 := eval n u rho delta in
          fun sigma =>
            if decide [] (csubst (dcomp sigma delta) a) then w1 sigma else w2 sigma
      | glue a t b =>
          let w := eval n t rho delta in
          let wb := eval n b rho delta in
          fun sigma =>
            if decide [] (csubst (dcomp sigma delta) a) then w sigma else RGlue (wb sigma)
      | unglue a f g =>
          vunglue_at n a rho delta (eval n f rho delta) (eval n g rho delta)
      | tbase => vbase
      | tloop r => fun sigma => rloop (dsubst sigma (dsubst delta r))
      | s1ind C b l x =>
          let wb := eval n b rho delta in
          let wl := eval n (plam l) rho delta in
          let wx := eval n x rho delta in
          fun sigma =>
            vs1ind n C (venv sigma rho) (dcomp sigma delta) (vshift sigma wb)
              (vshift sigma wl) (vshift sigma wx)
      end
  end

(** [unglue] along [a] of the value [g], with the equivalence's value
    [wf]: its function applied where [a] holds, Domain.v's [vunglue]
    elsewhere. *)
with vunglue_at (n : nat) (a : cof) (rho : nat -> val) (delta : stage) (wf g : val)
  {struct n} : val :=
  match n with
  | 0 => vbot
  | S n =>
      fun sigma =>
        if decide [] (csubst (dcomp sigma delta) a)
        then vapp n (vfst (wf sigma)) (vshift sigma g)
        else vunglue (g sigma)
  end

(** Application of a closure evaluates its body; of a neutral, reflects
    the application at the family's instance. *)
with vapp (n : nat) (f : rd) (a : val) {struct n} : rd :=
  match n with
  | 0 => RBot
  | S n =>
      match f with
      | RLam t rho delta => eval n t (econs a rho) delta dvar
      | RNe (TPi A B) rho delta e =>
          match readback n A rho delta a with
          | Some u => rreflect B (econs a rho) delta (app e u)
          | None => RBot
          end
      | RBot => RBot
      | _ => RNf abort
      end
  end

(** A neutral path at [0] or [1] is its type's endpoint. *)
with vpapp (n : nat) (p : rd) (r : dim) {struct n} : rd :=
  match n with
  | 0 => RBot
  | S n =>
      match p with
      | RPath f => f r
      | RNe (TPath A a0 a1) rho delta e =>
          match r with
          | d0 => eval n a0 rho delta dvar
          | d1 => eval n a1 rho delta dvar
          | dvar j => rreflect A rho (dscons (dvar j) delta) (papp e (dvar j))
          end
      | RBot => RBot
      | _ => RNf abort
      end
  end

(** [if] with motive [C] under [ρ] and [δ]: a neutral scrutinee gives a
    neutral, whose motive and branches are read back. *)
with vif (n : nat) (C : ty) (rho : nat -> val) (delta : stage) (b w1 w2 : val)
  {struct n} : rd :=
  match n with
  | 0 => RBot
  | S n =>
      match b dvar with
      | RNf ttrue => w1 dvar
      | RNf tfalse => w2 dvar
      | RNf e =>
          match readback_ty n C (econs vvar0 (renv S rho)) delta,
                readback n C (econs vtrue rho) delta w1,
                readback n C (econs vfalse rho) delta w2 with
          | Some C', Some v1, Some v2 => rreflect C (econs b rho) delta (tif C' e v1 v2)
          | _, _, _ => RBot
          end
      | RBot => RBot
      | _ => RNf abort
      end
  end

(** [s1ind] with motive [C] under [ρ] and [δ], and the values [wb] of
    its branch at [base] and [wl] of its branch at [loop], as a path:
    [base] and [loop] select a branch, a stuck composition evaluates
    [s1ind_com], and a neutral gives a neutral. *)
with vs1ind (n : nat) (C : ty) (rho : nat -> val) (delta : stage) (wb wl x : val)
  {struct n} : rd :=
  match n with
  | 0 => RBot
  | S n =>
      match x dvar with
      | RNf tbase => wb dvar
      | RNf (tloop (dvar j)) => vpapp n (wl dvar) (dvar j)
      | RHcom r r' a t u =>
          eval n
            (s1ind_com (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst delta C)) (var 2)
               (papp (var 3) (dvar 0)) r r' a (papp (var 1) (dvar 0)) (var 0))
            (econs u (econs (vtube t) (econs wb (econs wl rho)))) dvar dvar
      | RNf e =>
          match readback_ty n C (econs vvar0 (renv S rho)) delta,
                readback n C (econs vbase rho) delta wb,
                readback n C (econs vloop0 (venv dshift rho)) (dcomp dshift delta)
                  (fun sigma => vpapp n (wl (dcomp sigma dshift)) (sigma 0)) with
          | Some C', Some b', Some l' => rreflect C (econs x rho) delta (s1ind C' b' l' e)
          | _, _, _ => RBot
          end
      | RBot => RBot
      | _ => RNf abort
      end
  end

(** * Readback *)

(** Under a binder of type [A], the bound variable is reflected at [A];
    under a binder of a dimension, values are read at stages that extend
    the current one by the variable [0]. *)
with readback (n : nat) (A : ty) (rho : nat -> val) (delta : stage) (v : val)
  {struct n} : option tm :=
  match n with
  | 0 => None
  | S n =>
      match A with
      | TBool => rnfo (v dvar)
      | TS1 =>
          match v dvar with
          | RNf t => Some t
          | RHcom r r' a t u =>
              let F := faces a in
              match rsys F (fun e => readback n TS1 rho delta (vshift (dup (face_mgu e)) t)),
                    readback n TS1 rho delta u with
              | Some T, Some b => Some (com TS1 r r' (disj F) T b)
              | _, _ => None
              end
          | RBot => None
          | _ => Some abort
          end
      | TPi A B =>
          let x := vreflect A (renv S rho) delta (var 0) in
          match readback n B (econs x (renv S rho)) delta
                  (fun sigma => vapp n (rd_ren S (v sigma)) (vshift sigma x)) with
          | Some t => Some (lam t)
          | None => None
          end
      | TSigma A B =>
          let a := fun sigma => vfst (v sigma) in
          match readback n A rho delta a,
                readback n B (econs a rho) delta (fun sigma => vsnd (v sigma) (vshift sigma a)) with
          | Some t, Some u => Some (pair t u)
          | _, _ => None
          end
      | TPath A a0 a1 =>
          match readback n A (venv dshift rho) (dscons (dvar 0) (dcomp dshift delta))
                  (fun sigma => vpapp n (v (dcomp sigma dshift)) (sigma 0)) with
          | Some t => Some (plam t)
          | None => None
          end
      | TGlue a T f B =>
          if decide [] (csubst delta a) then readback n T rho delta v
          else
            match rbsys (fun e => readback n T (venv (face_mgu e) rho) (dcomp (face_mgu e) delta)
                                  (vshift (face_mgu e) v))
                    (faces (csubst delta a)),
                  readback n B rho delta (vunglue_at n a rho delta (eval n f rho delta) v) with
            | Some s, Some u => Some (glue (ccanon (csubst delta a)) s u)
            | _, _ => None
            end
      end
  end

with readback_ty (n : nat) (A : ty) (rho : nat -> val) (delta : stage) {struct n}
  : option ty :=
  match n with
  | 0 => None
  | S n =>
      match A with
      | TBool => Some TBool
      | TS1 => Some TS1
      | TPi A B =>
          match readback_ty n A rho delta,
                readback_ty n B (econs (vreflect A (renv S rho) delta (var 0)) (renv S rho))
                  delta with
          | Some A', Some B' => Some (TPi A' B')
          | _, _ => None
          end
      | TSigma A B =>
          match readback_ty n A rho delta,
                readback_ty n B (econs (vreflect A (renv S rho) delta (var 0)) (renv S rho))
                  delta with
          | Some A', Some B' => Some (TSigma A' B')
          | _, _ => None
          end
      | TPath A a0 a1 =>
          match readback_ty n A (venv dshift rho) (dscons (dvar 0) (dcomp dshift delta)),
                readback n A rho (dscons d0 delta) (eval n a0 rho delta),
                readback n A rho (dscons d1 delta) (eval n a1 rho delta) with
          | Some A', Some t0, Some t1 => Some (TPath A' t0 t1)
          | _, _, _ => None
          end
      | TGlue a T f B =>
          if decide [] (csubst delta a) then readback_ty n T rho delta
          else
            let F := faces (csubst delta a) in
            match rbsys_ty (fun e => readback_ty n T (venv (face_mgu e) rho)
                                      (dcomp (face_mgu e) delta)) F,
                  rbsys (fun e => readback n (equiv T B) (venv (face_mgu e) rho)
                                   (dcomp (face_mgu e) delta)
                                   (eval n f (venv (face_mgu e) rho) (dcomp (face_mgu e) delta))) F,
                  readback_ty n B rho delta with
            | Some T', Some f', Some B' => Some (TGlue (ccanon (csubst delta a)) T' f' B')
            | _, _, _ => None
            end
      end
  end.

(** The environment of a context, whose variable [k] is the neutral
    [var (ξ k)] reflected at its type. *)
Fixpoint env (Gamma : list ty) (xi : nat -> nat) : nat -> val :=
  match Gamma with
  | [] => fun k _ => RNf (var (xi k))
  | A :: Gamma =>
      let rho := env Gamma (fun k => xi (S k)) in
      econs (vreflect A rho dvar (var (xi 0))) rho
  end.

(** * The normalization function *)

(** [None] when the fuel [n] does not suffice. *)
Definition norm (n : nat) (Gamma : list ty) (A : ty) (t : tm) : option tm :=
  let rho := env Gamma (fun k => k) in
  readback n A rho dvar (eval n t rho dvar).

Definition normty (n : nat) (Gamma : list ty) (A : ty) : option ty :=
  readback_ty n A (env Gamma (fun k => k)) dvar.

(** * Examples *)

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

(** The motive does not bind the loop's dimension: under that binder
    the loop's branch is read at the motive's shifted stage, so the
    motive's [x = 0] there is [ceq (dvar 1) d0]. The motive's Glue type
    is read with its [T] and its equivalence at its face. *)
Definition glue_x0_bool : ty := TGlue (ceq (dvar 0) d0) TBool abort TBool.
Example norm_s1ind_dim :
  norm 30 [TS1] glue_x0_bool (s1ind glue_x0_bool (var 0) (var 0) (var 0))
  = Some (glue (ccanon (ceq (dvar 0) d0))
            (tsplit (ceq (dvar 0) d0) (s1ind TBool (var 0) (var 0) (var 0)) (ceq d0 d1) abort)
            (unglue (ccanon (ceq (dvar 0) d0)) abort
               (s1ind (TGlue (ccanon (ceq (dvar 0) d0)) (TGlue (ceq (dvar 0) d0) TBool abort TBool)
                         (tsplit (ceq (dvar 0) d0)
                            (pair (lam abort)
                               (lam (pair (pair abort (plam abort)) (lam (plam (pair abort (plam abort)))))))
                            (ceq d0 d1) abort)
                         TBool)
                  (glue (ccanon (ceq (dvar 0) d0))
                     (tsplit (ceq (dvar 0) d0) (var 0) (ceq d0 d1) abort) abort)
                  (glue (ccanon (ceq (dvar 1) d0))
                     (tsplit (ceq (dvar 1) d0) (var 0) (ceq d0 d1) abort) abort)
                  (var 0)))).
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
