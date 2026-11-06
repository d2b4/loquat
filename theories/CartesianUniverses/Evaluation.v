(** Normalization by evaluation for C4: C3's evaluation of terms into
    the readings of Domain.v, reflection, application and projection
    of readings, readback of values, of types and of codes, and the
    normalization function, by recursion on a fuel, with the cases of
    the universes.

    Source: Written here, following C3's Evaluation.v
    (CartesianCircle), and through it C2's and C1c's, and, for codes,
    C4-SNe's Evaluation.v (CartesianUniverses_SNe), where a code
    evaluates to the reading of the type it decodes to. C3's departures
    stay. Departures for the universes:
    - A code evaluates to the closure of its decoding (Domain.v), and
      the lift of a code to the code's value with its parts lifted
      (Domain.v's [rlift]), or [clift] of a neutral. A code of a Glue
      type evaluates, at the stages where its cofibration holds, as
      its part, as a Glue term does ([E_cglue_face]), so that it may
      read a code at one stage and a neutral code at a later one.
      Reflection, readback and readback of types at [TEl c] read [c]
      and go on at its decoding, or treat [TEl c] as a neutral type,
      at which elements are neutral, where [c] reads as a neutral code.
      So reflection and the projections that reflect evaluate, and
      join the block.
    - Readback at a universe [TU l] reads a code back as the code at
      [l] of its decoding ([readback_code]), the level read off the
      universe, so that a lift needs no step of its own: the lift of
      [cbool l] reads back as [cbool (S l)], as [E_lift_bool] says. A
      neutral code is read with its lifts pushed into its code formers
      (Domain.v's [pushlift]), so that the readback of a lift is the
      lift of the code's readback (Domain.v's [nflift]), also where a
      neutral code is a code former. A
      code of a Glue type is read as C3 reads Glue types: where its
      cofibration holds, as its part's code, as [E_cglue_face] says;
      off it, with its cofibration written by its faces, and its part
      and its equivalence as systems at those faces (variant (a′),
      docs/plans/c4-norm.md, part (n4a2)). A system of codes, unlike
      [rbsys_ty]'s chain of types, is a term of C4's syntax.
    - A composition at [TU l] evaluates the right side of [E_com_U],
      [com_u], as at Π. A composition at [TEl c] reads the code line
      [c] under the binder of the direction: at a code, it is the
      composition at the decoding with its term parts abstracted
      (Abstraction.v's [ty_abs]): each part, evaluated along the line under
      the code's environment, values a variable as a path ([vtube]),
      applied to the line's variable;
      at a neutral code, it is a neutral composition, as Reduction.v
      leaves it (NormalForms.v's [ne] at [com (TEl e)]), reflected at
      the decoding at the target, where the code line may read a code.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.Domain, CartesianUniverses.Abstraction,
    CartesianUniverses.Typing,
    CartesianInterval.FacesCanon, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import FacesCanon Decision.
From Loquat.CartesianUniverses Require Import Typing.
From Loquat.CartesianUniverses Require Export Domain Abstraction.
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

(** The chain of the types [rb e] at the faces [es], C3's: a Glue type
    over [bool] along each face, with [rb e] for its [T]; [None] when
    one of them is. It stands for a system of types, which C4's syntax
    lacks, in a Glue type read back off its cofibration. *)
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
      | fst t => let a := eval n t rho delta in fun sigma => vfst n (a sigma)
      | snd t =>
          let a := eval n t rho delta in
          fun sigma => vsnd n (a sigma) (vshift sigma (fun s => vfst n (a s)))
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
          | TU _ => eval n (com_u r r' a t b) rho delta
          | TEl c =>
              let w := eval n b rho delta in
              fun sigma =>
                let d := dcomp sigma delta in
                let rz := venv dshift (venv sigma rho) in
                let T := eval n t rz (dup d) in
                if dim_eqb (dsubst d r) (dsubst d r') then w sigma
                else if decide [] (csubst d a) then T (dscons (dsubst d r') dvar)
                else
                  vcom_el n (eval n c rz (dup d) dvar) c (venv sigma rho) d (dsubst d r)
                    (dsubst d r') (csubst d a) T (vshift sigma w)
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
      | cU _ j => vcode (TU j) rho delta
      | cbool _ => vcode TBool rho delta
      | cs1 _ => vcode TS1 rho delta
      | cpi a b => vcode (TPi (TEl a) (TEl b)) rho delta
      | csigma a b => vcode (TSigma (TEl a) (TEl b)) rho delta
      | cpath a a0 a1 => vcode (TPath (TEl a) a0 a1) rho delta
      | cglue c t f b =>
          let w := eval n t rho delta in
          fun sigma =>
            if decide [] (csubst (dcomp sigma delta) c) then w sigma
            else vcode (TGlue c (TEl t) f (TEl b)) rho delta sigma
      | clift a => let w := eval n a rho delta in fun sigma => rlift (w sigma)
      end
  end

(** A composition at [TEl c], stuck neither by its direction nor by its
    cofibration, with [ca] the reading of the code line [c] at the
    stage that extends [d] by the direction's variable [0], [T] the
    tube there and [w] the base. At a code, the composition at the
    abstraction of its decoding [A] (Abstraction.v's [ty_abs]), whose
    dimensions are read at the current stage and whose term parts,
    evaluated under the code's environment at the stages of the line,
    value its slots as the paths [vtube] of their values; the tube and
    the base are variables valued by the tube, as a path, and the
    base. At a neutral code, a neutral composition, with
    its tube read at the faces of [a] and its base at [r], reflected at
    the decoding at [r'], which may be a code's, as [vif] reflects at
    its motive. *)
with vcom_el (n : nat) (ca : rd) (c : tm) (rho : nat -> val) (d : stage) (r r' : dim)
  (a : cof) (T w : val) {struct n} : rd :=
  match n with
  | 0 => RBot
  | S n =>
      match ca with
      | RCode A rho' delta' =>
          eval n (com (ty_abs [] 2 (ty_dsubst delta' A)) r r' a (papp (var 1) (dvar 0)) (var 0))
            (econs w (econs (vtube T)
               (fun j => vtube (eval n (nth j (ty_parts [] (ty_dsubst delta' A)) abort) rho' dvar))))
            dvar dvar
      | RNf e =>
          let F := faces a in
          match rsys F (fun e' => readback n (TEl c) (venv (dup (face_mgu e')) (venv dshift rho))
                                   (dcomp (dup (face_mgu e')) (dup d))
                                   (vshift (dup (face_mgu e')) T)),
                readback n (TEl c) rho (dscons r d) w with
          | Some Ts, Some b => reflect n (TEl c) rho (dscons r' d) (com (TEl (unlift e)) r r' (disj F) Ts b)
          | _, _ => RBot
          end
      | RBot => RBot
      | _ => RNf abort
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
        then vapp n (vfst n (wf sigma)) (vshift sigma g)
        else vunglue n (g sigma)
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
          | Some u => reflect n B (econs a rho) delta (app e u)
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
          | dvar j => reflect n A rho (dscons (dvar j) delta) (papp e (dvar j))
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
          | Some C', Some v1, Some v2 => reflect n C (econs b rho) delta (tif C' e v1 v2)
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
          | Some C', Some b', Some l' => reflect n C (econs x rho) delta (s1ind C' b' l' e)
          | _, _, _ => RBot
          end
      | RBot => RBot
      | _ => RNf abort
      end
  end

(** * Reflection and projections *)

(** A neutral [e] read at the type [A], under [ρ] and [δ]: at [bool],
    the circle and a universe as a normal form; at a Glue type whose
    cofibration holds at [δ], at the type's [T]; at [TEl c], at the
    decoding of [c]'s reading, or as a normal form where [c] reads as
    a neutral code; elsewhere lazily. *)
with reflect (n : nat) (A : ty) (rho : nat -> val) (delta : stage) (e : tm) {struct n} : rd :=
  match n with
  | 0 => RBot
  | S n =>
      match A with
      | TBool | TS1 | TU _ => RNf e
      | TGlue a T _ _ =>
          if decide [] (csubst delta a) then reflect n T rho delta e else RNe A rho delta e
      | TEl c =>
          match eval n c rho delta dvar with
          | RCode A' rho' delta' => reflect n A' rho' delta' e
          | RNf _ => RNf e
          | RBot => RBot
          | _ => RNf abort
          end
      | _ => RNe A rho delta e
      end
  end

with vfst (n : nat) (a : rd) {struct n} : rd :=
  match n with
  | 0 => RBot
  | S n =>
      match a with
      | RPair b _ => b
      | RNe (TSigma A _) rho delta e => reflect n A rho delta (fst e)
      | RBot => RBot
      | _ => RNf abort
      end
  end

(** The second projection of a neutral pair is reflected at the
    family's instance at its first projection [x], as in C3. *)
with vsnd (n : nat) (a : rd) (x : val) {struct n} : rd :=
  match n with
  | 0 => RBot
  | S n =>
      match a with
      | RPair _ c => c
      | RNe (TSigma A B) rho delta e => reflect n B (econs x rho) delta (snd e)
      | RBot => RBot
      | _ => RNf abort
      end
  end

(** [unglue] off the cofibration of the Glue type, as C3's Domain.v
    reads it. *)
with vunglue (n : nat) (a : rd) {struct n} : rd :=
  match n with
  | 0 => RBot
  | S n =>
      match a with
      | RGlue b => b
      | RNe (TGlue c _ _ B) rho delta e =>
          reflect n B rho delta (unglue (ccanon (csubst delta c)) abort e)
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
          let x := fun sigma =>
            reflect n A (venv sigma (renv S rho)) (dcomp sigma delta) (tm_dsubst sigma (var 0)) in
          match readback n B (econs x (renv S rho)) delta
                  (fun sigma => vapp n (rd_ren S (v sigma)) (vshift sigma x)) with
          | Some t => Some (lam t)
          | None => None
          end
      | TSigma A B =>
          let a := fun sigma => vfst n (v sigma) in
          match readback n A rho delta a,
                readback n B (econs a rho) delta (fun sigma => vsnd n (v sigma) (vshift sigma a)) with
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
      | TU l =>
          match v dvar with
          | RCode A rho' delta' => readback_code n l A rho' delta'
          | RNf e => Some (pushlift e)
          | RBot => None
          | _ => Some abort
          end
      | TEl c =>
          match eval n c rho delta dvar with
          | RCode A rho' delta' => readback n A rho' delta' v
          | RNf _ => rnfo (v dvar)
          | RBot => None
          | _ => Some abort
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
                readback_ty n B
                  (econs (fun sigma => reflect n A (venv sigma (renv S rho)) (dcomp sigma delta)
                                         (tm_dsubst sigma (var 0)))
                     (renv S rho))
                  delta with
          | Some A', Some B' => Some (TPi A' B')
          | _, _ => None
          end
      | TSigma A B =>
          match readback_ty n A rho delta,
                readback_ty n B
                  (econs (fun sigma => reflect n A (venv sigma (renv S rho)) (dcomp sigma delta)
                                         (tm_dsubst sigma (var 0)))
                     (renv S rho))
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
      | TU l => Some (TU l)
      | TEl c =>
          match eval n c rho delta dvar with
          | RCode A rho' delta' => readback_ty n A rho' delta'
          | RNf e => Some (TEl (unlift e))
          | RBot => None
          | _ => Some (TEl abort)
          end
      end
  end

(** The code at the level [l] whose decoding is [A] under [ρ] and [δ]:
    each type former's code, with the codes of its parts; a Glue
    type's, as C3 reads Glue types back, as its part's code where its
    cofibration holds, and off it with its cofibration written by its
    faces, and its part and its equivalence as systems at them; and at
    [TEl c], [c]'s value read back in the universe. *)
with readback_code (n : nat) (l : nat) (A : ty) (rho : nat -> val) (delta : stage)
  {struct n} : option tm :=
  match n with
  | 0 => None
  | S n =>
      match A with
      | TBool => Some (cbool l)
      | TS1 => Some (cs1 l)
      | TU j => Some (cU l j)
      | TPi A B =>
          match readback_code n l A rho delta,
                readback_code n l B
                  (econs (fun sigma => reflect n A (venv sigma (renv S rho)) (dcomp sigma delta)
                                         (tm_dsubst sigma (var 0)))
                     (renv S rho))
                  delta with
          | Some a, Some b => Some (cpi a b)
          | _, _ => None
          end
      | TSigma A B =>
          match readback_code n l A rho delta,
                readback_code n l B
                  (econs (fun sigma => reflect n A (venv sigma (renv S rho)) (dcomp sigma delta)
                                         (tm_dsubst sigma (var 0)))
                     (renv S rho))
                  delta with
          | Some a, Some b => Some (csigma a b)
          | _, _ => None
          end
      | TPath A a0 a1 =>
          match readback_code n l A (venv dshift rho) (dscons (dvar 0) (dcomp dshift delta)),
                readback n A rho (dscons d0 delta) (eval n a0 rho delta),
                readback n A rho (dscons d1 delta) (eval n a1 rho delta) with
          | Some a, Some t0, Some t1 => Some (cpath a t0 t1)
          | _, _, _ => None
          end
      | TGlue c T f B =>
          if decide [] (csubst delta c) then readback_code n l T rho delta
          else
            let F := faces (csubst delta c) in
            match rbsys (fun e => readback_code n l T (venv (face_mgu e) rho)
                                   (dcomp (face_mgu e) delta)) F,
                  rbsys (fun e => readback n (equiv T B) (venv (face_mgu e) rho)
                                   (dcomp (face_mgu e) delta)
                                   (eval n f (venv (face_mgu e) rho) (dcomp (face_mgu e) delta))) F,
                  readback_code n l B rho delta with
            | Some t, Some f', Some b => Some (cglue (ccanon (csubst delta c)) t f' b)
            | _, _, _ => None
            end
      | TEl c => readback n (TU l) rho delta (eval n c rho delta)
      end
  end.

(** A neutral read at every stage: at the stage [σ], [e]'s dimensions
    are substituted by [σ]. *)
Definition vreflect (n : nat) (A : ty) (rho : nat -> val) (delta : stage) (e : tm) : val :=
  fun sigma => reflect n A (venv sigma rho) (dcomp sigma delta) (tm_dsubst sigma e).

(** The environment of a context, whose variable [k] is the neutral
    [var (ξ k)] reflected at its type. *)
Fixpoint env (n : nat) (Gamma : list ty) (xi : nat -> nat) : nat -> val :=
  match Gamma with
  | [] => fun k _ => RNf (var (xi k))
  | A :: Gamma =>
      let rho := env n Gamma (fun k => xi (S k)) in
      econs (vreflect n A rho dvar (var (xi 0))) rho
  end.

(** * The normalization function *)

(** [None] when the fuel [n] does not suffice. *)
Definition norm (n : nat) (Gamma : list ty) (A : ty) (t : tm) : option tm :=
  let rho := env n Gamma (fun k => k) in
  readback n A rho dvar (eval n t rho dvar).

Definition normty (n : nat) (Gamma : list ty) (A : ty) : option ty :=
  readback_ty n A (env n Gamma (fun k => k)) dvar.
