(** The domain of normalization by evaluation for C5: C4's readings of
    terms at one stage, with those of sums and identity types.

    Source: Written here, following C4's Domain.v (CartesianUniverses),
    whose readings and departures this file keeps. Departures for C5:
    - Natural numbers are read as normal forms ([RNf]), as booleans are,
      so that a stuck composition at [nat] is a normal form.
    - An injection is read as [RInl] or [RInr]; a neutral at a sum is
      [RNe], which holds the sum's summands, since [sumrec] does not
      name them and its branches bind a variable of those types.
    - An element of an identity type is read as [RIdPair], its
      cofibration at the stage and its path; a neutral is [RNe], which
      holds the type's endpoints, since [idJ] does not name them.
    - The systems of a stuck composition are read over the clauses of
      the normal form of its canonical cofibration (C1a-Conj's
      [ccanon]), since C5's [NormalForms.v] reads them so, and an absurd
      clause holds [abort].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Export Stages.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianInterval_Conj Require Export Faces.
From Loquat.CartesianTarget Require Export Syntax.
Import ListNotations.

(** * Readings *)

Inductive rd : Type :=
| RNf : tm -> rd
| RNe : ty -> (nat -> stage -> rd) -> stage -> tm -> rd
| RLam : tm -> (nat -> stage -> rd) -> stage -> rd
| RPair : rd -> rd -> rd
| RPath : (dim -> rd) -> rd
| RGlue : rd -> rd
| RHcom : dim -> dim -> cof -> (stage -> rd) -> (stage -> rd) -> rd
| RCode : ty -> (nat -> stage -> rd) -> stage -> rd
| RInl : rd -> rd
| RInr : rd -> rd
| RIdPair : cof -> rd -> rd
| RBot : rd.

(** * Values *)

Definition val : Type := stage -> rd.

Definition vshift (tau : stage) (v : val) : val := fun sigma => v (dcomp sigma tau).
Definition venv (tau : stage) (rho : nat -> val) : nat -> val :=
  fun n => vshift tau (rho n).

Definition econs (v : val) (rho : nat -> val) (n : nat) : val :=
  match n with 0 => v | S m => rho m end.

Definition vdummy : val := fun _ => RNf abort.
Definition vbot : val := fun _ => RBot.

(** * Renaming *)

Fixpoint rd_ren (xi : nat -> nat) (a : rd) : rd :=
  match a with
  | RNf t => RNf (tm_ren xi t)
  | RNe A rho delta e => RNe A (fun n sigma => rd_ren xi (rho n sigma)) delta (tm_ren xi e)
  | RLam t rho delta => RLam t (fun n sigma => rd_ren xi (rho n sigma)) delta
  | RPair a b => RPair (rd_ren xi a) (rd_ren xi b)
  | RPath f => RPath (fun r => rd_ren xi (f r))
  | RGlue b => RGlue (rd_ren xi b)
  | RHcom r r' a t u =>
      RHcom r r' a (fun sigma => rd_ren xi (t sigma)) (fun sigma => rd_ren xi (u sigma))
  | RCode A rho delta => RCode A (fun n sigma => rd_ren xi (rho n sigma)) delta
  | RInl a => RInl (rd_ren xi a)
  | RInr a => RInr (rd_ren xi a)
  | RIdPair c a => RIdPair c (rd_ren xi a)
  | RBot => RBot
  end.

Definition vren (xi : nat -> nat) (v : val) : val := fun sigma => rd_ren xi (v sigma).
Definition renv (xi : nat -> nat) (rho : nat -> val) : nat -> val :=
  fun n => vren xi (rho n).

(** * Normal forms and systems *)

(** The normal form of a reading at [bool], [nat] or the empty type,
    [None] out of fuel. *)
Definition rnfo (a : rd) : option tm :=
  match a with
  | RNf t => Some t
  | RBot => None
  | _ => Some abort
  end.

(** The system of the branches [f C], one for each clause: [abort] at an
    absurd clause, as [nfs_absurd] says. *)
Fixpoint rsys (Cs : list (list eqn)) (f : list eqn -> option tm) : option tm :=
  match Cs with
  | [] => Some abort
  | C :: Cs' =>
      match (if clause_ok C then f C else Some abort), rsys Cs' f with
      | Some n, Some T => Some (tsplit (conj C) n (dnf Cs') T)
      | _, _ => None
      end
  end.

(** [p] holds of the branch at every clause that is not absurd. *)
Definition sys_forall (Cs : list (list eqn)) (f : list eqn -> option tm) (p : tm -> bool) : bool :=
  forallb (fun C => if clause_ok C then match f C with Some n => p n | None => false end else true) Cs.

(** A composition whose direction is not trivial and whose cofibration
    does not hold, written as a normal form over the clauses of its
    canonical cofibration. *)
Definition rcom_stuck (A : ty) (r r' : dim) (a : cof) (f : list eqn -> option tm) (b : tm) :
  option tm :=
  match rsys (nf (cshift (ccanon a))) f with
  | Some T => Some (com A r r' (ccanon a) T b)
  | None => None
  end.

Definition opt_rd (o : option tm) : rd :=
  match o with Some t => RNf t | None => RBot end.

(** The canonical cofibration of an element of an identity type, [ctop]
    where it holds, since a cofibration that holds has no faces. *)
Definition cread (a : cof) : cof := if decide [] a then ctop else ccanon a.

(** * Composition at [bool] *)

Definition bool_eqb (c t : tm) : bool :=
  match c, t with
  | ttrue, ttrue | tfalse, tfalse => true
  | _, _ => false
  end.

Definition rstuck (r r' : dim) (a : cof) (t : val) (b : rd) : rd :=
  let Cs := nf (cshift (ccanon a)) in
  let f := fun C => rnfo (t (face_mgu C)) in
  match rnfo b with
  | Some bn =>
      if bool_eqb bn bn && sys_forall Cs f (bool_eqb bn) then RNf bn
      else opt_rd (rcom_stuck TBool r r' a f bn)
  | None => RBot
  end.

(** * Composition at the natural numbers *)

Definition is_zero (t : tm) : bool := match t with tzero => true | _ => false end.
Definition is_succb (t : tm) : bool := match t with tsucc _ => true | _ => false end.

Definition npred (t : tm) : tm := match t with tsucc u => u | _ => abort end.

(** A composition at [nat] over normal forms: [tzero] where its base and
    branches are, a successor of the composition of the predecessors
    where they are successors ([E_com_succ]), and stuck otherwise. *)
Fixpoint rcom_nat (r r' : dim) (a : cof) (f : list eqn -> option tm) (b : tm) : option tm :=
  let Cs := nf (cshift (ccanon a)) in
  match b with
  | tzero =>
      if sys_forall Cs f is_zero then Some tzero else rcom_stuck TNat r r' a f b
  | tsucc b' =>
      if sys_forall Cs f is_succb then
        match rcom_nat r r' a (fun C => option_map npred (f C)) b' with
        | Some u => Some (tsucc u)
        | None => None
        end
      else rcom_stuck TNat r r' a f b
  | _ => rcom_stuck TNat r r' a f b
  end.

Definition rstuck_nat (r r' : dim) (a : cof) (t : val) (b : rd) : rd :=
  match rnfo b with
  | Some bn => opt_rd (rcom_nat r r' a (fun C => rnfo (t (face_mgu C))) bn)
  | None => RBot
  end.

Definition rstuck_empty (r r' : dim) (a : cof) (t : val) (b : rd) : rd :=
  match rnfo b with
  | Some bn => opt_rd (rcom_stuck TEmpty r r' a (fun C => rnfo (t (face_mgu C))) bn)
  | None => RBot
  end.

(** * Constants *)

Definition vvar0 : val := fun _ => RNf (var 0).
Definition vtrue : val := fun _ => RNf ttrue.
Definition vfalse : val := fun _ => RNf tfalse.
Definition vzero : val := fun _ => RNf tzero.
Definition vstar : val := fun _ => RNf tstar.

(** The successor of a reading of a natural number. *)
Definition rsucc (a : rd) : rd :=
  match a with RNf u => RNf (tsucc u) | RBot => RBot | _ => RNf abort end.

(** The predecessor of a value whose reading is a successor. *)
Definition vpred (x : val) : val :=
  fun sigma => match x sigma with RNf (tsucc u) => RNf u | RBot => RBot | _ => RNf abort end.

(** The payload of an injection, at either side. *)
Definition vout (x : val) : val :=
  fun sigma =>
    match x sigma with RInl a | RInr a => a | RBot => RBot | _ => RNf abort end.

(** The path of an element of an identity type. *)
Definition vidpath (x : val) : val :=
  fun sigma => match x sigma with RIdPair _ p => p | RBot => RBot | _ => RNf abort end.

(** Whether a reading is the given head. *)
Definition is_rinl (a : rd) : bool := match a with RInl _ => true | _ => false end.
Definition is_rinr (a : rd) : bool := match a with RInr _ => true | _ => false end.
Definition is_ridpair (a : rd) : bool := match a with RIdPair _ _ => true | _ => false end.

(** The test [p] holds of the tube at every clause that is not absurd. *)
Definition clauses_forall (Cs : list (list eqn)) (T : val) (p : rd -> bool) : bool :=
  forallb (fun C => if clause_ok C then p (T (face_mgu C)) else true) Cs.

(** The cofibration [E_com_id] gives a composition at an identity type,
    [(α ∧ αt⟨r'/z⟩) ∨ (r = r' ∧ αb)], [α] read by the clauses [Cs] of
    its normal form, each lowered past the binder of the direction, and
    [αt] the cofibration of the tube at each. *)
Definition vidcof (r r' : dim) (Cs : list (list eqn)) (T : val) (cb : cof) : cof :=
  fold_right
    (fun C rest =>
       if clause_ok C then
         match T (face_mgu C) with
         | RIdPair c _ =>
             cor (cand (csubst (dscons r' dvar) (conj C))
                    (csubst (dscons (dsubst (face_mgu C) (dsubst dshift r')) dvar) c))
               rest
         | _ => rest
         end
       else rest)
    (cand (ceq r r') cb) Cs.

(** The type and a term of a composition's line, at the stage [d] and
    under two new term variables, the tube and the base of a composition
    of payloads. *)
Definition part_ty (d : stage) (X : ty) : ty :=
  ty_ren (fun k => S (S k)) (ty_dsubst (dup d) X).
Definition part_tm (d : stage) (t : tm) : tm :=
  tm_ren (fun k => S (S k)) (tm_dsubst (dup d) t).

(** * The circle *)

Definition rloop (r : dim) : rd :=
  match r with
  | dvar j => RNf (tloop (dvar j))
  | _ => RNf tbase
  end.

Definition vbase : val := fun _ => RNf tbase.
Definition vloop0 : val := fun sigma => rloop (sigma 0).

Definition vtube (t : val) : val := fun sigma => RPath (fun s => t (dscons s sigma)).

(** * Codes *)

Fixpoint ty_lift (A : ty) : ty :=
  match A with
  | TPi A B => TPi (ty_lift A) (ty_lift B)
  | TSigma A B => TSigma (ty_lift A) (ty_lift B)
  | TPath A a0 a1 => TPath (ty_lift A) a0 a1
  | TGlue a T f B => TGlue a (ty_lift T) f (ty_lift B)
  | TEl a => TEl (clift a)
  | TSum A B => TSum (ty_lift A) (ty_lift B)
  | TId A a0 a1 => TId (ty_lift A) a0 a1
  | A => A
  end.

Lemma ty_ren_lift xi A : ty_ren xi (ty_lift A) = ty_lift (ty_ren xi A).
Proof.
  revert xi; induction A; intros xi; simpl; try reflexivity;
    rewrite ?IHA1, ?IHA2, ?IHA; reflexivity.
Qed.

Lemma ty_dsubst_lift sigma A : ty_dsubst sigma (ty_lift A) = ty_lift (ty_dsubst sigma A).
Proof.
  revert sigma; induction A; intros sigma; simpl; try reflexivity;
    rewrite ?IHA1, ?IHA2, ?IHA; reflexivity.
Qed.

Definition rlift (a : rd) : rd :=
  match a with
  | RCode A rho delta => RCode (ty_lift A) rho delta
  | RNf e => RNf (clift e)
  | a => a
  end.

Definition vcode (A : ty) (rho : nat -> val) (delta : stage) : val :=
  fun sigma => RCode A (venv sigma rho) (dcomp sigma delta).

Fixpoint unlift (e : tm) : tm :=
  match e with
  | clift e => unlift e
  | _ => e
  end.

Fixpoint nflift (t : tm) : tm :=
  match t with
  | cU l j => cU (S l) j
  | cbool l => cbool (S l)
  | cs1 l => cs1 (S l)
  | cnat l => cnat (S l)
  | cempty l => cempty (S l)
  | cunit l => cunit (S l)
  | cpi a b => cpi (nflift a) (nflift b)
  | csigma a b => csigma (nflift a) (nflift b)
  | csum a b => csum (nflift a) (nflift b)
  | cpath a a0 a1 => cpath (nflift a) a0 a1
  | cid a a0 a1 => cid (nflift a) a0 a1
  | cglue c t f b => cglue c (nflift t) f (nflift b)
  | tsplit a t b u => tsplit a (nflift t) b (nflift u)
  | abort => abort
  | t => clift t
  end.

Fixpoint pushlift (e : tm) : tm :=
  match e with
  | clift e => nflift (pushlift e)
  | _ => e
  end.
