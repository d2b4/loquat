(** Ltac2 prerequisites for the PER tactic of the MLTT core: unification
    helpers, association lists in both directions, and a union-find
    structure whose edges carry witnesses.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/PERTactics.v at commit 9ca549d, up to its module PER, which
    is in LibLogRel.PERTactics.

    System: LibLogRel. Layer: specification.
    Dependencies: LibLogRel.Utils, Stdlib, Ltac2 (shipped with rocq-core).

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils.
From Ltac2 Require Import Ltac2 Printf.
From Ltac2 Require FMap FSet Constr.
Import FSet.Tags.

(* Prerequisites *)

Ltac2 array_extend (v : 'a array) (default : 'a) :=
  let old_size := Array.length v in
  let size := Int.add  1 (Int.mul old_size 2) in
  Control.assert_bounds "UFBase.extend" (Int.le old_size size) ;
  let table := Array.make size default in
  Array.lowlevel_blit v 0 table 0 old_size ;
  table.

Ltac2 unif (c : constr) (id : ident) : bool :=
  let c' := Control.hyp id in
  Control.once_plus
    (fun () => Unification.unify_with_full_ts c c' ; true)
    (fun _ => false).

Ltac2 mem_unif (c : constr) (ids : ident list)  : ident option :=
  List.find_opt (unif c) ids.

Ltac2 ident_of_constr (c : constr) : ident :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Var h => h
  | _ =>
    let h := Fresh.in_goal @pt in
    Std.pose (Some h) c ;
    h
  end.

Ltac2 Type exn ::= [Panic(string)].

Ltac2 default_panic (msg : string) (x : 'a option) : 'a :=
  match x with
  | Some a => a
  | None => Control.throw (Panic msg)
  end.

Ltac2 match_rel (r : constr -> constr -> constr) c :=
  Control.once_plus (fun () =>
    let a := open_constr:(_) in
    let b := open_constr:(_) in
    Unification.unify_with_full_ts c (r a b) ;
    Some (a,b))
    (fun _ => None).

Module BiMap.
  Ltac2 Type ('a,'b) t := ('a * 'b) list.

  Ltac2 empty : ('a,'b) t := [].

  Ltac2 assoc (eqa : 'a -> 'a -> bool) (a : 'a) (m : ('a,'b) t) : 'b option :=
    Option.map snd (List.find_opt (fun (a', _) => eqa a a') m).

  Ltac2 assoc_inv (eqb : 'b -> 'b -> bool) (b : 'b) (m : ('a,'b) t) : 'a option :=
    Option.map fst (List.find_opt (fun (_, b') => eqb b b') m).

  Ltac2 assoc_dflt (eqa : 'a -> 'a -> bool) dflt (a : 'a) (m : ('a,'b) t) : 'b :=
    Option.default dflt (assoc eqa a m).

  Ltac2 assoc_inv_dflt (eqb : 'b -> 'b -> bool) dflt (b : 'b) (m : ('a,'b) t) : 'a :=
    Option.default dflt (assoc_inv eqb b m).

  Ltac2 mem (eqa : 'a -> 'a -> bool) (a : 'a) (m : ('a,'b) t) : bool :=
    match (assoc eqa a m) with | Some _ => true | _ => false end.

  Ltac2 mem_inv (eqb : 'b -> 'b -> bool) (b : 'b) (m : ('a,'b) t) : bool :=
    match (assoc_inv eqb b m) with | Some _ => true | _ => false end.

  Ltac2 push (a : 'a) (b : 'b) (m : ('a,'b) t) : ('a,'b) t :=
    (a,b) :: m.

  Ltac2 domain (m : ('a,'b) t) : 'a list := List.map fst m.
  Ltac2 image (m : ('a,'b) t) : 'b list := List.map snd m.

End BiMap.



Module UF.

(* Representation of the elements of the disjoint-union structure
  should always be >= 0, -1 representing an absence of data/root node *)
Ltac2 Type elt := int.

(* Representation of witnesses of relatedness between elements x -> y
  cannot be 0, negative values correspond to the reverse witness y -> x *)
Ltac2 Type witness := int.

Ltac2 Type st := {
    mutable last : int ;
    mutable table : (elt * witness list) array ;
    mutable numwits : int ;
  }.

Ltac2 make (size : int) : st :=
  Control.assert_valid_argument "union find size should be positive" (Int.ge size 0) ;
  { last := 0; numwits := 0; table := Array.make size (-1, []) }.

Ltac2 extend (x : st) : unit :=
  x.(table) := array_extend (x.(table)) (-1, []).

Ltac2 add (x : st) : elt :=
  (if Int.equal (x.(last)) (Array.length (x.(table)))
  then extend x else ()) ;
  let r := x.(last) in
  x.(last) := Int.add r 1 ;
  r.

Ltac2 rec root (x : st) (k : int) : elt * witness list :=
  let (i, wski) := Array.get (x.(table)) k in
  if Int.equal i (-1)
  then
    Control.assert_bounds "BaseUF.root non-empty witness list" (Int.equal (List.length wski) 0) ;
    k, []
  else
    let (r, wsir)  := root x i in
    let b := Int.equal r i in
    let wskr := if b then wski else List.append wsir wski in
    (if b then () else Array.set (x.(table)) k (r, wskr)) ;
    r, wskr.

Ltac2 inverse_path (l : witness list) : witness list :=
  List.rev_map Int.neg l.

Ltac2 unify (x : st) k l : witness option :=
  let (r1, wskr1) := root x k in
  let (r2, wslr2) := root x l in
  if Int.equal r1 r2
  then None
  else
    let wkl := Int.add (x.(numwits)) 1 in
    x.(numwits) := wkl ;
    let wsr1r2 := List.append wslr2 (wkl :: inverse_path wskr1) in
    Array.set (x.(table)) r1 (r2, wsr1r2) ;
    Some wkl.

Ltac2 rec drop_prefix p q :=
  match p, q with
  | x :: xs, y :: ys =>
    if Int.equal x y
    then drop_prefix xs ys
    else (p, q)
  | _, _ => (p, q)
  end.

(*normalizes a path from k -> l given paths k -> r and l -> r *)
Ltac2 normalize_path (wskr : witness list) (wslr : witness list) : witness list :=
  let (wski, wsli) := drop_prefix wskr wslr in
  List.append (inverse_path wsli) wski.

Ltac2 conv (x : st) (k : elt) (l : elt) : witness list option :=
  if Int.equal k l
  then Some []
  else
    let (r1, wskr1) := root x k in
    let (r2, wslr2) := root x l in
    if Int.equal r1 r2
    then Some (normalize_path wskr1 wslr2)
    else None.

End UF.
