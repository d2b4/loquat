(** A tactic for the MLTT core that closes a goal relating two terms by
    a partial equivalence, chaining symmetry and transitivity through
    the hypotheses with a union-find structure.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/PERTactics.v at commit 9ca549d, its module PER; the rest is
    in LibLogRel.PERTacticsUF.

    System: LibLogRel. Layer: specification.
    Dependencies: LibLogRel.Utils, LibLogRel.PERTacticsUF, Stdlib, Ltac2
    (shipped with rocq-core).

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils.
From Ltac2 Require Import Ltac2 Printf.
From Ltac2 Require FMap FSet Constr.
Import FSet.Tags.
From Loquat.LibLogRel Require Import PERTacticsUF.

Module PER.

Ltac2 lrfl c := preterm:(lrefl $preterm:c).
Ltac2 urfl c := preterm:(urefl $preterm:c).
Ltac2 trans c1 c2 := preterm:(transitivity $preterm:c1 $preterm:c2).
Ltac2 symm c := preterm:(symmetry $preterm:c).

Ltac2 Type st := {
  mutable pts_id_bimap : (ident, UF.elt) BiMap.t ;
  mutable id_qrefl : (ident, preterm) FMap.t ;
  mutable id_to_wits : (UF.witness, preterm) FMap.t ;
  st : UF.st ;
}.

Ltac2 id_of_pt (x : st) (h : ident) : UF.elt :=
  BiMap.assoc_dflt Ident.equal (-1) h (x.(pts_id_bimap)).

Ltac2 pt_of_id (x : st) (pt : UF.elt) : ident :=
  BiMap.assoc_inv_dflt Int.equal (@foo) pt (x.(pts_id_bimap)).

(* Ltac2 qrefl_of_id (x : st) (i : ident) : preterm :=
  Option.get (FMap.find_opt i (x.(id_qrefl))). *)

Ltac2 witness_of_id (x : st) (i : UF.witness) : preterm :=
  Option.get (FMap.find_opt i (x.(id_to_wits))).

Ltac2 make n := {
  pts_id_bimap := BiMap.empty ;
  id_qrefl := FMap.empty FSet.Tags.ident_tag ;
  id_to_wits := FMap.empty FSet.Tags.int_tag ;
  st := UF.make n ;
}.

Ltac2 add_pt (x : st) (h : ident) : unit :=
  if BiMap.mem Ident.equal h (x.(pts_id_bimap)) then ()
  else x.(pts_id_bimap) := BiMap.push h (UF.add (x.(st))) (x.(pts_id_bimap)).

Ltac2 get_pt_cstr (x : st) (c : constr) : ident option :=
  (* shortcut the case where c = Var h ? *)
  mem_unif c (BiMap.domain (x.(pts_id_bimap))).

Ltac2 add_pt_cstr (x : st) (c : constr) : ident :=
  match get_pt_cstr x c with
  | Some h => h
  | None =>
    let h := ident_of_constr c in
    add_pt x h;
    h
  end.

Ltac2 add_qrefl (x : st) (h : ident) (pf : preterm) :=
  if FMap.mem h (x.(id_qrefl)) then () else x.(id_qrefl) := FMap.add h pf (x.(id_qrefl)).

Ltac2 add_witness (x : st) c1 c2 pf :=
  let h1 := add_pt_cstr x c1 in
  let h2 := add_pt_cstr x c2 in
  let k1 := id_of_pt x h1 in
  let k2 := id_of_pt x h2 in
  add_qrefl x h1 (lrfl pf) ;
  add_qrefl x h2 (urfl pf) ;
  match UF.unify (x.(st)) k1 k2 with
  | None => ()
  | Some n =>
    x.(id_to_wits) := FMap.add n pf (x.(id_to_wits))
  end.

Ltac2 build_witness (x : st) h l :=
  let map i :=
    if Int.le i 0
    then symm (witness_of_id x (Int.neg i))
    else witness_of_id x i
  in
  (* printf "building witness from %t" (Control.hyp h) ; *)
  match List.map map l with
  | [] => default_panic "build_witness/qrefl" (FMap.find_opt h (x.(id_qrefl)))
  | [c] => c
  | c :: cs => List.fold_left (fun c1 c2 => trans c2 c1) c cs
  end.

Ltac2 equiv (x : st) cx cy :=
  Option.default false
    (Option.bind (get_pt_cstr x cx) (fun hx =>
      Option.bind (get_pt_cstr x cy) (fun hy =>
        Option.map (fun _ => true)
           (UF.conv (x.(st)) (id_of_pt x hx) (id_of_pt x hy))))).

Ltac2 get_witness (x : st) h1 h2 :=
  match BiMap.assoc Ident.equal h1 (x.(pts_id_bimap)),
    BiMap.assoc Ident.equal h2 (x.(pts_id_bimap)) with
  | Some k1, Some k2 =>
    let postprocess w := (* Constr.pretype *) (build_witness x h1 w) in
    Option.map postprocess (UF.conv (x.(st)) k1 k2)
    (* Option.map postprocess (Control.time (Some "Conv:") (fun () => UF.conv (x.(st)) k1 k2)) *)
  | _, _ => None
  end.

Ltac2 get_witness_cstr st (cx, cy) :=
  Option.bind (get_pt_cstr st cx) (fun hx =>
    Option.bind (get_pt_cstr st cy) (fun hy =>
      get_witness st hx hy)).

Ltac2 repr (x : st) (c : constr) : (constr * preterm) option :=
  Option.bind (get_pt_cstr x c) (fun h =>
    let (hr, w) := UF.root (x.(st)) (id_of_pt x h) in
    Some (Control.hyp (pt_of_id x hr), build_witness x h w)).

Ltac2 qrefl st (c : constr) :=
  (* Option.map Constr.pretype *) (Option.bind (get_pt_cstr st c) (fun i =>
    FMap.find_opt i (st.(id_qrefl)))).

Ltac2 add_rel (st : st) (f : ident  -> constr -> (constr * constr * preterm) list)  (hyp : ident * constr option * constr) : unit :=
  let (hpf, _, c) := hyp in
  List.iter (fun (a,b, pf) => add_witness st a b pf) (f hpf c).

Ltac2 init_with extractor (n : int) : constr * constr -> constr option :=
  let st := make n in
  List.iter (add_rel st extractor) (Control.hyps ()) ;
  fun cs => Option.map Constr.pretype (get_witness_cstr st cs).

Ltac2 solve_with extractor matcher n :=
  let solver := init_with extractor n in
  match matcher (Control.goal ()) with
  | None => Control.throw (Tactic_failure (Some (fprintf "Goal does not match.")))
  | Some (cx, cy) =>
    match solver (cx, cy) with
    | None => Control.throw (Tactic_failure (Some (fprintf "No equivalence found between %t and %t." cx cy)))
    | Some w => Control.refine (fun _ => w)
    end
  end.

Ltac2 lift_matcher matcher h c :=
  match matcher c with | None => [] | Some (cx, cy) => [cx, cy, let c := Control.hyp h in preterm:($c)] end.

Ltac2 solve0 n :=
  match! goal with
  | [|- ?r _ _ ] =>
    let matchr := match_rel (fun cx cy => open_constr:($r $cx $cy)) in
    solve_with (lift_matcher matchr) matchr n
  end.

Ltac2 solve1 extractor n :=
  match! goal with
  | [|- ?r _ _ ] =>
    let matchr := match_rel (fun cx cy => open_constr:($r $cx $cy)) in
    solve_with extractor matchr n
  end.

Module Notations.
  Ltac2 Notation "per" "with" extractor(tactic(6)) :=
    solve1 extractor 5.
  Ltac2 Notation "per" := solve0 5.
End Notations.

End PER.
