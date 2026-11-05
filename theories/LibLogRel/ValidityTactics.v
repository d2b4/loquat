(** A tactic for validity, for the systems built from LogRel-Coq that
    have Σ and identity types, generic over the terms: it closes a goal
    of valid context, type or term equality from the validity
    hypotheses, by the PER tactic and irrelevance.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/ValidityTactics.v at commit 9ca549d, up to its
    module Examples; the examples are in LibLogRel.ValidityTacticsMore.
    Moved here from the copies of Validity/ValidityTactics.v in
    MLTTSigmaId and MLTTSigmaId_WeakJ, with the terms made a parameter
    and the term formers found by instance resolution. The packed
    validity's instances are local here, as the library's instances of
    validity are, and each system declares its own, which the tactic
    resolves where it runs; the tactics are defined after the section.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, LibLogRel.Tactics, LibLogRel.TermFormers,
    LibLogRel.TermFormerLaws, LibLogRel.JudgmentNotations,
    LibLogRel.GenericJudgments, LibLogRel.GenericProperties, the property
    classes of LibLogRel.TypingBaseProperties,
    LibLogRel.ConvTypeBaseProperties, LibLogRel.ConvTermBaseProperties,
    LibLogRel.ConvNeuBaseProperties, LibLogRel.RedTypeProperties,
    LibLogRel.RedTermBaseProperties, LibLogRel.SigIdTypingProperties,
    LibLogRel.SigIdConvTermProperties and LibLogRel.SigIdRedTermProperties,
    LibLogRel.SigIdGenericConsequences, LibLogRel.GenericDeterminism,
    LibLogRel.NotationsLogRel, LibLogRel.LogRelPrelude, .LogRelUniverse,
    .LogRelNe, .LogRelPoly, .LogRelPi, .LogRelNat, .LogRelEmpty, .LogRelSig,
    .LogRelId, .LogRelDef, .LogRelHelper, .LogRelHelperId, .LogRelInduction,
    LibLogRel.LogRelWhRedTy, LibLogRel.LogRelWhRedTyHelper,
    LibLogRel.LogRelWhRedTm, LibLogRel.LogRelWhRedTmHelper,
    LibLogRel.LogRelEscape, LibLogRel.LogRelInversion, LibLogRel.LogRelFold,
    LibLogRel.LogRelIrrelevanceSigId, LibLogRel.LogRelIrrelevance,
    LibLogRel.LogRelSymmetryLemmas, LibLogRel.LogRelSymmetry,
    LibLogRel.LogRelTransitivityLemmas,
    LibLogRel.LogRelTransitivityLemmasSigId, LibLogRel.LogRelTransitivity,
    LibLogRel.PackedPER, LibLogRel.LogRelTransitivityConsequences,
    LibLogRel.ValidityDef, LibLogRel.ValidityInduction,
    LibLogRel.ValidityIrrelevance,
    LibLogRel.ValidityIrrelevancePER, LibLogRel.PERTacticsUF,
    LibLogRel.PERTactics, LibLogRel.Syntax.RenamingLaws,
    LibLogRel.Syntax.SubstitutionLaws, LibLogRel.Syntax.RawWeakening,
    LibLogRel.Syntax.WellWeakening, LibLogRel.Syntax.WeakeningSubstLemmas,
    LibLogRel.AutoSubst, Equations, Stdlib, Ltac2 (shipped
    with rocq-core).

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Ltac2 Require Import Ltac2 Printf.
From Stdlib Require Import CRelationClasses.
(** Loaded for the rewriting schemes of eq that they declare, which
    subst would otherwise declare inside the polymorphic section below,
    where it cannot. *)
From Stdlib Require EqdepFacts.
From Equations.Prop Require EqDecInstances.
From Loquat.LibLogRel Require Import Utils Tactics TermFormers TermFormerLaws
  JudgmentNotations GenericJudgments GenericProperties TypingBaseProperties
  ConvTypeBaseProperties ConvTermBaseProperties ConvNeuBaseProperties
  RedTypeProperties RedTermBaseProperties SigIdTypingProperties
  SigIdConvTermProperties SigIdRedTermProperties SigIdGenericConsequences
  GenericDeterminism NotationsLogRel LogRelPrelude LogRelUniverse LogRelNe
  LogRelPoly LogRelPi LogRelNat LogRelEmpty LogRelSig LogRelId LogRelDef
  LogRelHelper LogRelHelperId LogRelInduction LogRelWhRedTy
  LogRelWhRedTyHelper LogRelWhRedTm LogRelWhRedTmHelper LogRelEscape
  LogRelInversion LogRelFold LogRelIrrelevanceSigId LogRelIrrelevance
  LogRelSymmetryLemmas LogRelSymmetry LogRelTransitivityLemmas
  LogRelTransitivityLemmasSigId LogRelTransitivity PackedPER
  LogRelTransitivityConsequences ValidityDef ValidityInduction ValidityIrrelevance
  ValidityIrrelevancePER PERTacticsUF PERTactics.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws RawWeakening
  WellWeakening WeakeningSubstLemmas.

From Equations Require Import Equations.

Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section ValidityTactics.
Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    {isPosType whnf whne : term -> Type}
    {red : term -> term -> Set} {elimSuccHypTy : term -> term}
    `{U : HasU term} `{isType : HasIsType term} `{Rel : HasRel term}
    `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    `{Nat : HasNat term} `{Zero : HasZero term} `{Succ : HasSucc term}
    `{NatElim : HasNatElim term} `{Empty : HasEmpty term}
    `{EmptyElim : HasEmptyElim term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{IdElim : HasIdElim term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WhTypeLaws isType isPosType whne}
    `{!WhRedLaws isType whnf whne red}
    `{!WhTermLaws whnf}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!WfTypeBaseProperties (term := term) (ta := ta)}
    `{!WfTypeUnivProperties (term := term) (U := U) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
    `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
    `{!RedTypeTermProperties (term := term) (U := U) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!TypingProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypingUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermProperties (term := term) (isPosType := isPosType) (ta := ta)}
    `{!ConvTermUnivProperties (term := term) (U := U) (ta := ta)}
    `{!RedTermProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypeHeadLaws isType whne}
    `{!TermFormerLaws whne}
    {EqDecT : EqDec term}.

  #[local] Existing Instance perLRTy.
  #[local] Existing Instance perLRTm.
  #[local] Existing Instance ValidityIrrelevancePER.perValid.
  #[local] Existing Instance ValidityIrrelevancePER.iperValidTy.

Definition packed_valid_ty l :=
  packed_ciper (VAdequate VR) (fun Γ Γ' VΓ => typeValidity Γ Γ' VΓ l).

#[local] Instance packed_valid_tyPER l : PER (packed_valid_ty l) :=
  packed_ciper_per.

Definition mkVty {l Γ Γ' A A'} {VΓ : [||-v Γ ≅ Γ']} (VA : [_ ||-v<l> A ≅ A' | VΓ]) :
  packed_valid_ty l (& Γ, A)  (& Γ', A') := (& VΓ ; VA ).


Definition packed_valid_tm l :=
  packed_ciper (packed_valid_ty l) (fun _ _ VΓA t u => [_ ||-v<l> t ≅ u : _ | dfst VΓA | dsnd VΓA]).

#[local] Instance iperValidTm l :
  IPER (packed_valid_ty l) (fun _ => term) (fun _ _ VΓA t u => [_ ||-v<l> t ≅ u : _ | dfst VΓA | dsnd VΓA]).
Proof.
  constructor.
  - intros; now eapply symValidTm.
  - intros; now eapply transValidTm.
Defined. (* data: a witness in Type; matches and projections on it reduce *)

#[local] Instance packed_valid_tmPER l : PER (packed_valid_tm l) :=
  packed_ciper_per.

Definition mkVtm {l Γ Γ' A A' t t'} {VΓ : [||-v Γ ≅ Γ']} {VA : [_ ||-v<l> A ≅ A' | VΓ]} (Vt : [_ ||-v<l> t ≅ t' : _ | VΓ | VA]) :
  packed_valid_tm l (&(& Γ, A), t) (&(& Γ', A'), t') := (& mkVty VA; Vt ).

Definition ureflValidTy {Γ Γ' l A B} {VΓ : [||-v Γ ≅ Γ']} (VΓ' := urefl VΓ) :
  [Γ ||-v<l> A ≅ B | VΓ] -> [_ ||-v<l> B ≅ B | VΓ'].
Proof. apply ValidityIrrelevance.ureflValidTy. Defined. (* data: a witness in Type; matches and projections on it reduce *)

End ValidityTactics.

Ltac2 mkvty c := preterm:(mkVty $preterm:c).
Ltac2 mkvtm c := preterm:(mkVtm $preterm:c).
Ltac2 pair a b := constr:((& $a, $b)).


Ltac2 pose_proof c :=
  let h := Fresh.in_goal @pprf in
  Std.assert (Std.AssertValue h c);
  Control.hyp h.


Ltac2 valid_ctx_matcher ty pfopt :=
  lazy_match! ty with
  | VAdequate VR ?g ?g' => Some (g, g'), pfopt
  | typeValidity ?g ?g' (VAd.pack ?vg) _ _ _ => Some (g, g'), Some vg
  | termEqValidity ?g ?g' _ _ _ ?vg _ _ _ => Some (g, g'), Some vg
  | _ => None, None
  end.

Ltac2 valid_ctx_rel h c :=
  match valid_ctx_matcher c (Some (Control.hyp h)) with
  | Some (g, g'), Some vg => [g,g',preterm:($vg)]
  | _, _ => []
  end.

Ltac2 valid_ty_matcher ty pfopt :=
  lazy_match! ty with
  | typeValidity ?g ?g' (VAd.pack ?vg) ?l ?a ?a' => Some (g, g', vg, a, a', l), pfopt
  | termEqValidity ?g ?g' ?l ?a ?a' ?vg ?va _ _ => Some (g, g', vg, a, a', l), Some va
  | _ => None, None
  end.

Ltac2 valid_ty_rel st h c :=
  match valid_ty_matcher c (Some (Control.hyp h)) with
  | Some (g, _g', vg, a, a', _l), Some va =>
    let (g0, wgg0) := Option.get (PER.repr st g) in
    let va0 := mkvty preterm:(let wgg0 := $preterm:wgg0 in irrValidTy (VΓ0:=$vg) (VΓ1:=urefl wgg0) wgg0 $va) in
    [pair g0 a, pair g0 a',  va0 ]
  | _, _ => []
  end.


Ltac2 valid_tm_matcher ty pfopt :=
  lazy_match! ty with
  | termEqValidity ?g ?g' ?_l ?a ?a' ?_vg ?va ?t ?t' => Some (pair g a, pair g' a', mkvty preterm:($va), t, t'), pfopt
  | _ => None, None
  end.

Ltac2 valid_tm_rel st h c :=
  lazy_match! c with
  | termEqValidity ?g ?_g' ?_l ?a ?_a' ?_vg ?va ?t ?t' =>
    let h := Control.hyp h in
    let (g0, wgg0) := Option.get_bt (PER.repr st g) in
    (* let va0 := mkvty constr:(irrValidTy (VΓ0:=$vg) (VΓ1:=urefl $wgg0) $wgg0 $va) in *)
    let (ga0, waa0) := Option.get_bt (PER.repr st (pair g0 a)) in
    let vt0 := mkvtm preterm:(
      let wgg0 := $preterm:wgg0 in
      let vaa0 := convValidTy' _ wgg0 (dsnd $preterm:waa0) in
      irrValidTm wgg0 $va (ureflValidTy vaa0) vaa0 $h)
    in
    [pair ga0 t, pair ga0 t', vt0]
  | _ => []
  end.

Ltac2 fail s := Control.throw (Tactic_failure (Some (Message.of_string s))).

Ltac2 solve_ctx st g g' :=
  let witness := match Constr.is_evar g, Constr.is_evar g' with
    | true, true => fail "Only evars"
    | true, false => Std.unify g g' ; PER.qrefl st g'
    | false, true => Std.unify g g' ; PER.qrefl st g
    | false, false => PER.get_witness_cstr st (g, g')
  end in
  match witness with
  | Some w =>
    (* Control.time (Some "pretype:") (fun () =>  *)
      Control.refine (fun _ => Constr.pretype w)
    (* ) *)
  | None => fail "Contexts are not convertibles"
  end.

Ltac2 solve_ty st g g' vg _l a a' :=
  match Constr.is_evar g, Constr.is_evar g' with
    | true, true => fail "Only evars (context)"
    | true, false => Std.unify g g'
    | false, true => Std.unify g g'
    | false, false => ()
  end ;
  let (g0, wgg0) := Option.get (PER.repr st g) in
  let witness := match Constr.is_evar a, Constr.is_evar a' with
    | true, true => fail "Only evars (types)"
    | true, false => Std.unify a a' ; PER.qrefl st (pair g0 a')
    | false, true => Std.unify a a' ; PER.qrefl st (pair g0 a)
    | false, false => PER.get_witness_cstr st (pair g0 a, pair g0 a')
  end in
  match witness with
  | Some w =>
    (* Control.time (Some "pretype:") (fun () => *)
      let wgg0 := pose_proof (Constr.pretype wgg0) in
      let w := pose_proof (Constr.pretype w) in
      Control.refine (fun _ => constr:(irrValidTy (VΓ1:=$vg) (symmetry $wgg0) (dsnd $w)))
    (* ) *)
  | None => fail "Types are not convertibles"
  end.

Ltac2 solve_tm st g g' vg a a' va _l t t' :=
  match Constr.is_evar g, Constr.is_evar g' with
    | true, true => fail "Only evars (context)"
    | true, false => Std.unify g g'
    | false, true => Std.unify g g'
    | false, false => ()
  end ;
  let (g0, wgg0) := Option.get (PER.repr st g) in
  match Constr.is_evar a, Constr.is_evar a' with
    | true, true => fail "Only evars (types)"
    | true, false => Std.unify a a'
    | false, true => Std.unify a a'
    | false, false => ()
  end ;
  let (ga0, waa0) := Option.get (PER.repr st (pair g0 a)) in
  let witness := match Constr.is_evar t, Constr.is_evar t' with
    | true, true => fail "Only evars (types)"
    | true, false => Std.unify t t' ; PER.qrefl st (pair ga0 t')
    | false, true => Std.unify t t' ; PER.qrefl st (pair ga0 t)
    | false, false => PER.get_witness_cstr st (pair ga0 t, pair ga0 t')
  end in
  match witness with
  | Some w =>
    (* Control.time (Some "pretype:") (fun () => *)
      let wgg0 := pose_proof (Constr.pretype wgg0) in
      let waa0 := pose_proof (Constr.pretype waa0) in
      let va0a := pose_proof constr:(convValidTy _ (symmetry $wgg0) (dsnd (symmetry $waa0))) in
      let w := pose_proof (Constr.pretype w) in
      Control.refine (fun _ => constr:(irrValidTm (VΓ1:=$vg) (symmetry $wgg0) _ $va $va0a (dsnd $w)))
    (* ) *)
  | None => fail "Terms are not convertibles"
  end.

Ltac2 solve_any get_st g :=
  lazy_match! g with
  | VAdequate VR ?g ?g' =>
    let st := get_st () in
    solve_ctx st g g'
    (* Control.time (Some "solveCtx:") (fun () => solve_ctx st g g') *)
  | typeValidity ?g ?g' (VAd.pack ?vg) ?l ?a ?a' =>
    let st := get_st () in
    solve_ty st g g' vg l a a'
    (* Control.time (Some "solveTy:") (fun () => solve_ty st g g' vg l a a') *)
  | termEqValidity ?g ?g' ?l ?a ?a' ?vg ?va ?t ?t' =>
    let st := get_st () in
    solve_tm st g g' vg a a' va l t t'
    (* Control.time (Some "solveTm:") (fun () => solve_tm st g g' vg a a' va l t t') *)
  | _ => fail "Term does not match"
  end.

Ltac2 init n :=
  let st := PER.make n in
  List.iter (PER.add_rel st valid_ctx_rel) (Control.hyps ());
  List.iter (PER.add_rel st (valid_ty_rel st)) (Control.hyps ()) ;
  List.iter (PER.add_rel st (valid_tm_rel st)) (Control.hyps ()) ; st.
  (* Control.time (Some "Init stage 1:") (fun () => List.iter (PER.add_rel st valid_ctx_rel) (Control.hyps ()));
  Control.time (Some "Init stage 2:") (fun () => List.iter (PER.add_rel st (valid_ty_rel st)) (Control.hyps ())) ;
  Control.time (Some "Init stage 3:") (fun () => List.iter (PER.add_rel st (valid_tm_rel st)) (Control.hyps ())) ; st. *)

Ltac2 irrValid () :=
  solve_any (fun () => init 42) (Control.goal ()).

Ltac irrValid := ltac2:(Control.enter irrValid).
