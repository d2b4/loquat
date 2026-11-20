(** Stability of the judgments of the feature pilot's product of
    booleans and Π with their codes in the universes under the renaming
    of term variables, given the two facts of well-formed contexts that
    Kan composition's cases take: by induction over the judgments, each
    rule's case taken from its former's renaming module; and weakening
    by a term variable.

    Source: Written here, following C5's [Renaming.v] (CartesianTarget),
    its [judg_ren] and [has_ty_weaken] at these formers. Part (p4) of the
    reuse plan, version (ii): one module type per former.

    System: FeaturePilot_Modules. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical.Features Require Import Renaming.
From Loquat.FeaturePilot_Modules Require Import Intervals BoolPiU.Syntax BoolPiU.SyntaxLaws
  BoolPiU.SubstLaws BoolPiU.Operations BoolPiU.Typing.

Import ListNotations.

Module BoolPiU.
Import C1aConj Syntax.BoolPiU Operations.BoolPiU Typing.BoolPiU.

(** * Each former's cases *)

Module Pr := SyntaxLaws.BoolPiU.Preds.
Module L := SyntaxLaws.BoolPiU.
Module SL := SubstLaws.BoolPiU.
Module Import RB := RenBase C1aConj ID BaseRow BD Pr L SL BaseJ.
Module BaseR := BaseRen C1aConj ID BaseRow BD Pr L SL BaseJ RB.
Module KanR := KanRen C1aConj ID BaseRow BD Pr L SL BaseJ RB KanRow KanJ.
Module BoolR := BoolRen C1aConj ID BaseRow BD Pr L SL BaseJ RB BoolRow BoolJ.
Module PiR := PiRen C1aConj ID BaseRow BD Pr L SL BaseJ RB PiRow PiJ.
Module UnivR := UnivRen C1aConj ID BaseRow BD Pr L SL BaseJ RB UnivRow UnivJ.
Module BoolCodeR := BoolCodeRen C1aConj ID BaseRow BD Pr L SL BaseJ RB BoolRow UnivRow
  BoolCodeRow BoolCodeJ.
Module PiCodeR := PiCodeRen C1aConj ID BaseRow BD Pr L SL BaseJ RB PiRow UnivRow UnivJ
  PiCodeRow PiCodeJ.
Module KanBoolR := KanBoolRen C1aConj ID BaseRow BD Pr L SL BaseJ RB KanRow BoolRow KanBoolJ.
Module KanPiR := KanPiRen C1aConj ID BaseRow BD Pr L SL BaseJ RB KanRow KD PiRow KPD KanPiJ.

(** * Stability under renaming *)

Scheme wf_ctx_mut := Induction for wf_ctx Sort Prop
  with wf_ty_mut := Induction for wf_ty Sort Prop
  with has_ty_mut := Induction for has_ty Sort Prop
  with ty_eq_mut := Induction for ty_eq Sort Prop
  with tm_eq_mut := Induction for tm_eq Sort Prop.
Combined Scheme judg_mut from wf_ctx_mut, wf_ty_mut, has_ty_mut, ty_eq_mut, tm_eq_mut.

Section Renaming.
Hypotheses (Hcof : cof_stable) (Hdsh : dshift_stable).

Theorem judg_ren :
  (forall phi Gamma, wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> ren_wf_ty phi Gamma A) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> ren_has_ty phi Gamma t A) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> ren_ty_eq phi Gamma A B) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> ren_tm_eq phi Gamma t u A).
Proof. apply judg_mut; intros; eauto 2 with ren_cases. Qed.

Corollary has_ty_weaken phi Gamma t A B :
  has_ty phi Gamma t A -> wf_ctx phi (B :: Gamma) ->
  has_ty phi (B :: Gamma) (tm_ren S t) (ty_ren S A).
Proof. intros H HB; exact (proj1 (proj2 (proj2 judg_ren)) _ _ _ _ H _ _ (ren_ok_shift _ _) HB). Qed.
End Renaming.

(** The identity of the universe's elements, weakened by a variable of
    the universe. *)
Example lam_id_weakened : cof_stable -> dshift_stable ->
  has_ty [] [TU 0] (lam (var 0)) (TPi (TU 0) (TU 0)).
Proof.
  intros Hcof Hdsh; apply (has_ty_weaken Hcof Hdsh _ [] _ _ (TU 0) lam_id).
  repeat first [apply C_cons | apply C_nil | apply W_U].
Qed.

End BoolPiU.
