(** Stability of the feature pilot's judgments at stage 1 under a
    change of the context of cofibrations: the cases of Kan composition
    with the empty and split systems, of composition at the booleans and
    of composition at Π, one functor per former.

    Source: Written here, following C5's [CofStability.v]
    (CartesianTarget), its [judg_cof_le] at these formers; Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.4 (the admissible
    weakening, exchange and substitution for cofibrations, p. 439).
    Part (p4) of the reuse plan, version (ii): one module type per
    former.

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.LibCubical.Features Require Export CofStabilityBase.

(** * Kan composition, the empty system and the split *)

Module KanCof (Import I : Interval) (Import D : IntervalDefsT I) (Import IL : IntervalLaws I)
    (Import B : Base I) (Import BD : BaseDefsT I D B) (Import J : BaseTyping I D B BD)
    (Import CB : CofBaseT I D IL B BD J)
    (Import K : KanSyntax I B) (Import KJ : KanTyping I D B BD J K).
  Module Import H := CofHints I D IL B BD J CB.

  Lemma cle_T_com phi Gamma A r r' a t b :
    cle_wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    cle_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
    cle_has_ty phi Gamma b (ty_dsubst1 r A) ->
    cle_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
    cle_has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
  Proof. ccase T_com. Qed.
  Lemma cle_T_abort phi Gamma A :
    entails phi cbot -> cle_wf_ty phi Gamma A -> cle_has_ty phi Gamma abort A.
  Proof. ccase T_abort. Qed.
  Lemma cle_T_split phi Gamma A a t b u :
    entails phi (cor a b) -> cle_wf_ty phi Gamma A ->
    cle_has_ty (a :: phi) Gamma t A -> cle_has_ty (b :: phi) Gamma u A ->
    cle_tm_eq (b :: a :: phi) Gamma t u A ->
    cle_has_ty phi Gamma (tsplit a t b u) A.
  Proof. ccase T_split. Qed.
  Lemma cle_TE_absurd phi Gamma A A' :
    entails phi cbot -> cle_wf_ty phi Gamma A -> cle_wf_ty phi Gamma A' ->
    cle_ty_eq phi Gamma A A'.
  Proof. ccase TE_absurd. Qed.
  Lemma cle_TE_split phi Gamma A A' a b :
    entails phi (cor a b) -> cle_wf_ty phi Gamma A -> cle_wf_ty phi Gamma A' ->
    cle_ty_eq (a :: phi) Gamma A A' -> cle_ty_eq (b :: phi) Gamma A A' ->
    cle_ty_eq phi Gamma A A'.
  Proof. ccase TE_split. Qed.
  Lemma cle_E_com phi Gamma A A' r r1 r' r1' a a' t t' b b' :
    cle_has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    cle_ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
    entails phi (ceq r r1) -> entails phi (ceq r' r1') ->
    entails (a :: phi) a' -> entails (a' :: phi) a ->
    cle_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t t' A ->
    cle_tm_eq phi Gamma b b' (ty_dsubst1 r A) ->
    cle_tm_eq phi Gamma (com A r r' a t b) (com A' r1 r1' a' t' b') (ty_dsubst1 r' A).
  Proof. ccase E_com. Qed.
  Lemma cle_E_split phi Gamma A a a' t t' b b' u u' :
    cle_has_ty phi Gamma (tsplit a t b u) A ->
    entails (a :: phi) a' -> entails (a' :: phi) a ->
    entails (b :: phi) b' -> entails (b' :: phi) b ->
    cle_tm_eq (a :: phi) Gamma t t' A -> cle_tm_eq (b :: phi) Gamma u u' A ->
    cle_tm_eq phi Gamma (tsplit a t b u) (tsplit a' t' b' u') A.
  Proof. ccase E_split. Qed.
  Lemma cle_E_com_refl phi Gamma A r r' a t b :
    cle_has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    entails phi (ceq r r') ->
    cle_tm_eq phi Gamma (com A r r' a t b) b (ty_dsubst1 r' A).
  Proof. ccase E_com_refl. Qed.
  Lemma cle_E_com_tube phi Gamma A r r' a t b :
    cle_has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    entails phi a ->
    cle_tm_eq phi Gamma (com A r r' a t b) (tm_dsubst1 r' t) (ty_dsubst1 r' A).
  Proof. ccase E_com_tube. Qed.
  Lemma cle_E_absurd phi Gamma t A :
    entails phi cbot -> cle_has_ty phi Gamma t A -> cle_tm_eq phi Gamma t abort A.
  Proof. ccase E_absurd. Qed.
  Lemma cle_E_split_l phi Gamma A a t b u :
    cle_has_ty phi Gamma (tsplit a t b u) A -> entails phi a ->
    cle_tm_eq phi Gamma (tsplit a t b u) t A.
  Proof. ccase E_split_l. Qed.
  Lemma cle_E_split_r phi Gamma A a t b u :
    cle_has_ty phi Gamma (tsplit a t b u) A -> entails phi b ->
    cle_tm_eq phi Gamma (tsplit a t b u) u A.
  Proof. ccase E_split_r. Qed.
  Lemma cle_E_split_eta phi Gamma A a t b :
    cle_has_ty phi Gamma t A -> entails phi (cor a b) ->
    cle_tm_eq phi Gamma t (tsplit a t b t) A.
  Proof. ccase E_split_eta. Qed.

  Global Hint Resolve cle_T_com cle_T_abort cle_T_split cle_TE_absurd cle_TE_split cle_E_com
    cle_E_split cle_E_com_refl cle_E_com_tube cle_E_absurd cle_E_split_l cle_E_split_r
    cle_E_split_eta : cle_cases.
End KanCof.

(** * Composition at the booleans *)

Module KanBoolCof (Import I : Interval) (Import D : IntervalDefsT I)
    (Import IL : IntervalLaws I) (Import B : Base I) (Import BD : BaseDefsT I D B)
    (Import J : BaseTyping I D B BD) (Import CB : CofBaseT I D IL B BD J)
    (Import K : KanSyntax I B) (Import Bo : BoolSyntax I B)
    (Import KBJ : KanBoolTyping I D B BD J K Bo).
  Module Import H := CofHints I D IL B BD J CB.

  Lemma cle_E_com_true phi Gamma r r' a t b :
    cle_has_ty phi Gamma (com TBool r r' a t b) TBool ->
    cle_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t ttrue TBool ->
    cle_tm_eq phi Gamma b ttrue TBool ->
    cle_tm_eq phi Gamma (com TBool r r' a t b) ttrue TBool.
  Proof. ccase E_com_true. Qed.
  Lemma cle_E_com_false phi Gamma r r' a t b :
    cle_has_ty phi Gamma (com TBool r r' a t b) TBool ->
    cle_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t tfalse TBool ->
    cle_tm_eq phi Gamma b tfalse TBool ->
    cle_tm_eq phi Gamma (com TBool r r' a t b) tfalse TBool.
  Proof. ccase E_com_false. Qed.

  Global Hint Resolve cle_E_com_true cle_E_com_false : cle_cases.
End KanBoolCof.

(** * Composition at Π *)

Module KanPiCof (Import I : Interval) (Import D : IntervalDefsT I) (Import IL : IntervalLaws I)
    (Import B : Base I) (Import BD : BaseDefsT I D B) (Import J : BaseTyping I D B BD)
    (Import CB : CofBaseT I D IL B BD J)
    (Import K : KanSyntax I B) (Import KD : KanDefsT I D B K) (Import P : PiSyntax I B)
    (Import KPD : KanPiDefsT I D B BD K KD P) (Import KPJ : KanPiTyping I D B BD J K KD P KPD).
  Module Import H := CofHints I D IL B BD J CB.

  Lemma cle_E_com_pi phi Gamma A B0 r r' a t b :
    cle_has_ty phi Gamma (com (TPi A B0) r r' a t b) (ty_dsubst1 r' (TPi A B0)) ->
    cle_tm_eq phi Gamma (com (TPi A B0) r r' a t b) (com_pi A B0 r r' a t b)
      (ty_dsubst1 r' (TPi A B0)).
  Proof. ccase E_com_pi. Qed.

  Global Hint Resolve cle_E_com_pi : cle_cases.
End KanPiCof.
