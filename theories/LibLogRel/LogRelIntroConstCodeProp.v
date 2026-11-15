(** Constant codes in the Prop-valued logical relations of D3 and D5,
    generic over the terms and over the relation: a family of typed,
    self-convertible codes [c k] at the universes [U k], each lift of
    which reduces to the next, whose decodings all reduce to one type
    reducible at [j], gives a code [c j] reducibly equal to itself at
    [U j] ([RedTmEq_cConst_prop]); so does such a family typed only
    from [j] on ([RedTmEq_cConst_from_prop]). The codes of the empty
    type, the natural numbers, the booleans and unit are families of
    the first kind, the codes [cU n k] of a universe [U k], from
    [n = k + 1] on, of the second. The
    reduction of a lift along that of its code is a hypothesis, with
    those of LogRelIntroUniverseProp.v's [RedTmEq_U_intro_red_prop],
    which each system proves of its own judgments and relation.

    Source: Written here. Moved from the proofs of [RedTmEq_cEmpty] and
    [RedTmEq_cNat] in D3's LogicalRelation/Introductions/Empty.v and
    Nat.v, and of those and [RedTmEq_cBool] and [RedTmEq_cUnit] in
    MLTTTarget's copies and its Bool.v and Unit.v, and of [RedTmEq_cU]
    in D3's and D5's LogicalRelation/Introductions/Codes.v, with the
    codes, the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  GenericProperties ConvTermBaseProperties RedTypeProperties RedTermBaseProperties
  LogRelIntroUniverseProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import Lifts RenamingLaws.

Section IntroConstCodeProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {red : term -> term -> Set}
    {U : nat -> term} {isCode : term -> Set} {El : term -> term}
    {Lift : HasLift term} `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}.

  Local Notation UCodeEq := (LogRelUniverseProp.UCodeEq (U := U) (isCode := isCode)).

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  (** As in LogRelIntroUniverseProp.v: the relation's introduction at a
      universe, its weak-head expansion and the reduction of a
      decoding; and the reduction of a lift along that of its code. *)
  Hypothesis U_intro : forall {l Γ j a b}, j < l ->
    (forall n, UCodeEq (n + j) Γ (lifts n a) (lifts n b)) ->
    (forall n m, RedTyEq j Γ (El (lifts n a)) (El (lifts m b))) ->
    RedTmEq l Γ a b (U j) (U j).
  Hypothesis redSubst : forall {l Γ A A' B B'},
    RedTyEq l Γ A B -> [Γ |- A' ⤳* A] -> [Γ |- B' ⤳* B] -> RedTyEq l Γ A' B'.
  Hypothesis redty_el : forall {Γ l a a'}, [Γ |- a ⤳* a' : U l] -> [Γ |- El a ⤳* El a'].
  Hypothesis redtm_lift : forall {Γ l a a'},
    [Γ |- a ⤳* a' : U l] -> [Γ |- Lift a ⤳* Lift a' : U (S l)].

  (** The lifts of [c j] reduce to the codes of the family from [j] on. *)
  Lemma redtmwf_lifts_from {Γ j} (c : nat -> term) :
    (forall n, [Γ |- c (n + j) : U (n + j)]) ->
    (forall n, [Γ |- Lift (c (n + j)) ⤳* c (S n + j) : U (S n + j)]) ->
    forall n, inhabited ([Γ |- lifts n (c j) :⤳*: c (n + j) : U (n + j)]).
  Proof.
    intros hc hstep n; induction n as [|n [ih]]; [exact (inhabits (redtmwf_refl (hc 0)))|].
    do 2 constructor; [exact (hc (S n))|].
    etransitivity; [exact (redtm_lift (tmr_wf_red ih))|exact (hstep n)].
  Qed.

  (** A family of codes from [j] on, each typed, self-convertible and
      decoding to [T], each lift of which reduces to the next. *)
  Theorem RedTmEq_cConst_from_prop {l Γ j} (c : nat -> term) (T : term) :
    j < l -> (forall n, [Γ |- c (n + j) : U (n + j)]) ->
    (forall n, [Γ |- Lift (c (n + j)) ⤳* c (S n + j) : U (S n + j)]) ->
    (forall n, isCode (c (n + j))) -> (forall n, [Γ |- c (n + j) ≅ c (n + j) : U (n + j)]) ->
    (forall n, [Γ |- El (c (n + j)) ⤳* T]) -> RedTyEq j Γ T T ->
    RedTmEq l Γ (c j) (c j) (U j) (U j).
  Proof.
    intros hj hc hstep hcode hconv hel hT.
    pose proof (redtmwf_lifts_from (j := j) c hc hstep) as r.
    exact (RedTmEq_U_intro_red_prop RedTyEq RedTmEq (@U_intro) (@redSubst) (@redty_el)
      (fun n => c (n + j)) (fun n => c (n + j)) (fun _ => T) (fun _ => T) hj r r
      hcode hcode (fun n => inhabits (hconv n))
      (fun n => inhabits (hel n)) (fun n => inhabits (hel n)) (fun _ _ => hT)).
  Qed.

  (** A family of codes at every level. *)
  Corollary RedTmEq_cConst_prop {l Γ j} (c : nat -> term) (T : term) :
    j < l -> (forall k, [Γ |- c k : U k]) ->
    (forall k, [Γ |- Lift (c k) ⤳* c (S k) : U (S k)]) ->
    (forall k, isCode (c k)) -> (forall k, [Γ |- c k ≅ c k : U k]) ->
    (forall k, [Γ |- El (c k) ⤳* T]) -> RedTyEq j Γ T T ->
    RedTmEq l Γ (c j) (c j) (U j) (U j).
  Proof.
    intros hj hc hstep hcode hconv hel hT.
    exact (RedTmEq_cConst_from_prop c T hj (fun n => hc (n + j)) (fun n => hstep (n + j))
      (fun n => hcode (n + j)) (fun n => hconv (n + j)) (fun n => hel (n + j)) hT).
  Qed.

End IntroConstCodeProp.
