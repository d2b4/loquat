(** The natural numbers' eliminator in the Prop-valued logical
    relations of D3 and D5, generic over the terms and over the
    relation: related families, related cases and related scrutinees
    give related eliminations, by induction on the scrutinees' relation
    at [nat]. The relation's escape, symmetry, transitivity,
    conversion, closure under reduction, reflection of neutrals, its
    relation at [nat] with zero and the successor, and the application
    of a related step to a predecessor and a recursive call, are
    hypotheses, which each system proves of its own relation; that an
    eliminator is no lift is a hypothesis at each system's lifts.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Nat.v at commit 9ca549d, its
    natElimRedEq, here over the Prop-valued relation. Moved here from
    D3's LogicalRelation/Introductions/Nat.v and its copy in MLTTTarget,
    with the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  GenericProperties TypingBaseProperties ConvTypeBaseProperties RedTermBaseProperties
  SigIdTypingProperties SigIdConvNeuProperties SigIdRedTermProperties LogRelNatProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws.

Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section IntroNatProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {elimSuccHypTy : term -> term} {isLift : term -> bool} {red : term -> term -> Set}
    `{U : HasU term} `{Rel : HasRel term}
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
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!TypingProperties (term := term) (elimSuccHypTy := elimSuccHypTy) (ta := ta)}
    `{!RedTermProperties (term := term) (elimSuccHypTy := elimSuccHypTy) (ta := ta)}
    `{!ConvNeuProperties (term := term) (elimSuccHypTy := elimSuccHypTy) (ta := ta)}.

  Local Notation tNat := (Nat : term).
  Local Notation tZero := (Zero : term).
  Local Notation tSucc := (Succ : term -> term).
  Local Notation NatRedTmEq := (NatRedTmEq (term := term) (Nat := tNat) (Zero := tZero) (Succ := tSucc)).
  Local Notation Build_NatRedTmEq :=
    (Build_NatRedTmEq (term := term) (Nat := tNat) (Zero := tZero) (Succ := tSucc)).
  Local Notation NatRedTmEq_mut_ind :=
    (NatRedTmEq_mut_ind (term := term) (Nat := tNat) (Zero := tZero) (Succ := tSucc)).

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  Hypothesis escape_tm : forall {l Γ t u A}, RedTmEq l Γ t u A A -> inhabited (TermConvWf Γ A t u).
  Hypothesis escape_ty : forall {l Γ A B}, RedTyEq l Γ A B -> inhabited (TypeConvWf Γ A B).
  Hypothesis ty_sym : forall {l Γ A B}, RedTyEq l Γ A B -> RedTyEq l Γ B A.
  Hypothesis ty_trans : forall {l Γ A B C}, RedTyEq l Γ A B -> RedTyEq l Γ B C -> RedTyEq l Γ A C.
  Hypothesis ty_refl_l : forall {l Γ A B}, RedTyEq l Γ A B -> RedTyEq l Γ A A.
  Hypothesis tm_sym : forall {l Γ t u A}, RedTmEq l Γ t u A A -> RedTmEq l Γ u t A A.
  Hypothesis tm_trans : forall {l Γ t u v A},
    RedTmEq l Γ t u A A -> RedTmEq l Γ u v A A -> RedTmEq l Γ t v A A.
  Hypothesis tm_refl_l : forall {l Γ t u A}, RedTmEq l Γ t u A A -> RedTmEq l Γ t t A A.
  Hypothesis tm_conv : forall {l Γ t u A B}, RedTyEq l Γ A B -> RedTmEq l Γ t u B B -> RedTmEq l Γ t u A A.
  Hypothesis tm_redSubst : forall {l Γ A tl tr ul ur}, RedTmEq l Γ ul ur A A ->
    [Γ |- tl ⤳* ul : A] -> [Γ |- tr ⤳* ur : A] -> RedTmEq l Γ tl tr A A.
  Hypothesis tm_neu : forall {l Γ A n n'}, RedTyEq l Γ A A -> isLift n = false -> isLift n' = false ->
    [Γ |- n : A] -> [Γ |- n' : A] -> [Γ |- n ~ n' : A] -> RedTmEq l Γ n n' A A.
  Hypothesis nat_inv : forall {l Γ n n'}, RedTmEq l Γ n n' tNat tNat -> NatRedTmEq Γ n n'.
  Hypothesis nat_intro : forall {l Γ n n'}, [|- Γ] -> NatRedTmEq Γ n n' -> RedTmEq l Γ n n' tNat tNat.
  Hypothesis zero_intro : forall {l Γ}, [|- Γ] -> RedTmEq l Γ tZero tZero tNat tNat.
  Hypothesis succ_intro : forall {l Γ n n'}, RedTmEq l Γ n n' tNat tNat ->
    RedTmEq l Γ (Succ n) (Succ n') tNat tNat.
  (** The step applied to a predecessor and to the recursive call, at
      the family's instance at the successor: two applications at the
      step's type, [elimSuccHypTy P], a product. *)
  Hypothesis app_step : forall {l Γ P hs hs' n n' r r'},
    RedTmEq l Γ hs hs' (elimSuccHypTy P) (elimSuccHypTy P) -> RedTmEq l Γ n n' tNat tNat ->
    RedTmEq l Γ r r' P[n..] P[n..] ->
    RedTmEq l Γ (App (App hs n) r) (App (App hs' n') r') P[(Succ n)..] P[(Succ n)..].
  Hypothesis isLift_natElim : forall P hz hs n, isLift (NatElim P hz hs n) = false.

  Section NatElim.
    Context {l Γ P Q hz hz' hs hs'}
      (tyP : [Γ ,, tNat |- P]) (tyQ : [Γ ,, tNat |- Q])
      (cPQ : [Γ ,, tNat |- P ≅ Q])
      (hPQ : forall m m', RedTmEq l Γ m m' tNat tNat -> RedTyEq l Γ P[m..] Q[m'..])
      (hhz : RedTmEq l Γ hz hz' P[tZero..] P[tZero..])
      (hSuc : RedTyEq l Γ (elimSuccHypTy P) (elimSuccHypTy Q))
      (hhs : RedTmEq l Γ hs hs' (elimSuccHypTy P) (elimSuccHypTy P)).

    Lemma natElim_hPP {m m'} : RedTmEq l Γ m m' tNat tNat -> RedTyEq l Γ P[m..] P[m'..].
    Proof. intros hm; exact (ty_trans (hPQ _ _ hm) (ty_sym (hPQ _ _ (tm_refl_l (tm_sym hm))))). Qed.

    Lemma NatElim_aux_prop n n' : NatRedTmEq Γ n n' ->
      RedTmEq l Γ (NatElim P hz hs n) (NatElim Q hz' hs' n') P[n..] P[n..].
    Proof.
      destruct (escape_tm hhz) as [[tyhz tyhz' chz]].
      destruct (escape_tm hhs) as [[tyhs tyhs' chs]].
      assert (wfΓ : [|- Γ]) by exact (wfc_ty tyhz).
      destruct (escape_ty (hPQ _ _ (zero_intro wfΓ))) as [[_ _ cz]].
      destruct (escape_ty hSuc) as [[_ _ cs]].
      pose proof (ty_conv tyhz' cz) as tyhzQ.
      pose proof (ty_conv tyhs' cs) as tyhsQ.
      (* The reductions of the right-hand side, at the left-hand type. *)
      assert (redQ : forall m m' m'', [Γ |- P[m..] ≅ Q[m'..]] ->
        [Γ |- m' ⤳* m'' : tNat] ->
        [Γ |- NatElim Q hz' hs' m' ⤳* NatElim Q hz' hs' m'' : P[m..]]).
      { intros m m' m'' c r.
        eapply redtm_conv; [eapply redtm_natelim; eassumption|].
        symmetry; exact c. }
      revert n n'; apply (NatRedTmEq_mut_ind Γ
        (fun n n' _ => RedTmEq l Γ (NatElim P hz hs n) (NatElim Q hz' hs' n') P[n..] P[n..])
        (fun n n' _ => RedTmEq l Γ n n' tNat tNat ->
          RedTmEq l Γ (NatElim P hz hs n) (NatElim Q hz' hs' n') P[n..] P[n..])).
      (* A term reduces to a normal form. *)
      - intros t u nfL nfR redL redR eq prop ih.
        pose proof (nat_intro (l := l) wfΓ (Build_NatRedTmEq _ _ _ redL redR eq prop)) as htu.
        pose proof (nat_intro (l := l) wfΓ
          (Build_NatRedTmEq _ nfL nfR (redtmwf_refl (tmr_wf_r redL))
            (redtmwf_refl (tmr_wf_r redR)) eq prop)) as hnf.
        assert (htnf : RedTmEq l Γ t nfL tNat tNat).
        { eapply tm_trans; [|exact (tm_sym hnf)].
          eapply tm_redSubst; [exact hnf|exact (tmr_wf_red redL)|].
          apply redtm_refl, (tmr_wf_r redR). }
        destruct (escape_ty (hPQ _ _ htu)) as [[_ _ ctu]].
        eapply tm_redSubst.
        + eapply tm_conv; [exact (natElim_hPP htnf)|exact (ih hnf)].
        + eapply redtm_natelim; [exact tyP|exact tyhz|exact tyhs|].
          exact (tmr_wf_red redL).
        + eapply redQ; [exact ctu|exact (tmr_wf_red redR)].
      (* Zero. *)
      - intros _; eapply tm_redSubst; [exact hhz|eapply redtm_natElimZero; eassumption|].
        eapply redtm_conv; [eapply redtm_natElimZero; eassumption|].
        symmetry; exact cz.
      (* Successor: the step function applied to the predecessor and to
         the recursive call. *)
      - intros n n' hn ih _.
        pose proof (nat_intro (l := l) wfΓ hn) as hrn.
        destruct (escape_tm hrn) as [[tyn tyn' _]].
        destruct (escape_ty (hPQ _ _ (succ_intro hrn))) as [[_ _ csucc]].
        pose proof (app_step hhs hrn ih) as h2.
        eapply tm_redSubst; [exact h2|eapply redtm_natElimSucc; eassumption|].
        eapply redtm_conv; [eapply redtm_natElimSucc; eassumption|].
        symmetry; exact csucc.
      (* A neutral: the recursor applied to it is neutral. *)
      - intros n n' tyn tyn' c hrn.
        destruct (escape_ty (hPQ _ _ hrn)) as [[_ _ cn]].
        apply (tm_neu (n := NatElim P hz hs n) (n' := NatElim Q hz' hs' n')
          (ty_refl_l (natElim_hPP hrn)) (isLift_natElim _ _ _ _) (isLift_natElim _ _ _ _)).
        + eapply ty_natElim; eassumption.
        + eapply ty_conv; [eapply ty_natElim; eassumption|].
          symmetry; exact cn.
        + eapply convneu_natElim; eassumption.
    Qed.

    Theorem RedTmEq_natElim_prop {n n'} : RedTmEq l Γ n n' tNat tNat ->
      RedTmEq l Γ (NatElim P hz hs n) (NatElim Q hz' hs' n') P[n..] P[n..].
    Proof. intros hn; exact (NatElim_aux_prop n n' (nat_inv hn)). Qed.

  End NatElim.

End IntroNatProp.
