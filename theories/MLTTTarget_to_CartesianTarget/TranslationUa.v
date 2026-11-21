(** Part (t5e) of docs/plans/d4-d5-cons.md: the translation of D5's
    context [ua_axioms n], which assumes univalence alone up to the
    level [n], is the codomain of a C5 substitution out of the empty
    context ([ua_subst], [ua_subst_ok]), which sends the variable of
    [UA l] to UaEquivRidContr.v's closed term [ua_rid l]. The
    translation of [UA l] is closed, so renaming and substitution leave
    it unchanged ([tr_UA_ren], [tr_UA_subst]).

    Source: Written here.

    System: MLTTTarget_to_CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import NormalForms.
From Loquat.MLTTTarget Require Import Axioms.
From Loquat.MLTTTarget_to_CartesianTarget Require Import Translation TranslationForms.
From Loquat.CartesianTarget Require Typing Substitution UaPathRid UaEquivRidSig UaEquivRidContr.

(** The translation of [UA l], read by C5's proof of univalence with
    the ends of its identity types exchanged. *)
Example tr_UA l :
  tr_ty (UA l) = C.TPi (C.TU l) (UaPathRid.rcontr_id (UaEquivRidSig.equiv_rid_sig l (C.var 0))).
Proof. reflexivity. Qed.

Lemma tr_UA_ren l xi : C.ty_ren xi (tr_ty (UA l)) = tr_ty (UA l).
Proof. reflexivity. Qed.

Lemma tr_UA_subst l tau : C.ty_subst tau (tr_ty (UA l)) = tr_ty (UA l).
Proof. reflexivity. Qed.

(** The [k]-th variable of [ua_axioms n] assumes [UA (n - k)]. *)
Lemma tr_ua_axioms_in n k A :
  C.in_ctx (tr_ctx (ua_axioms n)) k A -> k <= n /\ A = tr_ty (UA (n - k)).
Proof.
  revert k A; induction n as [| m IH]; intros k A H; cbn [ua_axioms tr_ctx List.map] in H;
    inversion H as [G B | G B B' k' Hk]; subst.
  - split; [constructor | apply tr_UA_ren].
  - inversion Hk.
  - split; [apply le_0_n | apply tr_UA_ren].
  - destruct (IH _ _ Hk) as [Hle ->]; split; [now apply le_n_S | apply tr_UA_ren].
Qed.

Definition ua_subst (n k : nat) : C.tm := UaEquivRidContr.ua_rid (n - k).

Theorem ua_subst_ok n : Substitution.subst_ok nil (ua_subst n) (tr_ctx (ua_axioms n)) nil.
Proof.
  intros k A H; destruct (tr_ua_axioms_in _ _ _ H) as [_ ->]; rewrite tr_UA_subst.
  apply UaEquivRidContr.ua_rid_typed, Typing.C_nil.
Qed.
