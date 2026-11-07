(** The cases of systems in C4's checker on closures: [abort] checked
    exactly when the hypotheses are absurd, and a [split] of two
    branches checked when the hypotheses entail the disjunction of its
    cofibrations, each branch checked under the hypotheses with its
    cofibration added, at the context's and type's closures, which stay
    related under the stronger hypotheses (CheckerShift.v), and the
    branches compared where both cofibrations hold, by their readings
    (CheckerTmConv.v). No case reads a type's head, so each stands under
    any hypotheses. Part (e3d3c3) of C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, following C3's CheckerIntro.v
    (CartesianCircle), its [check_abort] and [check_split], for
    closures.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import TermInversion TypingInversion CheckerCtxCof CheckerCases
  CheckerSyn CheckerBool CheckerTmConv CheckerShift.
Import ListNotations.

(** * [abort] *)

(** [abort] has every valid type under absurd hypotheses, and none
    under others. *)
Definition check_abort phi : checks phi abort.
Proof.
  intros D C _; destruct (entails_dec phi cbot) as [Hb | Nb]; [left | right].
  - intros Gamma A _ (WA & _); exact (T_abort _ _ _ Hb WA).
  - intros Gamma A _ _ (Y & (Hb & _) & _)%has_ty_inv; exact (Nb Hb).
Defined. (* computes: a decider, run by reduction *)

(** * [split] *)

(** Closures related under [φ] are related under [φ] with a cofibration
    added. *)
Lemma ex_ctx_ty_cons phi c D C : (exists Gamma A, ctx_of phi D Gamma /\ ty_of phi Gamma C A) ->
  exists Gamma A, ctx_of (c :: phi) D Gamma /\ ty_of (c :: phi) Gamma C A.
Proof.
  intros (Gamma & A & HG & HA); exists Gamma, A.
  exact (conj (ctx_of_le _ _ _ _ (cof_le_tl phi c) HG) (ty_of_le _ _ _ _ _ (cof_le_tl phi c) HA)).
Qed.

(** A [split] checked from its branches, compared where both
    cofibrations hold. *)
Definition check_split phi a t b u : checks (a :: phi) t -> checks (b :: phi) u -> checks phi (tsplit a t b u).
Proof.
  intros ct cu D C Ex.
  destruct (entails_dec phi (cor a b)) as [Hab | Nab];
    [| right; intros Gamma A _ _ H; exact (Nab (proj1 (split_inv _ _ _ _ _ _ _ H)))].
  pose (L := fun c Gamma (HG : ctx_of phi D Gamma) => ctx_of_le _ _ _ _ (cof_le_tl phi c) HG).
  pose (R := fun c Gamma A (HA : ty_of phi Gamma C A) => ty_of_le _ _ _ _ _ (cof_le_tl phi c) HA).
  destruct (ct _ _ (ex_ctx_ty_cons _ a _ _ Ex)) as [Ht | N];
    [| right; intros Gamma A HG HA H; exact (N _ _ (L a _ HG) (R a _ _ HA) (proj1 (proj2 (split_inv _ _ _ _ _ _ _ H))))].
  destruct (cu _ _ (ex_ctx_ty_cons _ b _ _ Ex)) as [Hu | N];
    [| right; intros Gamma A HG HA H;
       exact (N _ _ (L b _ HG) (R b _ _ HA) (proj1 (proj2 (proj2 (split_inv _ _ _ _ _ _ _ H)))))].
  pose (Ht' := fun Gamma A (HG : ctx_of phi D Gamma) (HA : ty_of phi Gamma C A) => Ht _ _ (L a _ HG) (R a _ _ HA)).
  pose (Hu' := fun Gamma A (HG : ctx_of phi D Gamma) (HA : ty_of phi Gamma C A) => Hu _ _ (L b _ HG) (R b _ _ HA)).
  destruct (tm_eq_closed (b :: a :: phi) phi D C t u (cof_le_tl2 phi a b) Ex
    (fun Gamma A HG HA => conj (has_ty_cof_weaken _ b _ _ _ (Ht' _ _ HG HA))
      (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ (Hu' _ _ HG HA) _ (cof_le_mid _ _ _)))) as [E | N].
  - left; intros Gamma A HG HA; exact (T_split _ _ _ _ _ _ _ Hab (proj1 HA) (Ht' _ _ HG HA) (Hu' _ _ HG HA) (E _ _ HG HA)).
  - right; intros Gamma A HG HA H; exact (N _ _ HG HA (proj2 (proj2 (proj2 (split_inv _ _ _ _ _ _ _ H))))).
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** [abort] does not have the booleans in the empty context under no
    hypotheses. *)
Example check_abort_nil :
  if check_abort [] [] (syn_clo [] TBool)
    (ex_intro _ [] (ex_intro _ TBool (conj (conj (C_nil _) (crel_ctx_cof_nil [] [] I))
      (ty_of_syn _ _ _ _ (conj (C_nil _) (crel_ctx_cof_nil [] [] I)) (W_bool _ _ (C_nil _))))))
  then False else True.
Proof. vm_compute; exact I. Qed.
