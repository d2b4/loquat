(** C2-Plain's bidirectional type checker: the fragment of terms whose
    [abort], systems and [glue] stand in checking positions, and whose
    [glue] and [unglue] stand under absurd hypotheses or under pointed
    ones that do not entail their cofibration, as C2's; and a decider,
    by recursion on the syntax, that decides for a term of the fragment
    whether a type is well formed, which type it infers, and whether it
    has a given well-formed type. The fragment depends on the
    hypotheses a subterm stands under, which the recursion carries.
    Part (b3) of C2-Plain's Dec beyond the experiments.

    Source: Written here, following C2's Checker.v (CartesianGlue), for
    the fragment's rules. Departures from C2: C2-Plain types none of
    the λ, applications, pairs, projections, paths and compositions of
    C2's syntax, nor Π, Σ or path types, so the fragment holds them
    and the checker refutes them; a Glue type and [unglue] are in the
    fragment at a pair of open terms ([qeqv]), whose parts it checks,
    and at any other term, which it refutes.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.CheckerCases,
    CartesianGlue_Plain.CheckerGlue, CartesianGlue_Plain.GlueInversion,
    CartesianGlue_Plain.Typing,
    CartesianInterval.Decision, CartesianInterval.Pointed, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Decision Pointed.
From Loquat.CartesianGlue_Plain Require Export CheckerCases CheckerGlue.
From Loquat.CartesianGlue_Plain Require Import Typing GlueInversion.
Import ListNotations.

(** * Terms without a type *)

(** The heads of the terms that a rule of C2-Plain types. *)
Definition typed_head (t : tm) : bool :=
  match t with
  | var _ | ttrue | tfalse | tif _ _ _ _ | abort | tsplit _ _ _ _ | glue _ _ _
  | unglue _ _ _ => true
  | _ => false
  end.

Lemma has_ty_head phi Gamma t X : has_ty phi Gamma t X -> typed_head t = true.
Proof. induction 1; auto. Qed.

Definition infer_untyped phi t : typed_head t = false -> infers phi t.
Proof.
  intros Ht Gamma _; right; intros X H; rewrite (has_ty_head _ _ _ _ H) in Ht; discriminate.
Defined. (* computes: a decider, run by reduction *)

(** * The fragment *)

(** Hypotheses under which [glue] and [unglue] at [a] are decided:
    absurd ones, or pointed ones that do not entail [a]. *)
Definition decisiveb (phi : list cof) (a : cof) : bool :=
  decide phi cbot || (pointed phi && negb (decide phi a)).

Definition decisive_of phi a : decisiveb phi a = true -> decisive phi a.
Proof.
  intros H; destruct (entails_dec phi cbot) as [Hbot | Hc]; [left; exact Hbot | right].
  unfold decisiveb in H; destruct (decide phi cbot) eqn:E;
    [exfalso; exact (Hc (decide_sound _ _ E)) |]; cbn in H.
  apply andb_prop in H as [Hp Ha]; split; [exact (pointed_prime _ Hp) |].
  intros Ha'; rewrite (decide_complete _ _ Ha') in Ha; discriminate.
Defined. (* computes: a decider, run by reduction *)

(** [bidir φ t true]: [t] can be checked under [φ]; [bidir φ t false]:
    its type can be inferred. *)
Fixpoint bidir_ty (phi : list cof) (A : ty) : bool :=
  match A with
  | TGlue a T (pair (lam f) (lam g)) B =>
      bidir_ty phi B && bidir_ty (a :: phi) T && bidir (a :: phi) f true &&
      bidir (a :: phi) g true
  | _ => true
  end
with bidir (phi : list cof) (t : tm) (c : bool) : bool :=
  match t with
  | tif C u v1 v2 =>
      bidir_ty phi C && bidir phi u true && bidir phi v1 true && bidir phi v2 true
  | abort => c
  | tsplit a t b u => c && bidir (a :: phi) t true && bidir (b :: phi) u true
  | glue a t u => c && decisiveb phi a && bidir (a :: phi) t true && bidir phi u true
  | unglue a (pair (lam f) (lam g)) h =>
      decisiveb phi a && bidir (a :: phi) f true && bidir (a :: phi) g true &&
      bidir phi h false
  | _ => true
  end.

(** * The decider *)

(** The two sides of a conjunction of booleans, by projections, so
    that the decider reduces without matching on proofs. *)
Lemma andb_l {a b : bool} : a && b = true -> a = true.
Proof. intros H; exact (proj1 (andb_prop _ _ H)). Qed.

Lemma andb_r {a b : bool} : a && b = true -> b = true.
Proof. intros H; exact (proj2 (andb_prop _ _ H)). Qed.

(** A term's decision in mode [c]: checking if [c], else inference;
    an inferred type is checked by conversion. *)
Definition in_mode (phi : list cof) (t : tm) (c : bool) : Type :=
  if c then checks phi t else infers phi t.

Definition by_mode phi t c (i : infers phi t) : in_mode phi t c :=
  if c as c return in_mode phi t c then chk_of_inf phi t i else i.

Fixpoint form (phi : list cof) (A : ty) : bidir_ty phi A = true -> forms phi A
with tc (phi : list cof) (t : tm) : forall c, bidir phi t c = true -> in_mode phi t c.
Proof.
  - destruct A as [| A B | A B | A a0 a1 | a T e B]; intros H;
      try (intros Gamma _; right; intros H'; inversion H'; fail).
    + intros Gamma HG; left; now apply W_bool.
    + refine (match e as e0 return
                bidir_ty phi (TGlue a T e0 B) = true -> forms phi (TGlue a T e0 B) with
              | pair (lam f) (lam g) => fun H =>
                  form_glue _ _ _ _ _ _ (form phi B (andb_l (andb_l (andb_l H))))
                    (form (a :: phi) T (andb_r (andb_l (andb_l H))))
                    (tc (a :: phi) f true (andb_r (andb_l H))) (tc (a :: phi) g true (andb_r H))
              | _ => fun _ => form_glue_other _ _ _ _ _ _
              end H);
        intros f' g' E; discriminate E.
  - destruct t as [n | | | C u v1 v2 | t | t u | u v | t | t | t | t r | A r r' a t b | | a t b u
      | a t u | a e h]; intros c H; cbn in H;
      try (apply by_mode, infer_untyped; reflexivity).
    + exact (by_mode _ _ c (fun Gamma HG => infer_var phi Gamma n HG)).
    + exact (by_mode _ ttrue c (fun Gamma HG => infer_bool phi Gamma ttrue HG (or_introl eq_refl))).
    + exact (by_mode _ tfalse c
               (fun Gamma HG => infer_bool phi Gamma tfalse HG (or_intror eq_refl))).
    + exact (by_mode _ _ c (infer_if _ _ _ _ _ (form phi C (andb_l (andb_l (andb_l H))))
               (tc phi u true (andb_r (andb_l (andb_l H)))) (tc phi v1 true (andb_r (andb_l H)))
               (tc phi v2 true (andb_r H)))).
    + destruct c; [exact (check_abort phi) | discriminate].
    + destruct c; cbn in H; [| discriminate].
      exact (check_split _ _ _ _ _ (tc (a :: phi) t true (andb_l H))
               (tc (b :: phi) u true (andb_r H))).
    + destruct c; cbn in H; [| discriminate].
      exact (check_glue _ _ _ _ (decisive_of _ _ (andb_l (andb_l H)))
               (tc (a :: phi) t true (andb_r (andb_l H))) (tc phi u true (andb_r H))).
    + revert H; refine (match e as e0 return
                bidir phi (unglue a e0 h) c = true -> in_mode phi (unglue a e0 h) c with
              | pair (lam f) (lam g) => fun H =>
                  by_mode _ _ c (infer_unglue _ _ _ _ _
                    (decisive_of _ _ (andb_l (andb_l (andb_l H))))
                    (tc (a :: phi) f true (andb_r (andb_l (andb_l H))))
                    (tc (a :: phi) g true (andb_r (andb_l H))) (tc phi h false (andb_r H)))
              | _ => fun _ => by_mode _ _ c (infer_unglue_other _ _ _ _ _)
              end);
        intros f' g' E; discriminate E.
Defined. (* computes: a decider, run by reduction *)
