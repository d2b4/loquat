(** C3's bidirectional type checker: the fragment of terms whose [λ],
    pairs, [abort], systems and [glue] stand in checking positions,
    and whose [glue] and [unglue] stand under absurd hypotheses or
    under pointed ones that do not entail their cofibration (decision
    of 2026-10-23 on the checker's fragment); and a decider, by
    recursion on the syntax, that decides for a term of the fragment
    whether a type is well formed, which type it infers, and whether it
    has a given well-formed type, with the circle's [base] and [loop]
    inferred and [s1ind] inferred from its parts (CheckerS1.v). The
    fragment depends on the hypotheses a subterm stands under, which
    the recursion carries. Part (d8c) of C3's Dec
    (docs/plans/c3-dec.md); its plain terms and types were lifted by
    part (l6b) of docs/plans/c3-plainness.md.

    Source: Written here, following C2's [Checker.v]
    (CartesianGlue), with the circle's cases, which follows C1c's
    [Checker.v] (CartesianPiSigma), for the rules of [Typing.v], which follow
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version,
    §§2.4–2.13. Departures from C1c: the fragment and the decider take
    the hypotheses; [glue] carries no type, so it is checked, and
    [glue] and [unglue] are decided only where their typing is
    determined by the type read under the hypotheses (CheckerGlue.v).
    The circle's rules follow Sterling and Angiuli, Normalization for
    cubical type theory, arXiv 2101.11479v2, Fig. 11, p. 21.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.CheckerRules, CartesianCircle.CheckerIntro,
    CartesianCircle.CheckerGlue, CartesianCircle.CheckerS1,
    CartesianCircle.Primes,
    CartesianInterval.Decision, CartesianInterval.Pointed, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Decision Pointed.
From Loquat.CartesianCircle Require Export CheckerRules CheckerIntro CheckerGlue CheckerS1.
From Loquat.CartesianCircle Require Import Primes.
Import ListNotations.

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
  | TBool => true
  | TPi A B | TSigma A B => bidir_ty phi A && bidir_ty phi B
  | TPath A a0 a1 => bidir_ty (cshift_ctx phi) A && bidir phi a0 true && bidir phi a1 true
  | TGlue a T f B => bidir_ty phi B && bidir_ty (a :: phi) T && bidir (a :: phi) f true
  | TS1 => true
  end
with bidir (phi : list cof) (t : tm) (c : bool) : bool :=
  match t with
  | var _ | ttrue | tfalse => true
  | tif C u v1 v2 =>
      bidir_ty phi C && bidir phi u true && bidir phi v1 true && bidir phi v2 true
  | lam t => c && bidir phi t true
  | app t u => bidir phi t false && bidir phi u true
  | pair u v => c && bidir phi u true && bidir phi v true
  | fst t | snd t | papp t _ => bidir phi t false
  | plam t => bidir (cshift_ctx phi) t c
  | com A _ _ a t b =>
      bidir_ty (cshift_ctx phi) A && bidir (cshift a :: cshift_ctx phi) t true &&
      bidir phi b true
  | abort => c
  | tsplit a t b u => c && bidir (a :: phi) t true && bidir (b :: phi) u true
  | glue a t u => c && decisiveb phi a && bidir (a :: phi) t true && bidir phi u true
  | unglue a f g => decisiveb phi a && bidir (a :: phi) f true && bidir phi g false
  | tbase | tloop _ => true
  | s1ind C b l x =>
      bidir_ty phi C && bidir phi b true && bidir (cshift_ctx phi) l true && bidir phi x true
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
  - destruct A as [| A B | A B | A a0 a1 | a T f B |]; cbn; intros H.
    + intros Gamma HG; left; now apply W_bool.
    + exact (form_pi _ _ _ (form phi A (andb_l H)) (form phi B (andb_r H))).
    + exact (form_sigma _ _ _ (form phi A (andb_l H)) (form phi B (andb_r H))).
    + exact (form_path _ _ _ _ (form (cshift_ctx phi) A (andb_l (andb_l H)))
               (tc phi a0 true (andb_r (andb_l H))) (tc phi a1 true (andb_r H))).
    + exact (form_glue _ _ _ _ _ (form phi B (andb_l (andb_l H)))
               (form (a :: phi) T (andb_r (andb_l H))) (tc (a :: phi) f true (andb_r H))).
    + exact (form_s1 phi).
  - destruct t as [n | | | C u v1 v2 | t | t u | u v | t | t | t | t r | A r r' a t b | | a t b u
      | a t u | a f g | | r | C b l x]; intros c H; cbn in H.
    + exact (by_mode _ _ c (fun Gamma HG => infer_var phi Gamma n HG)).
    + exact (by_mode _ ttrue c (fun Gamma HG => infer_bool phi Gamma ttrue HG (or_introl eq_refl))).
    + exact (by_mode _ tfalse c
               (fun Gamma HG => infer_bool phi Gamma tfalse HG (or_intror eq_refl))).
    + exact (by_mode _ _ c (infer_if _ _ _ _ _ (form phi C (andb_l (andb_l (andb_l H))))
               (tc phi u true (andb_r (andb_l (andb_l H)))) (tc phi v1 true (andb_r (andb_l H)))
               (tc phi v2 true (andb_r H)))).
    + destruct c; cbn in H; [exact (check_lam _ _ (tc phi t true H)) | discriminate].
    + exact (by_mode _ _ c
               (infer_app _ _ _ (tc phi t false (andb_l H)) (tc phi u true (andb_r H)))).
    + destruct c; cbn in H; [| discriminate].
      exact (check_pair _ _ _ (tc phi u true (andb_l H)) (tc phi v true (andb_r H))).
    + exact (by_mode _ _ c (infer_fst _ _ (tc phi t false H))).
    + exact (by_mode _ _ c (infer_snd _ _ (tc phi t false H))).
    + destruct c;
        [exact (check_plam _ _ (tc (cshift_ctx phi) t true H))
        | exact (infer_plam _ _ (tc (cshift_ctx phi) t false H))].
    + exact (by_mode _ _ c (infer_papp _ _ r (tc phi t false H))).
    + exact (by_mode _ _ c (infer_com _ _ _ _ _ _ _ (form (cshift_ctx phi) A (andb_l (andb_l H)))
               (tc (cshift a :: cshift_ctx phi) t true (andb_r (andb_l H)))
               (tc phi b true (andb_r H)))).
    + destruct c; [exact (check_abort phi) | discriminate].
    + destruct c; cbn in H; [| discriminate].
      exact (check_split _ _ _ _ _ (tc (a :: phi) t true (andb_l H))
               (tc (b :: phi) u true (andb_r H))).
    + destruct c; cbn in H; [| discriminate].
      exact (check_glue _ _ _ _ (decisive_of _ _ (andb_l (andb_l H)))
               (tc (a :: phi) t true (andb_r (andb_l H))) (tc phi u true (andb_r H))).
    + exact (by_mode _ _ c (infer_unglue _ _ _ _ (decisive_of _ _ (andb_l (andb_l H)))
               (tc (a :: phi) f true (andb_r (andb_l H))) (tc phi g false (andb_r H)))).
    + exact (by_mode _ tbase c
               (fun Gamma HG => infer_point phi Gamma tbase HG (or_introl eq_refl))).
    + exact (by_mode _ (tloop r) c (fun Gamma HG =>
               infer_point phi Gamma (tloop r) HG (or_intror (ex_intro _ r eq_refl)))).
    + exact (by_mode _ _ c (infer_s1ind _ _ _ _ _ (form phi C (andb_l (andb_l (andb_l H))))
               (tc phi b true (andb_r (andb_l (andb_l H))))
               (tc (cshift_ctx phi) l true (andb_r (andb_l H))) (tc phi x true (andb_r H)))).
Defined. (* computes: a decider, run by reduction *)
