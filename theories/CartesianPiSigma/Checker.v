(** C1c's bidirectional type checker: the fragment of terms whose
    [λ], pairs, [abort] and systems stand in checking positions, and a
    decider, by recursion on the syntax, that decides for a term of the
    fragment whether a type is well formed, which type it infers, and
    whether it has a given well-formed type.

    Source: Written here, following C1b's [Checker.v] (CartesianPaths),
    for the rules of [Typing.v], which follow Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §§2.4–2.13. Departure from
    C1b: C1c's [λ] and pairs carry no types, so a term whose [λ] is
    the head of an application has no type to infer from; the checker
    decides typing for the fragment where no such head occurs.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.CheckerRules, Stdlib.

    License: MIT. *)

From Stdlib Require Import Bool.
From Loquat.CartesianPiSigma Require Export CheckerRules.

(** * The fragment *)

(** [bidir t true]: [t] can be checked; [bidir t false]: its type can
    be inferred. A [λ], a pair, [abort] and a system are only checked,
    so they stand in checking positions, never as the head of an
    elimination. *)
Fixpoint bidir_ty (A : ty) : bool :=
  match A with
  | TBool => true
  | TPi A B | TSigma A B => bidir_ty A && bidir_ty B
  | TPath A a0 a1 => bidir_ty A && bidir a0 true && bidir a1 true
  end
with bidir (t : tm) (c : bool) : bool :=
  match t with
  | var _ | ttrue | tfalse => true
  | tif C u v1 v2 => bidir_ty C && bidir u true && bidir v1 true && bidir v2 true
  | lam t => c && bidir t true
  | app t u => bidir t false && bidir u true
  | pair u v => c && bidir u true && bidir v true
  | fst t | snd t | papp t _ => bidir t false
  | plam t => bidir t c
  | com A _ _ _ t b => bidir_ty A && bidir t true && bidir b true
  | abort => c
  | tsplit _ t _ u => c && bidir t true && bidir u true
  end.

(** * The decider *)

(** A term's decision in mode [c]: checking if [c], else inference;
    an inferred type is checked by conversion. *)
Definition in_mode (t : tm) (c : bool) : Type := if c then checks t else infers t.

Definition by_mode t c (i : infers t) : in_mode t c :=
  if c as c return in_mode t c then chk_of_inf t i else i.

Fixpoint form (A : ty) : bidir_ty A = true -> forms A
with tc (t : tm) : forall c, bidir t c = true -> in_mode t c.
Proof.
  - destruct A as [| A B | A B | A a0 a1]; cbn; intros H.
    + intros phi Gamma HG; left; now apply W_bool.
    + apply andb_prop in H as [HA HB]; exact (form_pi _ _ (form A HA) (form B HB)).
    + apply andb_prop in H as [HA HB]; exact (form_sigma _ _ (form A HA) (form B HB)).
    + apply andb_prop in H as [[HA H0]%andb_prop H1].
      exact (form_path _ _ _ (form A HA) (tc a0 true H0) (tc a1 true H1)).
  - destruct t as [n | | | C u v1 v2 | t | t u | u v | t | t | t | t r | A r r' a t b | | a t b u];
      intros c H; cbn in H.
    + exact (by_mode _ c (fun phi Gamma HG => infer_var phi Gamma n HG)).
    + exact (by_mode ttrue c (fun phi Gamma HG =>
               inleft (exist _ TBool (principal_bool _ _ _ HG (or_introl eq_refl))))).
    + exact (by_mode tfalse c (fun phi Gamma HG =>
               inleft (exist _ TBool (principal_bool _ _ _ HG (or_intror eq_refl))))).
    + apply andb_prop in H as [[[HC Hu]%andb_prop H1]%andb_prop H2].
      exact (by_mode _ c (infer_if _ _ _ _ (form C HC) (tc u true Hu) (tc v1 true H1)
                            (tc v2 true H2))).
    + destruct c; cbn in H; [exact (check_lam _ (tc t true H)) | discriminate].
    + apply andb_prop in H as [Ht Hu].
      exact (by_mode _ c (infer_app _ _ (tc t false Ht) (tc u true Hu))).
    + destruct c; cbn in H; [| discriminate].
      apply andb_prop in H as [Hu Hv]; exact (check_pair _ _ (tc u true Hu) (tc v true Hv)).
    + exact (by_mode _ c (infer_fst _ (tc t false H))).
    + exact (by_mode _ c (infer_snd _ (tc t false H))).
    + destruct c; [exact (check_plam _ (tc t true H)) | exact (infer_plam _ (tc t false H))].
    + exact (by_mode _ c (infer_papp _ r (tc t false H))).
    + apply andb_prop in H as [[HA Ht]%andb_prop Hb].
      exact (by_mode _ c (infer_com _ _ _ _ _ _ (form A HA) (tc t true Ht) (tc b true Hb))).
    + destruct c; [exact check_abort | discriminate].
    + destruct c; cbn in H; [| discriminate].
      apply andb_prop in H as [Ht Hu]; exact (check_split _ _ _ _ (tc t true Ht) (tc u true Hu)).
Defined. (* computes: a decider, run by reduction *)
