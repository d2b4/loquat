(** C4's bidirectional type checker on closures: the fragment of terms
    whose [λ], pairs, path abstractions, [abort], systems and [glue]
    stand in checking positions, and whose terms that read the head of a
    type (eliminations, the introductions checked against one,
    decodings, lifts and the codes of type formers, [glue] and
    [unglue]) stand under absurd hypotheses or pointed ones, [glue] and
    [unglue] under pointed ones only when these do not entail their
    cofibration (decision of 2026-11-07 on part (e3c)); and a decider,
    by recursion on the syntax, that decides for a term of the fragment
    whether a type is well formed, whether it has a type and at which
    closure, and whether it has the type of a given closure, at every
    context related to the closures it is given ([forms], [infers],
    [checks]). The hypotheses are read as absurd or pointed by
    CheckerView.v's [head_view] and [glue_view], and the cases under
    each combined by its [by_head] and [by_glue]. The fragment depends
    on the hypotheses a subterm stands under, which the recursion
    carries. Part (e3e1) of
    C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, following C3's Checker.v (CartesianCircle),
    its [bidir] and [tc], with the cases of C4's universes, decodings,
    lifts and codes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianUniverses Require Import Syntax CheckerCases CheckerBool CheckerLam CheckerPair CheckerElim
  CheckerElimPointed CheckerPath CheckerPlam CheckerPlamPointed CheckerUniv CheckerCodes CheckerCodePath CheckerGlue
  CheckerGlueCheck CheckerGlueCheckPointed CheckerUnglue CheckerUngluePointed CheckerSplit CheckerS1 CheckerCom
  CheckerView.
Import ListNotations.

(** * The fragment *)

(** [bidir φ t true]: [t] can be checked under [φ]; [bidir φ t false]:
    its type can be inferred. *)
Fixpoint bidir_ty (phi : list cof) (A : ty) : bool :=
  match A with
  | TBool | TS1 | TU _ => true
  | TPi A B | TSigma A B => bidir_ty phi A && bidir_ty phi B
  | TPath A a0 a1 => bidir_ty (cshift_ctx phi) A && bidir phi a0 true && bidir phi a1 true
  | TGlue a T f B => bidir_ty phi B && bidir_ty (a :: phi) T && bidir (a :: phi) f true
  | TEl a => headb phi && bidir phi a false
  end
with bidir (phi : list cof) (t : tm) (c : bool) : bool :=
  match t with
  | var _ | ttrue | tfalse | tbase | tloop _ | cU _ _ | cbool _ | cs1 _ => true
  | tif C u v1 v2 => bidir_ty phi C && bidir phi u true && bidir phi v1 true && bidir phi v2 true
  | lam t => c && headb phi && bidir phi t true
  | app t u => headb phi && bidir phi t false && bidir phi u true
  | pair u v => c && headb phi && bidir phi u true && bidir phi v true
  | fst t | snd t | papp t _ | clift t => headb phi && bidir phi t false
  | plam t => c && headb phi && bidir (cshift_ctx phi) t true
  | com A _ _ a t b =>
      bidir_ty (cshift_ctx phi) A && bidir (cshift a :: cshift_ctx phi) t true && bidir phi b true
  | abort => c
  | tsplit a t b u => c && bidir (a :: phi) t true && bidir (b :: phi) u true
  | glue a t u => c && glueb phi a && bidir (a :: phi) t true && bidir phi u true
  | unglue a f g => glueb phi a && bidir (a :: phi) f true && bidir phi g false
  | s1ind C b l x =>
      bidir_ty phi C && bidir phi b true && bidir (cshift_ctx phi) l true && bidir phi x true
  | cpi a b | csigma a b => headb phi && bidir phi a false && bidir phi b true
  | cpath a a0 a1 => headb phi && bidir (cshift_ctx phi) a false && bidir phi a0 true && bidir phi a1 true
  | cglue c t f b => headb phi && bidir (c :: phi) t true && bidir (c :: phi) f true && bidir phi b false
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
  - destruct A as [| A B | A B | A a0 a1 | a T f B | | l | a]; cbn; intros H.
    + exact (form_bool phi).
    + exact (form_pi _ _ _ (form phi A (andb_l H)) (form phi B (andb_r H))).
    + exact (form_sigma _ _ _ (form phi A (andb_l H)) (form phi B (andb_r H))).
    + exact (form_path _ _ _ _ (form (cshift_ctx phi) A (andb_l (andb_l H)))
               (tc phi a0 true (andb_r (andb_l H))) (tc phi a1 true (andb_r H))).
    + exact (form_glue _ _ _ _ _ (form phi B (andb_l (andb_l H)))
               (form (a :: phi) T (andb_r (andb_l H))) (tc (a :: phi) f true (andb_r H))).
    + exact (form_s1 phi).
    + exact (form_univ phi l).
    + exact (by_head (fun phi => infers phi a -> forms phi (TEl a)) (fun phi => form_el_absurd phi a)
               (fun phi F theta => form_el_pointed phi F theta a) phi (of_some _ (andb_l H))
               (tc phi a false (andb_r H))).
  - destruct t as [n | | | C u v1 v2 | t | t u | u v | t | t | t | t r | A r r' a t b | | a t b u
      | a t u | a f g | | r | C b l x | l j | l | l | a b | a b | a a0 a1 | a t f b | a]; intros c H; cbn in H.
    + exact (by_mode _ _ c (fun D _ => infer_var phi D n)).
    + exact (by_mode _ ttrue c (infer_bool phi ttrue (or_introl eq_refl))).
    + exact (by_mode _ tfalse c (infer_bool phi tfalse (or_intror eq_refl))).
    + exact (by_mode _ _ c (infer_if _ _ _ _ _ (form phi C (andb_l (andb_l (andb_l H))))
               (tc phi u true (andb_r (andb_l (andb_l H)))) (tc phi v1 true (andb_r (andb_l H)))
               (tc phi v2 true (andb_r H)))).
    + destruct c; cbn in H; [| discriminate].
      exact (by_head (fun phi => checks phi t -> checks phi (lam t)) (fun phi => check_lam_absurd phi t)
               (fun phi F theta => check_lam_pointed phi F theta t) phi (of_some _ (andb_l H))
               (tc phi t true (andb_r H))).
    + exact (by_mode _ _ c (by_head (fun phi => infers phi t -> checks phi u -> infers phi (app t u))
               (fun phi => infer_app_absurd phi t u) (fun phi F theta => infer_app_pointed phi F theta t u) phi
               (of_some _ (andb_l (andb_l H))) (tc phi t false (andb_r (andb_l H))) (tc phi u true (andb_r H)))).
    + destruct c; cbn in H; [| discriminate].
      exact (by_head (fun phi => checks phi u -> checks phi v -> checks phi (pair u v))
               (fun phi => check_pair_absurd phi u v) (fun phi F theta => check_pair_pointed phi F theta u v) phi
               (of_some _ (andb_l (andb_l H))) (tc phi u true (andb_r (andb_l H))) (tc phi v true (andb_r H))).
    + exact (by_mode _ _ c (by_head (fun phi => infers phi t -> infers phi (fst t))
               (fun phi Hb it => Datatypes.fst (infer_proj_absurd phi t Hb it))
               (fun phi F theta => infer_fst_pointed phi F theta t) phi
               (of_some _ (andb_l H)) (tc phi t false (andb_r H)))).
    + exact (by_mode _ _ c (by_head (fun phi => infers phi t -> infers phi (snd t))
               (fun phi Hb it => Datatypes.snd (infer_proj_absurd phi t Hb it))
               (fun phi F theta => infer_snd_pointed phi F theta t) phi
               (of_some _ (andb_l H)) (tc phi t false (andb_r H)))).
    + destruct c; cbn in H; [| discriminate].
      exact (by_head (fun phi => checks (cshift_ctx phi) t -> checks phi (plam t))
               (fun phi => check_plam_absurd phi t) (fun phi F theta => check_plam_pointed phi F theta t) phi
               (of_some _ (andb_l H)) (tc (cshift_ctx phi) t true (andb_r H))).
    + exact (by_mode _ _ c (by_head (fun phi => infers phi t -> infers phi (papp t r))
               (fun phi => infer_papp_absurd phi t r) (fun phi F theta => infer_papp_pointed phi F theta t r) phi
               (of_some _ (andb_l H)) (tc phi t false (andb_r H)))).
    + exact (by_mode _ _ c (infer_com _ _ _ _ _ _ _ (form (cshift_ctx phi) A (andb_l (andb_l H)))
               (tc (cshift a :: cshift_ctx phi) t true (andb_r (andb_l H))) (tc phi b true (andb_r H)))).
    + destruct c; [exact (check_abort phi) | discriminate].
    + destruct c; cbn in H; [| discriminate].
      exact (check_split _ _ _ _ _ (tc (a :: phi) t true (andb_l H)) (tc (b :: phi) u true (andb_r H))).
    + destruct c; cbn in H; [| discriminate].
      exact (by_glue a (fun phi => checks (a :: phi) t -> checks phi u -> checks phi (glue a t u))
               (fun phi => check_glue_absurd phi a t u) (fun phi F theta HF Hs He Na => check_glue_pointed phi F theta
               a t u HF Hs He Na) phi (of_some _ (andb_l (andb_l H))) (tc (a :: phi) t true (andb_r (andb_l H)))
               (tc phi u true (andb_r H))).
    + exact (by_mode _ _ c (by_glue a (fun phi => checks (a :: phi) f -> infers phi g -> infers phi (unglue a f g))
               (fun phi => infer_unglue_absurd phi a f g) (fun phi F theta HF Hs He Na => infer_unglue_pointed phi F
               theta a f g HF Hs He Na) phi (of_some _ (andb_l (andb_l H))) (tc (a :: phi) f true (andb_r (andb_l H)))
               (tc phi g false (andb_r H)))).
    + exact (by_mode _ tbase c (infer_point phi tbase (or_introl eq_refl))).
    + exact (by_mode _ (tloop r) c (infer_point phi (tloop r) (or_intror (ex_intro _ r eq_refl)))).
    + exact (by_mode _ _ c (infer_s1ind _ _ _ _ _ (form phi C (andb_l (andb_l (andb_l H))))
               (tc phi b true (andb_r (andb_l (andb_l H)))) (tc (cshift_ctx phi) l true (andb_r (andb_l H)))
               (tc phi x true (andb_r H)))).
    + exact (by_mode _ _ c (infer_cU phi l j)).
    + exact (by_mode _ _ c (infer_cbool phi l)).
    + exact (by_mode _ _ c (infer_cs1 phi l)).
    + exact (by_mode _ _ c (by_head (fun phi => infers phi a -> checks phi b -> infers phi (cpi a b))
               (fun phi Hb => infer_cpi phi a b (or_intror Hb)) (fun phi F theta => infer_cpi_pointed phi F theta a b)
               phi (of_some _ (andb_l (andb_l H))) (tc phi a false (andb_r (andb_l H))) (tc phi b true (andb_r H)))).
    + exact (by_mode _ _ c (by_head (fun phi => infers phi a -> checks phi b -> infers phi (csigma a b))
               (fun phi Hb => infer_csigma phi a b (or_intror Hb))
               (fun phi F theta => infer_csigma_pointed phi F theta a b) phi
               (of_some _ (andb_l (andb_l H))) (tc phi a false (andb_r (andb_l H))) (tc phi b true (andb_r H)))).
    + exact (by_mode _ _ c (by_head
               (fun phi => infers (cshift_ctx phi) a -> checks phi a0 -> checks phi a1 -> infers phi (cpath a a0 a1))
               (fun phi Hb => infer_cpath phi a a0 a1 (or_intror Hb))
               (fun phi F theta => infer_cpath_pointed phi F theta a a0 a1) phi
               (of_some _ (andb_l (andb_l (andb_l H)))) (tc (cshift_ctx phi) a false (andb_r (andb_l (andb_l H))))
               (tc phi a0 true (andb_r (andb_l H))) (tc phi a1 true (andb_r H)))).
    + exact (by_mode _ _ c (by_head
               (fun phi => checks (a :: phi) t -> checks (a :: phi) f -> infers phi b -> infers phi (cglue a t f b))
               (fun phi Hb => infer_cglue phi a t f b (or_intror Hb))
               (fun phi F theta => infer_cglue_pointed phi F theta a t f b) phi
               (of_some _ (andb_l (andb_l (andb_l H)))) (tc (a :: phi) t true (andb_r (andb_l (andb_l H))))
               (tc (a :: phi) f true (andb_r (andb_l H))) (tc phi b false (andb_r H)))).
    + exact (by_mode _ _ c (by_head (fun phi => infers phi a -> infers phi (clift a))
               (fun phi => infer_clift_absurd phi a) (fun phi F theta => infer_clift_pointed phi F theta a) phi
               (of_some _ (andb_l H)) (tc phi a false (andb_r H)))).
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** A [λ] is checked, not inferred; an application is out of the
    fragment under a disjunction of two faces. *)
Example bidir_lam : bidir [] (lam (var 0)) true = true /\ bidir [] (lam (var 0)) false = false.
Proof. vm_compute; split; reflexivity. Qed.

Example bidir_split_app : bidir [cor (ceq (dvar 0) d0) (ceq (dvar 0) d1)] (app (var 0) ttrue) false = false.
Proof. vm_compute; reflexivity. Qed.

(** The code of the booleans infers a closure at the empty context. *)
Example tc_cbool Ex : if tc [] (cbool 0) false eq_refl [] Ex then True else False.
Proof. exact I. Qed.
