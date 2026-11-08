(** The case of [glue] in C4's checker on closures, checked under no
    hypotheses when they do not entail its cofibration, and under
    absurd ones. Under no hypotheses, the closure's head is read as a
    Glue type whose cofibration does not hold (CheckerGlueHead.v's
    [read_glue]); a type related to it is equal to a Glue type whose
    cofibration does not hold, and the two Glue types agree
    (InjectivityGlue.v's [glue_inj], [glue_check_inv]), so [glue]'s
    cofibration is compared with the closure's, its part at the base
    checked at the closure's base, its part at the fiber at the
    closure's fiber under its cofibration (CheckerGlueParts.v's
    [crel_glue_base] and [crel_glue_fiber]), and the equivalence's
    function applied to the one compared with the other by their
    readings face by face (CheckerGlueEquiv.v's [glue_fun_eq])
    ([check_glue_nil]). Under absurd hypotheses, the parts are checked
    at the booleans ([check_glue_absurd]). Part (e3d3d3d3a) of C4's
    Dec (docs/plans/c4-dec.md).

    Source: Written here, following C3's CheckerGlue.v
    (CartesianCircle), its [glue_check_inv] and [check_glue], for
    closures, as CheckerPlam.v's [check_plam_nil].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import Presupposition TermInversion Restriction InjectivityGlue CheckerCtxCof
  CheckerSyn CheckerCases CheckerBool CheckerShift CheckerGlueHead CheckerGlueParts CheckerGlueEquiv.
Import ListNotations.

(** * Inversion at a Glue type *)

(** The functions of equal equivalences applied to one term are equal. *)
Lemma equiv_fun_eq phi Gamma T B f f' t :
  tm_eq phi Gamma f f' (equiv T B) -> has_ty phi Gamma t T ->
  tm_eq phi Gamma (app (equiv_fun f) t) (app (equiv_fun f') t) B.
Proof.
  intros Ef Ht; pose proof (E_app _ _ _ _ _ _ _ _ (E_fst _ _ _ _ _ _ Ef) (Typing.E_refl _ _ _ _ Ht)) as H.
  now rewrite ty_subst1_shift in H.
Qed.

(** Under no hypotheses, a [glue] whose cofibration does not hold, typed
    at a type equal to a Glue type whose cofibration does not hold, has
    a cofibration equivalent to the type's, its parts typed at the
    type's base and fiber, and the type's function applied to the one
    equal to the other. *)
Lemma glue_check_inv Gamma a t u T c X f B : ~ entails [] a -> ~ entails [] c ->
  ty_eq [] Gamma T (TGlue c X f B) -> has_ty [] Gamma (glue a t u) T ->
  entails [a] c /\ entails [c] a /\ has_ty [] Gamma u B /\ has_ty [a] Gamma t X /\
  tm_eq [a] Gamma (app (equiv_fun f) t) u B.
Proof.
  intros Na Nc E H; destruct (has_ty_inv _ _ _ _ H) as (Y & (T0 & f0 & B0 & -> & _ & Hu & Ht & Ef) & EY).
  destruct (glue_inj _ _ _ _ _ _ _ _ _ Na Nc (TE_trans _ _ _ _ _ EY E)) as (Ha & Ha' & EB & ET & _ & Eff).
  split; [exact Ha | split; [exact Ha' | split; [exact (T_conv _ _ _ _ _ Hu EB) |]]].
  split; [exact (T_conv _ _ _ _ _ Ht ET) |].
  apply (E_conv _ _ _ _ B0); [| exact (ty_eq_cof_le _ _ _ _ _ EB (cof_le_tl _ a))].
  apply (E_trans _ _ _ (app (equiv_fun f0) t)); [apply E_sym; exact (equiv_fun_eq _ _ _ _ _ _ _ Eff Ht) | exact Ef].
Qed.

(** * Under no hypotheses *)

(** By the closure's reading as a Glue type: the cofibrations compared,
    the parts checked at the closure's base and fiber, and the
    equivalence's function applied compared by the readings. *)
Definition check_glue_nil a t u : ~ entails [] a -> checks [a] t -> checks [] u -> checks [] (glue a t u).
Proof.
  intros Na ct cu D [[A rho] delta] Ex.
  destruct (read_glue _ _ _ _ Ex) as [[[[[[[a' T'] f'] B'] rho'] delta'] (Hd & Ew & Hs)] | Hn];
    [| right; intros Gamma T HG HT (Y & (T0 & f0 & B0 & -> & _) & E)%has_ty_inv; exact (Hn _ _ HG HT _ _ _ _ Na E)].
  assert (Pp : forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T -> exists c X f B,
    ~ entails [] c /\ ty_eq [] Gamma T (TGlue c X f B) /\ ty_of [] Gamma (B', rho', delta') B /\
    entails [c] (csubst delta' a') /\ entails [csubst delta' a'] c).
  { intros Gamma T HG HT; destruct (Hs _ _ HG HT) as (c & X & f & B & Nc & E), Ew as (m & Ew); exists c, X, f, B.
    destruct (crel_glue_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (crel_ty_of_cof_nil _ _ _ (proj2 HT)) (TE_sym _ _ _ _ E)
      Nc Ew Hd) as (CB & H1 & H2).
    split; [exact Nc | split; [exact E | split; [split | exact (conj H1 H2)]]].
    - exact (proj1 (wf_glue_inv _ _ _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E)))).
    - exact (crel_ty_cof_nil _ _ _ CB). }
  destruct (entails_dec [a] (csubst delta' a')) as [Ha | N];
    [| right; intros Gamma T HG HT H; destruct (Pp _ _ HG HT) as (c & X & f & B & Nc & E & _ & H1 & _);
       apply N, (entails_le _ _ _ H1); intros x [<- | []]; exact (proj1 (glue_check_inv _ _ _ _ _ _ _ _ _ Na Nc E H))].
  destruct (entails_dec [csubst delta' a'] a) as [Ha' | N];
    [| right; intros Gamma T HG HT H; destruct (Pp _ _ HG HT) as (c & X & f & B & Nc & E & _ & _ & H2);
       apply N, (entails_le _ _ _ (proj1 (proj2 (glue_check_inv _ _ _ _ _ _ _ _ _ Na Nc E H))));
       intros x [<- | []]; exact H2].
  assert (Hac : forall c, entails [csubst delta' a'] c -> entails [a] c)
    by (intros c H; apply (entails_le _ _ _ H); intros x [<- | []]; exact Ha).
  assert (Hca : forall c, entails [c] (csubst delta' a') -> entails [c] a)
    by (intros c H; apply (entails_le _ _ _ Ha'); intros x [<- | []]; exact H).
  pose (L := fun Gamma (HG : ctx_of [] D Gamma) => ctx_of_le _ _ _ _ (cof_le_tl [] a) HG).
  assert (Pf : forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T -> forall c X f B,
    ~ entails [] c -> ty_eq [] Gamma T (TGlue c X f B) -> entails [csubst delta' a'] c ->
    ty_of [a] Gamma (T', rho', delta') X).
  { intros Gamma T HG HT c X f B Nc E H2; pose proof (Hac _ H2) as Hc; destruct Ew as (m & Ew).
    split; [| exact (crel_glue_fiber [a] _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (crel_ty_of_cof_nil _ _ _ (proj2 HT))
      (TE_sym _ _ _ _ E) Nc Ew Hd Hc)].
    destruct (wf_glue_inv _ _ _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E))) as (_ & HX & _).
    assert (Le : cof_le [a] [c]) by (intros x [<- | []]; exact Hc).
    exact (proj1 (proj2 judg_cof_le) _ _ _ HX _ Le). }
  assert (Exu : exists Gamma B, ctx_of [] D Gamma /\ ty_of [] Gamma (B', rho', delta') B)
    by (destruct Ex as (Gamma & T & HG & HT); destruct (Pp _ _ HG HT) as (c & X & f & B & _ & _ & HB & _);
        exists Gamma, B; exact (conj HG HB)).
  destruct (cu _ _ Exu) as [Hu | Nu];
    [| right; intros Gamma T HG HT H; destruct (Pp _ _ HG HT) as (c & X & f & B & Nc & E & HB & _);
       exact (Nu _ _ HG HB (proj1 (proj2 (proj2 (glue_check_inv _ _ _ _ _ _ _ _ _ Na Nc E H)))))].
  assert (Ext : exists Gamma X, ctx_of [a] D Gamma /\ ty_of [a] Gamma (T', rho', delta') X)
    by (destruct Ex as (Gamma & T & HG & HT); destruct (Pp _ _ HG HT) as (c & X & f & B & Nc & E & _ & _ & H2);
        exists Gamma, X; exact (conj (L _ HG) (Pf _ _ HG HT _ _ _ _ Nc E H2))).
  destruct (ct _ _ Ext) as [Ht | Nt];
    [| right; intros Gamma T HG HT H; destruct (Pp _ _ HG HT) as (c & X & f & B & Nc & E & _ & _ & H2);
       exact (Nt _ _ (L _ HG) (Pf _ _ HG HT _ _ _ _ Nc E H2)
         (proj1 (proj2 (proj2 (proj2 (glue_check_inv _ _ _ _ _ _ _ _ _ Na Nc E H))))))].
  assert (Pe : forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T -> forall c X f B,
    ~ entails [] c -> ty_eq [] Gamma T (TGlue c X f B) -> ty_of [] Gamma (B', rho', delta') B ->
    entails [csubst delta' a'] c -> has_ty [a] Gamma t X /\ has_ty [a] Gamma u B /\
    (tm_eq [a] Gamma (app (equiv_fun f) t) u B <->
     Forall (read_face D B' rho' delta' u (glue_fun_at D f' rho' delta' t)) (choices (map nf [a])))).
  { intros Gamma T HG HT c X f B Nc E HB H2; destruct Ew as (m & Ew).
    pose proof (Ht _ _ (L _ HG) (Pf _ _ HG HT _ _ _ _ Nc E H2)) as Ht0.
    pose proof (has_ty_cof_weaken _ a _ _ _ (Hu _ _ HG HB)) as Hu0.
    split; [exact Ht0 | split; [exact Hu0 |]].
    exact (glue_fun_eq [a] _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (L _ HG) (crel_ty_of_cof_nil _ _ _ (proj2 HT))
      (TE_sym _ _ _ _ E) Nc Ew Hd (Hac _ H2) Ht0 Hu0). }
  assert (Rd : forall F, In F (choices (map nf [a])) ->
    read_face_reads D B' rho' delta' u (glue_fun_at D f' rho' delta' t) F).
  { destruct Ex as (Gamma & T & HG & HT), Ew as (m & Ew); destruct (Pp _ _ HG HT) as (c & X & f & B & Nc & E & HB & _ & H2).
    destruct (Pe _ _ HG HT _ _ _ _ Nc E HB H2) as (Ht0 & Hu0 & _).
    exact (glue_fun_reads [a] _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (L _ HG) (crel_ty_of_cof_nil _ _ _ (proj2 HT))
      (TE_sym _ _ _ _ E) Nc Ew Hd (Hac _ H2) Ht0 Hu0). }
  destruct (read_faces_dec _ _ _ _ _ _ _ Rd) as [R | NR].
  - left; intros Gamma T HG HT; destruct (Pp _ _ HG HT) as (c & X & f & B & Nc & E & HB & H1 & H2).
    destruct (Pe _ _ HG HT _ _ _ _ Nc E HB H2) as (Ht0 & _ & Hq).
    destruct (glue_cof_conv _ _ _ _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E)) (Hca _ H1) (Hac _ H2)) as [Wa Ea].
    refine (T_conv _ _ _ _ _ (T_glue _ _ _ _ _ _ _ _ Wa (Hu _ _ HG HB) Ht0 (proj2 Hq R)) _).
    exact (TE_trans _ _ _ _ _ Ea (TE_sym _ _ _ _ E)).
  - right; intros Gamma T HG HT H; destruct (Pp _ _ HG HT) as (c & X & f & B & Nc & E & HB & _ & H2).
    destruct (Pe _ _ HG HT _ _ _ _ Nc E HB H2) as (_ & _ & Hq).
    exact (NR (proj1 Hq (proj2 (proj2 (proj2 (proj2 (glue_check_inv _ _ _ _ _ _ _ _ _ Na Nc E H))))))).
Defined. (* computes: a decider, run by reduction *)

(** * Under absurd hypotheses *)

(** The parts at the booleans, and the type that of the booleans glued
    to themselves by [abort]. *)
Definition check_glue_absurd phi a t u : entails phi cbot -> checks (a :: phi) t -> checks phi u ->
  checks phi (glue a t u).
Proof.
  intros Hb ct cu D C Ex; pose proof (entails_bot_cons _ a Hb) as Hb'.
  pose (L := fun Gamma (HG : ctx_of phi D Gamma) => ctx_of_le _ _ _ _ (cof_le_tl phi a) HG).
  pose (WB := fun Gamma (HG : ctx_of phi D Gamma) => W_bool _ _ (proj1 HG)).
  pose (WB' := fun Gamma (HG : ctx_of phi D Gamma) => W_bool _ _ (proj1 (L _ HG))).
  assert (Exu : exists Gamma A, ctx_of phi D Gamma /\ ty_of phi Gamma (syn_clo D TBool) A)
    by (destruct Ex as (Gamma & _ & HG & _); exists Gamma, TBool; exact (conj HG (ty_of_syn _ _ _ _ HG (WB _ HG)))).
  assert (Ext : exists Gamma A, ctx_of (a :: phi) D Gamma /\ ty_of (a :: phi) Gamma (syn_clo D TBool) A)
    by (destruct Ex as (Gamma & _ & HG & _); exists Gamma, TBool;
        exact (conj (L _ HG) (ty_of_syn _ _ _ _ (L _ HG) (WB' _ HG)))).
  destruct (cu _ _ Exu) as [Hu | Nu];
    [| right; intros Gamma T HG _ (Y & (T0 & f0 & B0 & -> & W0 & Hu0 & _) & _)%has_ty_inv;
       apply (Nu _ _ HG (ty_of_syn _ _ _ _ HG (WB _ HG)));
       exact (T_conv _ _ _ _ _ Hu0 (TE_absurd _ _ _ _ Hb (proj1 (wf_glue_inv _ _ _ _ _ _ W0)) (WB _ HG)))].
  destruct (ct _ _ Ext) as [Ht | Nt];
    [| right; intros Gamma T HG _ (Y & (T0 & f0 & B0 & -> & W0 & _ & Ht0 & _) & _)%has_ty_inv;
       apply (Nt _ _ (L _ HG) (ty_of_syn _ _ _ _ (L _ HG) (WB' _ HG)));
       exact (T_conv _ _ _ _ _ Ht0 (TE_absurd _ _ _ _ Hb' (proj1 (proj2 (wf_glue_inv _ _ _ _ _ _ W0))) (WB' _ HG)))].
  left; intros Gamma T HG (WT & _).
  pose proof (Hu _ _ HG (ty_of_syn _ _ _ _ HG (WB _ HG))) as Hu0.
  pose proof (Ht _ _ (L _ HG) (ty_of_syn _ _ _ _ (L _ HG) (WB' _ HG))) as Ht0.
  pose proof (T_abort _ _ _ Hb' (equiv_wf _ _ _ _ (WB' _ HG) (WB' _ HG))) as Hf.
  pose proof (W_glue _ _ _ _ _ _ (WB _ HG) (WB' _ HG) Hf) as HW.
  refine (T_conv _ _ _ _ _ (T_glue _ _ _ _ _ _ _ _ HW Hu0 Ht0 _) (TE_absurd _ _ _ _ Hb HW WT)).
  exact (E_trans _ _ _ abort _ _ (Typing.E_absurd _ _ _ _ Hb' (has_ty_equiv_app _ _ _ _ _ _ Hf Ht0))
    (E_sym _ _ _ _ _ (Typing.E_absurd _ _ _ _ Hb' (has_ty_cof_weaken _ _ _ _ _ Hu0)))).
Defined. (* computes: a decider, run by reduction *)
