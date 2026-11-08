(** The case of [unglue] in C4's checker on closures, inferred under no
    hypotheses when they do not entail its cofibration, and under
    absurd ones. Under no hypotheses, the closure inferred for the
    argument has its head read as a Glue type whose cofibration does
    not hold (CheckerGlueHead.v's [read_glue]); the argument's
    principal type is equal to a Glue type whose cofibration does not
    hold, which agrees with the one of any typing of [unglue]
    (InjectivityGlue.v's [glue_inj], [unglue_infer_inv]), so
    [unglue]'s cofibration is compared with the closure's, its
    equivalence checked at the closure's equivalence type under its
    cofibration (CheckerGlueParts.v's [crel_glue_equiv_cof]) and
    compared with the type's equivalence by their readings face by face
    (CheckerGlueEquivEq.v's [glue_equiv_eq]), and the closure's base is
    inferred ([infer_unglue_nil]). Under absurd hypotheses, the
    equivalence is checked at the booleans' and the booleans are
    inferred ([infer_unglue_absurd]). Part (e3d3d3d3b) of C4's Dec
    (docs/plans/c4-dec.md).

    Source: Written here, following C3's CheckerGlue.v
    (CartesianCircle), its [unglue_infer_inv] and [infer_unglue], for
    closures, as CheckerGlueCheck.v's [check_glue_nil].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import Presupposition TermInversion Restriction KanSystems InjectivityGlue CheckerCtx
  CheckerCtxCof CheckerSyn CheckerCases CheckerBool CheckerShift CheckerElim CheckerGlueHead CheckerGlueParts
  CheckerGlueEquiv CheckerGlueEquivEq.
Import ListNotations.

(** * Inversion at a Glue type *)

(** Under no hypotheses, an [unglue] whose cofibration does not hold,
    whose argument's principal type is equal to a Glue type whose
    cofibration does not hold, has a cofibration equivalent to the
    type's, its equivalence typed at the type's equivalence type and
    equal there to the type's equivalence, and the type's base as its
    type. *)
Lemma unglue_infer_inv Gamma a f g P c X h B Z : ~ entails [] a -> ~ entails [] c ->
  ty_eq [] Gamma (TGlue c X h B) P -> (forall Y, has_ty [] Gamma g Y -> ty_eq [] Gamma P Y) ->
  has_ty [] Gamma (unglue a f g) Z ->
  entails [a] c /\ entails [c] a /\ has_ty [a] Gamma f (equiv X B) /\ tm_eq [a] Gamma h f (equiv X B) /\
  ty_eq [] Gamma B Z.
Proof.
  intros Na Nc E Hp H; destruct (has_ty_inv _ _ _ _ H) as (Y & (T0 & _ & Hf & Hg) & EZ).
  destruct (glue_inj _ _ _ _ _ _ _ _ _ Nc Na (TE_trans _ _ _ _ _ E (Hp _ Hg))) as (Hc & Ha & EB & _ & EE & Eh).
  assert (Le : cof_le [a] [c]) by (intros x [<- | []]; exact Ha).
  split; [exact Ha | split; [exact Hc | split]].
  - exact (T_conv _ _ _ _ _ Hf (TE_sym _ _ _ _ (ty_eq_cof_le _ _ _ _ _ EE Le))).
  - exact (conj (tm_eq_cof_le _ _ _ _ _ _ Eh Le) (TE_trans _ _ _ _ _ EB EZ)).
Qed.

(** * Under no hypotheses *)

(** By the reading of the argument's closure as a Glue type: the
    cofibrations compared, the equivalence checked at the closure's
    equivalence type and compared with the type's by the readings, and
    the closure's base inferred. *)
Definition infer_unglue_nil a f g : ~ entails [] a -> checks [a] f -> infers [] g -> infers [] (unglue a f g).
Proof.
  intros Na cf ig D Ex.
  destruct (ig _ Ex) as [[[[A rho] delta] HC] | N];
    [| right; intros Gamma HG Z (Y & (T0 & _ & _ & Hg) & _)%has_ty_inv; exact (N _ HG _ Hg)].
  destruct (read_glue _ _ _ _ (ex_ty_of_inferred _ _ _ _ Ex HC))
    as [[[[[[[a' T'] f'] B'] rho'] delta'] (Hd & Ew & Hs)] | Hn];
    [| right; intros Gamma HG Z (Y & (T0 & _ & _ & Hg) & _)%has_ty_inv; destruct (HC _ HG) as (P & (HP & Hp) & H);
       exact (Hn _ _ HG (conj (has_ty_wf_ty _ _ _ _ HP) H) _ _ _ _ Na (TE_sym _ _ _ _ (Hp _ Hg)))].
  assert (Pp : forall Gamma, ctx_of [] D Gamma -> exists P c X h B, principal [] Gamma g P /\ ~ entails [] c /\
    ty_eq [] Gamma (TGlue c X h B) P /\ crel_ty Gamma P (A, rho, delta) /\ crel_ty Gamma B (B', rho', delta') /\
    entails [c] (csubst delta' a') /\ entails [csubst delta' a'] c).
  { intros Gamma HG; destruct (HC _ HG) as (P & Hpr & H), Ew as (m & Ew).
    destruct (Hs _ _ HG (conj (has_ty_wf_ty _ _ _ _ (proj1 Hpr)) H)) as (c & X & h & B & Nc & E).
    pose proof (crel_ty_of_cof_nil _ _ _ H) as H0.
    destruct (crel_glue_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0 (TE_sym _ _ _ _ E) Nc Ew Hd) as (CB & H1 & H2).
    exists P, c, X, h, B; exact (conj Hpr (conj Nc (conj (TE_sym _ _ _ _ E) (conj H0 (conj CB (conj H1 H2)))))). }
  destruct (entails_dec [a] (csubst delta' a')) as [Ha | N];
    [| right; intros Gamma HG Z H; destruct (Pp _ HG) as (P & c & X & h & B & (_ & Hp) & Nc & E & _ & _ & H1 & _);
       apply N, (entails_le _ _ _ H1); intros x [<- | []];
       exact (proj1 (unglue_infer_inv _ _ _ _ _ _ _ _ _ _ Na Nc E Hp H))].
  destruct (entails_dec [csubst delta' a'] a) as [Ha' | N];
    [| right; intros Gamma HG Z H; destruct (Pp _ HG) as (P & c & X & h & B & (_ & Hp) & Nc & E & _ & _ & _ & H2);
       apply N, (entails_le _ _ _ (proj1 (proj2 (unglue_infer_inv _ _ _ _ _ _ _ _ _ _ Na Nc E Hp H))));
       intros x [<- | []]; exact H2].
  assert (Hac : forall c, entails [csubst delta' a'] c -> entails [a] c)
    by (intros c H; apply (entails_le _ _ _ H); intros x [<- | []]; exact Ha).
  assert (Hca : forall c, entails [c] (csubst delta' a') -> entails [c] a)
    by (intros c H; apply (entails_le _ _ _ Ha'); intros x [<- | []]; exact H).
  pose (L := fun Gamma (HG : ctx_of [] D Gamma) => ctx_of_le _ _ _ _ (cof_le_tl [] a) HG).
  assert (Pf : forall Gamma P c X h B, ctx_of [] D Gamma -> ~ entails [] c -> ty_eq [] Gamma (TGlue c X h B) P ->
    crel_ty Gamma P (A, rho, delta) -> entails [csubst delta' a'] c ->
    ty_of [a] Gamma (equiv T' B', rho', delta') (equiv X B)).
  { intros Gamma P c X h B HG Nc E H0 H2; pose proof (Hac _ H2) as Hc; destruct Ew as (m & Ew).
    split; [| exact (crel_glue_equiv_cof [a] _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0 E Nc Ew Hd Hc)].
    destruct (wf_glue_inv _ _ _ _ _ _ (proj1 (ty_eq_wf_ty _ _ _ _ E))) as (_ & _ & Hh).
    assert (Le : cof_le [a] [c]) by (intros x [<- | []]; exact Hc).
    exact (proj1 (proj2 judg_cof_le) _ _ _ (has_ty_wf_ty _ _ _ _ Hh) _ Le). }
  assert (Exf : exists Gamma Q, ctx_of [a] D Gamma /\ ty_of [a] Gamma (equiv T' B', rho', delta') Q)
    by (destruct Ex as (Gamma & HG); destruct (Pp _ HG) as (P & c & X & h & B & _ & Nc & E & H0 & _ & _ & H2);
        exists Gamma, (equiv X B); exact (conj (L _ HG) (Pf _ _ _ _ _ _ HG Nc E H0 H2))).
  destruct (cf _ _ Exf) as [Hf | Nf];
    [| right; intros Gamma HG Z H; destruct (Pp _ HG) as (P & c & X & h & B & (_ & Hp) & Nc & E & H0 & _ & _ & H2);
       exact (Nf _ _ (L _ HG) (Pf _ _ _ _ _ _ HG Nc E H0 H2)
         (proj1 (proj2 (proj2 (unglue_infer_inv _ _ _ _ _ _ _ _ _ _ Na Nc E Hp H)))))].
  assert (Pe : forall Gamma P c X h B, ctx_of [] D Gamma -> ~ entails [] c -> ty_eq [] Gamma (TGlue c X h B) P ->
    crel_ty Gamma P (A, rho, delta) -> entails [csubst delta' a'] c ->
    has_ty [a] Gamma f (equiv X B) /\
    (tm_eq [a] Gamma h f (equiv X B) <->
     Forall (read_face D (equiv T' B') rho' delta' f (glue_equiv_at f' rho' delta')) (choices (map nf [a])))).
  { intros Gamma P c X h B HG Nc E H0 H2; destruct Ew as (m & Ew).
    pose proof (Hf _ _ (L _ HG) (Pf _ _ _ _ _ _ HG Nc E H0 H2)) as Hf0; split; [exact Hf0 |].
    exact (glue_equiv_eq [a] _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (L _ HG) H0 E Nc Ew Hd (Hac _ H2) Hf0). }
  assert (Rd : forall F, In F (choices (map nf [a])) ->
    read_face_reads D (equiv T' B') rho' delta' f (glue_equiv_at f' rho' delta') F).
  { destruct Ex as (Gamma & HG), Ew as (m & Ew); destruct (Pp _ HG) as (P & c & X & h & B & _ & Nc & E & H0 & _ & _ & H2).
    exact (glue_equiv_reads [a] _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (L _ HG) H0 E Nc Ew Hd (Hac _ H2)
      (proj1 (Pe _ _ _ _ _ _ HG Nc E H0 H2))). }
  destruct (read_faces_dec _ _ _ _ _ _ _ Rd) as [R | NR].
  - left; exists (B', rho', delta'); intros Gamma HG.
    destruct (Pp _ HG) as (P & c & X & h & B & (HP & Hp) & Nc & E & H0 & CB & H1 & H2).
    destruct (Pe _ _ _ _ _ _ HG Nc E H0 H2) as (Hf0 & Hq).
    pose proof (proj1 (ty_eq_wf_ty _ _ _ _ E)) as W; destruct (wf_glue_inv _ _ _ _ _ _ W) as (HB & HX & _).
    assert (Le : cof_le [c] [a]) by (intros x [<- | []]; exact (Hca _ H1)).
    pose proof (TE_glue _ _ _ _ _ _ _ _ _ _ W (Hca _ H1) (Hac _ H2) (TE_refl _ _ _ HX)
      (tm_eq_cof_le _ _ _ _ _ _ (proj2 Hq R) Le) (TE_refl _ _ _ HB)) as EG.
    exists B; split; [split |].
    + refine (T_unglue _ _ _ _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ EG)) Hf0 _).
      exact (T_conv _ _ _ _ _ HP (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ E) EG)).
    + intros Z H; exact (proj2 (proj2 (proj2 (proj2 (unglue_infer_inv _ _ _ _ _ _ _ _ _ _ Na Nc E Hp H))))).
    + exact (crel_ty_cof_nil _ _ _ CB).
  - right; intros Gamma HG Z H; destruct (Pp _ HG) as (P & c & X & h & B & (_ & Hp) & Nc & E & H0 & _ & _ & H2).
    destruct (Pe _ _ _ _ _ _ HG Nc E H0 H2) as (_ & Hq).
    exact (NR (proj1 Hq (proj1 (proj2 (proj2 (proj2 (unglue_infer_inv _ _ _ _ _ _ _ _ _ _ Na Nc E Hp H))))))).
Defined. (* computes: a decider, run by reduction *)

(** * Under absurd hypotheses *)

(** The equivalence checked at the booleans' equivalence type, and the
    booleans inferred. *)
Definition infer_unglue_absurd phi a f g : entails phi cbot -> checks (a :: phi) f -> infers phi g ->
  infers phi (unglue a f g).
Proof.
  intros Hb cf ig D Ex; pose proof (entails_bot_cons _ a Hb) as Hb'.
  pose (L := fun Gamma (HG : ctx_of phi D Gamma) => ctx_of_le _ _ _ _ (cof_le_tl phi a) HG).
  pose (WB := fun Gamma (HG : ctx_of phi D Gamma) => W_bool _ _ (proj1 HG)).
  pose (WB' := fun Gamma (HG : ctx_of phi D Gamma) => W_bool _ _ (proj1 (L _ HG))).
  pose (WE := fun Gamma (HG : ctx_of phi D Gamma) => equiv_wf _ _ _ _ (WB' _ HG) (WB' _ HG)).
  assert (Exf : exists Gamma Q, ctx_of (a :: phi) D Gamma /\ ty_of (a :: phi) Gamma (syn_clo D (equiv TBool TBool)) Q)
    by (destruct Ex as (Gamma & HG); exists Gamma, (equiv TBool TBool);
        exact (conj (L _ HG) (ty_of_syn _ _ _ _ (L _ HG) (WE _ HG)))).
  destruct (cf _ _ Exf) as [Hf | Nf];
    [| right; intros Gamma HG Z (Y & (T0 & _ & Hf0 & _) & _)%has_ty_inv;
       apply (Nf _ _ (L _ HG) (ty_of_syn _ _ _ _ (L _ HG) (WE _ HG)));
       exact (T_conv _ _ _ _ _ Hf0 (TE_absurd _ _ _ _ Hb' (has_ty_wf_ty _ _ _ _ Hf0) (WE _ HG)))].
  destruct (ig _ Ex) as [[C HC] | N];
    [| right; intros Gamma HG Z (Y & (T0 & _ & _ & Hg) & _)%has_ty_inv; exact (N _ HG _ Hg)].
  left; exists (syn_clo D TBool); intros Gamma HG; exists TBool.
  destruct (HC _ HG) as (P & (HP & _) & _).
  pose proof (Hf _ _ (L _ HG) (ty_of_syn _ _ _ _ (L _ HG) (WE _ HG))) as Hf0.
  pose proof (W_glue _ _ _ _ _ _ (WB _ HG) (WB' _ HG) Hf0) as HW.
  split; [split |].
  - exact (T_unglue _ _ _ _ _ _ _ HW Hf0 (T_conv _ _ _ _ _ HP (TE_absurd _ _ _ _ Hb (has_ty_wf_ty _ _ _ _ HP) HW))).
  - intros X HX; exact (TE_absurd _ _ _ _ Hb (WB _ HG) (has_ty_wf_ty _ _ _ _ HX)).
  - exact (proj2 (ty_of_syn _ _ _ _ HG (WB _ HG))).
Defined. (* computes: a decider, run by reduction *)
