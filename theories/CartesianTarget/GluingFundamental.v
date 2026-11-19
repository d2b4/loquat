(** The fundamental lemma of C5's gluing family (Gluing.v): a valid type has
    its semantic judgment (GluingSemantic.v's [gsem_ty]), and so, at a Glue
    type, do its parts, and at an identity type its endpoints, and a typed
    term has [gsem_tm], by induction on derivations, each case by the
    semantic rule of its typing rule. The motive at types holds a Glue
    type's parts, since the rules of [glue] and [unglue] read them and their
    premise is the Glue type's derivation, and an identity type's endpoints,
    since the rules of [idpair] and [idJ] read them and their premise is the
    identity type's derivation. Judgmental equalities need no case. Part
    (n5d5e5) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingFundamental.v
    (CartesianUniverses), with the cases of C5's natural numbers, empty
    type, unit, sums and identity types, and the motive's clause at
    identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingSemantic.
From Loquat.CartesianTarget Require Import GluingCof GluingIf GluingSigmaRules GluingKanAll GluingS1indRule
  GluingCodeBind GluingCodePath GluingCodeGlue GluingCodeLift GluingBaseRules GluingSumRules GluingNatrecRule
  GluingEmptyrec GluingSumrecRule GluingIdPairRule GluingIdJRule.
Import ListNotations.

(** * The motive at types *)

(** A type's semantic judgment, at a Glue type its parts', and at an
    identity type its endpoints'. *)
Definition gsem_wf (phi : list cof) (Gamma : list ty) (A : ty) : Prop :=
  gsem_ty phi Gamma A /\
  (forall a T f B, A = TGlue a T f B ->
    gsem_ty phi Gamma B /\ gsem_ty (a :: phi) Gamma T /\ gsem_tm (a :: phi) Gamma f (equiv T B)) /\
  (forall B a0 a1, A = TId B a0 a1 ->
    gsem_ty phi Gamma B /\ gsem_tm phi Gamma a0 B /\ gsem_tm phi Gamma a1 B).

Lemma gsem_wf_of phi Gamma A : gsem_ty phi Gamma A ->
  match A with TGlue _ _ _ _ | TId _ _ _ => False | _ => True end -> gsem_wf phi Gamma A.
Proof.
  intros G HA; split; [exact G | split; [intros a T f B -> | intros B a0 a1 ->]; destruct HA].
Qed.

(** * The fundamental lemma *)

Theorem gsem_fundamental :
  (forall phi Gamma, wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> gsem_wf phi Gamma A) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> gsem_tm phi Gamma t A) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> True) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> True).
Proof.
  apply judg_mut; try (intros; exact I).
  - (* W_bool *) intros phi Gamma _ _; exact (gsem_wf_of _ _ _ (gsem_W_bool _ _) I).
  - (* W_pi *)
    intros phi Gamma A B HA [GA _] HB [GB _].
    exact (gsem_wf_of _ _ _ (gsem_W_pi _ _ _ _ (W_pi _ _ _ _ HA HB) GA GB) I).
  - (* W_sigma *)
    intros phi Gamma A B HA [GA _] HB [GB _].
    exact (gsem_wf_of _ _ _ (gsem_W_sigma _ _ _ _ (W_sigma _ _ _ _ HA HB) GA GB) I).
  - (* W_path *)
    intros phi Gamma A a0 a1 HA [GA _] H0 G0 H1 G1.
    exact (gsem_wf_of _ _ _ (gsem_W_path _ _ _ _ _ (W_path _ _ _ _ _ HA H0 H1) GA G0 G1) I).
  - (* W_glue *)
    intros phi Gamma a T f B HB [GB _] HT [GT _] Hf Gf.
    split; [exact (gsem_W_glue _ _ _ _ _ _ (W_glue _ _ _ _ _ _ HB HT Hf) GB GT Gf) | split].
    + intros a' T' f' B' E; injection E as -> -> -> ->; exact (Logic.conj GB (Logic.conj GT Gf)).
    + intros B' a0 a1 E; discriminate E.
  - (* W_s1 *) intros phi Gamma _ _; exact (gsem_wf_of _ _ _ (gsem_W_s1 _ _) I).
  - (* W_U *) intros phi Gamma l _ _; exact (gsem_wf_of _ _ _ (gsem_W_U _ _ _) I).
  - (* W_El *) intros phi Gamma l a Ha Ga; exact (gsem_wf_of _ _ _ (gsem_W_El _ _ _ _ Ha Ga) I).
  - (* W_nat *) intros phi Gamma _ _; exact (gsem_wf_of _ _ _ (gsem_W_nat _ _) I).
  - (* W_empty *) intros phi Gamma _ _; exact (gsem_wf_of _ _ _ (gsem_W_empty _ _) I).
  - (* W_unit *) intros phi Gamma _ _; exact (gsem_wf_of _ _ _ (gsem_W_unit _ _) I).
  - (* W_sum *)
    intros phi Gamma A B HA [GA _] HB [GB _].
    exact (gsem_wf_of _ _ _ (gsem_W_sum _ _ _ _ (W_sum _ _ _ _ HA HB) GA GB) I).
  - (* W_id *)
    intros phi Gamma A a0 a1 HA [GA _] H0 G0 H1 G1.
    split; [exact (gsem_W_id _ _ _ _ _ (W_id _ _ _ _ _ HA H0 H1) GA G0 G1) | split].
    + intros a T f B E; discriminate E.
    + intros B b0 b1 E; injection E as -> -> ->; exact (Logic.conj GA (Logic.conj G0 G1)).
  - (* T_var *) intros phi Gamma n A _ _ Hn; exact (gsem_var _ _ _ _ Hn).
  - (* T_true *) intros phi Gamma _ _; exact (gsem_T_true _ _).
  - (* T_false *) intros phi Gamma _ _; exact (gsem_T_false _ _).
  - (* T_if *)
    intros phi Gamma C u v1 v2 HC [GC _] Hu Gu Hv1 Gv1 Hv2 Gv2.
    exact (gsem_T_if _ _ _ _ _ _ HC Hu Hv1 Hv2 GC Gu Gv1 Gv2).
  - (* T_lam *)
    intros phi Gamma A B t HA [GA _] _ [GB _] Ht Gt.
    exact (gsem_T_lam _ _ _ _ _ HA Ht GA GB Gt).
  - (* T_app *) intros phi Gamma A B t u Ht Gt Hu Gu; exact (gsem_T_app _ _ _ _ _ _ Ht Hu Gt Gu).
  - (* T_pair *)
    intros phi Gamma A B u v HA [GA _] HB [GB _] Hu Gu Hv Gv.
    exact (gsem_T_pair _ _ _ _ _ _ HA HB Hu Hv GA GB Gu Gv).
  - (* T_fst *) intros phi Gamma A B t Ht Gt; exact (gsem_T_fst _ _ _ _ _ Ht Gt).
  - (* T_snd *) intros phi Gamma A B t Ht Gt; exact (gsem_T_snd _ _ _ _ _ Ht Gt).
  - (* T_plam *)
    intros phi Gamma A t a0 a1 HA [GA _] Ht Gt H0 _ H1 _.
    exact (gsem_T_plam _ _ _ _ _ _ HA Ht H0 H1 GA Gt).
  - (* T_papp *) intros phi Gamma A a0 a1 t r Ht Gt; exact (gsem_T_papp _ _ _ _ _ _ _ Ht Gt).
  - (* T_com *)
    intros phi Gamma A r r' a t b HA [GA _] Ht Gt Hb Gb Htb _.
    exact (gsem_T_com _ _ _ _ _ _ _ _ (T_com _ _ _ _ _ _ _ _ HA Ht Hb Htb) GA Gt Gb).
  - (* T_glue *)
    intros phi Gamma a T f B t u HW [_ [GW _]] Hu Gu Ht Gt Htu _.
    destruct (GW _ _ _ _ eq_refl) as (GB & GT & Gf).
    exact (gsem_T_glue _ _ _ _ _ _ _ _ HW Hu Ht Htu GB GT Gf Gt Gu).
  - (* T_unglue *)
    intros phi Gamma a T f B g HW [_ [GW _]] _ _ Hg Gg.
    destruct (GW _ _ _ _ eq_refl) as (GB & GT & Gf).
    exact (gsem_T_unglue _ _ _ _ _ _ _ HW Hg GB GT Gf Gg).
  - (* T_base *) intros phi Gamma _ _; exact (gsem_T_base _ _).
  - (* T_loop *) intros phi Gamma r _ _; exact (gsem_T_loop _ _ _).
  - (* T_s1ind *)
    intros phi Gamma C b l x HC [GC _] Hb Gb Hl Gl H0 _ H1 _ Hx Gx.
    exact (gsem_T_s1ind _ _ _ _ _ _ HC Hb Hl H0 H1 Hx GC Gb Gl Gx).
  - (* T_abort *) intros phi Gamma A Hb _ _; exact (gsem_T_abort _ _ _ Hb).
  - (* T_split *)
    intros phi Gamma A a t b u Hab HA [GA _] Ht Gt Hu Gu Htu _.
    exact (gsem_T_split _ _ _ _ _ _ _ (T_split _ _ _ _ _ _ _ Hab HA Ht Hu Htu) Hab GA Gt Gu).
  - (* T_conv *) intros phi Gamma t A B Ht Gt HAB _; exact (gsem_conv _ _ _ _ _ HAB Ht Gt).
  - (* T_cU *) intros phi Gamma l j HG _ Hj; exact (gsem_T_cU _ _ _ _ HG Hj).
  - (* T_cbool *) intros phi Gamma l HG _; exact (gsem_T_cbool _ _ _ HG).
  - (* T_cs1 *) intros phi Gamma l HG _; exact (gsem_T_cs1 _ _ _ HG).
  - (* T_cpi *) intros phi Gamma l a b Ha Ga Hb Gb; exact (gsem_T_cpi _ _ _ _ _ Ha Hb Ga Gb).
  - (* T_csigma *) intros phi Gamma l a b Ha Ga Hb Gb; exact (gsem_T_csigma _ _ _ _ _ Ha Hb Ga Gb).
  - (* T_cpath *)
    intros phi Gamma l a a0 a1 Ha Ga H0 G0 H1 G1.
    exact (gsem_T_cpath _ _ _ _ _ _ Ha H0 H1 Ga G0 G1).
  - (* T_cglue *)
    intros phi Gamma l c t f b Hb Gb Ht Gt Hf Gf.
    exact (gsem_T_cglue _ _ _ _ _ _ _ Hb Ht Hf Gb Gt Gf).
  - (* T_clift *) intros phi Gamma l a Ha Ga; exact (gsem_T_clift _ _ _ _ Ha Ga).
  - (* T_zero *) intros phi Gamma _ _; exact (gsem_T_zero _ _).
  - (* T_succ *) intros phi Gamma u _ Gu; exact (gsem_T_succ _ _ _ Gu).
  - (* T_natrec *)
    intros phi Gamma C z s n HC [GC _] Hz Gz Hs Gs Hn Gn.
    exact (gsem_T_natrec _ _ _ _ _ _ HC Hz Hs Hn GC Gz Gs Gn).
  - (* T_emptyrec *)
    intros phi Gamma C e HC [GC _] He Ge; exact (gsem_T_emptyrec _ _ _ _ HC He GC Ge).
  - (* T_star *) intros phi Gamma _ _; exact (gsem_T_star _ _).
  - (* T_inl *)
    intros phi Gamma A B t HA [GA _] HB [GB _] Ht Gt.
    exact (gsem_T_inl _ _ _ _ _ HA HB Ht GA GB Gt).
  - (* T_inr *)
    intros phi Gamma A B t HA [GA _] HB [GB _] Ht Gt.
    exact (gsem_T_inr _ _ _ _ _ HA HB Ht GA GB Gt).
  - (* T_sumrec *)
    intros phi Gamma A B C l r s HC [GC _] HA [GA _] HB [GB _] Hl Gl Hr Gr Hs Gs.
    exact (gsem_T_sumrec _ _ _ _ _ _ _ _ HC HA HB Hl Hr Hs GC GA GB Gl Gr Gs).
  - (* T_idpair *)
    intros phi Gamma A a0 a1 a p HW [_ [_ GW]] Hp Gp Hpe _.
    destruct (GW _ _ _ eq_refl) as (GA & G0 & G1).
    exact (gsem_T_idpair _ _ _ _ _ _ _ HW Hp Hpe GA G0 G1 Gp).
  - (* T_idJ *)
    intros phi Gamma A a0 a1 C c p Hp Gp HA [GA _] HS _ HC [GC _] Hc Gc _ [_ [_ GW]].
    destruct (GW _ _ _ eq_refl) as (_ & G0 & G1).
    exact (gsem_T_idJ _ _ _ _ _ _ _ _ Hp HA HS HC Hc GA G0 G1 GC Gc Gp).
  - (* T_cnat *) intros phi Gamma l HG _; exact (gsem_T_cnat _ _ _ HG).
  - (* T_cempty *) intros phi Gamma l HG _; exact (gsem_T_cempty _ _ _ HG).
  - (* T_cunit *) intros phi Gamma l HG _; exact (gsem_T_cunit _ _ _ HG).
  - (* T_csum *) intros phi Gamma l a b Ha Ga Hb Gb; exact (gsem_T_csum _ _ _ _ _ Ha Hb Ga Gb).
  - (* T_cid *)
    intros phi Gamma l a a0 a1 Ha Ga H0 G0 H1 G1.
    exact (gsem_T_cid _ _ _ _ _ _ Ha H0 H1 Ga G0 G1).
Qed.

Corollary gsem_ty_of phi Gamma A : wf_ty phi Gamma A -> gsem_ty phi Gamma A.
Proof. intros H; exact (proj1 (proj1 (proj2 gsem_fundamental) _ _ _ H)). Qed.

Corollary gsem_tm_of phi Gamma t A : has_ty phi Gamma t A -> gsem_tm phi Gamma t A.
Proof. intros H; exact (proj1 (proj2 (proj2 gsem_fundamental)) _ _ _ _ H). Qed.

(** * Examples *)

(** The identity function on the natural numbers has its semantic
    judgment. *)
Example gsem_lam_nat : gsem_tm [] [] (lam (var 0)) (TPi TNat TNat).
Proof.
  assert (HG : wf_ctx [] [TNat]) by (apply C_cons; [apply C_nil | apply W_nat, C_nil]).
  apply gsem_tm_of, T_lam; [apply W_nat, C_nil | apply W_nat, HG |].
  apply T_var; [exact HG | apply in_here].
Qed.
