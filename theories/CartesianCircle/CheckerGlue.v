(** The cases of C3's type checker for [glue], checked, and [unglue],
    inferred, where they are decided: under absurd hypotheses, or
    under prime ones that do not entail their cofibration (decision of
    2026-10-23 on the checker's fragment). There a type equal to the
    Glue type of a [glue] or of [unglue]'s argument is read as a Glue
    type with an equivalent cofibration and equal parts
    (HypInversion.v's [glue_inv_prime]), so [glue]'s parts are checked
    at the parts of the type it is checked at, and [unglue]'s
    equivalence is compared with that of its argument's type. Part
    (d8b) of C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's [CheckerGlue.v]
    (CartesianGlue), unchanged but for its header and imports, which
    is written here, for the rules of [Typing.v], which follow
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.11,
    and Huber, Canonicity for Cubical Type Theory, arXiv
    1607.04156v2, §3, rule Gl-E (p. 7), through [glue_inv_prime].

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.CheckerTypes, CartesianCircle.GlueTyping,
    CartesianCircle.EquivTyping, CartesianCircle.CofStability,
    CartesianCircle.Renaming, CartesianCircle.TypeDecision,
    CartesianCircle.Plain, CartesianInterval.Decision,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Stability.
From Loquat.CartesianCircle Require Export CheckerTypes.
From Loquat.CartesianCircle Require Import GlueTyping EquivTyping CofStability Renaming
  TypeDecision Plain.
Import ListNotations.

(** Where [glue] and [unglue] are decided. *)
Definition decisive (phi : list cof) (a : cof) : Type :=
  {entails phi cbot} + {cof_prime phi /\ ~ entails phi a}.

(** * Inversions at a Glue type read under prime hypotheses *)

Lemma equiv_fun_eq phi Gamma T B f f' t :
  tm_eq phi Gamma f f' (equiv T B) -> has_ty phi Gamma t T ->
  tm_eq phi Gamma (app (equiv_fun f) t) (app (equiv_fun f') t) B.
Proof.
  intros Ef Ht; pose proof (E_app _ _ _ _ _ _ _ _ (E_fst _ _ _ _ _ _ Ef) (E_refl _ _ _ _ Ht)) as H.
  now rewrite ty_subst1_shift in H.
Qed.

Lemma glue_check_inv phi Gamma a t u A a' T' f' B' :
  cof_prime phi -> ~ entails phi a -> whd phi A = TGlue a' T' f' B' ->
  has_ty phi Gamma (glue a t u) A ->
  entails (a :: phi) a' /\ entails (a' :: phi) a /\ has_ty phi Gamma u B' /\
  has_ty (a :: phi) Gamma t T' /\ tm_eq (a :: phi) Gamma (app (equiv_fun f') t) u B'.
Proof.
  intros Hp Na EV H.
  destruct (has_ty_inv _ _ _ _ H) as (X & (T & f & B & -> & HW & Hu & Ht & E) & EX).
  destruct (glue_inv_prime _ _ _ _ _ _ _ Hp Na EX) as (a1 & T1 & f1 & B1 & EV' & G).
  rewrite EV in EV'; injection EV' as <- <- <- <-.
  destruct G as (Ha & Ha' & EB & ET & EE & Ef).
  pose proof (ty_eq_cof_le _ _ _ _ _ EB (cof_le_tl _ a)) as EB'.
  split; [exact Ha |]; split; [exact Ha' |]; split; [exact (T_conv _ _ _ _ _ Hu EB) |].
  split; [exact (T_conv _ _ _ _ _ Ht ET) |].
  apply (E_conv _ _ _ _ B); [| exact EB'].
  apply (E_trans _ _ _ (app (equiv_fun f) t)); [| exact E].
  apply E_sym; exact (equiv_fun_eq _ _ _ _ _ _ _ Ef Ht).
Qed.

Lemma unglue_infer_inv phi Gamma a f g P X a' T' f' B' :
  cof_prime phi -> ~ entails phi a -> whd phi P = TGlue a' T' f' B' ->
  (forall Y, has_ty phi Gamma g Y -> ty_eq phi Gamma P Y) ->
  has_ty phi Gamma (unglue a f g) X ->
  entails (a :: phi) a' /\ entails (a' :: phi) a /\
  has_ty (a :: phi) Gamma f (equiv T' B') /\ tm_eq (a :: phi) Gamma f f' (equiv T' B') /\
  ty_eq phi Gamma B' X.
Proof.
  intros Hp Na EV HP H.
  destruct (has_ty_inv _ _ _ _ H) as (Y & (T & B & -> & Hf & Hg) & EX).
  destruct (glue_inv_prime _ _ _ _ _ _ _ Hp Na (TE_sym _ _ _ _ (HP _ Hg)))
    as (a1 & T1 & f1 & B1 & EV' & G).
  rewrite EV in EV'; injection EV' as <- <- <- <-.
  destruct G as (Ha & Ha' & EB & ET & EE & Ef).
  split; [exact Ha |]; split; [exact Ha' |]; split; [exact (T_conv _ _ _ _ _ Hf EE) |].
  split; [exact (E_conv _ _ _ _ _ _ Ef EE) | exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EB) EX)].
Qed.

(** * [glue] *)

Lemma wf_glue_bool phi Gamma a :
  wf_ctx phi Gamma -> entails phi cbot -> wf_ty phi Gamma (TGlue a TBool abort TBool).
Proof.
  intros HG Hbot; pose proof (wf_ctx_cof_weaken _ a _ HG) as HG'.
  apply W_glue; [exact (W_bool _ _ HG) | exact (W_bool _ _ HG') |].
  apply T_abort; [exact (entails_bot_cons _ _ Hbot) |].
  exact (wf_equiv _ _ _ _ (W_bool _ _ HG') (W_bool _ _ HG')).
Qed.

Definition check_glue phi a t u :
  plain_tm t -> plain_tm u -> decisive phi a -> checks (a :: phi) t -> checks phi u ->
  checks phi (glue a t u).
Proof.
  intros Pt Pu [Hbot | [Hp Na]] ct cu Gamma A HG PG HA PA;
    pose proof (wf_ctx_cof_weaken _ a _ HG) as HG'.
  - pose proof (entails_bot_cons _ a Hbot) as Hbot'.
    destruct (cu _ TBool HG PG (W_bool _ _ HG) I) as [Hu | N];
      [| right; intros (X & (T & f & B & _ & _ & Hu & _) & _)%has_ty_inv;
         exact (N (has_ty_absurd _ _ _ _ _ Hbot Hu (W_bool _ _ HG)))].
    destruct (ct _ TBool HG' PG (W_bool _ _ HG') I) as [Ht | N];
      [| right; intros (X & (T & f & B & _ & _ & _ & Ht & _) & _)%has_ty_inv;
         exact (N (has_ty_absurd _ _ _ _ _ Hbot' Ht (W_bool _ _ HG')))].
    left; apply (has_ty_absurd _ _ _ (TGlue a TBool abort TBool) _ Hbot); [| exact HA].
    pose proof (wf_glue_bool _ _ a HG Hbot) as HW.
    pose proof (has_ty_equiv_app _ _ _ _ _ _ (proj2 (proj2 (wf_glue_inv _ _ _ _ _ _ HW))) Ht)
      as Hft.
    apply (T_glue _ _ _ _ _ _ _ _ HW Hu Ht).
    apply (E_trans _ _ _ abort); [| apply E_sym]; apply E_absurd;
      first [exact Hbot' | exact Hft | exact (has_ty_cof_weaken _ _ _ _ _ Hu)].
  - destruct (whd_ok _ _ _ HA PA) as (HW & EW & PW).
    destruct (glue_view (whd phi A)) as [(a' & T' & f' & B' & EV) | NG].
    + pose proof (glue_check_inv phi Gamma a t u A _ _ _ _ Hp Na EV) as Inv.
      rewrite EV in HW, EW, PW; destruct PW as (PT & Pf & PB).
      destruct (entails_dec (a :: phi) a') as [Ha | N];
        [| right; intros H; exact (N (proj1 (Inv H)))].
      destruct (entails_dec (a' :: phi) a) as [Ha' | N];
        [| right; intros H; exact (N (proj1 (proj2 (Inv H))))].
      destruct (glue_cof_conv _ _ _ _ _ _ _ HW Ha' Ha) as [HWa EWa].
      destruct (wf_glue_inv _ _ _ _ _ _ HWa) as (HB & HT & Hf).
      destruct (cu _ B' HG PG HB PB) as [Hu | N];
        [| right; intros H; exact (N (proj1 (proj2 (proj2 (Inv H)))))].
      destruct (ct _ T' HG' PG HT PT) as [Ht | N];
        [| right; intros H; exact (N (proj1 (proj2 (proj2 (proj2 (Inv H))))))].
      destruct (tm_eq_dec_cof (a :: phi) Gamma (app (equiv_fun f') t) u B' PG PB (conj Pf Pt) Pu
                  (wf_ty_cof_cons _ _ _ _ HB) (has_ty_equiv_app _ _ _ _ _ _ Hf Ht)
                  (has_ty_cof_weaken _ _ _ _ _ Hu)) as [E | N];
        [| right; intros H; exact (N (proj2 (proj2 (proj2 (proj2 (Inv H))))))].
      left; refine (T_conv _ _ _ _ _ (T_glue _ _ _ _ _ _ _ _ HWa Hu Ht E) _).
      exact (TE_trans _ _ _ _ _ EWa (TE_sym _ _ _ _ EW)).
    + right; intros (X & (T & f & B & -> & _) & EX)%has_ty_inv.
      destruct (glue_inv_prime _ _ _ _ _ _ _ Hp Na EX) as (a1 & T1 & f1 & B1 & EV & _).
      exact (NG _ _ _ _ EV).
Defined. (* computes: a decider, run by reduction *)

(** * [unglue] *)

Definition infer_unglue phi a f g :
  plain_tm f -> decisive phi a -> checks (a :: phi) f -> infers phi g ->
  infers phi (unglue a f g).
Proof.
  intros Pf [Hbot | [Hp Na]] cf ig Gamma HG PG; pose proof (wf_ctx_cof_weaken _ a _ HG) as HG'.
  - pose proof (entails_bot_cons _ a Hbot) as Hbot'.
    pose proof (wf_equiv _ _ _ _ (W_bool _ _ HG') (W_bool _ _ HG')) as HE.
    destruct (cf _ (equiv TBool TBool) HG' PG HE (plain_equiv TBool TBool I I)) as [Hf | N];
      [| right; intros X (Y & (T & B & _ & Hf & _) & _)%has_ty_inv;
         exact (N (has_ty_absurd _ _ _ _ _ Hbot' Hf HE))].
    destruct (ig _ HG PG) as [[P [[HP _] _]] | N];
      [| right; intros X (Y & (T & B & _ & _ & Hg) & _)%has_ty_inv; exact (N _ Hg)].
    left; exists TBool; split; [| exact I]; apply principal_absurd; [exact Hbot |].
    apply (T_unglue _ _ _ TBool _ _ _ Hf), (has_ty_absurd _ _ _ _ _ Hbot HP).
    apply W_glue; [exact (W_bool _ _ HG) | exact (W_bool _ _ HG') | exact Hf].
  - destruct (ig _ HG PG) as [[P [[HP Hpr] PP]] | N];
      [| right; intros X (Y & (T & B & _ & _ & Hg) & _)%has_ty_inv; exact (N _ Hg)].
    destruct (whd_ok _ _ _ (has_ty_wf_ty _ _ _ _ HP) PP) as (HW & EW & PW).
    destruct (glue_view (whd phi P)) as [(a' & T' & f' & B' & EV) | NG].
    + pose proof (fun X => unglue_infer_inv phi Gamma a f g P X _ _ _ _ Hp Na EV Hpr) as Inv.
      rewrite EV in HW, EW, PW; destruct PW as (PT & Pf' & PB).
      destruct (entails_dec (a :: phi) a') as [Ha | N];
        [| right; intros X H; exact (N (proj1 (Inv _ H)))].
      destruct (entails_dec (a' :: phi) a) as [Ha' | N];
        [| right; intros X H; exact (N (proj1 (proj2 (Inv _ H))))].
      destruct (glue_cof_conv _ _ _ _ _ _ _ HW Ha' Ha) as [HWa EWa].
      destruct (wf_glue_inv _ _ _ _ _ _ HWa) as (HB & HT & Hf').
      destruct (cf _ (equiv T' B') HG' PG (has_ty_wf_ty _ _ _ _ Hf')
        (plain_equiv _ _ PT PB)) as [Hf | N];
        [| right; intros X H; exact (N (proj1 (proj2 (proj2 (Inv _ H)))))].
      destruct (tm_eq_dec_cof (a :: phi) Gamma f f' (equiv T' B') PG (plain_equiv _ _ PT PB) Pf Pf'
                  (has_ty_wf_ty _ _ _ _ Hf) Hf Hf') as [Ef | N];
        [| right; intros X H; exact (N (proj1 (proj2 (proj2 (proj2 (Inv _ H))))))].
      assert (Hg : has_ty phi Gamma g (TGlue a T' f B')).
      { refine (T_conv _ _ _ _ _ HP (TE_trans _ _ _ _ _ EW
          (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EWa) _))).
        apply TE_glue; [exact HWa | apply E_hyp, in_eq | apply E_hyp, in_eq
          | exact (TE_refl _ _ _ HT)
          | exact (E_sym _ _ _ _ _ Ef) | exact (TE_refl _ _ _ HB)]. }
      left; exists B'; split; [split; [exact (T_unglue _ _ _ _ _ _ _ Hf Hg) |] | exact PB].
      intros X H; exact (proj2 (proj2 (proj2 (proj2 (Inv _ H))))).
    + right; intros X (Y & (T & B & _ & _ & Hg) & _)%has_ty_inv.
      destruct (glue_inv_prime _ _ _ _ _ _ _ Hp Na (TE_sym _ _ _ _ (Hpr _ Hg)))
        as (a1 & T1 & f1 & B1 & EV & _).
      exact (NG _ _ _ _ EV).
Defined. (* computes: a decider, run by reduction *)
