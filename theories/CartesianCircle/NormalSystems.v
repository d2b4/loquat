(** The normal system of a tube in C3: a term of [bool] or of the
    circle typed under a cofibration, computable at each instance that
    makes the cofibration hold, is judgmentally equal under it to a
    system of normal forms, one branch for each equation of the
    cofibration's normal form; and to a constant, when every branch is
    that constant.

    Source: Written here, following C2's NormalSystems.v
    (CartesianGlue), and through it C1c's NormalSystems.v
    (CartesianPiSigma), whose statements C3's restate for either base
    type, [bool] or the circle, with its shape (NormalForms.v); and
    Sterling and
    Angiuli, Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Appendix C, Fig. 12 (p. 22), where the tube of
    [fhcom] is a normal form defined where its cofibration holds, and
    Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2,
    Remark 4.18 (p. 23), for reading a judgment under a cofibration
    through its instances. Each branch is normalized at the most
    general unifier of its equation (C1a's Unifiers.v), and brought
    back under the equation by CtxConv.v.

    System: CartesianCircle. Layer: semantic metatheory.
    Dependencies: CartesianCircle.Reflection, CartesianCircle.CtxConv,
    CartesianInterval.Unify, CartesianInterval.Decision,
    CartesianInterval.NormalEquiv, CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability Unify Decision.
From Loquat.CartesianCircle Require Export Reflection CtxConv.
Import ListNotations.

(** * Computability where a cofibration holds *)

(** The paper's [I, φ ⊩ u : A], for open terms. *)
Definition ocomp_on (a : cof) (Gamma : list ty) (A : ty) (t : tm) : Prop :=
  forall rho, entails [] (csubst rho a) ->
    ocomp (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho t).

Lemma ocomp_on_dsubst a Gamma A t sigma :
  ocomp_on a Gamma A t ->
  ocomp_on (csubst sigma a) (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma t).
Proof.
  intros H rho Hr; rewrite dctx_comp, ty_dsubst_comp, tm_dsubst_comp.
  apply H; now rewrite <- csubst_comp.
Qed.

(** * The base types *)

(** [bool] and the circle, whose normal forms carry no type and which
    no substitution of dimensions changes. *)
Definition base_ty (A : ty) (s : shape) : Prop :=
  (A = TBool /\ s = SBool) \/ (A = TS1 /\ s = SS1).

Lemma base_ty_dsubst rho A s : base_ty A s -> ty_dsubst rho A = A.
Proof. now intros [[-> _] | [-> _]]. Qed.

Lemma base_ty_wf phi Gamma A s : base_ty A s -> wf_ctx phi Gamma -> wf_ty phi Gamma A.
Proof. intros [[-> _] | [-> _]] H; [apply W_bool | apply W_s1]; exact H. Qed.

Lemma base_ty_nf Gamma A s u :
  base_ty A s -> ocomp Gamma A u -> exists v, nf_tm s v /\ tm_eq [] Gamma u v A.
Proof. intros [[-> ->] | [-> ->]]; [apply ocomp_bool_nf | apply ocomp_s1_nf]. Qed.

(** * The branch of one equation *)

(** By induction on the shape, since a normal form of a Glue type's
    shape where its cofibration holds is one of the type under it. *)
Lemma nf_tm_abort s : ~ nf_tm s abort.
Proof.
  induction s; intros H; inversion H; subst; eauto;
    match goal with He : ne abort |- _ => inversion He end.
Qed.

(** Under a consistent equation that entails [α], a tube computable on
    [α] equals a normal form. *)
Lemma branch_nf psi Gamma A s a t e :
  base_ty A s ->
  wf_ctx [] Gamma -> has_ty psi Gamma t A -> ocomp_on a Gamma A t ->
  entails [eqc e] a -> ~ eqn_absurd e ->
  exists n, nf_tm s n /\ tm_eq (eqc e :: psi) Gamma t n A.
Proof.
  intros HA HG Ht Hon Hea He.
  destruct (eqn_unifier e He) as (theta & Hth & Hhold).
  assert (Ha : entails [] (csubst theta a)).
  { apply (entails_cut_all _ _ (entails_subst _ _ Hea theta)).
    intros c [<- | []]; exact Hhold. }
  pose proof (Hon theta Ha) as Hth0; rewrite (base_ty_dsubst _ _ _ HA) in Hth0.
  destruct (base_ty_nf _ _ _ _ HA Hth0) as (n & Hn & Htn).
  exists n; split; [exact Hn |].
  assert (Hth' : entails_unifier (eqc e :: psi) theta)
    by (intros k; apply (entails_weaken _ _ (Hth k)); intros c [<- | []]; now left).
  assert (HG' : wf_ctx (eqc e :: psi) Gamma)
    by exact (proj1 judg_cof_le _ _ HG _ (cof_le_nil _)).
  apply E_trans with (tm_dsubst theta t).
  - apply tm_eq_dsubst_conv; [| exact Hth'].
    exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht _
             (cof_le_tl _ _)).
  - exact (tm_eq_unifier _ _ _ _ _ _ Hth' HG' Htn).
Qed.

(** * Systems *)

Lemma has_ty_bool_const psi Gamma c :
  wf_ctx psi Gamma -> is_bool c -> has_ty psi Gamma c TBool.
Proof. intros H [-> | ->]; [now apply T_true | now apply T_false]. Qed.

(** The tube equals a constant typed in every context of cofibrations,
    [true] or [false] at [bool], when every branch is that constant. *)
Theorem sys_build Gamma A s a t :
  base_ty A s -> wf_ctx [] Gamma -> ocomp_on a Gamma A t ->
  forall es, (forall e, In e es -> entails [eqc e] a) ->
  forall psi, entails psi (disj es) -> has_ty psi Gamma t A ->
  exists T, nf_sys s es T /\ tm_eq psi Gamma t T A /\
    (forall c, (forall phi, has_ty phi Gamma c A) -> sys_const c T -> tm_eq psi Gamma t c A).
Proof.
  intros HA HG Hon es; induction es as [| e es IH]; intros Hes psi Hdisj Ht;
    assert (HGp : forall phi, wf_ctx phi Gamma)
      by (intros phi; exact (proj1 judg_cof_le _ _ HG _ (cof_le_nil _)));
    assert (HAp : forall phi, wf_ty phi Gamma A)
      by (intros phi; exact (base_ty_wf _ _ _ _ HA (HGp phi)));
    simpl in Hdisj.
  - exists abort; split; [constructor | split].
    + now apply E_absurd.
    + intros c Hc _; apply (E_trans _ _ _ abort); [| apply E_sym]; apply E_absurd; auto.
  - set (psi' := disj es :: psi).
    assert (Ht' : forall x, has_ty (x :: psi) Gamma t A)
      by (intros x; exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht _ (cof_le_tl psi x))).
    destruct (IH ltac:(intros e' He'; apply Hes; now right) psi'
                ltac:(apply E_hyp; now left) (Ht' _)) as (T' & HT' & HtT' & HcT').
    (* The branch of [e], with its equation and its constancy. *)
    assert (Hbr : exists n, (nf_tm s n \/ (eqn_absurd e /\ n = abort)) /\
               tm_eq (eqc e :: psi) Gamma t n A /\
               (forall c, (forall phi, has_ty phi Gamma c A) -> n = c \/ n = abort ->
                  tm_eq (eqc e :: psi) Gamma t c A)).
    { destruct (entails_dec [eqc e] cbot) as [Hab | Hab].
      - assert (Hbot : entails (eqc e :: psi) cbot)
          by (apply (entails_weaken _ _ Hab); intros c [<- | []]; now left).
        exists abort; split; [now right | split; [now apply E_absurd |]].
        intros c Hc _; apply (E_trans _ _ _ abort); [| apply E_sym];
          apply E_absurd; auto.
      - destruct (branch_nf psi Gamma A s a t e HA HG Ht Hon (Hes e (or_introl eq_refl)) Hab)
          as (n & Hn & Htn).
        exists n; split; [now left | split; [exact Htn |]].
        intros c _ [-> | ->]; [exact Htn | destruct (nf_tm_abort _ Hn)]. }
    destruct Hbr as (n & Hn & Htn & Hcn).
    exists (tsplit (eqc e) n (disj es) T'); split; [| split].
    + destruct Hn as [Hn | [Hab ->]]; [now constructor | now apply nfs_absurd].
    + apply (E_trans _ _ _ (tsplit (eqc e) t (disj es) t)); [now apply E_split_eta |].
      apply E_split; try (apply E_hyp; now left); [| exact Htn | exact HtT'].
      apply T_split; [exact Hdisj | apply HAp | apply Ht' | apply Ht' |].
      apply E_refl, (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht).
      apply cof_le_incl, incl_tl, incl_tl, incl_refl.
    + intros c Hc [Hnc HcT]; simpl in HcT.
      apply (tm_eq_or _ _ (eqc e) (disj es)); auto.
Qed.

(** The normal system of a tube over the normal form of its
    cofibration. *)
Corollary tube_sys Gamma A s a t :
  base_ty A s ->
  wf_ctx [] Gamma -> has_ty [a] Gamma t A -> ocomp_on a Gamma A t ->
  exists T, nf_sys s (Normal.nf a) T /\ tm_eq [a] Gamma t T A /\
    (forall c, (forall phi, has_ty phi Gamma c A) -> sys_const c T -> tm_eq [a] Gamma t c A).
Proof.
  intros HA HG Ht Hon; apply (sys_build Gamma A s a t HA HG Hon); [| | exact Ht].
  - intros e He; apply (proj2 (NormalEquiv.nf_equiv a [eqc e])).
    apply (in_disj _ e); [exact He | apply E_hyp; now left].
  - apply (proj1 (NormalEquiv.nf_equiv a [a])), E_hyp; now left.
Qed.
