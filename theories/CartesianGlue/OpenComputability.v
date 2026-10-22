(** Computability predicates for normalization of C2, for open terms
    judged under no cofibration hypotheses: C1c's, at [bool], Π, Σ and
    path types, and at a Glue type a term is computable when, after
    every substitution of dimensions at which the cofibration holds, it
    is computable at the instance of [T], and, after every substitution
    of dimensions at which the cofibration fails and every typed
    renaming into a larger context, its [unglue] is computable at the
    instance of [B], with any annotation equal to the type's.
    Computability of types is in OpenTypes.v.

    Source: Written here, following C1c's OpenComputability.v
    (CartesianPiSigma), whose predicates these restate for C2's
    judgments, keeping its departures (Kripke over typed renamings at
    Π, over substitutions of dimensions at Σ, and by recursion on a
    fuel bounded below by the size of the type), and Huber, Canonicity
    for Cubical Type Theory, arXiv 1607.04156v2, §3, whose predicate at
    Glue types (Case Gl-C, p. 8) this follows, with its quantification
    over the annotations of [unglue], there to make the predicate
    invariant under them; here a C2 [unglue] carries a cofibration as
    well as an equivalence, so both are quantified over, judgmentally
    equal to the type's as E_unglue asks. Huber's terms are closed;
    here an annotation may mention variables of a larger context, so
    the clause is Kripke over typed renamings, as at Π, and closure
    under renaming is immediate there too.
    Departure: [unglue] is asked to be computable only where the
    cofibration fails, as there it is neutral when its argument is;
    where the cofibration holds, its computability follows from the
    term's at [T] and the equivalence's, which the computability of the
    Glue type gives, and asking for it would make conversion
    (OpenConversion.v) need that computability.

    System: CartesianGlue. Layer: semantic metatheory.
    Dependencies: CartesianGlue.NormalForms, Stdlib.

    License: MIT. *)
From Stdlib Require Import List Arith Lia.
From Loquat.CartesianGlue Require Export NormalForms.
Import ListNotations.

(** A renaming after a substitution of dimensions after a renaming. *)
Lemma ty_ren_dsubst_ren xi zeta rho A :
  ty_ren xi (ty_dsubst rho (ty_ren zeta A))
  = ty_ren (fun n => xi (zeta n)) (ty_dsubst rho A).
Proof. rewrite ty_dsubst_ren; apply ty_ren_comp. Qed.

Lemma ty_ren_dsubst_ren_up xi zeta rho A :
  ty_ren (up_ren xi) (ty_dsubst rho (ty_ren (up_ren zeta) A))
  = ty_ren (up_ren (fun n => xi (zeta n))) (ty_dsubst rho A).
Proof. rewrite ty_ren_dsubst_ren; apply ty_ren_ext, up_ren_comp. Qed.

(** * The predicates *)

(** [glue_ann Γ a T f B a' f']: an annotation [a'], [f'] of [unglue]
    judgmentally equal to [a], [f], as E_unglue asks, whose equivalence
    is typed, as C2 has no lemma that gives the typing from the
    equality. *)
Definition glue_ann (Gamma : list ty) (a : cof) (T : ty) (f : tm) (B : ty)
    (a' : cof) (f' : tm) : Prop :=
  entails [a] a' /\ entails [a'] a /\ tm_eq [a] Gamma f f' (equiv T B) /\
  has_ty [a'] Gamma f' (equiv T B).

(** [ocompn n Γ A u], for [n] at least the size of [A]. *)
Fixpoint ocompn (n : nat) (Gamma : list ty) (A : ty) (u : tm) : Prop :=
  match n with
  | 0 => False
  | S n =>
      has_ty [] Gamma u A /\
      match A with
      | TBool =>
          forall rho, exists v,
            nf_tm SBool v /\ tm_eq [] (dctx rho Gamma) (tm_dsubst rho u) v TBool
      | TPi A B =>
          forall rho xi Delta, ren_ok xi (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
          forall a, ocompn n Delta (ty_ren xi (ty_dsubst rho A)) a ->
          ocompn n Delta (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst rho B)))
            (app (tm_ren xi (tm_dsubst rho u)) a)
      | TSigma A B =>
          forall rho,
          ocompn n (dctx rho Gamma) (ty_dsubst rho A) (fst (tm_dsubst rho u)) /\
          ocompn n (dctx rho Gamma)
            (ty_subst1 (fst (tm_dsubst rho u)) (ty_dsubst rho B))
            (snd (tm_dsubst rho u))
      | TPath B a0 a1 =>
          forall rho r,
          ocompn n (dctx rho Gamma) (ty_dsubst (dscons r rho) B)
            (papp (tm_dsubst rho u) r)
      | TGlue a T f B =>
          (forall rho, entails [] (csubst rho a) ->
           ocompn n (dctx rho Gamma) (ty_dsubst rho T) (tm_dsubst rho u)) /\
          (forall rho xi Delta, ren_ok xi (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
           ~ entails [] (csubst rho a) ->
           forall a' f',
           glue_ann Delta (csubst rho a) (ty_ren xi (ty_dsubst rho T))
             (tm_ren xi (tm_dsubst rho f)) (ty_ren xi (ty_dsubst rho B)) a' f' ->
           ocompn n Delta (ty_ren xi (ty_dsubst rho B))
             (unglue a' f' (tm_ren xi (tm_dsubst rho u))))
      end
  end.

Ltac size_tac :=
  repeat rewrite ?ty_size_ren, ?ty_size_dsubst, ?ty_size_subst1 in *;
  cbn [ty_size] in *; lia.

Lemma ocompn_fuel n m Gamma A u :
  ty_size A <= n -> ty_size A <= m -> ocompn n Gamma A u <-> ocompn m Gamma A u.
Proof.
  revert m Gamma A u; induction n as [|n IH]; intros m Gamma A u Hn Hm;
    [pose proof (ty_size_pos A); lia |].
  destruct m as [|m]; [pose proof (ty_size_pos A); lia |].
  cbn [ocompn]; destruct A as [| A B | A B | B a0 a1 | a T f B]; cbn [ty_size] in Hn, Hm.
  - reflexivity.
  - split; intros [Hu H]; split; try exact Hu; intros rho xi Delta Hxi HD a Ha.
    + refine (proj1 (IH m _ _ _ _ _) (H _ _ _ Hxi HD _ (proj2 (IH m _ _ _ _ _) Ha)));
        size_tac.
    + refine (proj2 (IH m _ _ _ _ _) (H _ _ _ Hxi HD _ (proj1 (IH m _ _ _ _ _) Ha)));
        size_tac.
  - split; intros [Hu H]; split; try exact Hu; intros rho;
      destruct (H rho) as [H1 H2]; split.
    + refine (proj1 (IH m _ _ _ _ _) H1); size_tac.
    + refine (proj1 (IH m _ _ _ _ _) H2); size_tac.
    + refine (proj2 (IH m _ _ _ _ _) H1); size_tac.
    + refine (proj2 (IH m _ _ _ _ _) H2); size_tac.
  - split; intros [Hu H]; split; try exact Hu; intros rho r.
    + refine (proj1 (IH m _ _ _ _ _) (H rho r)); size_tac.
    + refine (proj2 (IH m _ _ _ _ _) (H rho r)); size_tac.
  - split; intros (Hu & HT & HB); (split; [exact Hu | split]); intros rho;
      [intros Ha | intros xi Delta Hxi HD Ha a' f' Hf | intros Ha
     | intros xi Delta Hxi HD Ha a' f' Hf].
    + refine (proj1 (IH m _ _ _ _ _) (HT rho Ha)); size_tac.
    + refine (proj1 (IH m _ _ _ _ _) (HB rho xi Delta Hxi HD Ha a' f' Hf)); size_tac.
    + refine (proj2 (IH m _ _ _ _ _) (HT rho Ha)); size_tac.
    + refine (proj2 (IH m _ _ _ _ _) (HB rho xi Delta Hxi HD Ha a' f' Hf)); size_tac.
Qed.

Definition ocomp (Gamma : list ty) (A : ty) (u : tm) : Prop :=
  ocompn (ty_size A) Gamma A u.

Lemma ocomp_fuel n Gamma A u :
  ty_size A <= n -> ocompn n Gamma A u <-> ocomp Gamma A u.
Proof. intros H; apply ocompn_fuel; [exact H | lia]. Qed.

Lemma ocomp_bool Gamma u :
  ocomp Gamma TBool u <->
  has_ty [] Gamma u TBool /\
  forall rho, exists v,
    nf_tm SBool v /\ tm_eq [] (dctx rho Gamma) (tm_dsubst rho u) v TBool.
Proof. reflexivity. Qed.

Lemma ocomp_pi Gamma A B u :
  ocomp Gamma (TPi A B) u <->
  has_ty [] Gamma u (TPi A B) /\
  forall rho xi Delta, ren_ok xi (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
  forall a, ocomp Delta (ty_ren xi (ty_dsubst rho A)) a ->
  ocomp Delta (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst rho B)))
    (app (tm_ren xi (tm_dsubst rho u)) a).
Proof.
  unfold ocomp at 1; cbn [ty_size ocompn].
  split; intros [Hu H]; split; try exact Hu; intros rho xi Delta Hxi HD a Ha.
  - refine (proj1 (ocomp_fuel _ _ _ _ _) (H _ _ _ Hxi HD _ (proj2 (ocomp_fuel _ _ _ _ _) Ha)));
      size_tac.
  - refine (proj2 (ocomp_fuel _ _ _ _ _) (H _ _ _ Hxi HD _ (proj1 (ocomp_fuel _ _ _ _ _) Ha)));
      size_tac.
Qed.

Lemma ocomp_sigma Gamma A B u :
  ocomp Gamma (TSigma A B) u <->
  has_ty [] Gamma u (TSigma A B) /\
  forall rho,
  ocomp (dctx rho Gamma) (ty_dsubst rho A) (fst (tm_dsubst rho u)) /\
  ocomp (dctx rho Gamma) (ty_subst1 (fst (tm_dsubst rho u)) (ty_dsubst rho B))
    (snd (tm_dsubst rho u)).
Proof.
  unfold ocomp at 1; cbn [ty_size ocompn].
  split; intros [Hu H]; split; try exact Hu; intros rho;
    destruct (H rho) as [H1 H2]; split.
  - refine (proj1 (ocomp_fuel _ _ _ _ _) H1); size_tac.
  - refine (proj1 (ocomp_fuel _ _ _ _ _) H2); size_tac.
  - refine (proj2 (ocomp_fuel _ _ _ _ _) H1); size_tac.
  - refine (proj2 (ocomp_fuel _ _ _ _ _) H2); size_tac.
Qed.

Lemma ocomp_path Gamma B a0 a1 u :
  ocomp Gamma (TPath B a0 a1) u <->
  has_ty [] Gamma u (TPath B a0 a1) /\
  forall rho r,
    ocomp (dctx rho Gamma) (ty_dsubst (dscons r rho) B) (papp (tm_dsubst rho u) r).
Proof.
  unfold ocomp at 1; cbn [ty_size ocompn].
  split; intros [Hu H]; split; try exact Hu; intros rho r.
  - refine (proj1 (ocomp_fuel _ _ _ _ _) (H rho r)); size_tac.
  - refine (proj2 (ocomp_fuel _ _ _ _ _) (H rho r)); size_tac.
Qed.

Lemma ocomp_glue Gamma a T f B u :
  ocomp Gamma (TGlue a T f B) u <->
  has_ty [] Gamma u (TGlue a T f B) /\
  (forall rho, entails [] (csubst rho a) ->
   ocomp (dctx rho Gamma) (ty_dsubst rho T) (tm_dsubst rho u)) /\
  (forall rho xi Delta, ren_ok xi (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
   ~ entails [] (csubst rho a) ->
   forall a' f',
   glue_ann Delta (csubst rho a) (ty_ren xi (ty_dsubst rho T))
     (tm_ren xi (tm_dsubst rho f)) (ty_ren xi (ty_dsubst rho B)) a' f' ->
   ocomp Delta (ty_ren xi (ty_dsubst rho B)) (unglue a' f' (tm_ren xi (tm_dsubst rho u)))).
Proof.
  unfold ocomp at 1; cbn [ty_size ocompn].
  split; intros (Hu & HT & HB); (split; [exact Hu | split]); intros rho;
    [intros Ha | intros xi Delta Hxi HD Ha a' f' Hf | intros Ha
     | intros xi Delta Hxi HD Ha a' f' Hf].
  - refine (proj1 (ocomp_fuel _ _ _ _ _) (HT rho Ha)); size_tac.
  - refine (proj1 (ocomp_fuel _ _ _ _ _) (HB rho xi Delta Hxi HD Ha a' f' Hf)); size_tac.
  - refine (proj2 (ocomp_fuel _ _ _ _ _) (HT rho Ha)); size_tac.
  - refine (proj2 (ocomp_fuel _ _ _ _ _) (HB rho xi Delta Hxi HD Ha a' f' Hf)); size_tac.
Qed.

Lemma ocomp_typed Gamma A u : ocomp Gamma A u -> has_ty [] Gamma u A.
Proof.
  unfold ocomp; destruct (ty_size A) eqn:E; [pose proof (ty_size_pos A); lia |].
  now intros [H _].
Qed.

(** * The predicates at the stage itself *)

Lemma ocomp_bool_nf Gamma u :
  ocomp Gamma TBool u -> exists v, nf_tm SBool v /\ tm_eq [] Gamma u v TBool.
Proof.
  intros [_ H]; destruct (H dvar) as (v & Hv & Huv).
  rewrite dctx_id, tm_dsubst_id in Huv; now exists v.
Qed.

Lemma ocomp_app Gamma Delta A B u xi a :
  ocomp Gamma (TPi A B) u -> ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  ocomp Delta (ty_ren xi A) a ->
  ocomp Delta (ty_subst1 a (ty_ren (up_ren xi) B)) (app (tm_ren xi u) a).
Proof.
  rewrite ocomp_pi; intros [_ H] Hxi HD Ha; specialize (H dvar xi Delta).
  rewrite dctx_id, !ty_dsubst_id, tm_dsubst_id in H; exact (H Hxi HD a Ha).
Qed.

Lemma ocomp_proj Gamma A B u :
  ocomp Gamma (TSigma A B) u ->
  ocomp Gamma A (fst u) /\ ocomp Gamma (ty_subst1 (fst u) B) (snd u).
Proof.
  rewrite ocomp_sigma; intros [_ H]; specialize (H dvar).
  rewrite dctx_id, !ty_dsubst_id, tm_dsubst_id in H; exact H.
Qed.

(** At a Glue type, [unglue] at the stage itself when the cofibration
    fails, and the term at [T] when it holds. *)
Lemma ocomp_unglue Gamma a T f B u :
  ocomp Gamma (TGlue a T f B) u -> ~ entails [] a -> wf_ctx [] Gamma ->
  has_ty [a] Gamma f (equiv T B) -> ocomp Gamma B (unglue a f u).
Proof.
  rewrite ocomp_glue; intros (_ & _ & H) Ha HG Hf.
  specialize (H dvar (fun n => n) Gamma); rewrite dctx_id, csubst_id in H.
  specialize (H (ren_ok_id _) HG Ha a f).
  rewrite !ty_dsubst_id, !tm_dsubst_id, !ty_ren_id, !tm_ren_id in H.
  apply H; split; [| split; [| split]]; [apply E_hyp; now left .. | now apply E_refl | exact Hf].
Qed.

Lemma ocomp_glue_face Gamma a T f B u :
  ocomp Gamma (TGlue a T f B) u -> entails [] a -> ocomp Gamma T u.
Proof.
  rewrite ocomp_glue; intros (_ & H & _) Ha; specialize (H dvar).
  rewrite csubst_id in H; specialize (H Ha).
  now rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in H.
Qed.

(** * Examples *)

Example ocomp_true : ocomp [] TBool ttrue.
Proof.
  apply ocomp_bool; split; [repeat constructor |].
  intros rho; exists ttrue; split; [constructor | repeat constructor].
Qed.
