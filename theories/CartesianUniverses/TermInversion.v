(** Inversion of C4's typing of terms: a derivation of [t : B] ends, up
    to equality of types, in the rule of [t]'s head ([has_ty_inv]); and
    a [λ] or a pair typed under cofibration hypotheses at a Π or Σ type
    has its body or components typed at that type's parts, and a path
    abstraction at a path type its body at the line, past a fresh
    dimension, and its ends equal to the type's, from the injectivity
    of Π, Σ and path types face by face (InjectivityFaces.v). The
    cases of C4's checker that invert a typing derivation read these.
    Part (e3d3b1) of C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, following C3's Inversion.v (CartesianCircle),
    its [typed_as] and [has_ty_inv], with the rules of codes and lifts,
    and C3's CheckerIntro.v, its [lam_inv_hyp], [pair_inv_hyp] and
    [plam_inv_hyp], whose injectivity under hypotheses is here
    InjectivityFaces.v's; [plam_inv_cof] moved from CheckerPlam.v
    (review 9e43a4fd).

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Import Presupposition InjectivityFaces.
Import ListNotations.

(** * The last rule of a derivation *)

(** The premises of the rule of [t]'s head, with [X] the type it
    gives. *)
Definition typed_as (phi : list cof) (Gamma : list ty) (t : tm) (X : ty) : Prop :=
  match t with
  | var n => wf_ctx phi Gamma /\ in_ctx Gamma n X
  | ttrue | tfalse => wf_ctx phi Gamma /\ X = TBool
  | tif C u v1 v2 =>
      wf_ty phi (TBool :: Gamma) C /\ has_ty phi Gamma u TBool /\
      has_ty phi Gamma v1 (ty_subst1 ttrue C) /\
      has_ty phi Gamma v2 (ty_subst1 tfalse C) /\ X = ty_subst1 u C
  | lam t =>
      exists A B, X = TPi A B /\ wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B /\
        has_ty phi (A :: Gamma) t B
  | app t u =>
      exists A B, has_ty phi Gamma t (TPi A B) /\ has_ty phi Gamma u A /\ X = ty_subst1 u B
  | pair u v =>
      exists A B, X = TSigma A B /\ wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B /\
        has_ty phi Gamma u A /\ has_ty phi Gamma v (ty_subst1 u B)
  | fst t => exists B, has_ty phi Gamma t (TSigma X B)
  | snd t => exists A B, has_ty phi Gamma t (TSigma A B) /\ X = ty_subst1 (fst t) B
  | plam t =>
      exists A a0 a1, X = TPath A a0 a1 /\ wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
        has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A /\
        tm_eq phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) /\
        tm_eq phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A)
  | papp t r => exists A a0 a1, has_ty phi Gamma t (TPath A a0 a1) /\ X = ty_dsubst1 r A
  | com A r r' a t b => kan_ok phi Gamma A r r' a t b /\ X = ty_dsubst1 r' A
  | glue a t u =>
      exists T f B, X = TGlue a T f B /\ wf_ty phi Gamma (TGlue a T f B) /\
        has_ty phi Gamma u B /\ has_ty (a :: phi) Gamma t T /\
        tm_eq (a :: phi) Gamma (app (equiv_fun f) t) u B
  | unglue a f g =>
      exists T, wf_ty phi Gamma (TGlue a T f X) /\ has_ty (a :: phi) Gamma f (equiv T X) /\
        has_ty phi Gamma g (TGlue a T f X)
  | tbase | tloop _ => wf_ctx phi Gamma /\ X = TS1
  | s1ind C b l x =>
      wf_ty phi (TS1 :: Gamma) C /\ has_ty phi Gamma b (ty_subst1 tbase C) /\
      has_ty (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) /\
      tm_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C) /\
      tm_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C) /\
      has_ty phi Gamma x TS1 /\ X = ty_subst1 x C
  | abort => entails phi cbot /\ wf_ty phi Gamma X
  | tsplit a t b u =>
      entails phi (cor a b) /\ wf_ty phi Gamma X /\
      has_ty (a :: phi) Gamma t X /\ has_ty (b :: phi) Gamma u X /\
      tm_eq (b :: a :: phi) Gamma t u X
  | cU l j => wf_ctx phi Gamma /\ j < l /\ X = TU l
  | cbool l | cs1 l => wf_ctx phi Gamma /\ X = TU l
  | cpi a b | csigma a b =>
      exists l, X = TU l /\ has_ty phi Gamma a (TU l) /\ has_ty phi (TEl a :: Gamma) b (TU l)
  | cpath a a0 a1 =>
      exists l, X = TU l /\ has_ty (cshift_ctx phi) (dshift_ctx Gamma) a (TU l) /\
        has_ty phi Gamma a0 (TEl (tm_dsubst1 d0 a)) /\ has_ty phi Gamma a1 (TEl (tm_dsubst1 d1 a))
  | cglue c t f b =>
      exists l, X = TU l /\ has_ty phi Gamma b (TU l) /\ has_ty (c :: phi) Gamma t (TU l) /\
        has_ty (c :: phi) Gamma f (equiv (TEl t) (TEl b))
  | clift a => exists l, X = TU (S l) /\ has_ty phi Gamma a (TU l)
  end.

(** A derivation is its head's rule followed by conversions. *)
Theorem has_ty_inv phi Gamma t B :
  has_ty phi Gamma t B -> exists X, typed_as phi Gamma t X /\ ty_eq phi Gamma X B.
Proof.
  intros H; assert (Hrc : exists X, typed_as phi Gamma t X /\ (X = B \/ ty_eq phi Gamma X B)).
  { induction H; try solve [eexists; split; [cbn; unfold kan_ok; repeat split; eauto 10 | left; reflexivity]].
    destruct IHhas_ty as (X & HX & HXA); exists X; split; [exact HX | right].
    destruct HXA as [-> | HXA]; [exact H0 | exact (TE_trans _ _ _ _ _ HXA H0)]. }
  destruct Hrc as (X & HX & [-> | HXB]); [| now exists X].
  exists B; split; [exact HX | exact (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ H))].
Qed.

(** * Introductions at a type of their head *)

(** A [λ] at a Π type has its body at the family, over the domain. *)
Theorem lam_inv_cof phi Gamma t A B :
  has_ty phi Gamma (lam t) (TPi A B) -> has_ty phi (A :: Gamma) t B.
Proof.
  intros H; pose proof (has_ty_wf_ty _ _ _ _ H) as [HA _]%wf_pi_inv.
  destruct (has_ty_inv _ _ _ _ H) as (X & (A' & B' & -> & HA' & _ & Ht) & E).
  destruct (pi_inj_cof _ _ _ _ _ _ E) as [EA EB].
  exact (has_ty_binder _ _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA (TE_sym _ _ _ _ EA) _ _
    (T_conv _ _ _ _ _ Ht EB)).
Qed.

(** A pair at a Σ type has its first component at the domain, its
    second at the family's instance at the first. *)
Theorem pair_inv_cof phi Gamma u v A B :
  has_ty phi Gamma (pair u v) (TSigma A B) ->
  has_ty phi Gamma u A /\ has_ty phi Gamma v (ty_subst1 u B).
Proof.
  intros H; destruct (has_ty_inv _ _ _ _ H) as (X & (A' & B' & -> & HA' & HB' & Hu & Hv) & E).
  destruct (sigma_inj_cof _ _ _ _ _ _ E) as [EA EB]; split; [exact (T_conv _ _ _ _ _ Hu EA) |].
  exact (T_conv _ _ _ _ _ Hv (ty_eq_subst1 _ _ _ _ _ _ (wf_ty_wf_ctx _ _ _ HA') EB Hu)).
Qed.

(** A path abstraction at a path type has its body at the line, past a
    fresh dimension, and the body's ends equal to the type's. *)
Theorem plam_inv_cof phi Gamma t A a0 a1 : has_ty phi Gamma (plam t) (TPath A a0 a1) ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A /\ tm_eq phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) /\
  tm_eq phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A).
Proof.
  intros H; destruct (has_ty_inv _ _ _ _ H) as (X & (A' & a0' & a1' & -> & _ & Ht & E0 & E1) & E).
  destruct (path_inj_cof _ _ _ _ _ _ _ _ E) as (EA & F0 & F1).
  split; [exact (T_conv _ _ _ _ _ Ht EA) |].
  split; refine (E_conv _ _ _ _ _ _ (E_trans _ _ _ _ _ _ _ _) (ty_eq_dsubst1 _ _ _ _ _ EA)); eassumption.
Qed.

(** * Examples *)

(** [true] has only the booleans' type, up to equality. *)
Example true_inv phi Gamma B : has_ty phi Gamma ttrue B -> ty_eq phi Gamma TBool B.
Proof. intros (X & (_ & ->) & E)%has_ty_inv; exact E. Qed.

(** The identity on the booleans, typed at [bool → bool] under any
    hypotheses, has its body typed at the booleans. *)
Example lam_inv_id phi : has_ty phi [] (lam (var 0)) (TPi TBool TBool) -> has_ty phi [TBool] (var 0) TBool.
Proof. apply lam_inv_cof. Qed.
