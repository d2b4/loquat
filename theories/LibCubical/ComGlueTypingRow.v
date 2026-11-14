(** Typing of the right side of the cubical rows' Kan equation of Glue
    types, generic over the terms and the judgments: when the left side
    has the premises of a [com], the incoherent composition [icom_glue]
    and the aligned composition [com_glue] have the type of the left
    side. A module type [ComGlueJudgments] holds C1a's cofibrations, the
    row's syntax, judgments and definitions, its computations through
    Glue types and [unglue], as laws, and the laws, rules and lemmas the
    proofs use; a functor [Make] over it proves the lemmas. A rung's
    `RowComGlueTyping.v` gives the fields, and its `ComGlueTyping.v`
    includes [Make] at that row.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's to C5's [ComGlueTyping.v]
    (CartesianGlue, CartesianCircle, CartesianUniverses,
    CartesianTarget), written for the equation of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.7 ([adjust_com], p. 443) and
    §2.11 (pp. 448–449), which defines it from [adjust_com] and the
    incoherent composition [icom], argues in prose that the parts of
    [icom] are typed, and gives no derivation that the right side has
    the left side's type. The tube of the incoherent composition is the
    left side's tube at [r'] and its base where [r = r']; there the
    [unglue]s of the base at [r] and at [r'] are equal. Where [∀z.α]
    holds, the line is [T] all along. Folded from the shared library's
    section file `ComGlueTyping.v` into this functor on 2026-11-13
    (owner decision of that day, decisions.md), with [T_unglue] and
    [hfiber_wf] in the forms the rows' chain already gives; the module
    type and functor follow the reuse pilot
    (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

Module Type ComGlueJudgments.
  (** C1a's dimension terms and cofibrations, and its entailment and
      order. *)
  Parameter Inline dim cof : Type.
  Parameter Inline ceq : dim -> dim -> cof.
  Parameter Inline cor : cof -> cof -> cof.
  Parameter Inline call cshift : cof -> cof.
  Parameter Inline csubst1 : dim -> cof -> cof.
  Parameter Inline cshift_ctx : list cof -> list cof.
  Parameter Inline entails : list cof -> cof -> Prop.
  Parameter Inline cof_le : list cof -> list cof -> Prop.

  (** The row's syntax, operations, judgments and definitions. *)
  Parameter Inline ty tm : Type.
  Parameter Inline TPi TSigma : ty -> ty -> ty.
  Parameter Inline var : nat -> tm.
  Parameter Inline fst : tm -> tm.
  Parameter Inline ty_ren : (nat -> nat) -> ty -> ty.
  Parameter Inline ty_dsubst1 : dim -> ty -> ty.
  Parameter Inline tm_dsubst1 : dim -> tm -> tm.
  Parameter Inline dshift_ctx : list ty -> list ty.
  Parameter Inline TGlue : cof -> ty -> tm -> ty -> ty.
  Parameter Inline app : tm -> tm -> tm.
  Parameter Inline snd : tm -> tm.
  Parameter Inline unglue : cof -> tm -> tm -> tm.
  Parameter Inline tsplit : cof -> tm -> cof -> tm -> tm.
  Parameter Inline com : ty -> dim -> dim -> cof -> tm -> tm -> tm.
  Parameter Inline fill : ty -> dim -> cof -> tm -> tm -> tm.
  Parameter Inline contractible : ty -> ty.
  Parameter Inline hfiber : ty -> ty -> tm -> tm -> ty.
  Parameter Inline equiv : ty -> ty -> ty.
  Parameter Inline equiv_fun : tm -> tm.
  Parameter Inline glue_to_fiber : cof -> tm -> tm -> tm.
  Parameter Inline contr_extend : ty -> tm -> cof -> tm -> tm.
  Parameter Inline wglue : cof -> tm -> ty -> tm -> tm -> cof -> tm -> tm.
  Parameter Inline icom_glue com_glue : cof -> ty -> tm -> ty -> dim -> dim -> cof -> tm -> tm -> tm.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline ty_eq : list cof -> list ty -> ty -> ty -> Prop.
  Parameter Inline tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop.
  Parameter Inline kan_ok : list cof -> list ty -> ty -> dim -> dim -> cof -> tm -> tm -> Prop.

  (** C1a's and the row's definitions and computations, which the row
      proves by [eq_refl]. *)
  Parameter Inline cshift_ctx_def : forall phi, cshift_ctx phi = map cshift phi.
  Parameter Inline cshift_cor : forall a c, cshift (cor a c) = cor (cshift a) (cshift c).
  Parameter Inline ty_dsubst1_glue : forall r a T f B, ty_dsubst1 r (TGlue a T f B) =
    TGlue (csubst1 r a) (ty_dsubst1 r T) (tm_dsubst1 r f) (ty_dsubst1 r B).
  Parameter Inline tm_dsubst1_unglue : forall r a f g,
    tm_dsubst1 r (unglue a f g) = unglue (csubst1 r a) (tm_dsubst1 r f) (tm_dsubst1 r g).
  Parameter Inline kan_ok_def : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b =
    (wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
     has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
     has_ty phi Gamma b (ty_dsubst1 r A) /\
     tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A)).
  Parameter Inline icom_glue_def : forall a T f B r r' c t b, icom_glue a T f B r r' c t b =
    wglue (csubst1 r' a) (tm_dsubst1 r' f) (ty_dsubst1 r' B)
      (contr_extend
         (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f))
            (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)))
         (app (snd (tm_dsubst1 r' f))
            (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)))
         (cor c (ceq r r'))
         (glue_to_fiber (csubst1 r' a) (tm_dsubst1 r' f)
            (tsplit c (tm_dsubst1 r' t) (ceq r r') b)))
      (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b))
      (cor c (ceq r r')) (tsplit c (tm_dsubst1 r' t) (ceq r r') b).
  Parameter Inline com_glue_def : forall a T f B r r' c t b, com_glue a T f B r r' c t b =
    icom_glue a T f B r r' (cor c (call a))
      (tsplit (cshift c) t (cshift (call a)) (fill T r c t b)) b.
  Parameter Inline equiv_def : forall T B, equiv T B =
    TSigma (TPi T (ty_ren S B))
      (TPi (ty_ren S B)
         (contractible (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0)))).
  Parameter Inline equiv_fun_def : forall f, equiv_fun f = fst f.

  (** C1a's rules and laws of entailment and order, and the row's laws of
      its syntax. *)
  Parameter Inline E_hyp : forall phi a, In a phi -> entails phi a.
  Parameter Inline E_all_elim : forall phi a r, entails phi (call a) -> entails phi (csubst1 r a).
  Parameter Inline E_transport : forall phi a r s,
    entails phi (ceq r s) -> entails phi (csubst1 r a) -> entails phi (csubst1 s a).
  Parameter Inline ceq_sym : forall phi r s, entails phi (ceq r s) -> entails phi (ceq s r).
  Parameter Inline cof_le_tl : forall phi a, cof_le (a :: phi) phi.
  Parameter Inline cof_le_cons_r : forall psi phi a,
    cof_le psi phi -> entails psi a -> cof_le psi (a :: phi).
  Parameter Inline cof_le_incl : forall phi psi, incl phi psi -> cof_le psi phi.
  Parameter Inline entails_le : forall phi psi a, entails phi a -> cof_le psi phi -> entails psi a.
  Parameter Inline entails_all_shift : forall a psi, entails (cshift (call a) :: psi) a.
  Parameter Inline ty_dsubst1_equiv : forall r T B,
    ty_dsubst1 r (equiv T B) = equiv (ty_dsubst1 r T) (ty_dsubst1 r B).
  Parameter Inline tm_dsubst1_split : forall r a t b u,
    tm_dsubst1 r (tsplit (cshift a) t (cshift b) u) =
    tsplit a (tm_dsubst1 r t) b (tm_dsubst1 r u).

  (** The row's rules; [T_unglue_wf] takes the premise that some rows'
      [T_unglue] asks for and others do not. *)
  Parameter Inline T_conv : forall phi Gamma t A B,
    has_ty phi Gamma t A -> ty_eq phi Gamma A B -> has_ty phi Gamma t B.
  Parameter Inline T_fst : forall phi Gamma A B t,
    has_ty phi Gamma t (TSigma A B) -> has_ty phi Gamma (fst t) A.
  Parameter Inline T_unglue_wf : forall phi Gamma a T f B g,
    wf_ty phi Gamma (TGlue a T f B) ->
    has_ty (a :: phi) Gamma f (equiv T B) -> has_ty phi Gamma g (TGlue a T f B) ->
    has_ty phi Gamma (unglue a f g) B.
  Parameter Inline T_split : forall phi Gamma A a t b u,
    entails phi (cor a b) -> wf_ty phi Gamma A -> has_ty (a :: phi) Gamma t A ->
    has_ty (b :: phi) Gamma u A -> tm_eq (b :: a :: phi) Gamma t u A ->
    has_ty phi Gamma (tsplit a t b u) A.
  Parameter Inline TE_sym : forall phi Gamma A B, ty_eq phi Gamma A B -> ty_eq phi Gamma B A.
  Parameter Inline TE_glue_face : forall phi Gamma a T f B,
    wf_ty phi Gamma (TGlue a T f B) -> entails phi a -> ty_eq phi Gamma (TGlue a T f B) T.
  Parameter Inline E_refl : forall phi Gamma t A, has_ty phi Gamma t A -> tm_eq phi Gamma t t A.
  Parameter Inline E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A.
  Parameter Inline E_trans : forall phi Gamma t u v A,
    tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A -> tm_eq phi Gamma t v A.
  Parameter Inline E_conv : forall phi Gamma t u A B,
    tm_eq phi Gamma t u A -> ty_eq phi Gamma A B -> tm_eq phi Gamma t u B.
  Parameter Inline E_unglue : forall phi Gamma a a' T f f' B g g',
    has_ty phi Gamma g (TGlue a T f B) -> entails (a :: phi) a' -> entails (a' :: phi) a ->
    tm_eq (a :: phi) Gamma f f' (equiv T B) -> tm_eq phi Gamma g g' (TGlue a T f B) ->
    tm_eq phi Gamma (unglue a f g) (unglue a' f' g') B.
  Parameter Inline E_split_l : forall phi Gamma A a t b u,
    has_ty phi Gamma (tsplit a t b u) A -> entails phi a -> tm_eq phi Gamma (tsplit a t b u) t A.
  Parameter Inline E_split_r : forall phi Gamma A a t b u,
    has_ty phi Gamma (tsplit a t b u) A -> entails phi b -> tm_eq phi Gamma (tsplit a t b u) u A.
  Parameter Inline E_com_tube : forall phi Gamma A r r' a t b,
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) -> entails phi a ->
    tm_eq phi Gamma (com A r r' a t b) (tm_dsubst1 r' t) (ty_dsubst1 r' A).
  Parameter Inline E_com_refl : forall phi Gamma A r r' a t b,
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) -> entails phi (ceq r r') ->
    tm_eq phi Gamma (com A r r' a t b) b (ty_dsubst1 r' A).

  (** The lemmas of the row's judgments that the proofs use. *)
  Parameter Inline wf_ty_dsubst1 : forall phi Gamma A r,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A -> wf_ty phi Gamma (ty_dsubst1 r A).
  Parameter Inline has_ty_dsubst1 : forall phi Gamma t A r,
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A -> has_ty phi Gamma (tm_dsubst1 r t) (ty_dsubst1 r A).
  Parameter Inline wf_ty_cof_le : forall phi Gamma A, wf_ty phi Gamma A ->
    forall psi, cof_le psi phi -> wf_ty psi Gamma A.
  Parameter Inline wf_ty_incl : forall phi psi Gamma A,
    wf_ty phi Gamma A -> incl phi psi -> wf_ty psi Gamma A.
  Parameter Inline has_ty_incl : forall phi psi Gamma t A,
    has_ty phi Gamma t A -> incl phi psi -> has_ty psi Gamma t A.
  Parameter Inline tm_eq_incl : forall phi psi Gamma t u A,
    tm_eq phi Gamma t u A -> incl phi psi -> tm_eq psi Gamma t u A.
  Parameter Inline tm_eq_or : forall phi Gamma a b t u A,
    entails phi (cor a b) -> wf_ty phi Gamma A -> has_ty phi Gamma t A -> has_ty phi Gamma u A ->
    tm_eq (a :: phi) Gamma t u A -> tm_eq (b :: phi) Gamma t u A -> tm_eq phi Gamma t u A.
  Parameter Inline ty_eq_dim : forall phi Gamma r r', entails phi (ceq r r') -> forall A,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    ty_eq phi Gamma (ty_dsubst1 r A) (ty_dsubst1 r' A).
  Parameter Inline tm_eq_dim : forall phi Gamma r r', entails phi (ceq r r') -> forall t A,
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
    tm_eq phi Gamma (tm_dsubst1 r t) (tm_dsubst1 r' t) (ty_dsubst1 r A).
  Parameter Inline tm_eq_dim_cof : forall phi Gamma r r' a t A,
    entails phi (ceq r r') -> has_ty (a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
    tm_eq (csubst1 r a :: phi) Gamma (tm_dsubst1 r t) (tm_dsubst1 r' t) (ty_dsubst1 r A).
  Parameter Inline wf_glue_inv : forall phi Gamma a T f B,
    wf_ty phi Gamma (TGlue a T f B) ->
    wf_ty phi Gamma B /\ wf_ty (a :: phi) Gamma T /\ has_ty (a :: phi) Gamma f (equiv T B).
  Parameter Inline has_ty_kan : forall phi Gamma A r r' a t b,
    kan_ok phi Gamma A r r' a t b -> has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
  Parameter Inline has_ty_fill : forall phi Gamma A r r' a t b,
    kan_ok phi Gamma A r r' a t b -> has_ty (cshift_ctx phi) (dshift_ctx Gamma) (fill A r a t b) A.
  Parameter Inline fill_tube : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (fill A r a t b) t A.
  Parameter Inline fill_base : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b ->
    tm_eq phi Gamma (tm_dsubst1 r (fill A r a t b)) b (ty_dsubst1 r A).
  Parameter Inline hfiber_wf : forall phi Gamma T B f b,
    wf_ty phi Gamma T -> wf_ty phi Gamma B ->
    has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
    wf_ty phi Gamma (hfiber T B f b).
  Parameter Inline has_ty_contr_extend : forall phi Gamma A c b x,
    wf_ty phi Gamma A -> has_ty phi Gamma c (contractible A) -> has_ty (b :: phi) Gamma x A ->
    has_ty phi Gamma (contr_extend A c b x) A /\
    tm_eq (b :: phi) Gamma (contr_extend A c b x) x A.
  Parameter Inline has_ty_glue_to_fiber : forall phi Gamma a T f B g v,
    wf_ty phi Gamma (TGlue a T f B) -> entails phi a -> has_ty phi Gamma g (TGlue a T f B) ->
    has_ty phi Gamma v B -> tm_eq phi Gamma (unglue a f g) v B ->
    has_ty phi Gamma (glue_to_fiber a f g) (hfiber T B (equiv_fun f) v).
  Parameter Inline has_ty_equiv_contr : forall phi Gamma T B f v,
    has_ty phi Gamma f (equiv T B) -> has_ty phi Gamma v B ->
    has_ty phi Gamma (app (snd f) v) (contractible (hfiber T B (equiv_fun f) v)).
  Parameter Inline has_ty_wglue : forall phi Gamma a T f B h b c g,
    wf_ty phi Gamma (TGlue a T f B) ->
    has_ty (a :: phi) Gamma h (hfiber T B (equiv_fun f) b) ->
    has_ty phi Gamma b B ->
    has_ty (c :: phi) Gamma g (TGlue a T f B) ->
    tm_eq (c :: phi) Gamma (unglue a f g) b B ->
    tm_eq (c :: a :: phi) Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) b) ->
    has_ty phi Gamma (wglue a f B h b c g) (TGlue a T f B).
End ComGlueJudgments.

Module Make (Import R : ComGlueJudgments).

Local Lemma cshift_ctx_cons a phi : cshift_ctx (a :: phi) = cshift a :: cshift_ctx phi.
Proof. now rewrite !cshift_ctx_def. Qed.

(** Close an inclusion of cofibration contexts, through the contexts
    that the proofs name. *)
Local Ltac inc_cof := intros ? ?;
  repeat match goal with x := _ : list cof |- _ => subst x end; rewrite ?cshift_ctx_cons in *; simpl in *; tauto.

(** A term under a further cofibration, at a dimension. *)
Local Lemma has_ty_dsubst1_cons phi Gamma c t A r :
  has_ty (cshift c :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  has_ty (c :: phi) Gamma (tm_dsubst1 r t) (ty_dsubst1 r A).
Proof. intros H; apply has_ty_dsubst1; now rewrite cshift_ctx_cons. Qed.

(** The first component of an equivalence is a function. *)
Local Lemma has_ty_equiv_fun phi Gamma T B f :
  has_ty phi Gamma f (equiv T B) -> has_ty phi Gamma (equiv_fun f) (TPi T (ty_ren S B)).
Proof. rewrite equiv_def, equiv_fun_def; apply T_fst. Qed.

(** * The incoherent composition *)

(** The premises of the steps of the incoherent composition: the
    [com] of the [unglue]s, the tube [g] and its [unglue], and the
    fiber of [g]. *)
Lemma icom_glue_parts phi Gamma a T f B r r' c t b :
  kan_ok phi Gamma (TGlue a T f B) r r' c t b ->
  kan_ok phi Gamma B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b) /\
  has_ty (cor c (ceq r r') :: phi) Gamma (tsplit c (tm_dsubst1 r' t) (ceq r r') b)
    (TGlue (csubst1 r' a) (ty_dsubst1 r' T) (tm_dsubst1 r' f) (ty_dsubst1 r' B)) /\
  tm_eq (cor c (ceq r r') :: phi) Gamma
    (unglue (csubst1 r' a) (tm_dsubst1 r' f) (tsplit c (tm_dsubst1 r' t) (ceq r r') b))
    (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)) (ty_dsubst1 r' B) /\
  has_ty (cor c (ceq r r') :: csubst1 r' a :: phi) Gamma
    (glue_to_fiber (csubst1 r' a) (tm_dsubst1 r' f) (tsplit c (tm_dsubst1 r' t) (ceq r r') b))
    (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f))
       (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b))).
Proof.
  intros Hk; rewrite kan_ok_def in Hk; destruct Hk as (HL & Ht & Hb & Etb).
  rewrite ty_dsubst1_glue in Hb, Etb.
  destruct (wf_glue_inv _ _ _ _ _ _ HL) as (HB & HT & Hf).
  assert (HGr : wf_ty phi Gamma
    (TGlue (csubst1 r a) (ty_dsubst1 r T) (tm_dsubst1 r f) (ty_dsubst1 r B)))
    by (rewrite <- ty_dsubst1_glue; exact (wf_ty_dsubst1 _ _ _ r HL)).
  set (a' := csubst1 r' a); set (f' := tm_dsubst1 r' f); set (B' := ty_dsubst1 r' B);
    set (T' := ty_dsubst1 r' T).
  assert (HG' : wf_ty phi Gamma (TGlue a' T' f' B'))
    by (unfold a', T', f', B'; rewrite <- ty_dsubst1_glue; exact (wf_ty_dsubst1 _ _ _ r' HL)).
  destruct (wf_glue_inv _ _ _ _ _ _ HGr) as (HBr & HTr & Hfr).
  destruct (wf_glue_inv _ _ _ _ _ _ HG') as (HB' & HT' & Hf').
  set (b' := com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)).
  set (d := cor c (ceq r r')); set (g := tsplit c (tm_dsubst1 r' t) (ceq r r') b).
  (* the composition [b'] of the [unglue]s *)
  assert (HkB : kan_ok phi Gamma B r r' c (unglue a f t)
    (unglue (csubst1 r a) (tm_dsubst1 r f) b)).
  { rewrite kan_ok_def.
    split; [exact HB |]; split; [apply (T_unglue_wf _ _ _ T); [eapply wf_ty_incl; [exact HL | inc_cof] | eapply has_ty_incl; [exact Hf | inc_cof] | exact Ht] |
      split; [exact (T_unglue_wf _ _ _ _ _ _ _ HGr Hfr Hb) |]].
    rewrite tm_dsubst1_unglue.
    pose proof (has_ty_dsubst1_cons _ _ _ _ _ r Ht) as Htr; rewrite ty_dsubst1_glue in Htr.
    eapply E_unglue; [exact Htr | apply E_hyp; now left | apply E_hyp; now left |
      apply E_refl; eapply has_ty_incl; [exact Hfr | inc_cof] | exact Etb]. }
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HkB) as Hb'; fold b' in Hb'.
  (* the tube [g] of the incoherent composition *)
  assert (Hrr : forall psi, incl phi psi -> entails psi (ceq r r') ->
    ty_eq psi Gamma
      (TGlue (csubst1 r a) (ty_dsubst1 r T) (tm_dsubst1 r f) (ty_dsubst1 r B))
      (TGlue a' T' f' B')).
  { intros psi Hi Hr; unfold a', T', f', B'; rewrite <- !ty_dsubst1_glue.
    apply (ty_eq_dim _ _ _ _ Hr).
    eapply wf_ty_incl; [exact HL | rewrite !cshift_ctx_def; now apply incl_map]. }
  assert (Hg : has_ty (d :: phi) Gamma g (TGlue a' T' f' B')).
  { pose proof (has_ty_dsubst1_cons _ _ _ _ _ r' Ht) as Htr'; rewrite ty_dsubst1_glue in Htr'.
    apply T_split; [apply E_hyp; now left | eapply wf_ty_incl; [exact HG' | inc_cof] |
      eapply has_ty_incl; [exact Htr' | inc_cof] |
      apply (T_conv _ _ _ _ _ (has_ty_incl phi (ceq r r' :: d :: phi) _ _ _ Hb ltac:(inc_cof)));
      apply Hrr; [inc_cof | apply E_hyp; now left] |].
    set (psi := ceq r r' :: c :: d :: phi).
    assert (Hr : entails psi (ceq r r')) by (apply E_hyp; now left).
    apply (E_conv _ _ _ _
      (TGlue (csubst1 r a) (ty_dsubst1 r T) (tm_dsubst1 r f) (ty_dsubst1 r B)));
      [| apply Hrr; [inc_cof | exact Hr]].
    apply (E_trans _ _ _ (tm_dsubst1 r t)); [| eapply tm_eq_incl; [exact Etb | inc_cof]].
    apply E_sym; rewrite <- ty_dsubst1_glue; apply (tm_eq_dim _ _ _ _ Hr).
    eapply has_ty_incl; [exact Ht | inc_cof]. }
  assert (Eu : tm_eq (d :: phi) Gamma (unglue a' f' g) b' B').
  { apply (tm_eq_or _ _ c (ceq r r')); [apply E_hyp; now left | eapply wf_ty_incl; [exact HB' | inc_cof] |
      apply (T_unglue_wf _ _ _ T'); [eapply wf_ty_incl; [exact HG' | inc_cof] | eapply has_ty_incl; [exact Hf' | inc_cof] | exact Hg] |
      eapply has_ty_incl; [exact Hb' | inc_cof] | |].
    - apply (E_trans _ _ _ (unglue a' f' (tm_dsubst1 r' t))).
      + eapply E_unglue; [eapply has_ty_incl; [exact Hg | inc_cof] | apply E_hyp; now left |
          apply E_hyp; now left | apply E_refl; eapply has_ty_incl; [exact Hf' | inc_cof] |].
        apply E_split_l; [eapply has_ty_incl; [exact Hg | inc_cof] | apply E_hyp; now left].
      + unfold a', f'; rewrite <- tm_dsubst1_unglue.
        apply E_sym, (E_com_tube _ _ _ _ _ _ _ _
          (has_ty_incl phi (c :: d :: phi) _ _ _ Hb' ltac:(inc_cof))); apply E_hyp; now left.
    - set (psi := ceq r r' :: d :: phi).
      assert (Hr : entails psi (ceq r r')) by (apply E_hyp; now left).
      apply (E_trans _ _ _ (unglue a' f' b)).
      + eapply E_unglue; [eapply has_ty_incl; [exact Hg | inc_cof] | apply E_hyp; now left |
          apply E_hyp; now left | apply E_refl; eapply has_ty_incl; [exact Hf' | inc_cof] |].
        apply E_split_r; [eapply has_ty_incl; [exact Hg | inc_cof] | exact Hr].
      + apply (E_trans _ _ _ (unglue (csubst1 r a) (tm_dsubst1 r f) b)).
        * apply E_sym, (E_conv _ _ _ _ (ty_dsubst1 r B));
            [| apply (ty_eq_dim _ _ _ _ Hr); eapply wf_ty_incl; [exact HB | inc_cof]].
          eapply E_unglue; [exact (has_ty_incl phi psi _ _ _ Hb ltac:(inc_cof)) | | |
            | apply E_refl; exact (has_ty_incl phi psi _ _ _ Hb ltac:(inc_cof))].
          -- apply (E_transport _ _ r); [apply E_hyp; right; now left | apply E_hyp; now left].
          -- apply (E_transport _ _ r'); [apply ceq_sym, E_hyp; right; now left |
               apply E_hyp; now left].
          -- pose proof (tm_eq_dim_cof _ _ _ _ _ _ _ Hr
               (has_ty_incl _ (a :: cshift_ctx psi) _ _ _ Hf ltac:(inc_cof))) as E.
             rewrite ty_dsubst1_equiv in E; exact E.
        * apply E_sym, E_com_refl; [eapply has_ty_incl; [exact Hb' | inc_cof] | exact Hr]. }
  assert (Hx : has_ty (d :: a' :: phi) Gamma (glue_to_fiber a' f' g)
    (hfiber T' B' (equiv_fun f') b')).
  { apply has_ty_glue_to_fiber; [eapply wf_ty_incl; [exact HG' | inc_cof] | apply E_hyp; simpl; tauto |
      eapply has_ty_incl; [exact Hg | inc_cof] | eapply has_ty_incl; [exact Hb' | inc_cof] |
      eapply tm_eq_incl; [exact Eu | inc_cof]]. }
  split; [exact HkB | split; [exact Hg | split; [exact Eu | exact Hx]]].
Qed.

(** The incoherent composition has the type of the composition. *)
Lemma has_ty_icom_glue phi Gamma a T f B r r' c t b :
  kan_ok phi Gamma (TGlue a T f B) r r' c t b ->
  has_ty phi Gamma (icom_glue a T f B r r' c t b) (ty_dsubst1 r' (TGlue a T f B)).
Proof.
  intros Hk; destruct (icom_glue_parts _ _ _ _ _ _ _ _ _ _ _ Hk) as (HkB & Hg & Eu & Hx).
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HkB) as Hb'.
  rewrite kan_ok_def in Hk.
  pose proof (wf_ty_dsubst1 _ _ _ r' (proj1 Hk)) as HG'; rewrite ty_dsubst1_glue in HG'.
  destruct (wf_glue_inv _ _ _ _ _ _ HG') as (HB' & HT' & Hf').
  assert (HA : wf_ty (csubst1 r' a :: phi) Gamma
    (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f))
       (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)))).
  { apply hfiber_wf; [exact HT' | eapply wf_ty_incl; [exact HB' | inc_cof] |
      exact (has_ty_equiv_fun _ _ _ _ _ Hf') | eapply has_ty_incl; [exact Hb' | inc_cof]]. }
  destruct (has_ty_contr_extend _ _ _ _ _ _ HA
    (has_ty_equiv_contr _ _ _ _ _ _ Hf' (has_ty_incl phi (_ :: phi) _ _ _ Hb' ltac:(inc_cof))) Hx)
    as [Hh Eh].
  rewrite icom_glue_def, ty_dsubst1_glue.
  exact (has_ty_wglue _ _ _ _ _ _ _ _ _ _ HG' Hh Hb' Hg Eu Eh).
Qed.

(** * The aligned composition *)

(** Where [∀z.α] holds, the line is [T] all along, and the composition's
    premises hold in [T]. *)
Lemma kan_ok_glue_line phi Gamma a T f B r r' c t b :
  kan_ok phi Gamma (TGlue a T f B) r r' c t b -> kan_ok (call a :: phi) Gamma T r r' c t b.
Proof.
  intros Hk; rewrite kan_ok_def in Hk; destruct Hk as (HL & Ht & Hb & Etb).
  rewrite ty_dsubst1_glue in Hb, Etb.
  destruct (wf_glue_inv _ _ _ _ _ _ HL) as (HB & HT & Hf).
  assert (HGr : wf_ty phi Gamma
    (TGlue (csubst1 r a) (ty_dsubst1 r T) (tm_dsubst1 r f) (ty_dsubst1 r B)))
    by (rewrite <- ty_dsubst1_glue; exact (wf_ty_dsubst1 _ _ _ r HL)).
  set (phi1 := call a :: phi).
  assert (Hra : forall psi, incl phi1 psi -> entails psi (csubst1 r a))
    by (intros psi Hi; apply E_all_elim, E_hyp, Hi; now left).
  rewrite kan_ok_def; unfold phi1; rewrite cshift_ctx_cons; fold phi1.
  split; [apply (wf_ty_cof_le _ _ _ HT);
    apply cof_le_cons_r; [apply cof_le_tl | apply entails_all_shift] |].
  split; [apply (T_conv _ _ _ _ _ (has_ty_incl _ (cshift c :: cshift (call a) :: cshift_ctx phi)
      _ _ _ Ht ltac:(inc_cof)));
    apply TE_glue_face; [eapply wf_ty_incl; [exact HL | inc_cof] |];
    apply (entails_le _ _ _ (entails_all_shift _ (cshift_ctx phi))), cof_le_incl; inc_cof |].
  split; [apply (T_conv _ _ _ _ _ (has_ty_incl _ phi1 _ _ _ Hb ltac:(inc_cof)));
    apply TE_glue_face; [eapply wf_ty_incl; [exact HGr | inc_cof] | apply Hra; inc_cof] |].
  apply (E_conv _ _ _ _ _ _ (tm_eq_incl _ (c :: phi1) _ _ _ _ Etb ltac:(inc_cof))).
  apply TE_glue_face; [eapply wf_ty_incl; [exact HGr | inc_cof] | apply Hra; inc_cof].
Qed.

(** The premises of the incoherent composition that [com_glue] is: the
    tube's second part is [T]'s filler where [∀z.α] holds, in the Glue
    type by its face rule. *)
Lemma kan_ok_com_glue phi Gamma a T f B r r' c t b :
  kan_ok phi Gamma (TGlue a T f B) r r' c t b ->
  kan_ok phi Gamma (TGlue a T f B) r r' (cor c (call a))
    (tsplit (cshift c) t (cshift (call a)) (fill T r c t b)) b.
Proof.
  intros Hk; pose proof (kan_ok_glue_line _ _ _ _ _ _ _ _ _ _ _ Hk) as HkT.
  pose proof Hk as Hk'; rewrite kan_ok_def in Hk'; destruct Hk' as (HL & Ht & Hb & Etb).
  rewrite ty_dsubst1_glue in Hb, Etb.
  assert (HGr : wf_ty phi Gamma
    (TGlue (csubst1 r a) (ty_dsubst1 r T) (tm_dsubst1 r f) (ty_dsubst1 r B)))
    by (rewrite <- ty_dsubst1_glue; exact (wf_ty_dsubst1 _ _ _ r HL)).
  assert (Hra : forall psi, incl (call a :: phi) psi -> entails psi (csubst1 r a))
    by (intros psi Hi; apply E_all_elim, E_hyp, Hi; now left).
  set (u := tsplit (cshift c) t (cshift (call a)) (fill T r c t b)).
  assert (Hu : has_ty (cshift (cor c (call a)) :: cshift_ctx phi) (dshift_ctx Gamma) u
    (TGlue a T f B)).
  { rewrite cshift_cor.
    apply T_split; [apply E_hyp; now left | eapply wf_ty_incl; [exact HL | inc_cof] |
      eapply has_ty_incl; [exact Ht | inc_cof] | |].
    - apply (T_conv _ _ _ T);
        [eapply has_ty_incl; [exact (has_ty_fill _ _ _ _ _ _ _ _ HkT) | inc_cof] |].
      apply TE_sym, TE_glue_face; [eapply wf_ty_incl; [exact HL | inc_cof] |].
      apply (entails_le _ _ _ (entails_all_shift _ (cshift_ctx phi))), cof_le_incl; inc_cof.
    - apply E_sym, (E_conv _ _ _ _ T);
        [eapply tm_eq_incl; [exact (fill_tube _ _ _ _ _ _ _ _ HkT) | inc_cof] |].
      apply TE_sym, TE_glue_face; [eapply wf_ty_incl; [exact HL | inc_cof] |].
      apply (entails_le _ _ _ (entails_all_shift _ (cshift_ctx phi))), cof_le_incl; inc_cof. }
  rewrite kan_ok_def.
  split; [exact HL |]; split; [exact Hu |]; split; [rewrite ty_dsubst1_glue; exact Hb |].
  pose proof (has_ty_dsubst1_cons _ _ _ _ _ r Hu) as Hur.
  rewrite ty_dsubst1_glue in Hur |- *.
  unfold u in Hur |- *; rewrite tm_dsubst1_split in Hur |- *.
  apply (tm_eq_or _ _ c (call a)); [apply E_hyp; now left | eapply wf_ty_incl; [exact HGr | inc_cof] |
    exact Hur | eapply has_ty_incl; [exact Hb | inc_cof] | |].
  - apply (E_trans _ _ _ (tm_dsubst1 r t)); [| eapply tm_eq_incl; [exact Etb | inc_cof]].
    apply E_split_l; [eapply has_ty_incl; [exact Hur | inc_cof] | apply E_hyp; now left].
  - apply (E_trans _ _ _ (tm_dsubst1 r (fill T r c t b))).
    + apply E_split_r; [eapply has_ty_incl; [exact Hur | inc_cof] | apply E_hyp; now left].
    + apply (E_conv _ _ _ _ (ty_dsubst1 r T));
        [eapply tm_eq_incl; [exact (fill_base _ _ _ _ _ _ _ _ HkT) | inc_cof] |].
      apply TE_sym, TE_glue_face; [eapply wf_ty_incl; [exact HGr | inc_cof] | apply Hra; inc_cof].
Qed.

(** The right side of the Kan equation of Glue types has the type of
    its left side. *)
Lemma has_ty_com_glue phi Gamma a T f B r r' c t b :
  kan_ok phi Gamma (TGlue a T f B) r r' c t b ->
  has_ty phi Gamma (com_glue a T f B r r' c t b) (ty_dsubst1 r' (TGlue a T f B)).
Proof.
  intros Hk; rewrite com_glue_def; apply has_ty_icom_glue.
  exact (kan_ok_com_glue _ _ _ _ _ _ _ _ _ _ _ Hk).
Qed.

End Make.
