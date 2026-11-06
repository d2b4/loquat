(** Typing of the cubical rows' weak glue, generic over the terms and
    the judgments: [wglue (α ↦ h) (b) (β ↦ g)] is in the Glue type when
    [h] is in the fiber over [b] where [α] holds, [g] is in the Glue
    type with [unglue g] equal to [b] where [β] holds, and [h] is [g]'s
    fiber where both hold. As in [FiberTyping.v], each lemma takes C1a's
    cofibrations, the row's syntax, judgments and definitions, and the
    rules and lemmas its proof uses as arguments, every one of them in
    the order of the section below, so that a row takes a lemma as
    [gen x] with a notation [gen] that supplies them. The row's
    definitions are hypotheses that it proves by [eq_refl]; the laws of
    its substitutions that the proofs use, and the β-law of a path
    under a dimension shift, are hypotheses stated at the terms they
    rewrite, which each row proves.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's to C4's [WeakGlueTyping.v]
    (CartesianGlue, CartesianCircle, CartesianUniverses), written for
    the weak glue of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia)
    and Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.11 (p. 448), which says that it is in the Glue type
    (where [α] holds, the composition in [B] is [f(fst h)] at its end)
    without a derivation.

    System: LibCubical. Layer: syntactic metatheory.
    Dependencies: Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section WeakGlueTyping.

(** C1a's dimension terms and cofibrations, and its entailment and
    order. *)
Variables (dim cof : Type) (dvar : nat -> dim) (d0 d1 : dim)
  (cor : cof -> cof -> cof) (cshift : cof -> cof) (cshift_ctx : list cof -> list cof)
  (entails : list cof -> cof -> Prop) (cof_le : list cof -> list cof -> Prop).

(** The row's syntax, operations, judgments and definitions. *)
Variables (ty tm : Type)
  (ty_dsubst1 : dim -> ty -> ty) (tm_dsubst1 : dim -> tm -> tm)
  (ty_dshift : ty -> ty) (tm_dshift : tm -> tm)
  (dshift_ctx : list ty -> list ty)
  (ty_ren : (nat -> nat) -> ty -> ty) (tm_ren : (nat -> nat) -> tm -> tm)
  (ty_subst1 : tm -> ty -> ty)
  (TSigma : ty -> ty -> ty) (TPath : ty -> tm -> tm -> ty)
  (TGlue : cof -> ty -> tm -> ty -> ty)
  (var : nat -> tm) (app : tm -> tm -> tm) (fst snd plam : tm -> tm)
  (papp : tm -> dim -> tm) (glue : cof -> tm -> tm -> tm) (unglue : cof -> tm -> tm -> tm)
  (tsplit : cof -> tm -> cof -> tm -> tm)
  (com hcom : ty -> dim -> dim -> cof -> tm -> tm -> tm)
  (hfiber : ty -> ty -> tm -> tm -> ty) (equiv : ty -> ty -> ty)
  (equiv_fun : tm -> tm) (glue_to_fiber : cof -> tm -> tm -> tm)
  (wglue : cof -> tm -> ty -> tm -> tm -> cof -> tm -> tm)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop)
  (kan_ok : list cof -> list ty -> ty -> dim -> dim -> cof -> tm -> tm -> Prop).

(** C1a's and the row's definitions and computations, which the row
    proves by [eq_refl]. *)
Hypotheses
  (cshift_ctx_cons : forall a phi, cshift_ctx (a :: phi) = cshift a :: cshift_ctx phi)
  (cshift_cor : forall a c, cshift (cor a c) = cor (cshift a) (cshift c))
  (hcom_def : forall A r r' a t b, hcom A r r' a t b = com (ty_dshift A) r r' a t b)
  (hfiber_def : forall T B f b, hfiber T B f b =
    TSigma T (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S f) (var 0)) (tm_ren S b)))
  (wglue_def : forall a f B h b c g, wglue a f B h b c g =
    glue a (fst h)
      (hcom B d1 d0 (cor a c)
         (tsplit (cshift a) (papp (tm_dshift (snd h)) (dvar 0))
            (cshift c) (tm_dshift (unglue a f g)))
         b))
  (kan_ok_def : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b =
    (wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
     has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
     has_ty phi Gamma b (ty_dsubst1 r A) /\
     tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A))).

(** C1a's rules of entailment and order, and the row's laws, stated at
    the terms they rewrite. *)
Hypotheses
  (E_hyp : forall phi a, In a phi -> entails phi a)
  (E_or_l : forall phi a b, entails phi a -> entails phi (cor a b))
  (cof_le_tl : forall phi a, cof_le (a :: phi) phi)
  (cof_le_cons_r : forall psi phi a, cof_le psi phi -> entails psi a -> cof_le psi (a :: phi))
  (ty_dsubst1_shift : forall r A, ty_dsubst1 r (ty_dshift A) = A)
  (tm_dsubst1_shift : forall r t, tm_dsubst1 r (tm_dshift t) = t)
  (papp_shift_end : forall r p, tm_dsubst1 r (papp (tm_dshift p) (dvar 0)) = papp p r)
  (tm_dsubst1_split : forall r a t b u,
    tm_dsubst1 r (tsplit (cshift a) t (cshift b) u) =
    tsplit a (tm_dsubst1 r t) b (tm_dsubst1 r u))
  (hfiber_path_ty : forall B F v g,
    ty_subst1 g (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v)) =
    TPath (ty_dshift B) (app F g) v).

(** The row's rules. *)
Hypotheses
  (T_fst : forall phi Gamma A B t, has_ty phi Gamma t (TSigma A B) -> has_ty phi Gamma (fst t) A)
  (T_snd : forall phi Gamma A B t,
    has_ty phi Gamma t (TSigma A B) -> has_ty phi Gamma (snd t) (ty_subst1 (fst t) B))
  (T_papp : forall phi Gamma A a0 a1 t r,
    has_ty phi Gamma t (TPath A a0 a1) -> has_ty phi Gamma (papp t r) (ty_dsubst1 r A))
  (T_glue : forall phi Gamma a T f B t u,
    wf_ty phi Gamma (TGlue a T f B) -> has_ty phi Gamma u B -> has_ty (a :: phi) Gamma t T ->
    tm_eq (a :: phi) Gamma (app (equiv_fun f) t) u B ->
    has_ty phi Gamma (glue a t u) (TGlue a T f B))
  (T_unglue : forall phi Gamma a T f B g,
    wf_ty phi Gamma (TGlue a T f B) ->
    has_ty (a :: phi) Gamma f (equiv T B) -> has_ty phi Gamma g (TGlue a T f B) ->
    has_ty phi Gamma (unglue a f g) B)
  (T_split : forall phi Gamma A a t b u,
    entails phi (cor a b) -> wf_ty phi Gamma A -> has_ty (a :: phi) Gamma t A ->
    has_ty (b :: phi) Gamma u A -> tm_eq (b :: a :: phi) Gamma t u A ->
    has_ty phi Gamma (tsplit a t b u) A)
  (E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A)
  (E_trans : forall phi Gamma t u v A,
    tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A -> tm_eq phi Gamma t v A)
  (E_papp0 : forall phi Gamma A a0 a1 t,
    has_ty phi Gamma t (TPath A a0 a1) -> tm_eq phi Gamma (papp t d0) a0 (ty_dsubst1 d0 A))
  (E_papp1 : forall phi Gamma A a0 a1 t,
    has_ty phi Gamma t (TPath A a0 a1) -> tm_eq phi Gamma (papp t d1) a1 (ty_dsubst1 d1 A))
  (E_split_l : forall phi Gamma A a t b u,
    has_ty phi Gamma (tsplit a t b u) A -> entails phi a -> tm_eq phi Gamma (tsplit a t b u) t A)
  (E_split_r : forall phi Gamma A a t b u,
    has_ty phi Gamma (tsplit a t b u) A -> entails phi b -> tm_eq phi Gamma (tsplit a t b u) u A)
  (E_com_tube : forall phi Gamma A r r' a t b,
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) -> entails phi a ->
    tm_eq phi Gamma (com A r r' a t b) (tm_dsubst1 r' t) (ty_dsubst1 r' A)).

(** The lemmas of the row's judgments that the proofs use. *)
Hypotheses
  (wf_ty_dshift : forall phi Gamma A,
    wf_ty phi Gamma A -> wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A))
  (has_ty_dshift : forall phi Gamma t A,
    has_ty phi Gamma t A -> has_ty (cshift_ctx phi) (dshift_ctx Gamma) (tm_dshift t) (ty_dshift A))
  (has_ty_dsubst1 : forall phi Gamma t A r,
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A -> has_ty phi Gamma (tm_dsubst1 r t) (ty_dsubst1 r A))
  (has_ty_cof_weaken : forall phi a Gamma t A, has_ty phi Gamma t A -> has_ty (a :: phi) Gamma t A)
  (has_ty_cof_le : forall phi Gamma t A, has_ty phi Gamma t A ->
    forall psi, cof_le psi phi -> has_ty psi Gamma t A)
  (wf_ty_incl : forall phi psi Gamma A, wf_ty phi Gamma A -> incl phi psi -> wf_ty psi Gamma A)
  (has_ty_incl : forall phi psi Gamma t A,
    has_ty phi Gamma t A -> incl phi psi -> has_ty psi Gamma t A)
  (tm_eq_incl : forall phi psi Gamma t u A,
    tm_eq phi Gamma t u A -> incl phi psi -> tm_eq psi Gamma t u A)
  (tm_eq_or : forall phi Gamma a b t u A,
    entails phi (cor a b) -> wf_ty phi Gamma A -> has_ty phi Gamma t A -> has_ty phi Gamma u A ->
    tm_eq (a :: phi) Gamma t u A -> tm_eq (b :: phi) Gamma t u A -> tm_eq phi Gamma t u A)
  (wf_glue_inv : forall phi Gamma a T f B,
    wf_ty phi Gamma (TGlue a T f B) ->
    wf_ty phi Gamma B /\ wf_ty (a :: phi) Gamma T /\ has_ty (a :: phi) Gamma f (equiv T B))
  (has_ty_kan : forall phi Gamma A r r' a t b,
    kan_ok phi Gamma A r r' a t b -> has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A))
  (has_ty_papp_shift : forall phi Gamma A a0 a1 p,
    has_ty phi Gamma p (TPath (ty_dshift A) a0 a1) ->
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) (papp (tm_dshift p) (dvar 0)) (ty_dshift A))
  (tm_eq_papp_shift : forall phi Gamma A a0 a1 p q,
    tm_eq phi Gamma p q (TPath (ty_dshift A) a0 a1) ->
    tm_eq (cshift_ctx phi) (dshift_ctx Gamma) (papp (tm_dshift p) (dvar 0))
      (papp (tm_dshift q) (dvar 0)) (ty_dshift A))
  (papp_shift_plam : forall psi Gamma B x y u,
    has_ty psi Gamma (plam (tm_dshift u)) (TPath (ty_dshift B) x y) -> has_ty psi Gamma u B ->
    tm_eq (cshift_ctx psi) (dshift_ctx Gamma) (papp (tm_dshift (plam (tm_dshift u))) (dvar 0))
      (tm_dshift u) (ty_dshift B))
  (glue_to_fiber_parts : forall phi Gamma a T f B g v,
    wf_ty phi Gamma (TGlue a T f B) -> entails phi a -> has_ty phi Gamma g (TGlue a T f B) ->
    has_ty phi Gamma v B -> tm_eq phi Gamma (unglue a f g) v B ->
    wf_ty phi Gamma T /\
    wf_ty phi (T :: Gamma)
      (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S (equiv_fun f)) (var 0)) (tm_ren S v)) /\
    has_ty phi Gamma g T /\
    has_ty phi Gamma (plam (tm_dshift (unglue a f g))) (TPath (ty_dshift B) (app (equiv_fun f) g) v))
  (fiber_snd_eq : forall phi Gamma a T f B g v h,
    wf_ty phi Gamma (TGlue a T f B) -> entails phi a -> has_ty phi Gamma g (TGlue a T f B) ->
    has_ty phi Gamma v B -> tm_eq phi Gamma (unglue a f g) v B ->
    tm_eq phi Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) v) ->
    tm_eq phi Gamma (snd h) (plam (tm_dshift (unglue a f g)))
      (TPath (ty_dshift B) (app (equiv_fun f) (fst h)) v)).

(** Close an inclusion of cofibration contexts. *)
Ltac inc := intros ? ?; rewrite ?cshift_ctx_cons in *; simpl in *; tauto.

(** The second component of a fiber is a path. *)
Lemma has_ty_fiber_snd phi Gamma T B F b h :
  has_ty phi Gamma h (hfiber T B F b) ->
  has_ty phi Gamma (snd h) (TPath (ty_dshift B) (app F (fst h)) b).
Proof. intros H; rewrite hfiber_def in H; rewrite <- hfiber_path_ty; exact (T_snd _ _ _ _ _ H). Qed.

(** * Weak glue *)

(** The premises of the [com] of [wglue]. *)
Lemma kan_ok_wglue phi Gamma a T f B h b c g :
  wf_ty phi Gamma (TGlue a T f B) ->
  has_ty (a :: phi) Gamma h (hfiber T B (equiv_fun f) b) ->
  has_ty phi Gamma b B ->
  has_ty (c :: phi) Gamma g (TGlue a T f B) ->
  tm_eq (c :: phi) Gamma (unglue a f g) b B ->
  tm_eq (c :: a :: phi) Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) b) ->
  kan_ok phi Gamma (ty_dshift B) d1 d0 (cor a c)
    (tsplit (cshift a) (papp (tm_dshift (snd h)) (dvar 0)) (cshift c) (tm_dshift (unglue a f g)))
    b.
Proof.
  intros HG Hh Hb Hg Ev Eh; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  pose proof (has_ty_fiber_snd _ _ _ _ _ _ _ Hh) as Hs.
  pose proof (T_papp _ _ _ _ _ _ d1 Hs) as Hs1; rewrite ty_dsubst1_shift in Hs1.
  pose proof (E_papp1 _ _ _ _ _ _ Hs) as Es1; rewrite ty_dsubst1_shift in Es1.
  pose proof (E_papp0 _ _ _ _ _ _ Hs) as Es0; rewrite ty_dsubst1_shift in Es0.
  assert (Hu : has_ty (c :: phi) Gamma (unglue a f g) B)
    by (apply (T_unglue _ _ _ T); [eapply wf_ty_incl; [exact HG | inc] | eapply has_ty_incl; [exact Hf | inc] | exact Hg]).
  pose proof (wf_ty_dshift _ _ _ HB) as HB'.
  set (P := papp (tm_dshift (snd h)) (dvar 0)); set (U := tm_dshift (unglue a f g)).
  assert (Ht : has_ty (cshift (cor a c) :: cshift_ctx phi) (dshift_ctx Gamma)
    (tsplit (cshift a) P (cshift c) U) (ty_dshift B)).
  { rewrite cshift_cor; apply T_split; [apply E_hyp; now left | eapply wf_ty_incl; [exact HB' | inc] |
      eapply has_ty_incl; [exact (has_ty_papp_shift _ _ _ _ _ _ Hs) | inc] |
      eapply has_ty_incl; [exact (has_ty_dshift _ _ _ _ Hu) | inc] |].
    assert (Hca : entails (c :: a :: phi) a) by (apply E_hyp; simpl; tauto).
    assert (HG' : wf_ty (c :: a :: phi) Gamma (TGlue a T f B)) by (eapply wf_ty_incl; [exact HG | inc]).
    assert (Hg' : has_ty (c :: a :: phi) Gamma g (TGlue a T f B)) by (eapply has_ty_incl; [exact Hg | inc]).
    assert (Hb' : has_ty (c :: a :: phi) Gamma b B) by (eapply has_ty_incl; [exact Hb | inc]).
    assert (Ev' : tm_eq (c :: a :: phi) Gamma (unglue a f g) b B) by (eapply tm_eq_incl; [exact Ev | inc]).
    pose proof (fiber_snd_eq _ _ _ _ _ _ _ _ _ HG' Hca Hg' Hb' Ev' Eh) as Es.
    destruct (glue_to_fiber_parts _ _ _ _ _ _ _ _ HG' Hca Hg' Hb' Ev') as (_ & _ & _ & Hp).
    assert (Hu' : has_ty (c :: a :: phi) Gamma (unglue a f g) B)
      by (eapply has_ty_incl; [exact Hu | inc]).
    eapply tm_eq_incl; [exact (E_trans _ _ _ _ _ _ (tm_eq_papp_shift _ _ _ _ _ _ _ Es)
      (papp_shift_plam _ _ _ _ _ _ Hp Hu')) | inc]. }
  rewrite kan_ok_def.
  split; [exact HB' |]; split; [exact Ht |]; split; [now rewrite ty_dsubst1_shift |].
  rewrite tm_dsubst1_split, ty_dsubst1_shift; unfold P, U;
    rewrite papp_shift_end, tm_dsubst1_shift.
  assert (Hsp : has_ty (cor a c :: phi) Gamma (tsplit a (papp (snd h) d1) c (unglue a f g)) B).
  { apply T_split; [apply E_hyp; now left | eapply wf_ty_incl; [exact HB | inc] |
      eapply has_ty_incl; [exact Hs1 | inc] | eapply has_ty_incl; [exact Hu | inc] |].
    apply (E_trans _ _ _ b); [eapply tm_eq_incl; [exact Es1 | inc] |].
    apply E_sym; eapply tm_eq_incl; [exact Ev | inc]. }
  apply (tm_eq_or _ _ a c); [apply E_hyp; now left | eapply wf_ty_incl; [exact HB | inc] |
    exact Hsp | eapply has_ty_incl; [exact Hb | inc] | |].
  - apply (E_trans _ _ _ (papp (snd h) d1));
      [apply (E_split_l _ _ B); [eapply has_ty_incl; [exact Hsp | inc] | apply E_hyp; now left] |
       eapply tm_eq_incl; [exact Es1 | inc]].
  - apply (E_trans _ _ _ (unglue a f g));
      [apply (E_split_r _ _ B); [eapply has_ty_incl; [exact Hsp | inc] | apply E_hyp; now left] |
       eapply tm_eq_incl; [exact Ev | inc]].
Qed.

(** Where [α] holds, the equivalence takes the first component of [h]
    to the base of [wglue]: its [com] is the tube there, the fiber's
    path at [0], which ends at the image of the first component. *)
Lemma wglue_fun_eq phi Gamma a T f B h b c g :
  wf_ty phi Gamma (TGlue a T f B) ->
  has_ty (a :: phi) Gamma h (hfiber T B (equiv_fun f) b) ->
  has_ty phi Gamma b B ->
  has_ty (c :: phi) Gamma g (TGlue a T f B) ->
  tm_eq (c :: phi) Gamma (unglue a f g) b B ->
  tm_eq (c :: a :: phi) Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) b) ->
  tm_eq (a :: phi) Gamma (app (equiv_fun f) (fst h))
    (hcom B d1 d0 (cor a c)
       (tsplit (cshift a) (papp (tm_dshift (snd h)) (dvar 0))
          (cshift c) (tm_dshift (unglue a f g)))
       b) B.
Proof.
  intros HG Hh Hb Hg Ev Eh.
  pose proof (has_ty_fiber_snd _ _ _ _ _ _ _ Hh) as Hs.
  pose proof (E_papp0 _ _ _ _ _ _ Hs) as Es0; rewrite ty_dsubst1_shift in Es0.
  pose proof (kan_ok_wglue _ _ _ _ _ _ _ _ _ _ HG Hh Hb Hg Ev Eh) as Hk.
  pose proof Hk as Hk'; rewrite kan_ok_def in Hk'.
  set (P := papp (tm_dshift (snd h)) (dvar 0)) in Hk, Hk'.
  set (U := tm_dshift (unglue a f g)) in Hk, Hk'.
  pose proof (proj1 (proj2 Hk')) as Ht; rewrite <- cshift_ctx_cons in Ht.
  pose proof (has_ty_dsubst1 (cor a c :: phi) _ _ _ d0 Ht) as Ht0.
  rewrite tm_dsubst1_split, ty_dsubst1_shift in Ht0; unfold P, U in Ht0;
    rewrite papp_shift_end, tm_dsubst1_shift in Ht0.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ Hk) as Hcom.
  assert (Hac : entails (a :: phi) (cor a c)) by (apply E_or_l, E_hyp; now left).
  assert (Hcom' := has_ty_cof_weaken _ a _ _ _ Hcom).
  pose proof (E_com_tube _ _ _ _ _ _ _ _ Hcom' Hac) as E.
  rewrite tm_dsubst1_split, ty_dsubst1_shift in E; unfold P, U in E;
    rewrite papp_shift_end, tm_dsubst1_shift in E.
  assert (Ht0' := has_ty_cof_le _ _ _ _ Ht0 (a :: phi)
    (cof_le_cons_r _ _ _ (cof_le_tl _ _) Hac)).
  rewrite hcom_def; apply E_sym, (E_trans _ _ _ _ _ _ E).
  apply (E_trans _ _ _ (papp (snd h) d0)); [| exact Es0].
  apply (E_split_l _ _ B); [exact Ht0' | apply E_hyp; now left].
Qed.

(** [wglue (α ↦ h) (b) (β ↦ g)] is in the Glue type when [h] is in the
    fiber over [b] where [α] holds, [g] is in the Glue type with
    [unglue g] equal to [b] where [β] holds, and [h] is [g]'s fiber
    where both hold. *)
Lemma has_ty_wglue phi Gamma a T f B h b c g :
  wf_ty phi Gamma (TGlue a T f B) ->
  has_ty (a :: phi) Gamma h (hfiber T B (equiv_fun f) b) ->
  has_ty phi Gamma b B ->
  has_ty (c :: phi) Gamma g (TGlue a T f B) ->
  tm_eq (c :: phi) Gamma (unglue a f g) b B ->
  tm_eq (c :: a :: phi) Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) b) ->
  has_ty phi Gamma (wglue a f B h b c g) (TGlue a T f B).
Proof.
  intros HG Hh Hb Hg Ev Eh.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ (kan_ok_wglue _ _ _ _ _ _ _ _ _ _ HG Hh Hb Hg Ev Eh))
    as Hcom.
  rewrite wglue_def; apply T_glue;
    [exact HG | rewrite hcom_def; now rewrite ty_dsubst1_shift in Hcom | |].
  - rewrite hfiber_def in Hh; exact (T_fst _ _ _ _ _ Hh).
  - exact (wglue_fun_eq _ _ _ _ _ _ _ _ _ _ HG Hh Hb Hg Ev Eh).
Qed.

End WeakGlueTyping.
