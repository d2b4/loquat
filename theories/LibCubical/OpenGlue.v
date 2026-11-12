(** Laws of the computability predicates for open terms at Glue types,
    generic over the terms, the judgments and the computability of the
    cubical rows with Glue types: a Glue type whose cofibration holds
    has the computable elements of its [T]; an annotation of [unglue]
    survives a substitution of dimensions and moves along an equality
    of Glue types; [unglue] at an annotation is typed and congruent;
    and the function of a computable equivalence sends computable
    elements to computable ones. As in [OpenInstances.v], each lemma
    takes C1a's cofibrations and their entailment, the row's syntax,
    judgments and computability, and the rules and lemmas its proof
    uses as arguments, every one of them in the order of the section
    below, so that a row takes a lemma as [gen x] with a notation [gen]
    that supplies them. The row's annotations of [unglue] ([glue_ann])
    and equalities of Glue types ([glue_eq]) appear unfolded.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's and C3's [OpenGlue.v] (CartesianGlue,
    CartesianCircle), written for Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §3, Case Gl-C (p. 8) and rule Gl-E
    (p. 7), from which they differ: an annotation of [unglue] is
    judgmentally equal to the type's, with a cofibration entailing and
    entailed by the type's, where Case Gl-C's is an equivalence forced
    equal to the type's at the same cofibration; and an equality of
    Glue types compares cofibrations up to mutual entailment and
    partial types where the cofibration holds, where Gl-E has one
    cofibration and asks the Glue types forced equal there.

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section OpenGlue.

(** C1a's dimension terms, cofibrations, their substitution, entailment
    and order. *)
Variables (dim cof : Type) (csubst : (nat -> dim) -> cof -> cof)
  (entails : list cof -> cof -> Prop) (cof_le : list cof -> list cof -> Prop).

(** The row's syntax, operations, judgments and computability. *)
Variables (ty tm : Type) (TPi : ty -> ty -> ty) (TGlue : cof -> ty -> tm -> ty -> ty)
  (equiv : ty -> ty -> ty) (app : tm -> tm -> tm) (equiv_fun : tm -> tm)
  (unglue : cof -> tm -> tm -> tm)
  (ty_dsubst : (nat -> dim) -> ty -> ty) (tm_dsubst : (nat -> dim) -> tm -> tm)
  (ty_ren : (nat -> nat) -> ty -> ty) (tm_ren : (nat -> nat) -> tm -> tm)
  (up_ren : (nat -> nat) -> nat -> nat) (S : nat -> nat) (ty_subst1 : tm -> ty -> ty)
  (ren_ok : (nat -> nat) -> list ty -> list ty -> Prop)
  (wf_ctx : list cof -> list ty -> Prop)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (ty_eq : list cof -> list ty -> ty -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop)
  (ocomp : list ty -> ty -> tm -> Prop).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** C1a's laws of cofibrations, and the row's laws of substitutions. *)
Hypotheses
  (entails_subst : forall phi a, entails phi a ->
    forall sigma, entails (map (csubst sigma) phi) (csubst sigma a))
  (entails_le : forall phi psi a, entails phi a -> cof_le psi phi -> entails psi a)
  (cof_le_refl : forall phi, cof_le phi phi)
  (cof_le_swap : forall phi a a', entails (a' :: phi) a -> cof_le (a' :: phi) (a :: phi))
  (ty_dsubst_equiv : forall sigma T B,
    ty_dsubst sigma (equiv T B) = equiv (ty_dsubst sigma T) (ty_dsubst sigma B))
  (ty_ren_equiv : forall xi T B, ty_ren xi (equiv T B) = equiv (ty_ren xi T) (ty_ren xi B))
  (ty_ren_id : forall A, ty_ren (fun n => n) A = A)
  (tm_ren_id : forall u, tm_ren (fun n => n) u = u)
  (ty_ren_up_id : forall B, ty_ren (up_ren (fun n => n)) B = B)
  (ty_subst1_shift : forall v B, ty_subst1 v (ty_ren S B) = B)
  (ren_ok_id : forall Gamma, ren_ok (fun n => n) Gamma Gamma).

(** The row's rules. *)
Hypotheses
  (T_conv : forall phi Gamma t A B,
    has_ty phi Gamma t A -> ty_eq phi Gamma A B -> has_ty phi Gamma t B)
  (T_unglue : forall phi Gamma a T f B g,
    has_ty (a :: phi) Gamma f (equiv T B) -> has_ty phi Gamma g (TGlue a T f B) ->
    has_ty phi Gamma (unglue a f g) B)
  (TE_refl : forall phi Gamma A, wf_ty phi Gamma A -> ty_eq phi Gamma A A)
  (TE_sym : forall phi Gamma A B, ty_eq phi Gamma A B -> ty_eq phi Gamma B A)
  (TE_glue : forall phi Gamma a a' T T' f f' B B',
    wf_ty phi Gamma (TGlue a T f B) ->
    entails (a :: phi) a' -> entails (a' :: phi) a ->
    ty_eq (a :: phi) Gamma T T' -> tm_eq (a :: phi) Gamma f f' (equiv T B) ->
    ty_eq phi Gamma B B' -> ty_eq phi Gamma (TGlue a T f B) (TGlue a' T' f' B'))
  (E_refl : forall phi Gamma t A, has_ty phi Gamma t A -> tm_eq phi Gamma t t A)
  (E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A)
  (E_trans : forall phi Gamma t u v A,
    tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A -> tm_eq phi Gamma t v A)
  (E_conv : forall phi Gamma t u A B,
    tm_eq phi Gamma t u A -> ty_eq phi Gamma A B -> tm_eq phi Gamma t u B)
  (E_unglue : forall phi Gamma a a' T f f' B g g',
    has_ty phi Gamma g (TGlue a T f B) -> entails (a :: phi) a' -> entails (a' :: phi) a ->
    tm_eq (a :: phi) Gamma f f' (equiv T B) -> tm_eq phi Gamma g g' (TGlue a T f B) ->
    tm_eq phi Gamma (unglue a f g) (unglue a' f' g') B)
  (E_unglue_face : forall phi Gamma a T f B g,
    has_ty phi Gamma g (TGlue a T f B) -> entails phi a ->
    tm_eq phi Gamma (unglue a f g) (app (equiv_fun f) g) B).

(** The lemmas of the row's judgments that the proofs use. *)
Hypotheses
  (wf_ctx_cof_weaken : forall phi a Delta, wf_ctx phi Delta -> wf_ctx (a :: phi) Delta)
  (wf_glue_inv : forall phi Gamma a T f B,
    wf_ty phi Gamma (TGlue a T f B) ->
    wf_ty phi Gamma B /\ wf_ty (a :: phi) Gamma T /\ has_ty (a :: phi) Gamma f (equiv T B))
  (has_ty_dsubst_cof : forall phi Gamma t A, has_ty phi Gamma t A -> forall sigma,
    has_ty (map (csubst sigma) phi) (dctx sigma Gamma) (tm_dsubst sigma t) (ty_dsubst sigma A))
  (ty_eq_dsubst_cof : forall phi Gamma A B, ty_eq phi Gamma A B -> forall sigma,
    ty_eq (map (csubst sigma) phi) (dctx sigma Gamma) (ty_dsubst sigma A) (ty_dsubst sigma B))
  (tm_eq_dsubst_cof : forall phi Gamma t u A, tm_eq phi Gamma t u A -> forall sigma,
    tm_eq (map (csubst sigma) phi) (dctx sigma Gamma) (tm_dsubst sigma t) (tm_dsubst sigma u)
      (ty_dsubst sigma A))
  (has_ty_cof_le : forall phi Gamma t A, has_ty phi Gamma t A ->
    forall psi, cof_le psi phi -> has_ty psi Gamma t A)
  (ty_eq_cof_le : forall phi Gamma A B, ty_eq phi Gamma A B ->
    forall psi, cof_le psi phi -> ty_eq psi Gamma A B)
  (tm_eq_cof_le : forall phi Gamma t u A, tm_eq phi Gamma t u A ->
    forall psi, cof_le psi phi -> tm_eq psi Gamma t u A)
  (ty_eq_ren : forall phi Gamma Delta xi A B,
    ren_ok xi Gamma Delta -> wf_ctx phi Delta -> ty_eq phi Gamma A B ->
    ty_eq phi Delta (ty_ren xi A) (ty_ren xi B))
  (tm_eq_ren : forall phi Gamma Delta xi t u A,
    ren_ok xi Gamma Delta -> wf_ctx phi Delta -> tm_eq phi Gamma t u A ->
    tm_eq phi Delta (tm_ren xi t) (tm_ren xi u) (ty_ren xi A)).

(** The row's computability at Glue types and the lemmas of it that the
    proofs use; [ocomp_equiv_fun] is the first component of a
    computable pair. *)
Hypotheses
  (ocomp_glue : forall Gamma a T f B u, ocomp Gamma (TGlue a T f B) u <->
    has_ty [] Gamma u (TGlue a T f B) /\
    (forall rho, entails [] (csubst rho a) ->
       ocomp (dctx rho Gamma) (ty_dsubst rho T) (tm_dsubst rho u)) /\
    (forall rho xi Delta, ren_ok xi (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
       ~ entails [] (csubst rho a) ->
       forall a' f',
       entails [csubst rho a] a' /\ entails [a'] (csubst rho a) /\
       tm_eq [csubst rho a] Delta (tm_ren xi (tm_dsubst rho f)) f'
         (equiv (ty_ren xi (ty_dsubst rho T)) (ty_ren xi (ty_dsubst rho B))) /\
       has_ty [a'] Delta f' (equiv (ty_ren xi (ty_dsubst rho T)) (ty_ren xi (ty_dsubst rho B))) ->
       ocomp Delta (ty_ren xi (ty_dsubst rho B)) (unglue a' f' (tm_ren xi (tm_dsubst rho u)))))
  (ocomp_dsubst : forall sigma Gamma A u,
    ocomp Gamma A u -> ocomp (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma u))
  (ocomp_app : forall Gamma Delta A B u xi a,
    ocomp Gamma (TPi A B) u -> ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
    ocomp Delta (ty_ren xi A) a ->
    ocomp Delta (ty_subst1 a (ty_ren (up_ren xi) B)) (app (tm_ren xi u) a))
  (ocomp_equiv_fun : forall Gamma T B f,
    ocomp Gamma (equiv T B) f -> ocomp Gamma (TPi T (ty_ren S B)) (equiv_fun f)).

(** * Glue types *)

(** Where its cofibration holds, a Glue type has the elements of its
    [T]. *)
Lemma ocomp_glue_holds Gamma a T f B u :
  entails [] a -> has_ty [] Gamma u (TGlue a T f B) -> ocomp Gamma T u ->
  ocomp Gamma (TGlue a T f B) u.
Proof.
  intros Ha Hu HT; apply ocomp_glue; split; [exact Hu | split].
  - intros rho _; exact (ocomp_dsubst rho _ _ _ HT).
  - intros rho xi Delta _ _ Hn; exfalso; exact (Hn (entails_subst _ _ Ha rho)).
Qed.

(** An annotation of [unglue] moved along an equality of Glue types, at
    a stage and a renaming. *)
Lemma glue_ann_move Gamma Delta a T f B a' T' f' B' rho xi a'' f'' :
  entails [a] a' /\ entails [a'] a /\ ty_eq [] Gamma B B' /\ ty_eq [a] Gamma T T' /\
  ty_eq [a] Gamma (equiv T B) (equiv T' B') /\ tm_eq [a] Gamma f f' (equiv T B) ->
  ren_ok xi (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
  entails [csubst rho a'] a'' /\ entails [a''] (csubst rho a') /\
  tm_eq [csubst rho a'] Delta (tm_ren xi (tm_dsubst rho f')) f''
    (equiv (ty_ren xi (ty_dsubst rho T')) (ty_ren xi (ty_dsubst rho B'))) /\
  has_ty [a''] Delta f'' (equiv (ty_ren xi (ty_dsubst rho T')) (ty_ren xi (ty_dsubst rho B'))) ->
  entails [csubst rho a] a'' /\ entails [a''] (csubst rho a) /\
  tm_eq [csubst rho a] Delta (tm_ren xi (tm_dsubst rho f)) f''
    (equiv (ty_ren xi (ty_dsubst rho T)) (ty_ren xi (ty_dsubst rho B))) /\
  has_ty [a''] Delta f'' (equiv (ty_ren xi (ty_dsubst rho T)) (ty_ren xi (ty_dsubst rho B))).
Proof.
  intros (Haa' & Ha'a & _ & _ & EE & Ef) Hxi HD (H1 & H2 & H3 & H4).
  pose proof (entails_subst _ _ Haa' rho) as Haa''; cbn [map] in Haa''.
  pose proof (entails_subst _ _ Ha'a rho) as Ha'a''; cbn [map] in Ha'a''.
  assert (Ha''a : entails [a''] (csubst rho a)) by exact (entails_le _ _ _ Ha'a'' (cof_le_swap [] _ _ H2)).
  assert (EE' : forall c, cof_le [c] [csubst rho a] ->
    ty_eq [c] Delta (equiv (ty_ren xi (ty_dsubst rho T)) (ty_ren xi (ty_dsubst rho B)))
      (equiv (ty_ren xi (ty_dsubst rho T')) (ty_ren xi (ty_dsubst rho B')))).
  { intros c Hc.
    pose proof (ty_eq_dsubst_cof _ _ _ _ EE rho) as E.
    cbn [map] in E; rewrite !ty_dsubst_equiv in E.
    apply (ty_eq_ren _ _ Delta xi _ _ Hxi (wf_ctx_cof_weaken _ _ _ HD)) in E.
    rewrite !ty_ren_equiv in E.
    exact (ty_eq_cof_le _ _ _ _ E _ Hc). }
  split; [exact (entails_le _ _ _ H1 (cof_le_swap [] _ _ Haa'')) | split; [exact Ha''a | split]].
  - pose proof (tm_eq_dsubst_cof _ _ _ _ _ Ef rho) as E1.
    cbn [map] in E1; rewrite ty_dsubst_equiv in E1.
    apply (tm_eq_ren _ _ Delta xi _ _ _ Hxi (wf_ctx_cof_weaken _ _ _ HD)) in E1.
    rewrite ty_ren_equiv in E1.
    apply E_trans with (tm_ren xi (tm_dsubst rho f')); [exact E1 |].
    apply E_conv with (equiv (ty_ren xi (ty_dsubst rho T')) (ty_ren xi (ty_dsubst rho B')));
      [| apply TE_sym, EE', cof_le_refl].
    exact (tm_eq_cof_le _ _ _ _ _ H3 _ (cof_le_swap _ _ _ Haa'')).
  - apply T_conv with (equiv (ty_ren xi (ty_dsubst rho T')) (ty_ren xi (ty_dsubst rho B')));
      [exact H4 | apply TE_sym, EE', (cof_le_swap _ _ _ Ha''a)].
Qed.

(** An annotation after a substitution of dimensions. *)
Lemma glue_ann_dsubst sigma Delta a T f B a' f' :
  entails [a] a' /\ entails [a'] a /\ tm_eq [a] Delta f f' (equiv T B) /\
  has_ty [a'] Delta f' (equiv T B) ->
  entails [csubst sigma a] (csubst sigma a') /\ entails [csubst sigma a'] (csubst sigma a) /\
  tm_eq [csubst sigma a] (dctx sigma Delta) (tm_dsubst sigma f) (tm_dsubst sigma f')
    (equiv (ty_dsubst sigma T) (ty_dsubst sigma B)) /\
  has_ty [csubst sigma a'] (dctx sigma Delta) (tm_dsubst sigma f')
    (equiv (ty_dsubst sigma T) (ty_dsubst sigma B)).
Proof.
  intros (H1 & H2 & H3 & H4).
  pose proof (tm_eq_dsubst_cof _ _ _ _ _ H3 sigma) as H3'.
  pose proof (has_ty_dsubst_cof _ _ _ _ H4 sigma) as H4'.
  cbn [map] in H3', H4'; rewrite ty_dsubst_equiv in H3', H4'.
  split; [exact (entails_subst _ _ H1 sigma) |
    split; [exact (entails_subst _ _ H2 sigma) | split; [exact H3' | exact H4']]].
Qed.

(** [unglue] at an annotation equal to the type's is typed, and
    congruent. *)
Lemma has_ty_unglue_ann Delta a T f B a' f' g :
  wf_ty [] Delta (TGlue a T f B) ->
  entails [a] a' /\ entails [a'] a /\ tm_eq [a] Delta f f' (equiv T B) /\
  has_ty [a'] Delta f' (equiv T B) ->
  has_ty [] Delta g (TGlue a T f B) -> has_ty [] Delta (unglue a' f' g) B.
Proof.
  intros Hw (H1 & H2 & H3 & H4) Hg.
  destruct (wf_glue_inv _ _ _ _ _ _ Hw) as (_ & HwT & _).
  eapply T_unglue; [exact H4 |]; apply T_conv with (TGlue a T f B); [exact Hg |].
  apply TE_glue; [exact Hw | exact H1 | exact H2 | now apply TE_refl | exact H3 |].
  apply TE_refl; exact (proj1 (wf_glue_inv _ _ _ _ _ _ Hw)).
Qed.

Lemma tm_eq_unglue_ann Delta a T f B a' f' g g' :
  entails [a] a' /\ entails [a'] a /\ tm_eq [a] Delta f f' (equiv T B) /\
  has_ty [a'] Delta f' (equiv T B) ->
  has_ty [] Delta g (TGlue a T f B) -> tm_eq [] Delta g g' (TGlue a T f B) ->
  tm_eq [] Delta (unglue a' f' g) (unglue a' f' g') B.
Proof.
  intros (H1 & H2 & H3 & _) Hg Hgg.
  apply E_trans with (unglue a f g).
  - apply E_sym; eapply E_unglue; [exact Hg | exact H1 | exact H2 | exact H3 |].
    now apply E_refl.
  - eapply E_unglue; [exact Hg | exact H1 | exact H2 | exact H3 | exact Hgg].
Qed.

(** Where the cofibration holds, [unglue] at an annotation is the
    function of the type's equivalence. *)
Lemma tm_eq_unglue_face Delta a T f B a' f' g :
  entails [a] a' /\ entails [a'] a /\ tm_eq [a] Delta f f' (equiv T B) /\
  has_ty [a'] Delta f' (equiv T B) ->
  has_ty [] Delta g (TGlue a T f B) -> entails [] a ->
  tm_eq [] Delta (unglue a' f' g) (app (equiv_fun f) g) B.
Proof.
  intros (H1 & H2 & H3 & _) Hg Ha.
  apply E_trans with (unglue a f g); [| exact (E_unglue_face _ _ _ _ _ _ _ Hg Ha)].
  apply E_sym; eapply E_unglue; [exact Hg | exact H1 | exact H2 | exact H3 |].
  now apply E_refl.
Qed.

(** * Equivalences *)

(** The function of a computable equivalence applied to a computable
    element. *)
Lemma ocomp_equiv_app Delta T B F g :
  ocomp Delta (equiv T B) F -> wf_ctx [] Delta -> ocomp Delta T g ->
  ocomp Delta B (app (equiv_fun F) g).
Proof.
  intros HF HD Hg.
  assert (Hg' : ocomp Delta (ty_ren (fun n => n) T) g) by (rewrite ty_ren_id; exact Hg).
  pose proof (ocomp_app _ _ _ _ _ (fun n => n) g (ocomp_equiv_fun _ _ _ _ HF) (ren_ok_id _) HD Hg')
    as H.
  rewrite tm_ren_id, ty_ren_up_id, ty_subst1_shift in H; exact H.
Qed.

End OpenGlue.
