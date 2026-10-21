(** Normalization for C1b under cofibration hypotheses: every term
    judged under hypotheses is judgmentally equal under them to a
    normal tree, nested systems that split over each disjunction of the
    hypotheses' normal forms in turn, with a normal form at each leaf,
    or [abort] where the face of the leaf is inconsistent; and every
    type, which has no systems, has a normal form on each face of the
    hypotheses. Each leaf is normalized at the most general unifier of
    its face, which satisfies the hypotheses, and brought back under
    the face by CtxConv.v.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Remark 4.18 (p. 23), where a judgment
    under a cofibration follows from the judgment at each irreducible
    face below it, obtained at the face's substitution and substituted
    back; Restriction.v reads equality of closed terms the same way.
    The faces are the choices of CartesianInterval's Decision.v, and
    the systems are those of NormalSystems.v, nested.

    System: CartesianPaths. Layer: semantic metatheory.
    Dependencies: CartesianPaths.Normalization, CartesianPaths.CtxConv,
    CartesianPaths.Restriction, CartesianInterval.Unify,
    CartesianInterval.Decision, CartesianInterval.NormalEquiv,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability Unify Decision NormalEquiv.
From Loquat.CartesianPaths Require Export Normalization CtxConv Restriction.
Import ListNotations.

(** * Normal trees *)

(** [nf_tree s psi Ds T]: under [psi], [T] splits over each
    disjunction of [Ds] in turn, its leaves normal forms of shape [s],
    or [abort] where the hypotheses gathered are inconsistent. *)
Inductive nf_tree (s : shape) : list cof -> list (list eqn) -> tm -> Prop :=
| nft_leaf psi v : nf_tm s v -> nf_tree s psi [] v
| nft_absurd psi Ds : entails psi cbot -> nf_tree s psi Ds abort
| nft_node psi D Ds T : nf_branches s psi D Ds T -> nf_tree s psi (D :: Ds) T

(** [nf_branches s psi es Ds T]: a system over the equations [es],
    each branch a normal tree over [Ds]. *)
with nf_branches (s : shape) : list cof -> list eqn -> list (list eqn) -> tm -> Prop :=
| nfb_nil psi Ds : nf_branches s psi [] Ds abort
| nfb_cons psi e es Ds n T :
    nf_tree s (eqc e :: psi) Ds n -> nf_branches s (disj es :: psi) es Ds T ->
    nf_branches s psi (e :: es) Ds (tsplit (eqc e) n (disj es) T).

(** * Faces *)

Lemma cof_le_app phi C : cof_le (map eqc C ++ phi) phi.
Proof. apply cof_le_incl; intros c Hc; apply in_app_iff; now right. Qed.

Theorem ty_eq_unifier psi theta Gamma A B :
  entails_unifier psi theta -> wf_ctx psi Gamma ->
  ty_eq [] (dctx theta Gamma) A B -> ty_eq psi Gamma A B.
Proof.
  intros Hth HG H.
  pose proof (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ H psi (cof_le_nil psi)) as Hp.
  pose proof (proj1 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ Hp _ _
                (subst_ok_unifier _ _ _ Hth HG) HG) as H'.
  now rewrite !ty_subst_id in H'.
Qed.

(** On a face of the hypotheses, the unifier that C1a's [solve]
    computes makes the hypotheses hold and is most general, and where
    it computes none the face is inconsistent. *)
Lemma face_solve phi C :
  In C (choices (map nf phi)) ->
  match solve dvar C with
  | Some theta => Fundamental.sat theta phi /\ entails_unifier (map eqc C ++ phi) theta
  | None => entails (map eqc C ++ phi) cbot
  end.
Proof.
  intros HC; set (psi := map eqc C ++ phi).
  assert (HtC : forall e, In e C -> entails psi (eqc e))
    by (intros e He; apply E_hyp, in_app_iff; left; now apply in_map).
  pose proof (solve_entails psi C dvar HtC ltac:(intros k; apply Entailment.E_refl))
    as Hs.
  destruct (solve dvar C) as [theta |] eqn:Hsolve; [| exact Hs].
  destruct (solve_unifies C dvar theta ltac:(intros k; reflexivity) Hsolve)
    as (_ & Hun & _).
  split; [exact (unifier_holds phi C theta HC Hun) | exact Hs].
Qed.

(** On a face of the hypotheses, a most general unifier that makes the
    hypotheses hold, or inconsistency. *)
Lemma face_unifier phi C :
  In C (choices (map nf phi)) ->
  entails (map eqc C ++ phi) cbot \/
  exists theta, Fundamental.sat theta phi /\ entails_unifier (map eqc C ++ phi) theta.
Proof.
  intros HC; pose proof (face_solve phi C HC) as H.
  destruct (solve dvar C) as [theta |]; [right; now exists theta | now left].
Qed.

(** A term has a normal form on each face of its hypotheses. *)
Theorem face_nf phi Gamma t A C :
  wf_ty phi Gamma A -> has_ty phi Gamma t A -> In C (choices (map nf phi)) ->
  entails (map eqc C ++ phi) cbot \/
  exists v, nf_tm (shape_of A) v /\ tm_eq (map eqc C ++ phi) Gamma t v A.
Proof.
  intros HA Ht HC; set (psi := map eqc C ++ phi).
  destruct (face_unifier phi C HC) as [Hbot | (theta & Hsat & Hth)]; [now left | right].
  destruct (normalization_inst phi Gamma t A theta Ht Hsat) as (v & Hv & Htv).
  exists v; split; [exact Hv |].
  pose proof (proj1 (proj2 judg_cof_le) _ _ _ HA psi (cof_le_app phi C)) as HA'.
  pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht psi (cof_le_app phi C)) as Ht'.
  apply (E_trans _ _ _ (tm_dsubst theta t)); [now apply tm_eq_dsubst_conv |].
  apply E_conv with (ty_dsubst theta A); [| apply TE_sym; now apply ty_eq_dsubst_conv].
  apply (tm_eq_unifier psi theta); [exact Hth | exact (has_ty_wf_ctx _ _ _ _ Ht') | exact Htv].
Qed.

(** A type has a normal form on each face of its hypotheses. *)
Theorem face_nf_ty phi Gamma A C :
  wf_ty phi Gamma A -> In C (choices (map nf phi)) ->
  entails (map eqc C ++ phi) cbot \/
  exists N, nfty N /\ ty_eq (map eqc C ++ phi) Gamma A N.
Proof.
  intros HA HC; set (psi := map eqc C ++ phi).
  destruct (face_unifier phi C HC) as [Hbot | (theta & Hsat & Hth)]; [now left | right].
  destruct (normalization_ty _ _ (wf_ty_inst phi Gamma A theta HA Hsat)) as (N & HN & HAN).
  exists N; split; [exact HN |].
  pose proof (proj1 (proj2 judg_cof_le) _ _ _ HA psi (cof_le_app phi C)) as HA'.
  apply (TE_trans _ _ _ (ty_dsubst theta A)); [now apply ty_eq_dsubst_conv |].
  apply (ty_eq_unifier psi theta); [exact Hth | exact (proj1 (proj2 judg_wf_ctx) _ _ _ HA') | exact HAN].
Qed.

(** * Building a normal tree *)

Section Build.
  Variables (Gamma : list ty) (A : ty) (t : tm) (s : shape).

  Lemma has_ty_le phi psi : has_ty phi Gamma t A -> cof_le psi phi -> has_ty psi Gamma t A.
  Proof. intros H; exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ H psi). Qed.

  Lemma wf_ty_le phi psi : wf_ty phi Gamma A -> cof_le psi phi -> wf_ty psi Gamma A.
  Proof. intros H; exact (proj1 (proj2 judg_cof_le) _ _ _ H psi). Qed.

  (** A system over [es], from a normal tree for each branch. *)
  Lemma branches_build Ds :
    forall es psi, entails psi (disj es) -> wf_ty psi Gamma A -> has_ty psi Gamma t A ->
    (forall e psi', In e es -> cof_le psi' psi ->
       exists n, nf_tree s (eqc e :: psi') Ds n /\ tm_eq (eqc e :: psi') Gamma t n A) ->
    exists T, nf_branches s psi es Ds T /\ tm_eq psi Gamma t T A.
  Proof.
    induction es as [| e es IH]; intros psi Hdisj HA Ht Hbr; simpl in Hdisj.
    - exists abort; split; [constructor | now apply E_absurd].
    - assert (Hle : forall x, cof_le (x :: psi) psi)
        by (intros x; apply cof_le_incl, incl_tl, incl_refl).
      destruct (IH (disj es :: psi) ltac:(apply E_hyp; now left)
                  (wf_ty_le _ _ HA (Hle _)) (has_ty_le _ _ Ht (Hle _)))
        as (T & HT & HtT).
      { intros e' psi' He' Hle'; apply Hbr; [now right |].
        intros c Hc; apply (entails_le _ _ _ (Hle _ c Hc) Hle'). }
      destruct (Hbr e psi (or_introl eq_refl) (cof_le_refl psi)) as (n & Hn & Htn).
      exists (tsplit (eqc e) n (disj es) T); split; [now constructor |].
      apply (E_trans _ _ _ (tsplit (eqc e) t (disj es) t)); [now apply E_split_eta |].
      apply E_split; try (apply E_hyp; now left); [| exact Htn | exact HtT].
      apply T_split; [exact Hdisj | exact HA | apply (has_ty_le _ _ Ht (Hle _)) |
        apply (has_ty_le _ _ Ht (Hle _)) |].
      apply E_refl, (has_ty_le _ _ Ht).
      apply cof_le_incl, incl_tl, incl_tl, incl_refl.
  Qed.

  (** A normal tree over [Ds], from a normal form, or inconsistency,
      on each face. *)
  Theorem tree_build Ds :
    forall phi, wf_ty phi Gamma A -> has_ty phi Gamma t A ->
    (forall D, In D Ds -> entails phi (disj D)) ->
    (forall C, In C (choices Ds) ->
       entails (map eqc C ++ phi) cbot \/
       exists v, nf_tm s v /\ tm_eq (map eqc C ++ phi) Gamma t v A) ->
    exists T, nf_tree s phi Ds T /\ tm_eq phi Gamma t T A.
  Proof.
    induction Ds as [| D Ds IH]; intros phi HA Ht HD Hface.
    - destruct (Hface [] (or_introl eq_refl)) as [Hbot | (v & Hv & Htv)].
      + exists abort; split; [now constructor | now apply E_absurd].
      + exists v; split; [now constructor | exact Htv].
    - destruct (branches_build Ds D phi (HD D (or_introl eq_refl)) HA Ht)
        as (T & HT & HtT); [| exists T; split; [now constructor | exact HtT]].
      intros e psi He Hle.
      assert (Hle' : cof_le (eqc e :: psi) phi).
      { intros c Hc; apply (entails_le _ _ _ (Hle c Hc)).
        apply cof_le_incl, incl_tl, incl_refl. }
      apply IH; [apply (wf_ty_le _ _ HA Hle') | apply (has_ty_le _ _ Ht Hle') | |].
      + intros D' HD'; apply (entails_le _ _ _ (HD D' (or_intror HD')) Hle').
      + intros C HC.
        assert (HleC : cof_le (map eqc C ++ eqc e :: psi) (map eqc (e :: C) ++ phi)).
        { intros c Hc; simpl in Hc; destruct Hc as [<- | Hc].
          - apply E_hyp, in_app_iff; right; now left.
          - apply in_app_iff in Hc as [Hc | Hc].
            + apply E_hyp, in_app_iff; now left.
            + apply (entails_le _ _ _ (Hle' c Hc)).
              apply cof_le_incl; intros c' Hc'; apply in_app_iff; now right. }
        destruct (Hface (e :: C) (choices_cons _ _ _ _ He HC)) as [Hbot | (v & Hv & Htv)].
        * left; exact (entails_le _ _ _ Hbot HleC).
        * right; exists v; split; [exact Hv | exact (tm_eq_cof_le _ _ _ _ _ _ Htv HleC)].
  Qed.
End Build.

(** * Normalization under hypotheses *)

(** Every term judged under cofibration hypotheses equals under them a
    normal tree over the normal forms of the hypotheses. *)
Theorem normalization_hyp phi Gamma t A :
  wf_ty phi Gamma A -> has_ty phi Gamma t A ->
  exists T, nf_tree (shape_of A) phi (map nf phi) T /\ tm_eq phi Gamma t T A.
Proof.
  intros HA Ht; apply tree_build; [exact HA | exact Ht | |].
  - intros D HD; apply in_map_iff in HD as (c & <- & Hc).
    apply (proj1 (nf_equiv c phi)), E_hyp, Hc.
  - intros C HC; exact (face_nf phi Gamma t A C HA Ht HC).
Qed.

(** * Examples *)

(** The system [true] where [x = 0] and [false] where [x = 1], under
    [x = 0 ∨ x = 1], has a normal tree: [x] is index 0. *)
Example normalization_hyp_split :
  let phi := [cor (ceq (dvar 0) d0) (ceq (dvar 0) d1)] in
  exists T, nf_tree SBool phi (map nf phi) T /\
    tm_eq phi [] (tsplit (ceq (dvar 0) d0) ttrue (ceq (dvar 0) d1) tfalse) T TBool.
Proof.
  intros phi; apply (normalization_hyp phi [] _ TBool); [apply W_bool, C_nil |].
  apply T_split; [apply E_hyp; now left | apply W_bool, C_nil |
    apply T_true, C_nil | apply T_false, C_nil |].
  apply (E_trans _ _ _ abort); [| apply E_sym]; apply E_absurd;
    solve [apply decide_sound; reflexivity | apply T_true, C_nil | apply T_false, C_nil].
Qed.
