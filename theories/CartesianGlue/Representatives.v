(** Representatives of the readings of C2: the erasure of readback's
    placeholders, and the normal and neutral forms whose erasure a
    reading may be, with the laws of their systems. Readback writes a
    Glue type as [TGlue a TBool abort B] and a neutral [unglue]'s
    equivalence as [abort] (Evaluation.v); [erase_ty] and [erase_tm]
    write a type or term so, and a representative of a reading is a
    typed term whose erasure is the reading. A representative's [if]
    motives have no Glue type in their type structure, where erasure
    would lose a part, and each system it carries, a [glue]'s part or a
    stuck composition's tube, has at each face of its cofibration a
    representative fixed by the face's unifier, as readback reads it
    there. Part (d6b2) of C2's Dec (docs/plans/c2-dec.md), where the
    gluing of (d6c) was to relate a term to a representative of its
    reading, and (d6b3) proves two representatives of one reading equal
    (Uniqueness.v); the last two lemmas here give, for one face, each
    entry typed at the face's instance, and two systems equal when
    their entries are equal there. Since part (d6b4) the gluing relates
    a term to a normal form (NfOf.v) instead, and of this file only the
    laws of systems ([sys_ok], [sys_ok_glue], [sys_ok_tube],
    [eqc_disj], [face_mgu_inst]) are on its route (SysFaces.v,
    NfOfUnique.v, GluingReflection.v); the rest is kept, audited
    (decisions.md, 2026-10-23, "normal forms as a relation").

    Source: Written here, after C1c's systems of normal forms
    (CartesianPiSigma's NormalForms.v and Domain.v's [rstuck]) and
    CartesianInterval's Unifiers.v. No source erases parts: Sterling
    and Angiuli, Normalization for Cubical Type Theory, LICS 2021,
    arXiv 2101.11479v2, write them as partial normal forms (Fig. 7,
    p. 9), which C2's syntax of types, without systems, cannot.

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.SyntaxLaws, CartesianGlue.TypingInversion,
    CartesianGlue.CofStability, CartesianGlue.Restriction,
    CartesianGlue.CtxConv, CartesianGlue.DimConv,
    CartesianGlue.Presupposition, CartesianInterval.Faces,
    CartesianInterval.Unifiers, CartesianInterval.Instances,
    CartesianInterval.Decision, CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces Unifiers Decision Stability.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianGlue Require Import SyntaxLaws TypingInversion CofStability Restriction
  CtxConv DimConv Presupposition.
Import ListNotations.

(** * Erasure *)

(** A Glue type's partial type and equivalence, and an [unglue]'s
    equivalence, replaced by readback's placeholders. *)
Fixpoint erase_ty (A : ty) : ty :=
  match A with
  | TBool => TBool
  | TPi A B => TPi (erase_ty A) (erase_ty B)
  | TSigma A B => TSigma (erase_ty A) (erase_ty B)
  | TPath A a0 a1 => TPath (erase_ty A) (erase_tm a0) (erase_tm a1)
  | TGlue a _ _ B => TGlue a TBool abort (erase_ty B)
  end
with erase_tm (t : tm) : tm :=
  match t with
  | var n => var n
  | ttrue => ttrue
  | tfalse => tfalse
  | tif C u v1 v2 => tif (erase_ty C) (erase_tm u) (erase_tm v1) (erase_tm v2)
  | lam t => lam (erase_tm t)
  | app t u => app (erase_tm t) (erase_tm u)
  | pair t u => pair (erase_tm t) (erase_tm u)
  | fst t => fst (erase_tm t)
  | snd t => snd (erase_tm t)
  | plam t => plam (erase_tm t)
  | papp t r => papp (erase_tm t) r
  | com A r r' a t b => com (erase_ty A) r r' a (erase_tm t) (erase_tm b)
  | abort => abort
  | tsplit a t b u => tsplit a (erase_tm t) b (erase_tm u)
  | glue a t u => glue a (erase_tm t) (erase_tm u)
  | unglue a _ g => unglue a abort (erase_tm g)
  end.

Lemma erase_dsubst_all :
  (forall A sigma, erase_ty (ty_dsubst sigma A) = ty_dsubst sigma (erase_ty A)) /\
  (forall t sigma, erase_tm (tm_dsubst sigma t) = tm_dsubst sigma (erase_tm t)).
Proof. apply ty_tm_mut; intros; cbn; f_equal; auto. Qed.

Definition erase_ty_dsubst A sigma := proj1 erase_dsubst_all A sigma.
Definition erase_tm_dsubst t sigma := proj2 erase_dsubst_all t sigma.

Lemma erase_ren_all :
  (forall A xi, erase_ty (ty_ren xi A) = ty_ren xi (erase_ty A)) /\
  (forall t xi, erase_tm (tm_ren xi t) = tm_ren xi (erase_tm t)).
Proof. apply ty_tm_mut; intros; cbn; f_equal; auto. Qed.

Definition erase_ty_ren A xi := proj1 erase_ren_all A xi.
Definition erase_tm_ren t xi := proj2 erase_ren_all t xi.

(** * Representatives *)

(** [rep_sys k u es s]: [s] is a system over the equations [es], with
    cofibrations written by [k], whose entry at each equation [e] is a
    representative fixed by [u e]. A [glue]'s part is one with [k] the
    identity and [u] the face's unifier; a stuck composition's tube,
    under the binder of the direction, one with [k] the weakening and
    [u] the unifier under that binder, as Domain.v's [rstuck] reads
    it. *)
Inductive rep_ne : tm -> Prop :=
| rep_var n : rep_ne (var n)
| rep_app e v : rep_ne e -> rep_nf v -> rep_ne (app e v)
| rep_fst e : rep_ne e -> rep_ne (fst e)
| rep_snd e : rep_ne e -> rep_ne (snd e)
| rep_papp e i : rep_ne e -> rep_ne (papp e (dvar i))
| rep_if C e v1 v2 : rep_ty C -> rep_ne e -> rep_nf v1 -> rep_nf v2 -> rep_ne (tif C e v1 v2)
| rep_com r r' es T b :
    rep_sys cshift (fun e => dup (face_mgu e)) es T -> rep_nf b ->
    rep_ne (com TBool r r' (disj es) T b)
| rep_unglue a f e : ~ entails [] a -> rep_ne e -> rep_ne (unglue a f e)

with rep_nf : tm -> Prop :=
| rep_ne_nf e : rep_ne e -> rep_nf e
| rep_true : rep_nf ttrue
| rep_false : rep_nf tfalse
| rep_lam t : rep_nf t -> rep_nf (lam t)
| rep_pair t u : rep_nf t -> rep_nf u -> rep_nf (pair t u)
| rep_plam t : rep_nf t -> rep_nf (plam t)
| rep_glue es t b :
    ~ entails [] (disj es) -> rep_sys (fun c => c) face_mgu es t -> rep_nf b ->
    rep_nf (glue (disj es) t b)

(** Types with no Glue type in their type structure: the motives of
    [if]. *)
with rep_ty : ty -> Prop :=
| rep_bool : rep_ty TBool
| rep_pi A B : rep_ty A -> rep_ty B -> rep_ty (TPi A B)
| rep_sigma A B : rep_ty A -> rep_ty B -> rep_ty (TSigma A B)
| rep_path A a0 a1 : rep_ty A -> rep_nf a0 -> rep_nf a1 -> rep_ty (TPath A a0 a1)

with rep_sys : (cof -> cof) -> (eqn -> nat -> dim) -> list eqn -> tm -> Prop :=
| rep_sys_nil k u : rep_sys k u [] abort
| rep_sys_cons k u e es n s :
    proper e = true -> tm_dsubst (u e) n = n -> rep_nf n -> rep_sys k u es s ->
    rep_sys k u (e :: es) (tsplit (k (eqc e)) n (k (disj es)) s).

Scheme rep_ne_mut := Induction for rep_ne Sort Prop
  with rep_nf_mut := Induction for rep_nf Sort Prop
  with rep_ty_mut := Induction for rep_ty Sort Prop
  with rep_sys_mut := Induction for rep_sys Sort Prop.
Combined Scheme rep_mut from rep_ne_mut, rep_nf_mut, rep_ty_mut, rep_sys_mut.

(** * The unifiers of systems *)

(** What a system's entries need of [k] and [u]: at a proper equation,
    [u e] is a unifier entailed by [e] written by [k], at which that
    cofibration holds; and [e] written by [k] entails the disjunction
    of a list it is in, written by [k]. *)
Definition sys_ok (k : cof -> cof) (u : eqn -> nat -> dim) : Prop :=
  (forall e, proper e = true ->
     Unify.entails_unifier [k (eqc e)] (u e) /\ Instances.sat (u e) [k (eqc e)]) /\
  (forall e es, In e es -> entails [k (eqc e)] (k (disj es))).

Lemma eqc_disj e es : In e es -> entails [eqc e] (disj es).
Proof.
  intros He; apply entails_complete; intros sigma Hs.
  apply sat_disj; exists e; split; [exact He | exact (Hs _ (or_introl eq_refl))].
Qed.

Lemma face_mgu_inst e : proper e = true -> Instances.sat (face_mgu e) [eqc e].
Proof.
  intros He c [<- | []]; apply entails_complete; intros sigma _.
  apply sat_csubst; pose proof (face_mgu_sat e He) as Hs; unfold eqc in *; cbn in *.
  now rewrite <- !dsubst_comp, Hs.
Qed.

Lemma sys_ok_glue : sys_ok (fun c => c) face_mgu.
Proof.
  split; [| exact eqc_disj]; intros e He; split; [| exact (face_mgu_inst e He)].
  intros k; apply entails_complete; intros sigma Hs.
  exact (eq_sym (face_mgu_factor e _ He (Hs _ (or_introl eq_refl)) k)).
Qed.

Lemma sys_ok_tube : sys_ok cshift (fun e => dup (face_mgu e)).
Proof.
  split.
  - intros e He; split.
    + intros k; apply entails_complete; intros sigma Hs.
      specialize (Hs _ (or_introl eq_refl)); apply sat_csubst in Hs.
      destruct k as [|k]; cbn; [reflexivity |].
      rewrite dsubst_comp; exact (eq_sym (face_mgu_factor e _ He Hs k)).
    + exact (Instances.sat_up _ _ (face_mgu_inst e He)).
  - intros e es He; exact (entails_shift _ _ (eqc_disj e es He)).
Qed.

(** * Systems at one face *)

Section Face.

Variables (phi : list cof) (Gamma : list ty) (c c' : cof) (sigma : nat -> dim) (T : ty).
Hypotheses (Hc : cof_le [c] phi).

(** An entry is typed at the face's instance. *)
Lemma split_entry_ty n s :
  Instances.sat sigma [c] -> tm_dsubst sigma n = n ->
  has_ty phi Gamma (tsplit c n c' s) T -> has_ty [] (dctx sigma Gamma) n (ty_dsubst sigma T).
Proof.
  intros Hs Hn H; destruct (split_inv _ _ _ _ _ _ _ H) as (_ & Ht & _).
  pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht [c]
    (cof_le_cons_r _ _ _ Hc (entails_head _ _))) as Ht'.
  rewrite <- Hn; exact (has_ty_inst _ _ _ _ _ Ht' Hs).
Qed.

(** Two systems are equal when their entries are equal at the face's
    instance and their rests are equal. *)
Lemma split_eq n1 n2 s1 s2 :
  Unify.entails_unifier [c] sigma -> tm_dsubst sigma n1 = n1 -> tm_dsubst sigma n2 = n2 ->
  has_ty phi Gamma (tsplit c n1 c' s1) T ->
  tm_eq [] (dctx sigma Gamma) n1 n2 (ty_dsubst sigma T) ->
  tm_eq (c' :: phi) Gamma s1 s2 T ->
  tm_eq phi Gamma (tsplit c n1 c' s1) (tsplit c n2 c' s2) T.
Proof.
  intros Hu Hn1 Hn2 H Hn Hs.
  pose proof (proj1 (proj2 judg_cof_le) _ _ _ (has_ty_wf_ty _ _ _ _ H) [c] Hc) as HT.
  pose proof (wf_ty_wf_ctx _ _ _ HT) as HG.
  apply E_split; [exact H | apply entails_head .. | | exact Hs].
  apply (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _
    (E_conv _ _ _ _ _ _ (tm_eq_unifier _ _ _ _ _ _ Hu HG Hn)
      (TE_sym _ _ _ _ (ty_eq_dsubst_conv _ _ _ _ HT Hu)))).
  apply cof_le_incl; intros x [<- | []]; now left.
Qed.

End Face.

(** * Examples *)

(** The reading of a variable of a Glue type along [x = 0] (Evaluation.v's
    [norm_eta_glue], whose cofibration Domain.v's [ccanon] writes by
    its faces) erases its representative, with the equivalence [f] of
    the type in its [unglue]. *)
Example erase_eta_glue f :
  erase_tm (glue (disj (faces (ceq (dvar 0) d0))) (tsplit (ceq (dvar 0) d0) (var 0) cbot abort)
              (unglue (disj (faces (ceq (dvar 0) d0))) f (var 0)))
  = glue (disj (faces (ceq (dvar 0) d0))) (tsplit (ceq (dvar 0) d0) (var 0) cbot abort)
      (unglue (disj (faces (ceq (dvar 0) d0))) abort (var 0)).
Proof. reflexivity. Qed.

Example rep_eta_glue f :
  rep_nf (glue (disj (faces (ceq (dvar 0) d0))) (tsplit (ceq (dvar 0) d0) (var 0) cbot abort)
            (unglue (disj (faces (ceq (dvar 0) d0))) f (var 0))).
Proof.
  assert (Hn : ~ entails [] (disj (faces (ceq (dvar 0) d0)))).
  { intros H; pose proof (entails_sound _ _ H (fun _ => d1)) as Hs; cbn in Hs.
    destruct (Hs (fun c F => match F with end)) as [E | E]; discriminate. }
  change (faces (ceq (dvar 0) d0)) with [(dvar 0, d0)] in *.
  apply rep_glue; [exact Hn | | apply rep_ne_nf, rep_unglue; [exact Hn | constructor]].
  apply (rep_sys_cons (fun c => c) face_mgu (dvar 0, d0) []);
    [reflexivity | reflexivity | | constructor].
  apply rep_ne_nf; constructor.
Qed.
