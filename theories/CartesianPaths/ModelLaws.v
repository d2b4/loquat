(** Laws of the two-point model of C1b: evaluation and the predicates of
    types depend only on the values of the valuation and the
    environment, and commute with the substitution of dimension terms,
    the renaming of term variables and the substitution of terms.

    Source: Written here, for the model of [Model.v]; the laws are
    those of the σ-calculus (Abadi, Cardelli, Curien and Lévy, Explicit
    Substitutions, JFP 1991) read in the model.

    System: CartesianPaths. Layer: semantic metatheory.
    Dependencies: CartesianPaths.Model, CartesianPaths.SyntaxLaws,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianPaths Require Export Model SyntaxLaws.
Import ListNotations.

(** * Dimensions and cofibrations *)

Lemma dsubst_dval rho r : dsubst (dval rho) r = bdim (deval rho r).
Proof. now destruct r. Qed.

Lemma bdim_inj z z' : bdim z = bdim z' -> z = z'.
Proof. now destruct z, z'. Qed.

(** An entailed equation of dimensions holds at every valuation. *)
Lemma sat_ceq rho r s : sat (dval rho) (ceq r s) -> deval rho r = deval rho s.
Proof. simpl; rewrite !dsubst_dval; apply bdim_inj. Qed.

Lemma satb_ext sigma tau a :
  (forall n, sigma n = tau n) -> satb sigma a = satb tau a.
Proof.
  intros H; apply eq_true_iff_eq; rewrite !satb_spec; now apply sat_ext.
Qed.

Lemma satb_csubst rho sigma a :
  satb (dval rho) (csubst sigma a) = satb (dval (fun n => deval rho (sigma n))) a.
Proof.
  apply eq_true_iff_eq; rewrite !satb_spec, sat_csubst; apply sat_ext.
  intros n; apply dsubst_dval.
Qed.

Lemma deval_dsubst rho sigma r :
  deval rho (dsubst sigma r) = deval (fun n => deval rho (sigma n)) r.
Proof. now destruct r. Qed.

Lemma deval_shift z rho r : deval (bcons z rho) (dshift_dim r) = deval rho r.
Proof. now destruct r. Qed.

Lemma bcons_ext z rho rho' :
  (forall n, rho n = rho' n) -> forall n, bcons z rho n = bcons z rho' n.
Proof. intros H [|n]; simpl; auto. Qed.

Lemma bcons_dup z rho sigma n :
  deval (bcons z rho) (dup sigma n) = bcons z (fun m => deval rho (sigma m)) n.
Proof. destruct n; simpl; [reflexivity | apply deval_shift]. Qed.

Lemma satb_shift z rho a :
  satb (dval (bcons z rho)) (cshift a) = satb (dval rho) a.
Proof. unfold cshift; rewrite satb_csubst; now apply satb_ext. Qed.

(** * Extensionality *)

Lemma ev_ext_all :
  (forall A rho rho' g g', (forall n, rho n = rho' n) -> (forall n, g n = g' n) ->
     (forall v, sty A rho g v <-> sty A rho' g' v) /\
     (forall x, coev A rho g x = coev A rho' g' x)) /\
  (forall t rho rho' g g', (forall n, rho n = rho' n) -> (forall n, g n = g' n) ->
     ev t rho g = ev t rho' g').
Proof.
  assert (Hd : forall rho rho' r, (forall n, rho n = rho' n) ->
                 deval rho r = deval rho' r) by (intros ? ? []; simpl; auto).
  apply ty_tm_mut; intros; simpl.
  - split; reflexivity.
  - rewrite (H0 rho rho' g g'), (H1 rho rho' g g') by assumption.
    split; [| reflexivity].
    intros v; rewrite (proj1 (H _ _ _ _ (bcons_ext false _ _ H2) H3)),
      (proj1 (H _ _ _ _ (bcons_ext true _ _ H2) H3)); reflexivity.
  - auto.
  - reflexivity.
  - reflexivity.
  - erewrite H0, H1, H2 by eassumption; reflexivity.
  - f_equal; apply H; auto using bcons_ext.
  - erewrite H, Hd by eassumption; reflexivity.
  - change (ev (com t d d0 c t0 t1) rho g = ev (com t d d0 c t0 t1) rho' g').
    rewrite !ev_com, (satb_ext (dval rho) (dval rho'))
      by (intros; unfold dval; now rewrite H2).
    rewrite (Hd rho rho' d0) by assumption.
    destruct (satb (dval rho') c).
    + apply H0; auto using bcons_ext.
    + rewrite (H1 rho rho' g g') by assumption; apply H; auto using bcons_ext.
  - reflexivity.
  - rewrite (satb_ext (dval rho) (dval rho')) by (intros; unfold dval; now rewrite H1).
    erewrite H, H0 by eassumption; reflexivity.
Qed.

Lemma ev_ext t rho rho' g g' :
  (forall n, rho n = rho' n) -> (forall n, g n = g' n) -> ev t rho g = ev t rho' g'.
Proof. apply ev_ext_all. Qed.

Lemma sty_ext A rho rho' g g' v :
  (forall n, rho n = rho' n) -> (forall n, g n = g' n) ->
  sty A rho g v <-> sty A rho' g' v.
Proof. intros; now apply ev_ext_all. Qed.

(** * Substitution of dimension terms *)

Lemma ev_dsubst_all :
  (forall A sigma rho g,
     (forall v, sty (ty_dsubst sigma A) rho g v <->
                sty A (fun n => deval rho (sigma n)) g v) /\
     (forall x, coev (ty_dsubst sigma A) rho g x =
                coev A (fun n => deval rho (sigma n)) g x)) /\
  (forall t sigma rho g,
     ev (tm_dsubst sigma t) rho g = ev t (fun n => deval rho (sigma n)) g).
Proof.
  pose proof bcons_dup as Hb.
  apply ty_tm_mut; intros; simpl.
  - split; reflexivity.
  - rewrite H0, H1; split; [| reflexivity].
    intros v; rewrite (proj1 (H _ _ _)), (proj1 (H _ _ _)).
    rewrite (sty_ext t (fun n => deval (bcons false rho) (dup sigma n))
               (bcons false (fun n => deval rho (sigma n))) g g),
      (sty_ext t (fun n => deval (bcons true rho) (dup sigma n))
         (bcons true (fun n => deval rho (sigma n))) g g) by auto.
    reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - now rewrite H0, H1, H2.
  - rewrite !H; f_equal; apply ev_ext; auto.
  - now rewrite H, deval_dsubst.
  - change (ev (com (ty_dsubst (dup sigma) t) (dsubst sigma d) (dsubst sigma d0)
              (csubst sigma c) (tm_dsubst (dup sigma) t0) (tm_dsubst sigma t1)) rho g
            = ev (com t d d0 c t0 t1) (fun n => deval rho (sigma n)) g).
    rewrite !ev_com, satb_csubst, deval_dsubst.
    destruct (satb _ c).
    + rewrite H0; apply ev_ext; auto.
    + rewrite H1, (proj2 (H _ _ _)); apply ev_ext_all; auto.
  - reflexivity.
  - now rewrite satb_csubst, H, H0.
Qed.

Lemma ev_dsubst1 r t rho g :
  ev (tm_dsubst1 r t) rho g = ev t (bcons (deval rho r) rho) g.
Proof. unfold tm_dsubst1; rewrite (proj2 ev_dsubst_all); apply ev_ext; now intros [|n]. Qed.

Lemma sty_dsubst1 r A rho g v :
  sty (ty_dsubst1 r A) rho g v <-> sty A (bcons (deval rho r) rho) g v.
Proof.
  unfold ty_dsubst1; rewrite (proj1 (proj1 ev_dsubst_all _ _ _ _)).
  apply sty_ext; [now intros [|n] | reflexivity].
Qed.

Lemma ev_dshift z t rho g : ev (tm_dshift t) (bcons z rho) g = ev t rho g.
Proof. unfold tm_dshift; rewrite (proj2 ev_dsubst_all); now apply ev_ext. Qed.

Lemma sty_dshift z A rho g v : sty (ty_dshift A) (bcons z rho) g v <-> sty A rho g v.
Proof.
  unfold ty_dshift; rewrite (proj1 (proj1 ev_dsubst_all _ _ _ _)).
  now apply sty_ext.
Qed.

(** * Renaming and substitution of terms *)

Lemma ev_ren_all :
  (forall A xi rho g,
     (forall v, sty (ty_ren xi A) rho g v <-> sty A rho (fun n => g (xi n)) v) /\
     (forall x, coev (ty_ren xi A) rho g x = coev A rho (fun n => g (xi n)) x)) /\
  (forall t xi rho g, ev (tm_ren xi t) rho g = ev t rho (fun n => g (xi n))).
Proof.
  apply ty_tm_mut; intros; simpl.
  - split; reflexivity.
  - rewrite H0, H1; split; [| reflexivity].
    intros v; rewrite (proj1 (H _ _ _)), (proj1 (H _ _ _)); reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - now rewrite H0, H1, H2.
  - now rewrite !H.
  - now rewrite H.
  - change (ev (com (ty_ren xi t) d d0 c (tm_ren xi t0) (tm_ren xi t1)) rho g
            = ev (com t d d0 c t0 t1) rho (fun n => g (xi n))).
    rewrite !ev_com.
    destruct (satb _ c); [apply H0 | now rewrite H1, (proj2 (H _ _ _))].
  - reflexivity.
  - now rewrite H, H0.
Qed.

(** A weakened type at an extended environment. *)
Lemma sty_ren_S A rho g w v :
  sty (ty_ren S A) rho (vcons w g) v <-> sty A rho g v.
Proof. rewrite (proj1 (proj1 ev_ren_all _ _ _ _)); now apply sty_ext. Qed.

Lemma ev_subst_all :
  (forall A tau rho g,
     (forall v, sty (ty_subst tau A) rho g v <->
                sty A rho (fun n => ev (tau n) rho g) v) /\
     (forall x, coev (ty_subst tau A) rho g x =
                coev A rho (fun n => ev (tau n) rho g) x)) /\
  (forall t tau rho g,
     ev (tm_subst tau t) rho g = ev t rho (fun n => ev (tau n) rho g)).
Proof.
  assert (Hl : forall tau z rho g n,
             ev (dlift tau n) (bcons z rho) g = ev (tau n) rho g)
    by (intros; apply ev_dshift).
  apply ty_tm_mut; intros; simpl.
  - split; reflexivity.
  - rewrite H0, H1; split; [| reflexivity].
    intros v; rewrite (proj1 (H _ _ _)), (proj1 (H _ _ _)).
    rewrite (sty_ext t (bcons false rho) (bcons false rho) _
               (fun n => ev (tau n) rho g)),
      (sty_ext t (bcons true rho) (bcons true rho) _
         (fun n => ev (tau n) rho g)) by auto.
    reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - now rewrite H0, H1, H2.
  - rewrite !H; f_equal; apply ev_ext; auto.
  - now rewrite H.
  - change (ev (com (ty_subst (dlift tau) t) d d0 c (tm_subst (dlift tau) t0)
              (tm_subst tau t1)) rho g
            = ev (com t d d0 c t0 t1) rho (fun n => ev (tau n) rho g)).
    rewrite !ev_com; destruct (satb _ c).
    + rewrite H0; apply ev_ext; auto.
    + rewrite H1, (proj2 (H _ _ _)); apply ev_ext_all; auto.
  - reflexivity.
  - now rewrite H, H0.
Qed.

(** The type of [if] at the value of its scrutinee. *)
Lemma sty_subst1 u C rho g v :
  sty (ty_subst1 u C) rho g v <-> sty C rho (vcons (ev u rho g) g) v.
Proof.
  unfold ty_subst1; rewrite (proj1 (proj1 ev_subst_all _ _ _ _)).
  apply sty_ext; [reflexivity | now intros [|n]].
Qed.
