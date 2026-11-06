(** A Σ line's composition in C4's gluing family, at the first components' filler: the
    model's premises of the composition of the second components ([ss_model]); the filler
    at a point of the line, in the domain's clause ([ss_fill_gl_at], [ss_fill_tie]); and
    the family at it, as the line of the second components ([ss_fam]). Part (n4e4d2) of
    C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingComAtSigma.v (CartesianCircle), whose
    premises of the second composition in [glued_com_at_sigma] read these, and
    GluingKanPiPoint.v's filler at a point.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingKanSigmaFst.
From Loquat.CartesianUniverses Require Import NbeKanInst NbeKanGlueEl NbeKanExt NbeElPrem.
Import ListNotations.

Section Fill.
Variables (l : nat) (A1 B1 : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TSigma A1 B1) rho delta Delta A' r r' a t b T B).

Local Notation Eg := (cenv_shift dshift rho).
Local Notation Dg := (dscons (dvar 0) (dcomp dshift delta)).

Variables (L1 L2 : ty) (PA : (nat -> nat) -> stage -> gtype) (EA : (nat -> nat) -> stage -> gterm)
  (PB : (nat -> nat) -> stage -> comp -> gtype) (EB : (nat -> nat) -> stage -> comp -> gterm).
Hypotheses (DA : forall xi s, glu l A1 (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) (PA xi s) (EA xi s))
  (DB : forall xi s x, cper A1 (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) x x ->
     glu l B1 (ccons x (cenv_ren xi (cenv_shift s Eg))) (dcomp s Dg) (PB xi s x) (EB xi s x))
  (QL : ty_eq [] (dshift_ctx Delta) A' (TSigma L1 L2))
  (Hf : gfam A1 Eg Dg PA EA PB (dshift_ctx Delta) L1 L2).

Local Notation q := (dsubst delta r).
Local Notation Es s := (cenv_shift s rho).
Local Notation Dp s x := (dscons x (dcomp s delta)).
Local Notation Cl s x := (cenv_ren (fun n => n) (cenv_shift (dscons x s) Eg)).
Local Notation Dk s x := (dcomp (dscons x s) Dg).
Local Notation FL := (ty_dsubst (dup dshift) A1).
Local Notation F := (fill A1 r a (fst T) (fst B)).
Local Notation Fl := (fill L1 q (csubst delta a) (fst t) (fst b)).
Local Notation BF := (ty_subst1 F B1).
Local Notation Tq := (ty_subst1 Fl L2).
Local Notation Fx s x := (ceval F (Es s) (Dp s x)).

(** The Kan predicates of the first components' line and of the filler's. *)
Hypotheses (K1 : ckan_at l A1 A1 rho rho delta)
  (KF : forall s, ckan_at l FL FL (cenv_shift s Eg) (cenv_shift s Eg) (dcomp s (dup delta)))
  (GF : forall s, gkan l FL (cenv_shift s Eg) (dcomp s (dup delta)))
  (TF : gkan_tie FL Eg (dup delta)).

Let self := gp_self l (TSigma A1 B1) rho delta Delta A' r r' a t b T B H.
Let GS s : cereg (Es s) := cereg_shift s _ G.
Let GE0 : cereg Eg := GS dshift.
Let Mo := gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H.
Let Mb := proj1 (proj2 (proj2 (proj2 (proj2 Mo)))).
Let Mt := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Mo))))).
Let Mtb := proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Mo))))).
Let Ea s := iff_refl (Semantics.sat (dcomp s delta) a).
Let P1 := gsig_fst_prem l A1 B1 rho delta Delta A' r r' a t b T B G H L1 L2 PA EA PB DA QL Hf K1.
Let Env s x := gs_env rho G s x.
Let Sq s x := gs_seq delta s x.
Let Wf s := gs_wf _ _ _ _ _ _ _ _ _ _ _ _ _ _ H s.
Let GC s x : cereg (Cl s x) := cereg_ren _ _ (cereg_shift _ _ GE0).

(** * The model *)

Lemma ss_Kf s y : ckan_at l FL FL (Es s) (Es s) (Dp s y).
Proof.
  assert (Gs : cereg (cenv_shift (dscons y s) Eg)) by apply cereg_shift, GE0.
  pose proof (proj1 (gen_point delta rho s y G)) as E1.
  exact (ckan_at_ext _ _ _ _ _ _ _ _ _ Gs Gs (GS s) (GS s) E1 E1 (dcomp_dup_r_seq _ _) (KF (dscons y s))).
Qed.

Lemma ss_HF u s x : let E := Es s in let D := Dp s x in
  cper A1 E D (ceval u E D) (ceval u E D) -> cteq l (ty_subst1 u B1) E D B1 (ccons (ceval u E D) E) D.
Proof.
  intros E D Hu; apply cteq_subst1_inst; [apply GS |].
  exact (proj2 (cteq_sigma_parts _ _ _ _ _ _ _ _ _ (GS _) (GS _) (self s x)) _ _ Hu).
Qed.

Lemma ss_fk s y : let D := Dp s y in
  cper A1 (Es s) D (ceval F (Es s) D) (ceval F (Es s) D) /\
  (Semantics.sat (dcomp s delta) a -> cper A1 (Es s) D (ceval F (Es s) D) (ctube (fst T) rho delta s y)) /\
  (dsubst (dcomp s delta) r = y -> cper A1 (Es s) D (ceval F (Es s) D) (comp_shift s (ceval (fst B) rho delta))).
Proof.
  exact (fill_kan l A1 A1 r r a a (fst T) (fst T) (fst B) (fst B) rho rho delta G G eq_refl Ea
    (sigma_line_fst l A1 B1 A1 B1 rho rho delta G G self)
    (sigma_base_fst A1 B1 r B B rho rho delta G G Mb)
    (sigma_tube_fst A1 B1 a T T rho rho delta G G Mt)
    (sigma_adj_fst A1 B1 r a T B rho delta G Mtb) ss_Kf s y).
Qed.

Theorem ss_model : ckan_prem l BF BF rho rho delta r r r' r' a a (snd T) (snd T) (snd B) (snd B).
Proof.
  refine (conj eq_refl (conj eq_refl (conj (fun _ => iff_refl _) (conj _ (conj _ (conj _ _)))))).
  - exact (sigma_line_snd l A1 B1 A1 B1 r r a a T T B B rho rho delta G G eq_refl Ea self Mb Mt Mtb ss_Kf ss_HF ss_HF).
  - exact (sigma_base_snd l A1 B1 A1 B1 r r a a T T B B rho rho delta G G eq_refl Ea self Mb Mt Mtb ss_Kf ss_HF).
  - exact (sigma_tube_snd l A1 B1 A1 B1 r r a a T T B B rho rho delta G G eq_refl Ea self Mb Mt Mtb ss_Kf ss_HF).
  - exact (sigma_adj_snd l A1 B1 A1 B1 r r a a T T B B rho rho delta G G eq_refl Ea self Mb Mt Mtb ss_Kf ss_HF).
Qed.

(** * The filler at a point of the line *)

Lemma ss_K0 : ckan_at l FL FL Eg Eg (dup delta).
Proof.
  exact (ckan_at_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ GE0) (cereg_shift _ _ GE0) GE0 GE0
    (ceenv_shift_dvar _ GE0) (ceenv_shift_dvar _ GE0) (dcomp_id_l _) (KF dvar)).
Qed.

Lemma ss_fill_eq s x : comp_eq (comp_shift (dscons x s) (ceval F Eg (dup delta))) (Fx s x).
Proof.
  refine (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ GE0) (comp_eq_eval _ _ _ _ _ _ (dcomp_dup_r_seq _ _))).
  exact (proj1 (gen_point delta rho s x G)).
Qed.

(** The filler's line at the point, as the domain's closure. *)
Lemma ss_fl_cl s x : cteq l FL (cenv_shift (dscons x s) Eg) (dcomp (dscons x s) (dscons (dvar 0) (dup delta)))
  A1 (Cl s x) (Dk s x).
Proof.
  assert (Gs : cereg (cenv_shift (dscons x s) Eg)) by apply cereg_shift, GE0.
  pose proof (fill_cteq l A1 rho delta Delta L1 r r' a (fst t) (fst b) (fst T) (fst B) G P1 (dscons x s) x) as C.
  assert (GL : cereg (cenv_shift (dcomp (dscons x s) dshift) rho)) by apply GS.
  assert (C1 : cteq l FL (cenv_shift (dscons x s) Eg) (dcomp (dscons x s) (dscons (dvar 0) (dup delta))) A1 (Es s) (Dp s x)).
  { refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gs GL Gs (GS s) (ceenv_refl _) _ (ceenv_shift_seq _ _ _ G _) _
      (cteq_sym _ _ _ _ _ _ _ GL Gs C)).
    - intros [| i]; reflexivity.
    - intros i; reflexivity.
    - intros [| i]; reflexivity. }
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gs (GS s) Gs (GC s x) (ceenv_refl _) (seq_refl _)
    (ceenv_sym _ _ (Env s x)) (seq_sym _ _ (Sq s x)) C1).
Qed.

Lemma ss_self s x : cper A1 (Es s) (Dp s x) (Fx s x) (Fx s x).
Proof. exact (proj1 (ss_fk s x)). Qed.

Lemma ss_self_cl s x : cper A1 (Cl s x) (Dk s x) (Fx s x) (Fx s x).
Proof. exact (cper_eenv _ _ _ _ _ _ _ (GS s) (GC s x) (ceenv_sym _ _ (Env s x)) (seq_sym _ _ (Sq s x)) (ss_self s x)). Qed.

(** The filler, at the point, glued in the domain's clause. *)
Theorem ss_fill_gl_at s x : gl l A1 (Cl s x) (Dk s x) (dctx s Delta) (ty_dsubst (dscons x s) L1)
  (tm_dsubst (dscons x s) Fl) (Fx s x).
Proof.
  pose proof (gfill_gl _ _ _ _ _ _ _ _ _ _ _ _ _ G P1 ss_K0 GF KF) as FG.
  pose proof (gl_dsubst l (dscons x s) _ _ _ _ _ _ _ GE0 (creg_eval _ _ _ GE0) FG) as Gm.
  rewrite dctx_dscons_dshift in Gm.
  assert (Gs : cereg (cenv_shift (dscons x s) Eg)) by apply cereg_shift, GE0.
  assert (Pc : cper A1 (Cl s x) (Dk s x) (comp_shift (dscons x s) (ceval F Eg (dup delta))) (Fx s x)).
  { exact (cper_l_eq _ _ _ _ _ _ (GC s x) (creg_shift _ _ (creg_eval _ _ _ GE0)) (comp_eq_sym _ _ (ss_fill_eq s x)) (ss_self_cl s x)). }
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gs (GC s x) (ss_fl_cl s x) Pc Gm) as Hg.
  rewrite Nat.max_id in Hg; exact Hg.
Qed.

(** The filler's tie, on the generic line. *)
Lemma ss_fill_tie : gtie (dshift_ctx Delta) L1 Fl (ceval F Eg (dup delta)).
Proof. exact (gfill_tie _ _ _ _ _ _ _ _ _ _ _ _ _ G P1 ss_K0 TF). Qed.

Theorem ss_fill_tie_at s x : gtie (dctx s Delta) (ty_dsubst (dscons x s) L1) (tm_dsubst (dscons x s) Fl) (Fx s x).
Proof.
  pose proof ss_fill_tie as FT.
  pose proof (gtie_dsubst (dscons x s) _ _ _ _ (creg_eval _ _ _ GE0) FT) as Ht.
  rewrite dctx_dscons_dshift in Ht.
  exact (gtie_ext _ _ _ _ _ (creg_eval _ _ _ (GS s)) (ss_fill_eq s x) Ht).
Qed.

(** * The family at the filler *)

Lemma ss_fam_cteq s x W : cper A1 (Es s) (Dp s x) W (Fx s x) ->
  cteq l B1 (ccons W (Es s)) (Dp s x) BF (Es s) (Dp s x).
Proof.
  intros HW; destruct (cper_reg _ _ _ _ _ HW) as (RW & RF).
  assert (GW0 : cereg (ccons W (Es s))) by (apply cereg_ccons; [exact RW | apply GS]).
  assert (GF0 : cereg (ccons (Fx s x) (Es s))) by (apply cereg_ccons; [exact RF | apply GS]).
  pose proof (proj2 (cteq_sigma_parts _ _ _ _ _ _ _ _ _ (GS _) (GS _) (self s x)) _ _ HW) as C1.
  pose proof (ss_HF F s x (ss_self s x)) as C2; cbv zeta in C2.
  exact (cteq_trans _ _ _ _ _ _ _ _ _ _ GW0 GF0 (GS s) C1 (cteq_sym _ _ _ _ _ _ _ (GS s) GF0 C2)).
Qed.

(** The family at the filler, as the line of the second components. *)
Theorem ss_fam s x : gty_one l BF (Es s) (Dp s x) (dctx s Delta) (ty_dsubst (dscons x s) Tq).
Proof.
  assert (Hr : ren_ok (fun n => n) (dctx (dscons x s) (dshift_ctx Delta)) (dctx s Delta))
    by (rewrite dctx_dscons_dshift; apply ren_ok_id).
  pose proof (ss_self_cl s x) as Px.
  assert (Go : gout EA (fun n => n) (dscons x s) (dctx s Delta) (ty_ren (fun n => n) (ty_dsubst (dscons x s) L1))
      (tm_dsubst (dscons x s) Fl) (Fx s x)).
  { apply (gout_of_gl _ _ _ _ _ _ _ _ _ _ _ _ GE0 DA); rewrite ty_ren_id; exact (ss_fill_gl_at s x). }
  assert (Tt : gtie (dctx s Delta) (ty_ren (fun n => n) (ty_dsubst (dscons x s) L1)) (tm_dsubst (dscons x s) Fl) (Fx s x))
    by (rewrite ty_ren_id; exact (ss_fill_tie_at s x)).
  pose proof (proj2 (proj2 Hf _ _ _ Hr (Wf s)) _ _ Px Go Tt) as Hp.
  rewrite ty_ren_up_id in Hp; rewrite ty_dsubst_subst1.
  destruct (cper_reg _ _ _ _ _ Px) as (RF & _).
  assert (Ge1 : cereg (ccons (Fx s x) (Cl s x))) by (apply cereg_ccons; [exact RF | apply GC]).
  assert (Ge2 : cereg (ccons (Fx s x) (Es s))) by (apply cereg_ccons; [exact RF | apply GS]).
  assert (C2 : cteq l B1 (ccons (Fx s x) (Cl s x)) (Dk s x) BF (Es s) (Dp s x)).
  { refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Ge2 (GS s) Ge1 (GS s) _ (seq_sym _ _ (Sq s x)) (ceenv_refl _) (seq_refl _)
      (ss_fam_cteq s x _ (ss_self s x))).
    apply ceenv_ccons; [apply comp_eq_refl | exact (ceenv_sym _ _ (Env s x))]. }
  exact (gty_one_model _ _ _ _ _ _ _ _ _ Ge1 (GS s) C2 (ex_intro _ _ (ex_intro _ _ (conj (DB _ _ _ Px) Hp)))).
Qed.

Lemma ss_gty s x : gty l BF (Es s) (Dp s x) (dctx s Delta) (ty_dsubst (dscons x s) Tq).
Proof. exact (gty_of_stages _ _ _ _ _ _ G ss_fam s x). Qed.

End Fill.

(** * Examples *)

(** The filler of a line of booleans is related to itself. *)
Example ss_self_bool l A' rho delta Delta r r' a t b T B :
  cereg rho -> gcom_prem l (TSigma TBool TBool) rho delta Delta A' r r' a t b T B ->
  forall s x, cper TBool (cenv_shift s rho) (dscons x (dcomp s delta))
    (ceval (fill TBool r a (fst T) (fst B)) (cenv_shift s rho) (dscons x (dcomp s delta)))
    (ceval (fill TBool r a (fst T) (fst B)) (cenv_shift s rho) (dscons x (dcomp s delta))).
Proof.
  intros G H s x.
  assert (Gs : forall s, cereg (cenv_shift s (cenv_shift dshift rho))) by (intros; apply cereg_shift, cereg_shift, G).
  exact (ss_self l TBool TBool rho delta Delta A' r r' a t b T B G H (fun s => ckan_at_bool _ _ _ _ (Gs s) (Gs s)) s x).
Qed.
