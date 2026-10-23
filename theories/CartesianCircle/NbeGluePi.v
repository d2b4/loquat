(** Reflection, gluing, readback and eventual definedness in C3's
    completeness model at [Π], from the same at its domain and family
    (NbeGlue.v states them at one type), with the variable [var 0]
    reflected at a closure, which is related to itself; the readings of
    applications are in NbeNeApp.v.

    Source: Written here, following C2's NbeGluePi.v (CartesianGlue),
    with the circle among the readings and types, and through it C1c's
    NbeGluePi.v (CartesianPiSigma),
    with a neutral's closure and readback's closure taken at their
    heads (NbeGlue.v). C1c's file follows Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.5 (p. 47), whose proof of [Fun A F ⊆ Π A F] and
    [Π A F ⊆ Fun A F] reflects an application of a neutral at the
    family's instance at the argument, whose reification is the same on
    both sides, and reifies a function by applying it to a reflected
    fresh variable. Departure: C1c's readback renames the function's
    variables by the successor to bind the fresh variable [var 0], so
    [cper] at [Π], Kripke in renamings, is taken at the successor.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeNeApp, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianCircle Require Export NbeNeApp.

(** * Reading from the identity stage *)

(** A regular computation read from the identity stage on, at a fuel,
    is below it at every larger fuel. *)
Lemma vle_shift_id c m m' : creg c -> m <= m' -> vle (vshift dvar (c m)) (c m').
Proof.
  intros (Mc & Hc) Hl s.
  eapply rle_trans; [apply (proj1 (rrel_req _ _ (Hc m _ _ (dcomp_id_r s)))) | apply Mc, Hl].
Qed.

(** * The fresh variable *)

(** The variable [var 0] reflected at the closure [(A, ρ, δ)]. *)
Definition cvar (A : ty) (rho : cenv) (delta : stage) : comp :=
  fun m => vreflect A (cat rho m) delta (var 0).

Lemma creg_cvar A rho delta : cereg rho -> creg (cvar A rho delta).
Proof.
  intros G; split.
  - intros m m' Hl; apply vle_reflect; [intros k; apply (cenv_mono_reg _ G k _ _ Hl) | apply seq_refl].
  - intros m; apply vrel_reflect; [intros k; apply (proj2 (G k)) | apply seq_refl].
Qed.

(** The variable reflected at equal closures is related to itself: it
    reads, at each stage, the variable at the shifted closure. *)
Lemma cvar_rel A rho delta A' rho' delta' : crefl_at A -> cereg rho -> cereg rho' ->
  cteq A rho delta A' rho' delta' -> cper A rho delta (cvar A rho delta) (cvar A' rho' delta').
Proof.
  intros RA Gr Gr' T.
  apply RA; [exact Gr | exact (cteq_refl _ _ _ _ _ _ T) | apply creg_cvar, Gr
            | apply creg_cvar, Gr' |].
  intros sigma; left; exists (var 0); split; [intros [He | He]; discriminate |]; split; [intros [He | (? & He)]; discriminate |]; split.
  - exists A, (cenv_shift sigma rho), (dcomp sigma delta).
    split; [apply cereg_shift, Gr |].
    split; [exact (cteq_shift _ _ _ _ _ _ sigma Gr Gr (cteq_refl _ _ _ _ _ _ T)) |].
    exact (rcof_refl _).
  - exists A', (cenv_shift sigma rho'), (dcomp sigma delta').
    split; [apply cereg_shift, Gr' |].
    split; [exact (cteq_shift _ _ _ _ _ _ sigma Gr Gr' T) |].
    exact (rcof_refl _).
Qed.

(** * Readback and definedness at [Π] *)

(** A function reads back to [lam u] when its application to the
    reflected variable, under the successor renaming, reads back to
    [u]. *)
Lemma crb_lam A B rho delta c u : cereg rho -> creg c ->
  crb B (ccons (cvar A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta))
           (cenv_ren S (cenv_shift dvar rho))) (dcomp dvar delta)
    (capp (cren S (comp_shift dvar c)) (cvar A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta)))
    u ->
  crb (TPi A B) rho delta c (lam u).
Proof.
  intros Gr Rc (k & E). exists (S k); simpl.
  assert (Hr : env_le (cat (cenv_ren S (cenv_shift dvar rho)) k) (renv S (cat rho (S k))))
    by (intros j s; apply rle_ren, (vle_shift_id (rho j) k (S k) (Gr j)); lia).
  assert (Hx : vle (cvar A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta) k)
                 (vreflect A (renv S (cat rho (S k))) delta (var 0)))
    by (apply vle_reflect; [exact Hr | apply dcomp_id_l]).
  unshelve erewrite (readback_le k k _ _ _ _ _ _ _ _ (le_n k) _ (dcomp_id_l delta) _ E).
  - intros [| j]; [exact Hx | apply Hr].
  - intros s; apply (proj1 (proj2 (proj2 (fuel_mono k k (le_n k))))).
    + apply rle_ren, (vle_shift_id c k (S k) Rc); lia.
    + apply vle_shift, Hx.
  - reflexivity.
Qed.

Lemma crb_pi A B : crefl_at A -> crb_at B -> crb_at (TPi A B).
Proof.
  intros RA IHB; apply crb_at_head.
  intros rho delta A'' rho' delta' c c' Hh Gr Gr' T (Rc & Rc' & P).
  destruct A'' as [| A' B' | | | |]; simpl in T, Hh; try rewrite Hh in T; try contradiction.
  destruct T as (T1 & T2).
  assert (G1 : cereg (cenv_ren S (cenv_shift dvar rho))) by (apply cereg_ren, cereg_shift, Gr).
  assert (G1' : cereg (cenv_ren S (cenv_shift dvar rho'))) by (apply cereg_ren, cereg_shift, Gr').
  pose proof (cvar_rel _ _ _ _ _ _ RA G1 G1' (T1 S dvar)) as Hx.
  destruct (IHB _ _ _ _ _ _ _ (cereg_ccons _ _ (creg_cvar _ _ _ G1) G1)
              (cereg_ccons _ _ (creg_cvar _ _ _ G1') G1') (T2 S dvar _ _ Hx) (P S dvar _ _ Hx))
    as (u & Hu & Hu').
  exists (lam u); split; apply crb_lam; assumption.
Qed.

Lemma cdef_pi A B : crefl_at A -> cdef_at B -> cdef_at (TPi A B).
Proof.
  intros RA DB rho delta c c' Gr (T1 & T2) (Rc & _ & P) sigma.
  assert (G1 : cereg (cenv_ren S (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, Gr).
  pose proof (cvar_rel _ _ _ _ _ _ RA G1 G1 (cteq_refl _ _ _ _ _ _ (T1 S sigma))) as Hx.
  destruct (DB _ _ _ _ (cereg_ccons _ _ (creg_cvar _ _ _ G1) G1) (cteq_refl _ _ _ _ _ _ (T2 S sigma _ _ Hx))
              (P S sigma _ _ Hx) dvar) as (m & Hm).
  exists m; intros E; apply Hm.
  pose proof (proj2 Rc m sigma (dcomp dvar sigma) (seq_sym _ _ (dcomp_id_l sigma))) as H.
  rewrite E in H; simpl in H.
  unfold capp, cren, comp_shift, vren, vshift; rewrite H; destruct m; reflexivity.
Qed.

(** * Reflection and gluing at [Π] *)

Lemma crefl_pi A B : crefl_at A -> crb_at A -> crefl_at B -> crefl_at (TPi A B).
Proof.
  intros RA BA RB rho delta c c' Gr T Rc Rc' H.
  split; [exact Rc | split; [exact Rc' |]].
  intros xi sigma a a' Ha. destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
  assert (Gx : cereg (cenv_ren xi (cenv_shift sigma rho))) by cregs.
  apply RB; [cregs | exact (cteq_refl _ _ _ _ _ _ (proj2 T xi sigma a a' Ha))
            | apply creg_app; [apply creg_ren, creg_shift, Rc | exact Ra]
            | apply creg_app; [apply creg_ren, creg_shift, Rc' | exact Ra'] |].
  intros tau.
  assert (Gs : cereg (cenv_shift (dcomp tau sigma) rho)) by cregs.
  assert (Gs' : cereg (cenv_ren xi (cenv_shift (dcomp tau sigma) rho))) by cregs.
  pose proof (cper_arg_shift _ _ _ _ _ tau _ _ Gr Ha) as Hat.
  pose proof (cper_refl _ _ _ _ _ _ _ _ (proj1 T xi (dcomp tau sigma)) Hat) as Haa.
  assert (G0 : cereg (ccons (comp_shift tau a) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho))))
    by (apply cereg_ccons; [apply creg_shift, Ra | exact Gs']).
  assert (G0' : cereg (cenv_shift tau (ccons a (cenv_ren xi (cenv_shift sigma rho)))))
    by (apply cereg_shift, cereg_ccons; [exact Ra | exact Gx]).
  assert (E : ceenv (ccons (comp_shift tau a) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)))
                (cenv_shift tau (ccons a (cenv_ren xi (cenv_shift sigma rho)))))
    by (intros [| k]; [apply comp_eq_refl | apply (ceenv_ren_shift xi tau sigma rho Gr)]).
  destruct (H (dcomp tau sigma)) as [(e & _ & _ & N & N') | P].
  - (* Both read the same neutral function: the applications read the
       same neutral, the argument read back alike on both sides. *)
    left.
    destruct (cneu_head _ _ _ _ _ _ N) as (A1' & rho1 & delta1 & Hh1 & G1 & T1 & R1).
    destruct A1' as [| A1 B1 | | | |]; simpl in T1, Hh1; try rewrite Hh1 in T1; try contradiction.
    destruct (cneu_head _ _ _ _ _ _ N') as (A2' & rho2 & delta2 & Hh2 & G2 & T2 & R2).
    destruct A2' as [| A2 B2 | | | |]; simpl in T2, Hh2; try rewrite Hh2 in T2; try contradiction.
    destruct (BA _ _ _ _ _ _ _ Gs' (cereg_ren _ _ G1)
                (cteq_pi_dom _ _ _ _ _ _ _ _ xi Gs G1 T1) Haa) as (t1 & Ht1 & Ht1').
    destruct (BA _ _ _ _ _ _ _ Gs' (cereg_ren _ _ G2)
                (cteq_pi_dom _ _ _ _ _ _ _ _ xi Gs G2 T2) Hat) as (t2 & Ht2 & Ht2').
    rewrite <- (crb_unique _ _ _ _ _ _ Gs' (creg_shift _ _ Ra) Ht1 Ht2) in Ht2'.
    exists (app (tm_ren xi e) t1); split; [intros [He | He]; discriminate |]; split; [intros [He | (? & He)]; discriminate |]; split;
      refine (cneu_ext _ _ _ _ _ _ _ _ G0 G0' E (dcomp_assoc _ _ _) _).
    + exact (cneu_pi_app _ _ _ _ (comp_shift sigma c) tau A1 B1 rho1 delta1 e xi _ a t1
               Gs G1 (creg_shift _ _ Rc) Ra R1 T1 Haa Ht1').
    + exact (cneu_pi_app _ _ _ _ (comp_shift sigma c') tau A2 B2 rho2 delta2 e xi _ a' t1
               Gs G2 (creg_shift _ _ Rc') Ra' R2 T2 Hat Ht2').
  - right.
    exact (cper_ext _ _ _ _ _ _ _ _ _ G0 G0' E (dcomp_assoc _ _ _)
      (comp_eq_app_shift xi tau sigma c a Rc Ra) (comp_eq_app_shift xi tau sigma c' a' Rc' Ra')
      (creg_shift _ _ (creg_app _ _ (creg_ren _ _ (creg_shift _ _ Rc)) Ra))
      (creg_shift _ _ (creg_app _ _ (creg_ren _ _ (creg_shift _ _ Rc')) Ra'))
      (cper_pi_app _ _ _ _ _ _ xi _ _ Gs P Hat)).
Qed.

Lemma cglue_pi A B : crb_at A -> cglue_at B -> cglue_at (TPi A B).
Proof.
  intros BA GB rho delta c d Gr T Rc Hd H.
  pose proof Hd as (_ & Rd & Pd).
  split; [exact Rc | split; [exact Rd |]].
  intros xi sigma a a' Ha. destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
  assert (Gx : cereg (cenv_ren xi (cenv_shift sigma rho))) by cregs.
  pose proof (cteq_refl _ _ _ _ _ _ (proj2 T xi sigma a a' Ha)) as TB.
  apply GB; [cregs | exact TB | apply creg_app; [apply creg_ren, creg_shift, Rc | exact Ra]
            | exact (cper_refl _ _ _ _ _ _ _ _ TB (cper_sym _ _ _ _ _ _ _ _ TB (Pd xi sigma a a' Ha)))
            |].
  intros tau.
  assert (Gs : cereg (cenv_shift (dcomp tau sigma) rho)) by cregs.
  assert (Gs' : cereg (cenv_ren xi (cenv_shift (dcomp tau sigma) rho))) by cregs.
  pose proof (cper_arg_shift _ _ _ _ _ tau _ _ Gr Ha) as Hat.
  pose proof (cper_refl _ _ _ _ _ _ _ _ (proj1 T xi (dcomp tau sigma)) Hat) as Haa.
  assert (G0 : cereg (ccons (comp_shift tau a) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho))))
    by (apply cereg_ccons; [apply creg_shift, Ra | exact Gs']).
  assert (G0' : cereg (cenv_shift tau (ccons a (cenv_ren xi (cenv_shift sigma rho)))))
    by (apply cereg_shift, cereg_ccons; [exact Ra | exact Gx]).
  assert (E : ceenv (ccons (comp_shift tau a) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)))
                (cenv_shift tau (ccons a (cenv_ren xi (cenv_shift sigma rho)))))
    by (intros [| k]; [apply comp_eq_refl | apply (ceenv_ren_shift xi tau sigma rho Gr)]).
  destruct (H (dcomp tau sigma)) as (x & Px & Ax).
  destruct (cper_reg _ _ _ _ _ Px) as (Rx & _).
  exists (capp (cren xi x) (comp_shift tau a)); split.
  - exact (cper_ext _ _ _ _ _ _ _ _ _ G0 G0' E (dcomp_assoc _ _ _)
      (comp_eq_refl _) (comp_eq_app_shift xi tau sigma d a' Rd Ra')
      (creg_app _ _ (creg_ren _ _ Rx) (creg_shift _ _ Ra))
      (creg_shift _ _ (creg_app _ _ (creg_ren _ _ (creg_shift _ _ Rd)) Ra'))
      (cper_pi_app _ _ _ _ _ _ xi _ _ Gs Px Hat)).
  - refine (cagree_ext _ _ _ _ _ _ _ _ G0 G0' E (dcomp_assoc _ _ _) _).
    (* The argument shifted by [τ], read again from the identity stage. *)
    assert (Hb : cper A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
                   (comp_shift tau a) (comp_shift dvar (comp_shift tau a))).
    { refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Haa);
        first [exact Gs' | apply ceenv_refl | apply seq_refl | apply comp_eq_refl
              | apply comp_eq_sym, comp_eq_shift_id, creg_shift, Ra
              | apply creg_shift, creg_shift, Ra | apply creg_shift, Ra]. }
    destruct Ax as [Ax | (e & N & Nx)].
    + left. apply rcof_app; [intros m m' Hl; apply (proj1 Rc), Hl
                            | intros m m' Hl; apply (proj1 Rx), Hl | | | exact Ax].
      * intros m m' Hl s; eapply rle_trans; [apply (proj1 Ra), Hl |].
        apply (proj1 (rrel_req _ _ (proj2 Ra m' _ _ (dcomp_seq _ _ _ _ (seq_sym _ _ (dcomp_id_r s)) (seq_refl _))))).
      * intros m m' Hl s; eapply rle_trans; [apply (proj1 Ra), Hl |].
        apply (proj1 (rrel_req _ _ (proj2 Ra m' _ _ (dcomp_seq _ _ _ _ (dcomp_id_r s) (seq_refl _))))).
    + right.
      destruct (cneu_head _ _ _ _ _ _ N) as (A1' & rho1 & delta1 & Hh1 & G1 & T1 & R1).
      destruct A1' as [| A1 B1 | | | |]; simpl in T1, Hh1; try rewrite Hh1 in T1; try contradiction.
      destruct (cneu_head _ _ _ _ _ _ Nx) as (A2' & rho2 & delta2 & Hh2 & G2 & T2 & R2).
      destruct A2' as [| A2 B2 | | | |]; simpl in T2, Hh2; try rewrite Hh2 in T2; try contradiction.
      destruct (BA _ _ _ _ _ _ _ Gs' (cereg_ren _ _ G1)
                  (cteq_pi_dom _ _ _ _ _ _ _ _ xi Gs G1 T1) Haa) as (t1 & Ht1 & Ht1').
      destruct (BA _ _ _ _ _ _ _ Gs' (cereg_ren _ _ G2)
                  (cteq_pi_dom _ _ _ _ _ _ _ _ xi Gs G2 T2) Hb) as (t2 & Ht2 & Ht2').
      rewrite <- (crb_unique _ _ _ _ _ _ Gs' (creg_shift _ _ Ra) Ht1 Ht2) in Ht2'.
      exists (app (tm_ren xi e) t1); split.
      * exact (cneu_pi_app _ _ _ _ (comp_shift sigma c) tau A1 B1 rho1 delta1 e xi _ a t1
                 Gs G1 (creg_shift _ _ Rc) Ra R1 T1 Haa Ht1').
      * exact (cneu_pi_app _ _ _ _ x dvar A2 B2 rho2 delta2 e xi _ (comp_shift tau a) t1
                 Gs G2 Rx (creg_shift _ _ Ra) R2 T2 Hb Ht2').
Qed.
