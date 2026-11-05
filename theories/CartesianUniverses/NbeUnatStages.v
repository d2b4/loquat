(** Natural codes in C4's completeness model from their readings stage
    by stage, for reflection and gluing at a universe (NbeReflectU.v):
    a computation whose shift at each stage where it reads a code has
    natural codes, and a computation glued, stage by stage, to the
    shifts of one with natural codes. Part (n3d8e2) of C4's Norm
    (docs/plans/c4-norm.md), where [urel] asks [unat] (NbePer.v) of
    both sides. Part (n3d8g7c4a2b1c2b2) adds the clause at a stage
    where a code turns neutral: the glued computation is related at
    the universe to the one it is glued to ([glue_univ]), so
    [TEl (var 0)] moves between them by NbeElUniv.v's [teq_el_univ].
    Part (n3d8g7c4a2b2) states the clauses after one stage apart
    ([unat_shift_at]), for NbeGlueCodes.v.

    Source: Written here. C3 (CartesianCircle) has no universes; the
    statements follow the hypotheses of C4's [crefl_at] and
    [cglue_at] at a universe (NbeReflect.v, NbeReflectU.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbePerShift, CartesianUniverses.NbeCofLevels,
    CartesianUniverses.NbeAgree, CartesianUniverses.NbeRenLaws,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.NbeElUniv,
    CartesianInterval.Stages.

    License: MIT. *)

From Loquat.CartesianInterval Require Import Stages.
From Loquat.CartesianUniverses Require Import NbeAgree NbeCofLevels NbeRenLaws NbeSubstWk NbeElUniv.
From Loquat.CartesianUniverses Require Export NbePerShift.

(** * Natural codes from every shift *)

(** The codes [c] reads after a stage [σ] where it reads a code, where
    its shift by [σ] has natural codes: those of the shift at the
    identity stage and at [s]. *)
Lemma unat_shift_at j c sigma : creg c -> unat (teq j) (comp_shift sigma c) ->
  forall A1 d1, ccode c sigma A1 d1 ->
  (forall xi s A2 d2, ccode c (dcomp s sigma) A2 d2 ->
     exists R, teq j A2 (cenv_ren xi (ccode_env c (dcomp s sigma))) d2
       A1 (cenv_ren xi (cenv_shift s (ccode_env c sigma))) (dcomp s d1) R) /\
  (forall xi s e, ccne c (dcomp s sigma) e ->
     exists R, teq j (TEl (var 0)) (fun _ => cren xi (comp_shift (dcomp s sigma) c)) dvar
       A1 (cenv_ren xi (cenv_shift s (ccode_env c sigma))) (dcomp s d1) R).
Proof.
  intros C (_ & N & Q & _) A1 d1 K1; split.
  - intros xi s A2 d2 K2.
    destruct (ccode_stage_seq _ _ _ _ _ C (seq_sym _ _ (dcomp_id_l sigma)) K1) as (e1 & H1 & S1).
    destruct (ccode_stage_seq _ _ _ _ _ C
                (seq_sym _ _ (dcomp_seq _ _ _ _ (dcomp_id_r s) (seq_refl sigma))) K2) as (e2 & H2 & S2).
    destruct (N xi dvar s _ _ _ _ H1 H2) as (R & D); exists R.
    exact (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D
             (cereg_ren xi _ (cereg_code _ _ (creg_shift sigma _ C)))
             (cereg_ren xi _ (cereg_shift s _ (cereg_code _ _ (creg_shift sigma _ C)))))
             _ _ _ _ (cereg_ren xi _ (cereg_code _ _ C)) (cereg_ren xi _ (cereg_shift s _ (cereg_code _ _ C)))
             (ceenv_ren _ _ _ (ceenv_code_seq c _ _ C (dcomp_seq _ _ _ _ (dcomp_id_r s) (seq_refl sigma))))
             (seq_sym _ _ S2)
             (ceenv_ren _ _ _ (ceenv_shift s _ _ (ceenv_code_seq c _ _ C (dcomp_id_l sigma))))
             (dcomp_seq _ _ _ _ (seq_refl s) (seq_sym _ _ S1))).
  - intros xi s y Ky.
    destruct (ccode_stage_seq _ _ _ _ _ C (seq_sym _ _ (dcomp_id_l sigma)) K1) as (e1 & H1 & S1).
    assert (Ky2 : ccne (comp_shift sigma c) (dcomp s dvar) y)
      by exact (ccne_seq _ _ _ _ C (seq_sym _ _ (dcomp_seq _ _ _ _ (dcomp_id_r s) (seq_refl sigma))) Ky).
    destruct (Q xi dvar s _ _ _ H1 Ky2) as (R & D); exists R.
    exact (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D
             (fun _ => creg_ren xi _ (creg_shift _ _ (creg_shift sigma _ C)))
             (cereg_ren xi _ (cereg_shift s _ (cereg_code _ _ (creg_shift sigma _ C)))))
             _ _ _ _ (fun _ => creg_ren xi _ (creg_shift _ _ C)) (cereg_ren xi _ (cereg_shift s _ (cereg_code _ _ C)))
             (fun _ => comp_eq_ren _ _ _ (comp_eq_trans _ _ _ (comp_eq_shift_comp _ _ _ C)
                (comp_eq_shift_seq _ _ _ C (dcomp_seq _ _ _ _ (dcomp_id_r s) (seq_refl sigma)))))
             (seq_refl _)
             (ceenv_ren _ _ _ (ceenv_shift s _ _ (ceenv_code_seq c _ _ C (dcomp_id_l sigma))))
             (dcomp_seq _ _ _ _ (seq_refl s) (seq_sym _ _ S1))).
Qed.

(** A computation whose shift at each stage where it reads a code has
    natural codes has natural codes: the codes at [σ] and [s ∘ σ] are
    those of the shift by [σ] at the identity stage and at [s]. *)
Lemma unat_stages j c : creg c ->
  (forall sigma A delta, ccode c sigma A delta -> unat (teq j) (comp_shift sigma c)) ->
  unat (teq j) c.
Proof.
  intros C H; split; [| split; [| split]].
  4:{ intros sigma A1 d1 K; destruct (H _ _ _ K) as (_ & _ & _ & Hh).
      destruct (ccode_stage_seq _ _ _ _ _ C (seq_sym _ _ (dcomp_id_l sigma)) K) as (d2 & K2 & S).
      apply (chead_seq _ d2); [first [exact S | exact (seq_sym _ _ S)] | exact (Hh dvar A1 d2 K2)]. }
  - intros sigma A1 d1 K s; destruct (H _ _ _ K) as (P & _).
    destruct (ccode_stage_seq _ _ _ _ _ C (seq_sym _ _ (dcomp_id_l sigma)) K) as (d2 & K2 & _).
    exact (cread_seq _ _ _ C (dcomp_seq _ _ _ _ (dcomp_id_r s) (seq_refl sigma)) (P dvar A1 d2 K2 s)).
  - intros xi sigma s A1 d1 A2 d2 K1 K2; exact (proj1 (unat_shift_at j c sigma C (H _ _ _ K1) A1 d1 K1) xi s A2 d2 K2).
  - intros xi sigma s A1 d1 y K1 Ky; exact (proj2 (unat_shift_at j c sigma C (H _ _ _ K1) A1 d1 K1) xi s y Ky).
Qed.

(** * Natural codes across gluing *)

(** A computation cofinal with another reads its codes. *)
Lemma ccode_rcof c sigma x tau A delta : rcof (fun m => c m sigma) (fun m => x m tau) ->
  ccode c sigma A delta -> exists delta', ccode x tau A delta' /\ seq delta delta'.
Proof.
  intros Q (m & r & E); destruct (proj1 Q m) as (m' & L); rewrite E in L.
  destruct (rle_code_inv _ _ _ _ L) as (r' & d2 & E' & S).
  exists d2; split; [exists m', r'; exact E' | exact S].
Qed.

(** It reads its neutral codes. *)
Lemma ccne_rcof c sigma x tau e : rcof (fun m => c m sigma) (fun m => x m tau) ->
  ccne c sigma e -> ccne x tau e.
Proof. intros Q (m & E); destruct (proj1 Q m) as (m' & L); rewrite E in L; exists m'; exact L. Qed.

(** The codes [d] reads at [σ] are those its shift by [σ] reads at the
    identity stage. *)
Lemma ccode_shift_id d sigma A delta : creg d -> ccode (comp_shift sigma d) dvar A delta ->
  exists delta', ccode d sigma A delta' /\ seq delta delta'.
Proof. intros C K; exact (ccode_stage_seq _ _ _ _ _ C (dcomp_id_l sigma) K). Qed.

Lemma ccode_id_shift d sigma A delta : creg d -> ccode d sigma A delta ->
  exists delta', ccode (comp_shift sigma d) dvar A delta' /\ seq delta delta'.
Proof. intros C K; exact (ccode_stage_seq _ _ _ _ _ C (seq_sym _ _ (dcomp_id_l sigma)) K). Qed.

(** Where [c] at [σ] is cofinal with [x] at the identity stage, and [x]
    is related at a universe to the shift of [d] by [σ], the decodings
    of the codes [c] and [d] read at [σ] are equal, under every
    renaming. *)
Lemma glue_teq j c sigma x d A delta B f xi : creg c -> creg x -> creg d ->
  univ_rel (teq j) x (comp_shift sigma d) -> rcof (fun m => c m sigma) (fun m => x m dvar) ->
  ccode c sigma A delta -> ccode d sigma B f ->
  exists R, teq j A (cenv_ren xi (ccode_env c sigma)) delta B (cenv_ren xi (ccode_env d sigma)) f R.
Proof.
  intros Cc Cx Cd (_ & _ & U) Q Kc Kd.
  destruct (ccode_rcof _ _ _ _ _ _ Q Kc) as (a1 & Kx & Sa).
  destruct (U xi dvar) as [(e & He & He') | (A0 & a0 & B0 & b0 & R & Hx & Hd & D)];
    [destruct (ccne_ccode _ _ _ _ _ (creg_mono _ Cx) He Kx) |].
  destruct (ccode_unique _ _ _ _ _ _ (creg_mono _ Cx) Hx Kx) as (-> & S0).
  destruct (ccode_shift_id _ _ _ _ Cd Hd) as (b1 & Kd1 & Sb).
  destruct (ccode_unique _ _ _ _ _ _ (creg_mono _ Cd) Kd1 Kd) as (-> & Sb1).
  exists R.
  pose proof (cereg_ren xi _ (cereg_code _ dvar Cx)) as Gx.
  pose proof (cereg_ren xi _ (cereg_code _ dvar (creg_shift sigma _ Cd))) as Gd.
  pose proof (cereg_ren xi _ (cereg_code _ sigma Cc)) as Gc.
  pose proof (cereg_ren xi _ (cereg_code _ sigma Cd)) as Gd1.
  pose proof (proj1 (teq_cof_lvl _ _ _ _ _ _ _ _ D Gx Gd) _ _ Gc Gd
                (cenv_cof_ren _ _ _ (rcof_cenv (fun m => x m dvar) (fun m => c m sigma) (rcof_sym _ _ Q)))
                (conj (cenv_le_refl _) (cenv_le_refl _))) as D1.
  exact (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D1 Gc Gd) _ _ _ _ Gc Gd1 (ceenv_refl _)
           (seq_trans _ _ _ S0 (seq_sym _ _ Sa))
           (ceenv_ren _ _ _ (ceenv_code_seq d _ _ Cd (dcomp_id_l sigma))) (seq_trans _ _ _ Sb Sb1)).
Qed.

(** A computation that agrees at each stage [σ] with one related at a
    universe to the shift of [d] by [σ] is related to [d] there. *)
Lemma glue_univ j c d : creg c -> creg d ->
  (forall sigma, exists x, creg x /\ univ_rel (teq j) x (comp_shift sigma d) /\
     (rcof (fun m => c m sigma) (fun m => x m dvar) \/ exists e, ccne c sigma e /\ ccne x dvar e)) ->
  univ_rel (teq j) c d.
Proof.
  intros Cc Cd H; split; [exact Cc | split; [exact Cd |]]; intros xi sigma.
  destruct (H sigma) as (x & Cx & U & Q).
  destruct (proj2 (proj2 U) xi dvar) as [(e & Hx & Hd) | (A0 & a0 & B0 & b0 & R & Hx & Hd & _)].
  - left; exists e; split; [| exact (ccne_seq _ _ _ _ Cd (dcomp_id_l sigma) Hd)].
    destruct Q as [Q | (e' & Hc & Hx')]; [exact (ccne_rcof _ _ _ _ _ (rcof_sym _ _ Q) Hx) |].
    rewrite (ccne_unique _ _ _ _ (creg_mono _ Cx) Hx Hx'); exact Hc.
  - destruct Q as [Q | (e' & _ & Hx')]; [| destruct (ccne_ccode _ _ _ _ _ (creg_mono _ Cx) Hx' Hx)].
    destruct (ccode_rcof _ _ _ _ _ _ (rcof_sym _ _ Q) Hx) as (a1 & Kc & _).
    destruct (ccode_shift_id _ _ _ _ Cd Hd) as (b1 & Kd & _).
    destruct (glue_teq _ _ _ _ _ _ _ _ _ xi Cc Cx Cd U Q Kc Kd) as (R' & D).
    right; exists A0, a1, B0, b1, R'; split; [exact Kc | split; [exact Kd | exact D]].
Qed.

(** A computation that at each stage reads a neutral code, or agrees
    cofinally with one whose codes are at their heads read at the
    identity stage, has its codes at their heads. *)
Lemma cheads_glue c : creg c ->
  (forall sigma, exists x, cheads x /\
     (rcof (fun m => c m sigma) (fun m => x m dvar) \/ exists e, ccne c sigma e)) ->
  cheads c.
Proof.
  intros Cc H sigma A1 d1 K; destruct (H sigma) as (x & Hx & [Q | (e & He)]);
    [| destruct (ccne_ccode _ _ _ _ _ (creg_mono _ Cc) He K)].
  destruct (ccode_rcof _ _ _ _ _ _ Q K) as (d2 & K2 & S).
  exact (chead_seq _ _ _ (seq_sym _ _ S) (Hx _ _ _ K2)).
Qed.

(** A computation that agrees at each stage [σ] with one related at a
    universe to the shift of [d] by [σ], where [d] has natural codes,
    has natural codes: a code it reads at [σ] is one [d] reads there,
    which persists, and is read again at later stages through the
    computation agreeing there; and its decodings at [σ] and [s ∘ σ]
    are equal through [d]'s, the one at [σ] shifted by [s]. *)
Lemma unat_glue j c d : creg c -> creg d -> unat (teq j) d ->
  (forall sigma, exists x, creg x /\ univ_rel (teq j) x (comp_shift sigma d) /\
     (rcof (fun m => c m sigma) (fun m => x m dvar) \/ exists e, ccne c sigma e /\ ccne x dvar e)) ->
  cheads c -> unat (teq j) c.
Proof.
  intros Cc Cd (Pd & Nd & Qd & _) H Hh; pose proof (glue_univ j c d Cc Cd H) as Ucd.
  (* A code [c] reads is one [d] reads, where they agree cofinally. *)
  assert (Fw : forall sigma A delta, ccode c sigma A delta ->
            (exists x, creg x /\ univ_rel (teq j) x (comp_shift sigma d) /\
               rcof (fun m => c m sigma) (fun m => x m dvar)) /\
            exists B f, ccode d sigma B f).
  { intros sigma A delta K; destruct (H sigma) as (x & Cx & U & [Q | (e & He & _)]);
      [| destruct (ccne_ccode _ _ _ _ _ (creg_mono _ Cc) He K)].
    split; [exists x; split; [exact Cx | split; assumption] |].
    destruct (ccode_rcof _ _ _ _ _ _ Q K) as (a1 & Kx & _).
    destruct (proj2 (proj2 U) (fun n => n) dvar) as [(e & He & _) | (A0 & a0 & B0 & b0 & R & _ & Hd & _)];
      [destruct (ccne_ccode _ _ _ _ _ (creg_mono _ Cx) He Kx) |].
    destruct (ccode_shift_id _ _ _ _ Cd Hd) as (b1 & Kd & _); exists B0, b1; exact Kd. }
  (* A code [d] reads is one [c] reads. *)
  assert (Bw : forall sigma B f, ccode d sigma B f -> exists A delta, ccode c sigma A delta).
  { intros sigma B f K; destruct (ccode_id_shift _ _ _ _ Cd K) as (f1 & K1 & _).
    destruct (H sigma) as (x & Cx & (_ & _ & U) & Q).
    destruct (U (fun n => n) dvar) as [(e & _ & He) | (A0 & a0 & B0 & b0 & R & Hx & _ & _)];
      [destruct (ccne_ccode _ _ _ _ _ (creg_mono _ (creg_shift sigma _ Cd)) He K1) |].
    destruct Q as [Q | (e & _ & He)]; [| destruct (ccne_ccode _ _ _ _ _ (creg_mono _ Cx) He Hx)].
    destruct (ccode_rcof _ _ _ _ _ _ (rcof_sym _ _ Q) Hx) as (a1 & Kc & _); exists A0, a1; exact Kc. }
  split; [| split; [| split; [| exact Hh]]].
  - intros sigma A1 d1 K s; destruct (Fw _ _ _ K) as (_ & B & f & Kd).
    exact (univ_cread_r _ _ _ _ Ucd (Pd _ _ _ Kd s)).
  - intros xi sigma s A1 d1 A2 d2 K1 K2.
    destruct (Fw _ _ _ K1) as ((x1 & Cx1 & U1 & Q1) & B1 & f1 & Kd1).
    destruct (Fw _ _ _ K2) as ((x2 & Cx2 & U2 & Q2) & B2 & f2 & Kd2).
    destruct (glue_teq _ _ _ _ _ _ _ _ _ xi Cc Cx1 Cd U1 Q1 K1 Kd1) as (R1 & E1).
    destruct (glue_teq _ _ _ _ _ _ _ _ _ xi Cc Cx2 Cd U2 Q2 K2 Kd2) as (R2 & E2).
    destruct (Nd xi _ _ _ _ _ _ Kd1 Kd2) as (R3 & E3).
    pose proof (cereg_ren xi _ (cereg_code _ sigma Cc)) as Gc.
    pose proof (cereg_ren xi _ (cereg_code _ sigma Cd)) as Gd.
    destruct (teq_shift j (uels j) (fun i _ => uels_creg j i) (fun i Hi => proj1 (uels_laws j i Hi))
                (fun i Hi => proj2 (uels_laws j i Hi)) (fun i _ => uels_shift j i)
                _ _ _ _ _ _ _ E1 Gc Gd s) as (R1' & E1s & _).
    assert (E1r : teq j A1 (cenv_ren xi (cenv_shift s (ccode_env c sigma))) (dcomp s d1)
                    B1 (cenv_ren xi (cenv_shift s (ccode_env d sigma))) (dcomp s f1) R1') by exact E1s.
    pose proof (fun e => cenv_mono_ren xi _ (cenv_mono_code _ e (creg_mono _ Cc))) as Mc.
    pose proof (fun e => cenv_mono_ren xi _ (cenv_mono_code _ e (creg_mono _ Cd))) as Md.
    pose proof (fun e => cenv_mono_ren xi _ (cenv_mono_shift s _ (cenv_mono_code _ e (creg_mono _ Cc)))) as Msc.
    pose proof (fun e => cenv_mono_ren xi _ (cenv_mono_shift s _ (cenv_mono_code _ e (creg_mono _ Cd)))) as Msd.
    exists R2.
    exact (teq_trans_lvl _ _ _ _ _ _ _ _ E2 (Mc _) (Md _) _ _ _ _
             (teq_trans_lvl _ _ _ _ _ _ _ _ E3 (Md _) (Msd _) _ _ _ _
                (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ E1r (Msc _) (Msd _))) (Msc _))
             (Msc _)).
  - intros xi sigma s A1 d1 y K1 Ky.
    destruct (Fw _ _ _ K1) as ((x1 & Cx1 & U1 & Q1) & B1 & f1 & Kd1).
    destruct (Pd _ _ _ Kd1 s) as [(B2 & f2 & Kd2) | (z & Kz)];
      [destruct (Bw _ _ _ Kd2) as (A2 & d2 & K2); destruct (ccne_ccode _ _ _ _ _ (creg_mono _ Cc) Ky K2) |].
    destruct (Qd xi _ _ _ _ _ Kd1 Kz) as (R3 & E3).
    destruct (glue_teq _ _ _ _ _ _ _ _ _ xi Cc Cx1 Cd U1 Q1 K1 Kd1) as (R1 & E1).
    pose proof (cereg_ren xi _ (cereg_code _ sigma Cc)) as Gc.
    pose proof (cereg_ren xi _ (cereg_code _ sigma Cd)) as Gd.
    destruct (teq_shift j (uels j) (fun i _ => uels_creg j i) (fun i Hi => proj1 (uels_laws j i Hi))
                (fun i Hi => proj2 (uels_laws j i Hi)) (fun i _ => uels_shift j i)
                _ _ _ _ _ _ _ E1 Gc Gd s) as (R1' & E1s & _).
    assert (E1r : teq j A1 (cenv_ren xi (cenv_shift s (ccode_env c sigma))) (dcomp s d1)
                    B1 (cenv_ren xi (cenv_shift s (ccode_env d sigma))) (dcomp s f1) R1') by exact E1s.
    pose proof (cereg_ren xi _ (cereg_shift s _ (cereg_code _ sigma Cc))) as Gsc.
    pose proof (cereg_ren xi _ (cereg_shift s _ (cereg_code _ sigma Cd))) as Gsd.
    assert (Gec : cereg (fun _ : nat => cren xi (comp_shift (dcomp s sigma) c)))
      by exact (fun _ => creg_ren _ _ (creg_shift _ _ Cc)).
    assert (Ged : cereg (fun _ : nat => cren xi (comp_shift (dcomp s sigma) d)))
      by exact (fun _ => creg_ren _ _ (creg_shift _ _ Cd)).
    (* [TEl (var 0)] moves from [d]'s side to [c]'s, related at the universe. *)
    assert (Uv : univ_rel (teq j) (ceval (var 0) (fun _ => cren xi (comp_shift (dcomp s sigma) c)) dvar)
                   (ceval (var 0) (fun _ => cren xi (comp_shift (dcomp s sigma) d)) dvar))
      by exact (univ_rel_cof j (uels_cof j) _ _ _ _ (univ_rel_ren j xi _ _ (univ_rel_shift _ (dcomp s sigma) _ _ Ucd))
                  (ccof_sym _ _ (ccof_var 0 _ dvar Gec)) (ccof_sym _ _ (ccof_var 0 _ dvar Ged))
                  (creg_eval _ _ _ Gec) (creg_eval _ _ _ Ged)).
    pose proof (teq_el_univ j _ _ _ _ _ _ _ E3 Ged Gsd (var 0) _ dvar Gec Uv
                  (cheads_cle _ _ (proj1 (ccof_var 0 _ dvar Gec)) (proj2 (cheads_ren _ _) (cheads_shift _ _ Hh))))
      as E4.
    exists R3.
    exact (teq_trans_lvl _ _ _ _ _ _ _ _ E4 (cereg_mono _ Gec) (cereg_mono _ Gsd) _ _ _ _
             (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ E1r (cereg_mono _ Gsc) (cereg_mono _ Gsd)))
             (cereg_mono _ Gsc)).
Qed.
