(** The laws of C4's equality of type closures at every level
    (NbePer.v): the relations at the universes ([uels]) are PERs and
    hold of regular computations pointwise equal to related ones, by
    induction on the level, so that symmetry, transitivity and
    extensionality hold of [teq] at every level. Part (n3d4e) of C4's
    Norm (docs/plans/c4-norm.md).
    Part (n3d8e2) adds that the codes of each side persist and are
    natural ([unat]) at equal computations ([unat_cext]), and part
    (n3d8h1b) that the Kan clause at the decodings of NbeKanClause.v
    does too ([ukel_cext]), which part (n3d8h1c3) puts in the relation
    at a universe.

    Source: Written here, following McTT,
    theories/Core/Semantic/PER/Lemmas.v at commit 2643df3 (MIT), whose
    [per_univ_elem_sym] and [per_univ_elem_trans] are proved by one
    induction ([per_univ_elem_ind]) whose case at a universe uses the
    laws at the level below. Departures: C4's [uels] is a fixpoint on
    the level (NbePer.v), so the laws at the universes come by
    induction on the level, from the laws of [teq_] given those below
    the level (NbePerSym.v, NbePerTransitivity.v and NbePerExt.v); and
    the codes that one computation reads at two fuels decode alike only
    up to pointwise equal stages ([ccode_unique]), so transitivity at a
    universe moves a derivation along them by extensionality.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbePerExt, CartesianUniverses.NbePerTransitivity,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Export NbePerExt NbePerTransitivity.

(** A computation monotone in the fuel reads at a stage codes of one
    decoding, at pointwise equal stages. *)
Lemma ccode_unique c sigma A delta A' delta' : cmono c ->
  ccode c sigma A delta -> ccode c sigma A' delta' -> A = A' /\ seq delta delta'.
Proof.
  intros M (m & r & H) (m' & r' & H').
  destruct (Nat.le_ge_cases m m') as [L | L]; pose proof (M _ _ L sigma) as Q; rewrite H, H' in Q;
    destruct (rle_code_inv _ _ _ _ Q) as (r2 & d2 & E & S); injection E; intros; subst;
    split; [reflexivity | assumption | reflexivity | apply seq_sym; assumption].
Qed.

(** * Reading back at a universe *)

(** A computation below a monotone one reads back at a universe as it
    does. *)
Lemma urb_le j c d t : cmono d -> cle c d -> urb j c t -> urb j d t.
Proof.
  intros Md Hcd (m & H); destruct (Hcd m) as (m' & L); exists (Nat.max m m').
  apply (readback_le m (Nat.max m m') (TU j) (fun _ => vbot) (fun _ => vbot) dvar dvar (c m) (d (Nat.max m m')) t);
    [lia | apply env_le_refl | apply seq_refl | | exact H].
  intros s; eapply rle_trans; [apply L | apply Md; lia].
Qed.

Lemma urb_eq j c d t : cmono d -> comp_eq c d -> urb j c t -> urb j d t.
Proof. intros Md E; apply (urb_le _ _ _ _ Md); intros m; exists m; intros s; apply (proj1 (E m s)). Qed.

(** A reading at a universe holds at the environment shifted by the
    identity stage. *)
Lemma urb_shift_dvar l t rho delta n : cereg rho -> urb l (ceval t rho delta) n ->
  urb l (ceval t (cenv_shift dvar rho) (dcomp dvar delta)) n.
Proof.
  intros G; apply urb_eq; [apply cmono_eval, cereg_mono, cereg_shift, G |].
  apply comp_eq_eval; [exact (ceenv_sym _ _ (ceenv_shift_dvar _ G)) | exact (seq_sym _ _ (dcomp_id_l _))].
Qed.

(** A monotone computation reads back at a universe to one term. *)
Lemma urb_unique j c t t' : cmono c -> urb j c t -> urb j c t' -> t = t'.
Proof.
  intros M (m & H) (m' & H').
  apply (readback_le m (Nat.max m m') (TU j) (fun _ => vbot) (fun _ => vbot) dvar dvar (c m) (c (Nat.max m m')) t) in H;
    [| lia | apply env_le_refl | apply seq_refl | apply M; lia].
  apply (readback_le m' (Nat.max m m') (TU j) (fun _ => vbot) (fun _ => vbot) dvar dvar (c m') (c (Nat.max m m')) t') in H';
    [| lia | apply env_le_refl | apply seq_refl | apply M; lia].
  congruence.
Qed.

Lemma cmono_at xi sigma c : creg c -> cmono (cren xi (comp_shift sigma c)).
Proof. intros C; apply creg_mono, creg_ren, creg_shift, C. Qed.

(** * The relation at a universe *)

Section Univ.

Variable l : nat.

Hypothesis U_per : forall j, j < l -> per (uels l j).
Hypothesis U_ext : forall j, j < l -> cext (uels l j).

Let U_creg : forall j, j < l -> forall c c', uels l j c c' -> creg c /\ creg c' :=
  fun j _ => uels_creg l j.

Lemma univ_rel_per : per (univ_rel (teq l)).
Proof.
  split.
  - intros c c' (Cc & Cc' & H); split; [exact Cc' | split; [exact Cc |]]; intros xi sigma.
    destruct (H xi sigma) as [(e & He & He') | (A & d & A' & d' & R & Hc & Hc' & D)].
    + left; exists e; split; assumption.
    + right; exists A', d', A, d, R; split; [exact Hc' | split; [exact Hc |]].
      exact (proj1 (teq_sym l (uels l) U_creg U_per _ _ _ _ _ _ _ D
        (cenv_mono_ren _ _ (cenv_mono_code _ _ (creg_mono _ Cc)))
        (cenv_mono_ren _ _ (cenv_mono_code _ _ (creg_mono _ Cc'))))).
  - intros c c' c'' (Cc & Cc' & H) (_ & Cc'' & H'); split; [exact Cc | split; [exact Cc'' |]]; intros xi sigma.
    destruct (H xi sigma) as [(e & He & He') | (A & d & A' & d' & R & Hc & Hc' & D)],
      (H' xi sigma) as [(e2 & He2 & He2') | (A2 & d2 & A2' & d2' & R2 & Hc2 & Hc2' & D2)].
    + left; exists e; split; [exact He |].
      rewrite (ccne_unique _ _ _ _ (creg_mono _ Cc') He' He2); exact He2'.
    + destruct (ccne_ccode _ _ _ _ _ (creg_mono _ Cc') He' Hc2).
    + destruct (ccne_ccode _ _ _ _ _ (creg_mono _ Cc') He2 Hc').
    + destruct (ccode_unique _ _ _ _ _ _ (creg_mono _ Cc') Hc' Hc2) as [<- S].
      right; exists A, d, A2', d2', R; split; [exact Hc | split; [exact Hc2' |]].
      (* The second derivation, moved to the stage of the first's right
         closure. *)
      assert (D3 : teq l A' (cenv_ren xi (ccode_env c' sigma)) d'
                     A2' (cenv_ren xi (ccode_env c'' sigma)) d2' R2)
        by (apply (proj1 (teq_ext l (uels l) U_creg U_ext _ _ _ _ _ _ _ D2
                            (cereg_ren _ _ (cereg_code _ _ Cc')) (cereg_ren _ _ (cereg_code _ _ Cc''))));
            [apply cereg_ren, cereg_code, Cc' | apply cereg_ren, cereg_code, Cc'' | apply ceenv_refl
            | apply seq_sym, S | apply ceenv_refl | apply seq_refl]).
      exact (teq_trans l (uels l) U_creg U_per _ _ _ _ _ _ _ D
        (cenv_mono_ren _ _ (cenv_mono_code _ _ (creg_mono _ Cc)))
        (cenv_mono_ren _ _ (cenv_mono_code _ _ (creg_mono _ Cc'))) _ _ _ _ D3
        (cenv_mono_ren _ _ (cenv_mono_code _ _ (creg_mono _ Cc'')))).
Qed.

Lemma univ_rel_cext : cext (univ_rel (teq l)).
Proof.
  intros c c' d d' (Cc & Cc' & H) Ec Ec' Rd Rd'; split; [exact Rd | split; [exact Rd' |]]; intros xi sigma.
  destruct (H xi sigma) as [(e & He & He') | (A & d1 & A' & d1' & R & Hc & Hc' & D)].
  - left; exists e; split; [exact (ccne_ext _ _ _ _ Ec He) | exact (ccne_ext _ _ _ _ Ec' He')].
  - destruct (ccode_ext _ _ _ _ _ Ec Hc) as (d2 & Hd & S), (ccode_ext _ _ _ _ _ Ec' Hc') as (d2' & Hd' & S').
    right; exists A, d2, A', d2', R; split; [exact Hd | split; [exact Hd' |]].
    apply (proj1 (teq_ext l (uels l) U_creg U_ext _ _ _ _ _ _ _ D
                    (cereg_ren _ _ (cereg_code _ _ Cc)) (cereg_ren _ _ (cereg_code _ _ Cc'))));
      [apply cereg_ren, cereg_code, Rd | apply cereg_ren, cereg_code, Rd' | apply ceenv_ren, ceenv_code, Ec
      | exact S | apply ceenv_ren, ceenv_code, Ec' | exact S'].
Qed.

(** The codes of a computation persist and are natural at an equal
    computation, which reads them at pointwise equal stages, with their
    decodings moved by [teq_ext]. *)
Lemma unat_cext c d : creg c -> creg d -> comp_eq c d -> unat (teq l) c -> unat (teq l) d.
Proof.
  intros Cc Cd E (P & N & Q & Hh); split; [| split; [| split; [| exact (cheads_ext _ _ (comp_eq_sym _ _ E) Hh)]]].
  - intros sigma A1 d1 K s.
    destruct (ccode_ext _ _ _ _ _ (comp_eq_sym _ _ E) K) as (d2 & K2 & _).
    exact (cread_ext _ _ _ E (P _ _ _ K2 s)).
  - intros xi sigma s A1 d1 A2 d2 K1 K2.
    destruct (ccode_ext _ _ _ _ _ (comp_eq_sym _ _ E) K1) as (e1 & H1 & S1).
    destruct (ccode_ext _ _ _ _ _ (comp_eq_sym _ _ E) K2) as (e2 & H2 & S2).
    destruct (N xi _ _ _ _ _ _ H1 H2) as (R & D); exists R.
    pose proof (cereg_code _ (dcomp s sigma) Cc) as G; pose proof (cereg_code _ sigma Cc) as G'.
    pose proof (cereg_code _ (dcomp s sigma) Cd) as G1; pose proof (cereg_code _ sigma Cd) as G1'.
    apply (proj1 (teq_ext l (uels l) U_creg U_ext _ _ _ _ _ _ _ D ltac:(reg) ltac:(reg)));
      [reg | reg | apply ceenv_ren, ceenv_code, E | apply seq_sym, S2
      | apply ceenv_ren, ceenv_shift, ceenv_code, E | apply dcomp_seq; [apply seq_refl | apply seq_sym, S1]].
  - intros xi sigma s A1 d1 e K1 Ke.
    destruct (ccode_ext _ _ _ _ _ (comp_eq_sym _ _ E) K1) as (e1 & H1 & S1).
    destruct (Q xi _ _ _ _ _ H1 (ccne_ext _ _ _ _ (comp_eq_sym _ _ E) Ke)) as (R & D); exists R.
    pose proof (cereg_code _ sigma Cc) as G'; pose proof (cereg_code _ sigma Cd) as G1'.
    apply (proj1 (teq_ext l (uels l) U_creg U_ext _ _ _ _ _ _ _ D
                    (fun _ => creg_ren _ _ (creg_shift _ _ Cc)) ltac:(reg)));
      [exact (fun _ => creg_ren _ _ (creg_shift _ _ Cd)) | reg
      | exact (fun _ => comp_eq_ren _ _ _ (comp_eq_shift _ _ _ E)) | apply seq_refl
      | apply ceenv_ren, ceenv_shift, ceenv_code, E | apply dcomp_seq; [apply seq_refl | apply seq_sym, S1]].
Qed.

(** The clause at the decodings of a regular computation holds at an
    equal one, which reads the same codes at pointwise equal stages,
    with pointwise equal environments. *)
Lemma ucl_ext E c d : creg c -> creg d -> comp_eq c d -> ucl E c -> ucl E d.
Proof.
  intros Cc Cd Q K A1 d1 H A rho delta S.
  destruct (ccode_ext _ _ _ _ _ (comp_eq_sym _ _ Q) H) as (d2 & H2 & E2).
  apply (K _ _ H2), (clsame_trans _ _ _ _ _ _ _ _ _ (clsame_eq _ _ _ _ _ (cereg_code _ _ Cc)
    (cereg_code _ _ Cd) (ceenv_code _ _ _ Q) (seq_sym _ _ E2)) S).
Qed.

Lemma ukel_cext E c d : creg c -> creg d -> comp_eq c d -> ukel E c -> ukel E d.
Proof.
  intros Cc Cd Q K xi s; apply (ucl_ext _ _ _ (creg_ren _ _ (creg_shift _ _ Cc))
    (creg_ren _ _ (creg_shift _ _ Cd)) (comp_eq_ren _ _ _ (comp_eq_shift _ _ _ Q)) (K xi s)).
Qed.

(** Codes that read back alike as well, and whose codes persist and are
    natural. *)
Lemma urel_per : per (urel l (teq l)).
Proof.
  destruct univ_rel_per as (Sy & Tr); split.
  - intros c c' (H & B & Nc & Nc' & K); split; [exact (Sy _ _ H) |]; split;
      [| split; [assumption | split; [assumption | destruct K; split; assumption]]].
    intros xi sigma; destruct (B xi sigma) as (t & Ht & Ht'); exists t; split; assumption.
  - intros c c' c'' (H & B & Nc & _ & K) (H' & B' & _ & Nc'' & K'); split; [exact (Tr _ _ _ H H') |].
    split; [| split; [assumption | split; [assumption |]]];
      [| split; [exact (proj1 K) | exact (proj2 K')]]; intros xi sigma.
    destruct (B xi sigma) as (t & Ht & Ht'), (B' xi sigma) as (t2 & Ht2 & Ht2').
    destruct H as (_ & Cc' & _).
    pose proof (urb_unique _ _ _ _ (cmono_at xi sigma _ Cc') Ht' Ht2) as <-.
    exists t; split; assumption.
Qed.

Lemma urel_cext : cext (urel l (teq l)).
Proof.
  intros c c' d d' (H & B & Nc & Nc' & K) Ec Ec' Rd Rd'; split; [exact (univ_rel_cext _ _ _ _ H Ec Ec' Rd Rd') |].
  split; [| split; [exact (unat_cext _ _ (proj1 H) Rd Ec Nc) | split; [exact (unat_cext _ _ (proj1 (proj2 H)) Rd' Ec' Nc') |]]].
  2:{ split; [exact (ukel_cext _ _ _ (proj1 H) Rd Ec (proj1 K)) | exact (ukel_cext _ _ _ (proj1 (proj2 H)) Rd' Ec' (proj2 K))]. }
  intros xi sigma; destruct (B xi sigma) as (t & Ht & Ht'); exists t; split;
    [exact (urb_eq _ _ _ _ (cmono_at xi sigma _ Rd) (comp_eq_ren _ _ _ (comp_eq_shift _ _ _ Ec)) Ht)
    | exact (urb_eq _ _ _ _ (cmono_at xi sigma _ Rd') (comp_eq_ren _ _ _ (comp_eq_shift _ _ _ Ec')) Ht')].
Qed.

End Univ.

(** * At every level *)

Theorem uels_laws l j : j < l -> per (uels l j) /\ cext (uels l j).
Proof.
  revert j; induction l as [| l IH]; intros j Hj; [lia |].
  cbn [uels]; destruct (Nat.eqb_spec j l) as [-> | Hne].
  - split; [apply urel_per | apply urel_cext]; intros i Hi; apply IH, Hi.
  - apply IH; lia.
Qed.

Corollary teq_sym_lvl l A rho delta A' rho' delta' R :
  teq l A rho delta A' rho' delta' R -> cenv_mono rho -> cenv_mono rho' ->
  teq l A' rho' delta' A rho delta R /\ per R.
Proof. apply teq_sym; [intros j _; apply uels_creg | intros j Hj; apply (uels_laws l j Hj)]. Qed.

Corollary teq_trans_lvl l A rho delta A' rho' delta' R :
  teq l A rho delta A' rho' delta' R -> cenv_mono rho -> cenv_mono rho' ->
  forall A'' rho'' delta'' R', teq l A' rho' delta' A'' rho'' delta'' R' -> cenv_mono rho'' ->
  teq l A rho delta A'' rho'' delta'' R.
Proof. apply teq_trans; [intros j _; apply uels_creg | intros j Hj; apply (uels_laws l j Hj)]. Qed.

Corollary teq_ext_lvl l A rho delta A' rho' delta' R :
  teq l A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  (forall rho1 delta1 rho1' delta1', cereg rho1 -> cereg rho1' ->
     ceenv rho rho1 -> seq delta delta1 -> ceenv rho' rho1' -> seq delta' delta1' ->
     teq l A rho1 delta1 A' rho1' delta1' R) /\ cext R.
Proof. apply teq_ext; [intros j _; apply uels_creg | intros j Hj; apply (uels_laws l j Hj)]. Qed.

(** * Examples *)

(** The codes of the types of the level [0] form a PER. *)
Example univ_rel_0_per : per (univ_rel (teq 0)).
Proof. apply univ_rel_per; intros j Hj; lia. Qed.

(** A code of a Glue type whose cofibration holds reads back as its
    part's code, as [E_cglue_face] says. *)
Example urb_glue_face rho :
  urb 0 (cren (fun n => n) (comp_shift dvar
           (ceval (cglue ctop (cbool 0) abort (cs1 0)) rho dvar))) (cbool 0).
Proof. exists 8; vm_compute; reflexivity. Qed.
