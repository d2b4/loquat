(** C4's completeness model under similarity (NbePer.v, NbeSimDir.v): a
    derivation of [teq_] moves, with the same relation, to closures
    similar to its own in either direction, and that relation holds of
    regular computations similar in either direction to related ones,
    given that the relations at the universes below the level are
    regular and do the same. Part (n3d6b2) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's NbeSim.v and NbeSimGlue.v
    (CartesianCircle), whose [cper_cteq_sim] proves the same of [cper]
    and [cteq] by induction on the type, as an equivalence. Departures:
    here the proof is by induction on [teq_], as [teq_cof]
    (NbePerCof.v), with the direction of similarity as an index
    (NbeSimDir.v) in place of the two sides of an equivalence; and the
    derivations at codes move to the decodings of the similar codes
    that the similar computations read.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSimDir, CartesianUniverses.NbeShiftCodes,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export NbeSimDir NbeShiftCodes.
Import ListNotations.

(** A relation respects similarity when it holds of regular
    computations similar, in either direction, to related ones. *)
Definition csimx (R : crel) : Prop := forall b, cresp (fun c d => dsim b d c) R.

Lemma csimx_releq R R' : releq R R' -> csimx R' -> csimx R.
Proof. intros E H b; exact (cresp_releq _ _ _ E (H b)). Qed.

Lemma csimx_iff R b c c' d d' : csimx R -> creg c -> creg c' -> creg d -> creg d' ->
  dsim b d c -> dsim b d' c' -> R c c' <-> R d d'.
Proof.
  intros X Cc Cc' Cd Cd' E E'; split; intros H;
    [exact (X _ _ _ _ _ H E E' Cd Cd') | exact (X _ _ _ _ _ H (dsim_flip _ _ _ E) (dsim_flip _ _ _ E') Cc Cc')].
Qed.

Lemma dcnf b c d sigma t : dsim b c d -> cnf c sigma t <-> cnf d sigma t.
Proof. destruct b; intros H; [| symmetry]; apply cnf_sim, H. Qed.

(** Ungluing similar computations at one closure. *)
Lemma dsim_unglue b a f rho delta c d : dsim b c d ->
  dsim b (cunglue a rho delta (ceval f rho delta) c) (cunglue a rho delta (ceval f rho delta) d).
Proof. intros H; exact (dclo_unglue b a TBool f TBool rho delta a TBool f TBool rho delta c d (dclo_refl _ _ _ _) H). Qed.

(** Codes of the other side, in the direction that a hypothesis gives. *)
Lemma dcode_r b c d sigma A delta : dsim b c d -> ccode c sigma A delta ->
  exists A' delta', ccode d sigma A' delta'.
Proof. intros H; apply (dcode (negb b)), dsim_flip, H. Qed.

Lemma dcread b c d sigma : dsim b c d -> cread d sigma -> cread c sigma.
Proof.
  intros E [(B & e' & Hb) | (x & Hx)];
    [left; exact (dcode _ _ _ _ _ _ E Hb) | right; exists x; apply (dccne _ _ _ _ _ E), Hx].
Qed.

Lemma dccodes b c d : dsim b c d -> ccodes d -> ccodes c.
Proof.
  intros E [(A & e & H) H']; split; [exact (dcode _ _ _ _ _ _ E H) |].
  intros sigma; destruct (H' sigma) as [(B & e' & Hb) | (x & Hx)];
    [left; exact (dcode _ _ _ _ _ _ E Hb) | right; exists x; apply (dccne _ _ _ _ _ E), Hx].
Qed.

Section Sim.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_sim : forall j, j < l -> csimx (U j).

Local Ltac hd H := let Hh := fresh "Hh" in pose proof (dclo_head _ _ _ _ _ _ _ H) as Hh; simpl in Hh.

Theorem teq_sim A rho delta A' rho' delta' R :
  teq_ l U A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  (forall b X rX dX X' rX' dX', cereg rX -> cereg rX' ->
     dclo b X rX dX A rho delta -> dclo b X' rX' dX' A' rho' delta' ->
     teq_ l U X rX dX X' rX' dX' R) /\ csimx R.
Proof.
  induction 1; intros Gr Gr'.
  - split; [intros b X rX dX X' rX' dX' G G' HX HX' |].
    + destruct X, X'; hd HX; hd HX'; try contradiction; apply teq_bool, H.
    + apply (csimx_releq _ _ H); intros b c c' d d' Hc; apply bool_rel_dsim, Hc.
  - split; [intros b X rX dX X' rX' dX' G G' HX HX' |].
    + destruct X, X'; hd HX; hd HX'; try contradiction; apply teq_s1, H.
    + apply (csimx_releq _ _ H); intros b c c' d d' Hc; apply s1_rel_dsim, Hc.
  - split; [intros b X rX dX X' rX' dX' G G' HX HX' |].
    + destruct X, X'; hd HX; hd HX'; try contradiction; subst; apply teq_univ; assumption.
    + apply (csimx_releq _ _ H0), U_sim, H.
  - (* Π *)
    assert (CA : forall xi sigma a a', RA xi sigma a a' -> creg a /\ creg a')
      by (intros xi sigma a a' Ha; exact (teq_creg l U U_creg _ _ _ _ _ _ _ (H xi sigma) _ _ Ha)).
    assert (HB : forall xi sigma a a', RA xi sigma a a' -> _)
      by (intros xi sigma a a' Ha; destruct (CA _ _ _ _ Ha); apply H2; [exact Ha | reg | reg]).
    clear H2; split.
    + intros b X rX dX X' rX' dX' G G' HX HX'.
      destruct X as [| X1 Y1 | | | | | |], X' as [| X1' Y1' | | | | | |]; hd HX; hd HX'; try contradiction.
      apply (teq_pi _ _ _ _ _ _ _ _ _ _ RA RB); [| | exact H3].
      * intros xi sigma; apply (proj1 (H0 xi sigma ltac:(reg) ltac:(reg)) b); [reg | reg | eapply dclo_pi_dom, dclo_kripke, HX | eapply dclo_pi_dom, dclo_kripke, HX'].
      * intros xi sigma a a' Ha; destruct (CA _ _ _ _ Ha).
        apply (proj1 (HB _ _ _ _ Ha) b); [reg | reg | eapply dclo_pi_cod; [eapply dclo_kripke, HX | apply dsim_refl]
                                     | eapply dclo_pi_cod; [eapply dclo_kripke, HX' | apply dsim_refl]].
    + apply (csimx_releq _ _ H3); intros b c c' d d' (Cc & Cc' & Hf) Ed Ed' Rd Rd'.
      split; [exact Rd | split; [exact Rd' |]].
      intros xi sigma a a' Ha; destruct (CA _ _ _ _ Ha) as [Ca Ca'].
      apply (proj2 (HB _ _ _ _ Ha) b _ _ _ _ (Hf _ _ _ _ Ha)); [apply dsim_app, Ed | apply dsim_app, Ed' | reg | reg].
  - (* Σ *)
    destruct (IHteq_ Gr Gr') as [MA0 XA0]; clear IHteq_.
    assert (CA0 : forall a a', RA0 a a' -> creg a /\ creg a')
      by (intros a a' Ha; exact (teq_creg l U U_creg _ _ _ _ _ _ _ H _ _ Ha)).
    assert (HB0 : forall a a', RA0 a a' -> _)
      by (intros a a' Ha; destruct (CA0 _ _ Ha); apply H1; [exact Ha | reg | reg]).
    assert (CA : forall xi sigma a a', RA xi sigma a a' -> creg a /\ creg a')
      by (intros xi sigma a a' Ha; exact (teq_creg l U U_creg _ _ _ _ _ _ _ (H2 xi sigma) _ _ Ha)).
    pose proof (fun xi sigma => H3 xi sigma (cereg_ren xi _ (cereg_shift sigma _ Gr))
                                  (cereg_ren xi _ (cereg_shift sigma _ Gr'))) as HA.
    assert (HB : forall xi sigma a a', RA xi sigma a a' -> _)
      by (intros xi sigma a a' Ha; destruct (CA _ _ _ _ Ha); apply H5; [exact Ha | reg | reg]).
    clear H1 H3 H5; split.
    + intros b X rX dX X' rX' dX' G G' HX HX'.
      destruct X as [| | X1 Y1 | | | | |], X' as [| | X1' Y1' | | | | |]; hd HX; hd HX'; try contradiction.
      apply (teq_sigma _ _ _ _ _ _ _ _ _ _ RA0 RB0 RA RB).
      * apply (MA0 b); [reg | reg | apply (dclo_sigma_fst _ _ _ _ _ _ _ _ _ HX)
                                  | apply (dclo_sigma_fst _ _ _ _ _ _ _ _ _ HX')].
      * intros a a' Ha; destruct (CA0 _ _ Ha).
        apply (proj1 (HB0 _ _ Ha) b); [reg | reg | apply (dclo_sigma_snd _ _ _ _ _ _ _ _ _ _ _ HX)
                                       | apply (dclo_sigma_snd _ _ _ _ _ _ _ _ _ _ _ HX')]; apply dsim_refl.
      * intros xi sigma; apply (proj1 (HA xi sigma) b); [reg | reg | eapply dclo_sigma_fst, dclo_kripke, HX | eapply dclo_sigma_fst, dclo_kripke, HX'].
      * intros xi sigma a a' Ha; destruct (CA _ _ _ _ Ha).
        apply (proj1 (HB _ _ _ _ Ha) b); [reg | reg | eapply dclo_sigma_snd; [eapply dclo_kripke, HX | apply dsim_refl]
                                     | eapply dclo_sigma_snd; [eapply dclo_kripke, HX' | apply dsim_refl]].
      * intros xi sigma a a' Ha e' He'; destruct (CA _ _ _ _ Ha).
        apply (proj2 (HB _ _ _ _ Ha) b _ _ _ _ (H6 _ _ _ _ Ha _ He')); [| | reg | reg]; apply dclo_reflect;
          [eapply dclo_sigma_snd; [eapply dclo_kripke, HX | apply dsim_refl]
          |eapply dclo_sigma_snd; [eapply dclo_kripke, HX' | apply dsim_refl]].
      * intros c c'; rewrite (H7 c c').
        split; intros (Cc & Cc' & Ha & Hb & Hn & Hs); (do 4 (split; [assumption |])); (split; [| exact Hs]);
          intros d xi sigma m A1 B1 r1 d1 e Hd Hm a a' Ha2 e' He'; destruct (CA _ _ _ _ Ha2);
          assert (creg d) by (destruct Hd as [-> | ->]; assumption);
          [apply (proj2 (HB _ _ _ _ Ha2) b _ _ _ _ (Hn d xi sigma m A1 B1 r1 d1 e Hd Hm a a' Ha2 e' He'))
          |apply (proj2 (HB _ _ _ _ Ha2) (negb b) _ _ _ _ (Hn d xi sigma m A1 B1 r1 d1 e Hd Hm a a' Ha2 e' He'))];
          try apply dsim_refl; try reg; try apply dsim_flip; apply dclo_reflect;
          apply (dclo_sigma_snd _ _ _ _ _ _ _ _ _ _ _ (dclo_kripke _ _ _ _ _ _ _ _ _ HX)); apply dsim_refl.
    + apply (csimx_releq _ _ H7); intros b c c' d d' (Cc & Cc' & Ha & Hb & Hn & Hs) Ed Ed' Rd Rd'.
      assert (Ha' : RA0 (cfst d) (cfst d'))
        by (apply (XA0 b _ _ _ _ Ha); [apply dsim_fst, Ed | apply dsim_fst, Ed' | reg | reg]).
      destruct (CA0 _ _ Ha) as [Ca Ca'], (CA0 _ _ Ha') as [Da Da'].
      (* The family's relation at the first components, by irrelevance
         against its derivation moved to those of [d] and [d']. *)
      assert (K : teq_ l U B (ccons (cfst d) rho) delta B' (ccons (cfst d') rho') delta'
                    (RB0 (cfst c) (cfst c')))
        by (apply (proj1 (HB0 _ _ Ha) b); [reg | reg | apply dclo_ccons, dsim_fst, Ed
                                          | apply dclo_ccons, dsim_fst, Ed']).
      assert (Q : releq (RB0 (cfst c) (cfst c')) (RB0 (cfst d) (cfst d')))
        by exact (teq_irrel l U _ _ _ _ _ _ _ U_creg K (cereg_mono _ (cereg_ccons _ _ Da Gr)) l U _ _ _ _
                    (H0 _ _ Ha') (cereg_mono _ (cereg_ccons _ _ Da' Gr')) (fun j _ _ => releq_refl _)).
      split; [exact Rd | split; [exact Rd' | split; [exact Ha' | split; [| split]]]].
      * apply Q, (proj2 (HB0 _ _ Ha) b _ _ _ _ Hb); [apply dsim_snd, Ed | apply dsim_snd, Ed' | reg | reg].
      * intros d0 xi sigma m A1 B1 r1 d1 e Hd Hm a a' Ha2 e' He'; destruct (CA _ _ _ _ Ha2).
        assert (Hcd : exists c0, (c0 = c \/ c0 = c') /\ dsim b d0 c0 /\ creg c0 /\ creg d0)
          by (destruct Hd as [-> | ->]; [exists c; split; [left; reflexivity | split; [| split]; assumption]
                                         | exists c'; split; [right; reflexivity | split; [| split]; assumption]]).
        destruct Hcd as (c0 & Hc0 & E0 & C0 & R0).
        destruct (dclo_cne _ _ _ _ _ _ _ _ _ R0 C0 E0 Hm) as (A2 & r2 & d2 & Hm2 & Hcl).
        hd Hcl; destruct A2 as [| | A2 B2 | | | | |]; try contradiction.
        apply (proj2 (HB _ _ _ _ Ha2) b _ _ _ _ (Hn c0 xi sigma m A2 B2 r2 d2 e Hc0 Hm2 a a' Ha2 e' He'));
          [apply dsim_refl | | reg | reg].
        apply dclo_reflect, (dclo_sigma_snd _ _ _ _ _ _ _ _ _ _ _ (dclo_ren _ _ _ _ _ _ _ xi Hcl)), dsim_refl.
      * intros d0 xi sigma a Hd Ha2.
        assert (Hcd : exists c0, (c0 = c \/ c0 = c') /\ dsim b d0 c0 /\ creg c0 /\ creg d0)
          by (destruct Hd as [-> | ->]; [exists c; split; [left; reflexivity | split; [| split]; assumption]
                                         | exists c'; split; [right; reflexivity | split; [| split]; assumption]]).
        destruct Hcd as (c0 & Hc0 & E0 & R0 & R0'); destruct (CA _ _ _ _ Ha2) as [Ca2 Cf].
        assert (E1 : dsim b (cfst (cren xi (comp_shift sigma d0))) (cfst (cren xi (comp_shift sigma c0))))
          by (apply dsim_fst, dsim_ren, dsim_shift, E0).
        assert (Ha3 : RA xi sigma a (cfst (cren xi (comp_shift sigma c0))))
          by (apply (proj2 (HA xi sigma) (negb b) _ _ _ _ Ha2); [apply dsim_refl | apply dsim_flip, E1 | reg | reg]).
        assert (Q2 : releq (RB xi sigma a (cfst (cren xi (comp_shift sigma c0))))
                       (RB xi sigma a (cfst (cren xi (comp_shift sigma d0))))).
        { assert (M1 : cereg (ccons a (cenv_ren xi (cenv_shift sigma rho)))) by reg.
          assert (M2 : cereg (ccons (cfst (cren xi (comp_shift sigma d0))) (cenv_ren xi (cenv_shift sigma rho'))))
            by reg.
          exact (teq_irrel l U _ _ _ _ _ _ _ U_creg (H4 _ _ _ _ Ha3) (cereg_mono _ M1) l U _ _ _ _
                   (H4 _ _ _ _ Ha2) (cereg_mono _ M2) (fun j _ _ => releq_refl _)). }
        apply Q2, (proj2 (HB _ _ _ _ Ha3) b _ _ _ _ (Hs c0 xi sigma a Hc0 Ha3));
          [apply dsim_snd_at; [apply dsim_ren, dsim_shift, E0 | apply dsim_refl] | apply dsim_snd, dsim_ren, dsim_shift, E0
          | apply creg_snd_at; reg | reg].
  - (* paths *)
    destruct (IHteq_1 Gr Gr') as [M0 X0], (IHteq_2 Gr Gr') as [M1 X1]; clear IHteq_1 IHteq_2.
    pose proof (fun sigma r => H0 sigma r (cereg_shift sigma _ Gr) (cereg_shift sigma _ Gr')) as HA.
    clear H0; split.
    + intros b X rX dX X' rX' dX' G G' HX HX'.
      destruct X as [| | | X2 x0 x1 | | | |], X' as [| | | X2' x0' x1' | | | |]; hd HX; hd HX'; try contradiction.
      destruct (dclo_path_ends _ _ _ _ _ _ _ _ _ _ _ HX) as [E0 E1].
      destruct (dclo_path_ends _ _ _ _ _ _ _ _ _ _ _ HX') as [E0' E1'].
      apply (teq_path _ _ _ _ _ _ _ _ _ _ _ _ RA RA0 RA1).
      * intros sigma r; apply (proj1 (HA sigma r) b); [reg | reg | eapply dclo_path_line, dclo_shift, HX | eapply dclo_path_line, dclo_shift, HX'].
      * apply (M0 b); [reg | reg | eapply dclo_path_line, HX | eapply dclo_path_line, HX'].
      * apply (M1 b); [reg | reg | eapply dclo_path_line, HX | eapply dclo_path_line, HX'].
      * apply (X0 b _ _ _ _ H3); [exact E0 | exact E0' | reg | reg].
      * apply (X1 b _ _ _ _ H4); [exact E1 | exact E1' | reg | reg].
      * intros c c'; rewrite (H5 c c').
        assert (Q0 : forall y, creg y -> RA0 y (ceval a0 rho delta) <-> RA0 y (ceval x0 rX dX))
          by (intros y Cy; exact (csimx_iff RA0 b y _ y _ X0 Cy (creg_eval _ _ _ Gr) Cy (creg_eval _ _ _ G) (dsim_refl b y) E0)).
        assert (Q1 : forall y, creg y -> RA1 y (ceval a1 rho delta) <-> RA1 y (ceval x1 rX dX))
          by (intros y Cy; exact (csimx_iff RA1 b y _ y _ X1 Cy (creg_eval _ _ _ Gr) Cy (creg_eval _ _ _ G) (dsim_refl b y) E1)).
        split; intros (Cc & Cc' & Hp & P0 & P0' & P1 & P1'); (do 3 (split; [assumption |]));
          (split; [apply Q0; [reg | assumption] | split; [apply Q0; [reg | assumption] |
           split; [apply Q1; [reg | assumption] | apply Q1; [reg | assumption]]]]).
    + apply (csimx_releq _ _ H5); intros b c c' d d' (Cc & Cc' & Hp & P0 & P0' & P1 & P1') Ed Ed' Rd Rd'.
      split; [exact Rd | split; [exact Rd' | split]].
      * intros sigma r; apply (proj2 (HA sigma r) b _ _ _ _ (Hp sigma r));
          [apply dsim_papp, dsim_shift, Ed | apply dsim_papp, dsim_shift, Ed' | reg | reg].
      * split; [apply (X0 b _ _ _ _ P0) | split; [apply (X0 b _ _ _ _ P0') |
          split; [apply (X1 b _ _ _ _ P1) | apply (X1 b _ _ _ _ P1')]]];
          first [apply dsim_papp; assumption | apply dsim_refl | reg].
  - (* Glue types off their cofibration *)
    destruct (IHteq_ Gr Gr') as [MB0 XB0]; clear IHteq_.
    pose proof (fun sigma => H4 sigma (cereg_shift sigma _ Gr) (cereg_shift sigma _ Gr')) as HB.
    pose proof (fun sigma Hs => H6 sigma Hs (cereg_shift sigma _ Gr) (cereg_shift sigma _ Gr')) as HT.
    pose proof (fun sigma s Hs => H8 sigma s Hs (cereg_shift s _ (cereg_shift sigma _ Gr))
                                    (cereg_shift s _ (cereg_shift sigma _ Gr'))) as HT2.
    pose proof (fun sigma Hs => H16 sigma Hs (cereg_shift sigma _ Gr) (cereg_shift sigma _ Gr')) as HE.
    assert (CT : forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
                 forall x x', RT sigma x x' -> creg x /\ creg x')
      by (intros sigma Hs x x' Hx; exact (teq_creg l U U_creg _ _ _ _ _ _ _ (H5 sigma Hs) _ _ Hx)).
    clear H4 H6 H8; split.
    + intros b X rX dX X' rX' dX' G G' HX HX'.
      destruct X as [| | | | x T1 g B1 | | |], X' as [| | | | x' T1' g' B1' | | |]; hd HX; hd HX'; try contradiction.
      destruct (dclo_glue_dec _ _ _ _ _ _ _ _ _ _ _ _ _ HX) as [Dd Ds].
      destruct (dclo_glue_dec _ _ _ _ _ _ _ _ _ _ _ _ _ HX') as [Dd' Ds'].
      pose proof (fun sigma => dclo_glue_dec _ _ _ _ _ _ _ _ _ _ _ _ _ (dclo_shift _ _ _ _ _ _ _ sigma HX)) as Dss.
      apply (teq_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ RB0 RB RT RT2 _ RE).
      * rewrite Dd; exact H.
      * rewrite Dd'; exact H0.
      * intros sigma; rewrite Ds, Ds'; apply H1.
      * apply (MB0 b); [reg | reg | apply (dclo_glue_B _ _ _ _ _ _ _ _ _ _ _ _ _ HX)
                                  | apply (dclo_glue_B _ _ _ _ _ _ _ _ _ _ _ _ _ HX')].
      * intros sigma; apply (proj1 (HB sigma) b); [reg | reg | |]; apply dclo_shift;
          [apply (dclo_glue_B _ _ _ _ _ _ _ _ _ _ _ _ _ HX) | apply (dclo_glue_B _ _ _ _ _ _ _ _ _ _ _ _ _ HX')].
      * intros sigma Hs; rewrite Ds in Hs; apply (proj1 (HT sigma Hs) b); [reg | reg | |]; apply dclo_shift;
          [apply (dclo_glue_T _ _ _ _ _ _ _ _ _ _ _ _ _ HX) | apply (dclo_glue_T _ _ _ _ _ _ _ _ _ _ _ _ _ HX')].
      * intros sigma s Hs; rewrite (proj2 (Dss sigma)) in Hs; apply (proj1 (HT2 sigma s Hs) b); [reg | reg | |];
          do 2 apply dclo_shift;
          [apply (dclo_glue_T _ _ _ _ _ _ _ _ _ _ _ _ _ HX) | apply (dclo_glue_T _ _ _ _ _ _ _ _ _ _ _ _ _ HX')].
      * intros sigma Hs y y' Hy; rewrite Ds in Hs; destruct (CT _ Hs _ _ Hy).
        apply (proj2 (HB sigma) b _ _ _ _ (H9 sigma Hs y y' Hy)); [| | reg | reg];
          apply dsim_capp; try apply dsim_refl; apply dsim_fst;
          [apply (dclo_glue_f _ _ _ _ _ _ _ _ _ _ _ _ _ (dclo_shift _ _ _ _ _ _ _ sigma HX))
          |apply (dclo_glue_f _ _ _ _ _ _ _ _ _ _ _ _ _ (dclo_shift _ _ _ _ _ _ _ sigma HX'))].
      * apply (clause_move (fun c d => dsim b d c) (fun c d => dsim (negb b) d c) RB0 (fun c => cunglue a rho delta (ceval f rho delta) c)
          (fun c => cunglue a rho delta (ceval f rho delta) c)
          (fun c => cunglue a' rho' delta' (ceval f' rho' delta') c) _ _ _
          (fun c c' => forall s, decide [] (csubst (dcomp s delta) a) = true -> RT s (comp_shift s c) (comp_shift s c'))
          _ (XB0 b) (XB0 (negb b)) (fun c d => dsim_flip b d c)); [intros c0 C0; cbv beta; split; [| split; reg] .. | | exact H10];
          [apply (dclo_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HX), dsim_refl ..
          | apply (dclo_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HX'), dsim_refl
          | intros c0 c0' HP s Hs; apply HP; rewrite Ds; exact Hs].
      * apply (clause_move (fun c d => dsim b d c) (fun c d => dsim (negb b) d c) RB0 (fun c => cunglue a' rho' delta' (ceval f' rho' delta') c)
          (fun c => cunglue a rho delta (ceval f rho delta) c)
          (fun c => cunglue a' rho' delta' (ceval f' rho' delta') c) _ _ _
          (fun c c' => forall s, decide [] (csubst (dcomp s delta) a) = true -> RT s (comp_shift s c) (comp_shift s c'))
          _ (XB0 b) (XB0 (negb b)) (fun c d => dsim_flip b d c)); [intros c0 C0; cbv beta; split; [| split; reg] .. | | exact H11];
          [apply (dclo_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HX'), dsim_refl
          | apply (dclo_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HX), dsim_refl
          | apply (dclo_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HX'), dsim_refl
          | intros c0 c0' HP s Hs; apply HP; rewrite Ds; exact Hs].
      * intros sigma c c' Hs; rewrite (proj1 (Dss sigma)) in Hs; revert c c'.
        pose proof (dclo_shift _ _ _ _ _ _ _ sigma HX) as HXs.
        pose proof (dclo_shift _ _ _ _ _ _ _ sigma HX') as HXs'.
        apply (clause_move (fun c d => dsim b d c) (fun c d => dsim (negb b) d c) (RB sigma)
          (fun c => cunglue a (cenv_shift sigma rho) (dcomp sigma delta) (ceval f (cenv_shift sigma rho) (dcomp sigma delta)) c)
          (fun c => cunglue a (cenv_shift sigma rho) (dcomp sigma delta) (ceval f (cenv_shift sigma rho) (dcomp sigma delta)) c)
          (fun c => cunglue a' (cenv_shift sigma rho') (dcomp sigma delta') (ceval f' (cenv_shift sigma rho') (dcomp sigma delta')) c)
          _ _ _
          (fun c c' => forall s, decide [] (csubst (dcomp s (dcomp sigma delta)) a) = true ->
             RT2 sigma s (comp_shift s c) (comp_shift s c'))
          _ (proj2 (HB sigma) b) (proj2 (HB sigma) (negb b)) (fun c d => dsim_flip b d c)); [intros c0 C0; cbv beta; split; [| split; reg] .. | |
          exact (fun c c' => H12 sigma c c' Hs)];
          [apply (dclo_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HXs), dsim_refl ..
          | apply (dclo_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HXs'), dsim_refl
          | intros c0 c0' HP s Hs1; apply HP; rewrite (proj2 (Dss sigma)); exact Hs1].
      * intros sigma c c' Hs; rewrite (proj1 (Dss sigma)) in Hs; revert c c'.
        pose proof (dclo_shift _ _ _ _ _ _ _ sigma HX) as HXs.
        pose proof (dclo_shift _ _ _ _ _ _ _ sigma HX') as HXs'.
        apply (clause_move (fun c d => dsim b d c) (fun c d => dsim (negb b) d c) (RB sigma)
          (fun c => cunglue a' (cenv_shift sigma rho') (dcomp sigma delta') (ceval f' (cenv_shift sigma rho') (dcomp sigma delta')) c)
          (fun c => cunglue a (cenv_shift sigma rho) (dcomp sigma delta) (ceval f (cenv_shift sigma rho) (dcomp sigma delta)) c)
          (fun c => cunglue a' (cenv_shift sigma rho') (dcomp sigma delta') (ceval f' (cenv_shift sigma rho') (dcomp sigma delta')) c)
          _ _ _
          (fun c c' => forall s, decide [] (csubst (dcomp s (dcomp sigma delta)) a) = true ->
             RT2 sigma s (comp_shift s c) (comp_shift s c'))
          _ (proj2 (HB sigma) b) (proj2 (HB sigma) (negb b)) (fun c d => dsim_flip b d c)); [intros c0 C0; cbv beta; split; [| split; reg] .. | |
          exact (fun c c' => H13 sigma c c' Hs)];
          [apply (dclo_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HXs'), dsim_refl
          | apply (dclo_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HXs), dsim_refl
          | apply (dclo_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HXs'), dsim_refl
          | intros c0 c0' HP s Hs1; apply HP; rewrite (proj2 (Dss sigma)); exact Hs1].
      * intros c c'; rewrite (H14 c c').
        split; intros (Cc & Cc' & Hb & Ht); (split; [exact Cc | split; [exact Cc' | split]]);
          [apply (XB0 b _ _ _ _ Hb) | intros sigma Hs; apply Ht; rewrite <- Ds; exact Hs
          | apply (XB0 (negb b) _ _ _ _ Hb) | intros sigma Hs; apply Ht; rewrite Ds; exact Hs];
          try reg; try apply dsim_flip; apply (dclo_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HX), dsim_refl.
      * intros sigma Hs; rewrite Ds in Hs; apply (proj1 (HE sigma Hs) b); [reg | reg | |]; apply dclo_shift;
          [apply (dclo_glue_equiv _ _ _ _ _ _ _ _ _ _ _ _ _ HX) | apply (dclo_glue_equiv _ _ _ _ _ _ _ _ _ _ _ _ _ HX')].
      * intros sigma Hs; rewrite Ds in Hs.
        apply (proj2 (HE sigma Hs) b _ _ _ _ (H17 sigma Hs)); [| | reg | reg];
          [apply (dclo_glue_f _ _ _ _ _ _ _ _ _ _ _ _ _ (dclo_shift _ _ _ _ _ _ _ sigma HX))
          |apply (dclo_glue_f _ _ _ _ _ _ _ _ _ _ _ _ _ (dclo_shift _ _ _ _ _ _ _ sigma HX'))].
    + apply (csimx_releq _ _ H14); intros b c c' d d' (Cc & Cc' & Hb & Ht) Ed Ed' Rd Rd'.
      split; [exact Rd | split; [exact Rd' | split]].
      * apply (XB0 b _ _ _ _ Hb); [apply dsim_unglue, Ed | apply dsim_unglue, Ed' | reg | reg].
      * intros sigma Hs; apply (proj2 (HT sigma Hs) b _ _ _ _ (Ht sigma Hs));
          [apply dsim_shift, Ed | apply dsim_shift, Ed' | reg | reg].
  - (* Glue types on their cofibration *)
    destruct (IHteq_ Gr Gr') as [K P]; split; [| exact P].
    intros b X rX dX X' rX' dX' G G' HX HX'.
    destruct X as [| | | | x T1 g B1 | | |]; hd HX; try contradiction.
    apply teq_glue_l; [rewrite (proj1 (dclo_glue_dec _ _ _ _ _ _ _ _ _ _ _ _ _ HX)); exact H |].
    apply (K b); [reg | reg | apply (dclo_glue_T _ _ _ _ _ _ _ _ _ _ _ _ _ HX) | exact HX'].
  - destruct (IHteq_ Gr Gr') as [K P]; split; [| exact P].
    intros b X rX dX X' rX' dX' G G' HX HX'.
    destruct X' as [| | | | x' T1' g' B1' | | |]; hd HX'; try contradiction.
    apply teq_glue_r; [apply (proj2 (dlhead _ _ _ _ _ _ _ HX)), H
                      | rewrite (proj1 (dclo_glue_dec _ _ _ _ _ _ _ _ _ _ _ _ _ HX')); exact H0 |].
    apply (K b); [reg | reg | exact HX | apply (dclo_glue_T _ _ _ _ _ _ _ _ _ _ _ _ _ HX')].
  - (* decodings: a code read by a similar computation has a similar
       decoding *)
    pose proof (proj1 H) as (A1 & d1 & Hc).
    split; [| exact (proj2 (H1 _ _ Hc (cereg_code _ _ (creg_eval _ _ _ Gr)) Gr'))].
    intros b X rX dX X' rX' dX' G G' HX HX'.
    destruct X as [| | | | | | | x]; hd HX; try contradiction.
    pose proof (dclo_el _ _ _ _ _ _ _ HX) as Ex.
    apply (teq_el_l _ _ _ _ _ _ _ _ Rn); [| | | | exact (cheads_dsim _ _ _ Ex H6)].
    + exact (dccodes _ _ _ Ex H).
    + intros A2 d2 Hc2; destruct (dcode_r _ _ _ _ _ _ Ex Hc2) as (A3 & d3 & Hc3).
      apply (proj1 (H1 _ _ Hc3 (cereg_code _ _ (creg_eval _ _ _ Gr)) Gr') b); [reg | reg | | exact HX'].
      apply dclo_code; [reg | reg | exact Ex | exact Hc2 | exact Hc3].
    + intros sigma A2 d2 A3 d3 Hc2 Hc3.
      destruct (dcode_r _ _ _ _ _ _ Ex Hc2) as (A4 & d4 & Hc4), (dcode_r _ _ _ _ _ _ Ex Hc3) as (A5 & d5 & Hc5).
      apply (proj1 (H3 _ _ _ _ _ Hc4 Hc5 (cereg_code _ _ (creg_eval _ _ _ Gr))
                      (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr)))) b); [reg | reg | |].
      * apply dclo_code; [reg | reg | exact Ex | exact Hc3 | exact Hc5].
      * apply dclo_shift, dclo_code; [reg | reg | exact Ex | exact Hc2 | exact Hc4].
    + intros sigma A2 d2 x0 Hc2 Hx; destruct (dcode_r _ _ _ _ _ _ Ex Hc2) as (A3 & d3 & Hc3).
      apply (proj1 (H5 _ _ _ _ Hc3 (proj1 (dccne _ _ _ _ _ Ex) Hx) (cereg_shift _ _ Gr)
                      (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr)))) b); [reg | reg | |].
      * apply dclo_shift, HX.
      * apply dclo_shift, dclo_code; [reg | reg | exact Ex | exact Hc2 | exact Hc3].
  - pose proof (proj1 H0) as (A1 & d1 & Hc).
    split; [| exact (proj2 (H2 _ _ Hc Gr (cereg_code _ _ (creg_eval _ _ _ Gr'))))].
    intros b X rX dX X' rX' dX' G G' HX HX'.
    destruct X' as [| | | | | | | x']; hd HX'; try contradiction.
    pose proof (dclo_el _ _ _ _ _ _ _ HX') as Ex.
    apply (teq_el_r _ _ _ _ _ _ _ _ Rn); [exact (proj2 (dlhead _ _ _ _ _ _ _ HX) H) | | | | | exact (cheads_dsim _ _ _ Ex H7)].
    + exact (dccodes _ _ _ Ex H0).
    + intros A2 d2 Hc2; destruct (dcode_r _ _ _ _ _ _ Ex Hc2) as (A3 & d3 & Hc3).
      apply (proj1 (H2 _ _ Hc3 Gr (cereg_code _ _ (creg_eval _ _ _ Gr'))) b); [reg | reg | exact HX |].
      apply dclo_code; [reg | reg | exact Ex | exact Hc2 | exact Hc3].
    + intros sigma A2 d2 A3 d3 Hc2 Hc3.
      destruct (dcode_r _ _ _ _ _ _ Ex Hc2) as (A4 & d4 & Hc4), (dcode_r _ _ _ _ _ _ Ex Hc3) as (A5 & d5 & Hc5).
      apply (proj1 (H4 _ _ _ _ _ Hc4 Hc5 (cereg_code _ _ (creg_eval _ _ _ Gr'))
                      (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr')))) b); [reg | reg | |].
      * apply dclo_code; [reg | reg | exact Ex | exact Hc3 | exact Hc5].
      * apply dclo_shift, dclo_code; [reg | reg | exact Ex | exact Hc2 | exact Hc4].
    + intros sigma A2 d2 x0 Hc2 Hx; destruct (dcode_r _ _ _ _ _ _ Ex Hc2) as (A3 & d3 & Hc3).
      apply (proj1 (H6 _ _ _ _ Hc3 (proj1 (dccne _ _ _ _ _ Ex) Hx) (cereg_shift _ _ Gr')
                      (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr')))) b); [reg | reg | |].
      * apply dclo_shift, HX'.
      * apply dclo_shift, dclo_code; [reg | reg | exact Ex | exact Hc2 | exact Hc3].
  - (* neutral codes *)
    split.
    + intros b X rX dX X' rX' dX' G G' HX HX'.
      destruct X as [| | | | | | | x], X' as [| | | | | | | x']; hd HX; hd HX'; try contradiction.
      pose proof (dclo_el _ _ _ _ _ _ _ HX) as Ex; pose proof (dclo_el _ _ _ _ _ _ _ HX') as Ex'.
      assert (N : forall sigma, (exists e, ccne (ceval t rho delta) sigma e) <->
                                (exists e, ccne (ceval x rX dX) sigma e))
        by (intros sigma; split; intros (e & He); exists e; apply (dccne _ _ _ _ _ Ex), He).
      assert (C : forall sigma, (exists A1 d1, ccode (ceval t rho delta) sigma A1 d1) <->
                                (exists A1 d1, ccode (ceval x rX dX) sigma A1 d1))
        by (intros sigma; split; intros (A1 & d1 & Hc);
            [exact (dcode _ _ _ _ _ _ Ex Hc) | exact (dcode_r _ _ _ _ _ _ Ex Hc)]).
      apply (teq_ne _ _ _ _ _ _ _ _ Rs _ Rq Rq'); [| | | | | | | | | | eapply cheads_dsim; [exact Ex | assumption]
        | eapply cheads_dsim; [exact Ex' | assumption]].
      * destruct H as (e & e' & He & He' & E); exists e, e'.
        split; [apply (dccne _ _ _ _ _ Ex), He | split; [apply (dccne _ _ _ _ _ Ex'), He' | exact E]].
      * intros sigma; destruct (H0 sigma) as [(e & e' & He & He' & E) | (A1 & d1 & A1' & d1' & Hc & Hc')].
        -- left; exists e, e'.
           split; [apply (dccne _ _ _ _ _ Ex), He | split; [apply (dccne _ _ _ _ _ Ex'), He' | exact E]].
        -- right; destruct (dcode _ _ _ _ _ _ Ex Hc) as (A2 & d2 & Hc2), (dcode _ _ _ _ _ _ Ex' Hc') as (A2' & d2' & Hc2').
           exists A2, d2, A2', d2'; split; assumption.
      * intros sigma A1 d1 A1' d1' Hc Hc'.
        destruct (dcode_r _ _ _ _ _ _ Ex Hc) as (A2 & d2 & Hc2), (dcode_r _ _ _ _ _ _ Ex' Hc') as (A2' & d2' & Hc2').
        apply (proj1 (H2 _ _ _ _ _ Hc2 Hc2' (cereg_code _ _ (creg_eval _ _ _ Gr))
                        (cereg_code _ _ (creg_eval _ _ _ Gr'))) b); [reg | reg | |];
          apply dclo_code; first [reg | eassumption].
      * intros c c'; rewrite (H3 c c').
        split; intros (Cc & Cc' & Hs); (split; [exact Cc | split; [exact Cc' |]]);
          intros sigma; destruct (Hs sigma) as [Hn Hcd];
          split; intros X; first [apply Hn, (N sigma), X | apply Hcd, (C sigma), X].
      * intros sigma A1 d1 Hc s; destruct (dcode_r _ _ _ _ _ _ Ex Hc) as (A2 & d2 & Hc2).
        exact (dcread _ _ _ _ Ex (H4 _ _ _ Hc2 s)).
      * intros sigma s A2 d2 A3 d3 Hc2 Hc3.
        destruct (dcode_r _ _ _ _ _ _ Ex Hc2) as (A4 & d4 & Hc4), (dcode_r _ _ _ _ _ _ Ex Hc3) as (A5 & d5 & Hc5).
        apply (proj1 (H6 _ _ _ _ _ _ Hc4 Hc5 (cereg_code _ _ (creg_eval _ _ _ Gr))
                        (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr)))) b); [reg | reg | |].
        -- apply dclo_code; [reg | reg | exact Ex | exact Hc3 | exact Hc5].
        -- apply dclo_shift, dclo_code; [reg | reg | exact Ex | exact Hc2 | exact Hc4].
      * intros sigma A1 d1 Hc s; destruct (dcode_r _ _ _ _ _ _ Ex' Hc) as (A2 & d2 & Hc2).
        exact (dcread _ _ _ _ Ex' (H7 _ _ _ Hc2 s)).
      * intros sigma s A2 d2 A3 d3 Hc2 Hc3.
        destruct (dcode_r _ _ _ _ _ _ Ex' Hc2) as (A4 & d4 & Hc4), (dcode_r _ _ _ _ _ _ Ex' Hc3) as (A5 & d5 & Hc5).
        apply (proj1 (H9 _ _ _ _ _ _ Hc4 Hc5 (cereg_code _ _ (creg_eval _ _ _ Gr'))
                        (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr')))) b); [reg | reg | |].
        -- apply dclo_code; [reg | reg | exact Ex' | exact Hc3 | exact Hc5].
        -- apply dclo_shift, dclo_code; [reg | reg | exact Ex' | exact Hc2 | exact Hc4].
      * intros sigma s A1 d1 y Hc Hy; destruct (dcode_r _ _ _ _ _ _ Ex Hc) as (A2 & d2 & Hc2).
        apply (proj1 (H11 _ _ _ _ _ Hc2 (proj1 (dccne _ _ _ _ _ Ex) Hy) (cereg_shift _ _ Gr)
                        (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr)))) b); [reg | reg | |].
        -- apply dclo_shift, HX.
        -- apply dclo_shift, dclo_code; [reg | reg | exact Ex | exact Hc | exact Hc2].
      * intros sigma s A1 d1 y Hc Hy; destruct (dcode_r _ _ _ _ _ _ Ex' Hc) as (A2 & d2 & Hc2).
        apply (proj1 (H13 _ _ _ _ _ Hc2 (proj1 (dccne _ _ _ _ _ Ex') Hy) (cereg_shift _ _ Gr')
                        (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr')))) b); [reg | reg | |].
        -- apply dclo_shift, HX'.
        -- apply dclo_shift, dclo_code; [reg | reg | exact Ex' | exact Hc | exact Hc2].
    + apply (csimx_releq _ _ H3); intros b c c' d d' (Cc & Cc' & Hs) Ed Ed' Rd Rd'.
      split; [exact Rd | split; [exact Rd' |]]; intros sigma; destruct (Hs sigma) as [Hn Hcd]; split.
      * intros X; destruct (Hn X) as (x & F & F'); exists x.
        split; [apply (dcnf _ _ _ _ _ Ed), F | apply (dcnf _ _ _ _ _ Ed'), F'].
      * intros X; pose proof X as (A1 & d1 & Hc).
        destruct (H0 sigma) as [(e & e' & He & He' & _) | (A2 & d2 & A2' & d2' & Hc2 & Hc2')].
        -- destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ (cereg_mono _ Gr)) He Hc).
        -- apply (proj2 (H2 _ _ _ _ _ Hc2 Hc2' (cereg_code _ _ (creg_eval _ _ _ Gr))
                    (cereg_code _ _ (creg_eval _ _ _ Gr'))) b _ _ _ _ (Hcd X));
             [apply dsim_shift, Ed | apply dsim_shift, Ed' | reg | reg].
Qed.

End Sim.
