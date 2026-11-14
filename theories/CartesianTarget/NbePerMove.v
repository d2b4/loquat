(** C5's completeness model along a relation of computations and of
    closures, in a direction (the laws of NbeSimDir.v and
    NbeSimSumId.v, as hypotheses): a derivation of [teq_] moves, with
    the same relation, to related closures, and that relation holds of
    regular computations related to related ones, given that the
    relations at the universes below the level are regular and do the
    same. [teq_sim] (NbePerSim.v) and [teq_sb] (NbePerSb.v) are its
    instances, by similarity and up to a substitution of terms. A part
    of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbePerMove.v
    (CartesianUniverses), whose header gives the source and departures,
    with the cases of the natural numbers, the empty and unit types,
    sums ([dm_sum_at]) and identity types ([dm_id_at]).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeShiftCodes NbeSimClo.
From Loquat.CartesianTarget Require Import Equivalences NbeRegularRead.
Import ListNotations.

(** A relation respects [dsim] when it holds of regular computations
    related, in either direction, to related ones. *)
Definition dresp (dsim : bool -> comp -> comp -> Prop) (R : crel) : Prop :=
  forall b, cresp (fun c d => dsim b d c) R.

Lemma dresp_releq dsim R R' : releq R R' -> dresp dsim R' -> dresp dsim R.
Proof. intros E H b; exact (cresp_releq _ _ _ E (H b)). Qed.

Section Move.

Variable dsim : bool -> comp -> comp -> Prop.
Variable dclo : bool -> ty -> cenv -> stage -> ty -> cenv -> stage -> Prop.

Hypothesis dsim_refl : forall b c, creg c -> dsim b c c.
Hypothesis dsim_flip : forall b c d, dsim b c d -> dsim (negb b) d c.
Hypothesis dsim_shift : forall b sigma c d, dsim b c d -> dsim b (comp_shift sigma c) (comp_shift sigma d).
Hypothesis dsim_ren : forall b xi c d, dsim b c d -> dsim b (cren xi c) (cren xi d).
Hypothesis dsim_capp : forall b f f' x x', dsim b f f' -> dsim b x x' -> dsim b (capp f x) (capp f' x').
Hypothesis dsim_fst : forall b c d, dsim b c d -> dsim b (cfst c) (cfst d).
Hypothesis dsim_snd : forall b c d, dsim b c d -> dsim b (csnd c) (csnd d).
Hypothesis dsim_snd_at : forall b c d a a', dsim b c d -> dsim b a a' -> dsim b (csnd_at c a) (csnd_at d a').
Hypothesis dsim_papp : forall b c d r, dsim b c d -> dsim b (cpapp c r) (cpapp d r).
Hypothesis dclo_refl : forall b A rho delta, cereg rho -> dclo b A rho delta A rho delta.
Hypothesis dclo_kripke : forall b A rho delta A' rho' delta' xi sigma,
  dclo b A rho delta A' rho' delta' ->
  dclo b A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta').
Hypothesis dclo_shift : forall b A rho delta A' rho' delta' sigma,
  dclo b A rho delta A' rho' delta' ->
  dclo b A (cenv_shift sigma rho) (dcomp sigma delta) A' (cenv_shift sigma rho') (dcomp sigma delta').
Hypothesis dclo_ren : forall b A rho delta A' rho' delta' xi,
  dclo b A rho delta A' rho' delta' ->
  dclo b A (cenv_ren xi rho) delta A' (cenv_ren xi rho') delta'.
Hypothesis dclo_head : forall b A rho delta A' rho' delta',
  dclo b A rho delta A' rho' delta' -> ty_same_head A A'.
Hypothesis dclo_pi_dom : forall b A B rho delta A' B' rho' delta',
  dclo b (TPi A B) rho delta (TPi A' B') rho' delta' -> dclo b A rho delta A' rho' delta'.
Hypothesis dclo_pi_cod : forall b A B rho delta A' B' rho' delta' a a',
  dclo b (TPi A B) rho delta (TPi A' B') rho' delta' -> dsim b a a' ->
  dclo b B (ccons a rho) delta B' (ccons a' rho') delta'.
Hypothesis dclo_sigma_fst : forall b A B rho delta A' B' rho' delta',
  dclo b (TSigma A B) rho delta (TSigma A' B') rho' delta' -> dclo b A rho delta A' rho' delta'.
Hypothesis dclo_sigma_snd : forall b A B rho delta A' B' rho' delta' a a',
  dclo b (TSigma A B) rho delta (TSigma A' B') rho' delta' -> dsim b a a' ->
  dclo b B (ccons a rho) delta B' (ccons a' rho') delta'.
Hypothesis dclo_path_line : forall b A a0 a1 rho delta A' a0' a1' rho' delta' r,
  dclo b (TPath A a0 a1) rho delta (TPath A' a0' a1') rho' delta' ->
  dclo b A rho (dscons r delta) A' rho' (dscons r delta').
Hypothesis dclo_path_ends : forall b A a0 a1 rho delta A' a0' a1' rho' delta',
  dclo b (TPath A a0 a1) rho delta (TPath A' a0' a1') rho' delta' ->
  dsim b (ceval a0 rho delta) (ceval a0' rho' delta') /\
  dsim b (ceval a1 rho delta) (ceval a1' rho' delta').
Hypothesis dclo_glue_T : forall b a T f B rho delta a' T' f' B' rho' delta',
  dclo b (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' -> dclo b T rho delta T' rho' delta'.
Hypothesis dclo_glue_B : forall b a T f B rho delta a' T' f' B' rho' delta',
  dclo b (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' -> dclo b B rho delta B' rho' delta'.
Hypothesis dclo_glue_dec : forall b a T f B rho delta a' T' f' B' rho' delta',
  dclo b (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' ->
  decide [] (csubst delta a) = decide [] (csubst delta' a') /\
  forall sigma, decide [] (csubst (dcomp sigma delta) a) = decide [] (csubst (dcomp sigma delta') a').
Hypothesis dclo_unglue : forall b a T f B rho delta a' T' f' B' rho' delta' c c',
  dclo b (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' -> dsim b c c' ->
  dsim b (cunglue a rho delta (ceval f rho delta) c) (cunglue a' rho' delta' (ceval f' rho' delta') c').
Hypothesis dclo_glue_f : forall b a T f B rho delta a' T' f' B' rho' delta',
  dclo b (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' ->
  dsim b (ceval f rho delta) (ceval f' rho' delta').
Hypothesis dclo_glue_equiv : forall b a T f B rho delta a' T' f' B' rho' delta',
  dclo b (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' ->
  dclo b (equiv T B) rho delta (equiv T' B') rho' delta'.
Hypothesis dclo_el : forall b t rho delta t' rho' delta',
  dclo b (TEl t) rho delta (TEl t') rho' delta' -> dsim b (ceval t rho delta) (ceval t' rho' delta').
Hypothesis dclo_reflect : forall b A rho delta A' rho' delta' e,
  dclo b A rho delta A' rho' delta' -> dsim b (creflect A rho delta e) (creflect A' rho' delta' e).
Hypothesis dclo_ccons : forall b A x y rho delta, cereg rho -> dsim b x y ->
  dclo b A (ccons x rho) delta A (ccons y rho) delta.
Hypothesis dccne : forall b c d sigma e, dsim b c d -> ccne c sigma e <-> ccne d sigma e.
Hypothesis dcnf : forall b c d sigma t, dsim b c d -> cnf c sigma t <-> cnf d sigma t.
Hypothesis dcode : forall b c d sigma A delta, dsim b c d -> ccode d sigma A delta ->
  exists A' delta', ccode c sigma A' delta'.
Hypothesis dclo_code : forall b c d sigma A delta A' delta',
  creg c -> creg d -> dsim b c d -> ccode c sigma A delta -> ccode d sigma A' delta' ->
  dclo b A (ccode_env c sigma) delta A' (ccode_env d sigma) delta'.
Hypothesis cheads_dsim : forall b c d, dsim b c d -> cheads d -> cheads c.
Hypothesis dclo_cne : forall b c d sigma m A rho delta e,
  creg c -> creg d -> dsim b c d -> c m sigma = RNe A rho delta e ->
  exists m' A' rho' delta', d m' sigma = RNe A' rho' delta' e /\
    dclo b A (cne_env c sigma) delta A' (cne_env d sigma) delta'.
Hypothesis dlhead : forall b A rho delta A' rho' delta',
  dclo b A rho delta A' rho' delta' -> lhead A rho delta <-> lhead A' rho' delta'.
Hypothesis bool_rel_dsim : forall b c c' d d', bool_rel c c' -> dsim b d c -> dsim b d' c' ->
  creg d -> creg d' -> bool_rel d d'.
Hypothesis s1_rel_dsim : forall b c c' d d', s1_rel c c' -> dsim b d c -> dsim b d' c' ->
  creg d -> creg d' -> s1_rel d d'.

Hypothesis nat_rel_dsim : forall b c c' d d', nat_rel c c' -> dsim b d c -> dsim b d' c' ->
  creg d -> creg d' -> nat_rel d d'.
Hypothesis empty_rel_dsim : forall b c c' d d', empty_rel c c' -> dsim b d c -> dsim b d' c' ->
  creg d -> creg d' -> empty_rel d d'.
Hypothesis unit_rel_dsim : forall b c c' d d', unit_rel c c' -> dsim b d c -> dsim b d' c' ->
  creg d -> creg d' -> unit_rel d d'.
Hypothesis dclo_sum_l : forall b A B rho delta A' B' rho' delta',
  dclo b (TSum A B) rho delta (TSum A' B') rho' delta' -> dclo b A rho delta A' rho' delta'.
Hypothesis dclo_sum_r : forall b A B rho delta A' B' rho' delta',
  dclo b (TSum A B) rho delta (TSum A' B') rho' delta' -> dclo b B rho delta B' rho' delta'.
Hypothesis dclo_id_ty : forall b A a0 a1 rho delta A' a0' a1' rho' delta',
  dclo b (TId A a0 a1) rho delta (TId A' a0' a1') rho' delta' -> dclo b A rho delta A' rho' delta'.
Hypothesis dclo_id_path : forall b A a0 a1 rho delta A' a0' a1' rho' delta',
  dclo b (TId A a0 a1) rho delta (TId A' a0' a1') rho' delta' ->
  dclo b (TPath (ty_dshift A) a0 a1) rho delta (TPath (ty_dshift A') a0' a1') rho' delta'.
Hypothesis dcinl : forall b c d, dsim b c d -> cinl d -> cinl c.
Hypothesis dcinr : forall b c d, dsim b c d -> cinr d -> cinr c.
Hypothesis dcidp : forall b c d cf, dsim b c d -> cidp d cf -> cidp c cf.
Hypothesis dcneut_sum : forall b c d e, dsim b c d -> cneut_sum d e -> cneut_sum c e.
Hypothesis dcneut_id : forall b c d e, dsim b c d -> cneut_id d e -> cneut_id c e.
Hypothesis dsim_out : forall b c d, dsim b c d -> dsim b (cout c) (cout d).
Hypothesis dsim_idpath : forall b c d, dsim b c d -> dsim b (cidpath c) (cidpath d).

(** The relation at regular computations related in one direction. *)
Lemma dresp_iff R b c c' d d' : dresp dsim R -> creg c -> creg c' -> creg d -> creg d' ->
  dsim b d c -> dsim b d' c' -> R c c' <-> R d d'.
Proof.
  intros X Cc Cc' Cd Cd' E E'; split; intros H;
    [exact (X _ _ _ _ _ H E E' Cd Cd') | exact (X _ _ _ _ _ H (dsim_flip _ _ _ E) (dsim_flip _ _ _ E') Cc Cc')].
Qed.

(** Ungluing related computations at one closure. *)
Lemma dm_unglue b a f rho delta c d : cereg rho -> dsim b c d ->
  dsim b (cunglue a rho delta (ceval f rho delta) c) (cunglue a rho delta (ceval f rho delta) d).
Proof. intros G H; exact (dclo_unglue b a TBool f TBool rho delta a TBool f TBool rho delta c d (dclo_refl _ _ _ _ G) H). Qed.

(** Codes of the other side, in the direction that a hypothesis gives. *)
Lemma dm_code_r b c d sigma A delta : dsim b c d -> ccode c sigma A delta ->
  exists A' delta', ccode d sigma A' delta'.
Proof. intros H; apply (dcode (negb b)), dsim_flip, H. Qed.

Lemma dm_creadc b c d sigma : dsim b c d -> creadc d sigma -> creadc c sigma.
Proof.
  intros E [(B & e' & Hb) | (x & Hx)];
    [left; exact (dcode _ _ _ _ _ _ E Hb) | right; exists x; apply (dccne _ _ _ _ _ E), Hx].
Qed.

Lemma dm_codes b c d : dsim b c d -> ccodes d -> ccodes c.
Proof.
  intros E [(A & e & H) H']; split; [exact (dcode _ _ _ _ _ _ E H) |].
  intros sigma; destruct (H' sigma) as [(B & e' & Hb) | (x & Hx)];
    [left; exact (dcode _ _ _ _ _ _ E Hb) | right; exists x; apply (dccne _ _ _ _ _ E), Hx].
Qed.

(** * Sums and identity types *)

(** A head read at later stages, at a related computation. *)
Lemma dm_cstab b c d : dsim b c d -> cstab d -> cstab c.
Proof.
  intros E H s; pose proof (dsim_flip _ _ _ E) as F; destruct (H s) as (L & R & I); split; [| split].
  - intros X; exact (dcinl _ _ _ (dsim_shift _ s _ _ E) (L (dcinl _ _ _ F X))).
  - intros X; exact (dcinr _ _ _ (dsim_shift _ s _ _ E) (R (dcinr _ _ _ F X))).
  - intros cf X; destruct (I cf (dcidp _ _ _ _ F X)) as (cf' & Hc & Hs).
    exists cf'; split; [exact (dcidp _ _ _ _ (dsim_shift _ s _ _ E) Hc) | exact Hs].
Qed.

Lemma dm_sum_at RA RB b c c' d d' : dresp dsim RA -> dresp dsim RB -> sum_at RA RB c c' ->
  dsim b d c -> dsim b d' c' -> creg d -> creg d' -> sum_at RA RB d d'.
Proof.
  intros XA XB (Sc & Sc' & H) E E' Rd Rd'.
  split; [exact (dm_cstab _ _ _ E Sc) | split; [exact (dm_cstab _ _ _ E' Sc') |]].
  destruct H as [(L & L' & Ha) | [(L & L' & Ha) | (e & N & N')]].
  - left; split; [exact (dcinl _ _ _ E L) | split; [exact (dcinl _ _ _ E' L') |]].
    apply (XA b _ _ _ _ Ha); [apply dsim_out, E | apply dsim_out, E' | apply creg_out, Rd | apply creg_out, Rd'].
  - right; left; split; [exact (dcinr _ _ _ E L) | split; [exact (dcinr _ _ _ E' L') |]].
    apply (XB b _ _ _ _ Ha); [apply dsim_out, E | apply dsim_out, E' | apply creg_out, Rd | apply creg_out, Rd'].
  - right; right; exists e; split; [exact (dcneut_sum _ _ _ _ E N) | exact (dcneut_sum _ _ _ _ E' N')].
Qed.

Lemma dm_id_at RP b c c' d d' : dresp dsim RP -> id_at RP c c' ->
  dsim b d c -> dsim b d' c' -> creg d -> creg d' -> id_at RP d d'.
Proof.
  intros XP (Sc & Sc' & H) E E' Rd Rd'.
  split; [exact (dm_cstab _ _ _ E Sc) | split; [exact (dm_cstab _ _ _ E' Sc') |]].
  destruct H as [(cf & cf' & L & L' & Hs & Ha) | (e & N & N')].
  - left; exists cf, cf'; split; [exact (dcidp _ _ _ _ E L) | split; [exact (dcidp _ _ _ _ E' L') | split; [exact Hs |]]].
    apply (XP b _ _ _ _ Ha); [apply dsim_idpath, E | apply dsim_idpath, E' | apply creg_idpath, Rd | apply creg_idpath, Rd'].
  - right; exists e; split; [exact (dcneut_id _ _ _ _ E N) | exact (dcneut_id _ _ _ _ E' N')].
Qed.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_move : forall j, j < l -> dresp dsim (U j).

Local Ltac hd H := let Hh := fresh "Hh" in pose proof (dclo_head _ _ _ _ _ _ _ H) as Hh; simpl in Hh.
(** The relation at one regular computation. *)
Local Ltac dref := solve [apply dsim_refl; reg].

Theorem teq_move A rho delta A' rho' delta' R :
  teq_ l U A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  (forall b X rX dX X' rX' dX', cereg rX -> cereg rX' ->
     dclo b X rX dX A rho delta -> dclo b X' rX' dX' A' rho' delta' ->
     teq_ l U X rX dX X' rX' dX' R) /\ dresp dsim R.
Proof.
  induction 1; intros Gr Gr'.
  - split; [intros b X rX dX X' rX' dX' G G' HX HX' |].
    + destruct X, X'; hd HX; hd HX'; try contradiction; apply teq_bool, H.
    + apply (dresp_releq _ _ _ H); intros b c c' d d' Hc; apply bool_rel_dsim, Hc.
  - split; [intros b X rX dX X' rX' dX' G G' HX HX' |].
    + destruct X, X'; hd HX; hd HX'; try contradiction; apply teq_s1, H.
    + apply (dresp_releq _ _ _ H); intros b c c' d d' Hc; apply s1_rel_dsim, Hc.
  - split; [intros b X rX dX X' rX' dX' G G' HX HX' |].
    + destruct X, X'; hd HX; hd HX'; try contradiction; apply teq_nat, H.
    + apply (dresp_releq _ _ _ H); intros b c c' d d' Hc; apply nat_rel_dsim, Hc.
  - split; [intros b X rX dX X' rX' dX' G G' HX HX' |].
    + destruct X, X'; hd HX; hd HX'; try contradiction; apply teq_empty, H.
    + apply (dresp_releq _ _ _ H); intros b c c' d d' Hc; apply empty_rel_dsim, Hc.
  - split; [intros b X rX dX X' rX' dX' G G' HX HX' |].
    + destruct X, X'; hd HX; hd HX'; try contradiction; apply teq_unit, H.
    + apply (dresp_releq _ _ _ H); intros b c c' d d' Hc; apply unit_rel_dsim, Hc.
  - split; [intros b X rX dX X' rX' dX' G G' HX HX' |].
    + destruct X, X'; hd HX; hd HX'; try contradiction; subst; apply teq_univ; assumption.
    + apply (dresp_releq _ _ _ H0), U_move, H.
  - (* Π *)
    assert (CA : forall xi sigma a a', RA xi sigma a a' -> creg a /\ creg a')
      by (intros xi sigma a a' Ha; exact (teq_creg l U U_creg _ _ _ _ _ _ _ (H xi sigma) _ _ Ha)).
    assert (HB : forall xi sigma a a', RA xi sigma a a' -> _)
      by (intros xi sigma a a' Ha; destruct (CA _ _ _ _ Ha); apply H2; [exact Ha | reg | reg]).
    clear H2; split.
    + intros b X rX dX X' rX' dX' G G' HX HX'.
      destruct X as [| X1 Y1 | | | | | | | | | | |], X' as [| X1' Y1' | | | | | | | | | | |]; hd HX; hd HX'; try contradiction.
      apply (teq_pi _ _ _ _ _ _ _ _ _ _ RA RB); [| | exact H3].
      * intros xi sigma; apply (proj1 (H0 xi sigma ltac:(reg) ltac:(reg)) b); [reg | reg | eapply dclo_pi_dom, dclo_kripke, HX | eapply dclo_pi_dom, dclo_kripke, HX'].
      * intros xi sigma a a' Ha; destruct (CA _ _ _ _ Ha).
        apply (proj1 (HB _ _ _ _ Ha) b); [reg | reg | eapply dclo_pi_cod; [eapply dclo_kripke, HX | dref]
                                     | eapply dclo_pi_cod; [eapply dclo_kripke, HX' | dref]].
    + apply (dresp_releq _ _ _ H3); intros b c c' d d' (Cc & Cc' & Hf) Ed Ed' Rd Rd'.
      split; [exact Rd | split; [exact Rd' |]].
      intros xi sigma a a' Ha; destruct (CA _ _ _ _ Ha) as [Ca Ca'].
      apply (proj2 (HB _ _ _ _ Ha) b _ _ _ _ (Hf _ _ _ _ Ha)); [apply dsim_capp; [apply dsim_ren, dsim_shift, Ed | dref] | apply dsim_capp; [apply dsim_ren, dsim_shift, Ed' | dref] | reg | reg].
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
      destruct X as [| | X1 Y1 | | | | | | | | | |], X' as [| | X1' Y1' | | | | | | | | | |]; hd HX; hd HX'; try contradiction.
      apply (teq_sigma _ _ _ _ _ _ _ _ _ _ RA0 RB0 RA RB).
      * apply (MA0 b); [reg | reg | apply (dclo_sigma_fst _ _ _ _ _ _ _ _ _ HX)
                                  | apply (dclo_sigma_fst _ _ _ _ _ _ _ _ _ HX')].
      * intros a a' Ha; destruct (CA0 _ _ Ha).
        apply (proj1 (HB0 _ _ Ha) b); [reg | reg | apply (dclo_sigma_snd _ _ _ _ _ _ _ _ _ _ _ HX)
                                       | apply (dclo_sigma_snd _ _ _ _ _ _ _ _ _ _ _ HX')]; dref.
      * intros xi sigma; apply (proj1 (HA xi sigma) b); [reg | reg | eapply dclo_sigma_fst, dclo_kripke, HX | eapply dclo_sigma_fst, dclo_kripke, HX'].
      * intros xi sigma a a' Ha; destruct (CA _ _ _ _ Ha).
        apply (proj1 (HB _ _ _ _ Ha) b); [reg | reg | eapply dclo_sigma_snd; [eapply dclo_kripke, HX | dref]
                                     | eapply dclo_sigma_snd; [eapply dclo_kripke, HX' | dref]].
      * intros xi sigma a a' Ha e' He'; destruct (CA _ _ _ _ Ha).
        apply (proj2 (HB _ _ _ _ Ha) b _ _ _ _ (H6 _ _ _ _ Ha _ He')); [| | reg | reg]; apply dclo_reflect;
          [eapply dclo_sigma_snd; [eapply dclo_kripke, HX | dref]
          |eapply dclo_sigma_snd; [eapply dclo_kripke, HX' | dref]].
      * intros c c'; rewrite (H7 c c').
        split; intros (Cc & Cc' & Ha & Hb & Hn & Hs); (do 4 (split; [assumption |])); (split; [| exact Hs]);
          intros d xi sigma m A1 B1 r1 d1 e Hd Hm a a' Ha2 e' He'; destruct (CA _ _ _ _ Ha2);
          assert (creg d) by (destruct Hd as [-> | ->]; assumption);
          [apply (proj2 (HB _ _ _ _ Ha2) b _ _ _ _ (Hn d xi sigma m A1 B1 r1 d1 e Hd Hm a a' Ha2 e' He'))
          |apply (proj2 (HB _ _ _ _ Ha2) (negb b) _ _ _ _ (Hn d xi sigma m A1 B1 r1 d1 e Hd Hm a a' Ha2 e' He'))];
          try dref; try reg; try apply dsim_flip; apply dclo_reflect;
          apply (dclo_sigma_snd _ _ _ _ _ _ _ _ _ _ _ (dclo_kripke _ _ _ _ _ _ _ _ _ HX)); dref.
    + apply (dresp_releq _ _ _ H7); intros b c c' d d' (Cc & Cc' & Ha & Hb & Hn & Hs) Ed Ed' Rd Rd'.
      assert (Ha' : RA0 (cfst d) (cfst d'))
        by (apply (XA0 b _ _ _ _ Ha); [apply dsim_fst, Ed | apply dsim_fst, Ed' | reg | reg]).
      destruct (CA0 _ _ Ha) as [Ca Ca'], (CA0 _ _ Ha') as [Da Da'].
      (* The family's relation at the first components, by irrelevance
         against its derivation moved to those of [d] and [d']. *)
      assert (K : teq_ l U B (ccons (cfst d) rho) delta B' (ccons (cfst d') rho') delta'
                    (RB0 (cfst c) (cfst c')))
        by (apply (proj1 (HB0 _ _ Ha) b); [reg | reg | apply dclo_ccons; [exact Gr | apply dsim_fst, Ed]
                                          | apply dclo_ccons; [exact Gr' | apply dsim_fst, Ed']]).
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
        destruct (dclo_cne _ _ _ _ _ _ _ _ _ R0 C0 E0 Hm) as (m2 & A2 & r2 & d2 & Hm2 & Hcl).
        hd Hcl; destruct A2 as [| | A2 B2 | | | | | | | | | |]; try contradiction.
        apply (proj2 (HB _ _ _ _ Ha2) b _ _ _ _ (Hn c0 xi sigma m2 A2 B2 r2 d2 e Hc0 Hm2 a a' Ha2 e' He'));
          [dref | | reg | reg].
        apply dclo_reflect, (dclo_sigma_snd _ _ _ _ _ _ _ _ _ _ _ (dclo_ren _ _ _ _ _ _ _ xi Hcl)), dsim_refl; reg.
      * intros d0 xi sigma a Hd Ha2.
        assert (Hcd : exists c0, (c0 = c \/ c0 = c') /\ dsim b d0 c0 /\ creg c0 /\ creg d0)
          by (destruct Hd as [-> | ->]; [exists c; split; [left; reflexivity | split; [| split]; assumption]
                                         | exists c'; split; [right; reflexivity | split; [| split]; assumption]]).
        destruct Hcd as (c0 & Hc0 & E0 & R0 & R0'); destruct (CA _ _ _ _ Ha2) as [Ca2 Cf].
        assert (E1 : dsim b (cfst (cren xi (comp_shift sigma d0))) (cfst (cren xi (comp_shift sigma c0))))
          by (apply dsim_fst, dsim_ren, dsim_shift, E0).
        assert (Ha3 : RA xi sigma a (cfst (cren xi (comp_shift sigma c0))))
          by (apply (proj2 (HA xi sigma) (negb b) _ _ _ _ Ha2); [dref | apply dsim_flip, E1 | reg | reg]).
        assert (Q2 : releq (RB xi sigma a (cfst (cren xi (comp_shift sigma c0))))
                       (RB xi sigma a (cfst (cren xi (comp_shift sigma d0))))).
        { assert (M1 : cereg (ccons a (cenv_ren xi (cenv_shift sigma rho)))) by reg.
          assert (M2 : cereg (ccons (cfst (cren xi (comp_shift sigma d0))) (cenv_ren xi (cenv_shift sigma rho'))))
            by reg.
          exact (teq_irrel l U _ _ _ _ _ _ _ U_creg (H4 _ _ _ _ Ha3) (cereg_mono _ M1) l U _ _ _ _
                   (H4 _ _ _ _ Ha2) (cereg_mono _ M2) (fun j _ _ => releq_refl _)). }
        apply Q2, (proj2 (HB _ _ _ _ Ha3) b _ _ _ _ (Hs c0 xi sigma a Hc0 Ha3));
          [apply dsim_snd_at; [apply dsim_ren, dsim_shift, E0 | dref] | apply dsim_snd, dsim_ren, dsim_shift, E0
          | apply creg_snd_at; reg | reg].
  - (* paths *)
    destruct (IHteq_1 Gr Gr') as [M0 X0], (IHteq_2 Gr Gr') as [M1 X1]; clear IHteq_1 IHteq_2.
    pose proof (fun sigma r => H0 sigma r (cereg_shift sigma _ Gr) (cereg_shift sigma _ Gr')) as HA.
    clear H0; split.
    + intros b X rX dX X' rX' dX' G G' HX HX'.
      destruct X as [| | | X2 x0 x1 | | | | | | | | |], X' as [| | | X2' x0' x1' | | | | | | | | |]; hd HX; hd HX'; try contradiction.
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
          by (intros y Cy; exact (dresp_iff RA0 b y _ y _ X0 Cy (creg_eval _ _ _ Gr) Cy (creg_eval _ _ _ G) (dsim_refl b y Cy) E0)).
        assert (Q1 : forall y, creg y -> RA1 y (ceval a1 rho delta) <-> RA1 y (ceval x1 rX dX))
          by (intros y Cy; exact (dresp_iff RA1 b y _ y _ X1 Cy (creg_eval _ _ _ Gr) Cy (creg_eval _ _ _ G) (dsim_refl b y Cy) E1)).
        split; intros (Cc & Cc' & Hp & P0 & P0' & P1 & P1'); (do 3 (split; [assumption |]));
          (split; [apply Q0; [reg | assumption] | split; [apply Q0; [reg | assumption] |
           split; [apply Q1; [reg | assumption] | apply Q1; [reg | assumption]]]]).
    + apply (dresp_releq _ _ _ H5); intros b c c' d d' (Cc & Cc' & Hp & P0 & P0' & P1 & P1') Ed Ed' Rd Rd'.
      split; [exact Rd | split; [exact Rd' | split]].
      * intros sigma r; apply (proj2 (HA sigma r) b _ _ _ _ (Hp sigma r));
          [apply dsim_papp, dsim_shift, Ed | apply dsim_papp, dsim_shift, Ed' | reg | reg].
      * split; [apply (X0 b _ _ _ _ P0) | split; [apply (X0 b _ _ _ _ P0') |
          split; [apply (X1 b _ _ _ _ P1) | apply (X1 b _ _ _ _ P1')]]];
          first [apply dsim_papp; assumption | solve [dref] | reg].
  - (* sums *)
    pose proof (fun xi sigma => H0 xi sigma (cereg_ren xi _ (cereg_shift sigma _ Gr))
                                  (cereg_ren xi _ (cereg_shift sigma _ Gr'))) as HA.
    pose proof (fun xi sigma => H2 xi sigma (cereg_ren xi _ (cereg_shift sigma _ Gr))
                                  (cereg_ren xi _ (cereg_shift sigma _ Gr'))) as HB.
    clear H0 H2; split.
    + intros b X rX dX X' rX' dX' G G' HX HX'.
      destruct X as [| | | | | | | | | | | X1 Y1 |], X' as [| | | | | | | | | | | X1' Y1' |]; hd HX; hd HX'; try contradiction.
      apply (teq_sum _ _ _ _ _ _ _ _ _ _ RA RB).
      * intros xi sigma; apply (proj1 (HA xi sigma) b); [reg | reg | eapply dclo_sum_l, dclo_kripke, HX | eapply dclo_sum_l, dclo_kripke, HX'].
      * intros xi sigma; apply (proj1 (HB xi sigma) b); [reg | reg | eapply dclo_sum_r, dclo_kripke, HX | eapply dclo_sum_r, dclo_kripke, HX'].
      * intros c c'; rewrite (H3 c c').
        split; intros (Cc & Cc' & Hs & Hn); (do 3 (split; [assumption |]));
          intros d xi sigma tau m A1 B1 r1 d1 e Hd Hm e' He';
          assert (creg d) by (destruct Hd as [-> | ->]; assumption);
          destruct (Hn d xi sigma tau m A1 B1 r1 d1 e Hd Hm e' He') as [Na Nb]; split;
          [apply (proj2 (HA xi (dcomp tau sigma)) b _ _ _ _ Na) | apply (proj2 (HB xi (dcomp tau sigma)) b _ _ _ _ Nb)
          |apply (proj2 (HA xi (dcomp tau sigma)) (negb b) _ _ _ _ Na) | apply (proj2 (HB xi (dcomp tau sigma)) (negb b) _ _ _ _ Nb)];
          try dref; try reg; try apply dsim_flip; apply dclo_reflect;
          first [eapply dclo_sum_l, dclo_kripke, HX | eapply dclo_sum_r, dclo_kripke, HX].
      * intros xi sigma e' He'; apply (proj2 (HA xi sigma) b _ _ _ _ (H4 xi sigma e' He')); [| | reg | reg];
          apply dclo_reflect; [eapply dclo_sum_l, dclo_kripke, HX | eapply dclo_sum_l, dclo_kripke, HX'].
      * intros xi sigma e' He'; apply (proj2 (HB xi sigma) b _ _ _ _ (H5 xi sigma e' He')); [| | reg | reg];
          apply dclo_reflect; [eapply dclo_sum_r, dclo_kripke, HX | eapply dclo_sum_r, dclo_kripke, HX'].
    + apply (dresp_releq _ _ _ H3); intros b c c' d d' (Cc & Cc' & Hs & Hn) Ed Ed' Rd Rd'.
      split; [exact Rd | split; [exact Rd' | split]].
      * intros xi sigma; apply (dm_sum_at _ _ b _ _ _ _ (proj2 (HA xi sigma)) (proj2 (HB xi sigma)) (Hs xi sigma));
          [apply dsim_ren, dsim_shift, Ed | apply dsim_ren, dsim_shift, Ed' | reg | reg].
      * intros d0 xi sigma tau m A1 B1 r1 d1 e Hd Hm e' He'.
        assert (Hcd : exists c0, (c0 = c \/ c0 = c') /\ dsim b d0 c0 /\ creg c0 /\ creg d0)
          by (destruct Hd as [-> | ->]; [exists c; split; [left; reflexivity | split; [| split]; assumption]
                                         | exists c'; split; [right; reflexivity | split; [| split]; assumption]]).
        destruct Hcd as (c0 & Hc0 & E0 & C0 & R0).
        destruct (dclo_cne _ _ _ _ _ _ _ _ _ R0 C0 E0 Hm) as (m2 & A2 & r2 & d2 & Hm2 & Hcl).
        hd Hcl; destruct A2 as [| | | | | | | | | | | A2 B2 |]; try contradiction.
        destruct (Hn c0 xi sigma tau m2 A2 B2 r2 d2 e Hc0 Hm2 e' He') as [Na Nb]; split.
        -- apply (proj2 (HA xi (dcomp tau sigma)) b _ _ _ _ Na); [dref | | reg | reg].
           apply dclo_reflect, (dclo_sum_l _ _ _ _ _ _ _ _ _ (dclo_kripke _ _ _ _ _ _ _ xi tau Hcl)).
        -- apply (proj2 (HB xi (dcomp tau sigma)) b _ _ _ _ Nb); [dref | | reg | reg].
           apply dclo_reflect, (dclo_sum_r _ _ _ _ _ _ _ _ _ (dclo_kripke _ _ _ _ _ _ _ xi tau Hcl)).
  - (* identity types *)
    pose proof (fun xi sigma => H0 xi sigma (cereg_ren xi _ (cereg_shift sigma _ Gr))
                                  (cereg_ren xi _ (cereg_shift sigma _ Gr'))) as HA.
    pose proof (fun xi sigma => H2 xi sigma (cereg_ren xi _ (cereg_shift sigma _ Gr))
                                  (cereg_ren xi _ (cereg_shift sigma _ Gr'))) as HP.
    clear H0 H2; split.
    + intros b X rX dX X' rX' dX' G G' HX HX'.
      destruct X as [| | | | | | | | | | | | X1 x0 x1], X' as [| | | | | | | | | | | | X1' x0' x1']; hd HX; hd HX'; try contradiction.
      pose proof (fun xi sigma => dclo_id_path _ _ _ _ _ _ _ _ _ _ _ (dclo_kripke _ _ _ _ _ _ _ xi sigma HX)) as PX.
      pose proof (fun xi sigma => dclo_id_path _ _ _ _ _ _ _ _ _ _ _ (dclo_kripke _ _ _ _ _ _ _ xi sigma HX')) as PX'.
      pose proof (fun xi sigma => dclo_path_ends _ _ _ _ _ _ _ _ _ _ _ (PX xi sigma)) as EX.
      pose proof (fun xi sigma => dclo_path_ends _ _ _ _ _ _ _ _ _ _ _ (PX' xi sigma)) as EX'.
      apply (teq_id _ _ _ _ _ _ _ _ _ _ _ _ RA RP).
      * intros xi sigma; apply (proj1 (HA xi sigma) b); [reg | reg | eapply dclo_id_ty, dclo_kripke, HX | eapply dclo_id_ty, dclo_kripke, HX'].
      * intros xi sigma; apply (proj1 (HP xi sigma) b); [reg | reg | apply PX | apply PX'].
      * intros c c'; rewrite (H3 c c').
        split; intros (Cc & Cc' & Hs & Hp & Hn); (do 3 (split; [assumption |])); split.
        -- intros d xi sigma cf Hd Hcf s r Hsat; assert (creg d) by (destruct Hd as [-> | ->]; assumption).
           apply (proj2 (HA xi (dcomp s sigma)) b _ _ _ _ (Hp d xi sigma cf Hd Hcf s r Hsat));
             [dref | apply (EX xi (dcomp s sigma)) | reg | reg].
        -- intros d xi sigma tau m A1 a01 a11 r1 d1 e Hd Hm; assert (creg d) by (destruct Hd as [-> | ->]; assumption).
           destruct (Hn d xi sigma tau m A1 a01 a11 r1 d1 e Hd Hm) as (N0 & N1 & Nr).
           split; [| split; [| intros e' He']];
             [apply (proj2 (HA xi (dcomp tau sigma)) b _ _ _ _ N0) | apply (proj2 (HA xi (dcomp tau sigma)) b _ _ _ _ N1)
             |apply (proj2 (HA xi (dcomp tau sigma)) b _ _ _ _ (Nr e' He'))];
             try dref; try reg; first [apply (EX xi (dcomp tau sigma)) | apply dclo_reflect; eapply dclo_id_ty, dclo_kripke, HX].
        -- intros d xi sigma cf Hd Hcf s r Hsat; assert (creg d) by (destruct Hd as [-> | ->]; assumption).
           apply (proj2 (HA xi (dcomp s sigma)) (negb b) _ _ _ _ (Hp d xi sigma cf Hd Hcf s r Hsat));
             [dref | apply dsim_flip, (EX xi (dcomp s sigma)) | reg | reg].
        -- intros d xi sigma tau m A1 a01 a11 r1 d1 e Hd Hm; assert (creg d) by (destruct Hd as [-> | ->]; assumption).
           destruct (Hn d xi sigma tau m A1 a01 a11 r1 d1 e Hd Hm) as (N0 & N1 & Nr).
           split; [| split; [| intros e' He']];
             [apply (proj2 (HA xi (dcomp tau sigma)) (negb b) _ _ _ _ N0) | apply (proj2 (HA xi (dcomp tau sigma)) (negb b) _ _ _ _ N1)
             |apply (proj2 (HA xi (dcomp tau sigma)) (negb b) _ _ _ _ (Nr e' He'))];
             try dref; try reg; apply dsim_flip;
             first [apply (EX xi (dcomp tau sigma)) | apply dclo_reflect; eapply dclo_id_ty, dclo_kripke, HX].
      * intros xi sigma; apply (proj2 (HA xi sigma) b _ _ _ _ (H4 xi sigma)); [apply (EX xi sigma) | apply (EX' xi sigma) | reg | reg].
      * intros xi sigma; apply (proj2 (HA xi sigma) b _ _ _ _ (H5 xi sigma)); [apply (EX xi sigma) | apply (EX' xi sigma) | reg | reg].
      * intros xi sigma e' He'; apply (proj2 (HA xi sigma) b _ _ _ _ (H6 xi sigma e' He')); [| | reg | reg];
          apply dclo_reflect; [eapply dclo_id_ty, dclo_kripke, HX | eapply dclo_id_ty, dclo_kripke, HX'].
    + apply (dresp_releq _ _ _ H3); intros b c c' d d' (Cc & Cc' & Hs & Hp & Hn) Ed Ed' Rd Rd'.
      assert (Hcd : forall d0, d0 = d \/ d0 = d' -> exists c0, (c0 = c \/ c0 = c') /\ dsim b d0 c0 /\ creg c0 /\ creg d0)
        by (intros d0 [-> | ->]; [exists c; split; [left; reflexivity | split; [| split]; assumption]
                                 | exists c'; split; [right; reflexivity | split; [| split]; assumption]]).
      split; [exact Rd | split; [exact Rd' | split; [| split]]].
      * intros xi sigma; apply (dm_id_at _ b _ _ _ _ (proj2 (HP xi sigma)) (Hs xi sigma));
          [apply dsim_ren, dsim_shift, Ed | apply dsim_ren, dsim_shift, Ed' | reg | reg].
      * intros d0 xi sigma cf Hd Hcf s r Hsat; destruct (Hcd d0 Hd) as (c0 & Hc0 & E0 & C0 & R0).
        pose proof (dcidp _ _ _ _ (dsim_flip _ _ _ (dsim_shift _ sigma _ _ E0)) Hcf) as Hcf0.
        apply (proj2 (HA xi (dcomp s sigma)) b _ _ _ _ (Hp c0 xi sigma cf Hc0 Hcf0 s r Hsat)); [| dref | reg | reg].
        apply dsim_papp, dsim_idpath, dsim_ren, dsim_shift, E0.
      * intros d0 xi sigma tau m A1 a01 a11 r1 d1 e Hd Hm; destruct (Hcd d0 Hd) as (c0 & Hc0 & E0 & C0 & R0).
        destruct (dclo_cne _ _ _ _ _ _ _ _ _ R0 C0 E0 Hm) as (m2 & A2 & r2 & d2 & Hm2 & Hcl).
        hd Hcl; destruct A2 as [| | | | | | | | | | | | A2 a02 a12]; try contradiction.
        pose proof (dclo_kripke _ _ _ _ _ _ _ xi tau Hcl) as Hcl'.
        destruct (dclo_path_ends _ _ _ _ _ _ _ _ _ _ _ (dclo_id_path _ _ _ _ _ _ _ _ _ _ _ Hcl')) as [E1 E2].
        destruct (Hn c0 xi sigma tau m2 A2 a02 a12 r2 d2 e Hc0 Hm2) as (N0 & N1 & Nr).
        split; [| split; [| intros e' He']];
          [apply (proj2 (HA xi (dcomp tau sigma)) b _ _ _ _ N0) | apply (proj2 (HA xi (dcomp tau sigma)) b _ _ _ _ N1)
          |apply (proj2 (HA xi (dcomp tau sigma)) b _ _ _ _ (Nr e' He'))];
          try dref; try reg; first [exact E1 | exact E2 | apply dclo_reflect, (dclo_id_ty _ _ _ _ _ _ _ _ _ _ _ Hcl')].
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
      destruct X as [| | | | x T1 g B1 | | | | | | | |], X' as [| | | | x' T1' g' B1' | | | | | | | |]; hd HX; hd HX'; try contradiction.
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
          apply dsim_capp; try dref; apply dsim_fst;
          [apply (dclo_glue_f _ _ _ _ _ _ _ _ _ _ _ _ _ (dclo_shift _ _ _ _ _ _ _ sigma HX))
          |apply (dclo_glue_f _ _ _ _ _ _ _ _ _ _ _ _ _ (dclo_shift _ _ _ _ _ _ _ sigma HX'))].
      * apply (clause_move (fun c d => dsim b d c) (fun c d => dsim (negb b) d c) RB0 (fun c => cunglue a rho delta (ceval f rho delta) c)
          (fun c => cunglue a rho delta (ceval f rho delta) c)
          (fun c => cunglue a' rho' delta' (ceval f' rho' delta') c) _ _ _
          (fun c c' => forall s, decide [] (csubst (dcomp s delta) a) = true -> RT s (comp_shift s c) (comp_shift s c'))
          _ (XB0 b) (XB0 (negb b)) (fun c d => dsim_flip b d c)); [intros c0 C0; cbv beta; split; [| split; reg] .. | | exact H10];
          [(apply (dclo_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HX), dsim_refl; assumption) ..
          | apply (dclo_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HX'), dsim_refl; assumption
          | intros c0 c0' HP s Hs; apply HP; rewrite Ds; exact Hs].
      * apply (clause_move (fun c d => dsim b d c) (fun c d => dsim (negb b) d c) RB0 (fun c => cunglue a' rho' delta' (ceval f' rho' delta') c)
          (fun c => cunglue a rho delta (ceval f rho delta) c)
          (fun c => cunglue a' rho' delta' (ceval f' rho' delta') c) _ _ _
          (fun c c' => forall s, decide [] (csubst (dcomp s delta) a) = true -> RT s (comp_shift s c) (comp_shift s c'))
          _ (XB0 b) (XB0 (negb b)) (fun c d => dsim_flip b d c)); [intros c0 C0; cbv beta; split; [| split; reg] .. | | exact H11];
          [apply (dclo_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HX'), dsim_refl; assumption
          | apply (dclo_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HX), dsim_refl; assumption
          | apply (dclo_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HX'), dsim_refl; assumption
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
          [(apply (dclo_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HXs), dsim_refl; assumption) ..
          | apply (dclo_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HXs'), dsim_refl; assumption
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
          [apply (dclo_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HXs'), dsim_refl; assumption
          | apply (dclo_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HXs), dsim_refl; assumption
          | apply (dclo_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HXs'), dsim_refl; assumption
          | intros c0 c0' HP s Hs1; apply HP; rewrite (proj2 (Dss sigma)); exact Hs1].
      * intros c c'; rewrite (H14 c c').
        split; intros (Cc & Cc' & Hb & Ht); (split; [exact Cc | split; [exact Cc' | split]]);
          [apply (XB0 b _ _ _ _ Hb) | intros sigma Hs; apply Ht; rewrite <- Ds; exact Hs
          | apply (XB0 (negb b) _ _ _ _ Hb) | intros sigma Hs; apply Ht; rewrite Ds; exact Hs];
          try reg; try apply dsim_flip; apply (dclo_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HX), dsim_refl; assumption.
      * intros sigma Hs; rewrite Ds in Hs; apply (proj1 (HE sigma Hs) b); [reg | reg | |]; apply dclo_shift;
          [apply (dclo_glue_equiv _ _ _ _ _ _ _ _ _ _ _ _ _ HX) | apply (dclo_glue_equiv _ _ _ _ _ _ _ _ _ _ _ _ _ HX')].
      * intros sigma Hs; rewrite Ds in Hs.
        apply (proj2 (HE sigma Hs) b _ _ _ _ (H17 sigma Hs)); [| | reg | reg];
          [apply (dclo_glue_f _ _ _ _ _ _ _ _ _ _ _ _ _ (dclo_shift _ _ _ _ _ _ _ sigma HX))
          |apply (dclo_glue_f _ _ _ _ _ _ _ _ _ _ _ _ _ (dclo_shift _ _ _ _ _ _ _ sigma HX'))].
    + apply (dresp_releq _ _ _ H14); intros b c c' d d' (Cc & Cc' & Hb & Ht) Ed Ed' Rd Rd'.
      split; [exact Rd | split; [exact Rd' | split]].
      * apply (XB0 b _ _ _ _ Hb); [apply dm_unglue; [exact Gr | exact Ed] | apply dm_unglue; [exact Gr | exact Ed'] | reg | reg].
      * intros sigma Hs; apply (proj2 (HT sigma Hs) b _ _ _ _ (Ht sigma Hs));
          [apply dsim_shift, Ed | apply dsim_shift, Ed' | reg | reg].
  - (* Glue types on their cofibration *)
    destruct (IHteq_ Gr Gr') as [K P]; split; [| exact P].
    intros b X rX dX X' rX' dX' G G' HX HX'.
    destruct X as [| | | | x T1 g B1 | | | | | | | |]; hd HX; try contradiction.
    apply teq_glue_l; [rewrite (proj1 (dclo_glue_dec _ _ _ _ _ _ _ _ _ _ _ _ _ HX)); exact H |].
    apply (K b); [reg | reg | apply (dclo_glue_T _ _ _ _ _ _ _ _ _ _ _ _ _ HX) | exact HX'].
  - destruct (IHteq_ Gr Gr') as [K P]; split; [| exact P].
    intros b X rX dX X' rX' dX' G G' HX HX'.
    destruct X' as [| | | | x' T1' g' B1' | | | | | | | |]; hd HX'; try contradiction.
    apply teq_glue_r; [apply (proj2 (dlhead _ _ _ _ _ _ _ HX)), H
                      | rewrite (proj1 (dclo_glue_dec _ _ _ _ _ _ _ _ _ _ _ _ _ HX')); exact H0 |].
    apply (K b); [reg | reg | exact HX | apply (dclo_glue_T _ _ _ _ _ _ _ _ _ _ _ _ _ HX')].
  - (* decodings: a code read by a similar computation has a similar
       decoding *)
    pose proof (proj1 H) as (A1 & d1 & Hc).
    split; [| exact (proj2 (H1 _ _ Hc (cereg_code _ _ (creg_eval _ _ _ Gr)) Gr'))].
    intros b X rX dX X' rX' dX' G G' HX HX'.
    destruct X as [| | | | | | | x | | | | |]; hd HX; try contradiction.
    pose proof (dclo_el _ _ _ _ _ _ _ HX) as Ex.
    apply (teq_el_l _ _ _ _ _ _ _ _ Rn); [| | | | exact (cheads_dsim _ _ _ Ex H6)].
    + exact (dm_codes _ _ _ Ex H).
    + intros A2 d2 Hc2; destruct (dm_code_r _ _ _ _ _ _ Ex Hc2) as (A3 & d3 & Hc3).
      apply (proj1 (H1 _ _ Hc3 (cereg_code _ _ (creg_eval _ _ _ Gr)) Gr') b); [reg | reg | | exact HX'].
      apply dclo_code; [reg | reg | exact Ex | exact Hc2 | exact Hc3].
    + intros sigma A2 d2 A3 d3 Hc2 Hc3.
      destruct (dm_code_r _ _ _ _ _ _ Ex Hc2) as (A4 & d4 & Hc4), (dm_code_r _ _ _ _ _ _ Ex Hc3) as (A5 & d5 & Hc5).
      apply (proj1 (H3 _ _ _ _ _ Hc4 Hc5 (cereg_code _ _ (creg_eval _ _ _ Gr))
                      (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr)))) b); [reg | reg | |].
      * apply dclo_code; [reg | reg | exact Ex | exact Hc3 | exact Hc5].
      * apply dclo_shift, dclo_code; [reg | reg | exact Ex | exact Hc2 | exact Hc4].
    + intros sigma A2 d2 x0 Hc2 Hx; destruct (dm_code_r _ _ _ _ _ _ Ex Hc2) as (A3 & d3 & Hc3).
      apply (proj1 (H5 _ _ _ _ Hc3 (proj1 (dccne _ _ _ _ _ Ex) Hx) (cereg_shift _ _ Gr)
                      (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr)))) b); [reg | reg | |].
      * apply dclo_shift, HX.
      * apply dclo_shift, dclo_code; [reg | reg | exact Ex | exact Hc2 | exact Hc3].
  - pose proof (proj1 H0) as (A1 & d1 & Hc).
    split; [| exact (proj2 (H2 _ _ Hc Gr (cereg_code _ _ (creg_eval _ _ _ Gr'))))].
    intros b X rX dX X' rX' dX' G G' HX HX'.
    destruct X' as [| | | | | | | x' | | | | |]; hd HX'; try contradiction.
    pose proof (dclo_el _ _ _ _ _ _ _ HX') as Ex.
    apply (teq_el_r _ _ _ _ _ _ _ _ Rn); [exact (proj2 (dlhead _ _ _ _ _ _ _ HX) H) | | | | | exact (cheads_dsim _ _ _ Ex H7)].
    + exact (dm_codes _ _ _ Ex H0).
    + intros A2 d2 Hc2; destruct (dm_code_r _ _ _ _ _ _ Ex Hc2) as (A3 & d3 & Hc3).
      apply (proj1 (H2 _ _ Hc3 Gr (cereg_code _ _ (creg_eval _ _ _ Gr'))) b); [reg | reg | exact HX |].
      apply dclo_code; [reg | reg | exact Ex | exact Hc2 | exact Hc3].
    + intros sigma A2 d2 A3 d3 Hc2 Hc3.
      destruct (dm_code_r _ _ _ _ _ _ Ex Hc2) as (A4 & d4 & Hc4), (dm_code_r _ _ _ _ _ _ Ex Hc3) as (A5 & d5 & Hc5).
      apply (proj1 (H4 _ _ _ _ _ Hc4 Hc5 (cereg_code _ _ (creg_eval _ _ _ Gr'))
                      (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr')))) b); [reg | reg | |].
      * apply dclo_code; [reg | reg | exact Ex | exact Hc3 | exact Hc5].
      * apply dclo_shift, dclo_code; [reg | reg | exact Ex | exact Hc2 | exact Hc4].
    + intros sigma A2 d2 x0 Hc2 Hx; destruct (dm_code_r _ _ _ _ _ _ Ex Hc2) as (A3 & d3 & Hc3).
      apply (proj1 (H6 _ _ _ _ Hc3 (proj1 (dccne _ _ _ _ _ Ex) Hx) (cereg_shift _ _ Gr')
                      (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr')))) b); [reg | reg | |].
      * apply dclo_shift, HX'.
      * apply dclo_shift, dclo_code; [reg | reg | exact Ex | exact Hc2 | exact Hc3].
  - (* neutral codes *)
    split.
    + intros b X rX dX X' rX' dX' G G' HX HX'.
      destruct X as [| | | | | | | x | | | | |], X' as [| | | | | | | x' | | | | |]; hd HX; hd HX'; try contradiction.
      pose proof (dclo_el _ _ _ _ _ _ _ HX) as Ex; pose proof (dclo_el _ _ _ _ _ _ _ HX') as Ex'.
      assert (N : forall sigma, (exists e, ccne (ceval t rho delta) sigma e) <->
                                (exists e, ccne (ceval x rX dX) sigma e))
        by (intros sigma; split; intros (e & He); exists e; apply (dccne _ _ _ _ _ Ex), He).
      assert (C : forall sigma, (exists A1 d1, ccode (ceval t rho delta) sigma A1 d1) <->
                                (exists A1 d1, ccode (ceval x rX dX) sigma A1 d1))
        by (intros sigma; split; intros (A1 & d1 & Hc);
            [exact (dcode _ _ _ _ _ _ Ex Hc) | exact (dm_code_r _ _ _ _ _ _ Ex Hc)]).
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
        destruct (dm_code_r _ _ _ _ _ _ Ex Hc) as (A2 & d2 & Hc2), (dm_code_r _ _ _ _ _ _ Ex' Hc') as (A2' & d2' & Hc2').
        apply (proj1 (H2 _ _ _ _ _ Hc2 Hc2' (cereg_code _ _ (creg_eval _ _ _ Gr))
                        (cereg_code _ _ (creg_eval _ _ _ Gr'))) b); [reg | reg | |];
          apply dclo_code; first [reg | eassumption].
      * intros c c'; rewrite (H3 c c').
        split; intros (Cc & Cc' & Hs); (split; [exact Cc | split; [exact Cc' |]]);
          intros sigma; destruct (Hs sigma) as [Hn Hcd];
          split; intros X; first [apply Hn, (N sigma), X | apply Hcd, (C sigma), X].
      * intros sigma A1 d1 Hc s; destruct (dm_code_r _ _ _ _ _ _ Ex Hc) as (A2 & d2 & Hc2).
        exact (dm_creadc _ _ _ _ Ex (H4 _ _ _ Hc2 s)).
      * intros sigma s A2 d2 A3 d3 Hc2 Hc3.
        destruct (dm_code_r _ _ _ _ _ _ Ex Hc2) as (A4 & d4 & Hc4), (dm_code_r _ _ _ _ _ _ Ex Hc3) as (A5 & d5 & Hc5).
        apply (proj1 (H6 _ _ _ _ _ _ Hc4 Hc5 (cereg_code _ _ (creg_eval _ _ _ Gr))
                        (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr)))) b); [reg | reg | |].
        -- apply dclo_code; [reg | reg | exact Ex | exact Hc3 | exact Hc5].
        -- apply dclo_shift, dclo_code; [reg | reg | exact Ex | exact Hc2 | exact Hc4].
      * intros sigma A1 d1 Hc s; destruct (dm_code_r _ _ _ _ _ _ Ex' Hc) as (A2 & d2 & Hc2).
        exact (dm_creadc _ _ _ _ Ex' (H7 _ _ _ Hc2 s)).
      * intros sigma s A2 d2 A3 d3 Hc2 Hc3.
        destruct (dm_code_r _ _ _ _ _ _ Ex' Hc2) as (A4 & d4 & Hc4), (dm_code_r _ _ _ _ _ _ Ex' Hc3) as (A5 & d5 & Hc5).
        apply (proj1 (H9 _ _ _ _ _ _ Hc4 Hc5 (cereg_code _ _ (creg_eval _ _ _ Gr'))
                        (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr')))) b); [reg | reg | |].
        -- apply dclo_code; [reg | reg | exact Ex' | exact Hc3 | exact Hc5].
        -- apply dclo_shift, dclo_code; [reg | reg | exact Ex' | exact Hc2 | exact Hc4].
      * intros sigma s A1 d1 y Hc Hy; destruct (dm_code_r _ _ _ _ _ _ Ex Hc) as (A2 & d2 & Hc2).
        apply (proj1 (H11 _ _ _ _ _ Hc2 (proj1 (dccne _ _ _ _ _ Ex) Hy) (cereg_shift _ _ Gr)
                        (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr)))) b); [reg | reg | |].
        -- apply dclo_shift, HX.
        -- apply dclo_shift, dclo_code; [reg | reg | exact Ex | exact Hc | exact Hc2].
      * intros sigma s A1 d1 y Hc Hy; destruct (dm_code_r _ _ _ _ _ _ Ex' Hc) as (A2 & d2 & Hc2).
        apply (proj1 (H13 _ _ _ _ _ Hc2 (proj1 (dccne _ _ _ _ _ Ex') Hy) (cereg_shift _ _ Gr')
                        (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr')))) b); [reg | reg | |].
        -- apply dclo_shift, HX'.
        -- apply dclo_shift, dclo_code; [reg | reg | exact Ex' | exact Hc | exact Hc2].
    + apply (dresp_releq _ _ _ H3); intros b c c' d d' (Cc & Cc' & Hs) Ed Ed' Rd Rd'.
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

End Move.
