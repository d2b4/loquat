(** Reflection, gluing, readback and eventual definedness in C3's
    completeness model at [Σ], from the same at its components
    (NbeGlue.v states them at one type).

    Source: Written here, following C2's NbeGlueSigma.v
    (CartesianGlue), with the circle among the types and readings, and
    through it C1c's NbeGlueSigma.v (CartesianPiSigma), with readback's closure taken at its head
    (NbeGlue.v). C1c's file
    follows Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.5 (p. 47), whose proof at function types, from the
    same at the domain and the family, is restated here at [Σ].
    Departure: the gluing law at [Σ] tells a neutral pair from the
    other readings of a related computation at some fuel where it is
    defined, which eventual definedness at the first component provides;
    whether a computation is ever defined is not decidable.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeNePair, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianCircle Require Export NbeNePair.

(** * Readback and definedness at [Σ] *)

Lemma crb_sigma A B : crb_at A -> crb_at B -> crb_at (TSigma A B).
Proof.
  intros IHA IHB; apply crb_at_head.
  intros rho delta A' rho' delta' c c' Hh Gr Gr' T (Rc & Rc' & P1 & P2 & _).
  destruct A' as [| | A' B' | | |]; simpl in T, Hh; try rewrite Hh in T; try contradiction.
  destruct T as (T1 & T2 & _).
  destruct (IHA _ _ _ _ _ _ _ Gr Gr' T1 P1) as (t & Ht & Ht').
  destruct (IHB _ _ _ _ _ _ _ (cereg_ccons _ _ (creg_fst _ Rc) Gr)
              (cereg_ccons _ _ (creg_fst _ Rc') Gr') (T2 _ _ P1) P2) as (u & Hu & Hu').
  exists (pair t u); split; apply crb_pair; assumption.
Qed.

Lemma cdef_sigma A B : cdef_at A -> cdef_at (TSigma A B).
Proof.
  intros DA rho delta c c' Gr T (_ & _ & P1 & _) sigma.
  destruct (DA _ _ _ _ Gr (proj1 T) P1 sigma) as (m & Hm).
  exists m; intros E; apply Hm; unfold cfst; rewrite E; reflexivity.
Qed.

(** * Reflection at [Σ] *)

Lemma crefl_sigma A B : crefl_at A -> crefl_at B -> crefl_at (TSigma A B).
Proof.
  intros IHA IHB rho delta c c' Gr T Rc Rc' H.
  pose proof T as (T1 & T2 & _).
  assert (P1 : cper A rho delta (cfst c) (cfst c')).
  { apply IHA; [exact Gr | exact T1 | apply creg_fst, Rc | apply creg_fst, Rc' |].
    intros sigma; destruct (H sigma) as [(e & Ne & _ & N & N') | P].
    - left; exists (fst e); split; [intros [He | He]; discriminate |]; split; [intros [He | (? & He)]; discriminate |].
      split; eapply cneu_fst; eassumption.
    - right; exact (proj1 (proj2 (proj2 P))). }
  assert (Gs : forall sigma, cereg (cenv_shift sigma rho)) by (intros; apply cereg_shift, Gr).
  assert (P2 : cper B (ccons (cfst c) rho) delta (csnd c) (csnd c')).
  { apply IHB; [apply cereg_ccons; [apply creg_fst, Rc | exact Gr]
               | apply T2, (cper_refl _ _ _ _ _ _ _ _ T1 P1)
               | apply creg_snd, Rc | apply creg_snd, Rc' |].
    intros sigma; destruct (H sigma) as [(e & Ne & _ & N & N') | P].
    - left; exists (snd e); split; [intros [He | He]; discriminate |]; split; [intros [He | (? & He)]; discriminate |].
      pose proof (cper_shift _ _ _ _ _ sigma Gr P1) as Ps.
      assert (Gc : cereg (ccons (comp_shift sigma (cfst c)) (cenv_shift sigma rho)))
        by (apply cereg_ccons; [apply creg_shift, creg_fst, Rc | apply Gs]).
      assert (Gc' : cereg (cenv_shift sigma (ccons (cfst c) rho)))
        by (apply cereg_shift, cereg_ccons; [apply creg_fst, Rc | exact Gr]).
      split; refine (cneu_ext _ _ _ _ _ _ _ _ Gc Gc' (ceenv_shift_ccons _ _ _) (seq_refl _) _);
        eapply cneu_snd; try eassumption.
      exact (cper_refl _ _ _ _ _ _ _ _ (cteq_shift _ _ _ _ _ _ sigma Gr Gr T1) Ps).
    - right; apply cper_shift_snd; try assumption. exact (proj1 (proj2 (proj2 (proj2 P)))). }
  split; [exact Rc | split; [exact Rc' | split; [exact P1 | split; [exact P2 |]]]].
  intros dd xi sigma m A1 B1 rho1 delta1 e Hdd E a a' Ha.
  assert (Rdd : creg dd) by (destruct Hdd as [-> | ->]; assumption).
  destruct (H sigma) as [(e0 & Ne & _ & N & N') | P].
  - destruct Hdd as [-> | ->];
      [exact (clause_cneu _ _ _ _ _ _ _ _ _ _ _ _ _ (Gs sigma) Rc N E xi a a' Ha)
      | exact (clause_cneu _ _ _ _ _ _ _ _ _ _ _ _ _ (Gs sigma) Rc' N' E xi a a' Ha)].
  - assert (Px : cper (TSigma A B) (cenv_shift sigma rho) (dcomp sigma delta)
                   (comp_shift sigma dd) (comp_shift sigma dd))
      by (destruct Hdd as [-> | ->];
          [exact (cper_refl _ _ _ _ _ _ _ _ (cteq_shift _ _ _ _ _ _ sigma Gr Gr T) P)
          | exact (cper_refl _ _ _ _ _ _ _ _ (cteq_shift _ _ _ _ _ _ sigma Gr Gr T)
                     (cper_sym _ _ _ _ _ _ _ _ (cteq_shift _ _ _ _ _ _ sigma Gr Gr T) P))]).
    exact (clause_rcof _ _ _ _ _ _ dd sigma m _ _ _ _ _ (Gs sigma) Rdd Px
             (rcof_shift_id _ _ Rdd) E xi a a' Ha).
Qed.

(** * Gluing at [Σ] *)

Lemma cglue_sigma A B : cdef_at A -> cglue_at A -> cglue_at B -> cglue_at (TSigma A B).
Proof.
  intros DA IHA IHB rho delta c d Gr T Rc Hd H.
  pose proof T as (T1 & T2 & _).
  pose proof Hd as (_ & Rd & Hd1 & Hd2 & Hd3).
  assert (Gs : forall sigma, cereg (cenv_shift sigma rho)) by (intros; apply cereg_shift, Gr).
  assert (P1 : cper A rho delta (cfst c) (cfst d)).
  { apply IHA; [exact Gr | exact T1 | apply creg_fst, Rc | exact Hd1 |].
    intros sigma; destruct (H sigma) as (x & Px & Ax).
    exists (cfst x); split; [exact (proj1 (proj2 (proj2 Px))) |].
    destruct Ax as [Ax | (e & N & Nx)];
      [left; exact (rcof_fst _ _ Ax) | right; exists (fst e); split; eapply cneu_fst; eassumption]. }
  assert (TB : cteq B (ccons (cfst c) rho) delta B (ccons (cfst d) rho) delta) by exact (T2 _ _ P1).
  assert (P2 : cper B (ccons (cfst c) rho) delta (csnd c) (csnd d)).
  { apply IHB; [apply cereg_ccons; [apply creg_fst, Rc | exact Gr]
               | exact (cteq_refl _ _ _ _ _ _ TB) | apply creg_snd, Rc
               | exact (proj2 (cper_teq _ _ _ _ _ _ _ _ TB) Hd2) |].
    intros sigma; destruct (H sigma) as (x & Px & Ax).
    pose proof Px as (Rx & _ & Px1 & Px2 & _).
    pose proof (cteq_shift _ _ _ _ _ _ sigma Gr Gr T) as (Ts1 & Ts2 & _).
    assert (Hxc : cper A (cenv_shift sigma rho) (dcomp sigma delta) (cfst x)
                    (comp_shift sigma (cfst c)))
      by exact (cper_trans _ _ _ _ _ _ _ _ _ Ts1 Px1
                 (cper_shift _ _ _ _ _ sigma Gr (cper_sym _ _ _ _ _ _ _ _ T1 P1))).
    assert (Hcc : cper A (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma (cfst c))
                    (comp_shift sigma (cfst c)))
      by exact (cper_refl _ _ _ _ _ _ _ _ Ts1 (cper_sym _ _ _ _ _ _ _ _ Ts1 Hxc)).
    (* The first projection of [x], read from the identity stage on. *)
    assert (Hcx : cper A (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma (cfst c))
                    (comp_shift dvar (cfst x))).
    { refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cper_sym _ _ _ _ _ _ _ _ Ts1 Hxc));
        first [apply Gs | apply ceenv_refl | apply seq_refl | apply comp_eq_refl
              | apply comp_eq_sym, comp_eq_shift_id, creg_fst, Rx
              | apply creg_shift, creg_fst; assumption]. }
    assert (G0 : cereg (ccons (comp_shift sigma (cfst c)) (cenv_shift sigma rho)))
      by (apply cereg_ccons; [apply creg_shift, creg_fst, Rc | apply Gs]).
    assert (G1 : cereg (cenv_shift sigma (ccons (cfst c) rho)))
      by (apply cereg_shift, cereg_ccons; [apply creg_fst, Rc | exact Gr]).
    exists (csnd x); split.
    - pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ (Ts2 _ _ Hxc)) Px2) as Q.
      exact (cper_ext _ _ _ _ _ _ _ _ _ G0 G1 (ceenv_shift_ccons sigma (cfst c) rho) (seq_refl _)
        (comp_eq_refl _) (comp_eq_sym _ _ (comp_eq_shift_snd _ _ Rd))
        (creg_snd _ Rx) (creg_shift _ _ (creg_snd _ Rd)) Q).
    - refine (cagree_ext _ _ _ _ _ _ _ _ G0 G1 (ceenv_shift_ccons sigma (cfst c) rho)
        (seq_refl _) _).
      destruct Ax as [Ax | (e & N & Nx)].
      + (* [x] reads, at some fuel, something other than [RBot]: a
           neutral pair, whose second projections are neutrals at equal
           families, or another reading, whose second projection does
           not read the first. *)
        destruct (DA _ _ _ _ (Gs sigma) Ts1 Px1 dvar) as (m0 & Hm0).
        assert (Hx0 : x m0 dvar <> RBot)
          by (intros E; apply Hm0; unfold cfst; rewrite E; reflexivity).
        destruct (rsig_dec (x m0 dvar)) as [S | NS].
        * right. destruct (x m0 dvar) as [| A0 rho0 delta0 e0 | | | | | |] eqn:Ex;
            try contradiction.
          destruct A0 as [| | A1 B1 | | |]; try contradiction.
          destruct (proj2 Ax m0) as (m1 & Hl); rewrite Ex in Hl.
          destruct (rle_ne_inv _ _ _ _ _ Hl) as (rho1 & delta1 & E1 & _).
          exists (snd e0); split.
          -- apply (cneu_snd_at _ _ _ _ _ A1 B1 (cne_env c sigma) delta1 e0 _ Rc (cereg_cne _ _ Rc)
                      (rcof_ne_self _ _ _ _ _ _ _ (proj1 Rc) E1)).
             ++ exact (clause_rcof0 _ _ _ _ _ _ c sigma m1 _ _ _ _ _ _ _ (Gs sigma) Rc Px Ax E1 Hcc).
             ++ apply creg_shift, creg_fst, Rc.
          -- apply (cneu_snd_at _ _ _ _ _ A1 B1 (cne_env x dvar) delta0 e0 _ Rx (cereg_cne _ _ Rx)
                      (rcof_ne_self _ _ _ _ _ _ _ (proj1 Rx) Ex)).
             ++ exact (clause_rcof0 _ _ _ _ _ _ x dvar m0 _ _ _ _ _ _ _ (Gs sigma) Rx Px
                         (rcof_refl _) Ex Hcx).
             ++ apply creg_shift, creg_fst, Rc.
        * left; split; intros m.
          -- destruct (proj1 Ax m) as (m' & Hl).
             exists (Nat.max m' m0); apply rle_snd_nsig.
             ++ eapply rle_trans; [exact Hl | apply (proj1 Rx); lia].
             ++ intros S; apply NS, (rle_rsig _ _ (proj1 Rx _ _ (Nat.le_max_r m' m0) dvar) Hx0 S).
          -- destruct (proj2 Ax m) as (m' & Hl). destruct (proj2 Ax m0) as (m1 & Hl1).
             exists (Nat.max m' m1); apply rle_snd_nsig.
             ++ eapply rle_trans; [exact Hl | apply (proj1 Rc); lia].
             ++ intros S; apply NS.
                exact (rle_rsig _ _ (rle_trans _ _ _ Hl1 (proj1 Rc _ _ (Nat.le_max_r m' m1) sigma))
                         Hx0 S).
      + right; exists (snd e); split.
        * exact (cneu_snd _ _ _ _ _ _ _ _ Rc N Hcc).
        * exact (cneu_snd _ _ _ _ _ _ _ _ Rx Nx Hcx). }
  split; [exact Rc | split; [exact Rd | split; [exact P1 | split; [exact P2 |]]]].
  intros dd xi sigma m A1 B1 rho1 delta1 e Hdd E a a' Ha.
  destruct Hdd as [-> | ->];
    [| exact (Hd3 d xi sigma m A1 B1 rho1 delta1 e (or_introl eq_refl) E a a' Ha)].
  destruct (H sigma) as (x & Px & [Ax | (e0 & N & Nx)]).
  - exact (clause_rcof _ _ _ _ _ _ c sigma m _ _ _ _ _ (Gs sigma) Rc Px Ax E xi a a' Ha).
  - exact (clause_cneu _ _ _ _ _ _ _ _ _ _ _ _ _ (Gs sigma) Rc N E xi a a' Ha).
Qed.
