(** The rules of identity types in C5's semantic judgments
    (GluingSemantic.v), but for pairs and J: their formation and the
    code. An identity type's derivation in the gluing family (Gluing.v)
    comes from its closure in the completeness model, at the total
    relations of its carrier and of its path type (GluingTeq.v), and the
    semantic judgments of the carrier, of the path type and of the
    endpoints say that an instance lies in them at every renaming and
    later stage, and that the endpoints are glued and tied at the carrier
    ([gid_at_intro]), as a sum's parts are in GluingSumRules.v. The code
    reads back as the code of its parts' readbacks. Part (n5d5e4a) of
    C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingSumRules.v ([gsum_at_intro],
    [gsem_W_sum], [gsem_T_csum]) and GluingPathParts.v ([gpath_at_intro],
    an endpoint's readback), whose headers give the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianTarget Require Export GluingUniv.
From Loquat.CartesianTarget Require Import GluingPathRules GluingTeq GluingWeaken GluingReflect
  NbeRbId NbeSemCodesId NbePathEnds.
Import ListNotations.

(** * Formation *)

Section Formation.

Variables (phi : list cof) (Gamma : list ty) (A : ty) (a0 a1 : tm).

Local Notation PA := (TPath (ty_dshift A) a0 a1).

(** An identity type's parts at a glued substitution, at their total
    relations: their derivations, the instance's parts in them, the
    endpoints glued and tied, the instance related to the closure, and
    the endpoints' readbacks. *)
Definition gid_at (l : nat) : Prop :=
  forall Delta tau rho delta, genv phi Gamma Delta tau rho delta ->
    (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (gpa l A rho delta xi s) (gea l A rho delta xi s)) /\
    (forall xi s, glu l PA (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (gpa l PA rho delta xi s) (gea l PA rho delta xi s)) /\
    gid_parts A a0 a1 rho delta (gpa l A rho delta) (gea l A rho delta) (gpa l PA rho delta) Delta
      (ty_subst tau (ty_dsubst delta A)) (tm_subst tau (tm_dsubst delta a0)) (tm_subst tau (tm_dsubst delta a1)) /\
    tyof (TId A a0 a1) rho delta Delta (ty_subst tau (ty_dsubst delta (TId A a0 a1))) /\
    forall b, exists n, crb A rho delta (ceval (tend b a0 a1) rho delta) n /\
      nf_of Delta (ty_subst tau (ty_dsubst delta A)) (tm_subst tau (tm_dsubst delta (tend b a0 a1))) n.

Lemma gid_at_intro : wf_ty phi Gamma (TId A a0 a1) -> gsem_ty phi Gamma A ->
  gsem_tm phi Gamma a0 A -> gsem_tm phi Gamma a1 A -> exists l, gid_at l.
Proof.
  intros HT IA I0 I1.
  destruct (wf_id_inv _ _ _ _ _ HT) as (WA & T0 & T1).
  (* The path type, at the carrier shifted past a dimension. *)
  assert (Q : forall tau delta, ty_subst tau (ty_dsubst delta PA) =
      TPath (ty_dshift (ty_subst tau (ty_dsubst delta A))) (tm_subst tau (tm_dsubst delta a0)) (tm_subst tau (tm_dsubst delta a1)))
    by (intros; cbn [ty_dsubst ty_subst]; rewrite ty_dsubst_up_shift, ty_subst_dshift; reflexivity).
  assert (WP : wf_ty phi Gamma PA).
  { apply W_path; [exact (wf_ty_dshift _ _ _ WA) | rewrite ty_dsubst1_shift; exact T0 | rewrite ty_dsubst1_shift; exact T1]. }
  assert (IP : gsem_ty phi Gamma PA).
  { apply (gsem_W_path _ _ _ _ _ WP (gsem_ty_dshift _ _ _ WA IA)); rewrite ty_dsubst1_shift; assumption. }
  pose proof IA as (la & IA'); destruct IP as (lp & IP').
  destruct (genv_cteq_lvl _ _ _ _ (TE_refl _ _ _ HT)) as (k & Hk).
  pose (l := max k (max la lp)).
  assert (Hl : la <= l) by (unfold l; lia).
  assert (Hl' : lp <= l) by (unfold l; lia).
  assert (Hk' : k <= l) by (unfold l; lia).
  exists l; intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & _ & Gr & _).
  pose proof (Hk _ _ _ _ Hg) as (R & D).
  destruct (glu_of_teq _ _ _ _ _ _ _ _ D Gr Gr) as (P0 & E0 & D0).
  destruct (glu_id_inv _ _ _ _ _ _ _ _ _ D0) as (PA0 & EA0 & PP0 & EP0 & DA0 & DP0 & _).
  assert (Rr := fun xi s => cereg_ren xi _ (cereg_shift s rho Gr)).
  assert (TA : forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (gpa l A rho delta xi s) (gea l A rho delta xi s))
    by (intros xi s; exact (glu_total_of l (gels l) (fun j _ => gels_ext l j) _ _ _ (Rr xi s)
      (ex_intro _ _ (ex_intro _ _ (glu_cumu k _ _ _ _ _ _ Hk' (DA0 xi s)))))).
  assert (TP : forall xi s, glu l PA (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (gpa l PA rho delta xi s) (gea l PA rho delta xi s))
    by (intros xi s; exact (glu_total_of l (gels l) (fun j _ => gels_ext l j) _ _ _ (Rr xi s)
      (ex_intro _ _ (ex_intro _ _ (glu_cumu k _ _ _ _ _ _ Hk' (DP0 xi s)))))).
  pose proof (fun Delta tau rho delta H => gty_cumu la _ _ _ _ _ _ Hl (IA' Delta tau rho delta H)) as IA2.
  pose proof (fun Delta tau rho delta H => gty_cumu lp _ _ _ _ _ _ Hl' (IP' Delta tau rho delta H)) as IP2.
  (* An endpoint, glued and tied at the carrier, and its readback. *)
  assert (Hb : forall b, gend (gea l A rho delta) Delta (ty_subst tau (ty_dsubst delta A))
      (tm_subst tau (tm_dsubst delta (tend b a0 a1))) (ceval (tend b a0 a1) rho delta) /\
    exists n, crb A rho delta (ceval (tend b a0 a1) rho delta) n /\
      nf_of Delta (ty_subst tau (ty_dsubst delta A)) (tm_subst tau (tm_dsubst delta (tend b a0 a1))) n).
  { intros b.
    assert (Tb : has_ty phi Gamma (tend b a0 a1) A) by (destruct b; assumption).
    assert (Ib : gsem_tm phi Gamma (tend b a0 a1) A) by (destruct b; assumption).
    destruct (gsem_tm_inst _ _ _ _ IA Ib _ _ _ _ Hg) as (l1 & G).
    pose proof (creg_eval (tend b a0 a1) _ delta Gr) as Rc.
    pose proof (Rr (fun n => n) dvar) as G1.
    pose proof (ceenv_sym _ _ (ceenv_ren_id_shift _ Gr)) as Es.
    pose proof (seq_sym _ _ (dcomp_id_l delta)) as Qs.
    pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gr G1 Es Qs Rc (comp_eq_refl _) G) as G'.
    pose proof (genv_tm_tie _ _ _ _ _ _ _ _ Tb Hg) as Hy.
    pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Tb Hg) as Pe.
    assert (L1 : l <= max l l1) by lia.
    assert (L2 : l1 <= max l l1) by lia.
    split; [split; [| exact Hy] |].
    - exact (gout_of_gl _ _ _ _ _ _ _ _ _ _ _ _ Gr (fun xi s => glu_cumu _ _ _ _ _ _ _ L1 (TA xi s))
        (gl_cumu _ _ _ _ _ _ _ _ _ L2 G')).
    - pose proof (gl_self _ _ _ _ _ _ _ _ _ _ _ G1 Rc (TA (fun n => n) dvar) G') as He.
      destruct (cper_crb_self _ _ _ _ Gr Pe) as (n & Cn).
      exists n; split; [exact Cn |].
      exact (proj2 (glu_grr _ _ _ _ _ _ (TA (fun n => n) dvar) G1) _ _ _ _ _ _ He G' Hy
        (cper_eenv _ _ _ _ _ _ _ Gr G1 Es Qs Pe) (crb_move _ _ _ _ _ _ _ _ Es Qs (comp_eq_refl _) Cn)). }
  destruct (Hb false) as (B0 & n0 & C0 & N0); destruct (Hb true) as (B1 & n1 & C1 & N1).
  split; [exact TA | split; [exact TP | split; [| split; [| intros b; exact (proj2 (Hb b))]]]].
  - split; [exact (genv_ty_rel _ _ _ _ _ _ _ WA Hg) | split; [| exact (Logic.conj B0 B1)]].
    intros sigma xi Theta Hxi HT'.
    pose proof (genv_later sigma xi _ _ _ _ _ _ _ Hg Hxi HT') as Hg'.
    split.
    + rewrite ty_later; exact (gty_at _ _ _ _ _ _ (Rr xi sigma) (IA2 _ _ _ _ Hg')).
    + rewrite <- Q, ty_later; exact (gty_at _ _ _ _ _ _ (Rr xi sigma) (IP2 _ _ _ _ Hg')).
  - destruct (gty_at _ _ _ _ _ _ Gr (IA' _ _ _ _ Hg)) as (PA1 & EA1 & DA & Ha).
    destruct (glu_tyof _ _ _ _ _ _ _ DA Gr _ _ Ha) as (NA & Ra & Na & _).
    pose proof (crbty_id_of _ _ _ _ _ _ _ _ Gr Ra C0 C1) as Rs.
    exists (TId NA n0 n1); split; [exact Rs | split; [exact (nt_id _ _ _ _ _ _ _ Na N0 N1) |]].
    exact (genv_nbety _ _ _ _ _ _ _ _ HT Hg Rs).
Qed.

End Formation.

Theorem gsem_W_id phi Gamma A a0 a1 : wf_ty phi Gamma (TId A a0 a1) -> gsem_ty phi Gamma A ->
  gsem_tm phi Gamma a0 A -> gsem_tm phi Gamma a1 A -> gsem_ty phi Gamma (TId A a0 a1).
Proof.
  intros HT IA I0 I1; destruct (gid_at_intro _ _ _ _ _ HT IA I0 I1) as (l & H).
  apply (gsem_ty_intro _ _ _ l); intros Delta tau rho delta Hg.
  destruct (H _ _ _ _ Hg) as (TA & TP & Hp & Hy & _).
  eexists; eexists; split; [exact (glu_id _ _ _ _ _ _ _ _ _ _ _ _ _ TA TP (gty_same_refl _) (gtm_same_refl _)) |].
  pose proof (genv_wf_ty _ _ _ _ _ _ Hg _ HT) as HT'; cbn [ty_dsubst ty_subst] in HT', Hy |- *.
  split; [exact Hy |]; do 3 eexists; split; [exact (TE_refl _ _ _ HT') | exact Hp].
Qed.

(** * The code *)

Theorem gsem_T_cid phi Gamma l a a0 a1 : has_ty phi Gamma a (TU l) ->
  has_ty phi Gamma a0 (TEl a) -> has_ty phi Gamma a1 (TEl a) ->
  gsem_tm phi Gamma a (TU l) -> gsem_tm phi Gamma a0 (TEl a) -> gsem_tm phi Gamma a1 (TEl a) ->
  gsem_tm phi Gamma (cid a a0 a1) (TU l).
Proof.
  intros Ha T0 T1 Ga G0 G1; pose proof (T_cid _ _ _ _ _ _ Ha T0 T1) as Ht.
  pose proof (W_El _ _ _ _ Ha) as WA.
  pose proof (gsem_W_El _ _ _ _ Ha Ga) as IA.
  pose proof (W_id _ _ _ _ _ WA T0 T1) as HT.
  apply (gsem_code _ _ _ (TId (TEl a) a0 a1)).
  - intros n rho delta; reflexivity.
  - exact Ht.
  - exact (gsem_W_id _ _ _ _ _ HT IA G0 G1).
  - exact (TE_sym _ _ _ _ (TE_El_id _ _ _ _ _ _ Ht)).
  - intros Delta tau rho delta Hg m n Hn; pose proof Hg as (_ & _ & _ & Gr & _).
    destruct (gid_at_intro _ _ _ _ _ HT IA G0 G1) as (k & Hat).
    destruct (Hat _ _ _ _ Hg) as (_ & _ & _ & _ & Hb).
    destruct (Hb false) as (t0 & C0 & N0); destruct (Hb true) as (t1 & C1 & N1).
    destruct (gsem_univ_read _ _ _ _ _ _ _ _ Ha Ga Hg) as (ta & Ua & Na).
    (* The parts' readbacks at the environment shifted by the identity stage. *)
    pose proof (cereg_shift dvar _ Gr) as Gs.
    pose proof (ceenv_sym _ _ (ceenv_shift_dvar _ Gr)) as Es.
    pose proof (seq_sym _ _ (dcomp_id_l delta)) as Qs.
    pose proof (urb_eq _ _ _ _ (proj1 (creg_eval a _ _ Gs)) (comp_eq_eval _ _ _ _ _ Es Qs) Ua) as Ua'.
    pose proof (crb_move _ _ _ _ _ _ _ _ Es Qs (comp_eq_eval _ _ _ _ _ Es Qs) C0) as C0'.
    pose proof (crb_move _ _ _ _ _ _ _ _ Es Qs (comp_eq_eval _ _ _ _ _ Es Qs) C1) as C1'.
    pose proof (urb_cid_of _ _ _ _ _ _ _ _ _ Gr Ua' C0' C1') as U.
    rewrite (urb_read_eq _ _ _ _ _ _ _ (cmono_eval _ _ _ (cereg_mono _ Gr)) Hn U).
    pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ Ht) as Ti.
    cbn [ty_dsubst ty_subst tm_dsubst tm_subst tend] in Ti, N0, N1 |- *.
    exact (nf_cid _ _ _ _ _ _ _ _ _ (Typing.E_refl _ _ _ _ Ti) Na N0 N1).
Qed.

(** * Examples *)

(** The type of paths from [true] to itself in [bool], as an identity
    type, is glued in the empty context. *)
Example gsem_W_id_true : gsem_ty [] [] (TId TBool ttrue ttrue).
Proof.
  pose proof (W_bool [] [] (C_nil [])) as HB.
  pose proof (T_true [] [] (C_nil [])) as Tt.
  exact (gsem_W_id _ _ _ _ _ (W_id _ _ _ _ _ HB Tt Tt) (gsem_W_bool _ _) (gsem_T_true _ _) (gsem_T_true _ _)).
Qed.

(** Its code is glued at the first universe. *)
Example gsem_T_cid_bool : gsem_tm [] [] (cid (cbool 0) ttrue ttrue) (TU 0).
Proof.
  pose proof (T_true [] [] (C_nil [])) as Tt.
  pose proof (TE_sym _ _ _ _ (TE_El_bool [] [] 0 (C_nil []))) as Eb.
  pose proof (gsem_conv _ _ _ _ _ Eb Tt (gsem_T_true _ _)) as Gt.
  exact (gsem_T_cid _ _ _ _ _ _ (T_cbool [] [] 0 (C_nil [])) (T_conv _ _ _ _ _ Tt Eb) (T_conv _ _ _ _ _ Tt Eb)
    (gsem_T_cbool _ _ _ (C_nil [])) Gt Gt).
Qed.
