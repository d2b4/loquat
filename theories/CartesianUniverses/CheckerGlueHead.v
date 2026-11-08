(** The head of a closure read as a Glue type whose cofibration does
    not hold, for C4's checker, under no cofibration hypotheses. A
    closure equal to such a Glue type is one at its head
    ([teq_glue_head]), so a closure equal to one unfolds at a fuel to
    one ([cwhd_glue], by CheckerHead.v's [cwhd_former]), and a closure
    related to a type equal to one does ([crel_glue]). Such Glue types,
    their parts paired with the fact that their cofibration does not
    hold ([gparts]), are a head of
    CheckerReadHead.v's section [Head]: a type whose normal type is a
    Glue type is equal to one (NfOfInv.v's [nfty_of_inv]), and a type
    equal to one reads as one (InjectivityGlue.v's
    [nbety_glue_parts]), so [read_head] reads a closure's head as one
    ([read_glue]). [read_head]'s unfolding may stop at a closure whose
    cofibration holds at its stage, a Glue type only in its syntax, so
    a second search finds one whose cofibration does not hold there
    ([glue_unfold]). Under hypotheses that entail a solved face's
    equations and not the cofibration, the cofibration does not hold at
    the face's unifier (CheckerPointed.v's [pointed_not_entails]), so
    [read_head_at] reads the head of the closure's instance there as
    such a Glue type ([read_glue_pointed]). Parts (e3d3d3c1),
    (e3d3d3c2) and (e3d3d3d1) of C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, for C4's model, after CheckerHead.v's
    [cwhd_path], NbeNePath.v's [teq_path_head] and CheckerPathHead.v's
    [read_path] and [read_path_pointed].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import FacesCanon.
From Loquat.CartesianUniverses Require Import CheckerCtx NbeNePath CheckerHead CheckerParts CheckerCases CheckerConvFaces CheckerCtxCof CheckerPointed CheckerReadHead InjectivityGlue NfOfInv NfOfNbe Soundness Presupposition.
Import ListNotations.

(** * Closures equal to a Glue type *)

(** A closure equal to a Glue type at its head is a Glue type. *)
Lemma teq_glue_head l a T f B rho delta A2 rho2 delta2 R :
  teq l (TGlue a T f B) rho delta A2 rho2 delta2 R -> lhead (TGlue a T f B) rho delta -> lhead A2 rho2 delta2 ->
  exists a' T' f' B', A2 = TGlue a' T' f' B'.
Proof.
  unfold teq; intros H Hl Hl2; inversion H; subst.
  - do 4 eexists; reflexivity.
  - unfold lhead in Hl; congruence.
  - unfold lhead in Hl2; congruence.
  - match goal with
    | Hc : ccodes _ |- _ => destruct (proj1 Hc) as (A3 & delta3 & Hc0); destruct (Hl2 _ _ Hc0)
    end.
Qed.

(** A closure equal to a Glue type whose cofibration does not hold
    unfolds, at some fuel, to a Glue type equal to it. *)
Theorem cwhd_glue l a T f B rho0 delta0 R C rho delta : cereg rho -> decide [] (csubst delta0 a) = false ->
  teq l (TGlue a T f B) rho0 delta0 C rho delta R ->
  exists m a' T' f' B' rho' delta', cwhd m C rho delta = (TGlue a' T' f' B', rho', delta') /\
    decide [] (csubst delta' a') = false /\ teq l (TGlue a T f B) rho0 delta0 (TGlue a' T' f' B') rho' delta' R.
Proof.
  intros Gr Ha D; destruct (cwhd_former _ (TGlue a T f B) _ _ _
    (fun A2 rho2 delta2 => lhead A2 rho2 delta2 /\ exists a' T' f' B', A2 = TGlue a' T' f' B') _ _ _ Gr Ha
    (fun _ _ _ D Hl => conj Hl (teq_glue_head _ _ _ _ _ _ _ _ _ _ _ D Ha Hl)) D)
    as (m & A1 & r1 & d1 & E & (Hl & a' & T' & f' & B' & ->) & Dm).
  exists m, a', T', f', B', r1, d1; exact (conj E (conj Hl Dm)).
Qed.

(** A closure related to a type equal to a Glue type whose cofibration
    does not hold unfolds, at some fuel, to a Glue type whose
    cofibration does not hold at its stage. *)
Theorem crel_glue Gamma T c X f B A rho delta : crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TGlue c X f B) T -> decide [] c = false ->
  exists m a' T' f' B' rho' delta', cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') /\
    decide [] (csubst delta' a') = false.
Proof.
  intros HC E Hc; destruct (crel_ty_id _ _ _ _ _ (crel_ty_conv _ _ _ _ HC E)) as (Gr & l0 & R0 & D0).
  rewrite <- (csubst_id c) in Hc.
  destruct (cwhd_glue _ _ _ _ _ _ _ _ _ _ _ Gr Hc D0) as (m & a' & T' & f' & B' & rho' & delta' & Ew & Hd & _).
  exists m, a', T', f', B', rho', delta'; exact (conj Ew Hd).
Qed.

(** * Glue types as a head *)

(** The parts of a Glue type whose cofibration does not hold, and the
    hypotheses of CheckerReadHead.v's section [Head] at it. *)
Definition gparts : Type := {p : cof * ty * tm * ty | let '(c, _, _, _) := p in decide [] c = false}.

Definition glue_ty (p : gparts) : ty := let '(c, T, f, B) := proj1_sig p in TGlue c T f B.

Definition glue_ty_of (A : ty) : option gparts :=
  match A with
  | TGlue c T f B =>
      match Bool.bool_dec (decide [] c) false with
      | left H => Some (exist _ (c, T, f, B) H)
      | right _ => None
      end
  | _ => None
  end.

Lemma glue_ty_of_iff A p : glue_ty_of A = Some p <-> A = glue_ty p.
Proof.
  destruct p as [[[[c T] f] B] Hp]; cbn; split.
  - destruct A; cbn; try discriminate.
    destruct (Bool.bool_dec _ _) as [H | H]; [| discriminate]; intros E; injection E as -> -> -> ->; reflexivity.
  - intros ->; cbn; destruct (Bool.bool_dec _ _) as [H | H]; [| contradiction].
    replace H with Hp by apply Eqdep_dec.UIP_dec, Bool.bool_dec; reflexivity.
Qed.

Lemma nbety_glue_ty_inv Gamma T q : wf_ty [] Gamma T -> nbety Gamma T (glue_ty q) ->
  exists p, ty_eq [] Gamma T (glue_ty p).
Proof.
  intros W R; destruct (nfty_of_normty _ _ W) as (N & R' & HN).
  rewrite (nbety_fun _ _ _ _ R' R) in HN.
  destruct q as [[[[a S] s] X] Hq]; cbn in HN.
  destruct (nfty_of_inv _ _ _ HN) as (C0 & Hr & E); cbn [nfty_root] in Hr.
  destruct Hr as (c & T0 & f0 & B0 & es & -> & _ & Hg).
  assert (Nc : ~ entails [] c) by (inversion Hg; assumption).
  exists (exist _ (c, T0, f0, B0) (decide_not_entails _ _ Nc)).
  exact (TE_sym _ _ _ _ E).
Qed.

Lemma nbety_glue_ty_head Gamma T p N : ty_eq [] Gamma T (glue_ty p) -> nbety Gamma T N -> exists q, N = glue_ty q.
Proof.
  destruct p as [[[[c X] f] B] Hp]; cbn; intros E R.
  pose proof (proj2 (ty_eq_wf_ty _ _ _ _ E)) as W.
  destruct (nfty_of_normty _ _ W) as (N0 & R0 & _).
  rewrite (nbety_unique _ _ _ _ _ E R R0).
  destruct (nbety_glue_parts _ _ _ _ _ _ W (decide_false _ _ Hp) R0) as (S' & s & X' & -> & Hg).
  assert (Hb : entails [ccanon c] c) by (inversion Hg; assumption).
  assert (Hq : decide [] (ccanon c) = false)
    by (apply decide_not_entails; intros H; exact (decide_false _ _ Hp (entails_cut _ _ _ H Hb))).
  exists (exist _ (ccanon c, S', s, X') Hq); reflexivity.
Qed.

Lemma crel_glue_ty Gamma T p A rho delta : crel_ty Gamma T (A, rho, delta) -> ty_eq [] Gamma (glue_ty p) T ->
  exists m q rho' delta', cwhd m A rho delta = (glue_ty q, rho', delta').
Proof.
  destruct p as [[[[c X] f] B] Hp]; intros HC E.
  destruct (crel_glue _ _ _ _ _ _ _ _ _ HC E Hp) as (m & a' & T' & f' & B' & rho' & delta' & Ew & Hd).
  assert (Ha : decide [] a' = false)
    by (apply decide_not_entails; intros H; apply (decide_false _ _ Hd), (entails_subst _ _ H delta')).
  exists m, (exist _ (a', T', f', B') Ha), rho', delta'; exact Ew.
Qed.

(** * Unfolding to a Glue closure *)

(** A closure that is a Glue type whose cofibration does not hold at its
    stage, and its parts. *)
Definition glue_clo (C : clo) : option (cof * ty * tm * ty * cenv * stage) :=
  match C with
  | (TGlue a T f B, rho, delta) => if decide [] (csubst delta a) then None else Some (a, T, f, B, rho, delta)
  | _ => None
  end.

Lemma glue_clo_some C a T f B rho delta : glue_clo C = Some (a, T, f, B, rho, delta) ->
  C = (TGlue a T f B, rho, delta) /\ decide [] (csubst delta a) = false.
Proof.
  destruct C as [[A0 r] d]; unfold glue_clo; destruct A0; try (intros E; discriminate E).
  destruct (decide [] (csubst d c)) eqn:Hd; intros E; [discriminate E |]; injection E as -> -> -> -> -> ->; auto.
Qed.

(** A closure related, at a context related to closures, to a type
    equal to a Glue type whose cofibration does not hold unfolds at a
    fuel found by search to a Glue closure whose cofibration does not
    hold at its stage. The unfolding [read_head] finds may stop at one
    whose cofibration holds there, a Glue type only in its syntax. *)
Definition glue_unfold D A rho delta :
  (exists Gamma T, ctx_of [] D Gamma /\ ty_of [] Gamma (A, rho, delta) T /\
    exists c X f B, ~ entails [] c /\ ty_eq [] Gamma T (TGlue c X f B)) ->
  {p : cof * ty * tm * ty * cenv * stage | let '(a', T', f', B', rho', delta') := p in
    decide [] (csubst delta' a') = false /\ exists m, cwhd m A rho delta = (TGlue a' T' f' B', rho', delta')}.
Proof.
  intros Ex; assert (Exg : exists m v, glue_clo (cwhd m A rho delta) = Some v).
  { destruct Ex as (Gamma & T & _ & (_ & HT) & c & X & f & B & Nc & E).
    destruct (crel_glue _ _ _ _ _ _ _ _ _ (crel_ty_of_cof_nil _ _ _ HT) (TE_sym _ _ _ _ E) (decide_not_entails _ _ Nc))
      as (m & a' & T' & f' & B' & rho' & delta' & Ew & Hd).
    exists m, (a', T', f', B', rho', delta'); rewrite Ew; unfold glue_clo; rewrite Hd; reflexivity. }
  destruct (fuel_search _ Exg) as [[[[[[a' T'] f'] B'] rho'] delta'] Hm].
  exists (a', T', f', B', rho', delta'); destruct Hm as (m & Hm); destruct (glue_clo_some _ _ _ _ _ _ _ Hm) as (Ew & Hd).
  exact (conj Hd (ex_intro _ m Ew)).
Defined. (* computes: a decider, run by reduction *)

(** * Reading a closure's head *)

(** Under no hypotheses, a closure related to a type at a context
    related to closures unfolds at some fuel to a closure of a Glue type
    whose cofibration does not hold at its stage, and every type related
    to it is equal to a Glue type whose cofibration does not hold; or no
    type related to it is (CheckerReadHead.v's [read_head] at such Glue
    types, and [glue_unfold]). *)
Definition read_glue D A rho delta :
  (exists Gamma T, ctx_of [] D Gamma /\ ty_of [] Gamma (A, rho, delta) T) ->
  {p : cof * ty * tm * ty * cenv * stage | let '(a', T', f', B', rho', delta') := p in
    decide [] (csubst delta' a') = false /\ (exists m, cwhd m A rho delta = (TGlue a' T' f' B', rho', delta')) /\
    forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T ->
      exists c X f B, ~ entails [] c /\ ty_eq [] Gamma T (TGlue c X f B)}
  + {forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T ->
      forall c X f B, ~ entails [] c -> ~ ty_eq [] Gamma (TGlue c X f B) T}.
Proof.
  intros Ex; destruct (read_head _ _ _ glue_ty_of_iff nbety_glue_ty_inv nbety_glue_ty_head crel_glue_ty _ _ _ _ Ex)
    as [[[[q r0] d0] Hq] | Hn]; [left | right].
  - assert (Hs' : forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T ->
      exists c X f B, ~ entails [] c /\ ty_eq [] Gamma T (TGlue c X f B)).
    { intros Gamma T HG HT; destruct (proj2 Hq _ _ HG HT) as ([[[[c X] f] B] Hc] & E).
      exists c, X, f, B; exact (conj (decide_false _ _ Hc) E). }
    assert (Exg : exists Gamma T, ctx_of [] D Gamma /\ ty_of [] Gamma (A, rho, delta) T /\
      exists c X f B, ~ entails [] c /\ ty_eq [] Gamma T (TGlue c X f B))
      by (destruct Ex as (Gamma & T & HG & HT); exists Gamma, T; exact (conj HG (conj HT (Hs' _ _ HG HT)))).
    destruct (glue_unfold _ _ _ _ Exg) as [[[[[[a' T'] f'] B'] rho'] delta'] [Hd Ew]].
    exists (a', T', f', B', rho', delta'); exact (conj Hd (conj Ew Hs')).
  - intros Gamma T HG HT c X f B Nc.
    exact (Hn _ _ HG HT (exist _ (c, X, f, B) (decide_not_entails _ _ Nc))).
Defined. (* computes: a decider, run by reduction *)

(** Under hypotheses that entail a solved face's equations, a closure
    related to a type is read at the face's unifier: its instance there
    unfolds at some fuel to a closure of a Glue type whose cofibration
    does not hold at its stage, and every type related to the instance
    is equal to a Glue type whose cofibration does not hold; or no type
    related to the closure is equal under the hypotheses to a Glue type
    whose cofibration they do not entail, since its instance at the
    unifier is one whose cofibration does not hold (CheckerPointed.v's
    [pointed_not_entails], and CheckerReadHead.v's [read_head_at] at
    such Glue types). *)
Definition read_glue_pointed phi F theta D A rho delta :
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  (exists Gamma T, ctx_of phi D Gamma /\ ty_of phi Gamma (A, rho, delta) T) ->
  {p : cof * ty * tm * ty * cenv * stage | let '(a', T', f', B', rho', delta') := p in
    decide [] (csubst delta' a') = false /\
    (exists m, cwhd m A (cenv_shift theta rho) (dcomp theta delta) = (TGlue a' T' f' B', rho', delta')) /\
    forall Gamma0 T0, ctx_of [] (map (clo_at theta) D) Gamma0 ->
      ty_of [] Gamma0 (A, cenv_shift theta rho, dcomp theta delta) T0 ->
      exists c X f B, ~ entails [] c /\ ty_eq [] Gamma0 T0 (TGlue c X f B)}
  + {forall Gamma T, ctx_of phi D Gamma -> ty_of phi Gamma (A, rho, delta) T ->
      forall c X f B, ~ entails phi c -> ~ ty_eq phi Gamma (TGlue c X f B) T}.
Proof.
  intros HF Hs He Ex; destruct (read_head_at _ _ _ glue_ty_of_iff nbety_glue_ty_inv nbety_glue_ty_head crel_glue_ty
    _ _ _ _ _ _ _ HF Hs He Ex) as [[[[q r0] d0] Hq] | Hn]; [left | right].
  - assert (Hp' : forall Gamma0 T0, ctx_of [] (map (clo_at theta) D) Gamma0 ->
      ty_of [] Gamma0 (A, cenv_shift theta rho, dcomp theta delta) T0 ->
      exists c X f B, ~ entails [] c /\ ty_eq [] Gamma0 T0 (TGlue c X f B)).
    { intros Gamma0 T0 HG HT; destruct (proj2 Hq _ _ HG HT) as ([[[[c X] f] B] Hc] & E).
      exists c, X, f, B; exact (conj (decide_false _ _ Hc) E). }
    assert (Exg : exists Gamma0 T0, ctx_of [] (map (clo_at theta) D) Gamma0 /\
      ty_of [] Gamma0 (A, cenv_shift theta rho, dcomp theta delta) T0 /\
      exists c X f B, ~ entails [] c /\ ty_eq [] Gamma0 T0 (TGlue c X f B)).
    { destruct Ex as (Gamma & T & HG & HT).
      pose proof (ctx_of_pointed _ _ _ HF Hs He _ _ HG) as HG0; pose proof (ty_of_pointed _ _ _ HF Hs _ _ _ HT) as HT0.
      exists (dctx theta Gamma), (ty_dsubst theta T); exact (conj HG0 (conj HT0 (Hp' _ _ HG0 HT0))). }
    destruct (glue_unfold _ _ _ _ Exg) as [[[[[[a' T'] f'] B'] rho'] delta'] [Hd Ew]].
    exists (a', T', f', B', rho', delta'); exact (conj Hd (conj Ew Hp')).
  - intros Gamma T HG HT c X f B Nc.
    exact (Hn _ _ HG HT (TGlue c X f B) (exist _ (csubst theta c, ty_dsubst theta X, tm_dsubst theta f, ty_dsubst theta B)
      (pointed_not_entails _ _ _ HF Hs He _ Nc)) eq_refl).
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** A Glue type at [i = 0] is read as a Glue type; one at [0 = 0], whose
    cofibration holds, is not. *)
Example glue_ty_of_off f B : exists p, glue_ty_of (TGlue (ceq (dvar 0) d0) TBool f B) = Some p.
Proof. eexists; reflexivity. Qed.

Example glue_ty_of_on f B : glue_ty_of (TGlue (ceq d0 d0) TBool f B) = None.
Proof. reflexivity. Qed.

(** The closure of a Glue type at [i = 0] is a Glue closure at the
    identity stage, and not at the stage that sends [i] to [0], where
    its cofibration holds. *)
Example glue_clo_off f B rho : exists p, glue_clo (TGlue (ceq (dvar 0) d0) TBool f B, rho, dvar) = Some p.
Proof. eexists; reflexivity. Qed.

Example glue_clo_on f B rho : glue_clo (TGlue (ceq (dvar 0) d0) TBool f B, rho, dscons d0 dvar) = None.
Proof. reflexivity. Qed.
