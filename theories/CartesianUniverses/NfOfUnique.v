(** Uniqueness up to judgmental equality of the terms related to one
    normal form of C4 (NfOf.v): two terms with a normal form in common
    at one type are judgmentally equal, two with a neutral normal form
    in common have equal types, and two types with a normal type in
    common are equal. The proof is by induction on the first
    derivation, inverting the second by the head of the normal form, as
    C3's. Where C3 inverts an equality of Π, Σ, path and Glue types, here
    the two types have one reading ([nbety_unique]), each derivation
    relates its parts to the parts of that reading, and the induction
    hypothesis at the parts makes them equal. So no inversion of type
    equality is read, which C4 lacks before soundness, and uniqueness
    gives it for types with related parts. At codes, by the congruences
    of the code formers. Part (n4b) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's NfOfUnique.v
    (CartesianCircle), with the readings in place of its inversions of
    type equality, and the cases of NfOf.v that C3 lacks.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NfOfInv, CartesianUniverses.NfOfCtx,
    CartesianUniverses.SysFaces, CartesianUniverses.EquivTyping,
    CartesianUniverses.NbeDistinct, CartesianUniverses.Typing,
    CartesianUniverses.Presupposition,
    CartesianUniverses.TypingInversion, CartesianUniverses.KanTyping,
    CartesianUniverses.CofStability, CartesianUniverses.SysLaws,
    CartesianUniverses.ContextLaws, CartesianUniverses.DimStability,
    CartesianInterval.Faces, CartesianInterval.Instances,
    CartesianInterval.Entailment, CartesianInterval.FaceSystems, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces FaceSystems.
From Loquat.CartesianInterval Require Instances Entailment.
From Loquat.CartesianUniverses Require Export NfOfInv NfOfCtx.
From Loquat.CartesianUniverses Require Import SysFaces EquivTyping NbeDistinct Typing Presupposition
  TypingInversion KanTyping CofStability SysLaws ContextLaws DimStability.
Import ListNotations.

(** * Lemmas *)

(** A variable's type, up to equality. *)
Lemma var_inv phi Gamma n B : has_ty phi Gamma (var n) B ->
  exists X, in_ctx Gamma n X /\ ty_eq phi Gamma X B.
Proof.
  intros H; remember (var n) as w eqn:E; induction H; inversion E; subst.
  - exists A; split; [assumption |].
    pose proof (T_var phi Gamma n A H H0) as Hv; exact (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Hv)).
  - destruct (IHhas_ty eq_refl) as (X & Hn & EX).
    exists X; split; [exact Hn | now apply (TE_trans _ _ _ A)].
Qed.

(** A Glue code's parts at the level of its type. *)
Lemma cglue_inv_lvl Gamma c t f b l : has_ty [] Gamma (cglue c t f b) (TU l) ->
  has_ty [] Gamma b (TU l) /\ has_ty [c] Gamma t (TU l) /\
  has_ty [c] Gamma f (equiv (TEl t) (TEl b)).
Proof.
  assert (Hg : forall phi X, has_ty phi Gamma (cglue c t f b) X ->
    exists j, ty_eq phi Gamma (TU j) X /\ has_ty phi Gamma b (TU j) /\
      has_ty (c :: phi) Gamma t (TU j) /\ has_ty (c :: phi) Gamma f (equiv (TEl t) (TEl b))).
  { intros phi X HX; remember (cglue c t f b) as w eqn:E; induction HX; inversion E; subst.
    - destruct (IHHX eq_refl) as (j & Ej & R).
      exists j; split; [exact (TE_trans _ _ _ _ _ Ej H) | exact R].
    - exists l0; split; [apply TE_refl, W_U, (has_ty_wf_ctx _ _ _ _ HX1) | auto]. }
  intros H; destruct (Hg _ _ H) as (j & Ej & R); rewrite <- (ty_eq_U_level _ _ _ Ej); exact R.
Qed.

(** The last steps of a neutral case: the second term's equality with
    its root, and its type's. *)
Lemma ne_close Gamma u1 w0 u2 A1 A0 A2 :
  tm_eq [] Gamma u1 w0 A1 -> ty_eq [] Gamma A1 A0 -> tm_eq [] Gamma w0 u2 A0 ->
  ty_eq [] Gamma A0 A2 -> tm_eq [] Gamma u1 u2 A1 /\ ty_eq [] Gamma A1 A2.
Proof.
  intros E1 EA E2 EA'; split; [| exact (TE_trans _ _ _ _ _ EA EA')].
  exact (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ E2 (TE_sym _ _ _ _ EA))).
Qed.

(** The first steps of a term's equality with its second, through a
    root and a congruence. *)
Lemma nf_close Gamma u1 c1 c2 w0 u2 A :
  tm_eq [] Gamma u1 c1 A -> tm_eq [] Gamma c1 c2 A -> tm_eq [] Gamma w0 c2 A ->
  tm_eq [] Gamma w0 u2 A -> tm_eq [] Gamma u1 u2 A.
Proof.
  intros E1 E2 E3 E4; apply (E_trans _ _ _ _ _ _ E1), (E_trans _ _ _ _ _ _ E2).
  exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ E3) E4).
Qed.

(** * Uniqueness *)

Theorem nf_of_unique_all :
  (forall Gamma u1 e A1, ne_of Gamma u1 e A1 -> forall u2 A2, ne_of Gamma u2 e A2 ->
     tm_eq [] Gamma u1 u2 A1 /\ ty_eq [] Gamma A1 A2) /\
  (forall Gamma A u1 t, nf_of Gamma A u1 t -> forall u2, nf_of Gamma A u2 t ->
     tm_eq [] Gamma u1 u2 A) /\
  (forall Gamma C1 C', nfty_of Gamma C1 C' -> forall C2, nfty_of Gamma C2 C' ->
     ty_eq [] Gamma C1 C2) /\
  (forall Gamma c T f B es T' f' B', nfglue_of Gamma c T f B es T' f' B' ->
     forall c2 T2 f2 B2, nfglue_of Gamma c2 T2 f2 B2 es T' f' B' ->
     entails [c] c2 /\ entails [c2] c /\ ty_eq [] Gamma B B2 /\ ty_eq [c] Gamma T T2 /\
     tm_eq [c] Gamma f f2 (equiv T B) /\
     forall e, In e es ->
       ty_eq [] (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) T) (ty_dsubst (face_mgu e) T2)) /\
  (forall Gamma T u1 k th es s, nfsys_of Gamma T u1 k th es s -> forall T2 u2,
     nfsys_of Gamma T2 u2 k th es s ->
     (forall e, In e es -> ty_eq [] (dctx (th e) Gamma) (ty_dsubst (th e) T) (ty_dsubst (th e) T2)) ->
     forall e, In e es ->
       tm_eq [] (dctx (th e) Gamma) (tm_dsubst (th e) u1) (tm_dsubst (th e) u2)
         (ty_dsubst (th e) T)) /\
  (forall Gamma T1 es S', nftysys_of Gamma T1 es S' -> forall T2, nftysys_of Gamma T2 es S' ->
     forall e, In e es ->
       ty_eq [] (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) T1) (ty_dsubst (face_mgu e) T2)).
Proof.
  apply nf_of_all_mut.
  (* Neutral normal forms *)
  - intros Gamma n A1 H1 u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2) as (w0 & A0 & [-> Hw] & E & EA).
    destruct (var_inv _ _ _ _ H1) as (X1 & Hn1 & E1).
    destruct (var_inv _ _ _ _ Hw) as (X0 & Hn0 & E0).
    rewrite (in_ctx_fun _ _ _ _ Hn1 Hn0) in E1.
    apply (ne_close _ _ _ _ _ _ _ (Typing.E_refl _ _ _ _ H1) (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ E1) E0) E EA).
  - intros Gamma u e v t A B NA NB _ IHe HA IHA HB IHB Hn _ IHt u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (u' & v' & A' & B' & NA' & NB' & -> & -> & Hu' & HA' & HB' & Hn' & Hv') & E & EA).
    destruct (IHe _ _ Hu') as [Eu EP].
    pose proof (nbety_unique _ _ _ _ _ EP Hn Hn') as EN; injection EN as <- <-.
    pose proof (IHA _ HA') as EA'.
    pose proof (IHB _ (nfty_of_binder _ _ _ _ _ (nfty_of_wf _ _ _ HA) EA' HB')) as EB.
    pose proof (nf_of_typed _ _ _ _ Hv') as Hv'0.
    pose proof (IHt _ (nf_conv _ _ _ _ _ _ Hv' (Typing.E_refl _ _ _ _ Hv'0) (TE_sym _ _ _ _ EA'))) as Ev.
    exact (ne_close _ _ _ _ _ _ _ (E_app _ _ _ _ _ _ _ _ Eu Ev)
      (ty_eq_subst1_both _ _ _ _ _ _ _ EB Ev) E EA).
  - intros Gamma u e A B NA NB _ IHe HA IHA HB IHB Hn u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (u' & B' & NA' & NB' & -> & Hu' & HA' & HB' & Hn') & E & EA).
    destruct (IHe _ _ Hu') as [Eu EP].
    pose proof (nbety_unique _ _ _ _ _ EP Hn Hn') as EN; injection EN as <- <-.
    exact (ne_close _ _ _ _ _ _ _ (E_fst _ _ _ _ _ _ Eu) (IHA _ HA') E EA).
  - intros Gamma u e A B NA NB _ IHe HA IHA HB IHB Hn u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (u' & A' & B' & NA' & NB' & -> & -> & Hu' & HA' & HB' & Hn') & E & EA).
    destruct (IHe _ _ Hu') as [Eu EP].
    pose proof (nbety_unique _ _ _ _ _ EP Hn Hn') as EN; injection EN as <- <-.
    pose proof (IHB _ (nfty_of_binder _ _ _ _ _ (nfty_of_wf _ _ _ HA) (IHA _ HA') HB')) as EB.
    exact (ne_close _ _ _ _ _ _ _ (E_snd _ _ _ _ _ _ Eu)
      (ty_eq_subst1_both _ _ _ _ _ _ _ EB (E_fst _ _ _ _ _ _ Eu)) E EA).
  - intros Gamma u e A a0 a1 i NA t0 t1 _ IHe HA IHA Hn u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (u' & A' & b0 & b1 & j & NA' & s0 & s1 & Hj & -> & -> & Hu' & HA' & Hn') & E & EA).
    injection Hj as <-.
    destruct (IHe _ _ Hu') as [Eu EP].
    pose proof (nbety_unique _ _ _ _ _ EP Hn Hn') as EN; injection EN as <- _ _.
    pose proof (IHA _ HA') as EA'.
    exact (ne_close _ _ _ _ _ _ _ (E_papp _ _ _ _ _ _ _ _ _ Eu (Entailment.E_refl _ _))
      (ty_eq_dsubst1 [] _ _ _ _ EA') E EA).
  - intros Gamma C C' u e v1 t1 v2 t2 HC IHC Hu IHe _ IHv1 _ IHv2 u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (C2 & u' & v1' & v2' & -> & -> & HC2 & Hu' & Hv1 & Hv2) & E & EA).
    pose proof (has_ty_wf_ctx _ _ _ _ (ne_of_typed _ _ _ _ Hu)) as H3.
    pose proof (IHC _ HC2) as EC.
    destruct (IHe _ _ Hu') as [Eu _].
    pose proof (nf_of_typed _ _ _ _ Hv1) as Hv1'; pose proof (nf_of_typed _ _ _ _ Hv2) as Hv2'.
    pose proof (IHv1 _ (nf_conv _ _ _ _ _ _ Hv1 (Typing.E_refl _ _ _ _ Hv1')
      (ty_eq_subst1 _ _ _ _ _ _ H3 (TE_sym _ _ _ _ EC) (T_true _ _ H3)))) as Ev1.
    pose proof (IHv2 _ (nf_conv _ _ _ _ _ _ Hv2 (Typing.E_refl _ _ _ _ Hv2')
      (ty_eq_subst1 _ _ _ _ _ _ H3 (TE_sym _ _ _ _ EC) (T_false _ _ H3)))) as Ev2.
    exact (ne_close _ _ _ _ _ _ _ (E_if _ _ _ _ _ _ _ _ _ _ EC Eu Ev1 Ev2)
      (ty_eq_subst1_both _ _ _ _ _ _ _ EC Eu) E EA).
  - (* A stuck composition: its tubes are equal under the cofibration. *)
    intros Gamma r r' a t b es s bn Hc Ha Ha' Hs IHs Hb IHb u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & [(es' & a0 & t' & b' & _ & Hes & -> & -> & Hw & Ha0 & Ha0' & Hs' & Hb')
        | (? & ? & ? & ? & ? & ? & HX & _)] & E & EA); [| discriminate HX].
    apply disj_inj in Hes; subst es'.
    assert (Hp : forall e, In e es -> proper e = true).
    { clear -Hs; induction Hs; intros e0 Hin; [destruct Hin |].
      destruct Hin as [<- | Hin]; auto. }
    destruct (com_inv _ _ _ _ _ _ _ _ _ Hc) as (HA & Ht & Hb0 & _).
    destruct (com_inv _ _ _ _ _ _ _ _ _ Hw) as (_ & Ht' & Hb0' & _).
    pose proof (has_ty_wf_ctx _ _ _ _ Hc) as HG.
    assert (Haa0 : entails [a] a0).
    { apply (entails_cut _ _ _ Ha); apply (entails_weaken _ _ Ha0'); intros x [<- | []]; now left. }
    assert (Ha0a : entails [a0] a).
    { apply (entails_cut _ _ _ Ha0); apply (entails_weaken _ _ Ha'); intros x [<- | []]; now left. }
    assert (Ht'' : has_ty [cshift a] (dshift_ctx Gamma) t' TBool).
    { apply (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht').
      apply cof_le_cons_r; [apply cof_le_nil | exact (entails_shift _ _ Haa0)]. }
    assert (Et : tm_eq [cshift a] (dshift_ctx Gamma) t t' TBool).
    { apply (tm_eq_faces cshift (fun e => dup (face_mgu e)) es); auto.
      - exact sys_ok_tube.
      - apply (IHs _ _ Hs'); intros e _; apply TE_refl, W_bool, wf_ctx_dsubst, (wf_ctx_dshift _ _ HG).
      - exact (entails_shift _ _ Ha). }
    pose proof (IHb _ Hb') as Eb.
    apply (ne_close Gamma _ (com TBool r r' a0 t' b') u2 TBool TBool A2);
      [| exact (TE_refl _ _ _ (W_bool _ _ HG)) | exact E | exact EA].
    apply (E_com [] Gamma TBool TBool r r r' r' a a0 t t' b b'); auto.
    + exact (TE_refl _ _ _ (W_bool _ _ (wf_ctx_dshift _ _ HG))).
    + apply Entailment.E_refl.
    + apply Entailment.E_refl.
  - (* A stuck composition at a line of decodings: the lines by their
       normal type, the tubes under the cofibration. *)
    intros Gamma A e r r' a t b es s bn Hc HA IHA Ha Ha' Hs IHs Hb IHb u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & [(? & ? & ? & ? & HX & _)
        | (B' & e' & es' & a0 & t' & b' & HX & Hes & -> & -> & Hw & HB' & Ha0 & Ha0' & Hs' & Hb')]
        & E & EA); [discriminate HX |].
    injection HX as <-; apply disj_inj in Hes; subst es'.
    assert (Hp : forall e, In e es -> proper e = true).
    { clear -Hs; induction Hs; intros e0 Hin; [destruct Hin |].
      destruct Hin as [<- | Hin]; auto. }
    destruct (com_inv _ _ _ _ _ _ _ _ _ Hw) as (_ & Ht' & Hb0' & _).
    destruct (com_inv _ _ _ _ _ _ _ _ _ Hc) as (HAw & Ht & Hb0 & _).
    pose proof (IHA _ HB') as EAB.
    assert (Haa0 : entails [a] a0).
    { apply (entails_cut _ _ _ Ha); apply (entails_weaken _ _ Ha0'); intros x [<- | []]; now left. }
    assert (Ha0a : entails [a0] a).
    { apply (entails_cut _ _ _ Ha0); apply (entails_weaken _ _ Ha'); intros x [<- | []]; now left. }
    assert (Hle : cof_le [cshift a] [cshift a0]).
    { apply cof_le_cons_r; [apply cof_le_nil | exact (entails_shift _ _ Haa0)]. }
    assert (Hle0 : cof_le [cshift a] []) by (intros x []).
    assert (Ht'' : has_ty [cshift a] (dshift_ctx Gamma) t' A).
    { apply (T_conv _ _ _ B').
      - exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht' _ Hle).
      - exact (TE_sym _ _ _ _ (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ EAB _ Hle0)). }
    assert (Et : tm_eq [cshift a] (dshift_ctx Gamma) t t' A).
    { apply (tm_eq_faces cshift (fun e => dup (face_mgu e)) es); auto.
      - exact sys_ok_tube.
      - apply (IHs _ _ Hs'); intros e0 _; exact (ty_eq_dsubst _ _ _ _ EAB).
      - exact (entails_shift _ _ Ha). }
    pose proof (ty_eq_dsubst1 [] _ _ _ r EAB) as EbT.
    pose proof (IHb _ (nf_conv _ _ _ _ _ _ Hb' (Typing.E_refl _ _ _ _ (nf_of_typed _ _ _ _ Hb'))
      (TE_sym _ _ _ _ EbT))) as Eb.
    apply (ne_close Gamma _ (com B' r r' a0 t' b') u2 (ty_dsubst1 r' A) (ty_dsubst1 r' B') A2);
      [| exact (ty_eq_dsubst1 [] _ _ _ r' EAB) | exact E | exact EA].
    apply (E_com [] Gamma A B' r r r' r' a a0 t t' b b'); auto.
    + apply Entailment.E_refl.
    + apply Entailment.E_refl.
  - (* A neutral [s1ind]: by congruence, the branch at [loop] under the
       binder of its dimension. *)
    intros Gamma C C' b tb l tl u e Hs HC IHC _ IHe _ IHb _ IHl u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (C2 & b' & l' & u' & -> & -> & _ & HC2 & Hu' & Hb' & Hl') & E & EA).
    pose proof (has_ty_wf_ctx _ _ _ _ Hs) as HG.
    pose proof (IHC _ HC2) as EC.
    destruct (IHe _ _ Hu') as [Eu _].
    pose proof (IHb _ (nf_conv _ _ _ _ _ _ Hb' (Typing.E_refl _ _ _ _ (nf_of_typed _ _ _ _ Hb'))
      (ty_eq_subst1 _ _ _ _ _ _ HG (TE_sym _ _ _ _ EC) (T_base _ _ HG)))) as Eb.
    pose proof (wf_ctx_dshift _ _ HG) as HGd.
    pose proof (IHl _ (nf_conv _ _ _ _ _ _ Hl' (Typing.E_refl _ _ _ _ (nf_of_typed _ _ _ _ Hl'))
      (ty_eq_subst1 _ _ _ _ _ _ HGd (TE_sym _ _ _ _ (ty_eq_dshift _ _ _ _ EC))
        (T_loop _ _ _ HGd)))) as El.
    exact (ne_close _ _ _ _ _ _ _ (E_s1ind _ _ _ _ _ _ _ _ _ _ Hs EC Eb El Eu)
      (ty_eq_subst1_both _ _ _ _ _ _ _ EC Eu) E EA).
  - (* A neutral [unglue]: the equivalences are equal on the cofibration. *)
    intros Gamma c T f B u e a es T' f' B' Hu IHu Hg IHg Hn Hca Hac u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (c' & T2 & f2 & u' & es2 & T2' & f2' & B2' & _ & -> & Hu' & Hg' & Hn' & Hc'a & Hac')
        & E & EA).
    destruct (IHu _ _ Hu') as [Eu EG].
    pose proof (nbety_unique _ _ _ _ _ EG Hn Hn') as EN; injection EN as Hes <- <- <-.
    apply disj_inj in Hes; subst es2.
    destruct (IHg _ _ _ _ Hg') as (Ecc' & Ec'c & EB & _ & Ef & _).
    pose proof (ne_of_typed _ _ _ _ Hu) as Hu0.
    exact (ne_close _ _ _ _ _ _ _ (E_unglue _ _ _ _ _ _ _ _ _ _ Hu0 Ecc' Ec'c Ef Eu) EB E EA).
  - intros Gamma u u' e A A' _ IH Euu EAA u2 A2 H2.
    destruct (IH _ _ H2) as [E EA].
    split; [| exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EAA) EA)].
    exact (E_conv _ _ _ _ _ _ (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Euu) E) EAA).
  (* Normal forms *)
  - intros Gamma u e He IHe u2 H2.
    destruct (nf_of_ne_inv _ _ _ _ H2 (ne_of_head _ _ _ _ He)) as (w0 & A0 & Hw0 & E & _).
    destruct (IHe _ _ Hw0) as [E1 EA1].
    exact (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ E (TE_sym _ _ _ _ EA1))).
  - intros Gamma u Eu u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (-> & Ew) & E & _).
    exact (E_trans _ _ _ _ _ _ Eu (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Ew) E)).
  - intros Gamma u Eu u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (-> & Ew) & E & _).
    exact (E_trans _ _ _ _ _ _ Eu (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Ew) E)).
  - intros Gamma A B u t NA NB Hu HA IHA HB IHB Hn Ht IHt u2 H2.
    destruct (nf_of_inv _ _ _ _ H2)
      as (w0 & A0 & (A1 & B1 & NA' & NB' & -> & Hw & HA1 & HB1 & Hn' & Hb) & E & EA).
    pose proof (nbety_unique _ _ _ _ _ (TE_sym _ _ _ _ EA) Hn Hn') as EN; injection EN as <- <-.
    pose proof (IHA _ HA1) as EA1; pose proof (nfty_of_wf _ _ _ HA) as HAw.
    pose proof (IHB _ (nfty_of_binder _ _ _ _ _ HAw EA1 HB1)) as EB1.
    pose proof (nf_of_binder _ _ _ _ _ _ HAw EA1 Hb) as Hb1.
    pose proof (IHt _ (nf_conv _ _ _ _ _ _ Hb1 (Typing.E_refl _ _ _ _ (nf_of_typed _ _ _ _ Hb1))
      (TE_sym _ _ _ _ EB1))) as Eb.
    pose proof (T_conv _ _ _ _ _ Hw EA) as Hw'.
    apply (E_trans _ _ _ _ _ _ (E_lam_eta _ _ _ _ _ Hu)).
    apply (E_trans _ _ _ _ _ _ (E_lam _ _ _ _ _ _ HAw Eb)).
    apply (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ (E_lam_eta _ _ _ _ _ Hw'))).
    exact (E_conv _ _ _ _ _ _ E EA).
  - intros Gamma A B u t1 t2 NA NB Hu HA IHA HB IHB Hn Ht1 IH1 Ht2 IH2 u2 H2.
    destruct (nf_of_inv _ _ _ _ H2)
      as (w0 & A0 & (A1 & B1 & NA' & NB' & -> & Hw & HA1 & HB1 & Hn' & Hf & Hs) & E & EA).
    pose proof (nbety_unique _ _ _ _ _ (TE_sym _ _ _ _ EA) Hn Hn') as EN; injection EN as <- <-.
    pose proof (IHA _ HA1) as EA1; pose proof (nfty_of_wf _ _ _ HA) as HAw.
    pose proof (IHB _ (nfty_of_binder _ _ _ _ _ HAw EA1 HB1)) as EB1.
    destruct (ty_eq_wf_ty _ _ _ _ EB1) as [HBw _].
    pose proof (IH1 _ (nf_conv _ _ _ _ _ _ Hf (Typing.E_refl _ _ _ _ (nf_of_typed _ _ _ _ Hf))
      (TE_sym _ _ _ _ EA1))) as Ef.
    pose proof (IH2 _ (nf_conv _ _ _ _ _ _ Hs (Typing.E_refl _ _ _ _ (nf_of_typed _ _ _ _ Hs))
      (TE_sym _ _ _ _ (ty_eq_subst1_both _ _ _ _ _ _ _ EB1 Ef)))) as Es.
    pose proof (T_conv _ _ _ _ _ Hw EA) as Hw'.
    apply (E_trans _ _ _ _ _ _ (E_pair_eta _ _ _ _ _ Hu)).
    apply (E_trans _ _ _ _ _ _ (E_pair _ _ _ _ _ _ _ _ HAw HBw Ef Es)).
    apply (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ (E_pair_eta _ _ _ _ _ Hw'))).
    exact (E_conv _ _ _ _ _ _ E EA).
  - intros Gamma A a0 a1 u t NA t0 t1 Hu HA IHA Hn Ht IHt u2 H2.
    destruct (nf_of_inv _ _ _ _ H2)
      as (w0 & A0 & (A1 & b0 & b1 & NA' & s0 & s1 & -> & Hw & HA1 & Hn' & Hb) & E & EA).
    pose proof (nbety_unique _ _ _ _ _ (TE_sym _ _ _ _ EA) Hn Hn') as EN; injection EN as <- _ _.
    pose proof (IHA _ HA1) as EA1.
    pose proof (IHt _ (nf_conv _ _ _ _ _ _ Hb (Typing.E_refl _ _ _ _ (nf_of_typed _ _ _ _ Hb))
      (TE_sym _ _ _ _ EA1))) as Eb.
    pose proof (T_conv _ _ _ _ _ Hw EA) as Hw'.
    apply (E_trans _ _ _ _ _ _ (E_path_eta _ _ _ _ _ _ Hu)).
    apply (E_trans _ _ _ (plam (papp (tm_dshift w0) (dvar 0))));
      [apply E_plam; [exact (proj2 (tm_eq_has_ty _ _ _ _ _ (E_path_eta _ _ _ _ _ _ Hu))) | exact Eb] |].
    apply (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ (E_path_eta _ _ _ _ _ _ Hw'))).
    exact (E_conv _ _ _ _ _ _ E EA).
  - (* A [glue]: the terms are equal on the cofibration by the part's
       system, and their [unglue]s off it by the base. *)
    intros Gamma c T f B u es s b T' f' B' Hu Hg IHg Hn Hs IHs Hb IHb u2 H2.
    destruct (nf_of_inv _ _ _ _ H2)
      as (w0 & A0 & (c2 & T2 & f2 & B2 & es2 & T2' & f2' & B2' & -> & Hes & Hw & Hg2 & Hn2 & Hs2 & Hb2)
        & E & EA).
    apply disj_inj in Hes; subst es2.
    pose proof (nbety_unique _ _ _ _ _ (TE_sym _ _ _ _ EA) Hn Hn2) as EN.
    injection EN as <- <- <-.
    destruct (IHg _ _ _ _ Hg2) as (Ecc2 & Ec2c & EB2 & _ & Ef & ETe).
    pose proof (T_conv _ _ _ _ _ Hw EA) as Hw'.
    pose proof (has_ty_wf_ty _ _ _ _ Hu) as HG.
    assert (Hces : entails [c] (disj es)) by (inversion Hg; assumption).
    assert (Hp : forall e, In e es -> proper e = true).
    { clear -Hs; induction Hs; intros e0 Hin; [destruct Hin |].
      destruct Hin as [<- | Hin]; auto. }
    assert (HcT : ty_eq [c] Gamma (TGlue c T f B) T).
    { apply TE_glue_face;
        [exact (has_ty_wf_ty _ _ _ _ (has_ty_cof_weaken _ c _ _ _ Hu)) | apply entails_head]. }
    assert (Eface : tm_eq [c] Gamma u w0 T).
    { apply (tm_eq_faces (fun c => c) face_mgu es); auto.
      - exact sys_ok_glue.
      - apply (IHs _ _ Hs2); exact ETe.
      - exact (T_conv _ _ _ _ _ (has_ty_cof_weaken _ _ _ _ _ Hu) HcT).
      - exact (T_conv _ _ _ _ _ (has_ty_cof_weaken _ _ _ _ _ Hw') HcT). }
    assert (Eb : tm_eq [] Gamma (unglue c f u) (unglue c f w0) B).
    { apply IHb, (nf_conv _ _ _ _ _ _ Hb2); [| exact (TE_sym _ _ _ _ EB2)].
      exact (E_conv _ _ _ _ _ _ (E_sym _ _ _ _ _
        (E_unglue _ _ _ _ _ _ _ _ _ _ Hw' Ecc2 Ec2c Ef (Typing.E_refl _ _ _ _ Hw'))) EB2). }
    apply (E_trans _ _ _ _ _ _ (E_glue_eta _ _ _ _ _ _ _ Hu)).
    apply (E_trans _ _ _ (glue c w0 (unglue c f w0))).
    { apply E_glue; auto.
      - apply entails_head.
      - apply entails_head.
      - exact (E_sym _ _ _ _ _
          (E_unglue_face _ _ _ T _ _ _ (has_ty_cof_weaken _ c _ _ _ Hu) (entails_head _ _))). }
    apply (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ (E_glue_eta _ _ _ _ _ _ _ Hw'))).
    exact (E_conv _ _ _ _ _ _ E EA).
  - intros Gamma u e He IHe u2 H2.
    destruct (nf_of_ne_inv _ _ _ _ H2 (ne_of_head _ _ _ _ He)) as (w0 & A0 & Hw0 & E & _).
    destruct (IHe _ _ Hw0) as [E1 EA1].
    exact (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ E (TE_sym _ _ _ _ EA1))).
  - intros Gamma u Eu u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (-> & Ew) & E & _).
    exact (E_trans _ _ _ _ _ _ Eu (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Ew) E)).
  - intros Gamma u i Eu u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (j & Hj & -> & Ew) & E & _).
    injection Hj as <-.
    exact (E_trans _ _ _ _ _ _ Eu (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Ew) E)).
  - (* A stuck composition in the circle: its tubes are equal under the
       cofibration, as at [bool]. *)
    intros Gamma r r' a t b es s bn Hc Ha Ha' Hs IHs Hb IHb u2 H2.
    destruct (nf_of_inv _ _ _ _ H2)
      as (w0 & A0 & (es' & a0 & t' & b' & Hes & -> & -> & Hw & Ha0 & Ha0' & Hs' & Hb') & E & _).
    apply disj_inj in Hes; subst es'.
    assert (Hp : forall e, In e es -> proper e = true).
    { clear -Hs; induction Hs; intros e0 Hin; [destruct Hin |].
      destruct Hin as [<- | Hin]; auto. }
    destruct (com_inv _ _ _ _ _ _ _ _ _ Hc) as (HA & Ht & Hb0 & _).
    destruct (com_inv _ _ _ _ _ _ _ _ _ Hw) as (_ & Ht' & Hb0' & _).
    pose proof (has_ty_wf_ctx _ _ _ _ Hc) as HG.
    assert (Haa0 : entails [a] a0).
    { apply (entails_cut _ _ _ Ha); apply (entails_weaken _ _ Ha0'); intros x [<- | []]; now left. }
    assert (Ha0a : entails [a0] a).
    { apply (entails_cut _ _ _ Ha0); apply (entails_weaken _ _ Ha'); intros x [<- | []]; now left. }
    assert (Ht'' : has_ty [cshift a] (dshift_ctx Gamma) t' TS1).
    { apply (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht').
      apply cof_le_cons_r; [apply cof_le_nil | exact (entails_shift _ _ Haa0)]. }
    assert (Et : tm_eq [cshift a] (dshift_ctx Gamma) t t' TS1).
    { apply (tm_eq_faces cshift (fun e => dup (face_mgu e)) es); auto.
      - exact sys_ok_tube.
      - apply (IHs _ _ Hs'); intros e _; apply TE_refl, W_s1, wf_ctx_dsubst, (wf_ctx_dshift _ _ HG).
      - exact (entails_shift _ _ Ha). }
    pose proof (IHb _ Hb') as Eb.
    apply (E_trans _ _ _ (com TS1 r r' a0 t' b')); [| exact E].
    apply (E_com [] Gamma TS1 TS1 r r r' r' a a0 t t' b b'); auto.
    + exact (TE_refl _ _ _ (W_s1 _ _ (wf_ctx_dshift _ _ HG))).
    + apply Entailment.E_refl.
    + apply Entailment.E_refl.
  (* At a universe *)
  - intros Gamma l u e He IHe u2 H2.
    destruct (nf_of_ne_inv _ _ _ _ H2 (ne_of_head _ _ _ _ He)) as (w0 & A0 & Hw0 & E & _).
    destruct (IHe _ _ Hw0) as [E1 EA1].
    exact (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ E (TE_sym _ _ _ _ EA1))).
  - intros Gamma u l j Eu u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (-> & Ew) & E & _).
    exact (E_trans _ _ _ _ _ _ Eu (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Ew) E)).
  - intros Gamma u l Eu u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (-> & Ew) & E & _).
    exact (E_trans _ _ _ _ _ _ Eu (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Ew) E)).
  - intros Gamma u l Eu u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (-> & Ew) & E & _).
    exact (E_trans _ _ _ _ _ _ Eu (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Ew) E)).
  - intros Gamma l u a b a' b' Eu Ha IHa Hb IHb u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (l2 & a2 & b2 & -> & Ew & Ha2 & Hb2) & E & EA).
    pose proof (ty_eq_U_level _ _ _ EA) as Hl; subst l2.
    pose proof (IHa _ Ha2) as Ea; pose proof (nf_of_typed _ _ _ _ Ha) as Ha0.
    pose proof (IHb _ (nf_of_binder _ _ _ _ _ _ (W_El _ _ _ _ Ha0) (TE_El _ _ _ _ _ Ea) Hb2)) as Eb.
    exact (nf_close _ _ _ _ _ _ _ Eu (E_cpi _ _ _ _ _ _ _ Ha0 Ea Eb) Ew E).
  - intros Gamma l u a b a' b' Eu Ha IHa Hb IHb u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (l2 & a2 & b2 & -> & Ew & Ha2 & Hb2) & E & EA).
    pose proof (ty_eq_U_level _ _ _ EA) as Hl; subst l2.
    pose proof (IHa _ Ha2) as Ea; pose proof (nf_of_typed _ _ _ _ Ha) as Ha0.
    pose proof (IHb _ (nf_of_binder _ _ _ _ _ _ (W_El _ _ _ _ Ha0) (TE_El _ _ _ _ _ Ea) Hb2)) as Eb.
    exact (nf_close _ _ _ _ _ _ _ Eu (E_csigma _ _ _ _ _ _ _ Ha0 Ea Eb) Ew E).
  - intros Gamma l u a a0 a1 a' t0 t1 Eu Ha IHa H0 IH0 H1 IH1 u2 H2.
    destruct (nf_of_inv _ _ _ _ H2)
      as (w0 & A0 & (l2 & a2 & b0 & b1 & -> & Ew & Ha2 & H02 & H12) & E & EA).
    pose proof (ty_eq_U_level _ _ _ EA) as Hl; subst l2.
    pose proof (IHa _ Ha2) as Ea.
    pose proof (TE_El _ _ _ _ _ Ea) as EEl.
    pose proof (IH0 _ (nf_conv _ _ _ _ _ _ H02 (Typing.E_refl _ _ _ _ (nf_of_typed _ _ _ _ H02))
      (TE_sym _ _ _ _ (ty_eq_dsubst1 [] _ _ _ d0 EEl)))) as E0.
    pose proof (IH1 _ (nf_conv _ _ _ _ _ _ H12 (Typing.E_refl _ _ _ _ (nf_of_typed _ _ _ _ H12))
      (TE_sym _ _ _ _ (ty_eq_dsubst1 [] _ _ _ d1 EEl)))) as E1.
    exact (nf_close _ _ _ _ _ _ _ Eu (E_cpath [] _ _ _ _ _ _ _ _ Ea E0 E1) Ew E).
  - (* A Glue code: its parts at the faces of its cofibration, so under
       it. *)
    intros Gamma l u c t f b es t' f' b' Eu Hc Hces Hesc Ht IHt Hf IHf Hb IHb u2 H2.
    destruct (nf_of_inv _ _ _ _ H2)
      as (w0 & A0 & (l2 & c2 & t2 & f2 & b2 & es2 & -> & Hes & Ew & Hc2 & Hc2es & Hesc2 & Ht2 & Hf2 & Hb2)
        & E & EA).
    pose proof (ty_eq_U_level _ _ _ EA) as Hl; subst l2.
    apply disj_inj in Hes; subst es2.
    pose proof (IHb _ Hb2) as Eb.
    pose proof (proj2 (tm_eq_has_ty _ _ _ _ _ Eu)) as Hcg.
    pose proof (proj2 (tm_eq_has_ty _ _ _ _ _ Ew)) as Hcg2.
    destruct (cglue_inv_lvl _ _ _ _ _ _ Hcg) as (Hb0 & Ht0 & Hf0).
    destruct (cglue_inv_lvl _ _ _ _ _ _ Hcg2) as (_ & Ht20 & Hf20).
    pose proof (has_ty_wf_ctx _ _ _ _ Hb0) as HG.
    assert (Hcc2 : entails [c] c2).
    { apply (entails_cut_all _ _ Hesc2); intros x [<- | []]; exact Hces. }
    assert (Hc2c : entails [c2] c).
    { apply (entails_cut_all _ _ Hesc); intros x [<- | []]; exact Hc2es. }
    assert (Hle : cof_le [c] [c2]) by (intros x [<- | []]; exact Hcc2).
    assert (Hle0 : cof_le [c] []) by (intros x []).
    pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht20 _ Hle) as Ht2c.
    pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hf20 _ Hle) as Hf2c.
    assert (Hp : forall e, In e es -> proper e = true).
    { clear -Ht; induction Ht; intros e0 Hin; [destruct Hin |].
      destruct Hin as [<- | Hin]; auto. }
    assert (ETf : forall e, In e es ->
      tm_eq [] (dctx (face_mgu e) Gamma) (tm_dsubst (face_mgu e) t) (tm_dsubst (face_mgu e) t2) (TU l)).
    { apply (IHt _ _ Ht2); intros e _; apply TE_refl, W_U, wf_ctx_dsubst, HG. }
    assert (Et : tm_eq [c] Gamma t t2 (TU l)).
    { apply (tm_eq_faces (fun c => c) face_mgu es); auto; exact sys_ok_glue. }
    pose proof (TE_El _ _ _ _ _ Et) as ET.
    pose proof (TE_El _ _ _ _ _ (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ Eb _ Hle0)) as EBc.
    pose proof (proj1 (ty_eq_wf_ty _ _ _ _ ET)) as HTw.
    pose proof (W_El _ _ _ _ Hb0) as HBw.
    pose proof (equiv_eq _ _ _ _ _ _ HTw (wf_ty_cof_cons _ _ _ _ HBw) ET EBc) as Eeq.
    assert (Ef : tm_eq [c] Gamma f f2 (equiv (TEl t) (TEl b))).
    { apply (tm_eq_faces (fun c => c) face_mgu es); auto.
      - exact sys_ok_glue.
      - apply (IHf _ _ Hf2); intros e He; rewrite !ty_dsubst_equiv.
        pose proof (TE_El _ _ _ _ _ (ETf e He)) as ETe.
        apply equiv_eq; [exact (proj1 (ty_eq_wf_ty _ _ _ _ ETe)) |
          exact (wf_ty_dsubst _ _ _ HBw) | exact ETe | exact (ty_eq_dsubst _ _ _ _ (TE_El _ _ _ _ _ Eb))].
      - exact (T_conv _ _ _ _ _ Hf2c (TE_sym _ _ _ _ Eeq)). }
    exact (nf_close _ _ _ _ _ _ _ Eu (E_cglue _ _ _ _ _ _ _ _ _ _ _ Hcg Hcc2 Hc2c Et Ef Eb) Ew E).
  - intros Gamma l u a a' Eu Ha IHa u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (l2 & a2 & -> & Ew & Ha2) & E & EA).
    pose proof (ty_eq_U_level _ _ _ EA) as Hl; injection Hl as Hl; subst l2.
    exact (nf_close _ _ _ _ _ _ _ Eu (E_clift _ _ _ _ _ (IHa _ Ha2)) Ew E).
  (* At the decoding of a code *)
  - intros Gamma c u e He IHe u2 H2.
    destruct (nf_of_ne_inv _ _ _ _ H2 (ne_of_head _ _ _ _ He)) as (w0 & A0 & Hw0 & E & _).
    destruct (IHe _ _ Hw0) as [E1 EA1].
    exact (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ E (TE_sym _ _ _ _ EA1))).
  - intros Gamma A A' u u' t _ IH Euu EAA u2 H2.
    pose proof (IH _ (nf_conv _ _ _ _ _ _ H2 (Typing.E_refl _ _ _ _ (nf_of_typed _ _ _ _ H2))
      (TE_sym _ _ _ _ EAA))) as E.
    exact (E_conv _ _ _ _ _ _ (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Euu) E) EAA).
  (* Normal types *)
  - intros Gamma HG C2 H2.
    destruct (nfty_of_inv _ _ _ H2) as (C0 & (-> & _) & E); exact E.
  - intros Gamma HG C2 H2.
    destruct (nfty_of_inv _ _ _ H2) as (C0 & (-> & _) & E); exact E.
  - intros Gamma l HG C2 H2.
    destruct (nfty_of_inv _ _ _ H2) as (C0 & (-> & _) & E); exact E.
  - intros Gamma l c e Hc IHc C2 H2.
    destruct (nfty_of_inv _ _ _ H2) as (C0 & (l2 & c2 & -> & Hc2) & E).
    destruct (IHc _ _ Hc2) as [Ec _].
    exact (TE_trans _ _ _ _ _ (TE_El _ _ _ _ _ Ec) E).
  - intros Gamma A A' B B' HA IHA HB IHB C2 H2.
    destruct (nfty_of_inv _ _ _ H2) as (C0 & (A2 & B2 & -> & HA2 & HB2) & E).
    pose proof (IHA _ HA2) as EA; pose proof (nfty_of_wf _ _ _ HA) as HAw.
    pose proof (IHB _ (nfty_of_binder _ _ _ _ _ HAw EA HB2)) as EB.
    exact (TE_trans _ _ _ _ _ (TE_pi _ _ _ _ _ _ HAw EA EB) E).
  - intros Gamma A A' B B' HA IHA HB IHB C2 H2.
    destruct (nfty_of_inv _ _ _ H2) as (C0 & (A2 & B2 & -> & HA2 & HB2) & E).
    pose proof (IHA _ HA2) as EA; pose proof (nfty_of_wf _ _ _ HA) as HAw.
    pose proof (IHB _ (nfty_of_binder _ _ _ _ _ HAw EA HB2)) as EB.
    exact (TE_trans _ _ _ _ _ (TE_sigma _ _ _ _ _ _ HAw EA EB) E).
  - intros Gamma A A' a0 t0 a1 t1 HA IHA H0 IH0 H1 IH1 C2 H2.
    destruct (nfty_of_inv _ _ _ H2) as (C0 & (A2 & b0 & b1 & -> & HA2 & H02 & H12) & E).
    pose proof (IHA _ HA2) as EA.
    pose proof (IH0 _ (nf_conv _ _ _ _ _ _ H02 (Typing.E_refl _ _ _ _ (nf_of_typed _ _ _ _ H02))
      (TE_sym _ _ _ _ (ty_eq_dsubst1 [] _ _ _ d0 EA)))) as E0.
    pose proof (IH1 _ (nf_conv _ _ _ _ _ _ H12 (Typing.E_refl _ _ _ _ (nf_of_typed _ _ _ _ H12))
      (TE_sym _ _ _ _ (ty_eq_dsubst1 [] _ _ _ d1 EA)))) as E1.
    apply (TE_trans _ _ _ (TPath A2 b0 b1)); [apply TE_path; [exact EA | exact E0 | exact E1] | exact E].
  - intros Gamma c T f B es T' f' B' Hg IHg C2 H2.
    destruct (nfty_of_inv _ _ _ H2) as (C0 & (c2 & T2 & f2 & B2 & es2 & -> & Hes & Hg2) & E).
    apply disj_inj in Hes; subst es2.
    destruct (IHg _ _ _ _ Hg2) as (Hcc2 & Hc2c & EB & ET & Ef & _).
    pose proof (proj1 (proj2 (proj2 (proj2 nf_of_typed_all))) _ _ _ _ _ _ _ _ _ Hg) as Hw.
    exact (TE_trans _ _ _ _ _ (TE_glue _ _ _ _ _ _ _ _ _ _ Hw Hcc2 Hc2c ET Ef EB) E).
  - intros Gamma C C2 C' _ IH EC C3 H3.
    exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EC) (IH _ H3)).
  (* A Glue type's parts: [T] equal at each face, so under the
     cofibration, and the equivalences then likewise. *)
  - intros Gamma c T f B es T' f' B' Hw Hc Hces Hesc HT IHT Hf IHf HB IHB c2 T2 f2 B2 H2.
    inversion H2 as [? ? ? ? ? ? ? ? ? Hw2 Hc2 Hc2es Hesc2 HT2 Hf2 HB2]; subst.
    pose proof (IHB _ HB2) as EB.
    destruct (wf_glue_inv _ _ _ _ _ _ Hw) as (HBw & HTw & Hfw).
    destruct (wf_glue_inv _ _ _ _ _ _ Hw2) as (_ & HT2w & Hf2w).
    assert (Hcc2 : entails [c] c2).
    { apply (entails_cut_all _ _ Hesc2); intros x [<- | []]; exact Hces. }
    assert (Hc2c : entails [c2] c).
    { apply (entails_cut_all _ _ Hesc); intros x [<- | []]; exact Hc2es. }
    assert (Hle : cof_le [c] [c2]) by (intros x [<- | []]; exact Hcc2).
    assert (Hle0 : cof_le [c] []) by (intros x []).
    pose proof (proj1 (proj2 judg_cof_le) _ _ _ HT2w _ Hle) as HT2c.
    pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hf2w _ Hle) as Hf2c.
    pose proof (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ EB _ Hle0) as EBc.
    assert (Hp : forall e, In e es -> proper e = true).
    { clear -HT; induction HT; intros e0 Hin; [destruct Hin |].
      destruct Hin as [<- | Hin]; auto. }
    pose proof (IHT _ HT2) as ETe.
    pose proof (ty_eq_faces es _ _ _ _ Hp ETe Hces HTw HT2c) as ET.
    pose proof (equiv_eq _ _ _ _ _ _ HTw (wf_ty_cof_cons _ _ _ _ HBw) ET EBc) as Eeq.
    assert (Ef : tm_eq [c] Gamma f f2 (equiv T B)).
    { apply (tm_eq_faces (fun c => c) face_mgu es); auto.
      - exact sys_ok_glue.
      - apply (IHf _ _ Hf2); intros e He; rewrite !ty_dsubst_equiv.
        apply equiv_eq; [exact (proj1 (ty_eq_wf_ty _ _ _ _ (ETe e He))) |
          exact (wf_ty_dsubst _ _ _ HBw) | exact (ETe e He) | exact (ty_eq_dsubst _ _ _ _ EB)].
      - exact (T_conv _ _ _ _ _ Hf2c (TE_sym _ _ _ _ Eeq)). }
    exact (conj Hcc2 (conj Hc2c (conj EB (conj ET (conj Ef ETe))))).
  (* Systems *)
  - intros Gamma T u k th T2 u2 H2 HT e [].
  - intros Gamma T u k th e es n s Hpe Hn IHn Hs IHs T2 u2 H2 HT e0 Hin.
    inversion H2; subst.
    destruct Hin as [<- | Hin].
    + apply IHn, (nf_conv _ _ _ _ _ _ H10 (Typing.E_refl _ _ _ _ (nf_of_typed _ _ _ _ H10))).
      exact (TE_sym _ _ _ _ (HT e (or_introl eq_refl))).
    + apply (IHs _ _ H11); [| exact Hin].
      intros e1 He1; apply HT; now right.
  - intros Gamma T T2 H2 e [].
  - intros Gamma T e es T0 S0 Hp HT0 IHT0 HS0 IHS0 T2 H2 e0 Hin.
    inversion H2; subst; destruct Hin as [<- | Hin]; eauto.
Qed.

Corollary ne_of_unique Gamma u1 u2 e A1 A2 :
  ne_of Gamma u1 e A1 -> ne_of Gamma u2 e A2 ->
  tm_eq [] Gamma u1 u2 A1 /\ ty_eq [] Gamma A1 A2.
Proof. intros H1 H2; exact (proj1 nf_of_unique_all _ _ _ _ H1 _ _ H2). Qed.

Corollary nf_of_unique Gamma A u1 u2 t :
  nf_of Gamma A u1 t -> nf_of Gamma A u2 t -> tm_eq [] Gamma u1 u2 A.
Proof. intros H1 H2; exact (proj1 (proj2 nf_of_unique_all) _ _ _ _ H1 _ H2). Qed.

Corollary nfty_of_unique Gamma C1 C2 C' :
  nfty_of Gamma C1 C' -> nfty_of Gamma C2 C' -> ty_eq [] Gamma C1 C2.
Proof. intros H1 H2; exact (proj1 (proj2 (proj2 nf_of_unique_all)) _ _ _ H1 _ H2). Qed.

(** * Examples *)

(** The identity at [bool] has a normal form, through its application
    to the bound variable, with the type's reading. *)
Example nf_of_lam_id : nf_of [] (TPi TBool TBool) (lam (var 0)) (lam (var 0)).
Proof.
  assert (HG : wf_ctx [] [TBool]) by (apply wf_ctx_cons_bool, C_nil).
  assert (HG2 : wf_ctx [] [TBool; TBool]) by (apply wf_ctx_cons_bool, HG).
  assert (HB : wf_ty [] [TBool] TBool) by (apply W_bool, HG).
  assert (Hv : has_ty [] [TBool] (var 0) TBool)
    by (apply (T_var _ _ _ TBool); [exact HG | apply (in_here _ TBool)]).
  assert (Hv2 : has_ty [] [TBool; TBool] (var 0) TBool)
    by (apply (T_var _ _ _ TBool); [exact HG2 | apply (in_here _ TBool)]).
  apply (nf_lam _ _ _ _ _ TBool TBool);
    [apply T_lam; [apply W_bool, C_nil | apply W_bool, HG | exact Hv] | apply nt_bool, C_nil
    | apply nt_bool, HG
    | exists 3; reflexivity |].
  apply nf_ne, (no_conv _ (var 0) _ _ TBool TBool); [now apply no_var | | exact (TE_refl _ _ _ HB)].
  exact (E_sym _ _ _ _ _ (E_app_beta _ _ TBool TBool (var 0) (var 0) HB Hv2 Hv)).
Qed.

(** A term with the normal form [true] is [true]. *)
Example nf_of_true_unique u : nf_of [] TBool u ttrue -> tm_eq [] [] u ttrue TBool.
Proof. intros H; exact (nf_of_unique _ _ _ _ _ H nf_of_true). Qed.

(** A code with the normal form [cbool 0] is [cbool 0]. *)
Example nf_of_cbool_unique u : nf_of [] (TU 0) u (cbool 0) -> tm_eq [] [] u (cbool 0) (TU 0).
Proof. intros H; exact (nf_of_unique _ _ _ _ _ H nf_of_cbool). Qed.
