(** Uniqueness up to judgmental equality of the terms related to one
    normal form of C5 (NfOf.v): two terms with a normal form in common
    at one type are judgmentally equal, two with a neutral normal form
    in common have equal types, and two types with a normal type in
    common are equal. The proof is by induction on the first
    derivation, inverting the second by the head of the normal form, as
    C4's: where two derivations relate the parts of their types, the
    two types have one reading ([nbety_unique]), and the induction
    hypothesis at the parts makes them equal, so no inversion of type
    equality is read. A system's entries are equal at the consistent
    clauses of its cofibration, so the terms are equal under it
    ([tm_eq_clauses], NfOfUniqueLaws.v), where C4 reads the faces of a
    disjunction of equations. The clauses of C5's new types read the
    normal forms of their types' parts: the motive's and endpoints'
    of [idJ], the endpoints of an identity type at a pair and at a
    stuck composition. Part (n5c) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NfOfUnique.v
    (CartesianUniverses), over C5's clauses, with the cases of C5's new
    types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NfOfUniqueLaws.
From Loquat.CartesianTarget Require Import NbeDistinct Presupposition.
Import ListNotations.

(** A neutral normal form at [nf_of]: the second term by its neutral's
    root. *)
Ltac nf_ne_case :=
  match goal with
  | He : ne_of ?G _ ?e _, IHe : forall u2 A2, ne_of ?G u2 ?e A2 -> _, H2 : nf_of ?G _ _ ?e |- _ =>
      let w0 := fresh "w0" in let A0 := fresh "A0" in let Hw0 := fresh "Hw0" in
      let E := fresh "E" in let E1 := fresh "E1" in let EA1 := fresh "EA1" in
      destruct (nf_of_ne_inv _ _ _ _ H2 (ne_of_head _ _ _ _ He)) as (w0 & A0 & Hw0 & E & _);
      destruct (IHe _ _ Hw0) as [E1 EA1];
      exact (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ E (TE_sym _ _ _ _ EA1)))
  end.

(** A constant normal form: both terms equal to it. *)
Ltac nf_const_case :=
  match goal with
  | Eu : tm_eq [] _ _ _ _, H2 : nf_of _ _ _ _ |- _ =>
      let w0 := fresh "w0" in let A0 := fresh "A0" in let Ew := fresh "Ew" in
      let E := fresh "E" in
      destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (-> & Ew) & E & _);
      exact (E_trans _ _ _ _ _ _ Eu (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Ew) E))
  end.

(** * Uniqueness *)

Theorem nf_of_unique_all :
  (forall Gamma u1 e A1, ne_of Gamma u1 e A1 -> forall u2 A2, ne_of Gamma u2 e A2 ->
     tm_eq [] Gamma u1 u2 A1 /\ ty_eq [] Gamma A1 A2) /\
  (forall Gamma A u1 t, nf_of Gamma A u1 t -> forall u2, nf_of Gamma A u2 t ->
     tm_eq [] Gamma u1 u2 A) /\
  (forall Gamma C1 C', nfty_of Gamma C1 C' -> forall C2, nfty_of Gamma C2 C' ->
     ty_eq [] Gamma C1 C2) /\
  (forall Gamma c T f B Cs T' f' B', nfglue_of Gamma c T f B Cs T' f' B' ->
     forall c2 T2 f2 B2, nfglue_of Gamma c2 T2 f2 B2 Cs T' f' B' ->
     entails [c] c2 /\ entails [c2] c /\ ty_eq [] Gamma B B2 /\ ty_eq [c] Gamma T T2 /\
     tm_eq [c] Gamma f f2 (equiv T B) /\
     forall C, In C Cs -> clause_ok C = true ->
       ty_eq [] (dctx (face_mgu C) Gamma) (ty_dsubst (face_mgu C) T) (ty_dsubst (face_mgu C) T2)) /\
  (forall Gamma T u1 Cs s, nfsys_of Gamma T u1 Cs s -> forall T2 u2,
     nfsys_of Gamma T2 u2 Cs s ->
     (forall C, In C Cs -> clause_ok C = true ->
        ty_eq [] (dctx (face_mgu C) Gamma) (ty_dsubst (face_mgu C) T) (ty_dsubst (face_mgu C) T2)) ->
     forall C, In C Cs -> clause_ok C = true ->
       tm_eq [] (dctx (face_mgu C) Gamma) (tm_dsubst (face_mgu C) u1) (tm_dsubst (face_mgu C) u2)
         (ty_dsubst (face_mgu C) T)) /\
  (forall Gamma T1 Cs S', nftysys_of Gamma T1 Cs S' -> forall T2, nftysys_of Gamma T2 Cs S' ->
     forall C, In C Cs -> clause_ok C = true ->
       ty_eq [] (dctx (face_mgu C) Gamma) (ty_dsubst (face_mgu C) T1) (ty_dsubst (face_mgu C) T2)).
Proof.
  apply nf_of_all_mut.
  (* Neutral normal forms *)
  - intros Gamma n A1 H1 u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2) as (w0 & A0 & [-> Hw] & E & EA).
    destruct (var_inv _ _ _ _ H1) as (X1 & Hn1 & E1).
    destruct (var_inv _ _ _ _ Hw) as (X0 & Hn0 & E0).
    rewrite (in_ctx_fun _ _ _ _ Hn1 Hn0) in E1.
    exact (ne_close _ _ _ _ _ _ _ (Typing.E_refl _ _ _ _ H1)
      (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ E1) E0) E EA).
  - intros Gamma u e v t A B NA NB _ IHe HA IHA HB IHB Hn _ IHt u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (u' & v' & A' & B' & NA' & NB' & -> & -> & Hu' & HA' & HB' & Hn' & Hv') & E & EA).
    destruct (IHe _ _ Hu') as [Eu EP].
    pose proof (nbety_unique _ _ _ _ _ EP Hn Hn') as EN; injection EN as <- <-.
    pose proof (IHA _ HA') as EA'.
    pose proof (IHB _ (nfty_of_binder _ _ _ _ _ (nfty_of_wf _ _ _ HA) EA' HB')) as EB.
    pose proof (IHt _ (nf_of_conv_ty _ _ _ _ _ Hv' (TE_sym _ _ _ _ EA'))) as Ev.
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
    pose proof (IHv1 _ (nf_of_conv_ty _ _ _ _ _ Hv1
      (ty_eq_subst1 _ _ _ _ _ _ H3 (TE_sym _ _ _ _ EC) (T_true _ _ H3)))) as Ev1.
    pose proof (IHv2 _ (nf_of_conv_ty _ _ _ _ _ Hv2
      (ty_eq_subst1 _ _ _ _ _ _ H3 (TE_sym _ _ _ _ EC) (T_false _ _ H3)))) as Ev2.
    exact (ne_close _ _ _ _ _ _ _ (E_if _ _ _ _ _ _ _ _ _ _ EC Eu Ev1 Ev2)
      (ty_eq_subst1_both _ _ _ _ _ _ _ EC Eu) E EA).
  - (* A stuck composition at [bool]: its tubes are equal under the
       cofibration. *)
    intros Gamma r r' a t b c s bn Hc Hac Hca _ IHs _ IHb u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (a0 & t' & b' & -> & -> & Hw & Ha0c & Hca0 & Hs' & Hb') & E & EA).
    pose proof (has_ty_wf_ctx _ _ _ _ Hc) as HG.
    assert (ET : forall C, In C (CartesianInterval_Conj.Normal.nf (cshift c)) -> clause_ok C = true ->
      ty_eq [] (dctx (face_mgu C) (dshift_ctx Gamma)) (ty_dsubst (face_mgu C) TBool)
        (ty_dsubst (face_mgu C) TBool)).
    { intros C _ _; apply TE_refl, W_bool, wf_ctx_dsubst, (wf_ctx_dshift _ _ HG). }
    pose proof (com_stuck_eq Gamma TBool TBool r r' a a0 c t t' b b' Hc Hw
      (TE_refl _ _ _ (W_bool _ _ (wf_ctx_dshift _ _ HG))) Hac Hca Ha0c Hca0
      (IHs _ _ Hs' ET) (IHb _ Hb')) as Ec.
    exact (ne_close _ _ _ _ _ _ _ Ec (TE_refl _ _ _ (W_bool _ _ HG)) E EA).
  - (* A stuck composition at a line of decodings: the lines by their
       normal type. *)
    intros Gamma A e r r' a t b c s bn Hc HA IHA Hac Hca _ IHs _ IHb u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (B' & a0 & t' & b' & -> & -> & Hw & HB' & Ha0c & Hca0 & Hs' & Hb') & E & EA).
    pose proof (IHA _ HB') as EAB.
    pose proof (IHb _ (nf_of_conv_ty _ _ _ _ _ Hb' (TE_sym _ _ _ _ (ty_eq_dsubst1 [] _ _ _ r EAB))))
      as Eb.
    pose proof (com_stuck_eq Gamma A B' r r' a a0 c t t' b b' Hc Hw EAB Hac Hca Ha0c Hca0
      (IHs _ _ Hs' (fun C _ _ => ty_eq_dsubst _ _ _ _ EAB)) Eb) as Ec.
    exact (ne_close _ _ _ _ _ _ _ Ec (ty_eq_dsubst1 [] _ _ _ r' EAB) E EA).
  - (* A neutral [s1ind]: by congruence, the branch at [loop] under the
       binder of its dimension. *)
    intros Gamma C C' b tb l tl u e Hs HC IHC _ IHe _ IHb _ IHl u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (C2 & b' & l' & u' & -> & -> & _ & HC2 & Hu' & Hb' & Hl') & E & EA).
    pose proof (has_ty_wf_ctx _ _ _ _ Hs) as HG.
    pose proof (IHC _ HC2) as EC.
    destruct (IHe _ _ Hu') as [Eu _].
    pose proof (IHb _ (nf_of_conv_ty _ _ _ _ _ Hb'
      (ty_eq_subst1 _ _ _ _ _ _ HG (TE_sym _ _ _ _ EC) (T_base _ _ HG)))) as Eb.
    pose proof (wf_ctx_dshift _ _ HG) as HGd.
    pose proof (IHl _ (nf_of_conv_ty _ _ _ _ _ Hl'
      (ty_eq_subst1 _ _ _ _ _ _ HGd (TE_sym _ _ _ _ (ty_eq_dshift _ _ _ _ EC))
        (T_loop _ _ _ HGd)))) as El.
    exact (ne_close _ _ _ _ _ _ _ (E_s1ind _ _ _ _ _ _ _ _ _ _ Hs EC Eb El Eu)
      (ty_eq_subst1_both _ _ _ _ _ _ _ EC Eu) E EA).
  - (* A neutral [unglue]: the equivalences are equal on the cofibration. *)
    intros Gamma c T f B u e a Cs T' f' B' Hu IHu Hg IHg Hn Hca Hac u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (c' & T2 & f2 & u' & Cs2 & T2' & f2' & B2' & _ & -> & Hu' & Hg' & Hn' & Hc'a & Hac')
        & E & EA).
    destruct (IHu _ _ Hu') as [Eu EG].
    pose proof (nbety_unique _ _ _ _ _ EG Hn Hn') as EN; injection EN as Hes <- <- <-.
    apply dnf_inj in Hes; subst Cs2.
    destruct (IHg _ _ _ _ Hg') as (Ecc' & Ec'c & EB & _ & Ef & _).
    pose proof (ne_of_typed _ _ _ _ Hu) as Hu0.
    exact (ne_close _ _ _ _ _ _ _ (E_unglue _ _ _ _ _ _ _ _ _ _ Hu0 Ecc' Ec'c Ef Eu) EB E EA).
  - (* A neutral [natrec]: the step under its two binders. *)
    intros Gamma C C' z tz s ts u e HC IHC Hu IHe _ IHz _ IHs u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (C2 & z' & s' & u' & -> & -> & HC2 & Hu' & Hz' & Hs') & E & EA).
    pose proof (has_ty_wf_ctx _ _ _ _ (ne_of_typed _ _ _ _ Hu)) as HG.
    pose proof (IHC _ HC2) as EC; pose proof (nfty_of_wf _ _ _ HC) as HCw.
    destruct (IHe _ _ Hu') as [Eu _].
    pose proof (IHz _ (nf_of_conv_ty _ _ _ _ _ Hz'
      (ty_eq_subst1 _ _ _ _ _ _ HG (TE_sym _ _ _ _ EC) (T_zero _ _ HG)))) as Ez.
    pose proof (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ HCw) HCw) as HD.
    pose proof (IHs _ (nf_of_conv_ty _ _ _ _ _ (nf_of_binder _ _ _ _ _ _ HCw EC Hs')
      (ty_eq_natrec_step _ _ _ _ _ HD (TE_sym _ _ _ _ EC)))) as Es.
    exact (ne_close _ _ _ _ _ _ _ (E_natrec _ _ _ _ _ _ _ _ _ _ HCw EC Ez Es Eu)
      (ty_eq_subst1_both _ _ _ _ _ _ _ EC Eu) E EA).
  - intros Gamma C C' u e HC IHC Hu IHe u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2) as (w0 & A0 & (C2 & u' & -> & -> & HC2 & Hu') & E & EA).
    pose proof (IHC _ HC2) as EC; destruct (IHe _ _ Hu') as [Eu _].
    exact (ne_close _ _ _ _ _ _ _ (E_emptyrec _ _ _ _ _ _ EC Eu)
      (ty_eq_subst1_both _ _ _ _ _ _ _ EC Eu) E EA).
  - (* A neutral [sumrec]: the branches under the binders of the sum's
       parts, by the sum's reading. *)
    intros Gamma A B C C' l tl r tr u e NA NB Hu IHe HA IHA HB IHB Hn HC IHC _ IHl _ IHr u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (A1 & B1 & C2 & l' & r' & u' & NA' & NB' & -> & -> & Hu' & HA' & HB' & Hn' & HC2
        & Hl' & Hr') & E & EA).
    destruct (IHe _ _ Hu') as [Eu EP].
    pose proof (nbety_unique _ _ _ _ _ EP Hn Hn') as EN; injection EN as <- <-.
    pose proof (IHA _ HA') as EA1; pose proof (IHB _ HB') as EB1.
    pose proof (nfty_of_wf _ _ _ HA) as HAw; pose proof (nfty_of_wf _ _ _ HB) as HBw.
    pose proof (has_ty_wf_ty _ _ _ _ (ne_of_typed _ _ _ _ Hu)) as HSw.
    pose proof (IHC _ (nfty_of_binder _ _ _ _ _ HSw EP HC2)) as EC.
    pose proof (wf_ty_wf_ctx _ _ _ HAw) as HG.
    pose proof (C_cons _ _ _ HG HAw) as HDA; pose proof (C_cons _ _ _ HG HBw) as HDB.
    assert (EL : ty_eq [] (A :: Gamma) (sumrec_inl_ty C2) (sumrec_inl_ty C)).
    { exact (ty_eq_subst _ _ _ _ _ _ (TE_sym _ _ _ _ EC) (subst_ok_sumrec_inl _ _ _ _ HDA HAw HBw)
        HDA). }
    assert (ER : ty_eq [] (B :: Gamma) (sumrec_inr_ty C2) (sumrec_inr_ty C)).
    { exact (ty_eq_subst _ _ _ _ _ _ (TE_sym _ _ _ _ EC) (subst_ok_sumrec_inr _ _ _ _ HDB HAw HBw)
        HDB). }
    pose proof (IHl _ (nf_of_conv_ty _ _ _ _ _ (nf_of_binder _ _ _ _ _ _ HAw EA1 Hl') EL)) as El.
    pose proof (IHr _ (nf_of_conv_ty _ _ _ _ _ (nf_of_binder _ _ _ _ _ _ HBw EB1 Hr') ER)) as Er.
    exact (ne_close _ _ _ _ _ _ _ (E_sumrec _ _ _ _ _ _ _ _ _ _ _ _ EC HAw HBw El Er Eu)
      (ty_eq_subst1_both _ _ _ _ _ _ _ EC Eu) E EA).
  - (* A neutral [J]: the motive under the singleton type, whose
       endpoint the induction hypothesis makes equal. *)
    intros Gamma A a0 a1 C C' c tc p e NA t0 t1 _ Hp IHe HA IHA Hn H0 IH0 H1 IH1 HC IHC _ IHc
      u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (A1 & b0 & b1 & C2 & c2 & p2 & s0 & s1 & -> & -> & _ & Hp2 & HA1 & Hn2 & H02
        & H12 & HC2 & Hc2) & E & EA).
    destruct (IHe _ _ Hp2) as [Ep EP].
    pose proof (nbety_unique _ _ _ _ _ EP Hn Hn2) as EN; injection EN as <- <-.
    pose proof (IHA _ HA1) as EA1; pose proof (nfty_of_wf _ _ _ HA) as HAw.
    pose proof (IH0 _ (nf_of_conv_ty _ _ _ _ _ H02 (TE_sym _ _ _ _ EA1))) as E0.
    pose proof (IH1 _ (nf_of_conv_ty _ _ _ _ _ H12 (TE_sym _ _ _ _ EA1))) as E1.
    pose proof (ty_eq_singleton_both _ _ _ _ _ HAw EA1 E1) as ES.
    pose proof (proj1 (ty_eq_wf_ty _ _ _ _ ES)) as HSw.
    pose proof (IHC _ (nfty_of_binder _ _ _ _ _ HSw ES HC2)) as EC.
    pose proof (ty_eq_subst1_both _ _ _ _ _ _ _ EC (tm_eq_pair_refl _ _ _ _ HAw E1)) as Ecty.
    pose proof (IHc _ (nf_of_conv_ty _ _ _ _ _ Hc2 (TE_sym _ _ _ _ Ecty))) as Ec.
    pose proof (nf_of_typed _ _ _ _ H1) as Ha1.
    exact (ne_close _ _ _ _ _ _ _ (E_idJ _ _ _ _ _ _ _ _ _ _ _ _ EA1 Ep HSw EC Ec)
      (ty_eq_subst1_both _ _ _ _ _ _ _ EC (tm_eq_pair_id _ _ _ _ _ _ _ HAw Ha1 E0 Ep)) E EA).
  - (* Stuck compositions at [nat] and at the empty type, as at
       [bool]. *)
    intros Gamma r r' a t b c s bn Hc Hac Hca _ IHs _ IHb u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (a0 & t' & b' & -> & -> & Hw & Ha0c & Hca0 & Hs' & Hb') & E & EA).
    pose proof (has_ty_wf_ctx _ _ _ _ Hc) as HG.
    assert (ET : forall C, In C (CartesianInterval_Conj.Normal.nf (cshift c)) -> clause_ok C = true ->
      ty_eq [] (dctx (face_mgu C) (dshift_ctx Gamma)) (ty_dsubst (face_mgu C) TNat)
        (ty_dsubst (face_mgu C) TNat)).
    { intros C _ _; apply TE_refl, W_nat, wf_ctx_dsubst, (wf_ctx_dshift _ _ HG). }
    pose proof (com_stuck_eq Gamma TNat TNat r r' a a0 c t t' b b' Hc Hw
      (TE_refl _ _ _ (W_nat _ _ (wf_ctx_dshift _ _ HG))) Hac Hca Ha0c Hca0
      (IHs _ _ Hs' ET) (IHb _ Hb')) as Ec.
    exact (ne_close _ _ _ _ _ _ _ Ec (TE_refl _ _ _ (W_nat _ _ HG)) E EA).
  - intros Gamma r r' a t b c s bn Hc Hac Hca _ IHs _ IHb u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (a0 & t' & b' & -> & -> & Hw & Ha0c & Hca0 & Hs' & Hb') & E & EA).
    pose proof (has_ty_wf_ctx _ _ _ _ Hc) as HG.
    assert (ET : forall C, In C (CartesianInterval_Conj.Normal.nf (cshift c)) -> clause_ok C = true ->
      ty_eq [] (dctx (face_mgu C) (dshift_ctx Gamma)) (ty_dsubst (face_mgu C) TEmpty)
        (ty_dsubst (face_mgu C) TEmpty)).
    { intros C _ _; apply TE_refl, W_empty, wf_ctx_dsubst, (wf_ctx_dshift _ _ HG). }
    pose proof (com_stuck_eq Gamma TEmpty TEmpty r r' a a0 c t t' b b' Hc Hw
      (TE_refl _ _ _ (W_empty _ _ (wf_ctx_dshift _ _ HG))) Hac Hca Ha0c Hca0
      (IHs _ _ Hs' ET) (IHb _ Hb')) as Ec.
    exact (ne_close _ _ _ _ _ _ _ Ec (TE_refl _ _ _ (W_empty _ _ HG)) E EA).
  - (* A stuck composition at a line of sums: the lines by their parts'
       normal types. *)
    intros Gamma A B NA NB r r' a t b c s bn Hc HA IHA HB IHB Hac Hca _ IHs _ IHb u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (A1 & B1 & a0 & t' & b' & -> & -> & Hw & HA1 & HB1 & Ha0c & Hca0 & Hs' & Hb')
        & E & EA).
    pose proof (TE_sum _ _ _ _ _ _ (IHA _ HA1) (IHB _ HB1)) as EAB.
    pose proof (IHb _ (nf_of_conv_ty _ _ _ _ _ Hb' (TE_sym _ _ _ _ (ty_eq_dsubst1 [] _ _ _ r EAB))))
      as Eb.
    pose proof (com_stuck_eq Gamma (TSum A B) (TSum A1 B1) r r' a a0 c t t' b b' Hc Hw EAB Hac Hca
      Ha0c Hca0 (IHs _ _ Hs' (fun C _ _ => ty_eq_dsubst _ _ _ _ EAB)) Eb) as Ec.
    exact (ne_close _ _ _ _ _ _ _ Ec (ty_eq_dsubst1 [] _ _ _ r' EAB) E EA).
  - (* A stuck composition at a line of identity types: the lines by
       their parts' normal forms. *)
    intros Gamma A a0 a1 NA t0 t1 r r' a t b c s bn Hc HA IHA _ IH0 _ IH1 Hac Hca _ IHs _ IHb
      u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (A1 & b0 & b1 & a0' & t' & b' & -> & -> & Hw & HA1 & H01 & H11 & Ha0c & Hca0
        & Hs' & Hb') & E & EA).
    pose proof (IHA _ HA1) as EA1.
    pose proof (IH0 _ (nf_of_conv_ty _ _ _ _ _ H01 (TE_sym _ _ _ _ EA1))) as E0.
    pose proof (IH1 _ (nf_of_conv_ty _ _ _ _ _ H11 (TE_sym _ _ _ _ EA1))) as E1.
    pose proof (TE_id _ _ _ _ _ _ _ _ EA1 E0 E1) as EAB.
    pose proof (IHb _ (nf_of_conv_ty _ _ _ _ _ Hb' (TE_sym _ _ _ _ (ty_eq_dsubst1 [] _ _ _ r EAB))))
      as Eb.
    pose proof (com_stuck_eq Gamma (TId A a0 a1) (TId A1 b0 b1) r r' a a0' c t t' b b' Hc Hw EAB
      Hac Hca Ha0c Hca0 (IHs _ _ Hs' (fun C _ _ => ty_eq_dsubst _ _ _ _ EAB)) Eb) as Ec.
    exact (ne_close _ _ _ _ _ _ _ Ec (ty_eq_dsubst1 [] _ _ _ r' EAB) E EA).
  - intros Gamma u u' e A A' _ IH Euu EAA u2 A2 H2.
    destruct (IH _ _ H2) as [E EA].
    split; [| exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EAA) EA)].
    exact (E_conv _ _ _ _ _ _ (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Euu) E) EAA).
  (* Normal forms *)
  - intros; nf_ne_case.
  - intros; nf_const_case.
  - intros; nf_const_case.
  - intros Gamma A B u t NA NB Hu HA IHA HB IHB Hn Ht IHt u2 H2.
    destruct (nf_of_inv _ _ _ _ H2)
      as (w0 & A0 & (A1 & B1 & NA' & NB' & -> & Hw & HA1 & HB1 & Hn' & Hb) & E & EA).
    pose proof (nbety_unique _ _ _ _ _ (TE_sym _ _ _ _ EA) Hn Hn') as EN; injection EN as <- <-.
    pose proof (IHA _ HA1) as EA1; pose proof (nfty_of_wf _ _ _ HA) as HAw.
    pose proof (IHB _ (nfty_of_binder _ _ _ _ _ HAw EA1 HB1)) as EB1.
    pose proof (nf_of_binder _ _ _ _ _ _ HAw EA1 Hb) as Hb1.
    pose proof (IHt _ (nf_of_conv_ty _ _ _ _ _ Hb1 (TE_sym _ _ _ _ EB1))) as Eb.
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
    pose proof (IH1 _ (nf_of_conv_ty _ _ _ _ _ Hf (TE_sym _ _ _ _ EA1))) as Ef.
    pose proof (IH2 _ (nf_of_conv_ty _ _ _ _ _ Hs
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
    pose proof (IHt _ (nf_of_conv_ty _ _ _ _ _ Hb (TE_sym _ _ _ _ EA1))) as Eb.
    pose proof (T_conv _ _ _ _ _ Hw EA) as Hw'.
    apply (E_trans _ _ _ _ _ _ (E_path_eta _ _ _ _ _ _ Hu)).
    apply (E_trans _ _ _ (plam (papp (tm_dshift w0) (dvar 0))));
      [apply E_plam; [exact (proj2 (tm_eq_has_ty _ _ _ _ _ (E_path_eta _ _ _ _ _ _ Hu))) | exact Eb] |].
    apply (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ (E_path_eta _ _ _ _ _ _ Hw'))).
    exact (E_conv _ _ _ _ _ _ E EA).
  - (* A [glue]: the terms are equal on the cofibration by the part's
       system, and their [unglue]s off it by the base. *)
    intros Gamma c T f B u Cs s b T' f' B' Hu Hg IHg Hn Hs IHs Hb IHb u2 H2.
    destruct (nf_of_inv _ _ _ _ H2)
      as (w0 & A0 & (c2 & T2 & f2 & B2 & Cs2 & T2' & f2' & B2' & -> & Hes & Hw & Hg2 & Hn2 & Hs2
        & Hb2) & E & EA).
    apply dnf_inj in Hes; subst Cs2.
    pose proof (nbety_unique _ _ _ _ _ (TE_sym _ _ _ _ EA) Hn Hn2) as EN.
    injection EN as <- <- <-.
    destruct (IHg _ _ _ _ Hg2) as (Ecc2 & Ec2c & EB2 & _ & Ef & ETe).
    pose proof (T_conv _ _ _ _ _ Hw EA) as Hw'.
    assert (Hces : entails [c] (dnf Cs)) by (inversion Hg; assumption).
    assert (HcT : ty_eq [c] Gamma (TGlue c T f B) T).
    { apply TE_glue_face;
        [exact (has_ty_wf_ty _ _ _ _ (has_ty_cof_weaken _ c _ _ _ Hu)) | apply entails_head]. }
    assert (Eface : tm_eq [c] Gamma u w0 T).
    { apply (tm_eq_clauses Cs _ _ _ _ _ (IHs _ _ Hs2 ETe) Hces).
      - exact (T_conv _ _ _ _ _ (has_ty_cof_weaken _ _ _ _ _ Hu) HcT).
      - exact (T_conv _ _ _ _ _ (has_ty_cof_weaken _ _ _ _ _ Hw') HcT). }
    assert (Eb : tm_eq [] Gamma (unglue c f u) (unglue c f w0) B).
    { apply IHb, (nf_conv _ _ _ _ _ _ Hb2); [| exact (TE_sym _ _ _ _ EB2)].
      exact (E_conv _ _ _ _ _ _ (E_sym _ _ _ _ _
        (E_unglue _ _ _ _ _ _ _ _ _ _ Hw' Ecc2 Ec2c Ef (Typing.E_refl _ _ _ _ Hw'))) EB2). }
    apply (E_trans _ _ _ _ _ _ (E_glue_eta _ _ _ _ _ _ _ Hu)).
    apply (E_trans _ _ _ (glue c w0 (unglue c f w0))).
    { apply (E_glue _ _ _ _ _ _ _ _ _ _ _ (has_ty_wf_ty _ _ _ _ Hu) (entails_head _ _)
        (entails_head _ _) Eface Eb).
      exact (E_sym _ _ _ _ _
        (E_unglue_face _ _ _ T _ _ _ (has_ty_cof_weaken _ c _ _ _ Hu) (entails_head _ _))). }
    apply (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ (E_glue_eta _ _ _ _ _ _ _ Hw'))).
    exact (E_conv _ _ _ _ _ _ E EA).
  - intros; nf_ne_case.
  - intros; nf_const_case.
  - intros Gamma u i Eu u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (j & Hj & -> & Ew) & E & _).
    injection Hj as <-.
    exact (E_trans _ _ _ _ _ _ Eu (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Ew) E)).
  - (* A stuck composition in the circle, as at [bool]. *)
    intros Gamma r r' a t b c s bn Hc Hac Hca _ IHs _ IHb u2 H2.
    destruct (nf_of_inv _ _ _ _ H2)
      as (w0 & A0 & (a0 & t' & b' & -> & -> & Hw & Ha0c & Hca0 & Hs' & Hb') & E & _).
    pose proof (has_ty_wf_ctx _ _ _ _ Hc) as HG.
    assert (ET : forall C, In C (CartesianInterval_Conj.Normal.nf (cshift c)) -> clause_ok C = true ->
      ty_eq [] (dctx (face_mgu C) (dshift_ctx Gamma)) (ty_dsubst (face_mgu C) TS1)
        (ty_dsubst (face_mgu C) TS1)).
    { intros C _ _; apply TE_refl, W_s1, wf_ctx_dsubst, (wf_ctx_dshift _ _ HG). }
    pose proof (com_stuck_eq Gamma TS1 TS1 r r' a a0 c t t' b b' Hc Hw
      (TE_refl _ _ _ (W_s1 _ _ (wf_ctx_dshift _ _ HG))) Hac Hca Ha0c Hca0
      (IHs _ _ Hs' ET) (IHb _ Hb')) as Ec.
    exact (E_trans _ _ _ _ _ _ Ec E).
  (* At a universe *)
  - intros; nf_ne_case.
  - intros; nf_const_case.
  - intros; nf_const_case.
  - intros; nf_const_case.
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
    pose proof (IH0 _ (nf_of_conv_ty _ _ _ _ _ H02 (TE_sym _ _ _ _ (ty_eq_dsubst1 [] _ _ _ d0 EEl))))
      as E0.
    pose proof (IH1 _ (nf_of_conv_ty _ _ _ _ _ H12 (TE_sym _ _ _ _ (ty_eq_dsubst1 [] _ _ _ d1 EEl))))
      as E1.
    exact (nf_close _ _ _ _ _ _ _ Eu (E_cpath [] _ _ _ _ _ _ _ _ Ea E0 E1) Ew E).
  - (* A Glue code: its parts at the clauses of its cofibration, so
       under it. *)
    intros Gamma l u c t f b Cs t' f' b' Eu Hc Hces Hesc Ht IHt Hf IHf Hb IHb u2 H2.
    destruct (nf_of_inv _ _ _ _ H2)
      as (w0 & A0 & (l2 & c2 & t2 & f2 & b2 & Cs2 & -> & Hes & Ew & Hc2 & Hc2es & Hesc2 & Ht2 & Hf2
        & Hb2) & E & EA).
    pose proof (ty_eq_U_level _ _ _ EA) as Hl; subst l2.
    apply dnf_inj in Hes; subst Cs2.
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
    assert (ETf : forall C, In C Cs -> clause_ok C = true ->
      tm_eq [] (dctx (face_mgu C) Gamma) (tm_dsubst (face_mgu C) t) (tm_dsubst (face_mgu C) t2)
        (ty_dsubst (face_mgu C) (TU l))).
    { apply (IHt _ _ Ht2); intros C _ _; apply TE_refl, W_U, wf_ctx_dsubst, HG. }
    pose proof (tm_eq_clauses Cs _ _ _ _ _ ETf Hces Ht0 Ht2c) as Et.
    pose proof (TE_El _ _ _ _ _ Et) as ET.
    pose proof (TE_El _ _ _ _ _ (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ Eb _ Hle0)) as EBc.
    pose proof (proj1 (ty_eq_wf_ty _ _ _ _ ET)) as HTw.
    pose proof (W_El _ _ _ _ Hb0) as HBw.
    pose proof (equiv_eq _ _ _ _ _ _ HTw (wf_ty_cof_cons _ _ _ _ HBw) ET EBc) as Eeq.
    assert (Ef : tm_eq [c] Gamma f f2 (equiv (TEl t) (TEl b))).
    { apply (tm_eq_clauses Cs); [| exact Hces | exact Hf0 |
        exact (T_conv _ _ _ _ _ Hf2c (TE_sym _ _ _ _ Eeq))].
      apply (IHf _ _ Hf2); intros C HC Hok; rewrite !ty_dsubst_equiv.
      pose proof (TE_El _ _ _ _ _ (ETf C HC Hok)) as ETe.
      apply equiv_eq; [exact (proj1 (ty_eq_wf_ty _ _ _ _ ETe)) |
        exact (wf_ty_dsubst _ _ _ HBw) | exact ETe | exact (ty_eq_dsubst _ _ _ _ (TE_El _ _ _ _ _ Eb))]. }
    exact (nf_close _ _ _ _ _ _ _ Eu (E_cglue _ _ _ _ _ _ _ _ _ _ _ Hcg Hcc2 Hc2c Et Ef Eb) Ew E).
  - intros Gamma l u a a' Eu Ha IHa u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (l2 & a2 & -> & Ew & Ha2) & E & EA).
    pose proof (ty_eq_U_level _ _ _ EA) as Hl; injection Hl as Hl; subst l2.
    exact (nf_close _ _ _ _ _ _ _ Eu (E_clift _ _ _ _ _ (IHa _ Ha2)) Ew E).
  - intros; nf_const_case.
  - intros; nf_const_case.
  - intros; nf_const_case.
  - intros Gamma l u a b a' b' Eu Ha IHa Hb IHb u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (l2 & a2 & b2 & -> & Ew & Ha2 & Hb2) & E & EA).
    pose proof (ty_eq_U_level _ _ _ EA) as Hl; subst l2.
    exact (nf_close _ _ _ _ _ _ _ Eu (E_csum _ _ _ _ _ _ _ (IHa _ Ha2) (IHb _ Hb2)) Ew E).
  - intros Gamma l u a a0 a1 a' t0 t1 Eu Ha IHa H0 IH0 H1 IH1 u2 H2.
    destruct (nf_of_inv _ _ _ _ H2)
      as (w0 & A0 & (l2 & a2 & b0 & b1 & -> & Ew & Ha2 & H02 & H12) & E & EA).
    pose proof (ty_eq_U_level _ _ _ EA) as Hl; subst l2.
    pose proof (IHa _ Ha2) as Ea; pose proof (TE_El _ _ _ _ _ Ea) as EEl.
    pose proof (IH0 _ (nf_of_conv_ty _ _ _ _ _ H02 (TE_sym _ _ _ _ EEl))) as E0.
    pose proof (IH1 _ (nf_of_conv_ty _ _ _ _ _ H12 (TE_sym _ _ _ _ EEl))) as E1.
    exact (nf_close _ _ _ _ _ _ _ Eu (E_cid _ _ _ _ _ _ _ _ _ Ea E0 E1) Ew E).
  (* At the decoding of a code *)
  - intros; nf_ne_case.
  (* At the new types *)
  - intros; nf_const_case.
  - intros Gamma u v t Eu Hv IHv u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (v2 & -> & Ew & Hv2) & E & _).
    exact (nf_close _ _ _ _ _ _ _ Eu (E_succ _ _ _ _ (IHv _ Hv2)) Ew E).
  - intros; nf_ne_case.
  - intros; nf_ne_case.
  - intros Gamma u Hu u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (-> & _) & E & _).
    pose proof (proj2 (tm_eq_has_ty _ _ _ _ _ E)) as Hu2.
    exact (E_trans _ _ _ _ _ _ (E_unit_eta _ _ _ Hu) (E_sym _ _ _ _ _ (E_unit_eta _ _ _ Hu2))).
  - intros Gamma A B u v t NA NB Eu HA IHA HB IHB Hn Hv IHv u2 H2.
    destruct (nf_of_inv _ _ _ _ H2)
      as (w0 & A0 & (A1 & B1 & v2 & NA' & NB' & -> & Ew & HA1 & HB1 & Hn' & Hv2) & E & EA).
    pose proof (nbety_unique _ _ _ _ _ (TE_sym _ _ _ _ EA) Hn Hn') as EN; injection EN as <- <-.
    pose proof (IHA _ HA1) as EA1.
    pose proof (IHv _ (nf_of_conv_ty _ _ _ _ _ Hv2 (TE_sym _ _ _ _ EA1))) as Ev.
    exact (nf_close _ _ _ _ _ _ _ Eu
      (E_inl _ _ _ _ _ _ (nfty_of_wf _ _ _ HA) (nfty_of_wf _ _ _ HB) Ev)
      (E_conv _ _ _ _ _ _ Ew EA) (E_conv _ _ _ _ _ _ E EA)).
  - intros Gamma A B u v t NA NB Eu HA IHA HB IHB Hn Hv IHv u2 H2.
    destruct (nf_of_inv _ _ _ _ H2)
      as (w0 & A0 & (A1 & B1 & v2 & NA' & NB' & -> & Ew & HA1 & HB1 & Hn' & Hv2) & E & EA).
    pose proof (nbety_unique _ _ _ _ _ (TE_sym _ _ _ _ EA) Hn Hn') as EN; injection EN as <- <-.
    pose proof (IHB _ HB1) as EB1.
    pose proof (IHv _ (nf_of_conv_ty _ _ _ _ _ Hv2 (TE_sym _ _ _ _ EB1))) as Ev.
    exact (nf_close _ _ _ _ _ _ _ Eu
      (E_inr _ _ _ _ _ _ (nfty_of_wf _ _ _ HA) (nfty_of_wf _ _ _ HB) Ev)
      (E_conv _ _ _ _ _ _ Ew EA) (E_conv _ _ _ _ _ _ E EA)).
  - intros; nf_ne_case.
  - (* A pair of an identity type: the paths at the path type of the
       endpoints, which the induction hypothesis makes equal. *)
    intros Gamma A a0 a1 u c p t NA t0 t1 Eu Ep0 HA IHA Hn _ IH0 _ IH1 _ IHp u2 H2.
    destruct (nf_of_inv _ _ _ _ H2)
      as (w0 & A0 & (A1 & b0 & b1 & p2 & NA' & s0 & s1 & -> & Ew & _ & HA1 & Hn' & H02 & H12 & Hp2)
        & E & EA).
    pose proof (nbety_unique _ _ _ _ _ (TE_sym _ _ _ _ EA) Hn Hn') as EN; injection EN as <- <- <-.
    pose proof (IHA _ HA1) as EA1.
    pose proof (IH0 _ (nf_of_conv_ty _ _ _ _ _ H02 (TE_sym _ _ _ _ EA1))) as E0.
    pose proof (IH1 _ (nf_of_conv_ty _ _ _ _ _ H12 (TE_sym _ _ _ _ EA1))) as E1.
    assert (EP : ty_eq [] Gamma (TPath (ty_dshift A) a0 a1) (TPath (ty_dshift A1) b0 b1)).
    { apply TE_path; [exact (ty_eq_dshift _ _ _ _ EA1) | |]; rewrite ?ty_dsubst1_shift; assumption. }
    pose proof (IHp _ (nf_of_conv_ty _ _ _ _ _ Hp2 (TE_sym _ _ _ _ EP))) as Ep.
    pose proof (proj2 (tm_eq_has_ty _ _ _ _ _ Eu)) as Hid.
    assert (Eid : tm_eq [] Gamma (idpair c p) (idpair c p2) (TId A a0 a1)).
    { apply E_idpair; [exact Hid | split; apply entails_head | exact Ep | exact Ep0]. }
    exact (nf_close _ _ _ _ _ _ _ Eu Eid (E_conv _ _ _ _ _ _ Ew EA) (E_conv _ _ _ _ _ _ E EA)).
  - intros; nf_ne_case.
  - intros Gamma A A' u u' t _ IH Euu EAA u2 H2.
    pose proof (IH _ (nf_of_conv_ty _ _ _ _ _ H2 (TE_sym _ _ _ _ EAA))) as E.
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
    pose proof (IH0 _ (nf_of_conv_ty _ _ _ _ _ H02 (TE_sym _ _ _ _ (ty_eq_dsubst1 [] _ _ _ d0 EA))))
      as E0.
    pose proof (IH1 _ (nf_of_conv_ty _ _ _ _ _ H12 (TE_sym _ _ _ _ (ty_eq_dsubst1 [] _ _ _ d1 EA))))
      as E1.
    apply (TE_trans _ _ _ (TPath A2 b0 b1)); [apply TE_path; [exact EA | exact E0 | exact E1] | exact E].
  - intros Gamma c T f B Cs T' f' B' Hg IHg C2 H2.
    destruct (nfty_of_inv _ _ _ H2) as (C0 & (c2 & T2 & f2 & B2 & Cs2 & -> & Hes & Hg2) & E).
    apply dnf_inj in Hes; subst Cs2.
    destruct (IHg _ _ _ _ Hg2) as (Hcc2 & Hc2c & EB & ET & Ef & _).
    pose proof (proj1 (proj2 (proj2 (proj2 nf_of_typed_all))) _ _ _ _ _ _ _ _ _ Hg) as Hw.
    exact (TE_trans _ _ _ _ _ (TE_glue _ _ _ _ _ _ _ _ _ _ Hw Hcc2 Hc2c ET Ef EB) E).
  - intros Gamma HG C2 H2.
    destruct (nfty_of_inv _ _ _ H2) as (C0 & (-> & _) & E); exact E.
  - intros Gamma HG C2 H2.
    destruct (nfty_of_inv _ _ _ H2) as (C0 & (-> & _) & E); exact E.
  - intros Gamma HG C2 H2.
    destruct (nfty_of_inv _ _ _ H2) as (C0 & (-> & _) & E); exact E.
  - intros Gamma A A' B B' HA IHA HB IHB C2 H2.
    destruct (nfty_of_inv _ _ _ H2) as (C0 & (A2 & B2 & -> & HA2 & HB2) & E).
    exact (TE_trans _ _ _ _ _ (TE_sum _ _ _ _ _ _ (IHA _ HA2) (IHB _ HB2)) E).
  - intros Gamma A A' a0 t0 a1 t1 HA IHA H0 IH0 H1 IH1 C2 H2.
    destruct (nfty_of_inv _ _ _ H2) as (C0 & (A2 & b0 & b1 & -> & HA2 & H02 & H12) & E).
    pose proof (IHA _ HA2) as EA.
    pose proof (IH0 _ (nf_of_conv_ty _ _ _ _ _ H02 (TE_sym _ _ _ _ EA))) as E0.
    pose proof (IH1 _ (nf_of_conv_ty _ _ _ _ _ H12 (TE_sym _ _ _ _ EA))) as E1.
    exact (TE_trans _ _ _ _ _ (TE_id _ _ _ _ _ _ _ _ EA E0 E1) E).
  - intros Gamma C C2 C' _ IH EC C3 H3.
    exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EC) (IH _ H3)).
  (* A Glue type's parts: [T] equal at each consistent clause, so under
     the cofibration, and the equivalences then likewise. *)
  - intros Gamma c T f B Cs T' f' B' Hw Hc Hces Hesc HT IHT Hf IHf HB IHB c2 T2 f2 B2 H2.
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
    pose proof (IHT _ HT2) as ETe.
    pose proof (ty_eq_clauses Cs _ _ _ _ ETe Hces HTw HT2c) as ET.
    pose proof (equiv_eq _ _ _ _ _ _ HTw (wf_ty_cof_cons _ _ _ _ HBw) ET EBc) as Eeq.
    assert (Ef : tm_eq [c] Gamma f f2 (equiv T B)).
    { apply (tm_eq_clauses Cs); [| exact Hces | exact Hfw |
        exact (T_conv _ _ _ _ _ Hf2c (TE_sym _ _ _ _ Eeq))].
      apply (IHf _ _ Hf2); intros C HC Hok; rewrite !ty_dsubst_equiv.
      apply equiv_eq; [exact (proj1 (ty_eq_wf_ty _ _ _ _ (ETe C HC Hok))) |
        exact (wf_ty_dsubst _ _ _ HBw) | exact (ETe C HC Hok) | exact (ty_eq_dsubst _ _ _ _ EB)]. }
    exact (Logic.conj Hcc2 (Logic.conj Hc2c (Logic.conj EB (Logic.conj ET (Logic.conj Ef ETe))))).
  (* Systems *)
  - intros Gamma T u T2 u2 H2 HT C [].
  - intros Gamma T u C Cs n s Hok Hn IHn Hs IHs T2 u2 H2 HT C0 Hin Hok0.
    inversion H2; subst; [| congruence].
    destruct Hin as [<- | Hin].
    + match goal with Hn2 : nf_of _ _ (tm_dsubst _ u2) _ |- _ =>
        apply IHn, (nf_of_conv_ty _ _ _ _ _ Hn2), TE_sym, (HT C (or_introl eq_refl) Hok) end.
    + match goal with Hs2 : nfsys_of _ T2 u2 Cs _ |- _ =>
        apply (IHs _ _ Hs2); [intros C1 HC1 Hok1; apply HT; [now right | exact Hok1] | exact Hin |
          exact Hok0] end.
  - intros Gamma T u C Cs s Hok Hs IHs T2 u2 H2 HT C0 Hin Hok0.
    inversion H2; subst; [congruence |].
    destruct Hin as [<- | Hin]; [congruence |].
    match goal with Hs2 : nfsys_of _ T2 u2 Cs _ |- _ =>
      apply (IHs _ _ Hs2); [intros C1 HC1 Hok1; apply HT; [now right | exact Hok1] | exact Hin |
        exact Hok0] end.
  - intros Gamma T T2 H2 C [].
  - intros Gamma T C Cs T0 S0 Hok HT0 IHT0 HS0 IHS0 T2 H2 C1 Hin Hok1.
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

(** A term with the normal form [true] is [true]. *)
Example nf_of_true_unique u : nf_of [] TBool u ttrue -> tm_eq [] [] u ttrue TBool.
Proof. intros H; exact (nf_of_unique _ _ _ _ _ H nf_of_true). Qed.

(** A term with the normal form [succ zero] is [succ zero]. *)
Example nf_of_succ_zero_unique u :
  nf_of [] TNat u (tsucc tzero) -> tm_eq [] [] u (tsucc tzero) TNat.
Proof. intros H; exact (nf_of_unique _ _ _ _ _ H nf_of_succ_zero). Qed.
