(** The fundamental lemma of the computability predicates for open
    terms of C3: a type or term judged under cofibrations has a
    computable image under every instance of dimensions that satisfies
    them followed by every computable substitution of terms, and so do
    the type of a term, each variable's type in a context, both sides
    of an equality of types, and both sides of an equality of terms.

    Unlike C1c's, whose clauses for the equalities are trivial, this
    lemma, as C2's, carries the computability of both sides along an
    equality: in C3 the computability of a type passes to an equal one
    only by this lemma (OpenTypeEq.v's header), and the congruence
    rules, [E_if] first, judge a part only through an equality, as
    [E_if] its motive. An equality of terms is answered by its left
    side, or by its right where that is a premise, and by the closure of
    the term clause under equality ([ofund_tm_eq]).

    Source: Written here, following C2's OpenFundamental.v
    (CartesianGlue), whose proof this extends with the clauses of the
    circle's rules (OpenTermsCircle.v); through it, following C1c's
    OpenFundamental.v (CartesianPiSigma), and through it Huber,
    Canonicity for Cubical Type Theory, arXiv 1607.04156v2, Theorem 4.3
    (Soundness, p. 17), proved for all the judgments at once by
    induction on the derivation (p. 28). Departure: Theorem 4.3's
    [Γ ⊨ J] (Definition 4.1, p. 16) quantifies over pairs of
    substitutions forced equal, [I ⊩ σ = τ : Γ], and relates the two
    images; the lemma here is unary, at one computable substitution,
    and its clause for an equation is the computability of each side.
    Each rule is answered by its
    lemma: those of typing by OpenTerms.v, OpenTermsGlue.v and
    OpenTermsCircle.v, those of equality of types by OpenTypeEq.v and
    OpenTypeEqGlue.v.

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export OpenTermsCircle.
From Loquat.CartesianCircle Require Import Injectivity.
Import ListNotations.

(** * The clauses *)

(** A type of a context passes to the context extended. *)
Lemma ofund_ty_weaken phi Gamma A B :
  ofund_ty phi Gamma B -> ofund_ty phi (A :: Gamma) (ty_ren S B).
Proof.
  intros H rho tau Delta Hs Hos; cbn [map] in Hos.
  rewrite ty_dsubst_ren, ty_subst_ren; exact (H _ _ _ Hs (osub_tail _ _ _ _ Hos)).
Qed.

(** The clause for an equality of terms, from either side. *)
Lemma ofund_tm_eq_l phi Gamma t u A :
  tm_eq phi Gamma t u A -> ofund_tm phi Gamma t A ->
  ofund_tm phi Gamma t A /\ ofund_tm phi Gamma u A.
Proof. intros E H; exact (conj H (ofund_tm_eq _ _ _ _ _ E H)). Qed.

Lemma ofund_tm_eq_r phi Gamma t u A :
  tm_eq phi Gamma t u A -> ofund_tm phi Gamma u A ->
  ofund_tm phi Gamma t A /\ ofund_tm phi Gamma u A.
Proof. intros E H; exact (conj (ofund_tm_eq _ _ _ _ _ (E_sym _ _ _ _ _ E) H) H). Qed.

Lemma iff_both (P Q : Prop) : P -> Q -> (P <-> Q).
Proof. tauto. Qed.

(** * The fundamental lemma *)

Theorem fundamental_open :
  (forall phi Gamma, wf_ctx phi Gamma -> forall n A, in_ctx Gamma n A -> ofund_ty phi Gamma A) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> ofund_ty phi Gamma A) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> ofund_tm phi Gamma t A) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> ofund_ty phi Gamma A /\ ofund_ty phi Gamma B) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A ->
     ofund_tm phi Gamma t A /\ ofund_tm phi Gamma u A).
Proof.
  apply judg_mut.
  (* Contexts *)
  - intros phi n A Hn; inversion Hn.
  - intros phi Gamma A _ IHG _ IHA n B Hn.
    inversion Hn as [? ? | ? ? A' ? Hn']; subst; apply ofund_ty_weaken; [exact IHA |].
    exact (IHG _ _ Hn').
  (* Types *)
  - intros; apply ofund_ty_bool.
  - intros phi Gamma A B HA IHA HB IHB; exact (ofund_ty_pi _ _ _ _ HA HB IHA IHB).
  - intros phi Gamma A B HA IHA HB IHB; exact (ofund_ty_sigma _ _ _ _ HA HB IHA IHB).
  - intros phi Gamma A a0 a1 HA IHA H0 IH0 H1 IH1.
    exact (ofund_ty_path _ _ _ _ _ HA H0 H1 IHA IH0 IH1).
  - intros phi Gamma a T f B HB IHB HT IHT Hf IHf.
    exact (ofund_ty_glue _ _ _ _ _ _ HB HT Hf IHB IHT IHf).
  - intros; apply ofund_ty_s1.
  (* Typing *)
  - intros phi Gamma n A _ IHG Hn; exact (ofund_tm_var _ _ _ _ Hn (IHG _ _ Hn)).
  - intros; apply ofund_tm_true.
  - intros; apply ofund_tm_false.
  - intros phi Gamma C u v1 v2 HC IHC _ IHu _ IHv1 _ IHv2.
    exact (ofund_tm_if _ _ _ _ _ _ HC IHC IHu IHv1 IHv2).
  - intros phi Gamma A B t HA IHA Ht IHt; exact (ofund_tm_lam _ _ _ _ _ HA Ht IHA IHt).
  - intros phi Gamma A B t u _ IHt _ IHu; exact (ofund_tm_app _ _ _ _ _ _ IHt IHu).
  - intros phi Gamma A B u v HA IHA HB IHB Hu IHu Hv IHv.
    exact (ofund_tm_pair _ _ _ _ _ _ HA HB Hu Hv IHA IHB IHu IHv).
  - intros phi Gamma A B t _ IHt; exact (ofund_tm_fst _ _ _ _ _ IHt).
  - intros phi Gamma A B t _ IHt; exact (ofund_tm_snd _ _ _ _ _ IHt).
  - intros phi Gamma A t a0 a1 Ht IHt H0 _ H1 _; exact (ofund_tm_plam _ _ _ _ _ _ Ht H0 H1 IHt).
  - intros phi Gamma A a0 a1 t r _ IHt; exact (ofund_tm_papp _ _ _ _ _ _ r IHt).
  - intros phi Gamma A r r' a t b HA IHA Ht IHt Hb IHb Htb _.
    exact (ofund_tm_com _ _ _ _ _ _ _ _ HA Ht Hb Htb IHA IHt IHb).
  - intros phi Gamma a T f B t u Hw IHw _ IHu Ht IHt Htu _.
    exact (ofund_tm_glue _ _ _ _ _ _ _ _ Hw Ht Htu IHw IHu IHt).
  - intros phi Gamma a T f B g Hf _ _ IHg; exact (ofund_tm_unglue _ _ _ _ _ _ _ Hf IHg).
  - intros; apply ofund_tm_base.
  - intros; apply ofund_tm_loop.
  - intros phi Gamma C b l x HC IHC _ IHb _ IHl H0 _ H1 _ _ IHx.
    exact (ofund_tm_s1ind _ _ _ _ _ _ HC IHC IHb IHl H0 H1 IHx).
  - intros phi Gamma A Hbot _ _; exact (ofund_tm_abort _ _ _ _ Hbot).
  - intros phi Gamma A a t b u Hab HA IHA Ht IHt Hu IHu Htu _.
    exact (ofund_tm_split _ _ _ _ _ _ _ Hab (T_split _ _ _ _ _ _ _ Hab HA Ht Hu Htu) IHA IHt IHu).
  - intros phi Gamma t A B _ IHt HAB IHAB; exact (ofund_tm_conv _ _ _ _ _ HAB (proj2 IHAB) IHt).
  (* Equality of types *)
  - intros phi Gamma A _ IHA; exact (conj IHA IHA).
  - intros phi Gamma A B _ [IHA IHB]; exact (conj IHB IHA).
  - intros phi Gamma A B C _ [IHA _] _ [_ IHC]; exact (conj IHA IHC).
  - intros phi Gamma A A' B B' HA _ EA [IHA IHA'] EB [IHB IHB'].
    destruct (ty_eq_wf_ty _ _ _ _ EB) as [HB _].
    pose proof (ofund_ty_pi _ _ _ _ HA HB IHA IHB) as H.
    split; [exact H |].
    exact (proj1 (ofund_ty_pi_eq _ _ _ _ _ _ EA EB (iff_both _ _ IHA IHA') (iff_both _ _ IHB IHB')) H).
  - intros phi Gamma A A' B B' HA _ EA [IHA IHA'] EB [IHB IHB'].
    destruct (ty_eq_wf_ty _ _ _ _ EB) as [HB _].
    pose proof (ofund_ty_sigma _ _ _ _ HA HB IHA IHB) as H.
    split; [exact H |].
    exact (proj1 (ofund_ty_sigma_eq _ _ _ _ _ _ EA EB (iff_both _ _ IHA IHA')
                    (iff_both _ _ IHB IHB')) H).
  - intros phi Gamma A A' a0 a0' a1 a1' EA [IHA IHA'] E0 [IH0 IH0'] E1 [IH1 IH1'].
    pose proof (ofund_ty_path _ _ _ _ _ (proj1 (ty_eq_wf_ty _ _ _ _ EA))
                  (proj1 (tm_eq_has_ty _ _ _ _ _ E0)) (proj1 (tm_eq_has_ty _ _ _ _ _ E1))
                  IHA IH0 IH1) as H.
    split; [exact H |].
    exact (proj1 (ofund_ty_path_eq _ _ _ _ _ _ _ _ EA E0 E1 (iff_both _ _ IHA IHA')
                    IH0 IH0' IH1 IH1') H).
  - intros phi Gamma a a' T T' f f' B B' Hw IHw Ha Ha' ET [IHT IHT'] Ef [_ IHf'] EB [IHB IHB'].
    split; [exact IHw |].
    exact (proj1 (ofund_ty_glue_eq _ _ _ _ _ _ _ _ _ _ Hw Ha Ha' ET Ef EB (iff_both _ _ IHT IHT')
                    (iff_both _ _ IHB IHB') IHf' IHw) IHw).
  - intros phi Gamma a T f B _ IHw Ha.
    exact (conj IHw (proj1 (ofund_ty_glue_face _ _ _ _ _ _ Ha IHw) IHw)).
  - intros phi Gamma A B _ _ IHA _ IHB; exact (conj IHA IHB).
  - intros phi Gamma A B a b _ _ IHA _ IHB _ _ _ _; exact (conj IHA IHB).
  (* Equality of terms: equivalence and conversion *)
  - intros phi Gamma t A _ IHt; exact (conj IHt IHt).
  - intros phi Gamma t u A _ [IHt IHu]; exact (conj IHu IHt).
  - intros phi Gamma t u v A _ [IHt _] _ [_ IHv]; exact (conj IHt IHv).
  - intros phi Gamma t u A B _ [IHt IHu] HAB [_ IHB].
    exact (conj (ofund_tm_conv _ _ _ _ _ HAB IHB IHt) (ofund_tm_conv _ _ _ _ _ HAB IHB IHu)).
  (* Congruence *)
  - intros phi Gamma C C' u u' v1 v1' v2 v2' EC [IHC _] Eu [IHu _] Ev1 [IHv1 _] Ev2 [IHv2 _].
    apply ofund_tm_eq_l; [exact (E_if _ _ _ _ _ _ _ _ _ _ EC Eu Ev1 Ev2) |].
    exact (ofund_tm_if _ _ _ _ _ _ (proj1 (ty_eq_wf_ty _ _ _ _ EC)) IHC IHu IHv1 IHv2).
  - intros phi Gamma A B t t' HA IHA Et [IHt _].
    apply ofund_tm_eq_l; [exact (E_lam _ _ _ _ _ _ HA Et) |].
    exact (ofund_tm_lam _ _ _ _ _ HA (proj1 (tm_eq_has_ty _ _ _ _ _ Et)) IHA IHt).
  - intros phi Gamma A B t t' u u' Et [IHt _] Eu [IHu _].
    apply ofund_tm_eq_l; [exact (E_app _ _ _ _ _ _ _ _ Et Eu) |].
    exact (ofund_tm_app _ _ _ _ _ _ IHt IHu).
  - intros phi Gamma A B u u' v v' HA IHA HB IHB Eu [IHu _] Ev [IHv _].
    apply ofund_tm_eq_l; [exact (E_pair _ _ _ _ _ _ _ _ HA HB Eu Ev) |].
    exact (ofund_tm_pair _ _ _ _ _ _ HA HB (proj1 (tm_eq_has_ty _ _ _ _ _ Eu))
             (proj1 (tm_eq_has_ty _ _ _ _ _ Ev)) IHA IHB IHu IHv).
  - intros phi Gamma A B t t' Et [IHt _].
    apply ofund_tm_eq_l; [exact (E_fst _ _ _ _ _ _ Et) | exact (ofund_tm_fst _ _ _ _ _ IHt)].
  - intros phi Gamma A B t t' Et [IHt _].
    apply ofund_tm_eq_l; [exact (E_snd _ _ _ _ _ _ Et) | exact (ofund_tm_snd _ _ _ _ _ IHt)].
  - intros phi Gamma A t t' a0 a1 Hp IHp Et _.
    apply ofund_tm_eq_l; [exact (E_plam _ _ _ _ _ _ _ Hp Et) | exact IHp].
  - intros phi Gamma A a0 a1 t t' r r' Et [IHt _] Hr.
    apply ofund_tm_eq_l; [exact (E_papp _ _ _ _ _ _ _ _ _ Et Hr) |].
    exact (ofund_tm_papp _ _ _ _ _ _ _ IHt).
  - intros phi Gamma A A' r r1 r' r1' a a' t t' b b' Hc IHc EA _ Hr Hr' Ha Ha' Et _ Eb _.
    apply ofund_tm_eq_l; [exact (E_com _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc EA Hr Hr' Ha Ha' Et Eb) |].
    exact IHc.
  - intros phi Gamma A a a' t t' b b' u u' Hsp IHsp Ha Ha' Hb Hb' Et _ Eu _.
    apply ofund_tm_eq_l; [exact (E_split _ _ _ _ _ _ _ _ _ _ _ Hsp Ha Ha' Hb Hb' Et Eu) |].
    exact IHsp.
  - intros phi Gamma a a' T f B t t' u u' Hw IHw Ha Ha' Et [IHt _] Eu [IHu _] Etu _.
    apply ofund_tm_eq_l; [exact (E_glue _ _ _ _ _ _ _ _ _ _ _ Hw Ha Ha' Et Eu Etu) |].
    exact (ofund_tm_glue _ _ _ _ _ _ _ _ Hw (proj1 (tm_eq_has_ty _ _ _ _ _ Et)) Etu IHw IHu IHt).
  - intros phi Gamma a a' T f f' B g g' Hg IHg Ha Ha' Ef _ Eg _.
    apply ofund_tm_eq_l; [exact (E_unglue _ _ _ _ _ _ _ _ _ _ Hg Ha Ha' Ef Eg) |].
    exact (ofund_tm_unglue _ _ _ _ _ _ _ (proj1 (tm_eq_has_ty _ _ _ _ _ Ef)) IHg).
  (* Booleans *)
  - intros phi Gamma C v1 v2 H IH; exact (ofund_tm_eq_l _ _ _ _ _ (E_if_true _ _ _ _ _ H) IH).
  - intros phi Gamma C v1 v2 H IH; exact (ofund_tm_eq_l _ _ _ _ _ (E_if_false _ _ _ _ _ H) IH).
  (* Π and Σ *)
  - intros phi Gamma A B t u HA IHA Ht IHt Hu IHu.
    apply ofund_tm_eq_l; [exact (E_app_beta _ _ _ _ _ _ HA Ht Hu) |].
    exact (ofund_tm_app _ _ _ _ _ _ (ofund_tm_lam _ _ _ _ _ HA Ht IHA IHt) IHu).
  - intros phi Gamma A B t Ht IHt; exact (ofund_tm_eq_l _ _ _ _ _ (E_lam_eta _ _ _ _ _ Ht) IHt).
  - intros phi Gamma A B u v HA _ HB _ Hu IHu Hv _.
    exact (ofund_tm_eq_r _ _ _ _ _ (E_fst_beta _ _ _ _ _ _ HA HB Hu Hv) IHu).
  - intros phi Gamma A B u v HA _ HB _ Hu _ Hv IHv.
    exact (ofund_tm_eq_r _ _ _ _ _ (E_snd_beta _ _ _ _ _ _ HA HB Hu Hv) IHv).
  - intros phi Gamma A B t Ht IHt; exact (ofund_tm_eq_l _ _ _ _ _ (E_pair_eta _ _ _ _ _ Ht) IHt).
  (* Paths *)
  - intros phi Gamma A a0 a1 t r Hp IHp.
    apply ofund_tm_eq_l; [exact (E_path_beta _ _ _ _ _ _ r Hp) |].
    exact (ofund_tm_papp _ _ _ _ _ _ _ IHp).
  - intros phi Gamma A a0 a1 t Ht IHt.
    exact (ofund_tm_eq_l _ _ _ _ _ (E_path_eta _ _ _ _ _ _ Ht) IHt).
  - intros phi Gamma A a0 a1 t Ht IHt.
    exact (ofund_tm_eq_l _ _ _ _ _ (E_papp0 _ _ _ _ _ _ Ht) (ofund_tm_papp _ _ _ _ _ _ _ IHt)).
  - intros phi Gamma A a0 a1 t Ht IHt.
    exact (ofund_tm_eq_l _ _ _ _ _ (E_papp1 _ _ _ _ _ _ Ht) (ofund_tm_papp _ _ _ _ _ _ _ IHt)).
  (* Glue *)
  - intros phi Gamma a T f B t u Hg IHg Ha.
    exact (ofund_tm_eq_l _ _ _ _ _ (E_glue_face _ _ _ _ _ _ _ _ Hg Ha) IHg).
  - intros phi Gamma a T f B g Hg IHg Ha.
    apply ofund_tm_eq_l; [exact (E_unglue_face _ _ _ _ _ _ _ Hg Ha) |].
    destruct (wf_glue_inv _ _ _ _ _ _ (has_ty_wf_ty _ _ _ _ Hg)) as (_ & _ & Hf).
    exact (ofund_tm_unglue _ _ _ _ _ _ _ Hf IHg).
  - intros phi Gamma a T f B t u Hw _ Hu IHu Ht _ Etu _.
    exact (ofund_tm_eq_r _ _ _ _ _ (E_unglue_beta _ _ _ _ _ _ _ _ Hw Hu Ht Etu) IHu).
  - intros phi Gamma a T f B g Hg IHg.
    exact (ofund_tm_eq_l _ _ _ _ _ (E_glue_eta _ _ _ _ _ _ _ Hg) IHg).
  (* The Kan operation *)
  - intros phi Gamma A r r' a t b H IH Hr.
    exact (ofund_tm_eq_l _ _ _ _ _ (E_com_refl _ _ _ _ _ _ _ _ H Hr) IH).
  - intros phi Gamma A r r' a t b H IH Ha.
    exact (ofund_tm_eq_l _ _ _ _ _ (E_com_tube _ _ _ _ _ _ _ _ H Ha) IH).
  - intros phi Gamma r r' a t b H IH Et _ Eb _.
    exact (ofund_tm_eq_l _ _ _ _ _ (E_com_true _ _ _ _ _ _ _ H Et Eb) IH).
  - intros phi Gamma r r' a t b H IH Et _ Eb _.
    exact (ofund_tm_eq_l _ _ _ _ _ (E_com_false _ _ _ _ _ _ _ H Et Eb) IH).
  - intros phi Gamma A B r r' a t b H IH.
    exact (ofund_tm_eq_l _ _ _ _ _ (E_com_pi _ _ _ _ _ _ _ _ _ H) IH).
  - intros phi Gamma A B r r' a t b H IH.
    exact (ofund_tm_eq_l _ _ _ _ _ (E_com_sigma _ _ _ _ _ _ _ _ _ H) IH).
  - intros phi Gamma A a0 a1 r r' a t b H IH.
    exact (ofund_tm_eq_l _ _ _ _ _ (E_com_path _ _ _ _ _ _ _ _ _ _ H) IH).
  - intros phi Gamma a T f B r r' c t b H IH.
    exact (ofund_tm_eq_l _ _ _ _ _ (E_com_glue _ _ _ _ _ _ _ _ _ _ _ H) IH).
  (* The circle *)
  - intros phi Gamma r r' HG _ Hr.
    exact (ofund_tm_eq_l _ _ _ _ _ (E_loop _ _ _ _ HG Hr) (ofund_tm_loop _ _ _)).
  - intros phi Gamma C C' b b' l l' x x' H IH EC _ Eb _ El _ Ex _.
    exact (ofund_tm_eq_l _ _ _ _ _ (E_s1ind _ _ _ _ _ _ _ _ _ _ H EC Eb El Ex) IH).
  - intros phi Gamma r HG _ Hr.
    exact (ofund_tm_eq_l _ _ _ _ _ (E_loop_end _ _ _ HG Hr) (ofund_tm_loop _ _ _)).
  - intros phi Gamma C b l H IH.
    exact (ofund_tm_eq_l _ _ _ _ _ (E_s1ind_base _ _ _ _ _ H) IH).
  - intros phi Gamma C b l r H IH.
    exact (ofund_tm_eq_l _ _ _ _ _ (E_s1ind_loop _ _ _ _ _ _ H) IH).
  - intros phi Gamma C b l r r' a t u H IH.
    exact (ofund_tm_eq_l _ _ _ _ _ (E_s1ind_com _ _ _ _ _ _ _ _ _ _ H) IH).
  (* Cofibrations *)
  - intros phi Gamma t A Hbot Ht IHt.
    exact (ofund_tm_eq_l _ _ _ _ _ (E_absurd _ _ _ _ Hbot Ht) IHt).
  - intros phi Gamma A a t b u H IH Ha.
    exact (ofund_tm_eq_l _ _ _ _ _ (E_split_l _ _ _ _ _ _ _ H Ha) IH).
  - intros phi Gamma A a t b u H IH Hb.
    exact (ofund_tm_eq_l _ _ _ _ _ (E_split_r _ _ _ _ _ _ _ H Hb) IH).
  - intros phi Gamma A a t b Ht IHt Hab.
    exact (ofund_tm_eq_l _ _ _ _ _ (E_split_eta _ _ _ _ _ _ Ht Hab) IHt).
Qed.

(** * Examples *)

(** A closed boolean judged under no hypotheses is computable. *)
Example ocomp_closed_bool t : has_ty [] [] t TBool -> ocomp [] TBool t.
Proof.
  intros Ht.
  pose proof (proj2 (proj1 (proj2 (proj2 fundamental_open)) _ _ _ _ Ht dvar var []
                       (fun c Hc => match Hc with end) osub_nil)) as H.
  rewrite tm_dsubst_id, tm_subst_id in H; exact H.
Qed.
