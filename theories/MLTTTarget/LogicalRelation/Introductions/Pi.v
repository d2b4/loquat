(** Reducible Π types of D5: the Π type of a reducible domain and
    codomain family, the domain of a reducible Π type, application of
    reducibly equal functions to reducibly equal arguments, and simple
    arrows: instances of LibLogRel's LogRelIntroParamProp.v,
    LogRelIntroParamElimProp.v and LogRelIntroPiProp.v.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/LogicalRelation/Introductions/Poly.v, Pi.v, Application.v
    and SimpleArr.v at commit 9ca549d: mkParamRedTy and LRPiPoly,
    codSubst and appcongTerm, ArrRedTy.

    The file is D3's MLTTUniverses.LogicalRelation.Introductions.Pi,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Irrelevance
  Symmetry Transitivity Weakening Reduction Inversion Conversion Neutral.
From Loquat.LibLogRel Require LogRelIntroPiProp LogRelIntroParamProp
  LogRelIntroParamElimProp.

Section Pi.
  Context `{GenericTypingProperties}.

  (** The relation's laws that the library's lemmas take. *)
  Local Notation h_sym := (fun _ _ _ _ _ h => LogRel_sym h).
  Local Notation h_trans := (fun _ _ _ _ _ _ _ _ h h' => LogRel_trans h h').
  Local Notation h_esc := (fun _ _ _ _ _ h => escape h).
  Local Notation h_esctm := (fun _ _ _ _ _ h => escape_RedTmEq h).
  Local Notation h_irrel := (fun _ _ _ _ _ _ _ _ h h' => LogRel_irrel_tm h h').
  Local Notation h_inv := (fun _ _ _ _ _ _ h => LogRel_prod_inv h).

  (** A Π type reduces only to itself. *)
  Lemma prod_red_inj {Γ F G F' G'} :
    [Γ |- tProd F G :⤳*: tProd F' G'] -> F = F' /\ G = G'.
  Proof. intros r; injection (redtywf_whnf r whnf_tProd); split; assumption. Qed.

  (** ** Π types *)

  (** The Π type of a domain reducible in every weakening, with a
      codomain reducible at every pair of reducibly equal arguments. *)
  Theorem RedTyEq_prod {l Γ F F' G G'} :
    [|- Γ] ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> F⟨ρ⟩ ≅ F'⟨ρ⟩]) ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> a ≅ b : F⟨ρ⟩] ->
      [Δ ||-<l> G[a .: (ρ >> tRel)] ≅ G'[b .: (ρ >> tRel)]]) ->
    [Γ ||-<l> tProd F G ≅ tProd F' G'].
  Proof.
    exact (LogRelIntroParamProp.RedTyEq_param_prop LogRel h_sym h_trans h_esc
      (fun _ _ _ _ h c t => RedTmEq_var0 h c t) (fun _ _ _ _ h => RedTyEq_LogRel h)
      tProd (fun _ _ _ ΠA RA RB => PiRedTmEq ΠA RA RB)
      (fun l _ _ _ _ ΠA RA RB hd hc he => LRPi l (LogRelBelow l) ΠA RA RB hd hc he)
      (fun _ _ _ h h' => wft_prod h h') (fun _ _ _ _ _ h c c' => convty_prod h c c')
      (fun _ _ h => redtywf_refl h)).
  Qed.

  (** ** Codomains at reducible arguments *)

  (** The domain of a reducible Π type. *)
  Theorem RedTyEq_prod_dom {l Γ F F' G G'} :
    [Γ ||-<l> tProd F G ≅ tProd F' G'] -> [Γ ||-<l> F ≅ F'].
  Proof.
    exact (LogRelIntroParamProp.param_dom_prop LogRel tProd
      (fun _ _ _ ΠA RA RB => PiRedTmEq ΠA RA RB) h_inv
      (fun _ _ _ _ _ r => prod_red_inj r)).
  Qed.

  Theorem RedTyEq_cod_subst {l Γ F F' G G' u u'} :
    [Γ ||-<l> tProd F G ≅ tProd F' G'] -> [Γ ||-<l> u ≅ u' : F] ->
    [Γ ||-<l> G[u..] ≅ G'[u'..]].
  Proof.
    exact (LogRelIntroParamProp.param_cod_prop LogRel h_esctm h_irrel tProd
      (fun _ _ _ ΠA RA RB => PiRedTmEq ΠA RA RB) h_inv
      (fun _ _ _ _ _ r => prod_red_inj r)).
  Qed.

  (** ** Application *)

  Theorem RedTmEq_app {l Γ F G t t' u u'} :
    [Γ ||-<l> t ≅ t' : tProd F G] -> [Γ ||-<l> u ≅ u' : F] ->
    [Γ ||-<l> tApp t u ≅ tApp t' u' : G[u..]].
  Proof.
    exact (LogRelIntroParamElimProp.RedTmEq_app_prop (Prod := tProd) (Lam := tLambda)
      (App := tApp) LogRel h_sym h_trans h_esc h_esctm h_irrel
      (fun _ _ _ _ _ _ _ _ _ h h' r r' => LogRel_redSubstTmEq h h' r r') h_inv
      (fun _ _ _ _ _ r => prod_red_inj r) (fun _ _ _ _ _ _ r t => redtm_app r t)
      (fun _ _ _ _ _ r c => redtm_conv r c)).
  Qed.

  (** ** Simple arrows *)

  Theorem RedTyEq_arr {l Γ A A' B B'} :
    [Γ ||-<l> A ≅ A'] -> [Γ ||-<l> B ≅ B'] -> [Γ ||-<l> arr A B ≅ arr A' B'].
  Proof.
    exact (LogRelIntroPiProp.RedTyEq_arr_prop RedTyEq RedTmEq
      (fun _ _ _ _ h => escape_RedTyEq h) (fun _ _ _ _ _ ρ w h => RedTyEq_wk ρ w h)
      (fun _ _ _ _ _ _ w hF hG => RedTyEq_prod w hF hG)).
  Qed.

End Pi.
