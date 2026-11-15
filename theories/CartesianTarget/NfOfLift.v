(** The lift of a normal form at a universe: a term related to a normal form
    [t] at [TU l] has its lift related to [nflift t] at [TU (S l)]. A lift
    commutes with the code formers ([E_lift_U] to [E_lift_id]), so the
    relation reads a code's parts at the level above, by induction on the
    derivation; a neutral's lift is the [clift] of it. A derivation at a
    type equal to a universe is at that universe, or one of a neutral at a
    decoding, since the other formers differ (NbeDistinct.v), so the type
    need not be a universe syntactically, as [nf_conv] asks. A part of C5's
    Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NfOfLift.v
    (CartesianUniverses), whose header gives the sources. Departures: the
    codes of C5's new types, and systems over clauses, whose absurd ones
    hold [abort] ([ns_absurd]).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NfOf.
From Loquat.CartesianTarget Require Import NbeDistinct NfOfUnique Presupposition.
Import ListNotations.

(** A universe's code names a level below it. *)
Lemma cU_inv_lvl phi Gamma l j X : has_ty phi Gamma (cU l j) X -> j < l.
Proof. intros H; remember (cU l j) as w eqn:E; induction H; inversion E; subst; auto. Qed.

Lemma nf_U_refl Gamma l u t : nf_of Gamma (TU l) u t -> ty_eq [] Gamma (TU l) (TU l).
Proof. intros H; apply TE_refl, W_U, (has_ty_wf_ctx _ _ _ _ (nf_of_typed _ _ _ _ H)). Qed.

(** A neutral's lift. *)
Lemma nf_ne_lift Gamma u e l : ne_of Gamma u e (TU l) -> nf_of Gamma (TU (S l)) (clift u) (nflift e).
Proof.
  intros H; pose proof (ne_of_head _ _ _ _ H) as Hh.
  assert (E : nflift e = clift e) by (destruct e; cbn in Hh |- *; try contradiction; reflexivity).
  rewrite E.
  exact (nf_clift _ _ _ _ _ (Typing.E_refl _ _ _ _ (T_clift _ _ _ _ (ne_of_typed _ _ _ _ H))) (nf_ne_u _ _ _ _ H)).
Qed.

(** * Systems *)

Lemma nfsys_of_has_ty Gamma T u Cs s : nfsys_of Gamma T u Cs s ->
  forall C, In C Cs -> clause_ok C = true ->
    has_ty [] (dctx (face_mgu C) Gamma) (tm_dsubst (face_mgu C) u) (ty_dsubst (face_mgu C) T).
Proof.
  induction 1 as [| Gamma T u C Cs n s _ Hn _ IH | Gamma T u C Cs s Hb _ IH];
    intros C0 Hin Hok; [destruct Hin | |].
  - destruct Hin as [<- | Hin]; [exact (nf_of_typed _ _ _ _ Hn) | exact (IH _ Hin Hok)].
  - destruct Hin as [<- | Hin]; [congruence | exact (IH _ Hin Hok)].
Qed.

(** A system at types equal at each of its consistent clauses. *)
Lemma nfsys_of_conv Gamma T T' u Cs s :
  (forall C, In C Cs -> clause_ok C = true ->
     ty_eq [] (dctx (face_mgu C) Gamma) (ty_dsubst (face_mgu C) T) (ty_dsubst (face_mgu C) T')) ->
  nfsys_of Gamma T u Cs s -> nfsys_of Gamma T' u Cs s.
Proof.
  intros HT H; induction H as [| Gamma T u C Cs n s Hp Hn _ IH | Gamma T u C Cs s Hb _ IH];
    [apply ns_nil | |].
  - apply ns_cons; [exact Hp | | apply IH; intros C0 HC0 Hok; apply HT; [right; exact HC0 | exact Hok]].
    exact (nf_conv _ _ _ _ _ _ Hn (Typing.E_refl _ _ _ _ (nf_of_typed _ _ _ _ Hn))
      (HT C (or_introl eq_refl) Hp)).
  - apply ns_absurd; [exact Hb | apply IH; intros C0 HC0 Hok; apply HT; [right; exact HC0 | exact Hok]].
Qed.

(** * The lift *)

Theorem nf_of_lift_all :
  (forall Gamma u e A, ne_of Gamma u e A -> True) /\
  (forall Gamma A u t, nf_of Gamma A u t -> forall l, ty_eq [] Gamma A (TU l) ->
     nf_of Gamma (TU (S l)) (clift u) (nflift t)) /\
  (forall Gamma C C', nfty_of Gamma C C' -> True) /\
  (forall Gamma c T f B Cs T' f' B', nfglue_of Gamma c T f B Cs T' f' B' -> True) /\
  (forall Gamma T u Cs s, nfsys_of Gamma T u Cs s -> forall l, T = TU l ->
     nfsys_of Gamma (TU (S l)) (clift u) Cs (nflift s)) /\
  (forall Gamma T es S', nftysys_of Gamma T es S' -> True).
Proof.
  apply nf_of_all_mut; try solve [intros; exact I].
  all: try solve [intros; exfalso; match goal with
       | H : ty_eq [] _ _ (TU _) |- _ => discriminate (ty_eq_former _ _ _ _ _ H eq_refl eq_refl)
       end].
  (* A Glue type off its cofibration is no universe. *)
  - intros Gamma c T f B u es s b T' f' B' _ Hg _ _ _ _ _ _ l Hl; exfalso.
    inversion Hg; subst; refine (ty_eq_glue_former _ _ _ _ _ (TU l) (10 + l) eq_refl _ Hl); assumption.
  (* A neutral *)
  - intros Gamma j u e He _ l Hl; pose proof (ty_eq_U_level _ _ _ Hl) as E; subst j.
    exact (nf_ne_lift _ _ _ _ He).
  (* The closed codes *)
  - intros Gamma u j i Eu l Hl; pose proof (ty_eq_U_level _ _ _ Hl) as E; subst j; cbn [nflift].
    pose proof (proj2 (tm_eq_has_ty _ _ _ _ _ Eu)) as Hc.
    apply nf_cU, (E_trans _ _ _ _ _ _ (E_clift _ _ _ _ _ Eu)), E_lift_U;
      [exact (has_ty_wf_ctx _ _ _ _ Hc) | exact (cU_inv_lvl _ _ _ _ _ Hc)].
  - intros Gamma u j Eu l Hl; pose proof (ty_eq_U_level _ _ _ Hl) as E; subst j; cbn [nflift].
    apply nf_cbool, (E_trans _ _ _ _ _ _ (E_clift _ _ _ _ _ Eu)), E_lift_bool.
    exact (has_ty_wf_ctx _ _ _ _ (proj1 (tm_eq_has_ty _ _ _ _ _ Eu))).
  - intros Gamma u j Eu l Hl; pose proof (ty_eq_U_level _ _ _ Hl) as E; subst j; cbn [nflift].
    apply nf_cs1, (E_trans _ _ _ _ _ _ (E_clift _ _ _ _ _ Eu)), E_lift_s1.
    exact (has_ty_wf_ctx _ _ _ _ (proj1 (tm_eq_has_ty _ _ _ _ _ Eu))).
  (* The codes with a binder *)
  - intros Gamma j u a b a' b' Eu Ha IHa Hb IHb l Hl; pose proof (ty_eq_U_level _ _ _ Hl) as E; subst j; cbn [nflift].
    pose proof (nf_of_typed _ _ _ _ Ha) as Ha0; pose proof (nf_of_typed _ _ _ _ Hb) as Hb0.
    apply (nf_cpi _ _ _ (clift a) (clift b)).
    + exact (E_trans _ _ _ _ _ _ (E_clift _ _ _ _ _ Eu) (E_lift_pi _ _ _ _ _ Ha0 Hb0)).
    + exact (IHa l Hl).
    + exact (nf_of_binder _ _ _ _ _ _ (W_El _ _ _ _ (T_clift _ _ _ _ Ha0)) (TE_El_lift _ _ _ _ Ha0) (IHb l (nf_U_refl _ _ _ _ Hb))).
  - intros Gamma j u a b a' b' Eu Ha IHa Hb IHb l Hl; pose proof (ty_eq_U_level _ _ _ Hl) as E; subst j; cbn [nflift].
    pose proof (nf_of_typed _ _ _ _ Ha) as Ha0; pose proof (nf_of_typed _ _ _ _ Hb) as Hb0.
    apply (nf_csigma _ _ _ (clift a) (clift b)).
    + exact (E_trans _ _ _ _ _ _ (E_clift _ _ _ _ _ Eu) (E_lift_sigma _ _ _ _ _ Ha0 Hb0)).
    + exact (IHa l Hl).
    + exact (nf_of_binder _ _ _ _ _ _ (W_El _ _ _ _ (T_clift _ _ _ _ Ha0)) (TE_El_lift _ _ _ _ Ha0) (IHb l (nf_U_refl _ _ _ _ Hb))).
  (* The code of paths: its endpoints stay, at the lift's decoding. *)
  - intros Gamma j u a a0 a1 a' t0 t1 Eu Ha IHa H0 _ H1 _ l Hl; pose proof (ty_eq_U_level _ _ _ Hl) as E; subst j; cbn [nflift].
    pose proof (nf_of_typed _ _ _ _ Ha) as Ha0.
    pose proof (TE_sym _ _ _ _ (TE_El_lift _ _ _ _ Ha0)) as EEl.
    apply (nf_cpath _ _ _ (clift a) a0 a1).
    + exact (E_trans _ _ _ _ _ _ (E_clift _ _ _ _ _ Eu)
        (E_lift_path [] _ _ _ _ _ Ha0 (nf_of_typed _ _ _ _ H0) (nf_of_typed _ _ _ _ H1))).
    + exact (IHa l (nf_U_refl _ _ _ _ Ha)).
    + exact (nf_conv _ _ _ _ _ _ H0 (Typing.E_refl _ _ _ _ (nf_of_typed _ _ _ _ H0)) (ty_eq_dsubst1 [] _ _ _ d0 EEl)).
    + exact (nf_conv _ _ _ _ _ _ H1 (Typing.E_refl _ _ _ _ (nf_of_typed _ _ _ _ H1)) (ty_eq_dsubst1 [] _ _ _ d1 EEl)).
  (* The code of a Glue type: its equivalence stays, at the lifted parts' type. *)
  - intros Gamma j u c t f b es t' f' b' Eu Hc Hces Hesc Ht IHt Hf _ Hb IHb l Hl;
      pose proof (ty_eq_U_level _ _ _ Hl) as E; subst j; cbn [nflift].
    destruct (cglue_inv_lvl _ _ _ _ _ _ (proj2 (tm_eq_has_ty _ _ _ _ _ Eu))) as (Hb0 & Ht0 & Hf0).
    apply (nf_cglue _ _ _ c (clift t) f (clift b)); [| exact Hc | exact Hces | exact Hesc | exact (IHt l eq_refl) | | exact (IHb l Hl)].
    + exact (E_trans _ _ _ _ _ _ (E_clift _ _ _ _ _ Eu) (E_lift_glue _ _ _ _ _ _ _ Hb0 Ht0 Hf0)).
    + refine (nfsys_of_conv _ _ _ _ _ _ _ Hf); intros C HC Hok; rewrite !ty_dsubst_equiv;
        cbn [ty_dsubst tm_dsubst].
      pose proof (nfsys_of_has_ty _ _ _ _ _ Ht C HC Hok) as Hte; cbn [ty_dsubst] in Hte.
      pose proof (has_ty_dsubst (face_mgu C) _ _ _ Hb0) as Hbe; cbn [ty_dsubst] in Hbe.
      apply equiv_eq; [exact (W_El _ _ _ _ Hte) | exact (W_El _ _ _ _ Hbe) |
        exact (TE_sym _ _ _ _ (TE_El_lift _ _ _ _ Hte)) | exact (TE_sym _ _ _ _ (TE_El_lift _ _ _ _ Hbe))].
  (* A lift *)
  - intros Gamma j u a a' Eu Ha _ l Hl; pose proof (ty_eq_U_level _ _ _ Hl) as E; subst l; cbn [nflift].
    apply (nf_clift _ _ _ (clift a)); [exact (E_clift _ _ _ _ _ Eu) |].
    exact (nf_clift _ _ _ _ _ (Typing.E_refl _ _ _ _ (T_clift _ _ _ _ (nf_of_typed _ _ _ _ Ha))) Ha).
  (* The codes of the natural numbers, the empty type and unit *)
  - intros Gamma u j Eu l Hl; pose proof (ty_eq_U_level _ _ _ Hl) as E; subst j; cbn [nflift].
    apply nf_cnat, (E_trans _ _ _ _ _ _ (E_clift _ _ _ _ _ Eu)), E_lift_nat.
    exact (has_ty_wf_ctx _ _ _ _ (proj1 (tm_eq_has_ty _ _ _ _ _ Eu))).
  - intros Gamma u j Eu l Hl; pose proof (ty_eq_U_level _ _ _ Hl) as E; subst j; cbn [nflift].
    apply nf_cempty, (E_trans _ _ _ _ _ _ (E_clift _ _ _ _ _ Eu)), E_lift_empty.
    exact (has_ty_wf_ctx _ _ _ _ (proj1 (tm_eq_has_ty _ _ _ _ _ Eu))).
  - intros Gamma u j Eu l Hl; pose proof (ty_eq_U_level _ _ _ Hl) as E; subst j; cbn [nflift].
    apply nf_cunit, (E_trans _ _ _ _ _ _ (E_clift _ _ _ _ _ Eu)), E_lift_unit.
    exact (has_ty_wf_ctx _ _ _ _ (proj1 (tm_eq_has_ty _ _ _ _ _ Eu))).
  (* The code of sums *)
  - intros Gamma j u a b a' b' Eu Ha IHa Hb IHb l Hl; pose proof (ty_eq_U_level _ _ _ Hl) as E; subst j; cbn [nflift].
    pose proof (nf_of_typed _ _ _ _ Ha) as Ha0; pose proof (nf_of_typed _ _ _ _ Hb) as Hb0.
    apply (nf_csum _ _ _ (clift a) (clift b));
      [exact (E_trans _ _ _ _ _ _ (E_clift _ _ _ _ _ Eu) (E_lift_sum _ _ _ _ _ Ha0 Hb0)) |
       exact (IHa l Hl) | exact (IHb l Hl)].
  (* The code of identity types: its endpoints stay, at the lift's decoding. *)
  - intros Gamma j u a a0 a1 a' t0 t1 Eu Ha IHa H0 _ H1 _ l Hl; pose proof (ty_eq_U_level _ _ _ Hl) as E; subst j; cbn [nflift].
    pose proof (nf_of_typed _ _ _ _ Ha) as Ha0.
    pose proof (TE_sym _ _ _ _ (TE_El_lift _ _ _ _ Ha0)) as EEl.
    apply (nf_cid _ _ _ (clift a) a0 a1).
    + exact (E_trans _ _ _ _ _ _ (E_clift _ _ _ _ _ Eu)
        (E_lift_id [] _ _ _ _ _ Ha0 (nf_of_typed _ _ _ _ H0) (nf_of_typed _ _ _ _ H1))).
    + exact (IHa l Hl).
    + exact (nf_conv _ _ _ _ _ _ H0 (Typing.E_refl _ _ _ _ (nf_of_typed _ _ _ _ H0)) EEl).
    + exact (nf_conv _ _ _ _ _ _ H1 (Typing.E_refl _ _ _ _ (nf_of_typed _ _ _ _ H1)) EEl).
  (* A neutral at a decoding equal to a universe *)
  - intros Gamma c u e He _ l Hl.
    exact (nf_ne_lift _ _ _ _ (no_conv _ _ _ _ _ _ He (Typing.E_refl _ _ _ _ (ne_of_typed _ _ _ _ He)) Hl)).
  (* Conversion *)
  - intros Gamma A A' u u' t _ IH Euu EAA l Hl; pose proof (TE_trans _ _ _ _ _ EAA Hl) as EU.
    pose proof (IH l EU) as H.
    exact (nf_conv _ _ _ _ _ _ H (E_clift _ _ _ _ _ (E_conv _ _ _ _ _ _ Euu EU)) (nf_U_refl _ _ _ _ H)).
  (* Systems *)
  - intros Gamma T u l _; apply ns_nil.
  - intros Gamma T u C Cs n s Hp Hn IHn _ IHs l ->; cbn [nflift].
    cbn [ty_dsubst] in Hn, IHn.
    apply ns_cons; [exact Hp | | exact (IHs l eq_refl)].
    exact (IHn l (nf_U_refl _ _ _ _ Hn)).
  - intros Gamma T u C Cs s Hb _ IHs l ->; cbn [nflift].
    exact (ns_absurd _ _ _ _ _ _ Hb (IHs l eq_refl)).
Qed.

Corollary nf_of_lift Gamma l u t : nf_of Gamma (TU l) u t -> nf_of Gamma (TU (S l)) (clift u) (nflift t).
Proof. intros H; exact (proj1 (proj2 nf_of_lift_all) _ _ _ _ H l (nf_U_refl _ _ _ _ H)). Qed.

(** * Examples *)

(** The code of [bool] lifted is a normal form of its lift. *)
Example nf_of_lift_cbool : nf_of [] (TU 1) (clift (cbool 0)) (cbool 1).
Proof. exact (nf_of_lift _ _ _ _ (nf_cbool _ _ _ (Typing.E_refl _ _ _ _ (T_cbool _ _ _ (C_nil _))))). Qed.
