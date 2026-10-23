(** Injectivity of C4-SNe's type formers up to judgmental equality:
    equal path types have equal lines and endpoints, and equal
    decodings have equal codes. Both come from soundness and
    completeness of normalization, with no inversion of type equality:
    the normal type of a path type is built from the normal forms of
    its parts, and that of a decoding is the decoding of its code's
    normal form, which is injective on normal codes.

    Source: Written here, part (u4d2) of the experiment "Injectivity
    under a cubical universe" (docs/system-map.md, "Experiments").
    Abel, Öhman and Vezzosi, Decidability of Conversion for Type
    Theory in Type Theory, POPL 2018, Theorem 3.25 (Π-injectivity),
    state the same property of function types and prove it from their
    logical relation; here it comes from normalization by evaluation.

    System: CartesianUniverses_SNe. Layer: algorithms.
    Dependencies: CartesianUniverses_SNe.Soundness,
    CartesianUniverses_SNe.NormDecode, CartesianUniverses_SNe.NormLaws.

    License: MIT. *)

From Loquat.CartesianUniverses_SNe Require Export Soundness NormDecode NormLaws.

(** * Path types *)

Theorem path_inj Gamma A a0 a1 B b0 b1 :
  ty_eq Gamma (TPath A a0 a1) (TPath B b0 b1) ->
  ty_eq (dshift_ctx Gamma) A B /\ tm_eq Gamma a0 b0 (ty_dsubst1 d0 A) /\
  tm_eq Gamma a1 b1 (ty_dsubst1 d1 A).
Proof.
  intros E; destruct (ty_eq_wf _ _ _ E) as [HA HB].
  apply wf_path_inv in HA as (HA & Ha0 & Ha1); apply wf_path_inv in HB as (HB & Hb0 & Hb1).
  pose proof (completeness_ty _ _ _ E) as N; rewrite !normty_path in N.
  injection N as NA N0 N1.
  assert (EA : ty_eq (dshift_ctx Gamma) A B) by now apply ty_eq_normty.
  split; [exact EA |]; split; apply tm_eq_norm; try assumption.
  - eapply T_conv; [eassumption | apply ty_eq_line, TE_sym, EA].
  - transitivity (norm Gamma (ty_dsubst1 d0 B) b0); [exact N0 |].
    apply norm_ty_eq, ty_eq_line, TE_sym, EA.
  - eapply T_conv; [eassumption | apply ty_eq_line, TE_sym, EA].
  - transitivity (norm Gamma (ty_dsubst1 d1 B) b1); [exact N1 |].
    apply norm_ty_eq, ty_eq_line, TE_sym, EA.
Qed.

(** * Decodings *)

(** A normal code: the code of [bool] is at level [0]. *)
Fixpoint ncode (t : tm) : Prop :=
  match t with
  | cbool l => l = 0
  | cpath a _ _ => ncode a
  | _ => True
  end.

Lemma code_cases t :
  (exists l, t = cbool l) \/ (exists a a0 a1, t = cpath a a0 a1) \/ notcode t.
Proof.
  destruct t; try (left; eexists; reflexivity);
    try (right; left; do 3 eexists; reflexivity); right; right; exact I.
Qed.

Lemma decty_el t : notcode t -> decty t = TEl t.
Proof. destruct t; first [contradiction | reflexivity]. Qed.

Lemma decty_inj t : forall u, ncode t -> ncode u -> decty t = decty u -> t = u.
Proof.
  induction t; intros u Ht Hu E;
    destruct (code_cases u) as [[l ->] | [(b & b0 & b1 & ->) | Hn]];
    cbn in E, Ht, Hu |- *; try rewrite (decty_el u Hn) in E; try discriminate E;
    try (injection E as E; now subst).
  - now subst.
  - injection E as E -> ->; f_equal; auto.
Qed.

Lemma ncode_readback n T : (forall sigma, rtnu (T sigma)) -> ncode (readback_code n T).
Proof.
  revert T; induction n as [| n IH]; intros T HU; [exact I |].
  cbn [readback_code]; pose proof (HU dvar) as H0.
  destruct (T dvar) as [| L e0 e1 | | e]; cbn in H0 |- *; [reflexivity | | exact I |].
  - apply IH; intros sigma; apply rtnu_rline, HU.
  - destruct e; cbn in H0 |- *; first [contradiction | exact I].
Qed.

Lemma ncode_norm Gamma a : ncode (norm Gamma (TU 0) a).
Proof.
  set (v := eval a (env Gamma (fun n => n)) dvar).
  assert (HU : forall sigma, rtnu (vdecode v sigma))
    by (intros sigma; apply rnu_decode, (proj2 eval_rnu_all), env_rnu).
  unfold norm; fold v; unfold fuel; cbn [readback evalty].
  apply ncode_readback, HU.
Qed.

Theorem El_inj Gamma a b : ty_eq Gamma (TEl a) (TEl b) -> tm_eq Gamma a b (TU 0).
Proof.
  intros E; destruct (ty_eq_wf _ _ _ E) as [Ha Hb].
  inversion Ha; inversion Hb; subst; apply tm_eq_norm; try assumption.
  pose proof (completeness_ty _ _ _ E) as N; rewrite !normty_El in N.
  apply decty_inj; [apply ncode_norm | apply ncode_norm | exact N].
Qed.
