(** Examples of C4-SNe's judgments: types equal through the decoding of
    codes. A variable [p] of a path type in the universe, from the code
    of [bool] to the code of a path type, decodes at [0] to a type equal
    to [bool], and at [1] to one equal to a path type, although
    [TEl (papp p 0)] and [TEl (papp p 1)] have the same head and no
    reduction of the syntax reaches [bool] from the first: only the type
    of [p] gives its endpoints. So C1b-SNe's inversion of type equality
    by induction on derivations (CartesianPaths_SNe.Inversion) has no
    counterpart here, which is the question of the experiment
    "Injectivity under a cubical universe".

    Source: Written here, for the rules of Typing.v; the boundary
    equations of a path in the universe are those of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, MSCS 31, 2021, §2.10 and §2.12.

    System: CartesianUniverses_SNe. Layer: specification.
    Dependencies: CartesianUniverses_SNe.Presupposition, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses_SNe Require Export Presupposition.
Import ListNotations.

(** The code of the path type from [true] to [false] in [bool], along
    the constant line of [bool]'s code. *)
Definition cpath_tf : tm := cpath (cbool 0) ttrue tfalse.

Lemma cpath_tf_typed Gamma : wf_ctx Gamma -> has_ty Gamma cpath_tf (TU 0).
Proof.
  intros HG; apply T_cpath; cbn.
  - apply T_cbool, wf_ctx_dshift, HG.
  - eapply T_conv; [apply T_true, HG | apply TE_sym, TE_El_bool, HG].
  - eapply T_conv; [apply T_false, HG | apply TE_sym, TE_El_bool, HG].
Qed.

(** Its decoding is the path type it codes. *)
Example El_cpath_tf Gamma :
  wf_ctx Gamma -> ty_eq Gamma (TEl cpath_tf) (TPath TBool ttrue tfalse).
Proof.
  intros HG; destruct (cpath_inv _ _ _ _ _ (cpath_tf_typed _ HG)) as (Ha & H0 & H1).
  eapply TE_trans; [apply TE_El_path; eassumption |].
  apply TE_path; cbn.
  - apply TE_El_bool, wf_ctx_dshift, HG.
  - apply E_refl; eapply T_conv; [apply T_true, HG | apply TE_sym, TE_El_bool, HG].
  - apply E_refl; eapply T_conv; [apply T_false, HG | apply TE_sym, TE_El_bool, HG].
Qed.

(** A variable [p] of a path type in the universe, from [bool]'s code
    to [cpath_tf]. *)
Definition ctx_p : list ty := [TPath (TU 0) (cbool 0) cpath_tf].

Lemma wf_ctx_p : wf_ctx ctx_p.
Proof.
  apply C_cons; [apply C_nil |].
  apply W_path; cbn; [apply W_U, C_nil | apply T_cbool, C_nil |].
  apply cpath_tf_typed, C_nil.
Qed.

Lemma p_typed : has_ty ctx_p (var 0) (TPath (TU 0) (cbool 0) cpath_tf).
Proof. apply (T_var _ _ _ wf_ctx_p (in_here [] _)). Qed.

(** [p x] decodes to a type for every dimension term [x]. *)
Example El_p_wf r : wf_ty ctx_p (TEl (papp (var 0) r)).
Proof. apply W_El; exact (T_papp _ _ _ _ _ r p_typed). Qed.

(** At [0], the decoding of [p] is [bool]. *)
Example El_p0 : ty_eq ctx_p (TEl (papp (var 0) d0)) TBool.
Proof.
  eapply TE_trans; [apply TE_El, (E_papp0 _ _ _ _ _ p_typed) |].
  apply TE_El_bool, wf_ctx_p.
Qed.

(** At [1], it is the path type from [true] to [false]. *)
Example El_p1 : ty_eq ctx_p (TEl (papp (var 0) d1)) (TPath TBool ttrue tfalse).
Proof.
  eapply TE_trans; [apply TE_El, (E_papp1 _ _ _ _ _ p_typed) |].
  apply El_cpath_tf, wf_ctx_p.
Qed.

(** Without variables, a β-step reaches the code: the decoding of a
    constant line of codes is [bool] at every dimension term. *)
Example El_beta r :
  ty_eq [] (TEl (papp (plam (cbool 0)) r)) TBool.
Proof.
  assert (Hp : has_ty [] (plam (cbool 0)) (TPath (TU 0) (cbool 0) (cbool 0))).
  { apply T_plam; cbn; [apply T_cbool, C_nil | apply E_refl, T_cbool, C_nil ..]. }
  eapply TE_trans; [apply TE_El, (E_path_beta _ _ _ _ _ r Hp), T_cbool, C_nil |].
  apply TE_El_bool, C_nil.
Qed.
