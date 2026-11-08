(** Examples of C5's normal and neutral forms.

    Source: Written here, following the examples of C4's NormalForms.v
    (CartesianUniverses), with the forms of C5's new types.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NormalForms.
Import ListNotations.

(** The η-long normal form of a variable of [bool → bool]. *)
Example nf_eta_pi_example :
  nf_tm (SPi SBool SBool) (lam (app (var 1) (var 0))).
Proof. repeat econstructor. Qed.

Example nfty_example : nfty (TPi TBool (TPath TBool (var 0) ttrue)).
Proof. repeat constructor. Qed.

(** A Glue type over [bool] along [x = 0], whatever its parts there. *)
Example nfty_glue_example f : nfty (TGlue (ceq (dvar 0) d0) TBool f TBool).
Proof.
  constructor; [| constructor].
  intros H; apply entails_sound in H.
  specialize (H (fun _ => d1) (fun _ Hc => match Hc with end)); discriminate.
Qed.

(** Where the cofibration holds, a normal form of [T] is one of the Glue
    type. *)
Example nf_glue_face_example :
  nf_tm (SGlue (ceq (dvar 0) (dvar 0)) SBool SBool) ttrue.
Proof. constructor; [apply CartesianInterval_Conj.Entailment.E_refl | constructor]. Qed.

(** A stuck composition from [x] to [1] under [y = 0], whose tube is
    [p z] there and whose base is [true]; under the binder of the tube,
    [y] is index 2. *)
Example ne_com_example :
  ne (com TBool (dvar 0) d1 (ceq (dvar 1) d0)
        (tsplit (conj [(dvar 2, d0)]) (papp (var 0) (dvar 0)) (dnf []) abort) ttrue).
Proof.
  constructor.
  - discriminate.
  - intros H; apply entails_sound in H.
    specialize (H (fun _ => d1) (fun _ Hc => match Hc with end)); discriminate.
  - apply nfs_cons; repeat constructor.
  - constructor.
  - intros [_ [[H | H] _]]; discriminate.
Qed.

(** The eliminator of the circle into [bool], on a variable, is
    neutral. *)
Example ne_s1ind_example : ne (s1ind TBool ttrue ttrue (var 0)).
Proof. repeat constructor. Qed.

(** The code of the type of functions from a variable code to [bool],
    lifted one level: the lift is not normal, the code it equals is
    ([E_lift_pi], [E_lift_bool]). *)
Example nf_cpi_example : nf_tm SU (cpi (clift (var 0)) (cbool 1)).
Proof. apply nf_cpi; [apply nf_clift, ne_var | apply nf_cbool]. Qed.

(** The code of the type of paths in a line of codes [p x] from [true]
    to [false]: at the endpoints of the line, the decoding has no
    known shape, so any normal form is normal there. *)
Example nf_cpath_example :
  nf_tm SU (cpath (papp (var 0) (dvar 0)) ttrue tfalse).
Proof.
  apply nf_cpath; [apply nf_ne_u, ne_papp, ne_var | |];
    apply (nf_el SBool); constructor.
Qed.

(** A variable of the decoding of a variable code is a normal type's
    neutral, and so is a stuck composition in that decoding. *)
Example ne_com_el_example :
  ne (com (TEl (var 1)) (dvar 0) d1 (ceq (dvar 1) d0)
        (tsplit (conj [(dvar 2, d0)]) (var 0) (dnf []) abort) (var 0)).
Proof.
  constructor.
  - constructor.
  - discriminate.
  - intros H; apply entails_sound in H.
    specialize (H (fun _ => d1) (fun _ Hc => match Hc with end)); discriminate.
  - apply nfs_cons; repeat econstructor.
  - repeat econstructor.
Qed.

(** Numerals are normal, and so is [natrec] on a variable, with the
    closed type [nat] as its motive. *)
Example nf_succ_example : nf_tm SNat (tsucc (tsucc tzero)).
Proof. repeat constructor. Qed.

Example ne_natrec_example : ne (natrec TNat tzero (var 1) (var 0)).
Proof. repeat constructor. Qed.

(** The only normal form of a unit is [tstar]. *)
Example nf_star_example : nf_tm SUnit tstar.
Proof. constructor. Qed.

(** An injection of a normal form. *)
Example nf_inl_example : nf_tm (SSum SNat SBool) (tinl tzero).
Proof. repeat constructor. Qed.

(** A reflexive identification, the pair of the true cofibration and
    the constant path, with a stuck [J] on a variable. *)
Example nf_trefl_example : nf_tm (SId SNat) (idpair ctop (plam tzero)).
Proof. apply nf_idpair; repeat constructor. Qed.

Example ne_idJ_example : ne (idJ TNat TNat tzero (var 0)).
Proof. repeat constructor. Qed.

(** A composition in [nat] stuck for a neutral base. *)
Example ne_com_nat_example :
  ne (com TNat (dvar 0) d1 (ceq (dvar 1) d0)
        (tsplit (conj [(dvar 2, d0)]) (var 0) (dnf []) abort) (var 0)).
Proof.
  constructor.
  - discriminate.
  - intros H; apply entails_sound in H.
    specialize (H (fun _ => d1) (fun _ Hc => match Hc with end)); discriminate.
  - apply nfs_cons; repeat constructor.
  - repeat constructor.
  - intros [H _]; discriminate.
  - intros [[u H] _]; discriminate.
Qed.
