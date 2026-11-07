(** A composition is tied to its value at every closure valid at the points it reaches ([gkan_tie_valid];
    [cvalid], NbeKanValidParts.v), by GluingKanTie.v's [gtie_com_of_ckan] and NbeKanValidAny.v's
    [ckan_at_valid], with the sides of the Kan predicate swapped: the instance's line, on the left there,
    is any right side here, and so at a line of the rule [T_com] ([gkan_tie_line], by NbeKanValidWf.v's
    [cvalid_line]). Parts (n4e8d) and (n4e7a) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, after GluingKanUniv.v's [gtie_com_univ]; C3's GluingComAtLine.v (CartesianCircle)
    has no such relation.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Import GluingKanStage GluingKanTie NbeKanValidAny NbeKanValidWf NbeReach NbeSemComplete NbeKanSelf.
Import ListNotations.

Theorem gkan_tie_valid A rho delta : cereg rho -> cvalid A (preach rho delta) -> gkan_tie A rho delta.
Proof.
  intros G HV l Delta A' r r' a t b T B H.
  refine (gtie_com_of_ckan _ _ _ _ _ _ _ _ _ _ _ _ _ G H _); intros tau xi Theta _ _ k.
  pose proof (cereg_cenv_ctx Theta (fun n => n)) as GT.
  pose proof (cereg_ren xi _ (cereg_shift tau _ G)) as Gx.
  apply (ckan_at_sym _ _ _ _ _ _ Gx GT), (ckan_at_valid _ _ _ _ _ _ Gx GT).
  exact (cvalid_later A _ rho delta _ _ HV G (kreach_ren1 _ _ _ _ _) (fun _ _ Hp => Hp)).
Qed.

(** At a line of the rule [T_com], under an environment of its context. *)
Corollary gkan_tie_line phi Gamma Delta tau A rho delta : genv phi Gamma Delta tau rho delta ->
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A -> gkan_tie A rho delta.
Proof.
  intros (Hs & HG & _ & G & Hp & _) W; exact (gkan_tie_valid _ _ _ G (cvalid_line _ _ _ _ _ HG G Hs Hp W)).
Qed.

(** * Examples *)

(** At a Glue type of [bool]s, which needs no decoding's code. *)
Example gkan_tie_valid_glue a f rho delta : cereg rho -> gkan_tie (TGlue a TBool f TBool) rho delta.
Proof. intros G; apply gkan_tie_valid; [exact G | exact (conj I I)]. Qed.
