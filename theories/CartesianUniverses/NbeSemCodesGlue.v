(** The semantic rules of C4's completeness model for the code of Glue
    types (C4's Norm, part (n3d8f4), docs/plans/c4-norm.md): codes whose
    cofibrations entail each other, whose parts are equal at a universe
    under the cofibration with equal equivalences, and whose bases are
    equal at the universe are equal there (Typing.v's [E_cglue]); such
    a code decodes to the Glue type of the decodings ([TE_El_glue]);
    its lift is the code of the lifted part and base ([E_lift_glue]);
    and where its cofibration holds it equals its part ([E_cglue_face],
    part (n3d8g7c4a2b3)) (NbeSemJudg.v states the judgments).
    Since part (n3d8g7c5b2b2b) the rules take the codes' Kan clauses
    as hypotheses ([csem_kan], NbeSemJudg.v).

    Source: Written here. C3 (CartesianCircle) has no universes. Since
    the code evaluates as its part where its cofibration holds
    (Evaluation.v), the congruence is NbeGlueCodes.v's [urel_cglue],
    from the parts' relation there and the Glue type of the decodings
    off it ([csem_ty_lvl_glue], NbeSemGlueTy.v), with the code read
    back at the universe as Evaluation.v reads it: where its
    cofibration holds, as its part, and off it, as its base with the
    cofibration's canonical form and placeholders (part
    (n3d8g7c4a2b2)). The decoding unfolds the Glue type to the part's
    decoding on the cofibration and inverts [teq_] at the code read
    off it; the lift is cofinal with the code of the lifted parts
    ([ccof_clift_cglue]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeRbGlue, CartesianUniverses.NbeStatTeq,
    CartesianInterval.Faces, CartesianInterval.Decision,
    CartesianInterval.Instances, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, CartesianInterval.FacesCanon,
    CartesianUniverses.NbeSemLiftCodes,
    CartesianUniverses.NbeSemCodesPath, CartesianUniverses.NbeSemGlueTy,
    CartesianUniverses.NbeGlueCodes, CartesianUniverses.NbeReflectU,
    CartesianUniverses.NbeElCof, CartesianUniverses.NbeCofLevels,
    CartesianUniverses.NbeNeApp, CartesianUniverses.NbePerUnfold,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.NbeSemClift,
    CartesianUniverses.Equivalences, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Faces Decision InstanceLaws StageDecisions.
From Loquat.CartesianInterval Require Instances FacesCanon.
From Loquat.CartesianUniverses Require Export NbeSemLiftCodes.
From Loquat.CartesianUniverses Require Import Equivalences NbeRbGlue NbeStatTeq NbeSemCodesPath NbeSemGlueTy NbeGlueCodes
  NbeReflectU NbeElCof NbeCofLevels NbeNeApp NbePerUnfold NbeSubstWk NbeSemClift.
Import ListNotations.

(** * The readback of codes of Glue types *)

Lemma rb_cglue n l c T f B rho delta : readback_code (S n) l (TGlue c T f B) rho delta =
  if decide [] (csubst delta c) then readback_code n l T rho delta
  else
    match rbsys (fun e => readback_code n l T (venv (face_mgu e) rho)
                           (dcomp (face_mgu e) delta)) (faces (csubst delta c)),
          rbsys (fun e => readback n (equiv T B) (venv (face_mgu e) rho)
                           (dcomp (face_mgu e) delta)
                           (eval n f (venv (face_mgu e) rho) (dcomp (face_mgu e) delta)))
            (faces (csubst delta c)),
          readback_code n l B rho delta with
    | Some t, Some f', Some b => Some (cglue (FacesCanon.ccanon (csubst delta c)) t f' b)
    | _, _, _ => None
    end.
Proof. reflexivity. Qed.

(** On its cofibration, a code of a Glue type reads back as its part
    ([E_cglue_face]), whose value it takes. *)
Lemma urb_cglue_on j c t f b rho delta ta : cereg rho ->
  decide [] (csubst (dcomp dvar delta) c) = true ->
  urb j (ceval t rho delta) ta -> urb j (ceval (cglue c t f b) rho delta) ta.
Proof.
  intros G Ed H; apply (urb_at j (ceval t rho delta)); [exact (creg_mono _ (creg_cglue c t f b rho delta G)) | | exact H].
  intros m; exists (S m); unfold ceval; rewrite eval_cglue; cbv beta; rewrite Ed.
  apply eval_le; [lia |]; intros k; apply (cereg_mono _ G); lia.
Qed.

(** The system of the readbacks of a code's part at the faces [es], from
    some fuel on, in environments read with as much fuel or more:
    NbeRbGlue.v's [crbtys] in codes. *)
Definition crbcodes (l : nat) (T : ty) (rho : cenv) (delta : stage) (es : list eqn) (S' : tm) : Prop :=
  exists m0, forall m k, m0 <= m -> m <= k ->
    rbsys (fun e => readback_code m l T (venv (face_mgu e) (cat rho k))
                     (dcomp (face_mgu e) delta)) es = Some S'.

(** A term read back at the universe is its decoding's code. *)
Lemma urb_code_el l t rho sigma delta u : cereg rho ->
  urb l (ceval t (cenv_shift sigma rho) delta) u ->
  exists m0, forall m k, m0 <= m -> m <= k ->
    readback_code m l (TEl t) (venv sigma (cat rho k)) delta = Some u.
Proof.
  intros G (m0 & H); exists (S m0); intros [| m] k L1 L2; [lia |]; cbn [readback_code].
  rewrite (readback_univ_any m l _ _ (fun _ => vbot) dvar).
  refine (readback_le m0 m (TU l) _ _ _ _ _ (eval m t (venv sigma (cat rho k)) delta) u ltac:(lia)
            (env_le_refl _) (seq_refl _) _ H).
  intros s; apply eval_le; [lia | apply env_le_venv_cat; [exact G | lia]].
Qed.

(** Parts that read back alike at each face give systems that agree. *)
Lemma crbcodes_agree l t rho delta t' rho' delta' es : cereg rho -> cereg rho' ->
  (forall e, In e es -> exists u,
     urb l (ceval t (cenv_shift (face_mgu e) rho) (dcomp (face_mgu e) delta)) u /\
     urb l (ceval t' (cenv_shift (face_mgu e) rho') (dcomp (face_mgu e) delta')) u) ->
  exists S', crbcodes l (TEl t) rho delta es S' /\ crbcodes l (TEl t') rho' delta' es S'.
Proof.
  intros G G' H; induction es as [| e es IH].
  { exists abort; split; exists 0; intros; reflexivity. }
  destruct IH as (S' & (m1 & H1) & (m1' & H1')); [intros e' He'; apply H; right; exact He' |].
  destruct (H e (or_introl eq_refl)) as (x & U & U').
  destruct (urb_code_el _ _ _ _ _ _ G U) as (m2 & H2).
  destruct (urb_code_el _ _ _ _ _ _ G' U') as (m2' & H2').
  exists (tsplit (eqc e) x (disj es) S'); split;
    [exists (Nat.max m1 m2) | exists (Nat.max m1' m2')]; intros m k Le Lk; cbn [rbsys].
  - rewrite (H1 m k ltac:(lia) Lk), (H2 m k ltac:(lia) Lk); reflexivity.
  - rewrite (H1' m k ltac:(lia) Lk), (H2' m k ltac:(lia) Lk); reflexivity.
Qed.

(** Off its cofibration, a code of a Glue type reads back from the
    systems of its part and of its equivalence at the faces of its
    cofibration, and from its base's readback, with the cofibration's
    canonical form. *)
Lemma urb_cglue_off j c t f b rho delta S' s tb : cereg rho ->
  decide [] (csubst (dcomp dvar delta) c) = false ->
  crbcodes j (TEl t) (cenv_shift dvar rho) (dcomp dvar delta) (faces (csubst (dcomp dvar delta) c)) S' ->
  crbeqv (TEl t) (TEl b) f (cenv_shift dvar rho) (dcomp dvar delta) (faces (csubst (dcomp dvar delta) c)) s ->
  urb j (ceval b (cenv_shift dvar rho) (dcomp dvar delta)) tb ->
  urb j (ceval (cglue c t f b) rho delta)
    (cglue (FacesCanon.ccanon (csubst (dcomp dvar delta) c)) S' s tb).
Proof.
  intros G Ed (m1 & H1) (m2 & H2) (n & Hb).
  set (m := Nat.max n (Nat.max m1 m2)); exists (S (S (S m))).
  unfold ceval; rewrite eval_cglue; cbn [readback]; rewrite Ed.
  unfold vcode; rewrite rb_cglue, Ed.
  set (r := venv dvar (cat rho (S (S (S m))))).
  set (F := faces (csubst (dcomp dvar delta) c)) in *.
  assert (E1 : rbsys (fun e => readback_code (S m) j (TEl t) (venv (face_mgu e) r)
                                (dcomp (face_mgu e) (dcomp dvar delta))) F = Some S')
    by exact (H1 (S m) (S (S (S m))) ltac:(lia) ltac:(lia)).
  assert (E2 : rbsys (fun e => readback (S m) (equiv (TEl t) (TEl b)) (venv (face_mgu e) r)
                                (dcomp (face_mgu e) (dcomp dvar delta))
                                (eval (S m) f (venv (face_mgu e) r) (dcomp (face_mgu e) (dcomp dvar delta)))) F
               = Some s)
    by exact (H2 (S m) (S (S (S m))) ltac:(lia) ltac:(lia)).
  rewrite E1, E2; cbn [readback_code].
  assert (Hr : env_le (venv dvar (cat rho n)) r)
    by (apply env_le_venv; intros i; apply (cereg_mono _ G); lia).
  rewrite (readback_univ_any m j r (dcomp dvar delta) (fun _ => vbot) dvar).
  rewrite (readback_le n m (TU j) _ _ _ _ _ (eval m b r (dcomp dvar delta)) _ ltac:(lia)
             (env_le_refl _) (seq_refl _) (fun s => eval_le n m b _ _ _ s ltac:(lia) Hr) Hb).
  reflexivity.
Qed.

(** Equal Glue closures off their cofibrations read their equivalences
    back alike at the faces, through [teq_glue]'s derivation at
    [equiv T B]. *)
Lemma crbeqv_of_cteq j a T f B rho delta a' T' f' B' rho' delta' : cereg rho -> cereg rho' ->
  decide [] (csubst delta a) = false -> decide [] (csubst delta' a') = false ->
  cteq j (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' ->
  exists s, crbeqv T B f rho delta (faces (csubst delta a)) s /\
    crbeqv T' B' f' rho' delta' (faces (csubst delta a)) s.
Proof.
  intros G G' Ed Ed' (R & D).
  inversion D as [| | | | | | ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? RE ? ? ? _ _ _ _ _ _ _ _ _ _ DE Hf
                  | | | | |]; subst; try congruence.
  apply crbeqv_agree; [exact G | exact G' |]; intros e He.
  assert (Ee : decide [] (csubst (dcomp (face_mgu e) delta) a) = true)
    by exact (proj2 (FacesCanon.decide_stage_sat _ _ _) (face_mgu_sat_cof _ _ He)).
  pose proof (cereg_shift (face_mgu e) _ G) as Ge; pose proof (cereg_shift (face_mgu e) _ G') as Ge'.
  exact (proj1 (proj2 (proj2 (proj2 (teq_stat_levels j _ _ _ _ _ _ _ (DE _ Ee) Ge Ge'))) _ _ _ _ (DE _ Ee) Ge')
           _ _ (Hf _ Ee)).
Qed.

(** Codes of Glue types read back alike: on their cofibrations, as their
    parts; off them, from their parts at the faces, their equivalences,
    through the equality of the Glue types, and their bases. *)
Lemma urb_cglue_of j c c' t t' f f' b b' rho rho' delta : cereg rho -> cereg rho' ->
  decide [] (csubst (dcomp dvar delta) c) = decide [] (csubst (dcomp dvar delta) c') ->
  (forall sigma, decide [] (csubst (dcomp sigma (dcomp dvar delta)) c)
                 = decide [] (csubst (dcomp sigma (dcomp dvar delta)) c')) ->
  (decide [] (csubst (dcomp dvar delta) c) = true -> exists u,
     urb j (ceval t rho delta) u /\ urb j (ceval t' rho' delta) u) ->
  (forall e, In e (faces (csubst (dcomp dvar delta) c)) -> exists u,
     urb j (ceval t (cenv_shift (face_mgu e) (cenv_shift dvar rho)) (dcomp (face_mgu e) (dcomp dvar delta))) u /\
     urb j (ceval t' (cenv_shift (face_mgu e) (cenv_shift dvar rho')) (dcomp (face_mgu e) (dcomp dvar delta))) u) ->
  (exists u, urb j (ceval b (cenv_shift dvar rho) (dcomp dvar delta)) u /\
     urb j (ceval b' (cenv_shift dvar rho') (dcomp dvar delta)) u) ->
  cteq j (TGlue c (TEl t) f (TEl b)) (cenv_shift dvar rho) (dcomp dvar delta)
    (TGlue c' (TEl t') f' (TEl b')) (cenv_shift dvar rho') (dcomp dvar delta) ->
  exists u, urb j (ceval (cglue c t f b) rho delta) u /\ urb j (ceval (cglue c' t' f' b') rho' delta) u.
Proof.
  intros G G' D0 Ds Hon Hf (tb & Tb & Tb') HA.
  pose proof (cereg_shift dvar _ G) as G1; pose proof (cereg_shift dvar _ G') as G1'.
  destruct (decide [] (csubst (dcomp dvar delta) c)) eqn:Ed.
  - destruct (Hon eq_refl) as (ta & Ta & Ta'); exists ta; split; apply urb_cglue_on; try assumption.
    exact (eq_sym D0).
  - destruct (crbcodes_agree j t _ _ t' _ _ _ G1 G1' Hf) as (S' & HS & HS').
    destruct (crbeqv_of_cteq j c (TEl t) f (TEl b) _ _ c' (TEl t') f' (TEl b') _ _ G1 G1' Ed (eq_sym D0) HA) as (s & Hq & Hq').
    exists (cglue (FacesCanon.ccanon (csubst (dcomp dvar delta) c)) S' s tb); split;
      [apply urb_cglue_off; assumption |].
    rewrite (FacesCanon.ccanon_agree _ _ _ _ Ds); rewrite (FacesCanon.faces_agree _ _ _ _ Ds) in HS', Hq'.
    apply urb_cglue_off; [exact G' | exact (eq_sym D0) | exact HS' | exact Hq' | exact Tb'].
Qed.

(** Codes of Glue types whose cofibrations entail each other, whose
    parts are equal at a universe under the cofibration, and whose
    bases are equal there read back alike. *)
Lemma urb_cglue phi Gamma l c c' t t' f f' b b' :
  entails (c :: phi) c' -> entails (c' :: phi) c ->
  csem_tm_eq (c :: phi) Gamma t t' (TU l) -> csem_tm_eq phi Gamma b b' (TU l) ->
  csem_ty_lvl phi Gamma l (TGlue c (TEl t) f (TEl b)) (TGlue c' (TEl t') f' (TEl b')) ->
  forall delta tau rho tau' rho', Instances.sat delta phi -> cereg rho -> cereg rho' ->
    csub_per Gamma delta tau rho tau' rho' -> exists u,
    urb l (ceval (tm_subst tau (cglue c t f b)) rho delta) u /\
    urb l (ceval (tm_subst tau' (cglue c' t' f' b')) rho' delta) u.
Proof.
  intros Hc Hc' (_ & Ht) ((HG & _) & Hb) HA delta tau rho tau' rho' Hs G G' E.
  pose proof (Instances.sat_comp _ dvar _ Hs) as Hs1.
  pose proof (cereg_shift dvar _ G) as G1; pose proof (cereg_shift dvar _ G') as G1'.
  pose proof (csem_shift _ _ _ _ _ _ _ dvar HG Hs G G' E) as E1.
  pose proof (Hb _ _ _ _ _ Hs1 G1 G1' E1) as U; apply cper_univ_iff in U.
  destruct U as ((C & C' & _) & U & _); destruct (urb_rel_id _ _ _ C C' U) as (tb & Tb & Tb').
  pose proof (decide_entails_iff phi c c' _ Hs1 Hc Hc') as D0.
  cbn [tm_subst]; apply urb_cglue_of; [exact G | exact G' | exact D0 | | | | exists tb; exact (conj Tb Tb') | ].
  - intros sigma; exact (decide_entails_iff phi c c' _ (Instances.sat_comp _ sigma _ Hs1) Hc Hc').
  - intros Ed.
    assert (Ed0 : decide [] (csubst delta c) = true)
      by (rewrite <- Ed; f_equal; apply csubst_seq, seq_sym, dcomp_id_l).
    pose proof (Ht _ _ _ _ _ (Instances.sat_cons _ _ _ Hs (decide_sound _ _ Ed0)) G G' E) as V.
    apply cper_univ_iff in V; destruct V as ((D & D' & _) & V & _).
    exact (urb_rel_id _ _ _ D D' V).
  - intros e He.
    assert (Ee : decide [] (csubst (dcomp (face_mgu e) (dcomp dvar delta)) c) = true)
      by exact (proj2 (FacesCanon.decide_stage_sat _ _ _) (face_mgu_sat_cof _ _ He)).
    pose proof (Instances.sat_comp _ (face_mgu e) _ Hs1) as Hs2.
    pose proof (Ht _ _ _ _ _ (Instances.sat_cons _ _ _ Hs2 (decide_sound _ _ Ee))
                  (cereg_shift (face_mgu e) _ G1) (cereg_shift (face_mgu e) _ G1')
                  (csem_shift _ _ _ _ _ _ _ (face_mgu e) HG Hs1 G1 G1' E1)) as V.
    apply cper_univ_iff in V; destruct V as ((D & D' & _) & V & _).
    exact (urb_rel_id _ _ _ D D' V).
  - exact (HA _ _ _ _ _ Hs1 G1 G1' E1).
Qed.

(** * The rules *)

Lemma csem_cglue phi Gamma l c c' t t' f f' b b' :
  entails (c :: phi) c' -> entails (c' :: phi) c ->
  csem_tm_eq (c :: phi) Gamma t t' (TU l) ->
  csem_tm_eq (c :: phi) Gamma f f' (equiv (TEl t) (TEl b)) ->
  csem_tm_eq phi Gamma b b' (TU l) -> csem_kan phi Gamma l (cglue c t f b) -> csem_kan phi Gamma l (cglue c' t' f' b') ->
  csem_tm_eq phi Gamma (cglue c t f b) (cglue c' t' f' b') (TU l).
Proof.
  intros Hc Hc' Ht Hf Hb K K'; pose proof (proj1 (proj1 Hb)) as HG.
  pose proof (csem_ty_lvl_glue _ _ _ _ _ _ _ _ _ _ _ _ Hc Hc' HG (csem_el_lvl _ _ _ _ _ Ht) Hf
                (csem_el_lvl _ _ _ _ _ Hb)) as HA.
  rewrite Nat.max_id in HA.
  pose proof (csem_urb_rel _ _ _ _ _ HG (urb_cglue phi Gamma l c c' t t' f f' b b' Hc Hc' Ht Hb HA)) as HU.
  split; [apply csem_univ, HG |].
  intros delta tau rho tau' rho' Hs G G' E; cbn [ty_subst tm_subst].
  apply (proj2 (cper_univ_iff _ _ _ _ _)).
  apply (urel_cglue l c c' _ _ _ _ _ _ rho rho' delta G G').
  - intros sigma; exact (decide_entails_iff phi c c' _ (Instances.sat_comp _ sigma _ Hs) Hc Hc').
  - intros xi sigma Ds.
    destruct (csem_kripke _ _ _ _ _ _ _ xi sigma HG Hs G G' E) as (Hs' & G3 & G3' & E3).
    exact (proj1 (cper_univ_iff _ _ _ _ _)
             (proj2 Ht _ _ _ _ _ (Instances.sat_cons _ _ _ Hs' (decide_sound _ _ Ds)) G3 G3' E3)).
  - intros xi sigma.
    destruct (csem_kripke _ _ _ _ _ _ _ xi sigma HG Hs G G' E) as (Hs' & G3 & G3' & E3).
    exact (HA _ _ _ _ _ Hs' G3 G3' E3).
  - exact (HU _ _ _ _ _ Hs G G' E).
  - exact (K _ _ _ _ _ Hs G G' E).
  - exact (K' _ _ _ _ _ Hs G' G (csub_per_sym _ _ (csem_ctx_csctx _ _ _ HG Hs) _ _ _ _ G G' E)).
Qed.

(** A code of a Glue type decodes to the Glue type of the decodings:
    on its cofibration, to its part's decoding, which the Glue type
    unfolds to, and off it, to the Glue type it reads. *)
Corollary csem_el_glue phi Gamma l c t f b : csem_has_ty phi Gamma (cglue c t f b) (TU l) ->
  csem_ty_eq phi Gamma (TEl (cglue c t f b)) (TGlue c (TEl t) f (TEl b)).
Proof.
  intros ((HG & _) & H); split; [exact HG |]; exists l.
  intros delta tau rho tau' rho' Hs G G' E; cbn [ty_subst].
  pose proof (proj1 (cper_univ_iff _ _ _ _ _) (H _ _ _ _ _ Hs G G' E)) as U; cbn [tm_subst] in U.
  destruct (teq_decode_urel l _ _ _ _ _ _ G G' U) as (R & D).
  pose proof (creg_cglue c (tm_subst tau' t) (tm_subst tau' f) (tm_subst tau' b) rho' delta G') as CX'.
  destruct (teq_sym_lvl _ _ _ _ _ _ _ _ D (cereg_mono _ G) (cereg_mono _ G')) as (Ds & _).
  exists R; destruct (decide [] (csubst (dcomp dvar delta) c)) eqn:Ed.
  - assert (Ed0 : decide [] (csubst delta c) = true)
      by (rewrite <- Ed; f_equal; apply csubst_seq, seq_sym, dcomp_id_l).
    pose proof (creg_eval (tm_subst tau' t) _ delta G') as CT'.
    assert (F : ccof (ceval (tm_subst tau' t) rho' delta)
                  (ceval (cglue c (tm_subst tau' t) (tm_subst tau' f) (tm_subst tau' b)) rho' delta)).
    { refine (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ CT'))) _).
      refine (ccof_trans _ _ _ (ccof_sym _ _ (ccof_cglue_on c _ _ _ rho' delta G' dvar Ed)) _).
      exact (ccof_comp_eq _ _ (comp_eq_shift_dvar _ CX')). }
    pose proof (teq_el_cof l (uels l) (fun i _ => uels_creg l i) (fun i Hi => proj2 (uels_laws l i Hi))
                  (fun i Hi => uels_cof l i Hi) _ _ _ _ _ _ _ Ds G' G _ _ _ G' F) as D1.
    destruct (teq_sym_lvl _ _ _ _ _ _ _ _ D1 (cereg_mono _ G') (cereg_mono _ G)) as (D2 & _).
    exact (teq_glue_r_any l (uels l) _ _ _ _ _ _ _ D2 (cereg_mono _ G) _ _ _ Ed0).
  - pose proof (teq_el_inv l _ _ _ _ _ _ _ _ _ G' Ds (ccode_cglue_off c _ _ _ rho' delta dvar Ed)) as D1.
    destruct (teq_sym_lvl _ _ _ _ _ _ _ _ D1 (cereg_mono _ (cereg_code _ dvar CX')) (cereg_mono _ G))
      as (D2 & _).
    pose proof (proj1 (teq_cof_lvl _ _ _ _ _ _ _ _ D2 G (cereg_code _ dvar CX')) _ _ G (cereg_shift dvar _ G')
                  (cenv_cof_refl _) (cenv_cof_cglue_off c _ _ _ rho' delta G' dvar Ed)) as D3.
    exact (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D3 G (cereg_shift dvar _ G')) _ _ _ _ G G'
             (ceenv_refl _) (seq_refl _) (ceenv_shift_dvar _ G') (dcomp_id_l delta)).
Qed.

(** The lift of a code of a Glue type is the code of the lifted part
    and base: the lift's relation at the universe above, moved along
    [ccof_clift_cglue]. *)
Lemma csem_lift_glue phi Gamma l c t f b : csem_has_ty phi Gamma b (TU l) ->
  csem_has_ty (c :: phi) Gamma t (TU l) -> csem_has_ty (c :: phi) Gamma f (equiv (TEl t) (TEl b)) ->
  csem_kan phi Gamma l (cglue c t f b) -> csem_kan phi Gamma (S l) (clift (cglue c t f b)) ->
  csem_tm_eq phi Gamma (clift (cglue c t f b)) (cglue c (clift t) f (clift b)) (TU (S l)).
Proof.
  intros Hb Ht Hf K K1.
  assert (H : csem_has_ty phi Gamma (cglue c t f b) (TU l))
    by (apply csem_cglue; first [apply entails_head | assumption]).
  destruct (csem_clift _ _ _ _ _ H K1 K1) as (HU & H1); split; [exact HU |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (H1 _ _ _ _ _ Hs G G' E) as P; cbn [tm_subst] in P |- *.
  refine (cper_ccof _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G') (ccof_refl _) _ P).
  apply ccof_clift_cglue, G'.
Qed.

(** Where its cofibration holds, a code of a Glue type equals its part
    at the universe ([E_cglue_face]): it evaluates as its part at every
    stage, so cofinally with it. *)
Theorem csem_cglue_face phi Gamma l c t f b : csem_has_ty phi Gamma b (TU l) ->
  csem_has_ty (c :: phi) Gamma t (TU l) -> csem_has_ty (c :: phi) Gamma f (equiv (TEl t) (TEl b)) ->
  entails phi c -> csem_tm_eq phi Gamma (cglue c t f b) t (TU l).
Proof.
  intros ((HG & _) & _) (_ & Ht) _ Hc; split; [apply csem_univ, HG |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (Ht _ _ _ _ _ (Instances.sat_cons _ _ _ Hs (Instances.sat_entails _ _ _ Hs Hc)) G G' E) as P.
  cbn [tm_subst ty_subst] in P |- *.
  assert (Ed : decide [] (csubst (dcomp dvar delta) c) = true)
    by exact (decide_complete _ _ (Instances.sat_entails _ _ _ (Instances.sat_comp _ dvar _ Hs) Hc)).
  pose proof (creg_eval (tm_subst tau t) _ delta G) as CT.
  pose proof (creg_cglue c (tm_subst tau t) (tm_subst tau f) (tm_subst tau b) rho delta G) as CX.
  refine (cper_ccof _ _ _ _ _ _ _ G CX (creg_eval _ _ _ G') _ (ccof_refl _) P).
  refine (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ CT))) _).
  refine (ccof_trans _ _ _ (ccof_sym _ _ (ccof_cglue_on c _ _ _ rho delta G dvar Ed)) _).
  exact (ccof_comp_eq _ _ (comp_eq_shift_dvar _ CX)).
Qed.

(** * Examples *)

(** In the empty context, the code of a Glue type at a cofibration
    that never holds, over the code of [bool], has the type [TU 0],
    given the Kan clauses of the codes, and decodes to the Glue type of
    the decodings. *)
Example csem_cglue_never : csem_kan [] [] 0 (cbool 0) -> csem_kan [] [] 0 (cglue (ceq d0 d1) (cbool 0) abort (cbool 0)) ->
  csem_has_ty [] [] (cglue (ceq d0 d1) (cbool 0) abort (cbool 0)) (TU 0) /\
  csem_ty_eq [] [] (TEl (cglue (ceq d0 d1) (cbool 0) abort (cbool 0)))
    (TGlue (ceq d0 d1) (TEl (cbool 0)) abort (TEl (cbool 0))).
Proof.
  intros K0 K; assert (Hb : entails [ceq d0 d1] cbot)
    by (apply (entails_bot01 _ d0); [apply Entailment.E_refl | apply entails_head]).
  assert (H : csem_has_ty [] [] (cglue (ceq d0 d1) (cbool 0) abort (cbool 0)) (TU 0)).
  { apply csem_cglue; first [apply entails_head | exact K | apply csem_cbool; [exact I | exact K0]
                            | apply csem_tm_absurd]; first [exact Hb | apply csem_ctx_nil]. }
  split; [exact H | apply (csem_el_glue _ _ 0), H].
Qed.
