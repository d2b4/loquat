(** A Kripke gluing relation between C2-Plain's terms, judged under no
    cofibration hypotheses, and the readings and values of its
    evaluation (Domain.v), toward the soundness of (a′)'s readback. A
    term is glued to a reading at [bool] when the reading is out of fuel
    or a normal form the term is related to (NfOf.v). At a Glue type the
    relation reads the type: where its cofibration holds the term is
    glued as an element of its [T], which the type equals there
    ([TE_glue_face]); elsewhere its [unglue] is glued to the reading's
    at the base. The parts under the cofibration are read at the later
    stages where it holds, so a value, glued at every stage, carries
    them. The relation is closed under definedness and substitution of
    dimensions, and it holds of the reading out of fuel. Part (q4) of
    the experiment "Soundness of (a′) on C2-Plain"
    (docs/experiments/plainness-soundness.md).

    Source: Written here, following C2's Gluing.v (CartesianGlue) for
    the fragment, and through it C1c's Gluing.v (CartesianPiSigma) and
    Hu, Jang and Pientka, Normalization by evaluation for modal
    dependent type theory, JFP 33, 2023, §7.2 (the gluing model, from
    p. 30). Departure: without Π, Σ and paths, the relation is defined
    by recursion on the syntactic type, not on a shape, since the parts
    of a Glue type are its subterms.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NfOfRen,
    CartesianGlue_Plain.Injectivity, CartesianGlue_Plain.Stability,
    CartesianGlue_Plain.ReadingLaws, CartesianGlue.ContextLaws,
    CartesianGlue.SyntaxLaws, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianGlue_Plain Require Export NfOfRen Injectivity ReadingLaws.
From Loquat.CartesianGlue_Plain Require Import Stability.
From Loquat.CartesianGlue Require Import ContextLaws SyntaxLaws.
Import ListNotations.

(** * The relation *)

(** A reading that [bool]'s elimination reads as a constant or a
    neutral: a normal form, or out of fuel. *)
Definition rnormal (a : rd) : Prop := match a with RNf _ | RBot => True | _ => False end.

Lemma rnormal_le a b : rle a b -> rnormal b -> rnormal a.
Proof. destruct a, b; simpl; easy. Qed.

(** [rglued Δ T u a]: [u] has type [T] in [Δ] and is glued to the
    reading [a]. *)
Fixpoint rglued (Delta : list ty) (T : ty) (u : tm) (a : rd) {struct T} : Prop :=
  has_ty [] Delta u T /\
  match T with
  | TBool =>
      rnormal a /\
      forall t, rnfo a = Some t -> nf_of Delta TBool u t
  | TGlue c T1 e B =>
      if decide [] c then rglued Delta T1 u a
      else rglued Delta B (unglue c e u) (vunglue a)
  | _ => False
  end.

(** [glued Δ T u v]: [u] is glued to [v] at every stage. *)
Definition glued (Delta : list ty) (T : ty) (u : tm) (v : val) : Prop :=
  forall sigma, rglued (dctx sigma Delta) (ty_dsubst sigma T) (tm_dsubst sigma u) (v sigma).

Lemma rglued_typed Delta T u a : rglued Delta T u a -> has_ty [] Delta u T.
Proof. destruct T; intros [H _]; exact H. Qed.

Lemma glued_typed Delta T u v : glued Delta T u v -> has_ty [] Delta u T.
Proof.
  intros H; pose proof (rglued_typed _ _ _ _ (H dvar)) as Hu.
  now rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in Hu.
Qed.

(** * Definedness *)

(** A reading less defined than a glued one is glued. *)
Theorem rglued_le T : forall Delta u a b, rle a b -> rglued Delta T u b -> rglued Delta T u a.
Proof.
  induction T as [| | | | c T1 IH1 e B IHB]; intros Delta u a b Hab; cbn [rglued];
    intros [Hu H]; split; try exact Hu; try contradiction.
  - split; [exact (rnormal_le _ _ Hab (proj1 H)) |].
    intros t Ht; apply H; exact (rnfo_le _ _ _ Hab Ht).
  - destruct (decide [] c); [exact (IH1 _ _ _ _ Hab H) |].
    exact (IHB _ _ _ _ (rle_unglue _ _ Hab) H).
Qed.

Corollary rglued_req Delta T u a b : req a b -> rglued Delta T u b -> rglued Delta T u a.
Proof. intros [Hab _]; exact (rglued_le T Delta u a b Hab). Qed.

Corollary glued_le Delta T u v w : vle v w -> glued Delta T u w -> glued Delta T u v.
Proof. intros Hvw H sigma; exact (rglued_le _ _ _ _ _ (Hvw sigma) (H sigma)). Qed.

(** * Substitution of dimensions *)

Theorem glued_dsubst tau Delta T u v :
  glued Delta T u v -> glued (dctx tau Delta) (ty_dsubst tau T) (tm_dsubst tau u) (vshift tau v).
Proof.
  intros H sigma; rewrite dctx_comp, ty_dsubst_comp, tm_dsubst_comp.
  exact (H (dcomp sigma tau)).
Qed.

(** * Out of fuel *)

(** Every typed term is glued to the reading out of fuel, which
    constrains nothing. *)
Theorem rglued_bot T : forall Delta u, has_ty [] Delta u T -> rglued Delta T u RBot.
Proof.
  induction T as [| | | | c T1 IH1 e B IHB]; intros Delta u Hu;
    pose proof (has_ty_wf_ty _ _ _ _ Hu) as HW; try solve [inversion HW];
    cbn [rglued]; split; try exact Hu.
  - split; [exact I | intros t Ht; discriminate].
  - destruct (wf_glue_inv_any _ _ _ _ _ _ HW) as (f & g & -> & _).
    destruct (decide [] c) eqn:Hc.
    + apply IH1, (T_conv _ _ _ _ _ Hu), TE_glue_face; [exact HW |].
      exact (decide_sound _ _ Hc).
    + exact (IHB _ _ (T_unglue _ _ _ _ _ _ _ _ HW Hu)).
Qed.

Corollary glued_bot Delta T u : has_ty [] Delta u T -> glued Delta T u vbot.
Proof. intros Hu sigma; apply rglued_bot; exact (has_ty_dsubst sigma _ _ _ _ Hu). Qed.

(** * Examples *)

(** [true] is glued to its value at [bool], through itself. *)
Example glued_true : glued [] TBool ttrue vtrue.
Proof.
  intros sigma; simpl; split; [now repeat constructor | split; [exact I |]].
  intros t Ht; injection Ht as <-; apply nf_true, E_refl; now repeat constructor.
Qed.
