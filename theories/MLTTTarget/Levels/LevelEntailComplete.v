(** The completeness of LevelEntail.v's [entails_k], for D5-Lvl (part
    (l5b2) of docs/plans/d5-levels.md): when every constraint has a
    single atom on each right side ([single_right]), [entails_k C k e1
    e2] holds whenever every assignment meeting [C] puts [e1 + k] below
    [e2] ([entails_k_complete]), so that it decides the entailment
    ([entails_k_iff]). When it fails, the constraints have no cycle of
    negative weight, and an atom [a] of [e1] is below no atom of [e2]
    along a path; the assignment [passign] puts [a]'s node as high as
    its paths allow, meets every edge, and refutes the entailment.

    Source: Written here, the textbook potential of shortest-path
    weights: with no cycle of negative weight, the weights from a node
    meet every edge (LevelPathsCycles.v's [dist_triangle]), and so do
    those from the node 0 ([None]) that the constraints' edges reach;
    the larger of the two, shifted to put [None] at 0, is the
    assignment.

    System: MLTTTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia ZArith Bool.
From Loquat.MLTTTarget.Levels Require Import LevelExpr LevelAtoms LevelPaths LevelPathsCycles
  LevelEntail.

Open Scope Z_scope.

(** * The assignment *)

(** [p] is the node 0, or an edge says it is at least 0. *)
Definition reached (E : list edge) (p : node) : Prop := p = None \/ In (None, p, 0) E.

Section Potential.

Variables (E : list edge) (u : node) (M : Z).

(** The larger of [M] less the weight from [u] and the weight to the
    node 0, where they are defined. *)
Definition pot (v : node) : Z :=
  let y := match dist E (fuel E) None v with Some z => - z | None => 0 end in
  match dist E (fuel E) u v with Some z => Z.max (M - z) y | None => y end.

Hypothesis Hc : incons E = false.
Hypothesis Hr : forall p q w, In (p, q, w) E -> reached E p /\ reached E q.

Lemma reached_dist p : reached E p -> exists z, dist E (fuel E) None p = Some z.
Proof.
  intros [-> | Hp]; [exists 0; exact (dist_self E None Hc) |].
  destruct (dist_triangle E None None p 0 0 Hc (dist_self E None Hc) Hp) as (y & Hy & _);
    exists y; exact Hy.
Qed.

Lemma pot_edge p q w : In (p, q, w) E -> pot p <= pot q + w.
Proof.
  intros Hin; destruct (Hr _ _ _ Hin) as [Hp _].
  destruct (reached_dist p Hp) as (yp & Hyp).
  destruct (dist_triangle E None p q w yp Hc Hyp Hin) as (yq & Hyq & Hyle).
  unfold pot; rewrite Hyp, Hyq.
  destruct (dist E (fuel E) u p) as [zp |] eqn:Hzp.
  - destruct (dist_triangle E u p q w zp Hc Hzp Hin) as (zq & Hzq & Hzle); rewrite Hzq; lia.
  - destruct (dist E (fuel E) u q); lia.
Qed.

Lemma pot_src : M <= pot u.
Proof. unfold pot; rewrite (dist_self E u Hc); destruct (dist E (fuel E) None u); lia. Qed.

(** [pot] shifted to put the node 0 at 0. *)
Definition passign : nat -> nat := fun x => Z.to_nat (pot (Some x) - pot None).

Lemma nval_passign p : reached E p -> Z.of_nat (nval passign p) = pot p - pot None.
Proof.
  intros [-> | Hp]; cbn; [lia |].
  pose proof (pot_edge _ _ _ Hp); destruct p as [x |]; cbn; [unfold passign; lia | lia].
Qed.

Theorem passign_valid ed : In ed E -> evalid passign ed.
Proof.
  destruct ed as [[p q] w]; intros Hin; destruct (Hr _ _ _ Hin) as [Hp Hq].
  unfold evalid; rewrite (nval_passign p Hp), (nval_passign q Hq);
    pose proof (pot_edge _ _ _ Hin); lia.
Qed.

End Potential.

(** Every node of [gedges]'s edges is reached. *)
Lemma gedges_reached C us p q w : In (p, q, w) (gedges C us) ->
  reached (gedges C us) p /\ reached (gedges C us) q.
Proof.
  unfold gedges, reached; set (E0 := flat_map cedges C); intros Hin.
  assert (Hn : forall v, In v (us ++ enodes E0) ->
    In (None, v, 0) (E0 ++ map (fun u => (None, u, 0)) (us ++ enodes E0))).
  { intros v Hv; apply in_or_app; right; apply in_map_iff; exists v; split; [reflexivity | exact Hv]. }
  apply in_app_or in Hin as [Hin | Hin].
  - split; right; apply Hn; apply in_or_app; right; apply in_flat_map; exists (p, q, w);
      (split; [exact Hin | cbn; tauto]).
  - apply in_map_iff in Hin as (v & Hv & Hv'); injection Hv as H1 H2 H3; subst p q w.
    split; [left; reflexivity | right; apply Hn; exact Hv'].
Qed.

(** * Constraints with single atoms on the right *)

Definition single (e : lvl) : Prop := length (lnf e) = 1%nat.

Definition single_right (c : cstr) : Prop :=
  match c with
  | CLt _ e | CLe _ e => single e
  | CEq e1 e2 => single e1 /\ single e2
  end.

Example single_right_le : single_right (CLe (LMax (LVar 0) (LNum 1)) (LSucc (LVar 1))).
Proof. reflexivity. Qed.

(** Such a constraint holds when its edges do. *)
Lemma le_edges_sat s k e1 e2 : single e2 -> (forall ed, In ed (le_edges k e1 e2) -> evalid s ed) ->
  (leval s e1 + k <= leval s e2)%nat.
Proof.
  unfold single, le_edges; intros H1 Hv.
  destruct (lnf_attained s e2) as (b' & Hb' & Eb).
  destruct (lnf e2) as [| b [| b2 l]]; cbn in H1; try discriminate.
  destruct Hb' as [<- | []].
  destruct (lnf_attained s e1) as (a & Ha & Ea).
  specialize (Hv (aedge k a b) (in_map (fun a0 => aedge k a0 b) _ _ Ha));
    unfold evalid, aedge, aval in *; destruct a, b; cbn in *; lia.
Qed.

Lemma cedges_sat s c : single_right c -> (forall ed, In ed (cedges c) -> evalid s ed) -> csat1 s c.
Proof.
  destruct c as [e1 e2 | e1 e2 | e1 e2]; cbn; intros Hs Hv.
  - pose proof (le_edges_sat s 1 e1 e2 Hs Hv); lia.
  - pose proof (le_edges_sat s 0 e1 e2 Hs Hv); lia.
  - destruct Hs as [H1 H2].
    pose proof (le_edges_sat s 0 e1 e2 H2 (fun ed h => Hv ed (in_or_app _ _ _ (or_introl h)))).
    pose proof (le_edges_sat s 0 e2 e1 H1 (fun ed h => Hv ed (in_or_app _ _ _ (or_intror h)))); lia.
Qed.

(** * Completeness *)

Lemma forallb_false_ex {A} (f : A -> bool) l : forallb f l = false -> exists x, In x l /\ f x = false.
Proof.
  induction l as [| x l IH]; cbn; [discriminate |].
  destruct (f x) eqn:Hx; cbn; intros H;
    [destruct (IH H) as (y & Hy & Hfy); exists y; split; [right; exact Hy | exact Hfy] |].
  exists x; split; [left; reflexivity | exact Hx].
Qed.

Lemma existsb_false_all {A} (f : A -> bool) l : existsb f l = false -> forall x, In x l -> f x = false.
Proof.
  intros H x Hx; destruct (f x) eqn:Hfx; [| reflexivity].
  rewrite <- H; symmetry; apply existsb_exists; exists x; split; assumption.
Qed.

Lemma fold_max_ge {A} (f : A -> Z) l x : In x l -> f x <= fold_right (fun y acc => Z.max acc (f y)) 0 l.
Proof. induction l as [| y l IH]; cbn; [intros [] | intros [-> | H]; [lia | specialize (IH H); lia]]. Qed.

Theorem entails_k_complete C k e1 e2 : (forall c, In c C -> single_right c) ->
  (forall s, csat s C -> (leval s e1 + k <= leval s e2)%nat) -> entails_k C k e1 e2 = true.
Proof.
  intros Hsr Hall; destruct (entails_k C k e1 e2) eqn:He; [reflexivity | exfalso].
  unfold entails_k in He; set (us := map fst (lnf e1 ++ lnf e2)) in He; set (E := gedges C us) in He.
  apply orb_false_iff in He as [Hc Hf].
  apply forallb_false_ex in Hf as (a & Ha & Hab).
  pose proof (existsb_false_all _ _ Hab) as Hb; clear Hab.
  set (Y := fun v => match dist E (fuel E) None v with Some z => - z | None => 0 end).
  set (M := 1 + fold_right (fun b acc => Z.max acc (Y (fst b) + Z.of_nat (snd b))) 0 (lnf e2)).
  pose proof (gedges_reached C us) as Hr; fold E in Hr.
  set (s := passign E (fst a) M).
  assert (Hus : forall v, In v us -> reached E v).
  { intros v Hv; right; unfold E, gedges; apply in_or_app; right; apply in_map_iff; exists v;
      split; [reflexivity | apply in_or_app; left; exact Hv]. }
  assert (Hs : csat s C).
  { intros c Hc'; apply cedges_sat; [exact (Hsr c Hc') |].
    intros ed Hed; apply (passign_valid E (fst a) M Hc Hr).
    unfold E, gedges; apply in_or_app; left; apply in_flat_map; exists c; split; assumption. }
  specialize (Hall s Hs).
  destruct (lnf_attained s e2) as (b & Hb2 & Eb).
  pose proof (lnf_le s e1 a Ha) as Ea.
  specialize (Hb b Hb2).
  assert (Hfa : reached E (fst a))
    by (apply Hus; unfold us; apply in_map; apply in_or_app; left; exact Ha).
  assert (Hfb : reached E (fst b))
    by (apply Hus; unfold us; apply in_map; apply in_or_app; right; exact Hb2).
  assert (HM : Y (fst b) + Z.of_nat (snd b) < M).
  { pose proof (fold_max_ge (fun b => Y (fst b) + Z.of_nat (snd b)) _ _ Hb2);
      unfold M; cbn beta in *; lia. }
  pose proof (nval_passign E (fst a) M Hc Hr _ Hfa) as Na.
  pose proof (nval_passign E (fst a) M Hc Hr _ Hfb) as Nb.
  pose proof (pot_src E (fst a) M Hc) as Pa.
  fold s in Na, Nb; unfold aval in *.
  set (P0 := pot E (fst a) M None) in *; set (Pa' := pot E (fst a) M (fst a)) in *.
  unfold aentails in Hb; unfold pot in Nb; unfold Y in HM.
  destruct (dist E (fuel E) (fst a) (fst b)) as [z |] eqn:Hz.
  - apply Z.leb_gt in Hb; lia.
  - lia.
Qed.

Corollary entails_k_iff C k e1 e2 : (forall c, In c C -> single_right c) ->
  entails_k C k e1 e2 = true <-> (forall s, csat s C -> (leval s e1 + k <= leval s e2)%nat).
Proof.
  intros H; split; [exact (entails_k_sound C k e1 e2) | exact (entails_k_complete C k e1 e2 H)].
Qed.
