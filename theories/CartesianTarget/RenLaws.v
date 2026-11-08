(** Renaming of C5's readings past binders, of lifts of codes, and of
    the compositions read as normal forms; and the parts of readings
    that compositions and eliminators test, which renaming keeps.

    Source: Written here, following C4's RenLaws.v
    (CartesianUniverses), with the readings of sums and identity types
    and the compositions of DomainCom.v, whose systems are over the
    clauses of a canonical cofibration, and which test their branches
    ([rcom_nat]).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Export ReadingLaws.

(** * Renaming of readings *)

Lemma env_req_venv xi tau rho rho' :
  env_req (renv xi rho) rho' -> env_req (renv xi (venv tau rho)) (venv tau rho').
Proof. intros H k sigma; apply H. Qed.

Lemma env_req_econs xi v v' rho rho' :
  vreq (vren xi v) v' -> env_req (renv xi rho) rho' ->
  env_req (renv xi (econs v rho)) (econs v' rho').
Proof. intros Hv H [| k]; simpl; [exact Hv | apply H]. Qed.

(** Past a binder, the renaming is lifted. *)
Lemma req_ren_up xi a b :
  req (rd_ren xi a) b -> req (rd_ren (up_ren xi) (rd_ren S a)) (rd_ren S b).
Proof.
  intros H; eapply req_trans; [apply rd_ren_comp |].
  eapply req_trans; [apply (rd_ren_ext _ (fun n => S (xi n))); reflexivity |].
  eapply req_trans; [apply req_sym, (rd_ren_comp S xi) |].
  apply req_ren, H.
Qed.

Lemma env_req_up xi rho rho' :
  env_req (renv xi rho) rho' -> env_req (renv (up_ren xi) (renv S rho)) (renv S rho').
Proof. intros H k sigma; apply req_ren_up, H. Qed.

Lemma rd_ren_lift xi a : rd_ren xi (rlift a) = rlift (rd_ren xi a).
Proof. destruct a; reflexivity. Qed.

Lemma req_ren_lift xi a b : req (rd_ren xi a) b -> req (rd_ren xi (rlift a)) (rlift b).
Proof. intros H; rewrite rd_ren_lift; apply req_lift, H. Qed.

Lemma unlift_ren xi e : unlift (tm_ren xi e) = tm_ren xi (unlift e).
Proof. induction e; try reflexivity; exact IHe. Qed.

Lemma nflift_ren xi t : nflift (tm_ren xi t) = tm_ren xi (nflift t).
Proof. revert xi; induction t; intros xi; simpl; rewrite ?IHt1, ?IHt2, ?IHt3, ?IHt; reflexivity. Qed.

Lemma pushlift_ren xi e : pushlift (tm_ren xi e) = tm_ren xi (pushlift e).
Proof. revert xi; induction e; intros xi; try reflexivity; simpl; rewrite IHe, nflift_ren; reflexivity. Qed.

Lemma rnfo_ren xi a : rnfo (rd_ren xi a) = option_map (tm_ren xi) (rnfo a).
Proof. destruct a; reflexivity. Qed.

(** * The head of an equal reading *)

Ltac req_inv H :=
  let E := fresh "E" in
  first
    [ rewrite (req_nf_inv _ _ H)
    | destruct (req_ne_inv _ _ _ _ _ H) as (? & ? & E & _ & _); rewrite E
    | destruct (req_lam_inv _ _ _ _ H) as (? & ? & E & _ & _); rewrite E
    | destruct (req_pair_inv _ _ _ H) as (? & ? & E & _ & _); rewrite E
    | destruct (req_path_inv _ _ H) as (? & E & _); rewrite E
    | destruct (req_glue_inv _ _ H) as (? & E & _); rewrite E
    | destruct (req_hcom_inv _ _ _ _ _ _ H) as (? & ? & E & _ & _); rewrite E
    | destruct (req_code_inv _ _ _ _ H) as (? & ? & E & _ & _); rewrite E
    | destruct (req_inl_inv _ _ H) as (? & E & _); rewrite E
    | destruct (req_inr_inv _ _ H) as (? & E & _); rewrite E
    | destruct (req_idpair_inv _ _ _ H) as (? & E & _); rewrite E
    | rewrite (req_bot_inv _ H) ].

(** Closes a goal whose two sides agree once [b]'s head is known. *)
Ltac req_same H := req_inv H; first [apply req_refl | reflexivity].

(** * Successors and the parts of readings *)

Lemma req_ren_succ xi a b : req (rd_ren xi a) b -> req (rd_ren xi (rsucc a)) (rsucc b).
Proof. intros H; destruct a; simpl in H |- *; req_same H. Qed.

Lemma vreq_ren_pred xi x x' : vreq (vren xi x) x' -> vreq (vren xi (vpred x)) (vpred x').
Proof.
  intros H sigma; specialize (H sigma); unfold vren, vpred in *.
  destruct (x sigma) as [t | | | | | | | | | | |]; simpl in H; try (req_same H).
  rewrite (req_nf_inv _ _ H); destruct t; apply req_refl.
Qed.

Lemma vreq_ren_out xi x x' : vreq (vren xi x) x' -> vreq (vren xi (vout x)) (vout x').
Proof.
  intros H sigma; specialize (H sigma); unfold vren, vout in *.
  destruct (x sigma); simpl in H; try (req_same H).
  - destruct (req_inl_inv _ _ H) as (c & -> & Hc); exact Hc.
  - destruct (req_inr_inv _ _ H) as (c & -> & Hc); exact Hc.
Qed.

Lemma vreq_ren_idpath xi x x' : vreq (vren xi x) x' -> vreq (vren xi (vidpath x)) (vidpath x').
Proof.
  intros H sigma; specialize (H sigma); unfold vren, vidpath in *.
  destruct (x sigma); simpl in H; try (req_same H).
  destruct (req_idpair_inv _ _ _ H) as (b1 & -> & Hc); exact Hc.
Qed.

(** * Systems over clauses *)

Lemma rsys_ext Cs f g : (forall C, In C Cs -> f C = g C) -> rsys Cs f = rsys Cs g.
Proof.
  induction Cs as [| C Cs IH]; intros H; simpl; [reflexivity |].
  rewrite (H C (or_introl eq_refl)), IH; [reflexivity |]; intros C' Hin; apply H; right; exact Hin.
Qed.

Lemma rsys_ren xi Cs f :
  rsys Cs (fun C => option_map (tm_ren xi) (f C)) = option_map (tm_ren xi) (rsys Cs f).
Proof.
  induction Cs as [| C Cs IH]; simpl; [reflexivity |].
  rewrite IH; destruct (clause_ok C); [destruct (f C) |]; destruct (rsys Cs f); reflexivity.
Qed.

Lemma sys_forall_ext Cs f g p :
  (forall C, In C Cs -> f C = g C) -> sys_forall Cs f p = sys_forall Cs g p.
Proof.
  unfold sys_forall; induction Cs as [| C Cs IH]; intros H; simpl; [reflexivity |].
  rewrite (H C (or_introl eq_refl)), IH; [reflexivity |]; intros C' Hin; apply H; right; exact Hin.
Qed.

Lemma sys_forall_ren xi Cs f p q :
  (forall n, q (tm_ren xi n) = p n) ->
  sys_forall Cs (fun C => option_map (tm_ren xi) (f C)) q = sys_forall Cs f p.
Proof.
  intros Hp; unfold sys_forall; induction Cs as [| C Cs IH]; simpl; [reflexivity |].
  rewrite IH; destruct (clause_ok C); [destruct (f C); simpl; rewrite ?Hp |]; reflexivity.
Qed.

Lemma rcom_stuck_ext A r r' a f g b :
  (forall C, In C (nf (cshift (ccanon a))) -> f C = g C) ->
  rcom_stuck A r r' a f b = rcom_stuck A r r' a g b.
Proof. intros H; unfold rcom_stuck; now rewrite (rsys_ext _ _ _ H). Qed.

Lemma rcom_stuck_ren xi A r r' a f b :
  ty_ren xi A = A ->
  rcom_stuck A r r' a (fun C => option_map (tm_ren xi) (f C)) (tm_ren xi b)
  = option_map (tm_ren xi) (rcom_stuck A r r' a f b).
Proof.
  intros HA; unfold rcom_stuck; rewrite rsys_ren.
  destruct (rsys _ f); simpl; [now rewrite HA | reflexivity].
Qed.

(** * Compositions over normal forms *)

Lemma bool_eqb_ren xi c t : bool_eqb (tm_ren xi c) (tm_ren xi t) = bool_eqb c t.
Proof. destruct c; simpl; try reflexivity; destruct t; reflexivity. Qed.

Lemma req_opt_rd xi o o' :
  o' = option_map (tm_ren xi) o -> req (rd_ren xi (opt_rd o)) (opt_rd o').
Proof. intros ->; destruct o; apply req_refl. Qed.

Lemma req_ren_stuck xi r r' a t t' b b' :
  vreq (vren xi t) t' -> req (rd_ren xi b) b' ->
  req (rd_ren xi (rstuck r r' a t b)) (rstuck r r' a t' b').
Proof.
  intros Ht Hb; unfold rstuck; cbv zeta.
  rewrite <- (rnfo_req _ _ Hb), rnfo_ren.
  assert (Hf : forall C, rnfo (t' (face_mgu C)) = option_map (tm_ren xi) (rnfo (t (face_mgu C))))
    by (intros C; rewrite <- (rnfo_req _ _ (Ht _)); apply rnfo_ren).
  destruct (rnfo b) as [bn |]; simpl; [| apply req_refl].
  rewrite (sys_forall_ext _ (fun C => rnfo (t' (face_mgu C))) _ _ (fun C _ => Hf C)).
  rewrite (rcom_stuck_ext _ _ _ _ (fun C => rnfo (t' (face_mgu C))) _ _ (fun C _ => Hf C)).
  rewrite (sys_forall_ren xi _ _ (bool_eqb bn)); [| intros n; apply bool_eqb_ren].
  rewrite bool_eqb_ren.
  destruct (_ && _); simpl; [apply req_refl |].
  apply req_opt_rd, rcom_stuck_ren; reflexivity.
Qed.

Lemma is_zero_ren xi t : is_zero (tm_ren xi t) = is_zero t.
Proof. destruct t; reflexivity. Qed.

Lemma is_succb_ren xi t : is_succb (tm_ren xi t) = is_succb t.
Proof. destruct t; reflexivity. Qed.

Lemma npred_ren xi t : npred (tm_ren xi t) = tm_ren xi (npred t).
Proof. destruct t; reflexivity. Qed.

Lemma ole_antisym {X} (a b : option X) : ole a b -> ole b a -> a = b.
Proof.
  destruct a as [x |], b as [y |]; intros H1 H2.
  - symmetry; exact (H1 x eq_refl).
  - discriminate (H1 x eq_refl).
  - discriminate (H2 y eq_refl).
  - reflexivity.
Qed.

Lemma rcom_nat_ext r r' a f g b :
  (forall C, f C = g C) -> rcom_nat r r' a f b = rcom_nat r r' a g b.
Proof.
  intros H; apply ole_antisym; apply rcom_nat_le; intros C x; rewrite ?H; [exact id |].
  rewrite <- H; exact id.
Qed.

Fixpoint rcom_nat_ren xi r r' a f b {struct b} :
  rcom_nat r r' a (fun C => option_map (tm_ren xi) (f C)) (tm_ren xi b)
  = option_map (tm_ren xi) (rcom_nat r r' a f b).
Proof.
  assert (Hs : rcom_stuck TNat r r' a (fun C => option_map (tm_ren xi) (f C)) (tm_ren xi b)
               = option_map (tm_ren xi) (rcom_stuck TNat r r' a f b))
    by (apply rcom_stuck_ren; reflexivity).
  destruct b; cbn [tm_ren rcom_nat]; try exact Hs.
  - rewrite (sys_forall_ren xi _ _ is_zero is_zero); [| exact (is_zero_ren xi)].
    destruct (sys_forall _ f is_zero); [reflexivity | exact Hs].
  - rewrite (sys_forall_ren xi _ _ is_succb is_succb); [| exact (is_succb_ren xi)].
    destruct (sys_forall _ f is_succb); [| exact Hs].
    rewrite (rcom_nat_ext _ _ _ _ (fun C => option_map (tm_ren xi) (option_map npred (f C))));
      [| intros C; destruct (f C); simpl; [rewrite npred_ren |]; reflexivity].
    rewrite (rcom_nat_ren xi r r' a (fun C => option_map npred (f C)) b).
    destruct (rcom_nat _ _ _ _ b); reflexivity.
Qed.

Lemma req_ren_stuck_nat xi r r' a t t' b b' :
  vreq (vren xi t) t' -> req (rd_ren xi b) b' ->
  req (rd_ren xi (rstuck_nat r r' a t b)) (rstuck_nat r r' a t' b').
Proof.
  intros Ht Hb; unfold rstuck_nat.
  rewrite <- (rnfo_req _ _ Hb), rnfo_ren.
  destruct (rnfo b) as [bn |]; simpl; [| apply req_refl].
  apply req_opt_rd.
  rewrite (rcom_nat_ext _ _ _ _ (fun C => option_map (tm_ren xi) (rnfo (t (face_mgu C)))));
    [apply rcom_nat_ren |].
  intros C; rewrite <- (rnfo_req _ _ (Ht _)); apply rnfo_ren.
Qed.

Lemma req_ren_stuck_empty xi r r' a t t' b b' :
  vreq (vren xi t) t' -> req (rd_ren xi b) b' ->
  req (rd_ren xi (rstuck_empty r r' a t b)) (rstuck_empty r r' a t' b').
Proof.
  intros Ht Hb; unfold rstuck_empty.
  rewrite <- (rnfo_req _ _ Hb), rnfo_ren.
  destruct (rnfo b) as [bn |]; simpl; [| apply req_refl].
  apply req_opt_rd.
  rewrite (rcom_stuck_ext _ _ _ _ _ (fun C => option_map (tm_ren xi) (rnfo (t (face_mgu C)))));
    [apply rcom_stuck_ren; reflexivity |].
  intros C _; rewrite <- (rnfo_req _ _ (Ht _)); apply rnfo_ren.
Qed.

(** * Clauses of a composition at sums and identity types *)

Lemma clauses_forall_ren xi Cs T T' p :
  vreq (vren xi T) T' -> (forall a b, req (rd_ren xi a) b -> p b = p a) ->
  clauses_forall Cs T' p = clauses_forall Cs T p.
Proof.
  intros H Hp; unfold clauses_forall; induction Cs as [| C Cs IH]; simpl; [reflexivity |].
  rewrite IH; destruct (clause_ok C); [| reflexivity].
  rewrite (Hp _ _ (H (dcomp dvar (face_mgu C)))); reflexivity.
Qed.

Lemma is_rinl_ren xi a b : req (rd_ren xi a) b -> is_rinl b = is_rinl a.
Proof. intros H; destruct a; simpl in H; req_inv H; reflexivity. Qed.

Lemma is_rinr_ren xi a b : req (rd_ren xi a) b -> is_rinr b = is_rinr a.
Proof. intros H; destruct a; simpl in H; req_inv H; reflexivity. Qed.

Lemma is_ridpair_ren xi a b : req (rd_ren xi a) b -> is_ridpair b = is_ridpair a.
Proof. intros H; destruct a; simpl in H; req_inv H; reflexivity. Qed.

Lemma vidcof_ren xi r r' Cs T T' cb :
  vreq (vren xi T) T' -> vidcof r r' Cs T' cb = vidcof r r' Cs T cb.
Proof.
  intros H; unfold vidcof; induction Cs as [| C Cs IH]; simpl; [reflexivity |].
  rewrite IH; destruct (clause_ok C); [| reflexivity].
  pose proof (H (dcomp dvar (face_mgu C))) as HC; unfold vren in HC.
  destruct (T (dcomp dvar (face_mgu C))); simpl in HC; req_inv HC; reflexivity.
Qed.

(** * Matching on readbacks *)

(** A match on options is related when its scrutinees agree and its
    branches are related, [RBot] being self-related. *)
Section OptMatch.
  Variables (R : rd -> rd -> Prop) (HR : R RBot RBot).

  Lemma opt_match1 {X} (a a' : option X) f f' :
    a = a' -> (forall x, R (f x) (f' x)) ->
    R (match a with Some x => f x | None => RBot end)
      (match a' with Some x => f' x | None => RBot end).
  Proof. intros -> Hf; destruct a'; first [apply Hf | exact HR]. Qed.

  Lemma opt_match2 {X Y} (a a' : option X) (b b' : option Y) f f' :
    a = a' -> b = b' -> (forall x y, R (f x y) (f' x y)) ->
    R (match a, b with Some x, Some y => f x y | _, _ => RBot end)
      (match a', b' with Some x, Some y => f' x y | _, _ => RBot end).
  Proof. intros -> -> Hf; destruct a', b'; first [apply Hf | exact HR]. Qed.

  Lemma opt_match3 {X Y Z} (a a' : option X) (b b' : option Y) (c c' : option Z) f f' :
    a = a' -> b = b' -> c = c' -> (forall x y z, R (f x y z) (f' x y z)) ->
    R (match a, b, c with Some x, Some y, Some z => f x y z | _, _, _ => RBot end)
      (match a', b', c' with Some x, Some y, Some z => f' x y z | _, _, _ => RBot end).
  Proof. intros -> -> -> Hf; destruct a', b', c'; first [apply Hf | exact HR]. Qed.

  Lemma opt_match4 {X Y Z W} (a a' : option X) (b b' : option Y) (c c' : option Z)
    (d d' : option W) f f' :
    a = a' -> b = b' -> c = c' -> d = d' -> (forall x y z w, R (f x y z w) (f' x y z w)) ->
    R (match a, b, c, d with Some x, Some y, Some z, Some w => f x y z w | _, _, _, _ => RBot end)
      (match a', b', c', d' with Some x, Some y, Some z, Some w => f' x y z w | _, _, _, _ => RBot end).
  Proof. intros -> -> -> -> Hf; destruct a', b', c', d'; first [apply Hf | exact HR]. Qed.

  Lemma opt_match5 {X Y Z W V} (a a' : option X) (b b' : option Y) (c c' : option Z)
    (d d' : option W) (e e' : option V) f f' :
    a = a' -> b = b' -> c = c' -> d = d' -> e = e' ->
    (forall x y z w v, R (f x y z w v) (f' x y z w v)) ->
    R (match a, b, c, d, e with
       | Some x, Some y, Some z, Some w, Some v => f x y z w v | _, _, _, _, _ => RBot end)
      (match a', b', c', d', e' with
       | Some x, Some y, Some z, Some w, Some v => f' x y z w v | _, _, _, _, _ => RBot end).
  Proof. intros -> -> -> -> -> Hf; destruct a', b', c', d', e'; first [apply Hf | exact HR]. Qed.

  (** The same when the options found on the right are the options on the
      left under given maps. *)
  Lemma opt_map_match1 {X X'} (fa : X -> X') (a : option X) a' f f' :
    a' = option_map fa a -> (forall x, R (f x) (f' (fa x))) ->
    R (match a with Some x => f x | None => RBot end)
      (match a' with Some x => f' x | None => RBot end).
  Proof. intros -> Hf; destruct a; simpl; first [apply Hf | exact HR]. Qed.

  Lemma opt_map_match2 {X Y X' Y'} (fa : X -> X') (fb : Y -> Y') (a : option X) (b : option Y)
    a' b' f f' :
    a' = option_map fa a -> b' = option_map fb b ->
    (forall x y, R (f x y) (f' (fa x) (fb y))) ->
    R (match a, b with Some x, Some y => f x y | _, _ => RBot end)
      (match a', b' with Some x, Some y => f' x y | _, _ => RBot end).
  Proof. intros -> -> Hf; destruct a, b; simpl; first [apply Hf | exact HR]. Qed.

  Lemma opt_map_match3 {X Y Z X' Y' Z'} (fa : X -> X') (fb : Y -> Y') (fc : Z -> Z')
    (a : option X) (b : option Y) (c : option Z) a' b' c' f f' :
    a' = option_map fa a -> b' = option_map fb b -> c' = option_map fc c ->
    (forall x y z, R (f x y z) (f' (fa x) (fb y) (fc z))) ->
    R (match a, b, c with Some x, Some y, Some z => f x y z | _, _, _ => RBot end)
      (match a', b', c' with Some x, Some y, Some z => f' x y z | _, _, _ => RBot end).
  Proof. intros -> -> -> Hf; destruct a, b, c; simpl; first [apply Hf | exact HR]. Qed.

  Lemma opt_map_match4 {X Y Z W X' Y' Z' W'} (fa : X -> X') (fb : Y -> Y') (fc : Z -> Z')
    (fd : W -> W') (a : option X) (b : option Y) (c : option Z) (d : option W) a' b' c' d' f f' :
    a' = option_map fa a -> b' = option_map fb b -> c' = option_map fc c -> d' = option_map fd d ->
    (forall x y z w, R (f x y z w) (f' (fa x) (fb y) (fc z) (fd w))) ->
    R (match a, b, c, d with Some x, Some y, Some z, Some w => f x y z w | _, _, _, _ => RBot end)
      (match a', b', c', d' with Some x, Some y, Some z, Some w => f' x y z w | _, _, _, _ => RBot end).
  Proof. intros -> -> -> -> Hf; destruct a, b, c, d; simpl; first [apply Hf | exact HR]. Qed.

  Lemma opt_map_match5 {X Y Z W V X' Y' Z' W' V'} (fa : X -> X') (fb : Y -> Y') (fc : Z -> Z')
    (fd : W -> W') (fe : V -> V') (a : option X) (b : option Y) (c : option Z) (d : option W)
    (e : option V) a' b' c' d' e' f f' :
    a' = option_map fa a -> b' = option_map fb b -> c' = option_map fc c -> d' = option_map fd d ->
    e' = option_map fe e ->
    (forall x y z w v, R (f x y z w v) (f' (fa x) (fb y) (fc z) (fd w) (fe v))) ->
    R (match a, b, c, d, e with
       | Some x, Some y, Some z, Some w, Some v => f x y z w v | _, _, _, _, _ => RBot end)
      (match a', b', c', d', e' with
       | Some x, Some y, Some z, Some w, Some v => f' x y z w v | _, _, _, _, _ => RBot end).
  Proof. intros -> -> -> -> -> Hf; destruct a, b, c, d, e; simpl; first [apply Hf | exact HR]. Qed.
End OptMatch.

(** The relation of a reading renamed to another, as these matches take it. *)
Notation req_under xi := (fun a b => req (rd_ren xi a) b).

(** A system of readback renames the system of branches found. *)
Lemma rsys_ren_ext xi Cs f f' :
  (forall C, In C Cs -> f' C = option_map (tm_ren xi) (f C)) ->
  rsys Cs f' = option_map (tm_ren xi) (rsys Cs f).
Proof. intros H; rewrite <- rsys_ren; apply rsys_ext; exact H. Qed.

Lemma rbsys_ren_ext xi (rb rb' : list eqn -> option tm) es :
  (forall e, option_map (tm_ren xi) (rb e) = rb' e) ->
  option_map (tm_ren xi) (rbsys rb es) = rbsys rb' es.
Proof.
  intros H; induction es as [| e es IH]; simpl; [reflexivity |].
  rewrite <- H, <- IH; destruct (rb e), (rbsys rb es); reflexivity.
Qed.

Lemma rbsys_ty_ren_ext xi (rb rb' : list eqn -> option ty) es :
  (forall e, option_map (ty_ren xi) (rb e) = rb' e) ->
  option_map (ty_ren xi) (rbsys_ty rb es) = rbsys_ty rb' es.
Proof.
  intros H; induction es as [| e es IH]; simpl; [reflexivity |].
  rewrite <- H, <- IH; destruct (rb e), (rbsys_ty rb es); reflexivity.
Qed.
