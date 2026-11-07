(** The case of [λ] in C4's checker, under no cofibration hypotheses or
    absurd ones. Under none, a [λ] is checked against a closure by
    reading the closure back: when its normal type is a Π type, the
    types related to it are Π types (HeadInversion.v), and a search over
    fuels finds one at which the closure unfolds to a Π closure, whose
    domain extends the context and whose family, at the variable
    reflected at the domain, the body is checked against
    (CheckerParts.v); when it is not, no type related to it is a Π type,
    and the [λ] has none of them (TermInversion.v). Under absurd
    hypotheses every type is equal to every other, and the body is
    checked at the booleans over the booleans. Part (e3d3b3a) of C4's
    Dec (docs/plans/c4-dec.md).

    Source: Written here, following C3's CheckerIntro.v
    (CartesianCircle), its [check_lam], whose Π head is read off the
    syntax by [whd], here off a closure's reading and unfolding.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import NfOfNbe Soundness GluingParts
  Presupposition Injectivity HeadInversion TermInversion CheckerCtx CheckerHead CheckerParts CheckerConv
  CheckerCtxCof CheckerConvFaces CheckerCases CheckerSyn CheckerBool.
Import ListNotations.

(** * Closures under no hypotheses *)

(** Under no hypotheses, a closure is related to a type face by face
    exactly when it is related to it. *)
Lemma crel_ty_cof_nil Gamma T C : crel_ty Gamma T C -> crel_ty_cof [] Gamma T C.
Proof.
  destruct C as [[A rho] delta]; intros HC; constructor; [| constructor].
  unfold crel_face; cbn [solve]; rewrite dctx_id, ty_dsubst_id.
  exact (crel_ty_eenv _ _ _ _ _ _ _ (cereg_shift _ _ (proj1 HC)) (ceenv_sym _ _ (ceenv_shift_dvar _ (proj1 HC)))
    (seq_sym _ _ (dcomp_id_l _)) HC).
Qed.

Lemma crel_ty_of_cof_nil Gamma T C : crel_ty_cof [] Gamma T C -> crel_ty Gamma T C.
Proof.
  destruct C as [[A rho] delta]; intros HC; apply Forall_inv in HC.
  unfold crel_face in HC; cbn [solve] in HC; rewrite dctx_id, ty_dsubst_id in HC.
  assert (G : cereg rho) by exact (proj1 HC).
  exact (crel_ty_eenv _ _ _ _ _ _ _ G (ceenv_shift_dvar _ G) (dcomp_id_l _) HC).
Qed.

(** * The head of a closure's reading *)

(** Every reading of a closure related to a type is the type's normal
    type. *)
Lemma crel_nbety Gamma T C N : crel_ty Gamma T C -> (exists m, clo_read m C = Some N) -> nbety Gamma T N.
Proof.
  destruct C as [[A rho] delta]; intros HC HN; destruct (crel_read _ _ _ _ _ HC) as (N' & HN' & R).
  rewrite (crbty_unique _ _ _ _ _ (proj1 HC) HN HN'); exact R.
Qed.

(** A type whose normal type is not a Π type is equal to no Π type. *)
Lemma nbety_not_pi Gamma T N : nbety Gamma T N -> (forall NA NB, N <> TPi NA NB) ->
  forall A B, ~ ty_eq [] Gamma (TPi A B) T.
Proof.
  intros R HN A B E; destruct (wf_pi_inv _ _ _ _ (proj1 (ty_eq_wf_ty _ _ _ _ E))) as [HA HB].
  destruct (nfty_of_normty _ _ HA) as (NA & RA & _), (nfty_of_normty _ _ HB) as (NB & RB & _).
  exact (HN _ _ (eq_sym (nbety_unique _ _ _ _ _ E (nbety_pi _ _ _ _ _ RA RB) R))).
Qed.

(** The parts of a Π closure. *)
Definition pi_of (C : clo) : option (ty * ty * cenv * stage) :=
  match C with (TPi A B, rho, delta) => Some (A, B, rho, delta) | _ => None end.

Lemma pi_of_some C A B rho delta : pi_of C = Some (A, B, rho, delta) -> C = (TPi A B, rho, delta).
Proof. destruct C as [[[] r] d]; cbn; try discriminate; intros E; injection E as -> -> -> ->; reflexivity. Qed.

(** A closure related to a type equal to a Π type, unfolded at a fuel to
    a Π closure: the context extended by its domain, and its family at
    the variable reflected there, are related to the Π type's parts. *)
Theorem lam_parts D A rho delta Gamma T m A' B' rho' delta' :
  ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T -> (exists X Y, ty_eq [] Gamma T (TPi X Y)) ->
  cwhd m A rho delta = (TPi A' B', rho', delta') ->
  exists X Y, ty_eq [] Gamma T (TPi X Y) /\ ctx_of [] ((A', rho', delta') :: D) (X :: Gamma) /\
    ty_of [] (X :: Gamma) (B', ccons (cvar0 A' rho' delta') (cenv_ren S rho'), delta') Y.
Proof.
  intros (HG & HD) (WT & HT) (X & Y & E) Ew; exists X, Y; split; [exact E |].
  destruct (crel_pi_at _ _ _ _ _ _ _ _ _ _ _ _ (crel_ty_of_cof_nil _ _ _ HT) (TE_sym _ _ _ _ E) Ew) as [HX HY].
  destruct (wf_pi_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E))) as [WX WY].
  split; [split; [exact (C_cons _ _ _ HG WX) |] | split; [exact WY | exact (crel_ty_cof_nil _ _ _ HY)]].
  exact (crel_ctx_cof_cons _ _ _ _ (A', rho', delta') HD (proj1 HX) (crel_ty_cof_nil _ _ _ HX)).
Qed.

(** * [λ] *)

(** Under no hypotheses, by the closure's reading and its Π head. *)
Definition check_lam_nil t : checks [] t -> checks [] (lam t).
Proof.
  intros ct D [[A rho] delta] Ex.
  assert (Hr : exists m N, clo_read m (A, rho, delta) = Some N)
    by (destruct Ex as (Gamma & T & _ & _ & HT); exact (proj2 (crel_ty_reads _ _ _ (crel_ty_of_cof_nil _ _ _ HT)))).
  destruct (fuel_search _ Hr) as [N HN].
  assert (Nt : (forall NA NB, N <> TPi NA NB) -> forall Gamma T, ctx_of [] D Gamma ->
    ty_of [] Gamma (A, rho, delta) T -> ~ has_ty [] Gamma (lam t) T).
  { intros HNp Gamma T _ (_ & HT) (X0 & (A0 & B0 & -> & _) & E)%has_ty_inv.
    exact (nbety_not_pi _ _ _ (crel_nbety _ _ _ _ (crel_ty_of_cof_nil _ _ _ HT) HN) HNp _ _ E). }
  destruct N as [| NA NB | | | | | |]; try (right; apply Nt; intros ? ? ?; discriminate).
  assert (Hpi : forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T ->
    exists X Y, ty_eq [] Gamma T (TPi X Y)).
  { intros Gamma T _ (WT & HT).
    destruct (nbety_pi_inv _ _ _ _ WT (crel_nbety _ _ _ _ (crel_ty_of_cof_nil _ _ _ HT) HN)) as (X & Y & E & _).
    exists X, Y; exact E. }
  assert (Exh : exists m v, pi_of (cwhd m A rho delta) = Some v).
  { destruct Ex as (Gamma & T & HG & HT); destruct (Hpi _ _ HG HT) as (X & Y & E).
    destruct (crel_pi _ _ _ _ _ _ _ (crel_ty_of_cof_nil _ _ _ (proj2 HT)) (TE_sym _ _ _ _ E))
      as (m & A' & B' & rho' & delta' & Ew & _).
    exists m, (A', B', rho', delta'); rewrite Ew; reflexivity. }
  destruct (fuel_search _ Exh) as [[[[A' B'] rho'] delta'] Hh].
  assert (Ew : exists m, cwhd m A rho delta = (TPi A' B', rho', delta'))
    by (destruct Hh as (m & Hm); exists m; exact (pi_of_some _ _ _ _ _ Hm)).
  assert (Ex' : exists Gamma' T', ctx_of [] ((A', rho', delta') :: D) Gamma' /\
    ty_of [] Gamma' (B', ccons (cvar0 A' rho' delta') (cenv_ren S rho'), delta') T').
  { destruct Ex as (Gamma & T & HG & HT), Ew as (m & Ew).
    destruct (lam_parts _ _ _ _ _ _ _ _ _ _ _ HG HT (Hpi _ _ HG HT) Ew) as (X & Y & _ & H1 & H2).
    exists (X :: Gamma), Y; exact (conj H1 H2). }
  destruct (ct _ _ Ex') as [Ht | Nb]; [left | right]; intros Gamma T HG HT; destruct Ew as (m & Ew);
    destruct (lam_parts _ _ _ _ _ _ _ _ _ _ _ HG HT (Hpi _ _ HG HT) Ew) as (X & Y & E & H1 & H2).
  - destruct (wf_pi_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E))) as [WX WY].
    exact (T_conv _ _ _ _ _ (T_lam _ _ _ _ _ WX WY (Ht _ _ H1 H2)) (TE_sym _ _ _ _ E)).
  - intros Hl; exact (Nb _ _ H1 H2 (lam_inv_cof _ _ _ _ _ (T_conv _ _ _ _ _ Hl E))).
Defined. (* computes: a decider, run by reduction *)

(** Under absurd hypotheses, at the booleans over the booleans. *)
Definition check_lam_absurd phi t : entails phi cbot -> checks phi t -> checks phi (lam t).
Proof.
  intros Hb ct D C Ex.
  pose (WB := fun Gamma (HG : ctx_of phi D Gamma) => W_bool _ _ (proj1 HG)).
  pose (D' := syn_clo D TBool :: D).
  assert (Ex' : exists Gamma' T', ctx_of phi D' Gamma' /\ ty_of phi Gamma' (syn_clo D' TBool) T').
  { destruct Ex as (Gamma & _ & HG & _); pose proof (ctx_of_cons _ _ _ _ HG (WB _ HG)) as HG'.
    exists (TBool :: Gamma), TBool; split; [exact HG' | exact (ty_of_syn _ _ _ _ HG' (W_bool _ _ (proj1 HG')))]. }
  destruct (ct _ _ Ex') as [Ht | Nb]; [left | right]; intros Gamma T HG (WT & _);
    pose proof (ctx_of_cons _ _ _ _ HG (WB _ HG)) as HG'; pose proof (W_bool _ _ (proj1 HG')) as WB'.
  - pose proof (T_lam _ _ _ _ _ (WB _ HG) WB' (Ht _ _ HG' (ty_of_syn _ _ _ _ HG' WB'))) as Hl.
    exact (T_conv _ _ _ _ _ Hl (TE_absurd _ _ _ _ Hb (has_ty_wf_ty _ _ _ _ Hl) WT)).
  - intros (X & (A0 & B0 & -> & WA0 & _ & Ht0) & _)%has_ty_inv; apply (Nb _ _ HG' (ty_of_syn _ _ _ _ HG' WB')).
    pose proof (has_ty_binder _ _ _ _ (proj1 HG) (WB _ HG) (TE_absurd _ _ _ _ Hb (WB _ HG) WA0) _ _ Ht0) as Ht1.
    exact (T_conv _ _ _ _ _ Ht1 (TE_absurd _ _ _ _ Hb (has_ty_wf_ty _ _ _ _ Ht1) WB')).
Defined. (* computes: a decider, run by reduction *)

(** A [λ] checked under no hypotheses or absurd ones. *)
Definition check_lam phi t : phi = [] \/ entails phi cbot -> checks phi t -> checks phi (lam t).
Proof.
  intros Hf ct; destruct (entails_dec phi cbot) as [Hb | Nb]; [exact (check_lam_absurd _ _ Hb ct) |].
  destruct phi as [| c phi']; [exact (check_lam_nil _ ct) |].
  exfalso; destruct Hf as [E | Hb]; [discriminate | exact (Nb Hb)].
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** The booleans read back to themselves, so they are equal to no Π
    type. *)
Example bool_not_pi A B : ~ ty_eq [] [] (TPi A B) TBool.
Proof. apply (nbety_not_pi _ _ TBool); [exists 1; reflexivity | intros ? ? ?; discriminate]. Qed.
