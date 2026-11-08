(** The action of the three substitutions of C5 on the forms of its
    identity types ([KanEquations.v]): reflexivity, transport, the
    contractibility of singletons, the right side of J's equation on a
    pair, and the right side of the equation of [com] in an identity
    type.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.16 (pp. 454–455), whose forms these are, as
    [ComLaws.v] states those of the other Kan equations.

    System: CartesianTarget. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianTarget Require Export ComLaws.

Lemma tm_dsubst_trefl sigma a :
  tm_dsubst sigma (trefl a) = trefl (tm_dsubst sigma a).
Proof. unfold trefl; simpl; now rewrite tm_dsubst_up_shift. Qed.

Lemma tm_ren_trefl xi a : tm_ren xi (trefl a) = trefl (tm_ren xi a).
Proof. unfold trefl; simpl; now rewrite tm_ren_dshift. Qed.

Lemma tm_subst_trefl tau a : tm_subst tau (trefl a) = trefl (tm_subst tau a).
Proof. unfold trefl; simpl; now rewrite tm_subst_dshift. Qed.

Lemma tm_dsubst_transport sigma C a p b :
  tm_dsubst sigma (transport C a p b)
  = transport (ty_dsubst sigma C) (csubst sigma a) (tm_dsubst sigma p)
      (tm_dsubst sigma b).
Proof.
  unfold transport; cbn [tm_dsubst].
  rewrite ty_dsubst_subst1, ty_dsubst_up_shift; simpl.
  now rewrite !tm_dsubst_up_shift.
Qed.

Lemma tm_ren_transport xi C a p b :
  tm_ren xi (transport C a p b)
  = transport (ty_ren (up_ren xi) C) a (tm_ren xi p) (tm_ren xi b).
Proof.
  unfold transport; cbn [tm_ren].
  rewrite ty_ren_subst1, ty_ren_dshift; simpl.
  now rewrite !tm_ren_dshift.
Qed.

Lemma tm_subst_transport tau C a p b :
  tm_subst tau (transport C a p b)
  = transport (ty_subst (up tau) C) a (tm_subst tau p) (tm_subst tau b).
Proof.
  unfold transport; cbn [tm_subst].
  rewrite ty_subst_subst1; simpl; rewrite !tm_subst_dshift.
  now rewrite (ty_subst_ext _ _ _ (up_dlift tau)), ty_subst_dshift.
Qed.

Lemma tm_dsubst_scontr_line sigma A a p :
  tm_dsubst (dup (dup sigma)) (scontr_line A a p)
  = scontr_line (ty_dsubst sigma A) (csubst sigma a) (tm_dsubst sigma p).
Proof.
  unfold scontr_line, sgen_line, sgen_tube, sgen_inner, dshift_dim; cbn [tm_dsubst].
  rewrite !ty_dsubst_up_shift, !tm_dsubst_up_shift, !csubst_up_shift; simpl.
  now rewrite !tm_dsubst_up_shift, !csubst_up_shift.
Qed.

Lemma tm_ren_scontr_line xi A a p :
  tm_ren xi (scontr_line A a p)
  = scontr_line (ty_ren xi A) a (tm_ren xi p).
Proof.
  unfold scontr_line, sgen_line, sgen_tube, sgen_inner, dshift_dim; cbn [tm_ren].
  rewrite !ty_ren_dshift, !tm_ren_dshift; cbn [tm_ren]; now rewrite !tm_ren_dshift.
Qed.

Lemma tm_subst_scontr_line tau A a p :
  tm_subst (dlift (dlift tau)) (scontr_line A a p)
  = scontr_line (ty_subst tau A) a (tm_subst tau p).
Proof.
  unfold scontr_line, sgen_line, sgen_tube, sgen_inner, dshift_dim; cbn [tm_subst].
  rewrite !ty_subst_dshift, !tm_subst_dshift; cbn [tm_subst]; now rewrite !tm_subst_dshift.
Qed.

Lemma tm_dsubst_scontr_path sigma A a p :
  tm_dsubst sigma (scontr_path A a p)
  = scontr_path (ty_dsubst sigma A) (csubst sigma a) (tm_dsubst sigma p).
Proof.
  unfold scontr_path; cbn [tm_dsubst csubst].
  now rewrite tm_dsubst_dsubst1, csubst_up_shift, !tm_dsubst_scontr_line.
Qed.

Lemma tm_ren_scontr_path xi A a p :
  tm_ren xi (scontr_path A a p)
  = scontr_path (ty_ren xi A) a (tm_ren xi p).
Proof.
  unfold scontr_path; cbn [tm_ren].
  now rewrite tm_ren_dsubst1, !tm_ren_scontr_line.
Qed.

Lemma tm_subst_scontr_path tau A a p :
  tm_subst tau (scontr_path A a p)
  = scontr_path (ty_subst tau A) a (tm_subst tau p).
Proof.
  unfold scontr_path; cbn [tm_subst].
  now rewrite tm_subst_dsubst1, !tm_subst_scontr_line.
Qed.

Lemma tm_dsubst_idJ_pair sigma A C c a p :
  tm_dsubst sigma (idJ_pair A C c a p)
  = idJ_pair (ty_dsubst sigma A) (ty_dsubst sigma C) (tm_dsubst sigma c)
      (csubst sigma a) (tm_dsubst sigma p).
Proof. unfold idJ_pair; now rewrite tm_dsubst_transport, tm_dsubst_scontr_path. Qed.

Lemma tm_ren_idJ_pair xi A C c a p :
  tm_ren xi (idJ_pair A C c a p)
  = idJ_pair (ty_ren xi A) (ty_ren (up_ren xi) C) (tm_ren xi c) a (tm_ren xi p).
Proof. unfold idJ_pair; now rewrite tm_ren_transport, tm_ren_scontr_path. Qed.

Lemma tm_subst_idJ_pair tau A C c a p :
  tm_subst tau (idJ_pair A C c a p)
  = idJ_pair (ty_subst tau A) (ty_subst (up tau) C) (tm_subst tau c) a
      (tm_subst tau p).
Proof. unfold idJ_pair; now rewrite tm_subst_transport, tm_subst_scontr_path. Qed.

Lemma tm_dsubst_com_id sigma A a0 a1 r r' a ct t cb b :
  tm_dsubst sigma (com_id A a0 a1 r r' a ct t cb b)
  = com_id (ty_dsubst (dup sigma) A) (tm_dsubst (dup sigma) a0)
      (tm_dsubst (dup sigma) a1) (dsubst sigma r) (dsubst sigma r')
      (csubst sigma a) (csubst (dup sigma) ct) (tm_dsubst (dup sigma) t)
      (csubst sigma cb) (tm_dsubst sigma b).
Proof.
  unfold com_id; cbn [tm_dsubst ty_dsubst csubst].
  now rewrite csubst_csubst1, ty_dsubst_up_shift.
Qed.

Lemma tm_ren_com_id xi A a0 a1 r r' a ct t cb b :
  tm_ren xi (com_id A a0 a1 r r' a ct t cb b)
  = com_id (ty_ren xi A) (tm_ren xi a0) (tm_ren xi a1) r r' a ct
      (tm_ren xi t) cb (tm_ren xi b).
Proof. unfold com_id; cbn [tm_ren ty_ren]; now rewrite ty_ren_dshift. Qed.

Lemma tm_subst_com_id tau A a0 a1 r r' a ct t cb b :
  tm_subst tau (com_id A a0 a1 r r' a ct t cb b)
  = com_id (ty_subst (dlift tau) A) (tm_subst (dlift tau) a0)
      (tm_subst (dlift tau) a1) r r' a ct (tm_subst (dlift tau) t) cb
      (tm_subst tau b).
Proof.
  unfold com_id; cbn [tm_subst ty_subst].
  now rewrite ty_subst_dshift.
Qed.
