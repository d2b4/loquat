(** The semantic domain of normalization by evaluation for the simply
    typed λ-calculus with booleans: a Kripke model in which functions
    take a renaming before their argument, evaluation of typing
    derivations into it, and reflection and reification between it and
    normal forms.

    Source: Written here, following Berger and Schwichtenberg (An
    Inverse of the Evaluation Functional for Typed λ-calculus, LICS
    1991, authors' version, §1, p. 2, their [mse] and [p→e]) for
    reflection and reification, and Altenkirch, Hofmann and Streicher
    (Categorical Reconstruction of a Reduction Free Normalization Proof,
    CTCS 1995, LNCS 953, authors' version, §2.2, Definition 2, fifth
    page) for the Kripke function space, there presheaves over their
    category of weakenings, here over all renamings of de Bruijn
    indices, and with one uninterpreted base type (§2.1) where here are
    booleans. Booleans denote the two values or a neutral, so a
    conditional on a neutral is reflected, as Abel (Normalization by
    Evaluation: Dependent Types and Impredicativity, habilitation
    thesis, LMU Munich, 2013, §2.3, p. 11) does for natural numbers,
    which denote their normal forms, and primitive recursion on a
    neutral. Evaluation recurses on a copy of the typing judgment in
    [Type], since a derivation in [Prop] cannot be eliminated into the
    domain; every typing derivation has such a copy.

    System: STLC_NbE. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.STLC Require Import Syntax Typing.
From Loquat.STLC_NbE Require Import Normal.
Import ListNotations.

(** * Typing derivations as data *)

(** Evaluation recurses on a typing derivation, so the derivation must
    live in [Type]; [der] is [has_type] there, with [mem] for the
    variable case. *)
Inductive mem : ctx -> nat -> ty -> Type :=
| Here G A : mem (A :: G) 0 A
| There G x A B : mem G x A -> mem (B :: G) (S x) A.

Inductive der (G : ctx) : tm -> ty -> Type :=
| D_var x A : mem G x A -> der G (var x) A
| D_lam A B t : der (A :: G) t B -> der G (lam A t) (TArr A B)
| D_app A B t u : der G t (TArr A B) -> der G u A -> der G (app t u) B
| D_tru : der G tru TBool
| D_fls : der G fls TBool
| D_ite c t e A :
    der G c TBool -> der G t A -> der G e A -> der G (ite c t e) A.

Lemma mem_nth G x A : mem G x A -> nth_error G x = Some A.
Proof. induction 1; simpl; auto. Qed.

Lemma der_typed G t A : der G t A -> has_type G t A.
Proof. induction 1; econstructor; eauto using mem_nth. Qed.

Lemma nth_mem G : forall x A, nth_error G x = Some A -> inhabited (mem G x A).
Proof.
  induction G as [|B G IH]; intros [|x] A H; simpl in H; try discriminate.
  - injection H as <-. constructor. constructor.
  - destruct (IH x A H) as [m]. constructor. now constructor.
Qed.

(** A typed term has a derivation in [Type]. *)
Lemma typed_der G t A : has_type G t A -> inhabited (der G t A).
Proof.
  induction 1;
    repeat match goal with H : inhabited _ |- _ => destruct H end.
  - destruct (nth_mem G x A H) as [m]. constructor. now constructor.
  - constructor. now constructor.
  - constructor. econstructor; eassumption.
  - constructor. constructor.
  - constructor. constructor.
  - constructor. now constructor.
Qed.

(** * The semantic domain *)

(** A boolean denotes a value or a neutral term. *)
Inductive sbool : Type :=
| BTru : sbool
| BFls : sbool
| BNe : ne -> sbool.

(** A function takes a renaming into a larger context, then an
    argument there. *)
Fixpoint sem (A : ty) : Type :=
  match A with
  | TBool => sbool
  | TArr A B => (nat -> nat) -> sem A -> sem B
  end.

Definition sem_ren (A : ty) (xi : nat -> nat) : sem A -> sem A :=
  match A with
  | TBool => fun b =>
      match b with
      | BNe n => BNe (ren_ne xi n)
      | b => b
      end
  | TArr A B => fun f zeta a => f (fun x => zeta (xi x)) a
  end.

(** * Reflection and reification *)

Fixpoint reflect (A : ty) : ne -> sem A :=
  match A with
  | TBool => BNe
  | TArr A B => fun n xi a => reflect B (NApp (ren_ne xi n) (reify A a))
  end
with reify (A : ty) : sem A -> nf :=
  match A with
  | TBool => fun b =>
      match b with
      | BTru => NTru
      | BFls => NFls
      | BNe n => NNe n
      end
  | TArr A B => fun f => NLam A (reify B (f S (reflect A (NVar 0))))
  end.

(** A conditional on a neutral is a neutral of the branches' type. *)
Definition sem_ite (A : ty) (b : sbool) (x y : sem A) : sem A :=
  match b with
  | BTru => x
  | BFls => y
  | BNe n => reflect A (NIte n (reify A x) (reify A y))
  end.

(** * Environments and evaluation *)

Fixpoint env (G : ctx) : Type :=
  match G with
  | [] => unit
  | A :: G => (sem A * env G)%type
  end.

Fixpoint env_ren (G : ctx) (xi : nat -> nat) : env G -> env G :=
  match G with
  | [] => fun rho => rho
  | A :: G => fun rho => (sem_ren A xi (fst rho), env_ren G xi (snd rho))
  end.

Fixpoint lookup {G x A} (m : mem G x A) : env G -> sem A :=
  match m with
  | Here _ _ => fun rho => fst rho
  | There _ _ _ _ m => fun rho => lookup m (snd rho)
  end.

Fixpoint eval {G t A} (d : der G t A) : env G -> sem A :=
  match d with
  | D_var _ _ _ m => lookup m
  | D_lam _ _ _ _ d => fun rho xi a => eval d (a, env_ren _ xi rho)
  | D_app _ _ _ _ _ d1 d2 => fun rho => eval d1 rho (fun x => x) (eval d2 rho)
  | D_tru _ => fun _ => BTru
  | D_fls _ => fun _ => BFls
  | D_ite _ _ _ _ A dc dt de => fun rho =>
      sem_ite A (eval dc rho) (eval dt rho) (eval de rho)
  end.

(** The environment that reflects each variable [k + x] of the
    context. *)
Fixpoint env_vars (k : nat) (G : ctx) : env G :=
  match G with
  | [] => tt
  | A :: G => (reflect A (NVar k), env_vars (S k) G)
  end.

(** * Normalization by evaluation *)

Definition nbe {G t A} (d : der G t A) : nf := reify A (eval d (env_vars 0 G)).

(** A variable of function type is η-expanded. *)
Example nbe_eta :
  nbe (D_var [TArr TBool TBool] 0 _ (Here _ _)) =
  NLam TBool (NNe (NApp (NVar 1) (NNe (NVar 0)))).
Proof. reflexivity. Qed.

(** A β-redex computes; a conditional on a variable stays. *)
Example nbe_beta :
  nbe (D_app [] TBool TBool _ _
         (D_lam _ _ _ _ (D_ite _ _ _ _ _
            (D_var _ 0 _ (Here _ _)) (D_fls _) (D_tru _)))
         (D_tru _)) = NFls.
Proof. reflexivity. Qed.

Example nbe_neutral :
  nbe (D_lam [] TBool TBool _ (D_ite _ _ _ _ _
         (D_var _ 0 _ (Here _ _)) (D_fls _) (D_tru _))) =
  NLam TBool (NNe (NIte (NVar 0) NFls NTru)).
Proof. reflexivity. Qed.
