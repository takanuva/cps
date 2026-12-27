(******************************************************************************)
(*   Copyright (c) 2019--2026 - Paulo Torrens <paulotorrens AT gnu DOT org>   *)
(******************************************************************************)

Require Import List.
Require Import Relations.
Require Import Equality.
Require Import Local.Prelude.
Require Import Local.Substitution.
Require Import Local.AbstractRewriting.
Require Import Local.Lambda.Thunking.
Require Import Local.Constructions.Calculus.
Require Import Local.Constructions.Cumulativity.
Require Import Local.Constructions.TypeSystem.

Import ListNotations.

(* First: check that we can embed IS4 into the type theory.

   Second, TODO: check that a thunking translation from the type theory onto
   itself exists. *)

Inductive is4_embed_type: IS4.type -> term -> Prop :=
  | is4_embed_type_base:
    is4_embed_type IS4.base boolean
  | is4_embed_type_arrow:
    forall t1 t2 u1 u2,
    is4_embed_type t1 u1 ->
    is4_embed_type t2 u2 ->
    is4_embed_type (IS4.arrow t1 t2) (pi u1 u2)
  | is4_embed_type_box:
    forall t u,
    is4_embed_type t u ->
    is4_embed_type (IS4.box t) (thunk u).

Inductive is4_embed_env: IS4.env -> env -> Prop :=
  | is4_embed_env_nil:
    is4_embed_env [] env_nil
  | is4_embed_env_cons:
    forall t u g d,
    is4_embed_type t u ->
    is4_embed_env g d ->
    is4_embed_env (t :: g) (decl_var u d).

(* This is being done at first as an inductive type because the induction is not
   structural on the cobind constructor, although it should follow by induction
   on the size of the term! TODO: turn this into a function. *)

Inductive is4_embed_term: IS4.term -> term -> Prop :=
  | is4_embed_term_bound:
    forall n,
    is4_embed_term (IS4.bound n) (bound n)
  | is4_embed_term_abs:
    forall t u e f,
    is4_embed_type t u ->
    is4_embed_term e f ->
    is4_embed_term (IS4.abstraction t e) (abstraction u f)
  | is4_embed_term_app:
    forall e1 e2 f1 f2,
    is4_embed_term e1 f1 ->
    is4_embed_term e2 f2 ->
    is4_embed_term (IS4.application e1 e2) (application f1 f2)
  | is4_embed_term_epsilon:
    forall e f,
    is4_embed_term e f ->
    is4_embed_term (IS4.epsilon e) (force f).

Lemma is4_embed_type_is_total:
  forall t,
  exists u,
  is4_embed_type t u.
Proof.
  induction t.
  - exists boolean.
    constructor.
  - destruct IHt1 as (u1, ?H).
    destruct IHt2 as (u2, ?H).
    eexists (pi u1 u2).
    now constructor.
  - destruct IHt as (u, ?H).
    exists (thunk u).
    now constructor.
Qed.

Lemma is4_types_are_valid:
  forall t e,
  is4_embed_type t e ->
  forall g,
  valid_env g std ->
  typing g e iset std.
Proof.
  induction 1; intros.
  - now constructor.
  - econstructor.
    + now apply IHis4_embed_type1.
    + apply IHis4_embed_type2.
      econstructor.
      now apply IHis4_embed_type1.
    + constructor.
  - constructor.
    apply IHis4_embed_type.
    now constructor.
Qed.

Lemma is4_envs_are_valid:
  forall g d,
  is4_embed_env g d ->
  valid_env d std.
Proof.
  induction 1.
  - constructor.
  - econstructor.
    now apply is4_types_are_valid with t.
Qed.

Lemma is4_env_embed_unlock:
  forall g d,
  is4_embed_env g d ->
  is4_embed_env g (env_unlock d).
Proof.
  induction 1; simpl.
  - constructor.
  - now constructor.
Qed.

Lemma is4_embed_type_is_a_function:
  forall t u1,
  is4_embed_type t u1 ->
  forall u2,
  is4_embed_type t u2 ->
  u1 = u2.
Proof.
  induction 1; intros.
  - now dependent destruction H.
  - dependent destruction H1.
    f_equal.
    + now apply IHis4_embed_type1.
    + now apply IHis4_embed_type2.
  - dependent destruction H0.
    f_equal.
    now apply IHis4_embed_type.
Qed.

Lemma is4_env_item:
  forall t g n,
  item t g n ->
  forall d,
  is4_embed_env g d ->
  forall u,
  is4_embed_type t u ->
  item (decl_var u) d n.
Proof.
  induction 1; intros.
  - dependent destruction H.
    enough (u = u0).
    + subst.
      constructor.
    + now apply is4_embed_type_is_a_function with t.
  - dependent destruction H0; simpl.
    constructor.
    now apply IHitem.
Qed.

Lemma is4_type_stable_under_substitution:
  forall t u,
  is4_embed_type t u ->
  forall s,
  u = inst s u.
Proof.
  induction 1; intros.
  - reflexivity.
  - change (inst s (pi u1 u2)) with (pi (inst s u1) (s 1 u2)).
    f_equal.
    + apply IHis4_embed_type1.
    + sigma.
      apply IHis4_embed_type2.
  - change (inst s (thunk u)) with (thunk (inst s u)).
    f_equal.
    apply IHis4_embed_type.
Qed.

(* TODO: this is more restrictive then it should... embeddings always exist! *)

Lemma is4_embed_is_type_preserving:
  forall g e t,
  IS4.typing g e t ->
  forall d,
  is4_embed_env g d ->
  forall f,
  is4_embed_term e f ->
  forall u,
  is4_embed_type t u ->
  typing d f u std.
Proof.
  induction 1; intros.
  - dependent destruction H1.
    apply typing_bound with (decl_var u) u.
    + now apply is4_envs_are_valid with g.
    + now apply is4_env_item with t g.
    + reflexivity.
    + sigma.
      now apply is4_type_stable_under_substitution with t.
  - dependent destruction H1.
    dependent destruction H3.
    assert (u = u1).
    + now apply is4_embed_type_is_a_function with t.
    + subst.
      constructor.
      apply IHtyping.
      * now constructor.
      * assumption.
      * assumption.
  - dependent destruction H2.
    destruct is4_embed_type_is_total with (IS4.arrow t s) as (y, ?H).
    dependent destruction H2.
    econstructor.
    + apply IHtyping1.
      * assumption.
      * assumption.
      * constructor; eauto.
    + apply IHtyping2.
      * assumption.
      * assumption.
      * assumption.
    + assert (u = u2); subst.
      * now apply is4_embed_type_is_a_function with s.
      * sigma.
        now apply is4_type_stable_under_substitution with s.
  - inversion H2.
  - dependent destruction H1.
    constructor.
    apply IHtyping.
    + now apply is4_env_embed_unlock.
    + assumption.
    + now constructor.
Qed.
