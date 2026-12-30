(******************************************************************************)
(*   Copyright (c) 2019--2026 - Paulo Torrens <paulotorrens AT gnu DOT org>   *)
(******************************************************************************)

Require Import Equality.
Require Import Relations.
Require Import Morphisms.
Require Import Local.Prelude.
Require Import Local.AbstractRewriting.
Require Import Local.Substitution.
Require Import Local.Constructions.Calculus.

Definition typing_equivalence: Type :=
  env -> relation term.

Structure compatible (R: typing_equivalence): Prop := {
  compatible_pi1:
    forall g t1 t2 u,
    R g t1 t2 -> R g (pi t1 u) (pi t2 u);
  compatible_pi2:
    forall g t u1 u2,
    R (decl_var t g) u1 u2 -> R g (pi t u1) (pi t u2);
  compatible_abs1:
    forall g t1 t2 e,
    R g t1 t2 -> R g (abstraction t1 e) (abstraction t2 e);
  compatible_abs2:
    forall g t e1 e2,
    R (decl_var t g) e1 e2 -> R g (abstraction t e1) (abstraction t e2)
  (* compatible_app1:
  compatible_app2:
  compatible_def1:
  compatible_def2:
  compatible_def3:
  compatible_sigma1:
  compatible_sigma2:
  compatible_pair1:
  compatible_pair2:
  compatible_pair3:
  compatible_proj1:
  compatible_proj2:
  compatible_if1:
  compatible_if2:
  compatible_if3:
  compatible_if4:
  compatible_thunk:
  compatible_delay:
  compatible_force: *)
}.

(* Strong reduction! *)

Inductive step: typing_equivalence :=
  (* Beta reduction. *)
  | step_beta:
    forall g t e f,
    step g (application (abstraction t e) f) (subst f 0 e)
  (* Zeta reduction. *)
  | step_zeta:
    forall g e t f,
    step g (definition e t f) (subst e 0 f)
  (* Delta reduction. *)
  | step_delta:
    forall (g: env) t e n,
    item (decl_def e t) g n ->
    step g (bound n) (lift (1 + n) 0 e)
  (* Pi reductions. *)
  | step_pi1:
    forall g e f t,
    step g (proj1 (pair e f t)) e
  | step_pi2:
    forall g e f t,
    step g (proj2 (pair e f t)) f
  (* Iota reductions. *)
  | step_tt:
    forall g t f1 f2,
    step g (bool_if bool_tt t f1 f2) f1
  | step_ff:
    forall g t f1 f2,
    step g (bool_if bool_ff t f1 f2) f2
  (* Congruence closure. *)
  (* TODO: add congruence rules! *).

Global Hint Constructors step: cps.

Lemma declaration_existance_is_decidable:
  forall g n,
  { e | exists t, item (decl_def e t) g n } +
    { ~exists e t, item (decl_def e t) g n }.
Proof.
  induction g; intros.
  - right; intros (e, (t, ?)).
    inversion H.
  - destruct n.
    + clear IHg.
      destruct a.
      * right; intros (e, (u, ?)).
        inversion H.
      * left.
        exists e, t.
        constructor.
    + destruct IHg with n.
      * left.
        destruct s as (e, ?H).
        exists e.
        destruct H as (t, ?H).
        exists t.
        constructor.
        assumption.
      * right; intros (e, (t, ?)).
        dependent destruction H.
        firstorder.
Qed.

(* TODO: move me! *)
Local Hint Extern 4 (~(_ = _)) => discriminate: cps.

Lemma abstraction_is_decidable:
  forall P: term -> Type,
  forall f1: (forall t e, P (abstraction t e)),
  forall f2: (forall x, (forall t e, x <> abstraction t e) -> P x),
  forall x,
  P x.
Proof.
  induction x; auto with cps.
Qed.

(* Lemma pair_is_decidable:
  forall P: term -> Type,
  forall f1: (forall t e f, P (pair t e f)),
  forall f2: (forall x, (forall t e f, x <> pair t e f) -> P x),
  forall x,
  P x.
Proof.
  induction x; auto with cps.
Qed. *)

(* Lemma bool_value_is_decidable:
  forall P: term -> Type,
  forall f1: P bool_tt,
  forall f2: P bool_ff,
  forall f3: (forall x, x <> bool_tt -> x <> bool_ff -> P x),
  forall x,
  P x.
Proof.
  induction x; auto with cps.
Qed. *)

(* Pick a reduct for a term, in an arbitrary order (we prefer call-by-name).
   TODO: fix this! :( *)

Lemma step_is_decidable:
  forall g e,
  { f | step g e f } + { normal (step g) e }.
Proof with eauto with cps.
  (* intros.
  generalize dependent g.
  induction e; intros.
  (* Case: sort. *)
  - (* Sorts are atomics, of course. There's no step. *)
    right; repeat intro.
    dependent induction H.
    induction h; simpl in *; try easy...
  (* Case: bound. *)
  - (* A variable can reduce if and only if the environment defines it. *)
    destruct declaration_existance_is_decidable with g n as [ (e, ?H) | ?H ].
    + (* It does, so we have a delta reduction. *)
      left; eexists.
      destruct H as (t, ?H)...
    + (* There's no definition, so no reduction either. *)
      right; intros x ?.
      admit.
  (* Case: pi. *)
  - (* Check subterms, left to right. *)
    destruct IHe1 with g as [ (x, ?H) | ?H ]...
    destruct IHe2 with (decl_var e1 :: g) as [ (x, ?H) | ?H ]...
    (* We're in normal form. *)
    right; intros x ?.
    inversion H1; firstorder.
  (* Case: abstraction. *)
  - (* Check subterms, left to right. *)
    destruct IHe1 with g as [ (x, ?H) | ?H ]...
    destruct IHe2 with (decl_var e1 :: g) as [ (x, ?H) | ?H ]...
    (* We're in normal form. *)
    right; intros x ?.
    inversion H1; firstorder.
  (* Case: application. *)
  - (* In the standard reduction sequence, we reduce a redex as soon as it
       appears. So we'll check if we have a beta-redex right away. *)
    destruct e1 using abstraction_is_decidable...
    (* There's no beta-redex, check subterms. *)
    destruct IHe1 with g as [ (x, ?H) | ?H ]...
    destruct IHe2 with g as [ (x, ?H) | ?H ]...
    (* We're in normal form. *)
    right; intros x ?.
    inversion H2.
    + subst; now apply H with t e.
    + firstorder.
    + firstorder.
  (* (* Case: definition. *)
  - (* Easy. This is always a zeta-redex! *)
    left...
  (* Case: sigma. *)
  - (* Check subterms, left to right. *)
    destruct IHe1 with g as [ (x, ?H) | ?H ]...
    destruct IHe2 with (decl_var e1 :: g) as [ (x, ?H) | ?H ]...
    (* We're in normal form. *)
    right; intros x ?.
    inversion H1; firstorder.
  (* Case: pair. *)
  - (* Check subterms, left to right. *)
    destruct IHe1 with g as [ (x, ?H) | ?H ]...
    destruct IHe2 with g as [ (x, ?H) | ?H ]...
    destruct IHe3 with g as [ (x, ?H) | ?H ]...
    (* We're in normal form. *)
    right; intros x ?.
    inversion H2; firstorder.
  (* Case: proj1. *)
  - (* Do we have a pi-redex? *)
    destruct e using pair_is_decidable...
    (* Either our subterm has a redex, or we're in normal form. *)
    destruct IHe with g as [ (x, ?H) | ?H ]...
    right; intros x ?.
    inversion H1.
    + subst; now apply H with x f t.
    + firstorder.
  (* Case: proj2. *)
  - (* Exact same thing as the case for proj1 above. *)
    destruct e using pair_is_decidable...
    destruct IHe with g as [ (x, ?H) | ?H ]...
    right; intros x ?.
    inversion H1.
    + subst; rename e0 into e.
      now apply H with e x t.
    + firstorder.
  (* Case: boolean. *)
  - (* This is a const, so it's already in normal form. *)
    right; easy.
  (* Case: bool_tt. *)
  - (* Same as above. *)
    right; easy.
  (* Case: bool_ff. *)
  - (* Same as above too. *)
    right; easy.
  (* Case: bool_if. *)
  - (* We first check for the existence of an iota-redex in here... *)
    destruct e1 using bool_value_is_decidable...
    (* Check now for subterms... *)
    destruct IHe1 with g as [ (x, ?H) | ?H ]...
    destruct IHe2 with (decl_var boolean :: g) as [ (x, ?H) | ?H ]...
    destruct IHe3 with g as [ (x, ?H) | ?H ]...
    destruct IHe4 with g as [ (x, ?H) | ?H ]...
    (* The term is in normal form. *)
    right; intros x ?.
    inversion H5.
    + subst; contradiction.
    + subst; contradiction.
    + firstorder.
    + firstorder.
    + firstorder.
    + firstorder.
  (* Case: thunk. *)
  - destruct IHe with g as [ (x, ?H) | ?H ]...
    right; intros x ?.
    inversion H0.
    subst; rename e into t1.
    now apply H with t2.
  (* Case: delay. *)
  - destruct IHe with g as [ (x, ?H) | ?H ]...
    right; intros x ?.
    inversion H0.
    subst; rename e into e1.
    now apply H with e2.
  (* Case: force. *)
  - destruct IHe with g as [ (x, ?H) | ?H ]...
    right; intros x ?.
    inversion H0.
    subst; rename e into e1.
    now apply H with e2. *) *)
Admitted.

(* -------------------------------------------------------------------------- *)
(* TODO: review documentation below, please; the relation, as given by Bowman,
   is unfortunately incomplete and when used within subtyping, for the type
   system, it collapses into rst(step): no eta expansion can ever be performed!

   The actual algorithm implementation, done in "kernel/conversion.ml" for Coq,
   matches what's described on the "A Compiled Implementation of Strong
   Reduction" paper; we need to define a syntactic class of accumulators to
   match stuff like:

      G |- e1 ->* x es1     G |- e2 ->* x es2     G |- e1i = e2i
     -------------------------------------------------------------
                               G |- e1 = e2

   I.e., a series of eliminators such that they'll depend on a free variable
   are also one possible case for conversion. On the paper, this is done by
   defining accumulators:

      a ::= x | a w | if a then e else e          w := v | a

   So it may be the case, and in order to better match Coq's implementation that
   will use a notion of stacks to keep the accumulators, that we wish to instead
   a notion of contexts:

      A ::= [] | A w | if A then e else e

   So it should be quite clear that for any a = A[x]; then we may add to the
   relation as:

       G |- e1 ->* A1[x]     G|- e2 ->* A2[x]     G |- A1 = A2
     -----------------------------------------------------------
                               G |- e1 = e2

   Where, of course, G |- A1 = A2 compares the contexts pointwise, so we need
   a mutual induction here (juuust as it's implemented in Coq!). Then, to better
   relate the paper to the algorithm, we may actually compare doing this using
   accumulators and an accumulator context. Let us try that!
*)

Inductive accumulator: term -> Prop :=
  | accumulator_bound:
    (* Every variable that appears here is free: we don't go inside binders! *)
    forall n,
    accumulator (bound n)
  | accumulator_application:
    forall a v,
    accumulator a ->
    exvalue a ->
    accumulator (application a v)
  | accumulator_definition:
    forall v t a,
    exvalue v ->
    accumulator a ->
    accumulator (definition v t a)
  | accumulator_proj1:
    forall a,
    accumulator a ->
    accumulator (proj1 a)
  | accumulator_proj2:
    forall a,
    accumulator a ->
    accumulator (proj2 a)
  | accumulator_if:
    forall a t f1 f2,
    accumulator a ->
    accumulator (bool_if a t f1 f2)
  | accumulator_force:
    forall a,
    accumulator a ->
    accumulator (force a)

with exvalue: term -> Prop :=
  | exvalue_univ:
    forall s,
    exvalue (univ s)
  | exvalue_pi:
    forall t u,
    exvalue (pi t u)
  | exvalue_abstraction:
    forall t e,
    exvalue (abstraction t e)
  | exvalue_sigma:
    forall t u,
    exvalue (sigma t u)
  | exvalue_pair:
    forall e f t,
    exvalue e ->
    exvalue f ->
    exvalue (pair e f t)
  | exvalue_bool:
    exvalue boolean
  | exvalue_true:
    exvalue bool_tt
  | exvalue_false:
    exvalue bool_ff
  | exvalue_thunk:
    forall t,
    exvalue (thunk t)
  | exvalue_delay:
    forall e,
    exvalue (delay e)
  | exvalue_acc:
    forall a,
    accumulator a ->
    exvalue a.

Lemma value_implies_exvalue:
  forall v,
  value v ->
  exvalue v.
Proof.
  induction 1.
  - constructor.
  - do 2 constructor.
  - constructor.
  - constructor.
  - constructor.
  - now constructor.
  - constructor.
  - constructor.
  - constructor.
  - constructor.
  - constructor.
Qed.

(* -------------------------------------------------------------------------- *)

(* This relation is mentioned in Coq's documentation and in Bowman's papers.

   The documentation doesn't seem to suggest this is a congruence relation, but,
   according to Coq's [kernel/conversion.ml], it should be. In their conversion
   procedure they convert arrays of terms to their weak-head normal form and
   then compare the leftmost item; if it's a pi, a lambda, a constructor or etc,
   equal in both sides, they keep going (e.g., in an application). So, at this
   point, if only one side is a lambda, or only one side is a primitive record,
   they try to eta expand as described (symmetrically, indeed!). I believe that
   simply turning this relation into a congruence is enough to characterize this
   behavior, having the algorithm as a decision procedure, but then again we'd
   have to prove this. As we do not have arbitrary record types, we "specialize"
   the rules for the case of surjective pairing of sigma types. Remember that
   terms that are checked for convertibility by the typechecking algorithm are
   already expected to have the same type. *)

(* TODO: let us ignore conversion for now, because of the above! Please come
   back later to improve this! For now, assume conversion is the equivalence
   induced by one-step reduction. TODO TODO TODO: fixme. *)

Definition conv: typing_equivalence :=
  fun g => rst(step g).

Lemma conv_refl:
  forall g e,
  conv g e e.
Proof.
  intros.
  apply rst_refl.
Qed.

Global Hint Resolve conv_refl: cps.

Lemma conv_sym:
  forall g e1 e2,
  conv g e1 e2 ->
  conv g e2 e1.
Proof.
  intros.
  now apply rst_sym.
Qed.

Global Hint Resolve conv_sym: cps.

Lemma conv_trans:
  forall g e1 e2 e3,
  conv g e1 e2 ->
  conv g e2 e3 ->
  conv g e1 e3.
Proof.
  intros.
  now apply rst_trans with e2.
Qed.

Global Hint Resolve conv_trans: cps.

(*

Inductive conv: typing_equivalence :=
  (* Common reduct. *)
  | conv_join:
    forall g e1 e2 f,
    rt(step g) e1 f ->
    rt(step g) e2 f ->
    conv g e1 e2
  (* Eta-expansion for lambda, abstraction on the left. *)
  | conv_eta_left:
    forall g e1 e2 t f1 f2,
    rt(step g) e1 (abstraction t f1) ->
    rt(step g) e2 f2 ->
    conv (decl_var t g) f1 (application (lift 1 0 f2) (bound 0)) ->
    conv g e1 e2
  (* Eta-expansion for lambda, abstraction on the right. *)
  | conv_eta_right:
    forall g e1 e2 t f1 f2,
    rt(step g) e1 f1 ->
    rt(step g) e2 (abstraction t f2) ->
    conv (decl_var t g) (application (lift 1 0 f1) (bound 0)) f2 ->
    conv g e1 e2
  (* Surjective pairing, pair on the left. *)
  | conv_sur_left:
    forall g e1 p q t e2 f,
    rt(step g) e1 (pair p q t) ->
    rt(step g) e2 f ->
    conv g p (proj1 f) ->
    conv g q (proj2 f) ->
    conv g e1 e2
  (* Surjective pairing, pair on the right. *)
  | conv_sur_right:
    forall g e1 p q t e2 f,
    rt(step g) e1 f ->
    rt(step g) e2 (pair p q t) ->
    conv g (proj1 f) p ->
    conv g (proj2 f) q ->
    conv g e1 e2
  (* TODO: eta for thunks... *)
  (* TODO: add congruence rules... *).

Global Hint Constructors conv: cps.

Lemma conv_refl:
  forall g,
  reflexive (conv g).
Proof.
  repeat intro.
  apply conv_join with x.
  - apply rt_refl.
  - apply rt_refl.
Qed.

Global Hint Resolve conv_refl: cps.

Lemma conv_sym:
  forall g,
  symmetric (conv g).
Proof.
  induction 1.
  - now apply conv_join with f.
  - eapply conv_eta_right; eauto with cps.
  - eapply conv_eta_left; eauto with cps.
  - eapply conv_sur_right; eauto with cps.
  - eapply conv_sur_left; eauto with cps.
Qed.

Global Hint Resolve conv_sym: cps.

(* If you're looking for the transitivity rule, conv_trans, that's into the
   [Constructions/Confluence.v] file, as it relies on confluence of course! *)

Lemma surjective_pairing:
  forall g e t,
  conv g (pair (proj1 e) (proj2 e) t) e.
Proof.
  intros.
  eapply conv_sur_left.
  - apply rt_refl.
  - apply rt_refl.
  - apply conv_refl.
  - apply conv_refl.
Qed.

Lemma conv_prepend:
  forall g e1 f1,
  rt(step g) e1 f1 ->
  forall e2 f2,
  rt(step g) e2 f2 ->
  conv g f1 f2 ->
  conv g e1 e2.
Proof.
  intros.
  destruct H1.
  - apply conv_join with f; eauto with cps.
  - apply conv_eta_left with t f1 f2; eauto with cps.
  - apply conv_eta_right with t f1 f2; eauto with cps.
  - apply conv_sur_left with p q t f; eauto with cps.
  - apply conv_sur_right with p q t f; eauto with cps.
Qed.

Lemma conv_abstraction:
  forall g e1 e2 t,
  conv (decl_var t g) e1 e2 ->
  conv g (abstraction t e1) (abstraction t e2).
Proof.
  intros.
  eapply conv_eta_left.
  - apply rt_refl.
  - apply rt_refl.
  - apply conv_prepend with e1 e2.
    + apply rt_refl.
    + apply rt_step.
      (* Do some manual definitionally equal renaming... *)
      change (lift 1 0 (abstraction t e2)) with
        (abstraction (lift 1 0 t) (lift 1 1 e2)).
      assert (e2 = subst (bound 0) 0 (lift 1 1 e2)).
      * (* TODO: sigma should solve this! Very clearly true, tho. *)
        admit.
      * rewrite H0 at 2.
        constructor.
    + assumption.
Admitted.

Lemma conv_inst:
  forall g e f,
  conv g e f ->
  forall s,
  conv g (inst s e) (inst s f).
Proof.
  admit.
Admitted.

*)
