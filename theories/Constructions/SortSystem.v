(******************************************************************************)
(*   Copyright (c) 2019--2026 - Paulo Torrens <paulotorrens AT gnu DOT org>   *)
(******************************************************************************)

Require Import Lia.
Require Import Arith.
Require Import Equality.
Require Import Relations.
Require Import Local.Prelude.
Require Import Local.AbstractRewriting.
Require Import Local.Constructions.Calculus.
Require Import Local.Constructions.Cumulativity.

Definition sort_axiom (s: sort): sort :=
  match s with
  | iset => kind 0
  | type n => kind (1 + n)
  | kind n => kind (1 + n)
  end.

Definition sort_of_product (s1: sort) (s2: sort): sort :=
  match s1, s2 with
  | _, iset =>
    iset
  | iset, _ =>
    s2
  | type n, type m =>
    type (max n m)
  | type n, kind m =>
    kind (max n m)
  | kind n, type m =>
    type (max n m)
  | kind n, kind m =>
    kind (max n m)
  end.

Lemma sort_of_product_is_refl:
  forall s,
  sort_of_product s s = s.
Proof.
  destruct s; simpl.
  - reflexivity.
  - now replace (max n n) with n by lia.
  - now replace (max n n) with n by lia.
Qed.

(* TODO: ideally, this should be a property of a CTS, that its cumulativity
   relation is a join-semilattice. So this should be derivable... I think? *)

Definition sort_max (s1: sort) (s2: sort): sort :=
  match s1, s2 with
  | iset, iset =>
    iset
  | iset, type n =>
    type n
  | iset, kind n =>
    type n
  | type n, iset =>
    type n
  | kind n, iset =>
    type n
  | type n, type m =>
    type (max n m)
  | kind n, type m =>
    type (max n m)
  | type n, kind m =>
    type (max n m)
  | kind n, kind m =>
    kind (max n m)
  end.

Lemma sort_max_is_refl:
  forall s,
  sort_max s s = s.
Proof.
  destruct s; simpl.
  - reflexivity.
  - now replace (max n n) with n by lia.
  - now replace (max n n) with n by lia.
Qed.

Inductive spec_ax (s: sort): sort -> Prop :=
  | spec_ax_intro:
    spec_ax s (sort_axiom s).

Inductive spec_rule (s1: sort) (s2: sort): sort -> Prop :=
  | spec_rule_intro:
    spec_rule s1 s2 (sort_of_product s1 s2).

Lemma spec_rule_refl:
  forall s,
  spec_rule s s s.
Proof.
  intros.
  rewrite <- sort_of_product_is_refl at 3.
  constructor.
Qed.

Inductive spec_cumul: sort -> sort -> Prop :=
  | spec_cumul_iset:
    spec_cumul iset (type 0)
  | spec_cumul_type:
    forall n,
    spec_cumul (type n) (type (1 + n))
  | spec_cumul_kind:
    forall n,
    spec_cumul (kind n) (kind (1 + n))
  (* | spec_cumul_join:
    forall n,
    spec_cumul (kind n) (type n) *).

Lemma spec_cumul_wf:
  well_founded spec_cumul.
Proof.
  intros s.
  destruct s.
  - constructor; intros.
    exfalso.
    inversion H.
  - induction n.
    + constructor; intros.
      dependent destruction H.
      constructor; intros.
      exfalso.
      inversion H.
    + constructor; intros.
      dependent destruction H.
      assumption.
  - induction n.
    + constructor; intros.
      exfalso.
      inversion H.
    + constructor; intros.
      dependent destruction H.
      assumption.
Qed.

Lemma t_spec_cumul_wf:
  well_founded t(spec_cumul).
Proof.
  intros s.
  induction spec_cumul_wf with s.
  clear H.
  constructor; intros.
  apply clos_trans_t1n_iff in H.
  induction H.
  - now apply H0.
  - apply IHclos_trans_1n; intros.
    + now apply H0.
    + now constructor.
Qed.

Definition spec: CTS sort := {|
  cts_ax := spec_ax;
  cts_rule := spec_rule;
  cts_cumul := spec_cumul
|}.

Global Hint Constructors spec_cumul: cps.

Inductive rt_spec_cumul: sort -> sort -> Prop :=
  | rt_spec_cumul_base:
    rt_spec_cumul iset iset
  | rt_spec_cumul_iset:
    forall n,
    rt_spec_cumul iset (type n)
  | rt_spec_cumul_type:
    forall n m,
    n <= m ->
    rt_spec_cumul (type n) (type m)
  | rt_spec_cumul_kind:
    forall n m,
    n <= m ->
    rt_spec_cumul (kind n) (kind m).

Global Hint Constructors rt_spec_cumul: cps.

Lemma rt_spec_cumul_trans:
  forall s1 s2,
  rt_spec_cumul s1 s2 ->
  forall s3,
  rt_spec_cumul s2 s3 ->
  rt_spec_cumul s1 s3.
Proof.
  induction 1; intros.
  - assumption.
  - dependent destruction H.
    constructor.
  - dependent destruction H0.
    constructor; lia.
  - dependent destruction H0.
    constructor; lia.
Qed.

Global Hint Resolve rt_spec_cumul_trans: cps.

Lemma rt_spec_cumul_characterization:
  forall s1 s2,
  rt(spec_cumul) s1 s2 <-> rt_spec_cumul s1 s2.
Proof.
  split; intros.
  - apply rt_characterization in H.
    destruct H.
    + induction H; eauto with cps.
      destruct H; auto with cps.
    + destruct s1; auto with cps.
  - destruct H.
    + apply rt_refl.
    + induction n.
      * eauto with cps.
      * eauto with cps.
    + induction H; eauto with cps.
    + induction H; eauto with cps.
Qed.

Lemma spec_cumul_sort_axiom:
  forall s1 s2,
  rt(spec_cumul) s1 s2 ->
  rt(spec_cumul) (sort_axiom s1) (sort_axiom s2).
Proof.
  induction 1.
  - destruct H; eauto with cps.
  - auto with cps.
  - eauto with cps.
Qed.

Lemma spec_cumul_rule:
  forall r1 s1,
  rt(spec_cumul) r1 s1 ->
  forall r2 s2,
  rt(spec_cumul) r2 s2 ->
  rt(spec_cumul) (sort_of_product r1 r2) (sort_of_product s1 s2).
Proof.
  intros.
  apply rt_spec_cumul_characterization in H.
  apply rt_spec_cumul_characterization in H0.
  apply rt_spec_cumul_characterization.
  dependent destruction H.
  - dependent destruction H0; simpl.
    + constructor.
    + constructor.
    + now constructor.
    + now constructor.
  - dependent destruction H0; simpl.
    + constructor.
    + constructor.
    + constructor; lia.
    + constructor; lia.
  - dependent destruction H0; simpl.
    + constructor.
    + constructor.
    + constructor; lia.
    + constructor; lia.
  - dependent destruction H0; simpl.
    + constructor.
    + constructor.
    + constructor; lia.
    + constructor; lia.
Qed.

Lemma spec_has_local_minimum:
  local_minimum spec.
Proof.
  split; simpl; intros.
  - dependent destruction H.
    dependent destruction H0.
    exists (sort_axiom r1); constructor.
    + constructor.
    + now apply spec_cumul_sort_axiom.
    + now apply spec_cumul_sort_axiom.
  - dependent destruction H.
    dependent destruction H0.
    exists (sort_of_product r1 r2); constructor.
    + constructor.
    + now apply spec_cumul_rule.
    + now apply spec_cumul_rule.
Qed.
