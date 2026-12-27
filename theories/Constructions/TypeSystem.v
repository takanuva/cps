(******************************************************************************)
(*   Copyright (c) 2019--2026 - Paulo Torrens <paulotorrens AT gnu DOT org>   *)
(******************************************************************************)

Require Import List.
Require Import Relations.
Require Import Equality.
Require Import Local.Prelude.
Require Import Local.Substitution.
Require Import Local.AbstractRewriting.
Require Import Local.Constructions.Calculus.
Require Import Local.Constructions.Conversion.
Require Import Local.Constructions.Cumulativity.
Require Import Local.Constructions.SortSystem.

Import ListNotations.

Section TypeSystem.

  Variant typing_judgement: Set :=
    | valid_env (g: env)
    | valid_subst (s: @substitution term) (g: env) (g: env)
    | typing (g: env) (e: term) (t: term).

  Variable R: typing_equivalence.

  Inductive infer: typing_judgement -> Prop :=
    (*
               |- G
      ----------------------
        G |- ISet : Type 0
    *)
    | typing_iset:
      forall g,
      infer (valid_env g) ->
      infer (typing g iset (type 0))

    (*
                   |- G
      ------------------------------
        G |- Type n : Type (1 + n)
    *)
    | typing_type:
      forall g n,
      infer (valid_env g) ->
      infer (typing g (type n) (type (1 + n)))

    (*
        |- G     (x: T) in G
      ------------------------
             G |- x : T
    *)
    | typing_var:
      forall (g: env) t n u,
      infer (valid_env g) ->
      item (decl_var t) g n ->
      u = lift (1 + n) 0 t ->
      infer (typing g (bound n) u)

    (*
        |- G     (x = e: T) in G
      ----------------------------
               G |- x : T
    *)
    | typing_ref:
      forall g e t n u,
      infer (valid_env g) ->
      item (decl_def e t) g n ->
      u = lift (1 + n) 0 t ->
      infer (typing g (bound n) u)

    (*
        G |- T : s     G, x: T |- U : s
      -----------------------------------
              G |- Pi x: T.U : s
    *)
    | typing_pi:
      forall g t u s,
      infer (typing g t (univ s)) ->
      infer (typing (decl_var t g) u (univ s)) ->
      infer (typing g (pi t u) (univ s))

    (*
        G |- T : s     G, x: T |- U : ISet
      --------------------------------------
              G |- Pi x: T.U : ISet
    *)
    | typing_forall:
      forall g t u s,
      infer (typing g t (univ s)) ->
      infer (typing (decl_var t g) u iset) ->
      infer (typing g (pi t u) iset)

    (*
            G, x: T |- e : U
      ----------------------------
        G |- \x: T.e : Pi x: T.U
    *)
    | typing_abs:
      forall g t e u,
      infer (typing (decl_var t g) e u) ->
      infer (typing g (abstraction t e) (pi t u))

    (*
        G |- f : Pi x: T.U     G |- e : T
      -------------------------------------
                G |- f e : U[e/x]
    *)
    | typing_app:
      forall g f e t u v,
      infer (typing g f (pi t u)) ->
      infer (typing g e t) ->
      v = subst e 0 u ->
      infer (typing g (application f e) v)

    (*
        G |- e : T     G, x = e: T |- f : U
      ---------------------------------------
          G |- let x = e: T in f : U[e/x]
    *)
    | typing_def:
      forall g e f t u v,
      infer (typing g e t) ->
      infer (typing (decl_def e t g) f u) ->
      v = subst e 0 u ->
      infer (typing g (definition e t f) v)

    (*
        G |- T : s     G, x: T |- U : s
      -----------------------------------
             G |- Sigma x: T.U : s
    *)
    | typing_sigma:
      forall g t u s,
      infer (typing g t (univ s)) ->
      infer (typing (decl_var t g) u (univ s)) ->
      infer (typing g (sigma t u) (univ s))

    (*
               G |- e : T     G |- f : U[e/x]
      ------------------------------------------------
        G |- (e, f) as (Sigma x: T.U) : Sigma x: T.U
    *)
    | typing_pair:
      (* Notice we require the typing annotation in the pair to keep the type
         unique; this is similar to how it's encoded in Coq and how it was done
         by Luo. The "x" used in the hypothesis would come from there. *)
      forall g e f t u,
      infer (typing g e t) ->
      infer (typing g f (subst e 0 u)) ->
      infer (typing g (pair e f (sigma t u)) (sigma t u))

    (*
        G |- e : Sigma x: T.U
      -------------------------
           G |- proj1 e : T
    *)
    | typing_proj1:
      forall g e t u,
      infer (typing g e (sigma t u)) ->
      infer (typing g (proj1 e) t)

    (*
           G |- e : Sigma x: T.U
      -------------------------------
        G |- proj2 e : U[proj1 e/x]
    *)
    | typing_proj2:
      forall g e t u,
      infer (typing g e (sigma t u)) ->
      infer (typing g (proj2 e) (subst (proj1 e) 0 u))

    (*
             |- G
      -------------------
        G |- bool: ISet
    *)
    | typing_bool:
      forall g,
      infer (valid_env g) ->
      infer (typing g boolean iset)

    (*
            |- G
      -----------------
        G |- tt: bool
    *)
    | typing_true:
      forall g,
      infer (valid_env g) ->
      infer (typing g bool_tt boolean)

    (*
            |- G
      -----------------
        G |- ff: bool
    *)
    | typing_false:
      forall g,
      infer (valid_env g) ->
      infer (typing g bool_ff boolean)

    (*
             G |- e : bool        G, x: bool |- T : s
          G |- f1 : T[true/x]     G |- f2 : T[false/x]
      ----------------------------------------------------
        G |- if e as x return T then f1 else f2 : T[e/x]
    *)
    | typing_if:
      forall g e t s f1 f2,
      infer (typing g e boolean) ->
      infer (typing (decl_var boolean g) t (univ s)) ->
      infer (typing g f1 (subst bool_tt 0 t)) ->
      infer (typing g f2 (subst bool_ff 0 t)) ->
      infer (typing g (bool_if e t f1 f2) (subst e 0 t))

    (*
        G |- e : T     G |- U : s     G |- T R U
      --------------------------------------------
                       G |- e : U
    *)
    | typing_conv:
      forall g e t u s,
      infer (typing g e t) ->
      infer (typing g u (univ s)) ->
      R g t u ->
      infer (typing g e u)

    (*
      --------
        |- .
    *)
    | valid_env_nil:
      infer (valid_env env_nil)

    (*
        G |- T : s
      --------------
        |- G, x: T
    *)
    | valid_env_var:
      forall g t s,
      infer (typing g t (univ s)) ->
      infer (valid_env (decl_var t g))

    (*
        G |- e : T     G |- T : s
      -----------------------------
            |- G, x = e: T

      TODO: can we remove the second hypothesis...?
    *)
    | valid_env_def:
      forall g e t s,
      infer (typing g e t) ->
      infer (typing g t (univ s)) ->
      infer (valid_env (decl_def e t g))

    (*
           |- G
      ----------------
        G |- ids : G
    *)
    | valid_subst_ids:
      forall g,
      infer (valid_env g) ->
      infer (valid_subst subst_ids g g)

    (*
             G |- T : s
      -----------------------
        G, x: T |- lift : G
    *)
    | valid_subst_lift_var:
      forall g t s,
      infer (typing g t (univ s)) ->
      infer (valid_subst (subst_lift 1) (decl_var t g) g)

    (*
        G |- e : T     G |- T : s
      -----------------------------
         G, x = e: T |- lift : G

      TODO: can we remove the second hypothesis...?
    *)
    | valid_subst_lift_def:
      forall g e t s,
      infer (typing g e t) ->
      infer (typing g t (univ s)) ->
      infer (valid_subst (subst_lift 1) (decl_def e t g) g)

    (*
        G2 |- f : G3     G1 |- g : G2
      ---------------------------------
             G1 |- (f o g) : G3
    *)
    | valid_subst_comp:
      forall g1 g2 g3 f g,
      infer (valid_subst f g2 g3) ->
      infer (valid_subst g g1 g2) ->
      infer (valid_subst (subst_comp  f g) g1 g3)

    (*
        G1 |- f : G2     G2 |- T : s     G1 |- e : T[f]
      ---------------------------------------------------
                G1 |- (e/x, f) : (G2, x: T)
    *)
    | valid_subst_cons_var:
      forall g1 g2 f t s e,
      infer (valid_subst f g1 g2) ->
      infer (typing g2 t (univ s)) ->
      infer (typing g1 e (inst f t)) ->
      infer (valid_subst (subst_cons e f) g1 (decl_var t g2))

    (*
        G1 |- f : G2     G2 |- T : s     G1 |- e : T[f]
      ---------------------------------------------------
                G1 |- (e/x, f) : (G2, x = e: T)
    *)
    | valid_subst_cons_def:
      forall g1 g2 f t s e,
      infer (valid_subst f g1 g2) ->
      infer (typing g2 t (univ s)) ->
      infer (typing g1 e (inst f t)) ->
      infer (valid_subst (subst_cons e f) g1 (decl_def e t g2)).

  Lemma typing_bound:
    forall g n d t u,
    infer (valid_env g) ->
    item d g n ->
    decl_type d = t ->
    u = lift (1 + n) 0 t ->
    infer (typing g (bound n) u).
  Proof.
    intros.
    destruct d.
    - simpl in H1; subst.
      now apply typing_var with t.
    - simpl in H1; subst.
      now apply typing_ref with e t.
  Qed.

  (* Coq term: [\X: Prop.\x: X.x]. *)
  Example polymorphic_id_term: term :=
    abstraction iset (abstraction (bound 0) (bound 0)).

  (* Coq term: [Pi X: Prop.X -> X]. *)
  Example polymorphic_id_type: term :=
    pi iset (pi (bound 0) (bound 1)).

  (* Let's check typeability. *)
  Local Goal
    infer (typing env_nil polymorphic_id_term polymorphic_id_type).
  Proof.
    repeat econstructor.
    (* Of course! *)
    now vm_compute.
  Qed.

  (* (* Are we safe with higher sigma types? *)
  Local Goal
    infer (typing [] (sigma iset (bound 0)) (type 0)).
  Proof.
    (* TODO: assert that this CAN'T live in iset! *)
    repeat econstructor.
    - now vm_compute.
    - now vm_compute.
  Qed. *)

End TypeSystem.

Definition lift_judgement (j: typing_judgement): typing_equivalence -> Prop :=
  fun R => infer R j.

Global Coercion lift_judgement: typing_judgement >-> Funclass.

Definition get_environment (j: typing_judgement): env :=
  match j with
  | valid_env g => g
  | valid_subst _ g _ => g
  | typing g _ _ => g
  end.

Lemma valid_env_infer:
  forall R j,
  infer R j ->
  valid_env (get_environment j) R.
Proof.
  (* TODO: since we changed the definition of env, which is no longer a list
     simply, we need to be a bit smarter here... but this is of course true
     nevertheless!

  (* Because the case for definitions doesn't have a subterm with the same
     environment, we need to slightly generalize the inductive hypothesis to
     say that every tail is valid instead. *)
  intros.
  change (get_environment j) with (skipn 0 (get_environment j)).
  generalize O.
  (* Now we can proceed... *)
  induction H; simpl in *; intros; auto.
  (* Case: definition. *)
  - (* Now the trick is to decrease a bit more from the hypothesis. *)
    apply IHinfer with (n := 1 + n).
  (* Case: empty env. *)
  - destruct n.
    + constructor.
    + constructor.
  (* Case: env var. *)
  - destruct n; simpl.
    + now apply valid_env_var with s.
    + apply IHinfer.
  (* Case: env def. *)
  - destruct n; simpl.
    + now apply valid_env_def with s.
    + (* Either one of the hypotheses work... *)
      apply IHinfer1.
  (* Case: subst cons (var). *)
  - destruct n; simpl.
    + now apply valid_env_var with s.
    + apply IHinfer.
  (* Case: subst cons (def). *)
  - destruct n; simpl.
    + now apply valid_env_def with s.
    + (* Either one of the hypotheses work... *)
      apply IHinfer1.
  *)
Admitted.

Lemma valid_env_typing:
  forall R g e t,
  typing g e t R ->
  valid_env g R.
Proof.
  intros.
  apply valid_env_infer in H.
  assumption.
Qed.

Lemma cumul_subset:
  forall R S,
  (forall g, inclusion (R g) (S g)) ->
  forall g e1 e2,
  cumul R g e1 e2 ->
  cumul S g e1 e2.
Proof.
  induction 2.
  - apply cumul_refl.
    now apply H.
  - now apply cumul_trans with e2.
  - apply cumul_iset.
  - now apply cumul_type.
  - now apply cumul_pi.
Qed.

Lemma infer_subset:
  forall R S,
  (forall g, inclusion (R g) (S g)) ->
  forall j,
  infer R j ->
  infer S j.
Proof.
  (* We simply reconstruct the proof tree, judgement by judgement. *)
  induction 2.
  (* Case: iset. *)
  - now apply typing_iset.
  (* Case: type. *)
  - now apply typing_type.
  (* Case: var. *)
  - now apply typing_var with t.
  (* Case: ref. *)
  - now apply typing_ref with e t.
  (* Case: pi_type. *)
  - now apply typing_pi.
  (* Case: pi_iset. *)
  - now apply typing_forall with s.
  (* Case: abstraction. *)
  - now apply typing_abs.
  (* Case: application. *)
  - now apply typing_app with t u.
  (* Case: definition. *)
  - now apply typing_def with u.
  (* Case: sigma_strong. *)
  - now apply typing_sigma.
  (* Case: pair. *)
  - now apply typing_pair.
  (* Case: projection 1. *)
  - now apply typing_proj1 with u.
  (* Case: projection 2. *)
  - now apply typing_proj2 with t.
  (* Case: bool. *)
  - now apply typing_bool.
  (* Case: true. *)
  - now apply typing_true.
  (* Case: false. *)
  - now apply typing_false.
  (* Case: if. *)
  - now apply typing_if with s.
  (* Case: conv. *)
  - (* The only difference in the structure is on the (CONV) rule, which will
       require us to show that [t] and [u] are still convertible under the new
       rule. *)
    apply typing_conv with t s.
    + assumption.
    + assumption.
    + now apply H.
  (* Case: empty env. *)
  - apply valid_env_nil.
  (* Case: env var. *)
  - now apply valid_env_var with s.
  (* Case: env def. *)
  - now apply valid_env_def with s.
  (* Case: id substitution. *)
  - now apply valid_subst_ids.
  (* Case: lift substitution (with var). *)
  - now apply valid_subst_lift_var with s.
  (* Case: lift substitution (with def). *)
  - now apply valid_subst_lift_def with s.
  (* Case: comp substitution. *)
  - now apply valid_subst_comp with g2.
  (* Case: cons substitution (var). *)
  - now apply valid_subst_cons_var with s.
  (* Case: cons substitution (def). *)
  - now apply valid_subst_cons_def with s.
Qed.

Conjecture subject_reduction:
  (* TODO: prove this later. TODO: generalize to other equivalences.

     Note to self: Coquand shows how to derive this from the model. *)
  forall g e t,
  typing g e t std ->
  forall f,
  rt(step g) e f ->
  typing g f t std.

(* We want to check that the beta-lift rule from ANF is type-preserving. This is
   a generalization of the sigma-1 and sigma-3 reduction rules from [...].

   TODO: move to its own file; test beta-flat et al. *)

Inductive cbv_eval_context: context -> Prop :=
  | cbv_eval_context_hole:
    cbv_eval_context context_hole
  | cbv_eval_context_app_left:
    forall h f,
    cbv_eval_context h ->
    cbv_eval_context (context_app_left h f)
  | cbv_eval_context_app_right:
    forall v h,
    value v ->
    cbv_eval_context h ->
    cbv_eval_context (context_app_right v h)
  (* TODO: remaining cases. *).

(* TODO: need I say anything? *)

Axiom context_lift: nat -> nat -> context -> context.

Axiom context_lift_simpl1:
  forall i k,
  context_lift i k context_hole = context_hole.

Axiom context_lift_simpl2:
  forall i k h f,
  context_lift i k (context_app_left h f) =
    context_app_left (context_lift i k h) (lift i k f).

Axiom context_lift_simpl3:
  forall i k e h,
  context_lift i k (context_app_right e h) =
    context_app_right (lift i k e) (context_lift i k h).

Lemma beta_lift:
  forall R h,
  cbv_eval_context h ->
  forall g t e f u,
  (* G |- E[(\x: t.e) f] : u *)
  typing g (h (application (abstraction t e) f)) u R ->
  (* G |- (\x: t.E[e]) f *)
  typing g (application (abstraction t (context_lift 1 0 h e)) f) u R.
Proof.
  induction 1; intros.
  - simpl.
    rewrite context_lift_simpl1; simpl.
    assumption.
  - rewrite context_lift_simpl2; simpl in H0 |- *.
    (* We need inversion on H0 for this... *)
    admit.
  - rewrite context_lift_simpl3; simpl in H0 |- *.
    (* We need inversion on H1 as well... *)
    admit.
Admitted.

(* -------------------------------------------------------------------------- *)

Lemma inst_univ_simpl:
  forall f s,
  inst f (univ s) = univ s.
Proof.
  intros.
  reflexivity.
Qed.

Lemma typing_uplift:
  forall f g1 g2 R,
  valid_subst f g2 g1 R ->
  forall t s1 s2,
  typing g1 t (univ s1) R ->
  typing g2 (inst f t) (univ s2) R ->
  valid_subst
    (subst_cons (var 0) (subst_comp f (subst_lift 1)))
    (decl_var (inst f t) g2) (decl_var t g1) R.
Proof.
  intros.
  apply valid_subst_cons_var with s1.
  - apply valid_subst_comp with g2.
    + assumption.
    + apply valid_subst_lift_var with s2.
      assumption.
  - assumption.
  - apply typing_var with (inst f t).
    + apply valid_env_var with s2.
      assumption.
    + constructor.
    + now sigma.
Qed.

Lemma typing_inst:
  forall R g1 e t,
  typing g1 e t R ->
  forall g2 f,
  valid_subst f g2 g1 R ->
  typing g2 (inst f e) (inst f t) R.
Proof.
  (* TODO: I believe the right approach here is to do induction by the SIZE of
     e[f], such that we can handle substitution composition properly... *)
  intros until 1.
  (* TODO: sigma!!! *)
  dependent induction H; intros.
  - admit.
  - admit.
  - clear IHinfer.
    rename t0 into t.
    generalize dependent n.
    generalize dependent t.
    clear H.
    dependent induction H1; intros.
    + clear IHinfer.
      sigma.
      apply typing_var with t.
      * assumption.
      * assumption.
      * now sigma.
    + clear IHinfer.
      change (bound n) with (var n).
      rename t0 into u; sigma.
      apply typing_var with u.
      * apply valid_env_var with s.
        assumption.
      * now constructor.
      * now sigma.
    + admit.
    + specialize (IHinfer1 _ _ _ eq_refl).
      specialize (IHinfer2 _ _ _ eq_refl).
      change (bound n) with (var n).
      rename f0 into f; sigma.
      (* Oh no... *)
      replace (inst (subst_comp f g) (var n)) with
        (inst g (inst f (var n))) by now sigma.
      specialize (IHinfer1 _ _ H0).
      (* Would having the inductive principle here help...? *)
      admit.
    + clear IHinfer2 IHinfer3.
      specialize (IHinfer1 _ _ _ eq_refl).
      destruct n.
      * change (bound 0) with (var 0).
        dependent destruction H0.
        now sigma.
      * change (bound (S n)) with (var (S n)).
        rename f0 into f, t0 into u.
        (* TODO: "by now sigma" fails in Coq 8.16! Why, tho? *)
        replace (inst (subst_cons e f) (lift (1 + S n) 0 u)) with
          (inst f (lift (S n) 0 u)) by admit.
        replace (inst (subst_cons e f) (var (S n))) with
          (inst f (var n)) by admit.
        apply IHinfer1.
        now dependent destruction H0.
    + (* Same as above, basically! *)
      clear IHinfer2 IHinfer3.
      specialize (IHinfer1 _ _ _ eq_refl).
      destruct n.
      * change (bound 0) with (var 0).
        dependent destruction H0.
      * change (bound (S n)) with (var (S n)).
        rename f0 into f, t0 into u.
        (* TODO: "by now sigma" fails in Coq 8.16! Why, tho? *)
        replace (inst (subst_cons e f) (lift (1 + S n) 0 u)) with
          (inst f (lift (S n) 0 u)) by admit.
        replace (inst (subst_cons e f) (var (S n))) with
          (inst f (var n)) by admit.
        apply IHinfer1.
        now dependent destruction H0.
  - admit.
  - rename t0 into t.
    specialize (IHinfer1 _ _ _ eq_refl).
    specialize (IHinfer2 _ _ _ eq_refl).
    change (inst f (pi t u)) with (pi (f 0 t) (f 1 u)).
    rewrite inst_univ_simpl.
    apply typing_pi.
    + sigma.
      change (univ s) with (inst f (univ s)).
      now apply IHinfer1.
    + sigma.
      (* This is an equality, sure. *)
      replace (inst (subst_upn 1 f) u) with
        (inst (subst_cons (var 0) (subst_comp f (subst_lift 1))) u) by admit.
      apply IHinfer2.
      apply typing_uplift with s s.
      * assumption.
      * assumption.
      * change (univ s) with (inst f (univ s)).
        now apply IHinfer1.
  - admit.
  - admit.
  - admit.
  - admit.
  - admit.
  - admit.
  - admit.
  - admit.
  - admit.
  - admit.
  - admit.
  - admit.
  - rename t0 into t, t into u.
    specialize (IHinfer1 _ _ _ eq_refl).
    specialize (IHinfer2 _ _ _ eq_refl).
    apply typing_conv with (inst f t) s.
    + now apply IHinfer1.
    + change (univ s) with (inst f (univ s)).
      now apply IHinfer2.
    + (* Cumulativity is stable under substitution! *)
      admit.
Admitted.

Lemma weakening:
  forall g e t R,
  typing g e t R ->
  forall d: decl,
  valid_env (d g) R ->
  typing (d g) (lift 1 0 e) (lift 1 0 t) R.
Proof.
  intros; sigma.
  apply typing_inst with g.
  - assumption.
  - destruct d.
    + dependent destruction H0.
      now apply valid_subst_lift_var with s.
    + dependent destruction H0.
      now apply valid_subst_lift_def with s.
Qed.

(* TODO: do we need this? Also, generalize to kind too...? *)

Lemma typing_hierarchy:
  forall n l,
  n < l ->
  forall g,
  valid_env g std ->
  forall t,
  typing g t (type n) std ->
  typing g t (type l) std.
Proof.
  intros.
  apply typing_conv with (type n) (type (1 + l)).
  - assumption.
  - now constructor.
  - now apply cumul_type.
Qed.
