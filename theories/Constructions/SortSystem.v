(******************************************************************************)
(*   Copyright (c) 2019--2026 - Paulo Torrens <paulotorrens AT gnu DOT org>   *)
(******************************************************************************)

Require Import Local.Prelude.
Require Import Local.Constructions.Calculus.
Require Import Local.Constructions.Cumulativity.

(*
Definition sort_of_product (s1: sort) (s2: sort) :=
  (* Impredicativity... *)
  if s2 (* is iset *) then
    iset
  else
    (* Otherwise, largest universe. *)
    match s1, s2 with
    | iset, _ => s2
    | _, iset => s1
    | type n, type m => type (max n m)
    end.
*)
