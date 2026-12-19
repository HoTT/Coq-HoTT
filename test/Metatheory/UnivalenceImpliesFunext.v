From HoTT Require Import Basics.
From HoTT.Metatheory Require Import Core FunextVarieties UnivalenceImpliesFunext.

(** Note that only the codomain universe of [NaiveNondepFunext] is required to be univalent. *)
Succeed Definition test
  : Univalence_type@{j jplusone} -> NaiveNondepFunext@{i j max}
  := @Univalence_implies_FunextNondep@{j jplusone i max j max}.
