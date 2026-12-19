From HoTT.Metatheory Require Import FunextVarieties. 

(** Checking the universes of FunextVarieties.v *)

Succeed Definition test := @NaiveFunext@{i j max}.
Succeed Definition test := @NaiveNondepFunext@{i j max}.
Succeed Definition test := @WeakFunext@{i j max}.
