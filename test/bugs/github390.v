From HoTT Require Import Basics Pointed Homotopy.Suspension.

(** Check that [ispointed_susp] doesn't require just a [Set] *)
Succeed Definition test (A : Type) : IsPointed (Susp A) := _.
Succeed Definition test := @ispointed_susp Type.
Succeed Definition test := @ispointed_susp Set.

