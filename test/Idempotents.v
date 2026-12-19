From HoTT Require Import Types.Universe Idempotents.

(** Note that [Idempotent X], unlike [RetractOf X], lives in the same universe as [X], even if we demand that it contain the identity. *)
Succeed Definition test `{Univalence} (X : Type@{i})
  : (Idempotent X : Type@{i}) := idem_idmap X.

(** By contrast, [RetractOf X] does not live in the same universe as [X] if it is required to contain the identity retraction. *)
Fail Check (fun (X:Type@{i}) => (idmap_retractof X : (RetractOf X : Type@{i}))).

