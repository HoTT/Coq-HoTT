From HoTT Require Import Basics Types.
Require Import Diagrams.Cocone Diagrams.Diagram Diagrams.Sequence.
Require Import Homotopy.Join.Core.
Require Import Colimits.Colimit Colimits.Sequential.

Local Open Scope nat_scope.
Local Open Scope path_scope.

(** * Propositional truncation as a colimit. *)

(** In this file we give an alternative construction of the propositional truncation using colimits. This can serve as a metatheoretic justification that propositional truncations exist. *)

(** The sequence of increasing joins. *)
Definition Join_seq (A : Type) : Sequence.
Proof.
  srapply Build_Sequence.
  1: exact (iterated_join A).
  intros n.
  exact joinr.
Defined.

(** Propositional truncation can be defined as the colimit of this sequence. *)
Definition PropTrunc A : Type := Colimit (Join_seq A).

(** The constructor is given by the colimit constructor. *)
Definition ptr_in {A} : A -> PropTrunc A := colim (D:=Join_seq A) 0.

Definition PropTrunc_rec@{i j | } {A : Type@{i}} {P : Type@{j}} `{IsHProp P} (f : A -> P)
  : PropTrunc A -> P.
Proof.
  snapply Colimit_rec.
  snapply Build_Cocone.
  2: intros n m p x; apply path_ishprop.
  simple_induction n n IH.
  - exact f.
  - refine (Join_rec f IH _).
    intros a x; apply path_ishprop.
Defined.

(** Universal property of propositional truncation. *)
Definition equiv_proptrunc_rec `{Funext} (A P : Type) `{IsHProp P}
  : (PropTrunc A -> P) <~> (A -> P)
  := equiv_iff_hprop (fun g => g o ptr_in) PropTrunc_rec.

Definition contr_proptrunc_inhab {A : Type}
  : A -> Contr (PropTrunc A).
Proof.
  intro a.
  snapply contr_colim_seq_into_prop.
  - intros [].
    + exact a.
    + exact (joinl a).
  - intros n a'.
    exact (jglue a a').
Defined.

Instance ishprop_proptrunc (A : Type) : IsHProp (PropTrunc A).
Proof.
  napply hprop_allpath.
  intros x y; revert x.
  snrefine (let f:=_ in (Colimit_ind _ f _)); cbn.
  - simple_induction n n IH.
    + intros a.
      napply path_contr.
      napply contr_proptrunc_inhab.
      exact a.
    + snapply (Join_ind (B:=iterated_join A n)); cbn.
      * intros a.
        napply path_contr.
        napply contr_proptrunc_inhab.
        exact a.
      * intros z.
        exact (colimp (D:=Join_seq A) n n.+1 idpath@{Set} z @ IH z).
      * intros a x.
        napply path2_contr.
        napply contr_proptrunc_inhab.
        exact a.
  - intros n m r a; destruct r.
    transport_paths l; simpl.
    napply concat_V_pp.
Defined.
