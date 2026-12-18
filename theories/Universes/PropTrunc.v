From HoTT Require Import Basics Types.
Require Import Diagrams.Cocone Diagrams.Diagram Diagrams.Sequence.
Require Import Homotopy.Join.Core Homotopy.Join.Fiberwise.
Require Import Colimits.Colimit Colimits.Colimit_Sigma Colimits.Sequential Colimits.Pushout.
Require Import HFiber Factorization Modalities.ReflectiveSubuniverse Modalities.Modality.
Require Import Truncations.Core Universes.Smallness.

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
  snapply contr_colim_seq_const.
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

(** * Smallness of homotopy images *)

(** Universes used here:
    i: the "small" types.
    j: the "large" types.
    m: max(i,j), where the image lives
    k: max(i+1,j), only needed for technical reasons to state [IsLocallySmall]
*)
Definition issmall_himage@{i j m k | i <= m, j <= m, i < k, j <= k}
  {A : Type@{i}} {X : Type@{j}} (f : A -> X)
  (ls : IsLocallySmall@{i j k} 1 X)
  : IsSmall@{i m} {x : X & Trunc@{m} (-1) (hfiber f x)}.
Proof.
  (* TODO: proof needs some work *)
  napply issmall_equiv_issmall.
  - nrefine (_ oE (equiv_sigma_colimit (fun x => Join_seq@{m} (hfiber f x)))^-1).
    apply equiv_functor_sigma_id; intro x.
    exact (equiv_iff_hprop (PropTrunc_rec tr) (Trunc_rec ptr_in)).
  - napply issmall_seq_colimit.
    pose (s0 := Build_IsSmall A (equiv_fibration_replacement@{i j m} f)).
    simple_induction n n IHn.
    1: exact s0.
    cbn in ls.
    exact (issmall_equiv_issmall (equiv_sigma_join _ _)^-1 _).
Defined.

(** Use the small representative of the homotopy image for the join factorization. *)
Section JoinConstruction.
  Universes i j m k.
  Constraint i <= m, j <= m, i < k, j <= k.
  Context {X : Type@{i}} {Y : Type@{j}} (f : X -> Y)
          (ls : IsLocallySmall@{i j k} 1 Y).

  Local Instance jc_small@{|} : IsSmall@{i m} (himage@{i j m m m} f) := issmall_himage@{i j m k} f ls.

  Definition jc_image@{|} : Type@{i} := smalltype (himage f).

  Definition jc_equiv@{|} : jc_image <~> himage f := equiv_smalltype (himage f).

  Definition jc_factor1@{|} : X -> jc_image
    := jc_equiv^-1 o factor1 (himage f).

  Definition jc_factor2@{|} : jc_image -> Y
    := factor2 (himage f) o jc_equiv.

  Definition jc_factors@{|} : jc_factor2 o jc_factor1 == f
    := fun x =>
      ap (factor2 (himage f)) (eisretr jc_equiv (factor1 (himage f) x))
         @ fact_factors (himage f) x.

  #[export] Instance jc_factor1_issurj@{s | i <= s}
    : IsSurjection@{s} jc_factor1
    := conn_map_compose (Tr@{m} (-1)) (factor1 (himage f)) jc_equiv^-1.

  #[export] Instance jc_factor2_isemb@{e | i <= e, j <= e}
    : IsEmbedding@{i j e} jc_factor2
    := mapinO_compose (O := Tr (-1)) jc_equiv (factor2 (himage f)) (H0 := mapinO_pr1 _).
End JoinConstruction.
