From HoTT.Basics Require Import Overture Tactics.
From HoTT.WildCat Require Import Core Opposite.

(** * Monomorphisms and Epimorphisms *)

(** ** Monomorphisms *)

Class Monic {A} `{Is1Cat A} {b c : A} (f : b $-> c)
  := ismonic : forall {a} (g h : a $-> b), f $o g $== f $o h -> g $== h.

Arguments ismonic {A}%_type_scope {IsGraph0 Is2Graph0 Is01Cat0 H b c} f {Monic a} g h _.

Section Monomorphisms.

  Context {A : Type} `{Is1Cat A}.

  #[export]
  Instance monic_id (P : A) : Monic (Id P).
  Proof.
    intros B b b' h.
    exact ((cat_idl _)^$ $@ h $@ cat_idl _).
  Defined.

  Definition monic_homotopic {P P'} (f g : P $-> P') `{!Monic f} (h : f $== g)
    : Monic g.
  Proof.
    intros Q x x' h'.
    apply (ismonic f).
    exact ((h $@R x) $@ h' $@ (h^$ $@R x')).
  Defined.

  #[export]
  Instance monic_compose {P P' P'' : A} (f : P $-> P') (g : P' $-> P'')
    `{!Monic f} `{!Monic g}
    : Monic (g $o f).
  Proof.
    intros Q x x' h.
    apply (ismonic f).
    apply (ismonic g).
    exact (cat_reassoc h).
  Defined.

  Definition monic_cancel {P P' P'' : A} (f : P $-> P') (g : P' $-> P'')
    `{!Monic (g $o f)}
    : Monic f.
  Proof.
    intros Q x x' h.
    rapply ismonic.
    exact (cat_reassoc_opp (g $@L h)).
  Defined.

  Definition Mono (P' P : A) := { m : P' $-> P & Monic m }.

  Definition hom_mono {P' P} (m : Mono P' P) := pr1 m : P' $-> P.
  Coercion hom_mono : Mono >-> Hom.

  #[export]
  Instance monic_mono {P' P} (m : Mono P' P) : Monic m := pr2 m.

  Definition id_mono P : Mono P P := (Id P; monic_id P).

End Monomorphisms.

Notation "P' $>-> P" := (Mono P' P) (at level 99).

(** ** Epimorphisms *)

(** Epimorphisms are monomorphisms in the opposite category: [Epic f] is definitionally equal to [Monic (A:=A^op) f], which lets us obtain all results about epimorphisms by duality below.  We nevertheless state the field of [Epic] in [A] itself, so that applying a proof of [Epic f] produces goals in [A] rather than in [A^op]. *)

Class Epic {A} `{Is1Cat A} {a b : A} (f : a $-> b)
  := isepic : forall {c} (g h : b $-> c), g $o f $== h $o f -> g $== h.

Arguments isepic {A}%_type_scope {IsGraph0 Is2Graph0 Is01Cat0 H a b} f {Epic c} g h _.

(** We register [monic_op_epic] and [epic_op_monic] via [Hint Extern] rather than [Instance] so that typeclass search only applies them when the category is syntactically of the form [_ ^op], avoiding a mutual loop when the category is an unresolved evar (cf. [isgraph_op] in [WildCat.Opposite]). *)

Definition monic_op_epic {A} `{Is1Cat A} {a b : A} (f : a $-> b) `{!Epic f}
  : Monic (A:=A^op) (b:=b) f
  := fun _ => isepic f.

#[export]
Hint Extern 0 (@Monic _^op _ _ _ _ _ _ _) => apply @monic_op_epic : typeclass_instances.

Definition epic_op_monic {A} `{Is1Cat A} {a b : A} (f : a $-> b) `{!Monic f}
  : Epic (A:=A^op) (a:=b) f
  := fun _ => ismonic f.

#[export]
Hint Extern 0 (@Epic _^op _ _ _ _ _ _ _) => apply @epic_op_monic : typeclass_instances.

Section Epimorphisms.

  Context {A : Type} `{Is1Cat A}.

  #[export]
  Instance epic_id (P : A) : Epic (Id P)
    := monic_id (A:=A^op) P.

  Definition epic_homotopic {P P'} (f g : P $-> P') `{!Epic f} (h : f $== g)
    : Epic g
    := monic_homotopic (A:=A^op) (P:=P') (P':=P) f g h.

  #[export]
  Instance epic_compose {P P' P'' : A} (f : P $-> P') (g : P' $-> P'')
    `{!Epic f} `{!Epic g}
    : Epic (g $o f)
    := monic_compose (A:=A^op) (P:=P'') g f.

  Definition epic_cancel {P P' P'' : A} (f : P $-> P') (g : P' $-> P'')
    `{!Epic (g $o f)}
    : Epic g
    := monic_cancel (A:=A^op) (P:=P'') g f.

  (** [Epi P' P] is definitionally equal to [Mono (A:=A^op) P P'].  However, we define [Epi P' P] and its projections directly in [A] so that goals and unfolded terms stay in [A] rather than [A^op]. *)
  Definition Epi (P' P : A) := { e : P' $-> P & Epic e }.

  Definition hom_epi {P' P} (e : Epi P' P) := pr1 e : P' $-> P.
  Coercion hom_epi : Epi >-> Hom.

  #[export]
  Instance epic_epi {P' P} (e : Epi P' P) : Epic e := pr2 e.

  Definition id_epi P : Epi P P := id_mono (A:=A^op) P.

End Epimorphisms.

Notation "P' $->> P" := (Epi P' P) (at level 99).
