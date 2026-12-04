module

public import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Heterogeneous Point-Free Relation Algebras, Residuals, Coreflexives, and Symmetric Divisions

This module develops the axiomatic foundations of heterogeneous point-free relation algebras over a
family of relation types `Rel : Obj → Obj → Type v` whose hom-sets carry complete distributive
lattice structures. Each hom-lattice is equipped with identity relations `relId`, associative
relational composition `relComp`, involutive monotone contravariant converse `relConv`, right and
left residuals (factors) `relUnder` and `relOver` governed by Galois connections with composition,
and Dedekind's modularity law.

From these axioms we derive the order-isomorphism and complete-lattice preservation calculus of
relational converse, the dual Dedekind modularity law, Galois connections and colimit preservation
of relational composition, cancellation, preorder, monotonicity, conversion, and associativity laws
for residuals, the algebra of coreflexive homogeneous relations (`IsCoreflexive`), and the
equivalence-relation and self-absorption calculus of symmetric right and left divisions
(`symmUnder` and `symmOver`).

## Main declarations

- `PaperLib.Order.RelationAlgebra.RelAlgebra`: heterogeneous point-free relation algebra
  typeclass with operations `PaperLib.Order.RelationAlgebra.relId`,
  `PaperLib.Order.RelationAlgebra.relComp`, `PaperLib.Order.RelationAlgebra.relConv`,
  `PaperLib.Order.RelationAlgebra.relUnder`, and `PaperLib.Order.RelationAlgebra.relOver`.
- `PaperLib.Order.RelationAlgebra.relConvOrderIso`, `PaperLib.Order.RelationAlgebra.relConv_relId`,
  `PaperLib.Order.RelationAlgebra.relComp_inf_le_right`: converse as an order isomorphism
  `Rel A B ≃o Rel B A`, invariance of identity relations under converse, and the right-hand
  Dedekind modularity law.
- `PaperLib.Order.RelationAlgebra.galoisConnection_relComp_left`,
  `PaperLib.Order.RelationAlgebra.galoisConnection_relComp_right`,
  `PaperLib.Order.RelationAlgebra.relComp_sSup`, `PaperLib.Order.RelationAlgebra.sSup_relComp`,
  `PaperLib.Order.RelationAlgebra.relConv_relUnder`,
  `PaperLib.Order.RelationAlgebra.relConv_relOver`,
  `PaperLib.Order.RelationAlgebra.relOver_relUnder_assoc`: Galois connections for composition
  and residuals, join preservation, residual conversion, and residual associativity.
- `PaperLib.Order.RelationAlgebra.IsCoreflexive`,
  `PaperLib.Order.RelationAlgebra.IsCoreflexive.relConv_eq`,
  `PaperLib.Order.RelationAlgebra.IsCoreflexive.relComp_eq_inf`,
  `PaperLib.Order.RelationAlgebra.IsCoreflexive.relComp_self`,
  `PaperLib.Order.RelationAlgebra.IsCoreflexive.relComp_comm`: coreflexive relations
  $p \le \mathbb{I}_A$ and their symmetry, idempotence, meet-coincidence, and commutativity laws.
- `PaperLib.Order.RelationAlgebra.symmUnder`, `PaperLib.Order.RelationAlgebra.symmOver`,
  `PaperLib.Order.RelationAlgebra.le_symmUnder_iff`,
  `PaperLib.Order.RelationAlgebra.le_symmOver_iff`,
  `PaperLib.Order.RelationAlgebra.relComp_symmUnder_self`,
  `PaperLib.Order.RelationAlgebra.symmOver_self_relComp`: symmetric right and left divisions and
  their equivalence-relation and self-absorption properties.

## References

* Alfred Tarski, *On the calculus of relations*, Journal of Symbolic Logic 6(3) (1941), 73–89,
  `doi:10.2307/2268577`.
* Gunther Schmidt and Thomas Ströhlein, *Relations and Graphs: Discrete Mathematics for Computer
  Scientists*, Springer, 1993, `doi:10.1007/978-3-642-77968-8`, ISBN `3-540-56254-0`.
* Roger D. Maddux, *Relation Algebras*, Studies in Logic and the Foundations of Mathematics,
  Vol. 150, Elsevier, 2006, `doi:10.1016/s0049-237x(06)x8020-5`.
-/

namespace PaperLib.Order.RelationAlgebra

public section

universe u v w

/-! ### Axioms of Heterogeneous Point-Free Relation Algebras -/

/-- A heterogeneous point-free relation algebra over a family `Rel : Obj → Obj → Type v` of
complete distributive hom-lattices, equipped with identity relations `relId`, relational
composition `relComp`, converse `relConv`, right residual `relUnder` ($R \backslash S$), and left
residual `relOver` ($R / S$), satisfying category laws, residual Galois connections, involutive
contravariant converse laws, and Dedekind's modularity law. -/
class RelAlgebra {Obj : Type u} (Rel : Obj → Obj → Type v)
    [∀ A B, CompleteDistribLattice (Rel A B)] where
  /-- Identity relation $\mathbb{I}_A$ on object `A`. -/
  relId (A : Obj) : Rel A A
  /-- Relational composition $R \circ S$. -/
  relComp {A B C : Obj} : Rel A B → Rel B C → Rel A C
  /-- Relational converse $R^\smile$. -/
  relConv {A B : Obj} : Rel A B → Rel B A
  /-- Right residual (under) $R \backslash S$. -/
  relUnder {A B C : Obj} : Rel A B → Rel A C → Rel B C
  /-- Left residual (over) $R / S$. -/
  relOver {A B C : Obj} : Rel A B → Rel C B → Rel A C
  /-- Associativity of relational composition. -/
  relComp_assoc {A B C D : Obj} (R : Rel A B) (S : Rel B C) (T : Rel C D) :
    relComp (relComp R S) T = relComp R (relComp S T)
  /-- Left identity law $\mathbb{I}_A \circ R = R$. -/
  relId_relComp {A B : Obj} (R : Rel A B) : relComp (relId A) R = R
  /-- Right identity law $R \circ \mathbb{I}_B = R$. -/
  relComp_relId {A B : Obj} (R : Rel A B) : relComp R (relId B) = R
  /-- Galois connection for the right residual: $T \le R \backslash S \iff R \circ T \le S$. -/
  le_relUnder_iff {A B C : Obj} {R : Rel A B} {S : Rel A C} {T : Rel B C} :
    T ≤ relUnder R S ↔ relComp R T ≤ S
  /-- Galois connection for the left residual: $T \le R / S \iff T \circ S \le R$. -/
  le_relOver_iff {A B C : Obj} {R : Rel A B} {S : Rel C B} {T : Rel A C} :
    T ≤ relOver R S ↔ relComp T S ≤ R
  /-- Involutive law $(R^\smile)^\smile = R$. -/
  relConv_relConv {A B : Obj} (R : Rel A B) : relConv (relConv R) = R
  /-- Monotonicity of relational converse. -/
  relConv_mono {A B : Obj} {R S : Rel A B} : R ≤ S → relConv R ≤ relConv S
  /-- Contravariance of converse over composition:
  $(R \circ S)^\smile = S^\smile \circ R^\smile$. -/
  relConv_relComp {A B C : Obj} (R : Rel A B) (S : Rel B C) :
    relConv (relComp R S) = relComp (relConv S) (relConv R)
  /-- Dedekind's modularity law:
  $(R \circ S) \sqcap T \le R \circ (S \sqcap (R^\smile \circ T))$. -/
  relComp_inf_le {A B C : Obj} (R : Rel A B) (S : Rel B C) (T : Rel A C) :
    relComp R S ⊓ T ≤ relComp R (S ⊓ relComp (relConv R) T)

export RelAlgebra (relId relComp relConv relUnder relOver relComp_assoc relId_relComp
  relComp_relId le_relUnder_iff le_relOver_iff relConv_relConv relConv_mono relConv_relComp
  relComp_inf_le)

attribute [simp, grind =] relId_relComp relComp_relId relConv_relConv relConv_relComp
attribute [gcongr] relConv_mono

/-! ### Converse and Dedekind Calculus -/

section ConverseDedekind

variable {Obj : Type u} {Rel : Obj → Obj → Type v}
  [∀ A B, CompleteDistribLattice (Rel A B)] [RelAlgebra Rel]

/-- Relational converse reflects and preserves the order: $R^\smile \le S^\smile \iff R \le S$. -/
@[simp, grind =]
theorem relConv_le_relConv_iff {A B : Obj} {R S : Rel A B} :
    relConv R ≤ relConv S ↔ R ≤ S :=
  ⟨fun h ↦ by simpa only [relConv_relConv] using relConv_mono h, relConv_mono⟩

/-- Adjoint-style order rule for relational converse on the left:
$R^\smile \le S \iff R \le S^\smile$. -/
theorem relConv_le_iff {A B : Obj} {R : Rel A B} {S : Rel B A} :
    relConv R ≤ S ↔ R ≤ relConv S := by
  rw [← relConv_le_relConv_iff, relConv_relConv]

/-- Adjoint-style order rule for relational converse on the right:
$R \le S^\smile \iff R^\smile \le S$. -/
theorem le_relConv_iff {A B : Obj} {R : Rel B A} {S : Rel A B} :
    R ≤ relConv S ↔ relConv R ≤ S :=
  relConv_le_iff.symm

/-- Relational converse is injective: $R^\smile = S^\smile \iff R = S$. -/
@[simp, grind =]
theorem relConv_inj {A B : Obj} {R S : Rel A B} :
    relConv R = relConv S ↔ R = S :=
  ⟨fun h ↦ by simpa only [relConv_relConv] using congrArg relConv h, congrArg relConv⟩

/-- Moving relational converse across an equality: $R^\smile = S \iff R = S^\smile$. -/
theorem relConv_eq_iff_eq_relConv {A B : Obj} {R : Rel A B} {S : Rel B A} :
    relConv R = S ↔ R = relConv S :=
  ⟨fun h ↦ by rw [← h, relConv_relConv], fun h ↦ by rw [h, relConv_relConv]⟩

end ConverseDedekind

section ConverseOrderIso

variable {Obj : Type u} (Rel : Obj → Obj → Type v)
  [∀ A B, CompleteDistribLattice (Rel A B)] [RelAlgebra Rel]

/-- Relational converse packaged as an order isomorphism `Rel A B ≃o Rel B A`. -/
@[expose]
def relConvOrderIso (A B : Obj) : Rel A B ≃o Rel B A where
  toFun := relConv
  invFun := relConv
  left_inv := relConv_relConv
  right_inv := relConv_relConv
  map_rel_iff' := relConv_le_relConv_iff

/-- Definitional unfolding of `relConvOrderIso`. -/
theorem relConvOrderIso_def (A B : Obj) :
    relConvOrderIso Rel A B =
      { toFun := relConv
        invFun := relConv
        left_inv := relConv_relConv
        right_inv := relConv_relConv
        map_rel_iff' := relConv_le_relConv_iff } :=
  rfl

end ConverseOrderIso

section ConverseLattice

variable {Obj : Type u} {Rel : Obj → Obj → Type v}
  [∀ A B, CompleteDistribLattice (Rel A B)] [RelAlgebra Rel]

/-- Evaluation of `relConvOrderIso` on a relation `R`. -/
@[simp, grind =]
theorem relConvOrderIso_apply {A B : Obj} (R : Rel A B) :
    relConvOrderIso Rel A B R = relConv R :=
  rfl

/-- Evaluation of the inverse `(relConvOrderIso Rel A B).symm` on a relation `R`. -/
@[simp, grind =]
theorem relConvOrderIso_symm_apply {A B : Obj} (R : Rel B A) :
    (relConvOrderIso Rel A B).symm R = relConv R :=
  rfl

/-- Relational converse fixes every identity relation: $(\mathbb{I}_A)^\smile = \mathbb{I}_A$. -/
@[simp, grind =]
theorem relConv_relId (A : Obj) : relConv (relId (Rel := Rel) A) = relId A := by
  calc
    relConv (relId (Rel := Rel) A)
      = relComp (relId A) (relConv (relId A)) := (relId_relComp _).symm
    _ = relComp (relConv (relConv (relId A))) (relConv (relId A)) := by rw [relConv_relConv]
    _ = relConv (relComp (relId A) (relConv (relId A))) := (relConv_relComp _ _).symm
    _ = relId A := by rw [relId_relComp, relConv_relConv]

/-- Relational converse preserves the bottom relation: $\bot^\smile = \bot$. -/
@[simp, grind =]
theorem relConv_bot {A B : Obj} : relConv (⊥ : Rel A B) = ⊥ :=
  (relConvOrderIso Rel A B).map_bot

/-- Relational converse preserves the top relation: $\top^\smile = \top$. -/
@[simp, grind =]
theorem relConv_top {A B : Obj} : relConv (⊤ : Rel A B) = ⊤ :=
  (relConvOrderIso Rel A B).map_top

/-- Relational converse distributes over binary joins:
$(R \sqcup S)^\smile = R^\smile \sqcup S^\smile$. -/
@[simp, grind =]
theorem relConv_sup {A B : Obj} (R S : Rel A B) :
    relConv (R ⊔ S) = relConv R ⊔ relConv S :=
  (relConvOrderIso Rel A B).map_sup R S

/-- Relational converse distributes over binary meets:
$(R \sqcap S)^\smile = R^\smile \sqcap S^\smile$. -/
@[simp, grind =]
theorem relConv_inf {A B : Obj} (R S : Rel A B) :
    relConv (R ⊓ S) = relConv R ⊓ relConv S :=
  (relConvOrderIso Rel A B).map_inf R S

/-- Relational converse preserves arbitrary suprema `sSup`. -/
theorem relConv_sSup {A B : Obj} (s : Set (Rel A B)) :
    relConv (sSup s) = ⨆ R ∈ s, relConv R :=
  (relConvOrderIso Rel A B).map_sSup s

/-- Relational converse preserves arbitrary infima `sInf`. -/
theorem relConv_sInf {A B : Obj} (s : Set (Rel A B)) :
    relConv (sInf s) = ⨅ R ∈ s, relConv R :=
  (relConvOrderIso Rel A B).map_sInf s

/-- Relational converse preserves indexed suprema `iSup`. -/
theorem relConv_iSup {ι : Sort w} {A B : Obj} (f : ι → Rel A B) :
    relConv (⨆ i, f i) = ⨆ i, relConv (f i) :=
  (relConvOrderIso Rel A B).map_iSup f

/-- Relational converse preserves indexed infima `iInf`. -/
theorem relConv_iInf {ι : Sort w} {A B : Obj} (f : ι → Rel A B) :
    relConv (⨅ i, f i) = ⨅ i, relConv (f i) :=
  (relConvOrderIso Rel A B).map_iInf f

/-- A converse equals $\bot$ if and only if the relation itself equals $\bot$. -/
@[simp, grind =]
theorem relConv_eq_bot_iff {A B : Obj} {R : Rel A B} :
    relConv R = ⊥ ↔ R = ⊥ := by
  rw [← relConv_bot, relConv_inj]

/-- Right-hand (dual) Dedekind modularity law:
$(S \circ R) \sqcap T \le (S \sqcap (T \circ R^\smile)) \circ R$. -/
theorem relComp_inf_le_right {A B C : Obj} (S : Rel A B) (R : Rel B C) (T : Rel A C) :
    relComp S R ⊓ T ≤ relComp (S ⊓ relComp T (relConv R)) R := by
  rw [← relConv_le_relConv_iff, relConv_inf, relConv_relComp, relConv_relComp, relConv_inf,
    relConv_relComp, relConv_relConv]
  simpa only [relConv_relConv] using relComp_inf_le (relConv R) (relConv S) (relConv T)

end ConverseLattice

/-! ### Galois Connections, Colimit Preservation, and Residual Calculus -/

section ResidualCalculus

variable {Obj : Type u} {Rel : Obj → Obj → Type v}
  [∀ A B, CompleteDistribLattice (Rel A B)] [RelAlgebra Rel]

/-- Left relational composition by `R` and right residuation `relUnder R` form a Galois
connection between `Rel B C` and `Rel A C`. -/
theorem galoisConnection_relComp_left {A B C : Obj} (R : Rel A B) :
    GaloisConnection (fun T : Rel B C ↦ relComp R T) (fun S : Rel A C ↦ relUnder R S) :=
  fun _ _ ↦ le_relUnder_iff.symm

/-- Right relational composition by `S` and left residuation `(relOver · S)` form a Galois
connection between `Rel A B` and `Rel A C`. -/
theorem galoisConnection_relComp_right {A B C : Obj} (S : Rel B C) :
    GaloisConnection (fun T : Rel A B ↦ relComp T S) (fun R : Rel A C ↦ relOver R S) :=
  fun _ _ ↦ le_relOver_iff.symm

/-- Relational composition is monotone in its left argument. -/
theorem relComp_mono_left {A B C : Obj} {R₁ R₂ : Rel A B} (h : R₁ ≤ R₂) (S : Rel B C) :
    relComp R₁ S ≤ relComp R₂ S :=
  (galoisConnection_relComp_right S).monotone_l h

/-- Relational composition is monotone in its right argument. -/
theorem relComp_mono_right {A B C : Obj} (R : Rel A B) {S₁ S₂ : Rel B C} (h : S₁ ≤ S₂) :
    relComp R S₁ ≤ relComp R S₂ :=
  (galoisConnection_relComp_left R).monotone_l h

/-- Relational composition is monotone in both arguments. -/
@[gcongr]
theorem relComp_mono {A B C : Obj} {R₁ R₂ : Rel A B} {S₁ S₂ : Rel B C}
    (hR : R₁ ≤ R₂) (hS : S₁ ≤ S₂) : relComp R₁ S₁ ≤ relComp R₂ S₂ :=
  (relComp_mono_left hR S₁).trans (relComp_mono_right R₂ hS)

/-- Left zero law for relational composition: $\bot \circ R = \bot$. -/
@[simp, grind =]
theorem bot_relComp {A B C : Obj} (R : Rel B C) :
    relComp (⊥ : Rel A B) R = ⊥ :=
  (galoisConnection_relComp_right R).l_bot

/-- Right zero law for relational composition: $R \circ \bot = \bot$. -/
@[simp, grind =]
theorem relComp_bot {A B C : Obj} (R : Rel A B) :
    relComp R (⊥ : Rel B C) = ⊥ :=
  (galoisConnection_relComp_left R).l_bot

/-- Left relational composition distributes over binary joins:
$R \circ (S \sqcup T) = (R \circ S) \sqcup (R \circ T)$. -/
theorem relComp_sup {A B C : Obj} (R : Rel A B) (S T : Rel B C) :
    relComp R (S ⊔ T) = relComp R S ⊔ relComp R T :=
  (galoisConnection_relComp_left R).l_sup

/-- Right relational composition distributes over binary joins:
$(R \sqcup S) \circ T = (R \circ T) \sqcup (S \circ T)$. -/
theorem sup_relComp {A B C : Obj} (R S : Rel A B) (T : Rel B C) :
    relComp (R ⊔ S) T = relComp R T ⊔ relComp S T :=
  (galoisConnection_relComp_right T).l_sup

/-- Left relational composition preserves arbitrary suprema `sSup`. -/
theorem relComp_sSup {A B C : Obj} (R : Rel A B) (s : Set (Rel B C)) :
    relComp R (sSup s) = ⨆ S ∈ s, relComp R S :=
  (galoisConnection_relComp_left R).l_sSup

/-- Right relational composition preserves arbitrary suprema `sSup`. -/
theorem sSup_relComp {A B C : Obj} (s : Set (Rel A B)) (T : Rel B C) :
    relComp (sSup s) T = ⨆ R ∈ s, relComp R T :=
  (galoisConnection_relComp_right T).l_sSup

/-- Left relational composition preserves indexed suprema `iSup`. -/
theorem relComp_iSup {ι : Sort w} {A B C : Obj} (R : Rel A B) (f : ι → Rel B C) :
    relComp R (⨆ i, f i) = ⨆ i, relComp R (f i) :=
  (galoisConnection_relComp_left R).l_iSup

/-- Right relational composition preserves indexed suprema `iSup`. -/
theorem iSup_relComp {ι : Sort w} {A B C : Obj} (f : ι → Rel A B) (T : Rel B C) :
    relComp (⨆ i, f i) T = ⨆ i, relComp (f i) T :=
  (galoisConnection_relComp_right T).l_iSup

/-- Right residual factor cancellation (counit): $R \circ (R \backslash S) \le S$. -/
theorem relComp_relUnder_le {A B C : Obj} (R : Rel A B) (S : Rel A C) :
    relComp R (relUnder R S) ≤ S :=
  le_relUnder_iff.mp le_rfl

/-- Left residual factor cancellation (counit): $(R / S) \circ S \le R$. -/
theorem relOver_relComp_le {A B C : Obj} (R : Rel A B) (S : Rel C B) :
    relComp (relOver R S) S ≤ R :=
  le_relOver_iff.mp le_rfl

/-- Unit inequality for the right residual: $T \le R \backslash (R \circ T)$. -/
theorem le_relUnder_relComp {A B C : Obj} (R : Rel A B) (T : Rel B C) :
    T ≤ relUnder R (relComp R T) :=
  le_relUnder_iff.mpr le_rfl

/-- Unit inequality for the left residual: $T \le (T \circ S) / S$. -/
theorem le_relOver_relComp {A B C : Obj} (T : Rel A C) (S : Rel C B) :
    T ≤ relOver (relComp T S) S :=
  le_relOver_iff.mpr le_rfl

/-- Reflexivity of the right self-residual preorder: $\mathbb{I}_B \le R \backslash R$. -/
theorem relId_le_relUnder_self {A B : Obj} (R : Rel A B) :
    relId B ≤ relUnder R R :=
  le_relUnder_iff.mpr (relComp_relId R).le

/-- Reflexivity of the left self-residual preorder: $\mathbb{I}_A \le R / R$. -/
theorem relId_le_relOver_self {A B : Obj} (R : Rel A B) :
    relId A ≤ relOver R R :=
  le_relOver_iff.mpr (relId_relComp R).le

/-- Transitivity of the right self-residual preorder:
$(R \backslash R) \circ (R \backslash R) \le R \backslash R$. -/
theorem relUnder_self_relComp_le {A B : Obj} (R : Rel A B) :
    relComp (relUnder R R) (relUnder R R) ≤ relUnder R R := by
  rw [le_relUnder_iff, ← relComp_assoc]
  exact (relComp_mono_left (relComp_relUnder_le R R) (relUnder R R)).trans
    (relComp_relUnder_le R R)

/-- Transitivity of the left self-residual preorder: $(R / R) \circ (R / R) \le R / R$. -/
theorem relOver_self_relComp_le {A B : Obj} (R : Rel A B) :
    relComp (relOver R R) (relOver R R) ≤ relOver R R := by
  rw [le_relOver_iff, relComp_assoc]
  exact (relComp_mono_right (relOver R R) (relOver_relComp_le R R)).trans
    (relOver_relComp_le R R)

/-- Idempotence of the right self-residual under composition:
$(R \backslash R) \circ (R \backslash R) = R \backslash R$. -/
@[simp, grind =]
theorem relUnder_self_relComp_self {A B : Obj} (R : Rel A B) :
    relComp (relUnder R R) (relUnder R R) = relUnder R R :=
  le_antisymm (relUnder_self_relComp_le R)
    (by
      simpa only [relId_relComp] using
        relComp_mono_left (relId_le_relUnder_self R) (relUnder R R))

/-- Idempotence of the left self-residual under composition:
$(R / R) \circ (R / R) = R / R$. -/
@[simp, grind =]
theorem relOver_self_relComp_self {A B : Obj} (R : Rel A B) :
    relComp (relOver R R) (relOver R R) = relOver R R :=
  le_antisymm (relOver_self_relComp_le R)
    (by
      simpa only [relId_relComp] using
        relComp_mono_left (relId_le_relOver_self R) (relOver R R))

/-- Right self-absorption of a relation by its right self-residual:
$R \circ (R \backslash R) = R$. -/
@[simp, grind =]
theorem relComp_relUnder_self {A B : Obj} (R : Rel A B) :
    relComp R (relUnder R R) = R :=
  le_antisymm (relComp_relUnder_le R R)
    (by simpa only [relComp_relId] using relComp_mono_right R (relId_le_relUnder_self R))

/-- Left self-absorption of a relation by its left self-residual:
$(R / R) \circ R = R$. -/
@[simp, grind =]
theorem relOver_self_relComp {A B : Obj} (R : Rel A B) :
    relComp (relOver R R) R = R :=
  le_antisymm (relOver_relComp_le R R)
    (by simpa only [relId_relComp] using relComp_mono_left (relId_le_relOver_self R) R)

/-- Right residuation is monotone in its right (numerator) argument. -/
@[gcongr]
theorem relUnder_mono_right {A B C : Obj} (R : Rel A B) {S₁ S₂ : Rel A C} (h : S₁ ≤ S₂) :
    relUnder R S₁ ≤ relUnder R S₂ :=
  (galoisConnection_relComp_left R).monotone_u h

/-- Right residuation is antitone in its left (denominator) argument. -/
@[gcongr]
theorem relUnder_anti_left {A B C : Obj} {R₁ R₂ : Rel A B} (h : R₁ ≤ R₂) (S : Rel A C) :
    relUnder R₂ S ≤ relUnder R₁ S :=
  le_relUnder_iff.mpr ((relComp_mono_left h (relUnder R₂ S)).trans (relComp_relUnder_le R₂ S))

/-- Left residuation is monotone in its left (numerator) argument. -/
@[gcongr]
theorem relOver_mono_left {A B C : Obj} {R₁ R₂ : Rel A B} (h : R₁ ≤ R₂) (S : Rel C B) :
    relOver R₁ S ≤ relOver R₂ S :=
  (galoisConnection_relComp_right S).monotone_u h

/-- Left residuation is antitone in its right (denominator) argument. -/
@[gcongr]
theorem relOver_anti_right {A B C : Obj} (R : Rel A B) {S₁ S₂ : Rel C B} (h : S₁ ≤ S₂) :
    relOver R S₂ ≤ relOver R S₁ :=
  le_relOver_iff.mpr ((relComp_mono_right (relOver R S₂) h).trans (relOver_relComp_le R S₂))

/-- Right residuation preserves binary meets in its right argument:
$R \backslash (S_1 \sqcap S_2) = (R \backslash S_1) \sqcap (R \backslash S_2)$. -/
theorem relUnder_inf {A B C : Obj} (R : Rel A B) (S₁ S₂ : Rel A C) :
    relUnder R (S₁ ⊓ S₂) = relUnder R S₁ ⊓ relUnder R S₂ :=
  (galoisConnection_relComp_left R).u_inf

/-- Right residuation converts binary joins in its left argument into meets:
$(R_1 \sqcup R_2) \backslash S = (R_1 \backslash S) \sqcap (R_2 \backslash S)$. -/
theorem sup_relUnder {A B C : Obj} (R₁ R₂ : Rel A B) (S : Rel A C) :
    relUnder (R₁ ⊔ R₂) S = relUnder R₁ S ⊓ relUnder R₂ S := by
  refine le_antisymm
    (le_inf (relUnder_anti_left le_sup_left S) (relUnder_anti_left le_sup_right S)) ?_
  rw [le_relUnder_iff, sup_relComp]
  exact sup_le ((relComp_mono_right R₁ inf_le_left).trans (relComp_relUnder_le R₁ S))
    ((relComp_mono_right R₂ inf_le_right).trans (relComp_relUnder_le R₂ S))

/-- Left residuation preserves binary meets in its left argument:
$(R_1 \sqcap R_2) / S = (R_1 / S) \sqcap (R_2 / S)$. -/
theorem relOver_inf {A B C : Obj} (R₁ R₂ : Rel A B) (S : Rel C B) :
    relOver (R₁ ⊓ R₂) S = relOver R₁ S ⊓ relOver R₂ S :=
  (galoisConnection_relComp_right S).u_inf

/-- Left residuation converts binary joins in its right argument into meets:
$R / (S_1 \sqcup S_2) = (R / S_1) \sqcap (R / S_2)$. -/
theorem relOver_sup {A B C : Obj} (R : Rel A B) (S₁ S₂ : Rel C B) :
    relOver R (S₁ ⊔ S₂) = relOver R S₁ ⊓ relOver R S₂ := by
  refine le_antisymm
    (le_inf (relOver_anti_right R le_sup_left) (relOver_anti_right R le_sup_right)) ?_
  rw [le_relOver_iff, relComp_sup]
  exact sup_le ((relComp_mono_left inf_le_left S₁).trans (relOver_relComp_le R S₁))
    ((relComp_mono_left inf_le_right S₂).trans (relOver_relComp_le R S₂))

/-- Converse of a right residual is the dual left residual:
$(R \backslash S)^\smile = S^\smile / R^\smile$. -/
theorem relConv_relUnder {A B C : Obj} (R : Rel A B) (S : Rel A C) :
    relConv (relUnder R S) = relOver (relConv S) (relConv R) := by
  refine le_antisymm ?_ ?_
  · rw [le_relOver_iff, ← relConv_le_relConv_iff, relConv_relComp]
    simpa only [relConv_relConv] using relComp_relUnder_le R S
  · rw [le_relConv_iff, le_relUnder_iff, ← relConv_le_relConv_iff, relConv_relComp,
      relConv_relConv]
    exact relOver_relComp_le (relConv S) (relConv R)

/-- Converse of a left residual is the dual right residual:
$(R / S)^\smile = S^\smile \backslash R^\smile$. -/
theorem relConv_relOver {A B C : Obj} (R : Rel A B) (S : Rel C B) :
    relConv (relOver R S) = relUnder (relConv S) (relConv R) := by
  rw [← relConv_inj, relConv_relConv, relConv_relUnder, relConv_relConv, relConv_relConv]

/-- Associativity (exchange) between left and right residuals:
$(R \backslash S) / T = R \backslash (S / T)$. -/
theorem relOver_relUnder_assoc {A B C D : Obj} (R : Rel A B) (S : Rel A C) (T : Rel D C) :
    relOver (relUnder R S) T = relUnder R (relOver S T) := by
  refine le_antisymm ?_ ?_
  · rw [le_relUnder_iff, le_relOver_iff, relComp_assoc, ← le_relUnder_iff]
    exact relOver_relComp_le (relUnder R S) T
  · rw [le_relOver_iff, le_relUnder_iff, ← relComp_assoc, ← le_relOver_iff]
    exact relComp_relUnder_le R (relOver S T)

/-- Currying law for iterated right residuals:
$S \backslash (R \backslash T) = (R \circ S) \backslash T$. -/
theorem relUnder_relUnder {A B C D : Obj} (R : Rel A B) (S : Rel B C) (T : Rel A D) :
    relUnder S (relUnder R T) = relUnder (relComp R S) T := by
  refine le_antisymm ?_ ?_
  · rw [le_relUnder_iff, relComp_assoc, ← le_relUnder_iff]
    exact relComp_relUnder_le S (relUnder R T)
  · rw [le_relUnder_iff, le_relUnder_iff, ← relComp_assoc]
    exact relComp_relUnder_le (relComp R S) T

/-- Currying law for iterated left residuals:
$(R / S) / T = R / (T \circ S)$. -/
theorem relOver_relOver {A B C D : Obj} (R : Rel A D) (S : Rel C D) (T : Rel B C) :
    relOver (relOver R S) T = relOver R (relComp T S) := by
  refine le_antisymm ?_ ?_
  · rw [le_relOver_iff, ← relComp_assoc, ← le_relOver_iff]
    exact relOver_relComp_le (relOver R S) T
  · rw [le_relOver_iff, le_relOver_iff, relComp_assoc]
    exact relOver_relComp_le R (relComp T S)

end ResidualCalculus

/-! ### Coreflexives and Symmetric Divisions -/

section CoreflexivesAndSymmDivisions

variable {Obj : Type u} {Rel : Obj → Obj → Type v}
  [∀ A B, CompleteDistribLattice (Rel A B)] [RelAlgebra Rel]

/-- A homogeneous relation $p : \mathrm{Rel}\;A\;A$ is *coreflexive* (also called a *monotype*,
*partial identity*, or *test*) if $p \le \mathbb{I}_A$. -/
@[expose]
def IsCoreflexive {A : Obj} (p : Rel A A) : Prop :=
  p ≤ relId A

/-- Definitional unfolding of `IsCoreflexive`. -/
theorem isCoreflexive_def {A : Obj} (p : Rel A A) :
    IsCoreflexive p = (p ≤ relId A) :=
  rfl

/-- Characterization of coreflexive relations: `IsCoreflexive p ↔ p ≤ relId A`. -/
@[simp, grind =]
theorem isCoreflexive_iff {A : Obj} {p : Rel A A} :
    IsCoreflexive p ↔ p ≤ relId A :=
  Iff.rfl

/-- The bottom relation $\bot$ on any object is coreflexive. -/
theorem isCoreflexive_bot {A : Obj} : IsCoreflexive (⊥ : Rel A A) :=
  bot_le

/-- The identity relation $\mathbb{I}_A$ on any object is coreflexive. -/
theorem isCoreflexive_relId (A : Obj) : IsCoreflexive (relId (Rel := Rel) A) :=
  le_rfl

/-- Downward closure of coreflexivity: any relation below a coreflexive relation is
coreflexive. -/
theorem IsCoreflexive.of_le {A : Obj} {p q : Rel A A} (hq : IsCoreflexive q) (hpq : p ≤ q) :
    IsCoreflexive p :=
  hpq.trans hq

/-- Every coreflexive relation is symmetric under relational converse: $p^\smile = p$. -/
theorem IsCoreflexive.relConv_eq {A : Obj} {p : Rel A A} (hp : IsCoreflexive p) :
    relConv p = p := by
  have hp_le : p ≤ relConv p := by
    calc
      p = relComp p (relId A) ⊓ relId A := by rw [relComp_relId, inf_eq_left.mpr hp]
      _ ≤ relComp p (relId A ⊓ relComp (relConv p) (relId A)) :=
        relComp_inf_le p (relId A) (relId A)
      _ ≤ relComp (relId A) (relConv p) := by
        rw [relComp_relId]
        exact relComp_mono hp inf_le_right
      _ = relConv p := relId_relComp (relConv p)
  exact le_antisymm (by simpa only [relConv_relConv] using relConv_mono hp_le) hp_le

/-- Relational composition of two coreflexive relations coincides with their lattice meet:
$p \circ q = p \sqcap q$. -/
theorem IsCoreflexive.relComp_eq_inf {A : Obj} {p q : Rel A A}
    (hp : IsCoreflexive p) (hq : IsCoreflexive q) :
    relComp p q = p ⊓ q := by
  refine le_antisymm (le_inf ?_ ?_) ?_
  · simpa only [relComp_relId] using relComp_mono_right p hq
  · simpa only [relId_relComp] using relComp_mono_left hp q
  · calc
      p ⊓ q = relComp p (relId A) ⊓ q := by rw [relComp_relId]
      _ ≤ relComp p (relId A ⊓ relComp (relConv p) q) := relComp_inf_le p (relId A) q
      _ ≤ relComp p q := by
        refine relComp_mono_right p (inf_le_right.trans ?_)
        rw [hp.relConv_eq]
        simpa only [relId_relComp] using relComp_mono_left hp q

/-- Every coreflexive relation is idempotent under relational composition: $p \circ p = p$. -/
theorem IsCoreflexive.relComp_self {A : Obj} {p : Rel A A} (hp : IsCoreflexive p) :
    relComp p p = p := by
  rw [hp.relComp_eq_inf hp, inf_idem]

/-- Any two coreflexive relations on the same object commute under relational composition:
$p \circ q = q \circ p$. -/
theorem IsCoreflexive.relComp_comm {A : Obj} {p q : Rel A A}
    (hp : IsCoreflexive p) (hq : IsCoreflexive q) :
    relComp p q = relComp q p := by
  rw [hp.relComp_eq_inf hq, hq.relComp_eq_inf hp, inf_comm]

/-- Coreflexive relations on `A` are closed under binary joins `⊔`. -/
theorem IsCoreflexive.sup {A : Obj} {p q : Rel A A}
    (hp : IsCoreflexive p) (hq : IsCoreflexive q) :
    IsCoreflexive (p ⊔ q) :=
  sup_le hp hq

/-- Coreflexive relations on `A` are closed under binary meets `⊓`. -/
theorem IsCoreflexive.inf {A : Obj} {p q : Rel A A}
    (hp : IsCoreflexive p) (hq : IsCoreflexive q) :
    IsCoreflexive (p ⊓ q) := by
  rw [← hp.relComp_eq_inf hq]
  exact (relComp_mono hp hq).trans (relId_relComp (relId A)).le

/-- Arbitrary suprema `sSup` of sets of coreflexive relations are coreflexive. -/
theorem isCoreflexive_sSup {A : Obj} {s : Set (Rel A A)}
    (hs : ∀ p ∈ s, IsCoreflexive p) : IsCoreflexive (sSup s) :=
  sSup_le hs

/-- Symmetric right division (symmetric under) $R \backslash\!\!\backslash S =
(R \backslash S) \sqcap (S \backslash R)^\smile$. -/
@[expose]
def symmUnder {A B C : Obj} (R : Rel A B) (S : Rel A C) : Rel B C :=
  relUnder R S ⊓ relConv (relUnder S R)

/-- Symmetric left division (symmetric over) $R /\!\!/ S =
(R / S) \sqcap (S / R)^\smile$. -/
@[expose]
def symmOver {A B C : Obj} (R : Rel B A) (S : Rel C A) : Rel B C :=
  relOver R S ⊓ relConv (relOver S R)

/-- Definitional unfolding of `symmUnder`. -/
theorem symmUnder_def {A B C : Obj} (R : Rel A B) (S : Rel A C) :
    symmUnder R S = relUnder R S ⊓ relConv (relUnder S R) :=
  rfl

/-- Definitional unfolding of `symmOver`. -/
theorem symmOver_def {A B C : Obj} (R : Rel B A) (S : Rel C A) :
    symmOver R S = relOver R S ⊓ relConv (relOver S R) :=
  rfl

/-- Symmetric right division is bounded above by the ordinary right residual:
$R \backslash\!\!\backslash S \le R \backslash S$. -/
theorem symmUnder_le_relUnder {A B C : Obj} (R : Rel A B) (S : Rel A C) :
    symmUnder R S ≤ relUnder R S :=
  inf_le_left

/-- Symmetric left division is bounded above by the ordinary left residual:
$R /\!\!/ S \le R / S$. -/
theorem symmOver_le_relOver {A B C : Obj} (R : Rel B A) (S : Rel C A) :
    symmOver R S ≤ relOver R S :=
  inf_le_left

/-- Universal property of symmetric right division:
$T \le R \backslash\!\!\backslash S \iff R \circ T \le S \wedge S \circ T^\smile \le R$. -/
theorem le_symmUnder_iff {A B C : Obj} {R : Rel A B} {S : Rel A C} {T : Rel B C} :
    T ≤ symmUnder R S ↔ relComp R T ≤ S ∧ relComp S (relConv T) ≤ R := by
  rw [symmUnder_def, le_inf_iff, le_relUnder_iff, le_relConv_iff, le_relUnder_iff]

/-- Universal property of symmetric left division:
$T \le R /\!\!/ S \iff T \circ S \le R \wedge T^\smile \circ R \le S$. -/
theorem le_symmOver_iff {A B C : Obj} {R : Rel B A} {S : Rel C A} {T : Rel B C} :
    T ≤ symmOver R S ↔ relComp T S ≤ R ∧ relComp (relConv T) R ≤ S := by
  rw [symmOver_def, le_inf_iff, le_relOver_iff, le_relConv_iff, le_relOver_iff]

/-- Converse swaps the arguments of symmetric right division:
$(R \backslash\!\!\backslash S)^\smile = S \backslash\!\!\backslash R$. -/
theorem relConv_symmUnder {A B C : Obj} (R : Rel A B) (S : Rel A C) :
    relConv (symmUnder R S) = symmUnder S R := by
  rw [symmUnder_def, symmUnder_def, relConv_inf, relConv_relConv, inf_comm]

/-- Converse swaps the arguments of symmetric left division:
$(R /\!\!/ S)^\smile = S /\!\!/ R$. -/
theorem relConv_symmOver {A B C : Obj} (R : Rel B A) (S : Rel C A) :
    relConv (symmOver R S) = symmOver S R := by
  rw [symmOver_def, symmOver_def, relConv_inf, relConv_relConv, inf_comm]

/-- Symmetry of the right kernel $R \backslash\!\!\backslash R$:
$(R \backslash\!\!\backslash R)^\smile = R \backslash\!\!\backslash R$. -/
@[simp, grind =]
theorem relConv_symmUnder_self {A B : Obj} (R : Rel A B) :
    relConv (symmUnder R R) = symmUnder R R :=
  relConv_symmUnder R R

/-- Symmetry of the left kernel $R /\!\!/ R$: $(R /\!\!/ R)^\smile = R /\!\!/ R$. -/
@[simp, grind =]
theorem relConv_symmOver_self {A B : Obj} (R : Rel B A) :
    relConv (symmOver R R) = symmOver R R :=
  relConv_symmOver R R

/-- Reflexivity of the right kernel $R \backslash\!\!\backslash R$:
$\mathbb{I}_B \le R \backslash\!\!\backslash R$. -/
theorem relId_le_symmUnder_self {A B : Obj} (R : Rel A B) :
    relId B ≤ symmUnder R R := by
  rw [le_symmUnder_iff, relComp_relId, relConv_relId, relComp_relId]
  exact ⟨le_rfl, le_rfl⟩

/-- Reflexivity of the left kernel $R /\!\!/ R$: $\mathbb{I}_B \le R /\!\!/ R$. -/
theorem relId_le_symmOver_self {A B : Obj} (R : Rel B A) :
    relId B ≤ symmOver R R := by
  rw [le_symmOver_iff, relId_relComp, relConv_relId, relId_relComp]
  exact ⟨le_rfl, le_rfl⟩

/-- Transitivity of the right kernel $R \backslash\!\!\backslash R$:
$(R \backslash\!\!\backslash R) \circ (R \backslash\!\!\backslash R) \le
R \backslash\!\!\backslash R$. -/
theorem symmUnder_self_relComp_le {A B : Obj} (R : Rel A B) :
    relComp (symmUnder R R) (symmUnder R R) ≤ symmUnder R R := by
  have hsub : relComp R (relComp (symmUnder R R) (symmUnder R R)) ≤ R := by
    refine (relComp_mono_right R (relComp_mono (symmUnder_le_relUnder R R)
      (symmUnder_le_relUnder R R))).trans ?_
    rw [relUnder_self_relComp_self, relComp_relUnder_self]
  rw [le_symmUnder_iff, relConv_relComp, relConv_symmUnder_self]
  exact ⟨hsub, hsub⟩

/-- Transitivity of the left kernel $R /\!\!/ R$:
$(R /\!\!/ R) \circ (R /\!\!/ R) \le R /\!\!/ R$. -/
theorem symmOver_self_relComp_le {A B : Obj} (R : Rel B A) :
    relComp (symmOver R R) (symmOver R R) ≤ symmOver R R := by
  have hsub : relComp (relComp (symmOver R R) (symmOver R R)) R ≤ R := by
    refine (relComp_mono_left (relComp_mono (symmOver_le_relOver R R)
      (symmOver_le_relOver R R)) R).trans ?_
    rw [relOver_self_relComp_self, relOver_self_relComp]
  rw [le_symmOver_iff, relConv_relComp, relConv_symmOver_self]
  exact ⟨hsub, hsub⟩

/-- Idempotence of the right kernel $R \backslash\!\!\backslash R$ under composition:
$(R \backslash\!\!\backslash R) \circ (R \backslash\!\!\backslash R) =
R \backslash\!\!\backslash R$. -/
@[simp, grind =]
theorem symmUnder_self_relComp_self {A B : Obj} (R : Rel A B) :
    relComp (symmUnder R R) (symmUnder R R) = symmUnder R R :=
  le_antisymm (symmUnder_self_relComp_le R)
    (by
      simpa only [relId_relComp] using
        relComp_mono_left (relId_le_symmUnder_self R) (symmUnder R R))

/-- Idempotence of the left kernel $R /\!\!/ R$ under composition:
$(R /\!\!/ R) \circ (R /\!\!/ R) = R /\!\!/ R$. -/
@[simp, grind =]
theorem symmOver_self_relComp_self {A B : Obj} (R : Rel B A) :
    relComp (symmOver R R) (symmOver R R) = symmOver R R :=
  le_antisymm (symmOver_self_relComp_le R)
    (by
      simpa only [relId_relComp] using
        relComp_mono_left (relId_le_symmOver_self R) (symmOver R R))

/-- Right self-absorption of a relation by its symmetric right division:
$R \circ (R \backslash\!\!\backslash R) = R$. -/
@[simp, grind =]
theorem relComp_symmUnder_self {A B : Obj} (R : Rel A B) :
    relComp R (symmUnder R R) = R :=
  le_antisymm
    (by
      simpa only [relComp_relUnder_self] using
        relComp_mono_right R (symmUnder_le_relUnder R R))
    (by simpa only [relComp_relId] using relComp_mono_right R (relId_le_symmUnder_self R))

/-- Left self-absorption of a relation by its symmetric left division:
$(R /\!\!/ R) \circ R = R$. -/
@[simp, grind =]
theorem symmOver_self_relComp {A B : Obj} (R : Rel B A) :
    relComp (symmOver R R) R = R :=
  le_antisymm
    (by
      simpa only [relOver_self_relComp] using
        relComp_mono_left (symmOver_le_relOver R R) R)
    (by simpa only [relId_relComp] using relComp_mono_left (relId_le_symmOver_self R) R)

end CoreflexivesAndSymmDivisions

end

end PaperLib.Order.RelationAlgebra
