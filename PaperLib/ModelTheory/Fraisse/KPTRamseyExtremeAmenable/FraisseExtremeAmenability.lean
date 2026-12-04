/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.ModelTheory.LinearOrder.StrictOrder
public import PaperLib.ModelTheory.Fraisse.KPT
public import Mathlib.ModelTheory.Graph

import PaperLib.ModelTheory.BackAndForth.Fraisse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Equiv.Basic
import Mathlib.ModelTheory.Fraisse
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.RelClasses
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.ModelTheory.BackAndForth.Countable
import TauCeti.ModelTheory.BackAndForth.ExtensionPair
import TauCeti.ModelTheory.BackAndForth.Karp

/-!
# Fraïssé–Ramsey Classes and the Kechris–Pestov–Todorčević Correspondence

This module develops the Kechris–Pestov–Todorčević (KPT) correspondence linking extreme
amenability of automorphism groups of locally finite ultrahomogeneous structures to rigidity
and the structural Ramsey property of their ages, together with Pestov's theorem for
`Aut(ℚ, <)`, the Fraïssé–Ramsey theory of the linearly ordered random graph, and positive and
negative sharpness witnesses, all under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main contents

1. **Pointwise-convergence topology and compact flows**: Hausdorff topological group and Polish
   space properties of `M ≃[L] M`, clopen finite-stabilizer neighborhood basis of `1`,
   conjugation isomorphism transfer, and the compact-flow fixed-point characterization.
2. **Rigidity and the structural Ramsey property**: `IsRigidStructure`, `IsRigidClass`,
   `HasStructuralRamseyProperty`, amalgamation from joint embedding, the KPT rigidity theorem,
   and equivalence with substructure-copy Ramsey classes.
3. **Kechris–Pestov–Todorčević correspondence**: equivalence between extreme amenability,
   compact-flow fixed points, rigid structural Ramsey ages, and rigid substructure-copy Ramsey
   ages for locally finite ultrahomogeneous structures and Fraïssé limits.
4. **Pestov's theorem**: extreme amenability and compact-flow fixed-point property of
   `Aut(ℚ, <)` and `Aut(ℚ, ≤)`.
5. **Linearly ordered random graph**: Fraïssé class `finiteOrderedGraphClass`, its structural
   Ramsey property via Nešetřil–Rödl, its Fraïssé limit `orderedRandomGraph`, and extreme
   amenability of `Aut(orderedRandomGraph)`.
6. **Non-vacuity and sharpness witnesses**: non-rigidity and failure of extreme amenability for
   `(ℕ, =)` and unordered $K_2$, contrasting with `(ℚ, <)` and `orderedRandomGraph`.
-/

public section

open CategoryTheory FirstOrder FirstOrder.Language Topology

namespace PaperLib.ModelTheory.MorleyKPTValued

open PaperLib.FirstOrder.Language
open scoped PaperLib.FirstOrder.Language.AutTopology PaperLib.FirstOrder.Language.AutGroup

universe u v w w₁ w₂ w₃

/-! ### 1. Pointwise-Convergence Topology and Compact Flows -/

section PointwiseTopology

variable {L : Language.{u, v}}

/-- The automorphism group `M ≃[L] M` with the pointwise-convergence topology is Hausdorff. -/
theorem autPointwise_t2Space (M : Type w) [L.Structure M] :
    T2Space (M ≃[L] M) :=
  PaperLib.FirstOrder.Language.Equiv.instT2Space

/-- The automorphism group `M ≃[L] M` with the pointwise-convergence topology is a topological
group. -/
theorem autPointwise_isTopologicalGroup (M : Type w) [L.Structure M] :
    IsTopologicalGroup (M ≃[L] M) :=
  PaperLib.FirstOrder.Language.Equiv.instIsTopologicalGroup

/-- Continuity of a map into `M ≃[L] M` is equivalent to continuity of every point evaluation
into discrete `M`. -/
theorem autPointwise_continuous_iff_apply {M : Type w} [L.Structure M]
    {X : Type*} [TopologicalSpace X] {f : X → M ≃[L] M} :
    Continuous f ↔ ∀ a : M, @Continuous X M _ ⊥ (fun x ↦ f x a) :=
  PaperLib.FirstOrder.Language.Equiv.continuous_iff_apply

/-- Evaluation `g ↦ g a` at a point `a : M` is continuous from `M ≃[L] M` to discrete `M`. -/
theorem autPointwise_continuous_apply {M : Type w} [L.Structure M] (a : M) :
    @Continuous (M ≃[L] M) M _ ⊥ (fun g ↦ g a) :=
  PaperLib.FirstOrder.Language.Equiv.continuous_apply a

/-- Inverse evaluation `g ↦ g⁻¹ a` at a point `a : M` is continuous from `M ≃[L] M` to
discrete `M`. -/
theorem autPointwise_continuous_inv_apply {M : Type w} [L.Structure M] (a : M) :
    @Continuous (M ≃[L] M) M _ ⊥ (fun g ↦ g⁻¹ a) :=
  PaperLib.FirstOrder.Language.Equiv.continuous_inv_apply a

/-- For a countable `L`-structure `M`, `M ≃[L] M` with the pointwise-convergence topology is a
Polish space. -/
theorem AutPolish_polishSpace (M : Type w) [L.Structure M] [Countable M] :
    PolishSpace (M ≃[L] M) :=
  PaperLib.FirstOrder.Language.Equiv.instPolishSpace

/-- Pointwise stabilizers of finite sets form a neighborhood basis of `1` in `M ≃[L] M`. -/
theorem autPointwise_hasBasis_nhds_one (M : Type w) [L.Structure M] :
    (𝓝 (1 : M ≃[L] M)).HasBasis (fun s : Set M ↦ s.Finite)
      (fun s ↦ (PaperLib.FirstOrder.Language.Equiv.fixingSubgroup L M s : Set (M ≃[L] M))) :=
  PaperLib.FirstOrder.Language.Equiv.hasBasis_nhds_one_fixingSubgroup

/-- Pointwise stabilizers indexed by `Finset M` form a neighborhood basis of `1` in
`M ≃[L] M`. -/
theorem autPointwise_hasBasis_nhds_one_finset (M : Type w) [L.Structure M] :
    (𝓝 (1 : M ≃[L] M)).HasBasis (fun _ : Finset M ↦ True)
      (fun s ↦ (PaperLib.FirstOrder.Language.Equiv.fixingSubgroup L M (s : Set M) :
        Set (M ≃[L] M))) :=
  PaperLib.FirstOrder.Language.Equiv.hasBasis_nhds_one_fixingSubgroup_finset

/-- The pointwise stabilizer of any finite subset `s ⊆ M` is a clopen subgroup of `M ≃[L] M`. -/
theorem autPointwise_isClopen_fixingSubgroup {M : Type w} [L.Structure M]
    {s : Set M} (hs : s.Finite) :
    IsClopen (PaperLib.FirstOrder.Language.Equiv.fixingSubgroup L M s : Set (M ≃[L] M)) :=
  ⟨PaperLib.FirstOrder.Language.Equiv.isClosed_fixingSubgroup s,
    PaperLib.FirstOrder.Language.Equiv.isOpen_fixingSubgroup hs⟩

/-- An `L`-isomorphism `e : M ≃[L] N` induces a topological group isomorphism
`(M ≃[L] M) ≃ₜ* (N ≃[L] N)` by conjugation. -/
def autPointwiseContinuousMulEquivCongr {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    (M ≃[L] M) ≃ₜ* (N ≃[L] N) :=
  PaperLib.FirstOrder.Language.Equiv.continuousMulEquivCongr e

/-- Formula for conjugation by `e : M ≃[L] N` on automorphisms. -/
@[simp]
theorem autPointwiseContinuousMulEquivCongr_apply {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) (g : M ≃[L] M) (y : N) :
    autPointwiseContinuousMulEquivCongr e g y = e (g (e.symm y)) :=
  PaperLib.FirstOrder.Language.Equiv.continuousMulEquivCongr_apply e g y

/-- Compact-flow fixed-point characterization of extreme amenability for `M ≃[L] M`. -/
theorem autPointwise_isExtremelyAmenable_iff_compactFixedPoint (M : Type w) [L.Structure M] :
    TauCeti.IsExtremelyAmenable (M ≃[L] M) ↔
      ∀ {X : Type w} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
        [MulAction (M ≃[L] M) X] [ContinuousSMul (M ≃[L] M) X],
        ∃ x : X, ∀ g : M ≃[L] M, g • x = x :=
  TopologicalGroup.isExtremelyAmenable_iff_forall_compact_exists_fixedPoint

/-- If `M ≃[L] M` is extremely amenable, then every continuous action of `M ≃[L] M` on a
nonempty compact Hausdorff space in any universe has a global fixed point. -/
theorem autPointwise_exists_fixedPoint_of_isExtremelyAmenable {M : Type w} [L.Structure M]
    (hEA : TauCeti.IsExtremelyAmenable (M ≃[L] M))
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MulAction (M ≃[L] M) X] [ContinuousSMul (M ≃[L] M) X] :
    ∃ x : X, ∀ g : M ≃[L] M, g • x = x :=
  TopologicalGroup.IsExtremelyAmenable.exists_fixedPoint hEA

/-- Extreme amenability of `M ≃[L] M` is invariant under `L`-isomorphism. -/
theorem autPointwise_isExtremelyAmenable_iff_of_equiv {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    TauCeti.IsExtremelyAmenable (M ≃[L] M) ↔ TauCeti.IsExtremelyAmenable (N ≃[L] N) :=
  TopologicalGroup.isExtremelyAmenable_iff_of_continuousMulEquiv
    (autPointwiseContinuousMulEquivCongr e)

end PointwiseTopology

/-! ### 2. Rigidity and the Structural Ramsey Property -/

section RigidityAndRamsey

variable {L : Language.{u, v}}

/-- A first-order `L`-structure `M` is **rigid** if its automorphism group `M ≃[L] M` is trivial
(a subsingleton). -/
def IsRigidStructure (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  Subsingleton (M ≃[L] M)

/-- Definitional unfolding of `IsRigidStructure`. -/
theorem isRigidStructure_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsRigidStructure L M = Subsingleton (M ≃[L] M) := by
  unfold IsRigidStructure; rfl

/-- Characterization of `IsRigidStructure` via equality of all automorphisms to the identity. -/
theorem isRigidStructure_iff {M : Type w} [L.Structure M] :
    IsRigidStructure L M ↔ ∀ g : M ≃[L] M, g = _root_.FirstOrder.Language.Equiv.refl L M := by
  rw [isRigidStructure_def]
  exact ⟨fun h g ↦ Subsingleton.elim g (_root_.FirstOrder.Language.Equiv.refl L M),
    fun h ↦ ⟨fun g₁ g₂ ↦ (h g₁).trans (h g₂).symm⟩⟩

/-- Rigidity is invariant under isomorphism of `L`-structures. -/
theorem isRigidStructure_iff_of_equiv {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    IsRigidStructure L M ↔ IsRigidStructure L N := by
  simp only [isRigidStructure_def]
  exact (autPointwiseContinuousMulEquivCongr e).toEquiv.subsingleton_congr

/-- Every finite `L`-structure linearly ordered by a strict binary relation `lt` is rigid. -/
theorem isRigidStructure_of_isLinearlyOrderedRel (lt : L.Relations 2)
    (A : Type w) [Finite A] [L.Structure A] (hord : IsLinearlyOrderedRel lt A) :
    IsRigidStructure L A :=
  subsingleton_equiv_of_isLinearlyOrderedRel lt A hord

/-- A class `K` of `L`-structures is **rigid** if every member `A ∈ K` is rigid. -/
def IsRigidClass (L : Language.{u, v}) (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ A ∈ K, IsRigidStructure L A

/-- Definitional unfolding of `IsRigidClass`. -/
theorem isRigidClass_def (L : Language.{u, v}) (K : Set (Bundled.{w} L.Structure)) :
    IsRigidClass L K = ∀ A ∈ K, IsRigidStructure L A := by
  unfold IsRigidClass; rfl

/-- Membership characterization of `IsRigidClass`. -/
theorem isRigidClass_iff {K : Set (Bundled.{w} L.Structure)} :
    IsRigidClass L K ↔ ∀ A ∈ K, Subsingleton (A ≃[L] A) := by
  rw [isRigidClass_def]
  simp only [isRigidStructure_def]

/-- Antitonicity of `IsRigidClass` in the class `K`. -/
theorem IsRigidClass.mono {K₁ K₂ : Set (Bundled.{w} L.Structure)}
    (hK : IsRigidClass L K₂) (hsub : K₁ ⊆ K₂) : IsRigidClass L K₁ :=
  fun A hA ↦ hK A (hsub hA)

/-- Every class of finite structures equipped with a strict linear order relation `lt` is rigid. -/
theorem isRigidClass_of_isLinearlyOrderedRel (lt : L.Relations 2)
    {K : Set (Bundled.{w} L.Structure)}
    (hfin : ∀ A ∈ K, Finite A) (hord : ∀ A ∈ K, IsLinearlyOrderedRel lt A) :
    IsRigidClass L K := fun A hA ↦ by
  have : Finite A := hfin A hA
  exact isRigidStructure_of_isLinearlyOrderedRel lt A (hord A hA)

/-- A class `K` of `L`-structures satisfies the **structural Ramsey property** if for every
`r ≥ 2` and all `A, B ∈ K`, there exists `C ∈ K` satisfying the structural embedding partition
arrow `PartitionArrow L A B C r`. -/
def HasStructuralRamseyProperty (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ ⦃r : ℕ⦄, 2 ≤ r → ∀ ⦃A : Bundled.{w} L.Structure⦄, A ∈ K →
    ∀ ⦃B : Bundled.{w} L.Structure⦄, B ∈ K →
      ∃ C ∈ K, PartitionArrow L A B C r

/-- Definitional unfolding of `HasStructuralRamseyProperty`. -/
theorem hasStructuralRamseyProperty_def (K : Set (Bundled.{w} L.Structure)) :
    HasStructuralRamseyProperty K =
      ∀ ⦃r : ℕ⦄, 2 ≤ r → ∀ ⦃A : Bundled.{w} L.Structure⦄, A ∈ K →
        ∀ ⦃B : Bundled.{w} L.Structure⦄, B ∈ K →
          ∃ C ∈ K, PartitionArrow L A B C r := by
  unfold HasStructuralRamseyProperty; rfl

/-- Characterization of `HasStructuralRamseyProperty`. -/
theorem hasStructuralRamseyProperty_iff {K : Set (Bundled.{w} L.Structure)} :
    HasStructuralRamseyProperty K ↔
      ∀ ⦃r : ℕ⦄, 2 ≤ r → ∀ ⦃A : Bundled.{w} L.Structure⦄, A ∈ K →
        ∀ ⦃B : Bundled.{w} L.Structure⦄, B ∈ K →
          ∃ C ∈ K, PartitionArrow L A B C r := by
  rw [hasStructuralRamseyProperty_def]

/-- `HasStructuralRamseyProperty K` is equivalent to `IsRamseyClass K`. -/
theorem hasStructuralRamseyProperty_iff_isRamseyClass {K : Set (Bundled.{w} L.Structure)} :
    HasStructuralRamseyProperty K ↔ IsRamseyClass K := by
  rw [hasStructuralRamseyProperty_iff, isRamseyClass_iff]

/-- If `K` has the structural Ramsey property and `A, B ∈ K`, then the structural partition arrow
holds for every `r : ℕ` (including `r = 0, 1`) by color monotonicity from `max r 2`. -/
theorem HasStructuralRamseyProperty.exists_partitionArrow_all_colors
    {K : Set (Bundled.{w} L.Structure)} (hram : HasStructuralRamseyProperty K)
    {A B : Bundled.{w} L.Structure} (hA : A ∈ K) (hB : B ∈ K) (r : ℕ) :
    ∃ C ∈ K, PartitionArrow L A B C r := by
  obtain ⟨C, hCK, hC⟩ := (hasStructuralRamseyProperty_iff.mp hram) (le_max_right r 2) hA hB
  exact ⟨C, hCK, hC.mono_colors (le_max_left r 2)⟩

/-- Transfer of `HasStructuralRamseyProperty` between two classes that are equivalent up to
isomorphism (every structure in one is isomorphic to a structure in the other). -/
theorem HasStructuralRamseyProperty.of_iso_equiv {K₁ K₂ : Set (Bundled.{w} L.Structure)}
    (hram : HasStructuralRamseyProperty K₁)
    (h₁₂ : ∀ A ∈ K₁, ∃ A' ∈ K₂, Nonempty (A ≃[L] A'))
    (h₂₁ : ∀ A ∈ K₂, ∃ A' ∈ K₁, Nonempty (A ≃[L] A')) :
    HasStructuralRamseyProperty K₂ := by
  rw [hasStructuralRamseyProperty_iff] at hram ⊢
  intro r hr A hA B hB
  obtain ⟨A₁, hA₁, ⟨eA⟩⟩ := h₂₁ A hA
  obtain ⟨B₁, hB₁, ⟨eB⟩⟩ := h₂₁ B hB
  obtain ⟨C₁, hC₁, hArrow⟩ := hram hr hA₁ hB₁
  obtain ⟨C₂, hC₂, ⟨eC⟩⟩ := h₁₂ C₁ hC₁
  exact ⟨C₂, hC₂, hArrow.of_equiv eA.symm eB.symm eC⟩

/-- **Nešetřil's Amalgamation Theorem**: any class satisfying the structural Ramsey property and
the joint embedding property satisfies the amalgamation property. -/
theorem HasStructuralRamseyProperty.amalgamation_of_jointEmbedding
    {K : Set (Bundled.{w} L.Structure)}
    (hram : HasStructuralRamseyProperty K) (hjep : Language.JointEmbedding K) :
    Language.Amalgamation K :=
  IsRamseyClass.amalgamation_of_jointEmbedding hjep
    (hasStructuralRamseyProperty_iff_isRamseyClass.mp hram)

/-- **Key Rigidity Lemma (KPT)**: if a structure `A` has a nontrivial automorphism `σ ≠ 1`, then
no structure `C` satisfies the 2-color self-partition arrow `PartitionArrow L A A C 2`. -/
theorem not_partitionArrow_self_two_of_not_isRigidStructure {A : Type w₁} {C : Type w₂}
    [L.Structure A] [L.Structure C] (hnot : ¬ IsRigidStructure L A) :
    ¬ PartitionArrow L A A C 2 := by
  classical
  rw [isRigidStructure_iff] at hnot
  push Not at hnot
  obtain ⟨σ, hσne⟩ := hnot
  intro harrow
  let S : Setoid (A ↪[L] C) :=
    { r := fun f₁ f₂ ↦ ∃ τ : A ≃[L] A, f₂ = f₁.comp τ.toEmbedding
      iseqv :=
        { refl := fun f ↦ ⟨_root_.FirstOrder.Language.Equiv.refl L A, by ext x; rfl⟩
          symm := fun {f₁ f₂} ⟨τ, hτ⟩ ↦ ⟨τ.symm, by
            subst hτ; ext x; simp⟩
          trans := fun {f₁ f₂ f₃} ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩ ↦
            ⟨τ₁ * τ₂, by
              subst h₁; subst h₂; ext x; rfl⟩ } }
  let χ : (A ↪[L] C) → Fin 2 := fun f ↦
    if f = (Quotient.out (Quotient.mk S f)) then 0 else 1
  obtain ⟨β, hβ⟩ := (partitionArrow_iff.mp harrow) χ
  let q : Quotient S := Quotient.mk S β
  let f₀ : A ↪[L] C := Quotient.out q
  have hrel : S.r β f₀ := Quotient.exact (Quotient.out_eq q).symm
  obtain ⟨τ, hτ⟩ := hrel
  have h1 : β.comp τ.toEmbedding = f₀ := hτ.symm
  have hq_f₀ : Quotient.mk S f₀ = q := Quotient.out_eq q
  have hq_comp : Quotient.mk S (f₀.comp σ.toEmbedding) = q := by
    have hrel' : S.r f₀ (f₀.comp σ.toEmbedding) := ⟨σ, rfl⟩
    exact (Quotient.sound hrel').symm.trans hq_f₀
  have hne : f₀.comp σ.toEmbedding ≠ f₀ := by
    intro heq
    apply hσne
    ext x
    have hx := DFunLike.congr_fun heq x
    exact f₀.injective hx
  have hχ0 : χ f₀ = 0 := by
    simp only [χ, hq_f₀, f₀, ↓reduceIte]
  have hχ1 : χ (f₀.comp σ.toEmbedding) = 1 := by
    simp only [χ, hq_comp, f₀]
    exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
  have hmono := hβ τ.toEmbedding (τ.toEmbedding.comp σ.toEmbedding)
  have hcomp_assoc : β.comp (τ.toEmbedding.comp σ.toEmbedding) = f₀.comp σ.toEmbedding := by
    ext x
    change β (τ (σ x)) = f₀ (σ x)
    exact DFunLike.congr_fun h1 (σ x)
  rw [h1, hcomp_assoc, hχ0, hχ1] at hmono
  exact absurd hmono (by decide)

/-- **KPT Rigidity Theorem**: every class with the structural Ramsey property consists entirely
of rigid structures. -/
theorem HasStructuralRamseyProperty.isRigidClass {K : Set (Bundled.{w} L.Structure)}
    (hram : HasStructuralRamseyProperty K) : IsRigidClass L K := by
  intro A hA
  by_contra hnot
  obtain ⟨C, _, hC⟩ := (hasStructuralRamseyProperty_iff.mp hram) le_rfl hA hA
  exact not_partitionArrow_self_two_of_not_isRigidStructure hnot hC

/-- For a rigid class `K`, `HasStructuralRamseyProperty K` is equivalent to the substructure-copy
Ramsey property `IsSubstructureRamseyClass K`. -/
theorem hasStructuralRamseyProperty_iff_isSubstructureRamseyClass_of_isRigidClass
    {K : Set (Bundled.{w} L.Structure)} (hrig : IsRigidClass L K) :
    HasStructuralRamseyProperty K ↔ IsSubstructureRamseyClass K :=
  hasStructuralRamseyProperty_iff_isRamseyClass.trans
    (isSubstructureRamseyClass_iff_isRamseyClass_of_rigid hrig).symm

/-- `HasStructuralRamseyProperty K` is equivalent to the conjunction of rigidity and the
substructure-copy Ramsey property. -/
theorem hasStructuralRamseyProperty_iff_isRigidClass_and_isSubstructureRamseyClass
    {K : Set (Bundled.{w} L.Structure)} :
    HasStructuralRamseyProperty K ↔ IsRigidClass L K ∧ IsSubstructureRamseyClass K :=
  ⟨fun hram ↦
    let hrig := hram.isRigidClass
    ⟨hrig, (hasStructuralRamseyProperty_iff_isSubstructureRamseyClass_of_isRigidClass hrig).mp
      hram⟩,
   fun ⟨hrig, hsub⟩ ↦
    (hasStructuralRamseyProperty_iff_isSubstructureRamseyClass_of_isRigidClass hrig).mpr hsub⟩

end RigidityAndRamsey

/-! ### 3. The Kechris–Pestov–Todorčević Correspondence -/

section KPTCorrespondence

variable {L : Language.{u, v}}

/-- **Kechris–Pestov–Todorčević (KPT) Correspondence**: for any locally finite ultrahomogeneous
`L`-structure `M`, `M ≃[L] M` (with the pointwise-convergence topology) is extremely amenable if
and only if `L.age M` is rigid and satisfies the structural Ramsey property. -/
theorem kpt_extremelyAmenable_iff_rigidRamseyAge {M : Type w} [L.Structure M]
    (hUH : L.IsUltrahomogeneous M) (hlf : IsLocallyFiniteStructure L M) :
    TauCeti.IsExtremelyAmenable (M ≃[L] M) ↔
      IsRigidClass L (L.age M) ∧ HasStructuralRamseyProperty (L.age M) := by
  rw [isExtremelyAmenable_aut_iff_isRamseyClass hUH hlf,
    ← hasStructuralRamseyProperty_iff_isRamseyClass]
  exact ⟨fun hram ↦ ⟨hram.isRigidClass, hram⟩, fun ⟨_, hram⟩ ↦ hram⟩

/-- Compact-Hausdorff-flow fixed-point form of the KPT correspondence: every continuous action of
`M ≃[L] M` on a nonempty compact Hausdorff space has a fixed point if and only if `L.age M` is
rigid and satisfies the structural Ramsey property. -/
theorem kpt_compactFixedPoint_iff_rigidRamseyAge {M : Type w} [L.Structure M]
    (hUH : L.IsUltrahomogeneous M) (hlf : IsLocallyFiniteStructure L M) :
    (∀ {X : Type w} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
      [MulAction (M ≃[L] M) X] [ContinuousSMul (M ≃[L] M) X],
      ∃ x : X, ∀ g : M ≃[L] M, g • x = x) ↔
      IsRigidClass L (L.age M) ∧ HasStructuralRamseyProperty (L.age M) :=
  (autPointwise_isExtremelyAmenable_iff_compactFixedPoint M).symm.trans
    (kpt_extremelyAmenable_iff_rigidRamseyAge hUH hlf)

/-- Substructure-copy form of the KPT correspondence: for any locally finite ultrahomogeneous
`L`-structure `M`, `M ≃[L] M` is extremely amenable if and only if `L.age M` is rigid and has the
substructure-copy Ramsey property. -/
theorem kpt_extremelyAmenable_iff_rigidSubstructureRamseyAge {M : Type w} [L.Structure M]
    (hUH : L.IsUltrahomogeneous M) (hlf : IsLocallyFiniteStructure L M) :
    TauCeti.IsExtremelyAmenable (M ≃[L] M) ↔
      IsRigidClass L (L.age M) ∧ IsSubstructureRamseyClass (L.age M) := by
  rw [kpt_extremelyAmenable_iff_rigidRamseyAge hUH hlf,
    hasStructuralRamseyProperty_iff_isRigidClass_and_isSubstructureRamseyClass]
  tauto

/-- **KPT Correspondence for Fraïssé limits**: if `M` is a locally finite Fraïssé limit of a class
`K`, then `M ≃[L] M` is extremely amenable if and only if `K` is rigid and has the structural
Ramsey property. -/
theorem kpt_fraisseLimit_extremelyAmenable_iff_rigidRamsey
    {K : Set (Bundled.{w} L.Structure)} {M : Type w} [L.Structure M]
    [Countable (Σ l, L.Functions l)] [Countable M]
    (hF : IsFraisseLimit K M) (hlf : IsLocallyFiniteStructure L M) :
    TauCeti.IsExtremelyAmenable (M ≃[L] M) ↔
      IsRigidClass L K ∧ HasStructuralRamseyProperty K := by
  rw [← hF.age]
  exact kpt_extremelyAmenable_iff_rigidRamseyAge hF.ultrahomogeneous hlf

/-- Substructure-copy form of the KPT correspondence for a locally finite Fraïssé limit `M` of a
class `K`. -/
theorem kpt_fraisseLimit_extremelyAmenable_iff_rigidSubstructureRamsey
    {K : Set (Bundled.{w} L.Structure)} {M : Type w} [L.Structure M]
    [Countable (Σ l, L.Functions l)] [Countable M]
    (hF : IsFraisseLimit K M) (hlf : IsLocallyFiniteStructure L M) :
    TauCeti.IsExtremelyAmenable (M ≃[L] M) ↔
      IsRigidClass L K ∧ IsSubstructureRamseyClass K := by
  rw [← hF.age]
  exact kpt_extremelyAmenable_iff_rigidSubstructureRamseyAge hF.ultrahomogeneous hlf

end KPTCorrespondence

/-! ### 4. Pestov's Theorem for `Aut(ℚ, <)` -/

section PestovTheorem

private lemma fin2_eta {α : Type*} (x : Fin 2 → α) : x = ![x 0, x 1] := by
  funext i; fin_cases i <;> rfl

/-- Topological group isomorphism between `Aut(ℚ, <)` (in `Language.strictOrder`) and `Aut(ℚ, ≤)`
(in `Language.order`) preserving the underlying bijection on `ℚ`. -/
def pestovAutQStrictOrderContinuousMulEquivOrder :
    let _ : Language.strictOrder.Structure ℚ := Language.strictOrderStructure ℚ
    let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
    (ℚ ≃[Language.strictOrder] ℚ) ≃ₜ* (ℚ ≃[Language.order] ℚ) := by
  let _ : Language.strictOrder.Structure ℚ := Language.strictOrderStructure ℚ
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  let toFun : (ℚ ≃[Language.strictOrder] ℚ) → (ℚ ≃[Language.order] ℚ) := fun g ↦
    { toEquiv := g.toEquiv
      map_fun' := fun {n} f ↦ isEmptyElim f
      map_rel' := fun {n} r x ↦ by
        cases r
        rw [fin2_eta x]
        change g (x 0) ≤ g (x 1) ↔ x 0 ≤ x 1
        have hlt : g (x 0) < g (x 1) ↔ x 0 < x 1 := by
          have h := g.map_rel Language.StrictOrderRel.lt ![x 0, x 1]
          have hcomp : (⇑g ∘ ![x 0, x 1]) = ![g (x 0), g (x 1)] := fin2_eta _
          rw [hcomp] at h
          exact h
        rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hlt, g.injective.eq_iff] }
  let invFun : (ℚ ≃[Language.order] ℚ) → (ℚ ≃[Language.strictOrder] ℚ) := fun g ↦
    { toEquiv := g.toEquiv
      map_fun' := fun {n} f ↦ isEmptyElim f
      map_rel' := fun {n} r x ↦ by
        cases r
        rw [fin2_eta x]
        change g (x 0) < g (x 1) ↔ x 0 < x 1
        have hle : g (x 0) ≤ g (x 1) ↔ x 0 ≤ x 1 := by
          have h := g.map_rel Language.leSymb ![x 0, x 1]
          have hcomp : (⇑g ∘ ![x 0, x 1]) = ![g (x 0), g (x 1)] := fin2_eta _
          rw [hcomp] at h
          exact h
        rw [lt_iff_le_and_ne, lt_iff_le_and_ne, hle, g.injective.ne_iff] }
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun g ↦ _root_.FirstOrder.Language.Equiv.ext fun _ ↦ rfl
      right_inv := fun g ↦ _root_.FirstOrder.Language.Equiv.ext fun _ ↦ rfl
      map_mul' := fun _ _ ↦ _root_.FirstOrder.Language.Equiv.ext fun _ ↦ rfl
      continuous_toFun := PaperLib.FirstOrder.Language.Equiv.continuous_iff_apply.2 fun a ↦
        PaperLib.FirstOrder.Language.Equiv.continuous_apply a
      continuous_invFun := PaperLib.FirstOrder.Language.Equiv.continuous_iff_apply.2 fun a ↦
        PaperLib.FirstOrder.Language.Equiv.continuous_apply a }

/-- **Pestov's Theorem for `Aut(ℚ, <)`**: the automorphism group of the dense linear order
`(ℚ, <)` in `Language.strictOrder` (equipped with the pointwise-convergence topology) is extremely
amenable. -/
theorem pestov_autQ_extremelyAmenable :
    let _ : Language.strictOrder.Structure ℚ := Language.strictOrderStructure ℚ
    TauCeti.IsExtremelyAmenable (ℚ ≃[Language.strictOrder] ℚ) := by
  let _ : Language.strictOrder.Structure ℚ := Language.strictOrderStructure ℚ
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  exact (TopologicalGroup.isExtremelyAmenable_iff_of_continuousMulEquiv
    pestovAutQStrictOrderContinuousMulEquivOrder).mpr isExtremelyAmenable_aut_rat_order

/-- **Pestov's Fixed-Point Theorem for `Aut(ℚ, <)`**: every continuous action of `Aut(ℚ, <)` on a
nonempty compact Hausdorff space `X` admits a global fixed point. -/
theorem pestov_autQ_compactFixedPoint
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [let _ : Language.strictOrder.Structure ℚ := Language.strictOrderStructure ℚ;
      MulAction (ℚ ≃[Language.strictOrder] ℚ) X]
    [let _ : Language.strictOrder.Structure ℚ := Language.strictOrderStructure ℚ;
      ContinuousSMul (ℚ ≃[Language.strictOrder] ℚ) X] :
    let _ : Language.strictOrder.Structure ℚ := Language.strictOrderStructure ℚ
    ∃ x : X, ∀ g : ℚ ≃[Language.strictOrder] ℚ, g • x = x := by
  let _ : Language.strictOrder.Structure ℚ := Language.strictOrderStructure ℚ
  exact autPointwise_exists_fixedPoint_of_isExtremelyAmenable pestov_autQ_extremelyAmenable

/-- Companion statement of Pestov's theorem for `(ℚ, ≤)` in `Language.order`: `Aut(ℚ, ≤)` is
extremely amenable and the age of `(ℚ, ≤)` is a rigid structural Ramsey class. -/
theorem pestov_autQ_order_extremelyAmenable_and_rigidRamseyAge :
    let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
    TauCeti.IsExtremelyAmenable (ℚ ≃[Language.order] ℚ) ∧
      IsRigidClass Language.order (Language.order.age ℚ) ∧
      HasStructuralRamseyProperty (Language.order.age ℚ) := by
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  have hlf : IsLocallyFiniteStructure Language.order ℚ :=
    IsLocallyFiniteStructure.of_isRelational Language.order ℚ
  have hEA : TauCeti.IsExtremelyAmenable (ℚ ≃[Language.order] ℚ) :=
    isExtremelyAmenable_aut_rat_order
  have hrigram := (kpt_extremelyAmenable_iff_rigidRamseyAge
    isFraisseLimit_rat_order.ultrahomogeneous hlf).mp hEA
  exact ⟨hEA, hrigram.1, hrigram.2⟩

end PestovTheorem

/-! ### 5. The Linearly Ordered Random Graph -/

section OrderedRandomGraph

/-- The two binary relation symbols of the language of linearly ordered graphs: strict linear
order `lt` and graph adjacency `adj`. -/
inductive OrderedGraphRel : Type
  | lt : OrderedGraphRel
  | adj : OrderedGraphRel
  deriving DecidableEq

/-- The relational first-order language `orderedGraphLang` with two binary relation symbols
`lt` (strict linear order) and `adj` (graph adjacency). -/
@[expose]
def orderedGraphLang : Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 2 => OrderedGraphRel
    | _ => PEmpty

/-- `orderedGraphLang` is a purely relational language. -/
scoped instance orderedGraphLang_isRelational : orderedGraphLang.IsRelational :=
  fun _ ↦ ⟨fun f ↦ f.elim⟩

/-- The strict linear order binary relation symbol in `orderedGraphLang`. -/
@[expose]
def orderedGraphLt : orderedGraphLang.Relations 2 :=
  OrderedGraphRel.lt

/-- The graph adjacency binary relation symbol in `orderedGraphLang`. -/
@[expose]
def orderedGraphAdj : orderedGraphLang.Relations 2 :=
  OrderedGraphRel.adj

/-- `orderedGraphLang` has countably many function symbols (in fact none). -/
scoped instance orderedGraphLang_countableFunctions :
    Countable (Σ l, orderedGraphLang.Functions l) :=
  ⟨fun ⟨_, f⟩ ↦ f.elim, fun ⟨_, f⟩ ↦ f.elim⟩

/-- Predicate expressing that an `orderedGraphLang`-structure `A` is a finite linearly ordered
simple graph: `Finite A`, `orderedGraphLt` is a strict linear order, and `orderedGraphAdj` is
irreflexive and symmetric. -/
def IsFiniteOrderedGraph (A : Type w) [orderedGraphLang.Structure A] : Prop :=
  Finite A ∧
    IsLinearlyOrderedRel orderedGraphLt A ∧
    (∀ x : A, ¬ Structure.RelMap orderedGraphAdj ![x, x]) ∧
    (∀ x y : A, Structure.RelMap orderedGraphAdj ![x, y] →
      Structure.RelMap orderedGraphAdj ![y, x])

/-- Definitional unfolding of `IsFiniteOrderedGraph`. -/
theorem isFiniteOrderedGraph_def (A : Type w) [orderedGraphLang.Structure A] :
    IsFiniteOrderedGraph A =
      (Finite A ∧
        IsLinearlyOrderedRel orderedGraphLt A ∧
        (∀ x : A, ¬ Structure.RelMap orderedGraphAdj ![x, x]) ∧
        (∀ x y : A, Structure.RelMap orderedGraphAdj ![x, y] →
          Structure.RelMap orderedGraphAdj ![y, x])) := by
  unfold IsFiniteOrderedGraph; rfl

/-- Characterization of `IsFiniteOrderedGraph`. -/
theorem isFiniteOrderedGraph_iff {A : Type w} [orderedGraphLang.Structure A] :
    IsFiniteOrderedGraph A ↔
      Finite A ∧
        IsLinearlyOrderedRel orderedGraphLt A ∧
        (∀ x : A, ¬ Structure.RelMap orderedGraphAdj ![x, x]) ∧
        (∀ x y : A, Structure.RelMap orderedGraphAdj ![x, y] →
          Structure.RelMap orderedGraphAdj ![y, x]) := by
  rw [isFiniteOrderedGraph_def]

/-- The class of finite linearly ordered simple graphs in `orderedGraphLang`. -/
def finiteOrderedGraphClass : Set (Bundled.{0} orderedGraphLang.Structure) :=
  {A | IsFiniteOrderedGraph A}

/-- Definitional unfolding of `finiteOrderedGraphClass`. -/
theorem finiteOrderedGraphClass_def :
    finiteOrderedGraphClass = {A : Bundled.{0} orderedGraphLang.Structure |
      IsFiniteOrderedGraph A} := by
  unfold finiteOrderedGraphClass; rfl

/-- Membership characterization of `finiteOrderedGraphClass`. -/
@[simp]
theorem mem_finiteOrderedGraphClass_iff (A : Bundled.{0} orderedGraphLang.Structure) :
    A ∈ finiteOrderedGraphClass ↔ IsFiniteOrderedGraph A := by
  rw [finiteOrderedGraphClass_def]; rfl

private lemma map_orderedGraphLt {A B : Type*} [orderedGraphLang.Structure A]
    [orderedGraphLang.Structure B] (f : A ↪[orderedGraphLang] B) (x y : A) :
    Structure.RelMap orderedGraphLt ![f x, f y] ↔ Structure.RelMap orderedGraphLt ![x, y] := by
  have hcomp : (⇑f ∘ ![x, y]) = ![f x, f y] := fin2_eta _
  simpa [hcomp] using f.map_rel orderedGraphLt ![x, y]

private lemma map_orderedGraphAdj {A B : Type*} [orderedGraphLang.Structure A]
    [orderedGraphLang.Structure B] (f : A ↪[orderedGraphLang] B) (x y : A) :
    Structure.RelMap orderedGraphAdj ![f x, f y] ↔ Structure.RelMap orderedGraphAdj ![x, y] := by
  have hcomp : (⇑f ∘ ![x, y]) = ![f x, f y] := fin2_eta _
  simpa [hcomp] using f.map_rel orderedGraphAdj ![x, y]

/-- Construct an `orderedGraphLang.Structure` from a strict order relation `ltR` and an adjacency
relation `adjR` on `α`. -/
@[instance_reducible]
private def mkOrderedGraphStructure {α : Type*} (ltR adjR : α → α → Prop) :
    orderedGraphLang.Structure α where
  funMap f := f.elim
  RelMap {n} r x :=
    match n, r with
    | 2, .lt => ltR (x 0) (x 1)
    | 2, .adj => adjR (x 0) (x 1)

private def mkOrderedGraphEmbedding {A B : Type*} [orderedGraphLang.Structure A]
    [orderedGraphLang.Structure B] (f : A → B) (hinj : Function.Injective f)
    (hlt : ∀ x y : A, Structure.RelMap orderedGraphLt ![f x, f y] ↔
      Structure.RelMap orderedGraphLt ![x, y])
    (hadj : ∀ x y : A, Structure.RelMap orderedGraphAdj ![f x, f y] ↔
      Structure.RelMap orderedGraphAdj ![x, y]) :
    A ↪[orderedGraphLang] B where
  toFun := f
  inj' := hinj
  map_fun' {n} fn := isEmptyElim fn
  map_rel' {n} r x := by
    match n, r with
    | 2, .lt =>
      rw [fin2_eta x]
      have hcomp : (f ∘ ![x 0, x 1]) = ![f (x 0), f (x 1)] := fin2_eta _
      rw [hcomp]
      exact hlt (x 0) (x 1)
    | 2, .adj =>
      rw [fin2_eta x]
      have hcomp : (f ∘ ![x 0, x 1]) = ![f (x 0), f (x 1)] := fin2_eta _
      rw [hcomp]
      exact hadj (x 0) (x 1)

private def mkOrderedGraphEquiv {A B : Type*} [orderedGraphLang.Structure A]
    [orderedGraphLang.Structure B] (e : A ≃ B)
    (hlt : ∀ x y : A, Structure.RelMap orderedGraphLt ![e x, e y] ↔
      Structure.RelMap orderedGraphLt ![x, y])
    (hadj : ∀ x y : A, Structure.RelMap orderedGraphAdj ![e x, e y] ↔
      Structure.RelMap orderedGraphAdj ![x, y]) :
    A ≃[orderedGraphLang] B where
  toEquiv := e
  map_fun' {n} fn := isEmptyElim fn
  map_rel' {n} r x := by
    match n, r with
    | 2, .lt =>
      rw [fin2_eta x]
      have hcomp : (e.toFun ∘ ![x 0, x 1]) = ![e (x 0), e (x 1)] := fin2_eta _
      rw [hcomp]
      exact hlt (x 0) (x 1)
    | 2, .adj =>
      rw [fin2_eta x]
      have hcomp : (e.toFun ∘ ![x 0, x 1]) = ![e (x 0), e (x 1)] := fin2_eta _
      rw [hcomp]
      exact hadj (x 0) (x 1)

/-- `finiteOrderedGraphClass` is nonempty, finitely generated, and essentially countable. -/
theorem orderedGraphClass_base_properties :
    finiteOrderedGraphClass.Nonempty ∧
      (∀ A ∈ finiteOrderedGraphClass, Structure.FG orderedGraphLang A) ∧
      (Quotient.mk' '' finiteOrderedGraphClass).Countable := by
  classical
  refine ⟨?_, fun A hA ↦ ?_, ?_⟩
  · let str : orderedGraphLang.Structure Unit :=
      mkOrderedGraphStructure (fun _ _ ↦ False) (fun _ _ ↦ False)
    refine ⟨⟨Unit, str⟩, ?_⟩
    rw [mem_finiteOrderedGraphClass_iff, isFiniteOrderedGraph_iff]
    refine ⟨inferInstance, ?_, fun _ h ↦ h, fun _ _ h ↦ h⟩
    rw [isLinearlyOrderedRel_iff]
    exact ⟨fun _ h ↦ h, fun _ _ _ h _ ↦ h, fun x y hne ↦ (hne (Subsingleton.elim x y)).elim⟩
  · have : Finite A := hA.1
    exact Structure.FG.of_finite
  · let Key := Σ n : ℕ, (Fin n × Fin n → Bool) × (Fin n × Fin n → Bool)
    let rep : Key → Quotient (Language.equivSetoid (L := orderedGraphLang)) := fun ⟨n, ltB, adjB⟩ ↦
      ⟦⟨Fin n, mkOrderedGraphStructure (fun i j ↦ ltB (i, j) = true)
        (fun i j ↦ adjB (i, j) = true)⟩⟧
    refine (Set.countable_range rep).mono ?_
    rintro _ ⟨A, hA, rfl⟩
    have hAfin : Finite A := hA.1
    have : Fintype A := Fintype.ofFinite A
    let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
    let ltB : Fin (Fintype.card A) × Fin (Fintype.card A) → Bool := fun p ↦
      @decide (Structure.RelMap orderedGraphLt ![e.symm p.1,
        e.symm p.2]) (Classical.propDecidable _)
    let adjB : Fin (Fintype.card A) × Fin (Fintype.card A) → Bool := fun p ↦
      @decide (Structure.RelMap orderedGraphAdj ![e.symm p.1, e.symm p.2])
        (Classical.propDecidable _)
    refine ⟨⟨Fintype.card A, ltB, adjB⟩, Quotient.sound ⟨?_⟩⟩
    let strF : orderedGraphLang.Structure (Fin (Fintype.card A)) :=
      mkOrderedGraphStructure (fun i j ↦ ltB (i, j) = true) (fun i j ↦ adjB (i, j) = true)
    let _ := strF
    exact mkOrderedGraphEquiv e.symm
      (fun i j ↦ by
        change Structure.RelMap orderedGraphLt ![e.symm i, e.symm j] ↔ ltB (i, j) = true
        simp [ltB])
      (fun i j ↦ by
        change Structure.RelMap orderedGraphAdj ![e.symm i, e.symm j] ↔ adjB (i, j) = true
        simp [adjB])

/-- `finiteOrderedGraphClass` satisfies the hereditary property (HP). -/
theorem orderedGraphClass_hereditary :
    Language.Hereditary finiteOrderedGraphClass := by
  intro A hA B hB
  have : Finite A := hA.1
  obtain ⟨e⟩ := hB.2
  rw [mem_finiteOrderedGraphClass_iff, isFiniteOrderedGraph_iff]
  refine ⟨Finite.of_injective e e.injective, hA.2.1.of_embedding e, ?_, ?_⟩
  · intro x hx
    exact hA.2.2.1 (e x) ((map_orderedGraphAdj e x x).mpr hx)
  · intro x y hxy
    exact (map_orderedGraphAdj e y x).mp
      (hA.2.2.2 (e x) (e y) ((map_orderedGraphAdj e x y).mpr hxy))

/-- `finiteOrderedGraphClass` satisfies the joint embedding property (JEP) via ordered disjoint
union (putting all vertices of `A` before all vertices of `B` with no cross edges). -/
theorem orderedGraphClass_jointEmbedding :
    Language.JointEmbedding finiteOrderedGraphClass := by
  intro A hA B hB
  have : Finite A := hA.1
  have : Finite B := hB.1
  let ltSum : A ⊕ B → A ⊕ B → Prop
    | .inl a₁, .inl a₂ => Structure.RelMap orderedGraphLt ![a₁, a₂]
    | .inl _, .inr _ => True
    | .inr _, .inl _ => False
    | .inr b₁, .inr b₂ => Structure.RelMap orderedGraphLt ![b₁, b₂]
  let adjSum : A ⊕ B → A ⊕ B → Prop
    | .inl a₁, .inl a₂ => Structure.RelMap orderedGraphAdj ![a₁, a₂]
    | .inr b₁, .inr b₂ => Structure.RelMap orderedGraphAdj ![b₁, b₂]
    | _, _ => False
  let strSum : orderedGraphLang.Structure (A ⊕ B) := mkOrderedGraphStructure ltSum adjSum
  let _ := strSum
  have hlinSum : IsLinearlyOrderedRel orderedGraphLt (A ⊕ B) := by
    rw [isLinearlyOrderedRel_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro (a | b)
      · exact hA.2.1.irrefl a
      · exact hB.2.1.irrefl b
    · rintro (a₁ | b₁) (a₂ | b₂) (a₃ | b₃) h12 h23
      · exact hA.2.1.trans h12 h23
      · trivial
      · exact False.elim h23
      · trivial
      · exact False.elim h12
      · exact False.elim h12
      · exact False.elim h23
      · exact hB.2.1.trans h12 h23
    · rintro (a₁ | b₁) (a₂ | b₂) hne
      · rcases hA.2.1.trichotomous a₁ a₂ with h | rfl | h
        · exact Or.inl h
        · exact (hne rfl).elim
        · exact Or.inr h
      · exact Or.inl trivial
      · exact Or.inr trivial
      · rcases hB.2.1.trichotomous b₁ b₂ with h | rfl | h
        · exact Or.inl h
        · exact (hne rfl).elim
        · exact Or.inr h
  have hirrSum : ∀ x : A ⊕ B, ¬ Structure.RelMap orderedGraphAdj ![x, x] := by
    rintro (a | b)
    · exact hA.2.2.1 a
    · exact hB.2.2.1 b
  have hsymmSum : ∀ x y : A ⊕ B, Structure.RelMap orderedGraphAdj ![x, y] →
      Structure.RelMap orderedGraphAdj ![y, x] := by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · exact hA.2.2.2 a₁ a₂ h
    · exact h.elim
    · exact h.elim
    · exact hB.2.2.2 b₁ b₂ h
  let eA : A ↪[orderedGraphLang] (A ⊕ B) :=
    mkOrderedGraphEmbedding Sum.inl Sum.inl_injective (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
  let eB : B ↪[orderedGraphLang] (A ⊕ B) :=
    mkOrderedGraphEmbedding Sum.inr Sum.inr_injective (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
  exact ⟨⟨A ⊕ B, strSum⟩, ⟨inferInstance, hlinSum, hirrSum, hsymmSum⟩, ⟨eA⟩, ⟨eB⟩⟩

/-! #### Free Amalgamation of Finite Linearly Ordered Simple Graphs -/

private def ogAmalgRel {A B C : Type*} (f : A → B) (g : A → C) : B ⊕ C → B ⊕ C → Prop
  | .inl b₁, .inl b₂ => b₁ = b₂
  | .inl b, .inr c => ∃ a : A, f a = b ∧ g a = c
  | .inr c, .inl b => ∃ a : A, f a = b ∧ g a = c
  | .inr c₁, .inr c₂ => c₁ = c₂

private def ogAmalgSetoid {A B C : Type*} (f : A → B) (g : A → C)
    (hf : Function.Injective f) (hg : Function.Injective g) : Setoid (B ⊕ C) where
  r := ogAmalgRel f g
  iseqv :=
    { refl := fun x ↦ by cases x <;> rfl
      symm := fun {x y} h ↦ by
        rcases x with b₁ | c₁ <;> rcases y with b₂ | c₂
        · exact h.symm
        · exact h
        · exact h
        · exact h.symm
      trans := fun {x y z} hxy hyz ↦ by
        rcases x with b₁ | c₁ <;> rcases y with b₂ | c₂ <;> rcases z with b₃ | c₃
        · exact hxy.trans hyz
        · obtain rfl : b₁ = b₂ := hxy; exact hyz
        · obtain ⟨a₁, hb₁, hc₁⟩ := hxy; obtain ⟨a₂, hb₂, hc₂⟩ := hyz
          have ha : a₁ = a₂ := hg (hc₁.trans hc₂.symm)
          subst ha; exact hb₁.symm.trans hb₂
        · obtain ⟨a, ha, hb⟩ := hxy; obtain rfl : c₂ = c₃ := hyz; exact ⟨a, ha, hb⟩
        · obtain ⟨a, ha, hb⟩ := hxy; obtain rfl : b₂ = b₃ := hyz; exact ⟨a, ha, hb⟩
        · obtain ⟨a₁, hb₁, hc₁⟩ := hxy; obtain ⟨a₂, hb₂, hc₂⟩ := hyz
          have ha : a₁ = a₂ := hf (hb₁.trans hb₂.symm)
          subst ha; exact hc₁.symm.trans hc₂
        · obtain rfl : c₁ = c₂ := hxy; exact hyz
        · exact hxy.trans hyz }

private lemma ogRank_strictMono {α : Type*} [Fintype α] [LinearOrder α] :
    StrictMono (fun a : α ↦ (Finset.univ.filter (· < a)).card) := fun a b hab ↦ by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.trans hab
  · have ha : a ∈ Finset.univ.filter (· < b) := by simp [hab]
    rw [← heq] at ha
    simp at ha

private lemma ogRk_image_eq {A B : Type*} [Fintype A] [LinearOrder A] [LinearOrder B]
    (f : A ↪o B) (a : A) :
    (Finset.univ.filter (f · ≤ f a)).card + (Finset.univ.filter (f · < f a)).card =
      2 * (Finset.univ.filter (· < a)).card + 1 := by
  have hle : Finset.univ.filter (f · ≤ f a) = insert a (Finset.univ.filter (· < a)) := by
    ext a'; simp [f.le_iff_le, le_iff_eq_or_lt]
  have hlt : Finset.univ.filter (f · < f a) = Finset.univ.filter (· < a) := by
    ext a'; simp [f.lt_iff_lt]
  rw [hle, hlt, Finset.card_insert_of_notMem (by simp)]
  omega

private noncomputable def ogSideKey {A B : Type*} [Fintype A] [Fintype B]
    [LinearOrder A] [LinearOrder B] (f : A ↪o B) (tag : ℕ) (b : B) :
    Lex (ℕ × Lex (ℕ × ℕ)) :=
  let _ := Classical.decPred (fun b' : B ↦ ∃ a : A, f a = b')
  let rk := (Finset.univ.filter (f · ≤ b)).card + (Finset.univ.filter (f · < b)).card
  if ∃ a : A, f a = b then toLex (rk, toLex (1, 0))
  else toLex (rk, toLex (tag, (Finset.univ.filter (· < b)).card))

private lemma ogSideKey_image {A B : Type*} [Fintype A] [Fintype B]
    [LinearOrder A] [LinearOrder B] (f : A ↪o B) (tag : ℕ) (a : A) :
    ogSideKey f tag (f a) =
      toLex (2 * (Finset.univ.filter (· < a)).card + 1, toLex (1, 0)) := by
  have h : ∃ a' : A, f a' = f a := ⟨a, rfl⟩
  simp only [ogSideKey, h, ↓reduceIte, ogRk_image_eq]

private lemma ogSideKey_strictMono {A B : Type*} [Fintype A] [Fintype B]
    [LinearOrder A] [LinearOrder B] (f : A ↪o B) (tag : ℕ) :
    StrictMono (ogSideKey f tag) := fun b₁ b₂ hb ↦ by
  have hle1 : Finset.univ.filter (f · ≤ b₁) ⊆ Finset.univ.filter (f · ≤ b₂) := fun a ha ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha.trans hb.le
  have hle2 : Finset.univ.filter (f · < b₁) ⊆ Finset.univ.filter (f · < b₂) := fun a ha ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha.trans hb
  have hc1 := Finset.card_le_card hle1
  have hc2 := Finset.card_le_card hle2
  rcases Nat.lt_or_eq_of_le (Nat.add_le_add hc1 hc2) with hlt | heq
  · by_cases h1 : ∃ a, f a = b₁ <;> by_cases h2 : ∃ a, f a = b₂ <;>
      simp only [ogSideKey, h1, h2, ↓reduceIte] <;>
      exact Prod.Lex.lt_iff.mpr (Or.inl hlt)
  · have hs1 := Finset.eq_of_subset_of_card_le hle1 (by omega)
    have hs2 := Finset.eq_of_subset_of_card_le hle2 (by omega)
    have hn1 : ¬ ∃ a, f a = b₁ := fun ⟨a, ha⟩ ↦ by
      subst ha
      have m1 : a ∈ Finset.univ.filter (f · ≤ b₂) := by rw [← hs1]; simp
      have m2 : a ∉ Finset.univ.filter (f · < b₂) := by rw [← hs2]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at m1 m2
      exact hb.ne (le_antisymm m1 (not_lt.mp m2))
    have hn2 : ¬ ∃ a, f a = b₂ := fun ⟨a, ha⟩ ↦ by
      subst ha
      have m1 : a ∈ Finset.univ.filter (f · ≤ b₁) := by rw [hs1]; simp
      have m2 : a ∉ Finset.univ.filter (f · < b₁) := by rw [hs2]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at m1 m2
      exact hb.ne (le_antisymm (not_lt.mp m2) m1)
    simp only [ogSideKey, hn1, hn2, ↓reduceIte, heq]
    exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl,
      ogRank_strictMono hb⟩)⟩)

private lemma ogSideKey_eq_cross {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [LinearOrder A] [LinearOrder B] [LinearOrder C] {f : A ↪o B} {g : A ↪o C} {b : B} {c : C}
    (h : ogSideKey f 0 b = ogSideKey g 2 c) : ∃ a : A, f a = b ∧ g a = c := by
  by_cases hb : ∃ a, f a = b <;> by_cases hc : ∃ a, g a = c <;>
    simp only [ogSideKey, hb, hc, ↓reduceIte] at h
  · rcases hb with ⟨a₁, rfl⟩
    rcases hc with ⟨a₂, rfl⟩
    have hfst := congrArg (fun p ↦ (ofLex p).1) h
    rw [ogRk_image_eq f a₁, ogRk_image_eq g a₂] at hfst
    simp only [ofLex_toLex] at hfst
    obtain rfl : a₁ = a₂ := ogRank_strictMono.injective (by omega)
    exact ⟨a₁, rfl, rfl⟩
  all_goals
    have htag := congrArg (fun p ↦ (ofLex (ofLex p).2).1) h
    simp only [ofLex_toLex] at htag
    omega

/-- `finiteOrderedGraphClass` satisfies the amalgamation property (AP) via free amalgamation of
graphs combined with interleaved lexicographic amalgamation of finite linear orders. -/
theorem orderedGraphClass_amalgamation :
    Language.Amalgamation finiteOrderedGraphClass := by
  classical
  intro A B C f g hA hB hC
  have hAfin : Finite A := hA.1
  have hBfin : Finite B := hB.1
  have hCfin : Finite C := hC.1
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  have : Fintype C := Fintype.ofFinite C
  let _ : LinearOrder A :=
    @linearOrderOfSTO A (fun x y ↦ Structure.RelMap orderedGraphLt ![x, y]) hA.2.1
      (Classical.decRel _)
  let _ : LinearOrder B :=
    @linearOrderOfSTO B (fun x y ↦ Structure.RelMap orderedGraphLt ![x, y]) hB.2.1
      (Classical.decRel _)
  let _ : LinearOrder C :=
    @linearOrderOfSTO C (fun x y ↦ Structure.RelMap orderedGraphLt ![x, y]) hC.2.1
      (Classical.decRel _)
  let fOrd : A ↪o B := OrderEmbedding.ofStrictMono f fun a₁ a₂ ha ↦
    (map_orderedGraphLt f a₁ a₂).mpr ha
  let gOrd : A ↪o C := OrderEmbedding.ofStrictMono g fun a₁ a₂ ha ↦
    (map_orderedGraphLt g a₁ a₂).mpr ha
  let s := ogAmalgSetoid f g f.injective g.injective
  let Q := Quotient s
  let key : B ⊕ C → Lex (ℕ × Lex (ℕ × ℕ))
    | .inl b => ogSideKey fOrd 0 b
    | .inr c => ogSideKey gOrd 2 c
  have hkey_wd : ∀ x y : B ⊕ C, s.r x y → key x = key y := by
    rintro (b | c) (b' | c') hxy
    · obtain rfl : b = b' := hxy; rfl
    · rcases hxy with ⟨a, rfl, rfl⟩
      exact (ogSideKey_image fOrd 0 a).trans (ogSideKey_image gOrd 2 a).symm
    · rcases hxy with ⟨a, rfl, rfl⟩
      exact (ogSideKey_image gOrd 2 a).trans (ogSideKey_image fOrd 0 a).symm
    · obtain rfl : c = c' := hxy; rfl
  let keyQ : Q → Lex (ℕ × Lex (ℕ × ℕ)) := Quotient.lift key hkey_wd
  have hkeyQ_inj : Function.Injective keyQ := Quotient.ind₂ fun x y hxy ↦ Quotient.sound <| by
    change key x = key y at hxy
    rcases x with b₁ | c₁ <;> rcases y with b₂ | c₂
    · exact (ogSideKey_strictMono fOrd 0).injective hxy
    · exact ogSideKey_eq_cross hxy
    · rcases ogSideKey_eq_cross hxy.symm with ⟨a, ha, hb⟩; exact ⟨a, ha, hb⟩
    · exact (ogSideKey_strictMono gOrd 2).injective hxy
  let ltQ : Q → Q → Prop := fun q₁ q₂ ↦ keyQ q₁ < keyQ q₂
  let adjQ : Q → Q → Prop := fun q₁ q₂ ↦
    (∃ b₁ b₂ : B, Quotient.mk s (.inl b₁) = q₁ ∧ Quotient.mk s (.inl b₂) = q₂ ∧
      Structure.RelMap orderedGraphAdj ![b₁, b₂]) ∨
    (∃ c₁ c₂ : C, Quotient.mk s (.inr c₁) = q₁ ∧ Quotient.mk s (.inr c₂) = q₂ ∧
      Structure.RelMap orderedGraphAdj ![c₁, c₂])
  let strQ : orderedGraphLang.Structure Q := mkOrderedGraphStructure ltQ adjQ
  let _ := strQ
  have hcross : ∀ {b₁ b₂ : B} {c₁ c₂ : C},
      Quotient.mk s (.inl b₁) = Quotient.mk s (.inr c₁) →
      Quotient.mk s (.inl b₂) = Quotient.mk s (.inr c₂) →
      (Structure.RelMap orderedGraphAdj ![b₁, b₂] ↔
        Structure.RelMap orderedGraphAdj ![c₁, c₂]) := by
    intro b₁ b₂ c₁ c₂ h1 h2
    rcases Quotient.exact h1 with ⟨a₁, rfl, rfl⟩
    rcases Quotient.exact h2 with ⟨a₂, rfl, rfl⟩
    rw [map_orderedGraphAdj f a₁ a₂, map_orderedGraphAdj g a₁ a₂]
  have hlinQ : IsLinearlyOrderedRel orderedGraphLt Q := by
    rw [isLinearlyOrderedRel_iff]
    refine ⟨fun q ↦ lt_irrefl (keyQ q), fun _ _ _ h1 h2 ↦ lt_trans h1 h2, fun q₁ q₂ hne ↦ ?_⟩
    rcases lt_trichotomy (keyQ q₁) (keyQ q₂) with h | h | h
    · exact Or.inl h
    · exact (hne (hkeyQ_inj h)).elim
    · exact Or.inr h
  have hirrQ : ∀ q : Q, ¬ Structure.RelMap orderedGraphAdj ![q, q] := by
    rintro q (⟨b₁, b₂, h1, h2, ha⟩ | ⟨c₁, c₂, h1, h2, ha⟩)
    · have hb : b₁ = b₂ := Quotient.exact (h1.trans h2.symm)
      subst hb
      exact hB.2.2.1 b₁ ha
    · have hc : c₁ = c₂ := Quotient.exact (h1.trans h2.symm)
      subst hc
      exact hC.2.2.1 c₁ ha
  have hsymmQ : ∀ q₁ q₂ : Q, Structure.RelMap orderedGraphAdj ![q₁, q₂] →
      Structure.RelMap orderedGraphAdj ![q₂, q₁] := by
    rintro q₁ q₂ (⟨b₁, b₂, h1, h2, ha⟩ | ⟨c₁, c₂, h1, h2, ha⟩)
    · exact Or.inl ⟨b₂, b₁, h2, h1, hB.2.2.2 b₁ b₂ ha⟩
    · exact Or.inr ⟨c₂, c₁, h2, h1, hC.2.2.2 c₁ c₂ ha⟩
  let eB : B ↪[orderedGraphLang] Q :=
    mkOrderedGraphEmbedding (fun b ↦ Quotient.mk s (.inl b))
      (fun _ _ h ↦ Quotient.exact h)
      (fun b₁ b₂ ↦ (ogSideKey_strictMono fOrd 0).lt_iff_lt)
      (fun b₁ b₂ ↦ ⟨fun h ↦ h.elim
        (fun ⟨b₁', b₂', h1, h2, ha⟩ ↦ by
          have hb1 : b₁' = b₁ := Quotient.exact h1
          have hb2 : b₂' = b₂ := Quotient.exact h2
          subst hb1; subst hb2; exact ha)
        (fun ⟨c₁, c₂, h1, h2, ha⟩ ↦ (hcross h1.symm h2.symm).mpr ha),
        fun ha ↦ Or.inl ⟨b₁, b₂, rfl, rfl, ha⟩⟩)
  let eC : C ↪[orderedGraphLang] Q :=
    mkOrderedGraphEmbedding (fun c ↦ Quotient.mk s (.inr c))
      (fun _ _ h ↦ Quotient.exact h)
      (fun c₁ c₂ ↦ (ogSideKey_strictMono gOrd 2).lt_iff_lt)
      (fun c₁ c₂ ↦ ⟨fun h ↦ h.elim
        (fun ⟨b₁, b₂, h1, h2, ha⟩ ↦ (hcross h1 h2).mp ha)
        (fun ⟨c₁', c₂', h1, h2, ha⟩ ↦ by
          have hc1 : c₁' = c₁ := Quotient.exact h1
          have hc2 : c₂' = c₂ := Quotient.exact h2
          subst hc1; subst hc2; exact ha),
        fun ha ↦ Or.inr ⟨c₁, c₂, rfl, rfl, ha⟩⟩)
  refine ⟨⟨Q, strQ⟩, eB, eC, ⟨inferInstance, hlinQ, hirrQ, hsymmQ⟩, ?_⟩
  ext a
  exact Quotient.sound (s := s) (show ogAmalgRel f g (.inl (f a)) (.inr (g a)) from ⟨a, rfl, rfl⟩)

/-- `finiteOrderedGraphClass` is a Fraïssé class in `orderedGraphLang`. -/
theorem orderedGraphClass_isFraisse :
    Language.IsFraisse finiteOrderedGraphClass where
  is_nonempty := orderedGraphClass_base_properties.1
  FG := orderedGraphClass_base_properties.2.1
  is_essentially_countable := orderedGraphClass_base_properties.2.2
  hereditary := orderedGraphClass_hereditary
  jointEmbedding := orderedGraphClass_jointEmbedding
  amalgamation := orderedGraphClass_amalgamation

/-- Every member of `finiteOrderedGraphClass` is rigid because it is finite and linearly ordered
by `orderedGraphLt`. -/
theorem orderedGraphClass_isRigidClass :
    IsRigidClass orderedGraphLang finiteOrderedGraphClass :=
  isRigidClass_of_isLinearlyOrderedRel orderedGraphLt
    (fun _ hA ↦ hA.1) (fun _ hA ↦ hA.2.1)

private structure SymmetrizedCarrier (α : Type*) where
  val : α

/-- **Nešetřil–Rödl Ramsey Theorem for Finite Linearly Ordered Simple Graphs**:
`finiteOrderedGraphClass` satisfies `HasStructuralRamseyProperty`. -/
theorem orderedGraphClass_hasStructuralRamseyProperty :
    HasStructuralRamseyProperty finiteOrderedGraphClass := by
  rw [hasStructuralRamseyProperty_iff]
  intro r _ A hA B hB
  have : Finite A := hA.1
  have : Finite B := hB.1
  obtain ⟨C₀, hC₀fin, strC₀, hC₀lin, hC₀arrow⟩ :=
    nesetrilRodl_relational orderedGraphLt A B hA.2.1 hB.2.1 r
  let ltC : SymmetrizedCarrier C₀ → SymmetrizedCarrier C₀ → Prop := fun x y ↦
    @Structure.RelMap orderedGraphLang C₀ strC₀ 2 orderedGraphLt ![x.val, y.val]
  let adjC : SymmetrizedCarrier C₀ → SymmetrizedCarrier C₀ → Prop := fun x y ↦
    (ltC x y ∧ @Structure.RelMap orderedGraphLang C₀ strC₀ 2 orderedGraphAdj ![x.val, y.val]) ∨
    (ltC y x ∧ @Structure.RelMap orderedGraphLang C₀ strC₀ 2 orderedGraphAdj ![y.val, x.val])
  let strC : orderedGraphLang.Structure (SymmetrizedCarrier C₀) :=
    mkOrderedGraphStructure ltC adjC
  let _ := strC
  have hfinC : Finite (SymmetrizedCarrier C₀) :=
    Finite.of_equiv C₀ ⟨SymmetrizedCarrier.mk, SymmetrizedCarrier.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩
  have hlinC : IsLinearlyOrderedRel orderedGraphLt (SymmetrizedCarrier C₀) := by
    rw [isLinearlyOrderedRel_iff]
    refine ⟨fun x ↦ hC₀lin.irrefl x.val, fun _ _ _ h1 h2 ↦ hC₀lin.trans h1 h2, fun x y hne ↦ ?_⟩
    rcases hC₀lin.trichotomous x.val y.val with h | h | h
    · exact Or.inl h
    · cases x; cases y; exact (hne (congrArg SymmetrizedCarrier.mk h)).elim
    · exact Or.inr h
  have hCmem : (⟨SymmetrizedCarrier C₀, strC⟩ : Bundled.{0} orderedGraphLang.Structure) ∈
      finiteOrderedGraphClass := by
    rw [mem_finiteOrderedGraphClass_iff, isFiniteOrderedGraph_iff]
    refine ⟨hfinC, hlinC, ?_, ?_⟩
    · rintro x (⟨h, _⟩ | ⟨h, _⟩) <;> exact hC₀lin.irrefl x.val h
    · rintro x y (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
  have hadj_lift : ∀ {D : Bundled.{0} orderedGraphLang.Structure} (hD : D ∈ finiteOrderedGraphClass)
      (e : @Language.Embedding orderedGraphLang D C₀ D.str strC₀) (x y : D),
      adjC ⟨e x⟩ ⟨e y⟩ ↔ Structure.RelMap orderedGraphAdj ![x, y] := by
    intro D hD e x y
    have hlt_e : ∀ u v : D, ltC ⟨e u⟩ ⟨e v⟩ ↔ Structure.RelMap orderedGraphLt ![u, v] := fun u v ↦
      @map_orderedGraphLt D C₀ D.str strC₀ e u v
    have hadj_e : ∀ u v : D,
        @Structure.RelMap orderedGraphLang C₀ strC₀ 2 orderedGraphAdj ![e u, e v] ↔
          Structure.RelMap orderedGraphAdj ![u, v] := fun u v ↦
      @map_orderedGraphAdj D C₀ D.str strC₀ e u v
    constructor
    · rintro (⟨_, h2⟩ | ⟨_, h2⟩)
      · exact (hadj_e x y).mp h2
      · exact hD.2.2.2 y x ((hadj_e y x).mp h2)
    · intro hxy
      rcases hD.2.1.trichotomous x y with hlt | rfl | hgt
      · exact Or.inl ⟨(hlt_e x y).mpr hlt, (hadj_e x y).mpr hxy⟩
      · exact (hD.2.2.1 x hxy).elim
      · exact Or.inr ⟨(hlt_e y x).mpr hgt, (hadj_e y x).mpr (hD.2.2.2 x y hxy)⟩
  let liftEmb : ∀ {D : Bundled.{0} orderedGraphLang.Structure}
      (_ : D ∈ finiteOrderedGraphClass),
      (@Language.Embedding orderedGraphLang D C₀ D.str strC₀) →
        (D ↪[orderedGraphLang] SymmetrizedCarrier C₀) :=
    fun {D} hD e ↦ mkOrderedGraphEmbedding (fun x ↦ ⟨e x⟩)
      (fun _ _ h ↦ e.injective (congrArg SymmetrizedCarrier.val h))
      (fun x y ↦ @map_orderedGraphLt D C₀ D.str strC₀ e x y)
      (fun x y ↦ hadj_lift hD e x y)
  refine ⟨⟨SymmetrizedCarrier C₀, strC⟩, hCmem, ?_⟩
  rw [partitionArrow_iff]
  intro χ
  let χ₀ : (@Language.Embedding orderedGraphLang A C₀ A.str strC₀) → Fin r :=
    fun α ↦ χ (liftEmb hA α)
  obtain ⟨β₀, hβ₀⟩ := (@relPartitionArrow_iff orderedGraphLang A B C₀ A.str B.str strC₀ r).mp
    hC₀arrow χ₀
  refine ⟨liftEmb hB β₀, fun α₁ α₂ ↦ ?_⟩
  have hcomp : ∀ α : A ↪[orderedGraphLang] B,
      (liftEmb hB β₀).comp α = liftEmb hA (β₀.comp α) :=
    fun α ↦ by ext x; rfl
  rw [hcomp α₁, hcomp α₂]
  exact hβ₀ α₁ α₂

/-- The **linearly ordered random graph** `orderedRandomGraph`: the canonical countable
ultrahomogeneous Fraïssé limit of `finiteOrderedGraphClass`. -/
noncomputable def orderedRandomGraph : Bundled.{0} orderedGraphLang.Structure :=
  have := orderedGraphClass_isFraisse
  Language.fraisseLimit orderedGraphLang finiteOrderedGraphClass

/-- `orderedRandomGraph` is countable. -/
scoped instance orderedRandomGraph_countable : Countable orderedRandomGraph :=
  have := orderedGraphClass_isFraisse
  Language.instCountableFraisseLimit

/-- `orderedRandomGraph` is a Fraïssé limit of `finiteOrderedGraphClass`. -/
theorem orderedRandomGraph_isFraisseLimit :
    Language.IsFraisseLimit finiteOrderedGraphClass orderedRandomGraph := by
  have := orderedGraphClass_isFraisse
  exact Language.isFraisseLimit_fraisseLimit

/-- The age of `orderedRandomGraph` equals `finiteOrderedGraphClass`. -/
@[simp]
theorem orderedRandomGraph_age :
    orderedGraphLang.age orderedRandomGraph = finiteOrderedGraphClass :=
  orderedRandomGraph_isFraisseLimit.age

/-- `orderedRandomGraph` is ultrahomogeneous. -/
theorem orderedRandomGraph_isUltrahomogeneous :
    orderedGraphLang.IsUltrahomogeneous orderedRandomGraph :=
  orderedRandomGraph_isFraisseLimit.ultrahomogeneous

/-- **Extreme Amenability of the Automorphism Group of the Linearly Ordered Random Graph**:
`Aut(orderedRandomGraph)` is an extremely amenable Polish group. -/
theorem orderedRandomGraph_aut_extremelyAmenable :
    TauCeti.IsExtremelyAmenable (orderedRandomGraph ≃[orderedGraphLang] orderedRandomGraph) := by
  have hlf : IsLocallyFiniteStructure orderedGraphLang orderedRandomGraph :=
    IsLocallyFiniteStructure.of_isRelational orderedGraphLang orderedRandomGraph
  exact (kpt_fraisseLimit_extremelyAmenable_iff_rigidRamsey
    orderedRandomGraph_isFraisseLimit hlf).mpr
    ⟨orderedGraphClass_isRigidClass, orderedGraphClass_hasStructuralRamseyProperty⟩

/-- Every continuous action of `Aut(orderedRandomGraph)` on a nonempty compact Hausdorff space
admits a global fixed point. -/
theorem orderedRandomGraph_aut_compactFixedPoint
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MulAction (orderedRandomGraph ≃[orderedGraphLang] orderedRandomGraph) X]
    [ContinuousSMul (orderedRandomGraph ≃[orderedGraphLang] orderedRandomGraph) X] :
    ∃ x : X, ∀ g : orderedRandomGraph ≃[orderedGraphLang] orderedRandomGraph, g • x = x :=
  autPointwise_exists_fixedPoint_of_isExtremelyAmenable orderedRandomGraph_aut_extremelyAmenable

end OrderedRandomGraph

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Negative KPT witness on `(ℕ, =)`**: in `Language.empty`, `Fin 2` is non-rigid, the class of
finite sets fails `IsRigidClass` and `HasStructuralRamseyProperty`, and `Aut(ℕ)` is not extremely
amenable. -/
theorem kpt_negative_witness_nat_empty :
    let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
    let _ : Language.empty.Structure ℕ := Language.emptyStructure
    ¬ IsRigidStructure Language.empty (Fin 2) ∧
      ¬ IsRigidClass Language.empty {A : Bundled.{0} Language.empty.Structure | Finite A} ∧
      ¬ HasStructuralRamseyProperty {A : Bundled.{0} Language.empty.Structure | Finite A} ∧
      ¬ TauCeti.IsExtremelyAmenable (ℕ ≃[Language.empty] ℕ) := by
  let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  have hnotrig : ¬ IsRigidStructure Language.empty (Fin 2) := by
    rw [isRigidStructure_iff]
    push Not
    let swap : Fin 2 ≃[Language.empty] Fin 2 :=
      { toEquiv := _root_.Equiv.swap (0 : Fin 2) 1
        map_fun' := fun {n} f ↦ isEmptyElim f
        map_rel' := fun {n} r ↦ isEmptyElim r }
    refine ⟨swap, fun heq ↦ ?_⟩
    have h0 := DFunLike.congr_fun heq (0 : Fin 2)
    exact absurd h0 (by decide)
  have hnotrigClass :
      ¬ IsRigidClass Language.empty {A : Bundled.{0} Language.empty.Structure | Finite A} :=
    fun hrig ↦ hnotrig (hrig ⟨Fin 2, Language.emptyStructure⟩ inferInstance)
  have hnotram :
      ¬ HasStructuralRamseyProperty {A : Bundled.{0} Language.empty.Structure | Finite A} :=
    fun hram ↦ not_isRamseyClass_empty_finite
      (hasStructuralRamseyProperty_iff_isRamseyClass.mp hram)
  exact ⟨hnotrig, hnotrigClass, hnotram, not_isExtremelyAmenable_aut_nat_empty⟩

/-- **Sharpness witness separating unordered finite simple graphs from linearly ordered ones**:
the 2-vertex complete graph $K_2$ on `Fin 2` in `Language.graph` is non-rigid, hence no class
of unordered simple graphs containing $K_2$ satisfies `HasStructuralRamseyProperty`. -/
theorem kpt_sharpness_unordered_K2_not_rigid :
    let _ : Language.graph.Structure (Fin 2) := (⊤ : SimpleGraph (Fin 2)).structure
    ¬ IsRigidStructure Language.graph (Fin 2) ∧
      ∀ K : Set (Bundled.{0} Language.graph.Structure),
        (⟨Fin 2, (⊤ : SimpleGraph (Fin 2)).structure⟩ :
          Bundled.{0} Language.graph.Structure) ∈ K →
        ¬ HasStructuralRamseyProperty K := by
  let _ : Language.graph.Structure (Fin 2) := (⊤ : SimpleGraph (Fin 2)).structure
  have hnotrig : ¬ IsRigidStructure Language.graph (Fin 2) := by
    rw [isRigidStructure_iff]
    push Not
    let swap : Fin 2 ≃[Language.graph] Fin 2 :=
      { toEquiv := _root_.Equiv.swap (0 : Fin 2) 1
        map_fun' := fun {n} f ↦ isEmptyElim f
        map_rel' := fun {n} r x ↦ by
          match n, r with
          | 2, .adj =>
            rw [fin2_eta x]
            change (⊤ : SimpleGraph (Fin 2)).Adj (_root_.Equiv.swap (0 : Fin 2) 1 (x 0))
                (_root_.Equiv.swap (0 : Fin 2) 1 (x 1)) ↔
              (⊤ : SimpleGraph (Fin 2)).Adj (x 0) (x 1)
            simp only [SimpleGraph.top_adj, ne_eq]
            exact (_root_.Equiv.swap (0 : Fin 2) 1).injective.ne_iff }
    refine ⟨swap, fun heq ↦ ?_⟩
    have h0 := DFunLike.congr_fun heq (0 : Fin 2)
    exact absurd h0 (by decide)
  exact ⟨hnotrig, fun K hK hram ↦ hnotrig (hram.isRigidClass _ hK)⟩

/-- **Positive KPT witness bundle**: both `(ℚ, <)` and `orderedRandomGraph` have Polish extremely
amenable automorphism groups and rigid structural Ramsey ages. -/
theorem kpt_positive_witnesses_rat_and_orderedRandomGraph :
    let _ : Language.strictOrder.Structure ℚ := Language.strictOrderStructure ℚ
    (PolishSpace (ℚ ≃[Language.strictOrder] ℚ) ∧
        TauCeti.IsExtremelyAmenable (ℚ ≃[Language.strictOrder] ℚ)) ∧
      (PolishSpace (orderedRandomGraph ≃[orderedGraphLang] orderedRandomGraph) ∧
        IsRigidClass orderedGraphLang (orderedGraphLang.age orderedRandomGraph) ∧
        HasStructuralRamseyProperty (orderedGraphLang.age orderedRandomGraph) ∧
        TauCeti.IsExtremelyAmenable
          (orderedRandomGraph ≃[orderedGraphLang] orderedRandomGraph)) := by
  let _ : Language.strictOrder.Structure ℚ := Language.strictOrderStructure ℚ
  refine ⟨⟨AutPolish_polishSpace ℚ, pestov_autQ_extremelyAmenable⟩,
    ⟨AutPolish_polishSpace orderedRandomGraph, ?_, ?_, orderedRandomGraph_aut_extremelyAmenable⟩⟩
  · rw [orderedRandomGraph_age]; exact orderedGraphClass_isRigidClass
  · rw [orderedRandomGraph_age]; exact orderedGraphClass_hasStructuralRamseyProperty

end Witnesses

end PaperLib.ModelTheory.MorleyKPTValued
