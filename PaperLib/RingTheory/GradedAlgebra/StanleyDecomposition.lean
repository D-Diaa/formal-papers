/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Submonoid.Pointwise
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.UpperLower.Closure
import TauCeti.Algebra.MonoidAlgebra.Grading

/-!
# Stanley Decompositions of Additive Monoids and Hilbert Multiplicity

This module develops Stanley spaces and finite Stanley decompositions of additive commutative
monoids, the rational Hilbert series and internal vector-space decompositions of $\mathbb{N}$-graded
monoid algebras, Stanley's pole-order and multiplicity formulas at $z = 1$, and combinatorial
construction principles via support intervals in $\mathbb{N}^X$, lower-set boolean-interval
partitions of finite posets, and set-theoretic sections of monoid surjections, proved under
standard Lean axioms.

## Main references

* R. P. Stanley (1982), *Linear Diophantine equations and local cohomology*, Invent. Math.
  **68**(2), 175–193 (Theorem 5.2).
* E. Miller and B. Sturmfels (2005), *Combinatorial Commutative Algebra*, GTM 227, Ch. 7–8.

## Main declarations

* `PowerSeries.evalReal`, `PowerSeries.SummableOnUnitInterval`, `PowerSeries.HasAtMostPoleAtOne`,
  `PowerSeries.poleOrderAtOne`, `PowerSeries.multiplicityAtOne`,
  `PowerSeries.poleOrderAtOne_eq_and_multiplicityAtOne_eq`.
* `AddMonoidAlgebra.finsetSumElem`, `AddMonoidAlgebra.natSpan`,
  `AddMonoidAlgebra.IsNatLinearIndependent`, `AddMonoidAlgebra.IsStanleySpace`,
  `AddMonoidAlgebra.stanleySpace`, `AddMonoidAlgebra.IsStanleyDecomposition`,
  `AddMonoidAlgebra.IsStanleyDecomposition.existsUnique_repr`,
  `AddMonoidAlgebra.isStanleyDecomposition_of_existsUnique`,
  `AddMonoidAlgebra.IsStanleyDecomposition.nonempty_index`.
* `AddMonoidAlgebra.monoidGradedPiece`, `AddMonoidAlgebra.finrank_monoidGradedPiece`,
  `AddMonoidAlgebra.isInternal_monoidGradedPiece`, `AddMonoidAlgebra.stanleySubmodule`,
  `AddMonoidAlgebra.IsStanleyDecomposition.isInternal_stanleySubmodule`,
  `AddMonoidAlgebra.monoidHilbertSeries`, `AddMonoidAlgebra.IsStanleyDecomposition.finite_fiber`,
  `AddMonoidAlgebra.IsStanleyDecomposition.monoidHilbertSeries_eq`,
  `AddMonoidAlgebra.IsStanleyDecomposition.summableOnUnitInterval_monoidHilbertSeries`,
  `AddMonoidAlgebra.IsStanleyDecomposition.evalReal_monoidHilbertSeries`,
  `AddMonoidAlgebra.IsStanleyDecomposition.poleOrderAtOne_monoidHilbertSeries`,
  `AddMonoidAlgebra.IsStanleyDecomposition.multiplicityAtOne_monoidHilbertSeries`.
* `AddMonoidAlgebra.natPiSupp`, `AddMonoidAlgebra.natPiIndicator`, `AddMonoidAlgebra.natPiBasis`,
  `AddMonoidAlgebra.isStanleyDecomposition_preimage_natPiSupp`, `LowerSet.maximals`,
  `LowerSet.toFinset'`, `LowerSet.existsUnique_mem_Icc_maximals`,
  `LowerSet.pairwiseDisjoint_Icc_maximals`, `LowerSet.univ_eq_iUnion_Icc_maximals`,
  `AddMonoidAlgebra.freeMonoidLift`, `AddMonoidAlgebra.isStanleyDecomposition_of_section`,
  `AddMonoidAlgebra.isStanleyDecomposition_of_section_natPiBasis`.
* `AddMonoidAlgebra.isStanleyDecomposition_natProd`, `AddMonoidAlgebra.poleOrderAtOne_natProd`,
  `AddMonoidAlgebra.multiplicityAtOne_natProd`,
  `AddMonoidAlgebra.poleOrderAtOne_evenNatSubmonoid`,
  `AddMonoidAlgebra.multiplicityAtOne_evenNatSubmonoid`.
-/

public section

/-! ### 1. Analytic Pole Order and Multiplicity at `z = 1` -/

namespace PowerSeries

open Filter

/-- Real evaluation `∑' t : ℕ, coeff t F * z ^ t` of a real formal power series `F` at `z : ℝ`. -/
noncomputable def evalReal (F : PowerSeries ℝ) (z : ℝ) : ℝ :=
  ∑' t : ℕ, PowerSeries.coeff t F * z ^ t

theorem evalReal_def (F : PowerSeries ℝ) (z : ℝ) :
    F.evalReal z = ∑' t : ℕ, PowerSeries.coeff t F * z ^ t := by rfl

/-- A real formal power series `F` is summable on `(0, 1)` if `t ↦ coeff t F * z ^ t` is summable
for every `z ∈ Set.Ioo 0 1`. -/
def SummableOnUnitInterval (F : PowerSeries ℝ) : Prop :=
  ∀ z ∈ Set.Ioo (0 : ℝ) 1, Summable fun t : ℕ ↦ PowerSeries.coeff t F * z ^ t

theorem summableOnUnitInterval_def (F : PowerSeries ℝ) :
    F.SummableOnUnitInterval ↔
      ∀ z ∈ Set.Ioo (0 : ℝ) 1, Summable fun t : ℕ ↦ PowerSeries.coeff t F * z ^ t := by rfl

@[simp, grind =]
theorem summableOnUnitInterval_iff {F : PowerSeries ℝ} :
    F.SummableOnUnitInterval ↔
      ∀ z ∈ Set.Ioo (0 : ℝ) 1, Summable fun t : ℕ ↦ PowerSeries.coeff t F * z ^ t := by rfl

/-- A real formal power series `F` has a pole of order at most `k` at `z = 1` if it is summable on
`(0, 1)` and `(1 - z) ^ k * F.evalReal z` converges to a finite real limit as `z → 1⁻`. -/
def HasAtMostPoleAtOne (F : PowerSeries ℝ) (k : ℕ) : Prop :=
  F.SummableOnUnitInterval ∧
    ∃ L : ℝ, Filter.Tendsto (fun z : ℝ ↦ (1 - z) ^ k * F.evalReal z)
      (nhdsWithin 1 (Set.Iio 1)) (nhds L)

theorem hasAtMostPoleAtOne_def (F : PowerSeries ℝ) (k : ℕ) :
    F.HasAtMostPoleAtOne k ↔
      F.SummableOnUnitInterval ∧
        ∃ L : ℝ, Filter.Tendsto (fun z : ℝ ↦ (1 - z) ^ k * F.evalReal z)
          (nhdsWithin 1 (Set.Iio 1)) (nhds L) := by rfl

@[simp, grind =]
theorem hasAtMostPoleAtOne_iff {F : PowerSeries ℝ} {k : ℕ} :
    F.HasAtMostPoleAtOne k ↔
      F.SummableOnUnitInterval ∧
        ∃ L : ℝ, Filter.Tendsto (fun z : ℝ ↦ (1 - z) ^ k * F.evalReal z)
          (nhdsWithin 1 (Set.Iio 1)) (nhds L) := by rfl

/-- The analytic pole order of `F` at `z = 1`, defined as `sInf {k | F.HasAtMostPoleAtOne k}`. -/
noncomputable def poleOrderAtOne (F : PowerSeries ℝ) : ℕ :=
  sInf {k : ℕ | F.HasAtMostPoleAtOne k}

theorem poleOrderAtOne_def (F : PowerSeries ℝ) :
    F.poleOrderAtOne = sInf {k : ℕ | F.HasAtMostPoleAtOne k} := by rfl

/-- The analytic multiplicity of `F` at `z = 1`, defined as the left-hand limit of
`(1 - z) ^ F.poleOrderAtOne * F.evalReal z` as `z → 1⁻`. -/
noncomputable def multiplicityAtOne (F : PowerSeries ℝ) : ℝ :=
  limUnder (nhdsWithin 1 (Set.Iio 1)) (fun z : ℝ ↦ (1 - z) ^ F.poleOrderAtOne * F.evalReal z)

theorem multiplicityAtOne_def (F : PowerSeries ℝ) :
    F.multiplicityAtOne =
      limUnder (nhdsWithin 1 (Set.Iio 1))
        (fun z : ℝ ↦ (1 - z) ^ F.poleOrderAtOne * F.evalReal z) := by rfl

/-- If `F` is summable on `(0, 1)` and `(1 - z) ^ d * F.evalReal z` tends to a nonzero real limit
`L ≠ 0` as `z → 1⁻`, then `F.poleOrderAtOne = d` and `F.multiplicityAtOne = L`. -/
theorem poleOrderAtOne_eq_and_multiplicityAtOne_eq {F : PowerSeries ℝ} {d : ℕ} {L : ℝ}
    (hsum : F.SummableOnUnitInterval) (hL : L ≠ 0)
    (htend : Filter.Tendsto (fun z : ℝ ↦ (1 - z) ^ d * F.evalReal z)
      (nhdsWithin 1 (Set.Iio 1)) (nhds L)) :
    F.poleOrderAtOne = d ∧ F.multiplicityAtOne = L := by
  have hd : F.HasAtMostPoleAtOne d := ⟨hsum, L, htend⟩
  have hpole : F.poleOrderAtOne = d := by
    rw [poleOrderAtOne_def]
    refine le_antisymm (Nat.sInf_le hd) (le_csInf ⟨d, hd⟩ fun k hk ↦ ?_)
    by_contra! hkd
    rcases hk with ⟨_, M, hM⟩
    have hc : Continuous fun z : ℝ ↦ (1 - z) ^ (d - k) := by fun_prop
    have hval : (1 - (1 : ℝ)) ^ (d - k) = 0 := by
      rw [sub_self, zero_pow (Nat.sub_ne_zero_of_lt hkd)]
    have hmul := (tendsto_nhdsWithin_of_tendsto_nhds (hval ▸ hc.tendsto 1)).mul hM
    rw [zero_mul, show (fun z : ℝ ↦ (1 - z) ^ (d - k) * ((1 - z) ^ k * F.evalReal z)) =
        fun z : ℝ ↦ (1 - z) ^ d * F.evalReal z by
      ext z; rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hkd.le]] at hmul
    exact hL (tendsto_nhds_unique htend hmul)
  exact ⟨hpole, by rw [multiplicityAtOne_def, hpole]; exact htend.limUnder_eq⟩

end PowerSeries

/-! ### 2. Stanley Spaces and Stanley Decompositions of Additive Monoids -/

namespace AddMonoidAlgebra

open Function
open scoped Pointwise

section StanleyDefs

variable {S : Type*} [AddCommMonoid S]

/-- The sum `∑ s ∈ A, s` of the elements of a finite subset `A ⊆ S`. -/
def finsetSumElem (A : Finset S) : S := ∑ s ∈ A, s

theorem finsetSumElem_def (A : Finset S) : finsetSumElem A = ∑ s ∈ A, s := by rfl

@[simp, grind =]
theorem finsetSumElem_empty : finsetSumElem (∅ : Finset S) = 0 := by
  rw [finsetSumElem_def, Finset.sum_empty]

@[simp, grind =]
theorem finsetSumElem_singleton (s : S) : finsetSumElem ({s} : Finset S) = s := by
  rw [finsetSumElem_def, Finset.sum_singleton]

/-- For disjoint finite subsets `A` and `B`, `finsetSumElem (A ∪ B)` splits additively. -/
theorem finsetSumElem_union_disjoint [DecidableEq S] {A B : Finset S} (h : Disjoint A B) :
    finsetSumElem (A ∪ B) = finsetSumElem A + finsetSumElem B := by
  rw [finsetSumElem_def, finsetSumElem_def, finsetSumElem_def, Finset.sum_union h]

/-- An additive homomorphism injective on `A` maps `finsetSumElem A` to
`finsetSumElem (A.image f)`. -/
theorem map_finsetSumElem {S' : Type*} [AddCommMonoid S'] [DecidableEq S'] (f : S →+ S')
    {A : Finset S} (hf : Set.InjOn f A) :
    f (finsetSumElem A) = finsetSumElem (A.image f) := by
  rw [finsetSumElem_def, finsetSumElem_def, map_sum, Finset.sum_image hf]

/-- The additive submonoid `ℕ B` of `S` generated by a finite subset `B`. -/
def natSpan (B : Finset S) : AddSubmonoid S := AddSubmonoid.closure (B : Set S)

theorem natSpan_def (B : Finset S) : natSpan B = AddSubmonoid.closure (B : Set S) := by rfl

/-- Membership in `natSpan B` is equivalent to admitting an `ℕ`-linear combination over `B`. -/
theorem mem_natSpan_iff_exists_fun {B : Finset S} {s : S} :
    s ∈ natSpan B ↔ ∃ n : B → ℕ, s = ∑ b : B, n b • (b : S) := by
  rw [natSpan_def]
  refine ⟨fun hs ↦ AddSubmonoid.closure_induction (fun x hx ↦ ?_) ⟨0, by simp⟩
    (fun _ _ _ _ ⟨nx, hnx⟩ ⟨ny, hny⟩ ↦ ⟨nx + ny, by
      simp [hnx, hny, Pi.add_apply, add_nsmul, Finset.sum_add_distrib]⟩) hs,
    fun ⟨n, hn⟩ ↦ hn ▸ sum_mem fun b _ ↦ nsmul_mem (AddSubmonoid.subset_closure b.2) (n b)⟩
  classical
  refine ⟨Pi.single ⟨x, hx⟩ 1, ?_⟩
  rw [Finset.sum_eq_single ⟨x, hx⟩]; · simp
  · intro b _ hb; simp [hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- A finite subset `B ⊆ S` is `ℕ`-linearly independent if `n ↦ ∑ b : B, n b • b` is injective. -/
def IsNatLinearIndependent (B : Finset S) : Prop :=
  Function.Injective (fun n : B → ℕ ↦ ∑ b : B, n b • (b : S))

theorem isNatLinearIndependent_def (B : Finset S) :
    IsNatLinearIndependent B ↔ Function.Injective (fun n : B → ℕ ↦ ∑ b : B, n b • (b : S)) := by
  rfl

@[simp, grind =]
theorem isNatLinearIndependent_iff {B : Finset S} :
    IsNatLinearIndependent B ↔ Function.Injective (fun n : B → ℕ ↦ ∑ b : B, n b • (b : S)) := by
  rfl

/-- A pair `(a, B)` forms a valid Stanley space in `S` if `B` is `ℕ`-linearly independent and the
translated parametrization `n ↦ a + ∑ b : B, n b • b` is injective. -/
def IsStanleySpace (a : S) (B : Finset S) : Prop :=
  IsNatLinearIndependent B ∧ Function.Injective (fun n : B → ℕ ↦ a + ∑ b : B, n b • (b : S))

theorem isStanleySpace_def (a : S) (B : Finset S) :
    IsStanleySpace a B ↔
      IsNatLinearIndependent B ∧
        Function.Injective (fun n : B → ℕ ↦ a + ∑ b : B, n b • (b : S)) := by rfl

@[simp, grind =]
theorem isStanleySpace_iff {a : S} {B : Finset S} :
    IsStanleySpace a B ↔
      IsNatLinearIndependent B ∧
        Function.Injective (fun n : B → ℕ ↦ a + ∑ b : B, n b • (b : S)) := by rfl

/-- Over any additive commutative monoid, injectivity of `n ↦ a + ∑ b : B, n b • b` already
yields `IsStanleySpace a B`. -/
theorem isStanleySpace_of_injective {a : S} {B : Finset S}
    (hinj : Function.Injective (fun n : B → ℕ ↦ a + ∑ b : B, n b • (b : S))) :
    IsStanleySpace a B :=
  ⟨fun _ _ h ↦ hinj (congrArg (a + ·) h), hinj⟩

/-- In an additively cancellative commutative monoid, `IsStanleySpace a B` is equivalent to
`IsNatLinearIndependent B`. -/
theorem isStanleySpace_iff_of_isCancelAdd [IsCancelAdd S] (a : S) (B : Finset S) :
    IsStanleySpace a B ↔ IsNatLinearIndependent B :=
  ⟨And.left, fun h ↦ ⟨h, (add_right_injective a).comp h⟩⟩

/-- The Stanley space `a + ℕ B ⊆ S` parametrized by `(a, B)`. -/
def stanleySpace (a : S) (B : Finset S) : Set S :=
  Set.range (fun n : B → ℕ ↦ a + ∑ b : B, n b • (b : S))

theorem stanleySpace_def (a : S) (B : Finset S) :
    stanleySpace a B = Set.range (fun n : B → ℕ ↦ a + ∑ b : B, n b • (b : S)) := by rfl

@[simp, grind =]
theorem mem_stanleySpace_iff {a : S} {B : Finset S} {s : S} :
    s ∈ stanleySpace a B ↔ ∃ n : B → ℕ, a + ∑ b : B, n b • (b : S) = s := by
  rw [stanleySpace_def, Set.mem_range]

/-- The Stanley space `stanleySpace a B` coincides with the pointwise translate `a +ᵥ natSpan B`. -/
theorem stanleySpace_eq_vadd_natSpan (a : S) (B : Finset S) :
    stanleySpace a B = a +ᵥ (natSpan B : Set S) := by
  ext s; rw [mem_stanleySpace_iff, Set.mem_vadd_set]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨_, mem_natSpan_iff_exists_fun.mpr ⟨n, rfl⟩, hn⟩,
    fun ⟨_, ht, hs⟩ ↦ let ⟨n, hn⟩ := mem_natSpan_iff_exists_fun.mp ht; ⟨n, hn ▸ hs⟩⟩

/-- A family `(a_i, B_i)_{i : ι}` is a Stanley decomposition of `T ⊆ S` if the index type `ι` is
finite, every `(a_i, B_i)` is a valid Stanley space, and `stanleySpace (a i) (B i)` are pairwise
disjoint with union `T`. -/
def IsStanleyDecomposition {ι : Type*} (T : Set S) (a : ι → S) (B : ι → Finset S) : Prop :=
  Finite ι ∧
    (∀ i : ι, IsStanleySpace (a i) (B i)) ∧
    Pairwise (Disjoint on fun i : ι ↦ stanleySpace (a i) (B i)) ∧
    T = ⋃ i : ι, stanleySpace (a i) (B i)

theorem isStanleyDecomposition_def {ι : Type*} (T : Set S) (a : ι → S) (B : ι → Finset S) :
    IsStanleyDecomposition T a B ↔
      Finite ι ∧
        (∀ i : ι, IsStanleySpace (a i) (B i)) ∧
        Pairwise (Disjoint on fun i : ι ↦ stanleySpace (a i) (B i)) ∧
        T = ⋃ i : ι, stanleySpace (a i) (B i) := by rfl

@[simp, grind =]
theorem isStanleyDecomposition_iff {ι : Type*} {T : Set S} {a : ι → S} {B : ι → Finset S} :
    IsStanleyDecomposition T a B ↔
      Finite ι ∧
        (∀ i : ι, IsStanleySpace (a i) (B i)) ∧
        Pairwise (Disjoint on fun i : ι ↦ stanleySpace (a i) (B i)) ∧
        T = ⋃ i : ι, stanleySpace (a i) (B i) := by rfl

/-- Every element `s ∈ T` of a Stanley decomposition admits a unique representation `(i, n)` with
`s = a i + ∑ b : B i, n b • b`. -/
theorem IsStanleyDecomposition.existsUnique_repr {ι : Type*} {T : Set S}
    {a : ι → S} {B : ι → Finset S} (hD : IsStanleyDecomposition T a B) {s : S} (hs : s ∈ T) :
    ∃! p : Σ i : ι, (B i → ℕ), s = a p.1 + ∑ b : B p.1, p.2 b • (b : S) := by
  rcases hD with ⟨_, hS, hdisj, hT⟩
  rcases Set.mem_iUnion.mp (hT ▸ hs) with ⟨i, hsi⟩
  rcases mem_stanleySpace_iff.mp hsi with ⟨n, rfl⟩
  refine ⟨⟨i, n⟩, rfl, fun ⟨j, m⟩ hjm ↦ ?_⟩
  dsimp only at hjm
  have hij : i = j := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne)
      (mem_stanleySpace_iff.mpr ⟨n, rfl⟩) (mem_stanleySpace_iff.mpr ⟨m, hjm.symm⟩)
  subst hij
  have hmn : m = n := (hS i).2 hjm.symm
  subst hmn; rfl

/-- Unique-representation criterion for a finite family `(a_i, B_i)` to form a Stanley
decomposition of `T`. -/
theorem isStanleyDecomposition_of_existsUnique {ι : Type*} [Finite ι] {T : Set S}
    {a : ι → S} {B : ι → Finset S}
    (hmem : ∀ (i : ι) (n : B i → ℕ), a i + ∑ b : B i, n b • (b : S) ∈ T)
    (huniq : ∀ s ∈ T, ∃! p : Σ i : ι, (B i → ℕ), s = a p.1 + ∑ b : B p.1, p.2 b • (b : S)) :
    IsStanleyDecomposition T a B := by
  refine ⟨‹Finite ι›, fun i ↦ isStanleySpace_of_injective fun n₁ n₂ hn ↦ ?_,
    fun i j hij ↦ ?_, ?_⟩
  · exact eq_of_heq (Sigma.mk.inj ((huniq _ (hmem i n₁)).unique rfl hn)).2
  · rw [Function.onFun, Set.disjoint_left]
    intro s hs₁ hs₂
    rcases mem_stanleySpace_iff.mp hs₁ with ⟨n₁, rfl⟩
    rcases mem_stanleySpace_iff.mp hs₂ with ⟨n₂, hn₂⟩
    exact hij (Sigma.mk.inj ((huniq _ (hmem i n₁)).unique rfl hn₂.symm)).1
  · ext s; rw [Set.mem_iUnion]
    exact ⟨fun hs ↦
        let ⟨⟨i, n⟩, hn⟩ := (huniq s hs).exists
        ⟨i, mem_stanleySpace_iff.mpr ⟨n, hn.symm⟩⟩,
      fun ⟨i, hsi⟩ ↦ let ⟨n, hn⟩ := mem_stanleySpace_iff.mp hsi; hn ▸ hmem i n⟩

/-- The index type of a Stanley decomposition of a nonempty subset `T ⊆ S` is nonempty. -/
theorem IsStanleyDecomposition.nonempty_index {ι : Type*} {T : Set S}
    {a : ι → S} {B : ι → Finset S} (hD : IsStanleyDecomposition T a B) (hT : T.Nonempty) :
    Nonempty ι := by
  rcases hT with ⟨s, hs⟩
  exact ⟨(Set.mem_iUnion.mp (hD.2.2.2 ▸ hs)).choose⟩

end StanleyDefs

/-! ### 3. Semigroup-Ring Hilbert Series and Stanley's Multiplicity Formula -/

section HilbertSeries

variable {S : Type*} [AddCommMonoid S]

/-- The degree-`t` homogeneous `k`-subspace of `AddMonoidAlgebra k S` under `deg : S →+ ℕ`. -/
noncomputable def monoidGradedPiece (k : Type*) [Field k] (deg : S →+ ℕ) (t : ℕ) :
    Submodule k (AddMonoidAlgebra k S) :=
  Submodule.span k (Set.range fun s : {s : S // deg s = t} ↦ AddMonoidAlgebra.single s.1 (1 : k))

theorem monoidGradedPiece_def (k : Type*) [Field k] (deg : S →+ ℕ) (t : ℕ) :
    monoidGradedPiece k deg t =
      Submodule.span k
        (Set.range fun s : {s : S // deg s = t} ↦ AddMonoidAlgebra.single s.1 (1 : k)) := by rfl

private lemma monoidGradedPiece_eq_gradeBy (k : Type*) [Field k] (deg : S →+ ℕ) (t : ℕ) :
    monoidGradedPiece k deg t = gradeBy k deg t := by
  rw [monoidGradedPiece_def, gradeBy_eq_supported, AddMonoidAlgebra.supported_eq_span_single]
  congr 1; ext x
  simp only [Set.mem_range, Subtype.exists, Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff,
    exists_prop]

/-- Over a field `k`, `monoidGradedPiece k deg` gives an internal direct-sum decomposition of
`AddMonoidAlgebra k S`. -/
theorem isInternal_monoidGradedPiece (k : Type*) [Field k] (deg : S →+ ℕ) :
    DirectSum.IsInternal (monoidGradedPiece k deg) := by
  rw [funext (monoidGradedPiece_eq_gradeBy k deg)]
  exact gradeBy.isInternal (R := k) (f := deg)

/-- When every degree fiber of `deg : S →+ ℕ` is finite, the `k`-vector space dimension of
`monoidGradedPiece k deg t` equals `Nat.card {s : S // deg s = t}`. -/
theorem finrank_monoidGradedPiece {deg : S →+ ℕ} [hfin : ∀ t, Finite {s : S // deg s = t}]
    (k : Type*) [Field k] (t : ℕ) :
    Module.finrank k (monoidGradedPiece k deg t) = Nat.card {s : S // deg s = t} := by
  have _ : Finite (deg ⁻¹' {t}) := hfin t
  let _ : Fintype (deg ⁻¹' {t}) := Fintype.ofFinite _
  rw [monoidGradedPiece_eq_gradeBy, Module.finrank_eq_card_basis (basisGradeBy k deg t),
    ← Nat.card_eq_fintype_card]
  rfl

/-- The `k`-subspace of `AddMonoidAlgebra k S` spanned by `{single s 1 | s ∈ stanleySpace a B}`. -/
noncomputable def stanleySubmodule (k : Type*) [Field k] (a : S) (B : Finset S) :
    Submodule k (AddMonoidAlgebra k S) :=
  Submodule.span k (Set.range fun s : stanleySpace a B ↦ AddMonoidAlgebra.single s.1 (1 : k))

theorem stanleySubmodule_def (k : Type*) [Field k] (a : S) (B : Finset S) :
    stanleySubmodule k a B =
      Submodule.span k
        (Set.range fun s : stanleySpace a B ↦ AddMonoidAlgebra.single s.1 (1 : k)) := by rfl

private lemma stanleySubmodule_eq_supported (k : Type*) [Field k] (a : S) (B : Finset S) :
    stanleySubmodule k a B = AddMonoidAlgebra.supported k k (stanleySpace a B) := by
  rw [stanleySubmodule_def, AddMonoidAlgebra.supported_eq_span_single]
  congr 1; ext x; simp only [Set.mem_range, Subtype.exists, Set.mem_image, exists_prop]

/-- A Stanley decomposition of `S` induces an internal `k`-vector space direct-sum decomposition of
`AddMonoidAlgebra k S` into `stanleySubmodule k (a i) (B i)`. -/
theorem IsStanleyDecomposition.isInternal_stanleySubmodule {ι : Type*} [DecidableEq ι]
    {a : ι → S} {B : ι → Finset S} (hD : IsStanleyDecomposition (Set.univ : Set S) a B)
    (k : Type*) [Field k] :
    DirectSum.IsInternal (fun i : ι ↦ stanleySubmodule k (a i) (B i)) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]; intro i; rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro x ⟨hxi, hxj⟩
    have hle : (⨆ j, ⨆ (_ : j ≠ i), stanleySubmodule k (a j) (B j)) ≤
        AddMonoidAlgebra.supported k k (⋃ j, ⋃ (_ : j ≠ i), stanleySpace (a j) (B j)) :=
      iSup₂_le fun j hj ↦ (stanleySubmodule_eq_supported k (a j) (B j)).le.trans
        (AddMonoidAlgebra.supported_mono
          (Set.subset_iUnion₂ (s := fun j (_ : j ≠ i) ↦ stanleySpace (a j) (B j)) j hj))
    rw [SetLike.mem_coe, stanleySubmodule_eq_supported, AddMonoidAlgebra.mem_supported] at hxi
    have hxj' := AddMonoidAlgebra.mem_supported.mp (hle hxj)
    ext s; rw [coeff_zero, Finsupp.zero_apply]; by_contra hs
    have hmem : s ∈ (x.coeff.support : Set S) := Finsupp.mem_support_iff.mpr hs
    rcases Set.mem_iUnion₂.mp (hxj' hmem) with ⟨j, hji, hsj⟩
    exact Set.disjoint_left.mp (hD.2.2.1 hji.symm) (hxi hmem) hsj
  · rw [eq_top_iff]; intro x _
    refine AddMonoidAlgebra.induction_on x (fun s ↦ ?_)
      (fun _ _ hf hg ↦ Submodule.add_mem _ hf hg)
      (fun r _ hf ↦ by simpa [smul_single'] using Submodule.smul_mem _ r hf)
    rcases Set.mem_iUnion.mp (hD.2.2.2 ▸ Set.mem_univ s) with ⟨i, hsi⟩
    exact Submodule.mem_iSup_of_mem i (stanleySubmodule_def k (a i) (B i) ▸
      Submodule.subset_span ⟨⟨s, hsi⟩, rfl⟩)

/-- The Hilbert series `∑_{t ≥ 0} Nat.card {s : S // deg s = t} X^t ∈ ℝ⟦X⟧` of `(S, deg)`. -/
noncomputable def monoidHilbertSeries (deg : S →+ ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun t : ℕ ↦ (Nat.card {s : S // deg s = t} : ℝ)

theorem monoidHilbertSeries_def (deg : S →+ ℕ) :
    monoidHilbertSeries deg =
      PowerSeries.mk fun t : ℕ ↦ (Nat.card {s : S // deg s = t} : ℝ) := by rfl

@[simp, grind =]
theorem coeff_monoidHilbertSeries (deg : S →+ ℕ) (t : ℕ) :
    PowerSeries.coeff t (monoidHilbertSeries deg) = (Nat.card {s : S // deg s = t} : ℝ) :=
  PowerSeries.coeff_mk t _

/-- Under locally finite degree fibers, `coeff t (monoidHilbertSeries deg)` equals the
`k`-dimension of `monoidGradedPiece k deg t`. -/
theorem coeff_monoidHilbertSeries_eq_finrank {deg : S →+ ℕ}
    [∀ t, Finite {s : S // deg s = t}] (k : Type*) [Field k] (t : ℕ) :
    PowerSeries.coeff t (monoidHilbertSeries deg) =
      (Module.finrank k (monoidGradedPiece k deg t) : ℝ) := by
  rw [coeff_monoidHilbertSeries, finrank_monoidGradedPiece k t]

private lemma inv_one_sub_X_pow_eq {m : ℕ} (hm : 0 < m) :
    (1 - (PowerSeries.X : PowerSeries ℝ) ^ m)⁻¹ =
      PowerSeries.mk fun t : ℕ ↦ if m ∣ t then (1 : ℝ) else 0 := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp [hm.ne'])]
  ext t
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, mul_comm, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_one]
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [Nat.not_le_of_gt hm]
  · simp only [ht0, ↓reduceIte]
    by_cases hmt : m ≤ t
    · simp only [hmt, ↓reduceIte, PowerSeries.coeff_mk]
      have hdvd : m ∣ t ↔ m ∣ t - m := by
        conv_lhs => rw [← Nat.sub_add_cancel hmt]
        exact Nat.dvd_add_self_right
      by_cases hd : m ∣ t <;> simp [hd, hdvd.mp, mt hdvd.mpr]
    · simp [hmt, Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ht0) (lt_of_not_ge hmt)]

private lemma finite_deg_solutions {C : Finset S} {deg : S →+ ℕ}
    (hpos : ∀ b ∈ C, 0 < deg b) (t : ℕ) :
    Finite {n : C → ℕ // ∑ b : C, n b * deg b = t} :=
  Finite.of_injective (fun (p : {n : C → ℕ // ∑ b : C, n b * deg b = t}) (b : C) ↦
    (⟨p.1 b, Nat.lt_succ_of_le <| by
      have h1 := Nat.mul_le_mul_left (p.1 b) (hpos b.1 b.2)
      have h2 := Finset.single_le_sum (f := fun b' : C ↦ p.1 b' * deg b')
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)
      have h3 := p.2; omega⟩ : Fin (t + 1)))
    fun _ _ hpq ↦ Subtype.ext <| funext fun b ↦ Fin.mk.inj (congrFun hpq b)

private lemma natCard_mul_eq {m a : ℕ} (hm : 0 < m) :
    Nat.card {k : ℕ // k * m = a} = if m ∣ a then 1 else 0 := by
  split_ifs with hd
  · rcases hd with ⟨k, rfl⟩
    have _ : Unique {r : ℕ // r * m = m * k} :=
      { default := ⟨k, mul_comm k m⟩
        uniq := fun r ↦ Subtype.ext <| mul_right_cancel₀ hm.ne' (r.2.trans (mul_comm m k)) }
    exact Nat.card_unique
  · have _ : IsEmpty {r : ℕ // r * m = a} := ⟨fun r ↦ hd ⟨r.1, r.2.symm.trans (mul_comm r.1 m)⟩⟩
    exact Nat.card_of_isEmpty

private lemma prod_inv_one_sub_X_pow_eq {C : Finset S} {deg : S →+ ℕ}
    (hpos : ∀ b ∈ C, 0 < deg b) :
    (∏ b ∈ C, (1 - (PowerSeries.X : PowerSeries ℝ) ^ deg b)⁻¹) =
      PowerSeries.mk fun t : ℕ ↦ (Nat.card {n : C → ℕ // ∑ b : C, n b * deg b = t} : ℝ) := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    ext t; rw [Finset.prod_empty, PowerSeries.coeff_one, PowerSeries.coeff_mk]
    split_ifs with ht
    · subst ht
      have _ : Unique {n : ↥(∅ : Finset S) → ℕ // ∑ b : ↥(∅ : Finset S), n b * deg b = 0} :=
        { default := ⟨fun b ↦ (Finset.notMem_empty b.1 b.2).elim, by simp⟩
          uniq := fun _ ↦ Subtype.ext (funext fun b ↦ (Finset.notMem_empty b.1 b.2).elim) }
      simp
    · have hemp : IsEmpty {n : ↥(∅ : Finset S) → ℕ // ∑ b : ↥(∅ : Finset S), n b * deg b = t} :=
        ⟨fun p ↦ ht (by simpa using p.2.symm)⟩
      rw [@Nat.card_of_isEmpty _ hemp]; simp
  | @insert c C hc ih =>
    have hcpos : 0 < deg c := hpos c (Finset.mem_insert_self c C)
    have hCpos : ∀ b ∈ C, 0 < deg b := fun b hb ↦ hpos b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert hc, ih hCpos, inv_one_sub_X_pow_eq hcpos]
    ext t; rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk]; simp_rw [PowerSeries.coeff_mk]
    let e0 : (↥(insert c C) → ℕ) ≃ ℕ × (C → ℕ) :=
      (Equiv.arrowCongr (Finset.subtypeInsertEquivOption hc) (Equiv.refl ℕ)).trans
        Equiv.piOptionEquivProd
    have hsum : ∀ n : ↥(insert c C) → ℕ, (∑ b : ↥(insert c C), n b * deg b) =
        (e0 n).1 * deg c + ∑ b : C, (e0 n).2 b * deg b := fun n ↦ by
      rw [← (Finset.subtypeInsertEquivOption hc).symm.sum_comp
        (fun b : ↥(insert c C) ↦ n b * deg b), Fintype.sum_option]; rfl
    let A := {q : ℕ × (C → ℕ) // q.1 * deg c + ∑ b : C, q.2 b * deg b = t}
    let e1 : {n : ↥(insert c C) → ℕ // ∑ b : ↥(insert c C), n b * deg b = t} ≃ A :=
      e0.subtypeEquiv fun n ↦ by rw [hsum n]
    let proj : A → ↥(Finset.antidiagonal t) := fun q ↦
      ⟨(q.1.1 * deg c, ∑ b : C, q.1.2 b * deg b), Finset.mem_antidiagonal.mpr q.2⟩
    have _ : Finite {n : ↥(insert c C) → ℕ // ∑ b : ↥(insert c C), n b * deg b = t} :=
      finite_deg_solutions hpos t
    have _ : Finite A := Finite.of_equiv _ e1
    rw [Nat.card_congr (e1.trans (Equiv.sigmaFiberEquiv proj).symm), Nat.card_sigma]; push_cast
    rw [← Finset.sum_coe_sort (Finset.antidiagonal t)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    let eFib : {q : A // proj q = p} ≃
        {k : ℕ // k * deg c = p.1.1} × {m : C → ℕ // ∑ b : C, m b * deg b = p.1.2} :=
      { toFun := fun ⟨q, hq⟩ ↦ ⟨⟨q.1.1, congrArg (Prod.fst ∘ Subtype.val) hq⟩,
          ⟨q.1.2, congrArg (Prod.snd ∘ Subtype.val) hq⟩⟩
        invFun := fun ⟨hk, hm⟩ ↦ ⟨⟨(hk.1, hm.1), by
          rw [hk.2, hm.2, Finset.mem_antidiagonal.mp p.2]⟩, Subtype.ext (Prod.ext hk.2 hm.2)⟩
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    rw [Nat.card_congr eFib, Nat.card_prod, natCard_mul_eq hcpos]; split_ifs <;> simp

private lemma fiber_equiv_sigma {ι : Type*} {a : ι → S}
    {B : ι → Finset S} {deg : S →+ ℕ}
    (hD : IsStanleyDecomposition (Set.univ : Set S) a B) (t : ℕ) :
    Nonempty ({s : S // deg s = t} ≃
      Σ i : ι, {n : B i → ℕ // deg (a i) + ∑ b : B i, n b * deg b = t}) := by
  let e : (Σ i : ι, (B i → ℕ)) ≃ S :=
    Equiv.ofBijective (fun p ↦ a p.1 + ∑ b : B p.1, p.2 b • (b : S)) <| by
      rw [Function.bijective_iff_existsUnique]; intro s
      simpa [eq_comm] using hD.existsUnique_repr (Set.mem_univ s)
  have hdeg : ∀ p : Σ i : ι, (B i → ℕ),
      deg (e p) = deg (a p.1) + ∑ b : B p.1, p.2 b * deg b := fun p ↦ by
    simp [e, map_add, map_sum, map_nsmul, smul_eq_mul]
  let e1 : {s : S // deg s = t} ≃
      {p : Σ i : ι, (B i → ℕ) // deg (a p.1) + ∑ b : B p.1, p.2 b * deg b = t} :=
    e.symm.subtypeEquiv fun s ↦ by rw [← hdeg (e.symm s), e.apply_symm_apply]
  exact ⟨e1.trans
    { toFun := fun ⟨⟨i, n⟩, hn⟩ ↦ ⟨i, n, hn⟩
      invFun := fun ⟨i, n, hn⟩ ↦ ⟨⟨i, n⟩, hn⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }⟩

private lemma finite_shifted_deg_solutions {C : Finset S} {deg : S →+ ℕ} (d : ℕ)
    (hpos : ∀ b ∈ C, 0 < deg b) (t : ℕ) :
    Finite {n : C → ℕ // d + ∑ b : C, n b * deg b = t} := by
  by_cases hle : d ≤ t
  · have _ := finite_deg_solutions hpos (t - d)
    exact Finite.of_injective
      (fun p : {n : C → ℕ // d + ∑ b : C, n b * deg b = t} ↦
        (⟨p.1, by have := p.2; omega⟩ : {n : C → ℕ // ∑ b : C, n b * deg b = t - d}))
      fun _ _ hpq ↦ Subtype.ext (Subtype.mk.inj hpq)
  · have _ : IsEmpty {n : C → ℕ // d + ∑ b : C, n b * deg b = t} :=
      ⟨fun p ↦ hle (by have := p.2; omega)⟩
    infer_instance

/-- Under a Stanley decomposition of `S` whose generators all have strictly positive degree, every
degree fiber `{s : S // deg s = t}` is finite. -/
theorem IsStanleyDecomposition.finite_fiber {ι : Type*} {a : ι → S}
    {B : ι → Finset S} {deg : S →+ ℕ} (hD : IsStanleyDecomposition (Set.univ : Set S) a B)
    (hpos : ∀ i : ι, ∀ b ∈ B i, 0 < deg b) (t : ℕ) : Finite {s : S // deg s = t} := by
  have _ : Finite ι := hD.1
  rcases fiber_equiv_sigma hD t with ⟨e⟩
  have _ : ∀ i : ι, Finite {n : B i → ℕ // deg (a i) + ∑ b : B i, n b * deg b = t} :=
    fun i ↦ finite_shifted_deg_solutions (deg (a i)) (hpos i) t
  exact Finite.of_equiv _ e.symm

/-- Rational Hilbert series formula for a graded monoid `S` admitting a Stanley decomposition with
strictly positive generator degrees. -/
theorem IsStanleyDecomposition.monoidHilbertSeries_eq {ι : Type*} [Fintype ι] {a : ι → S}
    {B : ι → Finset S} {deg : S →+ ℕ} (hD : IsStanleyDecomposition (Set.univ : Set S) a B)
    (hpos : ∀ i : ι, ∀ b ∈ B i, 0 < deg b) :
    monoidHilbertSeries deg =
      ∑ i : ι, PowerSeries.X ^ deg (a i) * ∏ b ∈ B i, (1 - PowerSeries.X ^ deg b)⁻¹ := by
  ext t; rw [coeff_monoidHilbertSeries, map_sum]
  rcases fiber_equiv_sigma hD t with ⟨e⟩
  have _ : ∀ i : ι, Finite {n : B i → ℕ // deg (a i) + ∑ b : B i, n b * deg b = t} :=
    fun i ↦ finite_shifted_deg_solutions (deg (a i)) (hpos i) t
  rw [Nat.card_congr e, Nat.card_sigma, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [prod_inv_one_sub_X_pow_eq (hpos i), PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · rw [PowerSeries.coeff_mk]; congr 1
    exact Nat.card_congr
      { toFun := fun p ↦ ⟨p.1, by have := p.2; omega⟩
        invFun := fun p ↦ ⟨p.1, by have := p.2; omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  · have hemp : IsEmpty {n : B i → ℕ // deg (a i) + ∑ b : B i, n b * deg b = t} :=
      ⟨fun p ↦ hle (by have := p.2; omega)⟩
    rw [@Nat.card_of_isEmpty _ hemp]; simp

private lemma summable_and_tsum_cauchy {f g : ℕ → ℝ}
    (hfn : Summable fun t ↦ ‖f t‖) (hfs : Summable f)
    (hgn : Summable fun t ↦ ‖g t‖) (hgs : Summable g) :
    (Summable fun t ↦ ∑ kl ∈ Finset.antidiagonal t, f kl.1 * g kl.2) ∧
      (∑' t, ∑ kl ∈ Finset.antidiagonal t, f kl.1 * g kl.2) = (∑' t, f t) * (∑' t, g t) :=
  ⟨summable_sum_mul_antidiagonal_of_summable_norm' hfn hfs hgn hgs,
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn).symm⟩

private lemma nonneg_and_summable_mul {F G : PowerSeries ℝ}
    (hF0 : ∀ t, 0 ≤ PowerSeries.coeff t F) (hG0 : ∀ t, 0 ≤ PowerSeries.coeff t G)
    (hFs : F.SummableOnUnitInterval) (hGs : G.SummableOnUnitInterval) :
    (∀ t, 0 ≤ PowerSeries.coeff t (F * G)) ∧ (F * G).SummableOnUnitInterval ∧
      ∀ z ∈ Set.Ioo (0 : ℝ) 1, (F * G).evalReal z = F.evalReal z * G.evalReal z := by
  have hFG0 : ∀ t, 0 ≤ PowerSeries.coeff t (F * G) := fun t ↦ by
    rw [PowerSeries.coeff_mul]; exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hF0 p.1) (hG0 p.2)
  have hterm : ∀ (z : ℝ) (t : ℕ), PowerSeries.coeff t (F * G) * z ^ t =
      ∑ kl ∈ Finset.antidiagonal t,
        (PowerSeries.coeff kl.1 F * z ^ kl.1) * (PowerSeries.coeff kl.2 G * z ^ kl.2) := by
    intro z t; rw [PowerSeries.coeff_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun kl hkl ↦ by rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
  have hnorm : ∀ {H : PowerSeries ℝ}, (∀ t, 0 ≤ PowerSeries.coeff t H) →
      H.SummableOnUnitInterval → ∀ z ∈ Set.Ioo (0 : ℝ) 1,
        Summable fun t : ℕ ↦ ‖PowerSeries.coeff t H * z ^ t‖ := fun hH0 hHs z hz ↦
    (hHs z hz).congr fun t ↦
      (Real.norm_of_nonneg (mul_nonneg (hH0 t) (pow_nonneg hz.1.le t))).symm
  refine ⟨hFG0, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · simp_rw [hterm z]
    exact (summable_and_tsum_cauchy (f := fun t ↦ PowerSeries.coeff t F * z ^ t)
      (g := fun t ↦ PowerSeries.coeff t G * z ^ t)
      (hnorm hF0 hFs z hz) (hFs z hz) (hnorm hG0 hGs z hz) (hGs z hz)).1
  · rw [PowerSeries.evalReal_def, PowerSeries.evalReal_def, PowerSeries.evalReal_def]
    simp_rw [hterm z]
    exact (summable_and_tsum_cauchy (f := fun t ↦ PowerSeries.coeff t F * z ^ t)
      (g := fun t ↦ PowerSeries.coeff t G * z ^ t)
      (hnorm hF0 hFs z hz) (hFs z hz) (hnorm hG0 hGs z hz) (hGs z hz)).2

private lemma inv_one_sub_X_pow_analytic {m : ℕ} (hm : 0 < m) :
    (∀ t, 0 ≤ PowerSeries.coeff t ((1 - (PowerSeries.X : PowerSeries ℝ) ^ m)⁻¹)) ∧
      ((1 - (PowerSeries.X : PowerSeries ℝ) ^ m)⁻¹).SummableOnUnitInterval ∧
      ∀ z ∈ Set.Ioo (0 : ℝ) 1,
        ((1 - (PowerSeries.X : PowerSeries ℝ) ^ m)⁻¹).evalReal z = (1 - z ^ m)⁻¹ := by
  have hF0 : ∀ t, 0 ≤ PowerSeries.coeff t ((1 - (PowerSeries.X : PowerSeries ℝ) ^ m)⁻¹) := by
    intro t; rw [inv_one_sub_X_pow_eq hm, PowerSeries.coeff_mk]; split_ifs <;> norm_num
  have hFs : ((1 - (PowerSeries.X : PowerSeries ℝ) ^ m)⁻¹).SummableOnUnitInterval :=
    fun z hz ↦ (summable_geometric_of_lt_one hz.1.le hz.2).of_nonneg_of_le
      (fun t ↦ mul_nonneg (hF0 t) (pow_nonneg hz.1.le t)) fun t ↦ by
        rw [inv_one_sub_X_pow_eq hm, PowerSeries.coeff_mk]
        split_ifs with hd
        · simp
        · rw [zero_mul]
          exact pow_nonneg hz.1.le t
  refine ⟨hF0, hFs, fun z hz ↦ ?_⟩
  let P : PowerSeries ℝ := 1 - (PowerSeries.X : PowerSeries ℝ) ^ m
  have hPsupp : ∀ t ∉ ({0, m} : Finset ℕ), PowerSeries.coeff t P * z ^ t = 0 := fun t ht ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    simp [P, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow, ht.1, ht.2]
  have hPnorm : Summable fun t : ℕ ↦ ‖PowerSeries.coeff t P * z ^ t‖ :=
    summable_of_ne_finset_zero (s := {0, m}) fun t ht ↦ by simp [hPsupp t ht]
  have hQnorm : Summable fun t : ℕ ↦ ‖PowerSeries.coeff t P⁻¹ * z ^ t‖ :=
    (hFs z hz).congr fun t ↦
      (Real.norm_of_nonneg (mul_nonneg (hF0 t) (pow_nonneg hz.1.le t))).symm
  have hPeval : P.evalReal z = 1 - z ^ m := by
    rw [PowerSeries.evalReal_def, tsum_eq_sum hPsupp, Finset.sum_pair hm.ne]
    simp [P, PowerSeries.coeff_X_pow, hm.ne']
    ring
  have hPQ : P * P⁻¹ = 1 := PowerSeries.mul_inv_cancel P (by simp [P, hm.ne'])
  have hterm : ∀ t : ℕ, PowerSeries.coeff t (P * P⁻¹) * z ^ t =
      ∑ kl ∈ Finset.antidiagonal t,
        (PowerSeries.coeff kl.1 P * z ^ kl.1) * (PowerSeries.coeff kl.2 P⁻¹ * z ^ kl.2) := by
    intro t; rw [PowerSeries.coeff_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun kl hkl ↦ by rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
  have hmul : P.evalReal z * (P⁻¹).evalReal z = (P * P⁻¹).evalReal z := by
    rw [PowerSeries.evalReal_def, PowerSeries.evalReal_def, PowerSeries.evalReal_def]
    simp_rw [hterm]
    exact (summable_and_tsum_cauchy (f := fun t ↦ PowerSeries.coeff t P * z ^ t)
      (g := fun t ↦ PowerSeries.coeff t P⁻¹ * z ^ t)
      hPnorm (summable_of_ne_finset_zero hPsupp) hQnorm (hFs z hz)).2.symm
  have hone : (1 : PowerSeries ℝ).evalReal z = 1 := by
    rw [PowerSeries.evalReal_def, tsum_eq_single 0] <;> simp +contextual
  rw [hPeval, hPQ, hone] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

private lemma piece_analytic {C : Finset S} {deg : S →+ ℕ} (d : ℕ)
    (hpos : ∀ b ∈ C, 0 < deg b) :
    ((PowerSeries.X : PowerSeries ℝ) ^ d *
      ∏ b ∈ C, (1 - (PowerSeries.X : PowerSeries ℝ) ^ deg b)⁻¹).SummableOnUnitInterval ∧
      ∀ z ∈ Set.Ioo (0 : ℝ) 1,
        ((PowerSeries.X : PowerSeries ℝ) ^ d *
          ∏ b ∈ C, (1 - (PowerSeries.X : PowerSeries ℝ) ^ deg b)⁻¹).evalReal z =
          z ^ d * (∏ b ∈ C, (1 - z ^ deg b))⁻¹ := by
  have hprod : (∀ t, 0 ≤ PowerSeries.coeff t
      (∏ b ∈ C, (1 - (PowerSeries.X : PowerSeries ℝ) ^ deg b)⁻¹)) ∧
      (∏ b ∈ C, (1 - (PowerSeries.X : PowerSeries ℝ) ^ deg b)⁻¹).SummableOnUnitInterval ∧
      ∀ z ∈ Set.Ioo (0 : ℝ) 1,
        (∏ b ∈ C, (1 - (PowerSeries.X : PowerSeries ℝ) ^ deg b)⁻¹).evalReal z =
          (∏ b ∈ C, (1 - z ^ deg b))⁻¹ := by
    classical
    induction C using Finset.induction_on with
    | empty =>
      refine ⟨fun t ↦ by rw [Finset.prod_empty, PowerSeries.coeff_one]; split_ifs <;> norm_num,
        fun z _ ↦ ?_, fun z _ ↦ ?_⟩
      · rw [Finset.prod_empty]
        exact summable_of_ne_finset_zero (s := {0}) fun t ht ↦ by
          rw [Finset.mem_singleton] at ht; simp [ht]
      · rw [Finset.prod_empty, Finset.prod_empty, inv_one, PowerSeries.evalReal_def,
          tsum_eq_single 0] <;> simp +contextual
    | @insert c C hc ih =>
      rcases ih (fun b hb ↦ hpos b (Finset.mem_insert_of_mem hb)) with ⟨hC0, hCs, hCe⟩
      rcases inv_one_sub_X_pow_analytic (hpos c (Finset.mem_insert_self c C)) with ⟨hc0, hcs, hce⟩
      rcases nonneg_and_summable_mul hc0 hC0 hcs hCs with ⟨hM0, hMs, hMe⟩
      rw [Finset.prod_insert hc]
      exact ⟨hM0, hMs,
        fun z hz ↦ by rw [hMe z hz, hce z hz, hCe z hz, Finset.prod_insert hc, mul_inv]⟩
  have hX0 : ∀ t, 0 ≤ PowerSeries.coeff t ((PowerSeries.X : PowerSeries ℝ) ^ d) := fun t ↦ by
    rw [PowerSeries.coeff_X_pow]; split_ifs <;> norm_num
  have hXs : ((PowerSeries.X : PowerSeries ℝ) ^ d).SummableOnUnitInterval := fun _ _ ↦
    summable_of_ne_finset_zero (s := {d}) fun t ht ↦ by
      rw [Finset.mem_singleton] at ht; simp [PowerSeries.coeff_X_pow, ht]
  have hXe : ∀ z : ℝ, ((PowerSeries.X : PowerSeries ℝ) ^ d).evalReal z = z ^ d := fun z ↦ by
    rw [PowerSeries.evalReal_def, tsum_eq_single d] <;> simp +contextual [PowerSeries.coeff_X_pow]
  rcases nonneg_and_summable_mul hX0 hprod.1 hXs hprod.2.1 with ⟨_, hMs, hMe⟩
  exact ⟨hMs, fun z hz ↦ by rw [hMe z hz, hXe z, hprod.2.2 z hz]⟩

/-- Summability of `monoidHilbertSeries deg` on `(0, 1)` for a graded monoid admitting a Stanley
decomposition with positive generator degrees. -/
theorem IsStanleyDecomposition.summableOnUnitInterval_monoidHilbertSeries {ι : Type*}
    {a : ι → S} {B : ι → Finset S} {deg : S →+ ℕ}
    (hD : IsStanleyDecomposition (Set.univ : Set S) a B)
    (hpos : ∀ i : ι, ∀ b ∈ B i, 0 < deg b) :
    (monoidHilbertSeries deg).SummableOnUnitInterval := by
  have _ : Finite ι := hD.1
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [hD.monoidHilbertSeries_eq hpos]
  intro z hz; simp_rw [map_sum, Finset.sum_mul]
  exact summable_sum fun i _ ↦ (piece_analytic (deg (a i)) (hpos i)).1 z hz

/-- Real evaluation of `monoidHilbertSeries deg` on `(0, 1)` as a finite sum of rational
functions. -/
theorem IsStanleyDecomposition.evalReal_monoidHilbertSeries {ι : Type*} [Fintype ι]
    {a : ι → S} {B : ι → Finset S} {deg : S →+ ℕ}
    (hD : IsStanleyDecomposition (Set.univ : Set S) a B)
    (hpos : ∀ i : ι, ∀ b ∈ B i, 0 < deg b) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    (monoidHilbertSeries deg).evalReal z =
      ∑ i : ι, z ^ deg (a i) * (∏ b ∈ B i, (1 - z ^ deg b))⁻¹ := by
  rw [hD.monoidHilbertSeries_eq hpos, PowerSeries.evalReal_def]
  simp_rw [map_sum, Finset.sum_mul]
  rw [Summable.tsum_finsetSum (s := Finset.univ)
    fun i _ ↦ (piece_analytic (deg (a i)) (hpos i)).1 z hz]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← PowerSeries.evalReal_def, (piece_analytic (deg (a i)) (hpos i)).2 z hz]

private lemma poleOrder_and_multiplicity_monoidHilbertSeries {ι : Type*} [Fintype ι]
    {a : ι → S} {B : ι → Finset S} {deg : S →+ ℕ}
    (hD : IsStanleyDecomposition (Set.univ : Set S) a B)
    (hpos : ∀ i : ι, ∀ b ∈ B i, 0 < deg b) :
    (monoidHilbertSeries deg).poleOrderAtOne =
        (Finset.univ.sup fun i : ι ↦ (B i).card) ∧
      (monoidHilbertSeries deg).multiplicityAtOne =
        ∑ i ∈ Finset.univ.filter (fun i : ι ↦ (B i).card = Finset.univ.sup fun j : ι ↦ (B j).card),
          (∏ b ∈ B i, (deg b : ℝ))⁻¹ := by
  let d : ℕ := Finset.univ.sup fun i : ι ↦ (B i).card
  refine PowerSeries.poleOrderAtOne_eq_and_multiplicityAtOne_eq
    (hD.summableOnUnitInterval_monoidHilbertSeries hpos) ?_ ?_
  · have _ : Nonempty ι := hD.nonempty_index ⟨0, Set.mem_univ 0⟩
    rcases Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun j : ι ↦ (B j).card) with
      ⟨i₀, hi₀u, hi₀eq⟩
    exact (Finset.sum_pos (fun i _ ↦ inv_pos.mpr <| Finset.prod_pos fun b hb ↦
      Nat.cast_pos.mpr (hpos i b hb)) ⟨i₀, Finset.mem_filter.mpr ⟨hi₀u, hi₀eq.symm⟩⟩).ne'
  · let g : ι → ℝ → ℝ := fun i z ↦
      (1 - z) ^ (d - (B i).card) * z ^ deg (a i) *
        (∏ b ∈ B i, ∑ r ∈ Finset.range (deg b), z ^ r)⁻¹
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
      Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin
    refine Filter.Tendsto.congr' (f₁ := fun z : ℝ ↦ ∑ i : ι, g i z)
      (Filter.eventually_of_mem hmem fun z hz ↦ ?_) ?_
    · dsimp only
      rw [hD.evalReal_monoidHilbertSeries hpos hz, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm
      have hcard_le : (B i).card ≤ d := Finset.le_sup (f := fun j : ι ↦ (B j).card)
        (Finset.mem_univ i)
      have hpow : (1 - z) ^ d = (1 - z) ^ (d - (B i).card) * ∏ _b ∈ B i, (1 - z) := by
        rw [Finset.prod_const, ← pow_add, Nat.sub_add_cancel hcard_le]
      have hprod_cancel : (∏ _b ∈ B i, (1 - z)) * (∏ b ∈ B i, (1 - z ^ deg b))⁻¹ =
          (∏ b ∈ B i, ∑ r ∈ Finset.range (deg b), z ^ r)⁻¹ := by
        rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        rw [← mul_neg_geom_sum z (deg b), mul_inv, mul_inv_cancel_left₀ (sub_ne_zero.mpr hz.2.ne')]
      dsimp [g]; rw [hpow, ← hprod_cancel]; ring
    · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      rw [Finset.sum_filter]
      have htend_each : ∀ i : ι, Filter.Tendsto (g i) (nhds 1)
          (nhds (if (B i).card = d then (∏ b ∈ B i, (deg b : ℝ))⁻¹ else 0)) := fun i ↦ by
        have hden_ne : (∏ b ∈ B i, ∑ r ∈ Finset.range (deg b), (1 : ℝ) ^ r) ≠ 0 := by
          simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          exact Finset.prod_ne_zero_iff.mpr fun b hb ↦ Nat.cast_ne_zero.mpr (hpos i b hb).ne'
        have hc1 : Continuous fun z : ℝ ↦ (1 - z) ^ (d - (B i).card) * z ^ deg (a i) := by
          fun_prop
        have hc2 : Continuous fun z : ℝ ↦ ∏ b ∈ B i, ∑ r ∈ Finset.range (deg b), z ^ r := by
          fun_prop
        convert (hc1.tendsto 1).mul ((hc2.tendsto 1).inv₀ hden_ne) using 2
        simp only [sub_self, one_pow, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hle : (B i).card ≤ d := Finset.le_sup (f := fun j : ι ↦ (B j).card)
          (Finset.mem_univ i)
        split_ifs with heq_card
        · rw [heq_card, Nat.sub_self, pow_zero, one_mul]
        · rw [zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hle heq_card)), zero_mul]
      classical
      suffices ∀ s : Finset ι, Filter.Tendsto (fun z : ℝ ↦ ∑ i ∈ s, g i z) (nhds 1)
          (nhds (∑ i ∈ s, if (B i).card = d then (∏ b ∈ B i, (deg b : ℝ))⁻¹ else 0)) from
        this Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        simpa only [Finset.sum_insert hi] using (htend_each i).add ih

/-- Stanley's pole-order formula: the pole order of `monoidHilbertSeries deg` at `z = 1` equals
`sup_i |B i|`. -/
theorem IsStanleyDecomposition.poleOrderAtOne_monoidHilbertSeries {ι : Type*} [Fintype ι]
    {a : ι → S} {B : ι → Finset S} {deg : S →+ ℕ}
    (hD : IsStanleyDecomposition (Set.univ : Set S) a B)
    (hpos : ∀ i : ι, ∀ b ∈ B i, 0 < deg b) :
    (monoidHilbertSeries deg).poleOrderAtOne = Finset.univ.sup fun i : ι ↦ (B i).card :=
  (poleOrder_and_multiplicity_monoidHilbertSeries hD hpos).1

/-- Stanley's multiplicity formula: the multiplicity of `monoidHilbertSeries deg` at `z = 1` equals
the sum of `(∏ b ∈ B i, deg b)⁻¹` over all top-dimensional pieces `|B i| = sup_j |B j|`. -/
theorem IsStanleyDecomposition.multiplicityAtOne_monoidHilbertSeries {ι : Type*} [Fintype ι]
    {a : ι → S} {B : ι → Finset S} {deg : S →+ ℕ}
    (hD : IsStanleyDecomposition (Set.univ : Set S) a B)
    (hpos : ∀ i : ι, ∀ b ∈ B i, 0 < deg b) :
    (monoidHilbertSeries deg).multiplicityAtOne =
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦ (B i).card = Finset.univ.sup fun j : ι ↦ (B j).card),
        (∏ b ∈ B i, (deg b : ℝ))⁻¹ :=
  (poleOrder_and_multiplicity_monoidHilbertSeries hD hpos).2

end HilbertSeries

/-! ### 4. Combinatorial Constructions: Support Intervals and Section Transfer -/

section CombinatorialConstructions

/-- The finite support `{x : X | 0 < n x}` of a tuple `n : X → ℕ` on a finite type `X`. -/
noncomputable def natPiSupp {X : Type*} [Fintype X] (n : X → ℕ) : Finset X :=
  @Finset.filter X (fun x ↦ 0 < n x) (Classical.decPred _) Finset.univ

theorem natPiSupp_def {X : Type*} [Fintype X] (n : X → ℕ) :
    natPiSupp n = @Finset.filter X (fun x ↦ 0 < n x) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_natPiSupp_iff {X : Type*} [Fintype X] {n : X → ℕ} {x : X} :
    x ∈ natPiSupp n ↔ 0 < n x := by
  rw [natPiSupp_def, @Finset.mem_filter _ _ (Classical.decPred _)]; simp

/-- The `{0, 1}`-valued indicator tuple of a finite subset `A ⊆ X` in `X → ℕ`. -/
noncomputable def natPiIndicator {X : Type*} (A : Finset X) : X → ℕ :=
  fun x ↦ @ite ℕ (x ∈ A) (Classical.propDecidable _) 1 0

theorem natPiIndicator_def {X : Type*} (A : Finset X) (x : X) :
    natPiIndicator A x = @ite ℕ (x ∈ A) (Classical.propDecidable _) 1 0 := by rfl

theorem natPiIndicator_eq_one {X : Type*} {A : Finset X} {x : X} (hx : x ∈ A) :
    natPiIndicator A x = 1 := by
  rw [natPiIndicator_def]
  exact (@ite_eq_left_iff ℕ (x ∈ A) (Classical.propDecidable _) 1 0).mpr fun h ↦ (h hx).elim

theorem natPiIndicator_eq_zero {X : Type*} {A : Finset X} {x : X} (hx : x ∉ A) :
    natPiIndicator A x = 0 := by
  rw [natPiIndicator_def]
  exact (@ite_eq_right_iff ℕ (x ∈ A) (Classical.propDecidable _) 1 0).mpr fun h ↦ (hx h).elim

/-- Unit basis vectors `{Pi.single x 1 | x ∈ B}` in `X → ℕ` associated to `B : Finset X`. -/
noncomputable def natPiBasis {X : Type*} (B : Finset X) : Finset (X → ℕ) :=
  @Finset.image X (X → ℕ) (Classical.decEq _)
    (fun x ↦ @Pi.single X (fun _ ↦ ℕ) _ (Classical.decEq X) x 1) B

theorem natPiBasis_def {X : Type*} (B : Finset X) :
    natPiBasis B = @Finset.image X (X → ℕ) (Classical.decEq _)
      (fun x ↦ @Pi.single X (fun _ ↦ ℕ) _ (Classical.decEq X) x 1) B := by rfl

private noncomputable def natPiUnit {X : Type*} (x : X) : X → ℕ :=
  @Pi.single X (fun _ ↦ ℕ) _ (Classical.decEq X) x 1

private lemma natPiUnit_self {X : Type*} (x : X) : natPiUnit x x = 1 := by
  let _ : DecidableEq X := Classical.decEq X; exact Pi.single_eq_same x 1

private lemma natPiUnit_of_ne {X : Type*} {x y : X} (h : y ≠ x) : natPiUnit x y = 0 := by
  let _ : DecidableEq X := Classical.decEq X; exact Pi.single_eq_of_ne h 1

private lemma natPiUnit_injective (X : Type*) : Function.Injective (natPiUnit (X := X)) := by
  intro x y hxy
  have h1 := congrFun hxy x; rw [natPiUnit_self] at h1
  by_contra hne; rw [natPiUnit_of_ne hne] at h1; omega

private lemma mem_natPiBasis_iff {X : Type*} {B : Finset X} {v : X → ℕ} :
    v ∈ natPiBasis B ↔ ∃ x ∈ B, natPiUnit x = v := by
  rw [natPiBasis_def, @Finset.mem_image _ _ (Classical.decEq _)]; rfl

@[simp, grind =]
theorem card_natPiBasis {X : Type*} (B : Finset X) : (natPiBasis B).card = B.card := by
  let _ : DecidableEq (X → ℕ) := Classical.decEq _
  rw [natPiBasis_def]
  exact Finset.card_image_of_injective B (natPiUnit_injective X)

private lemma isStanleySpace_and_stanleySpace_natPi {X : Type*} [Fintype X]
    {A B : Finset X} (hAB : A ⊆ B) :
    IsStanleySpace (natPiIndicator A) (natPiBasis B) ∧
      stanleySpace (natPiIndicator A) (natPiBasis B) = natPiSupp ⁻¹' Set.Icc A B := by
  classical
  have hu := natPiUnit_injective X
  let eB : B ≃ natPiBasis B :=
    { toFun := fun b ↦ ⟨natPiUnit b.1, mem_natPiBasis_iff.mpr ⟨b.1, b.2, rfl⟩⟩
      invFun := fun v ↦
        have hv := mem_natPiBasis_iff.mp v.2
        ⟨hv.choose, hv.choose_spec.1⟩
      left_inv := fun b ↦ Subtype.ext <|
        hu (show ∃ x ∈ B, natPiUnit x = natPiUnit b.1 from ⟨b.1, b.2, rfl⟩).choose_spec.2
      right_inv := fun v ↦ Subtype.ext (mem_natPiBasis_iff.mp v.2).choose_spec.2 }
  have hsum_eval : ∀ (m : natPiBasis B → ℕ) (x : X),
      (∑ v : natPiBasis B, m v • (v : X → ℕ)) x =
        if hx : x ∈ B then m (eB ⟨x, hx⟩) else 0 := fun m x ↦ by
    rw [← eB.sum_comp (fun v : natPiBasis B ↦ m v • (v : X → ℕ)), Finset.sum_apply]
    split_ifs with hx
    · rw [Finset.sum_eq_single ⟨x, hx⟩]
      · simp [eB, natPiUnit_self]
      · intro b _ hb; simp [eB, natPiUnit_of_ne (show x ≠ b.1 from fun h ↦ hb (Subtype.ext h.symm))]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · exact Finset.sum_eq_zero fun b _ ↦ by
        simp [eB, natPiUnit_of_ne (show x ≠ b.1 from fun h ↦ hx (h ▸ b.2))]
  refine ⟨(isStanleySpace_iff_of_isCancelAdd _ _).mpr fun m₁ m₂ hm ↦ funext fun v ↦ ?_, ?_⟩
  · obtain ⟨⟨x, hx⟩, rfl⟩ := eB.surjective v
    have hmx := congrFun hm x; dsimp only at hmx
    rw [hsum_eval, hsum_eval] at hmx; simpa [hx] using hmx
  · ext n; rw [mem_stanleySpace_iff, Set.mem_preimage, Set.mem_Icc]
    refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨hAn, hnB⟩ ↦ ?_⟩
    · subst hm; refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rw [mem_natPiSupp_iff, Pi.add_apply, natPiIndicator_eq_one hx]; omega
      · rw [mem_natPiSupp_iff, Pi.add_apply, hsum_eval] at hx
        by_contra hxB
        rw [natPiIndicator_eq_zero fun h ↦ hxB (hAB h),
          dite_eq_right_iff.mpr fun h ↦ (hxB h).elim] at hx
        omega
    · refine ⟨fun v ↦ if (eB.symm v).1 ∈ A then n (eB.symm v).1 - 1 else n (eB.symm v).1, ?_⟩
      funext x; rw [Pi.add_apply, hsum_eval]
      split_ifs with hxB hxA
      · have heq : (eB.symm (eB ⟨x, hxB⟩)).1 = x := congrArg Subtype.val (eB.symm_apply_apply _)
        have hpos : 0 < n x := mem_natPiSupp_iff.mp (hAn (heq ▸ hxA))
        rw [natPiIndicator_eq_one (heq ▸ hxA), heq]; omega
      · have heq : (eB.symm (eB ⟨x, hxB⟩)).1 = x := congrArg Subtype.val (eB.symm_apply_apply _)
        rw [natPiIndicator_eq_zero (heq ▸ hxA), heq, zero_add]
      · rw [natPiIndicator_eq_zero fun h ↦ hxB (hAB h), add_zero]
        by_contra hnx; exact hxB (hnB (mem_natPiSupp_iff.mpr (by omega)))

/-- Partitioning a family `Z` of subsets of a finite set `X` into pairwise disjoint boolean
intervals `[A i, B i]` yields a Stanley decomposition of `natPiSupp ⁻¹' Z` in `X → ℕ`. -/
theorem isStanleyDecomposition_preimage_natPiSupp {X ι : Type*} [Fintype X] [Finite ι]
    {Z : Set (Finset X)} {A B : ι → Finset X} (hAB : ∀ i, A i ⊆ B i)
    (hdisj : Pairwise (Disjoint on fun i : ι ↦ Set.Icc (A i) (B i)))
    (hZ : Z = ⋃ i : ι, Set.Icc (A i) (B i)) :
    IsStanleyDecomposition (natPiSupp ⁻¹' Z)
      (fun i ↦ natPiIndicator (A i)) (fun i ↦ natPiBasis (B i)) :=
  ⟨‹Finite ι›, fun i ↦ (isStanleySpace_and_stanleySpace_natPi (hAB i)).1,
    fun i j hij ↦ by
      rw [Function.onFun, (isStanleySpace_and_stanleySpace_natPi (hAB i)).2,
        (isStanleySpace_and_stanleySpace_natPi (hAB j)).2]
      exact (hdisj hij).preimage natPiSupp,
    by
      rw [hZ, Set.preimage_iUnion]
      exact Set.iUnion_congr fun i ↦ ((isStanleySpace_and_stanleySpace_natPi (hAB i)).2).symm⟩

/-- The canonical additive monoid homomorphism `(X → ℕ) →+ S` sending
`n ↦ ∑ x : X, n x • ι_map x`. -/
def freeMonoidLift {S X : Type*} [AddCommMonoid S] [Fintype X] (ι_map : X → S) :
    (X → ℕ) →+ S where
  toFun n := ∑ x : X, n x • ι_map x
  map_zero' := by simp
  map_add' m n := by simp [add_nsmul, Finset.sum_add_distrib]

theorem freeMonoidLift_def {S X : Type*} [AddCommMonoid S] [Fintype X] (ι_map : X → S)
    (n : X → ℕ) : freeMonoidLift ι_map n = ∑ x : X, n x • ι_map x := by rfl

@[simp, grind =]
theorem freeMonoidLift_apply {S X : Type*} [AddCommMonoid S] [Fintype X] (ι_map : X → S)
    (n : X → ℕ) : freeMonoidLift ι_map n = ∑ x : X, n x • ι_map x := by rfl

/-- Given a set-theoretic section `σ : S → (X → ℕ)` of `freeMonoidLift ι_map`, any Stanley
decomposition `(a, B)` of `Set.range σ` pushes forward injectively on each `B i` to a Stanley
decomposition of `S`. -/
theorem isStanleyDecomposition_of_section {S X ι : Type*} [AddCommMonoid S] [Fintype X]
    [DecidableEq S] {ι_map : X → S} {σ : S → (X → ℕ)}
    (hsec : ∀ s : S, freeMonoidLift ι_map (σ s) = s)
    {a : ι → (X → ℕ)} {B : ι → Finset (X → ℕ)}
    (hD : IsStanleyDecomposition (Set.range σ) a B) :
    (∀ i : ι, Set.InjOn (freeMonoidLift ι_map) (B i : Set (X → ℕ))) ∧
      IsStanleyDecomposition (Set.univ : Set S)
        (fun i ↦ freeMonoidLift ι_map (a i))
        (fun i ↦ (B i).image (freeMonoidLift ι_map)) := by
  classical
  let π := freeMonoidLift ι_map
  rcases hD with ⟨hfin, hS, hdisj, hrange⟩
  have hinj_range : Set.InjOn π (Set.range σ) := by
    rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ h
    exact congrArg σ ((hsec s₁).symm.trans (h.trans (hsec s₂)))
  have hsub : ∀ i : ι, stanleySpace (a i) (B i) ⊆ Set.range σ :=
    fun i _ hs ↦ hrange ▸ Set.mem_iUnion.mpr ⟨i, hs⟩
  have hinjB : ∀ i : ι, Set.InjOn π (B i : Set (X → ℕ)) := fun i u hu v hv huv ↦ by
    have hmem : ∀ w : X → ℕ, w ∈ B i → a i + w ∈ stanleySpace (a i) (B i) := fun w hw ↦
      mem_stanleySpace_iff.mpr ⟨Pi.single ⟨w, hw⟩ 1, by
        rw [Finset.sum_eq_single ⟨w, hw⟩]; · simp
        · intro b _ hb; simp [hb]
        · intro h; exact (h (Finset.mem_univ _)).elim⟩
    exact add_left_cancel (hinj_range (hsub i (hmem u hu)) (hsub i (hmem v hv))
      (by rw [map_add, map_add, huv]))
  have hpull : ∀ (i : ι) (m : ↥((B i).image π) → ℕ),
      π (a i) + ∑ c : ↥((B i).image π), m c • (c : S) =
        π (a i + ∑ b : B i, m ⟨π b.1, Finset.mem_image_of_mem π b.2⟩ • (b : X → ℕ)) := by
    intro i m; rw [map_add, map_sum]; congr 1
    let e : B i ≃ ↥((B i).image π) :=
      { toFun := fun b ↦ ⟨π b.1, Finset.mem_image_of_mem π b.2⟩
        invFun := fun c ↦
          have hc := Finset.mem_image.mp c.2
          ⟨hc.choose, hc.choose_spec.1⟩
        left_inv := fun b ↦ Subtype.ext <| hinjB i
          (show ∃ b' ∈ B i, π b' = π b.1 from ⟨b.1, b.2, rfl⟩).choose_spec.1 b.2
          (show ∃ b' ∈ B i, π b' = π b.1 from ⟨b.1, b.2, rfl⟩).choose_spec.2
        right_inv := fun c ↦ Subtype.ext (Finset.mem_image.mp c.2).choose_spec.2 }
    rw [← e.sum_comp (fun c : ↥((B i).image π) ↦ m c • (c : S))]
    exact Finset.sum_congr rfl fun b _ ↦
      (map_nsmul π (m ⟨π b.1, Finset.mem_image_of_mem π b.2⟩) b.1).symm
  have hspace_eq : ∀ i : ι,
      stanleySpace (π (a i)) ((B i).image π) = π '' stanleySpace (a i) (B i) := fun i ↦ by
    ext s; rw [mem_stanleySpace_iff, Set.mem_image]
    refine ⟨fun ⟨m, hm⟩ ↦ ⟨_, mem_stanleySpace_iff.mpr ⟨_, rfl⟩, (hpull i m).symm.trans hm⟩,
      fun ⟨x, hx, hs⟩ ↦ ?_⟩
    rcases mem_stanleySpace_iff.mp hx with ⟨n, rfl⟩
    refine ⟨fun c ↦ n ⟨(Finset.mem_image.mp c.2).choose,
      (Finset.mem_image.mp c.2).choose_spec.1⟩, ?_⟩
    rw [hpull i]; refine (congrArg π <| congrArg (a i + ·) <| Finset.sum_congr rfl fun b _ ↦ ?_
      ).trans hs
    have hc : ∃ b' ∈ B i, π b' = π b.1 := ⟨b.1, b.2, rfl⟩
    have hb_eq : (⟨hc.choose, hc.choose_spec.1⟩ : B i) = b :=
      Subtype.ext (hinjB i hc.choose_spec.1 b.2 hc.choose_spec.2)
    dsimp; rw [hb_eq]
  refine ⟨hinjB, hfin, fun i ↦ isStanleySpace_of_injective fun m₁ m₂ hm ↦ ?_,
    fun i j hij ↦ ?_, ?_⟩
  · dsimp only at hm
    rw [hpull i m₁, hpull i m₂] at hm
    have h_eq := (hS i).2 (hinj_range (hsub i (mem_stanleySpace_iff.mpr ⟨_, rfl⟩))
      (hsub i (mem_stanleySpace_iff.mpr ⟨_, rfl⟩)) hm)
    funext c; rcases Finset.mem_image.mp c.2 with ⟨b, hb, hbc⟩
    have hmb := congrFun h_eq ⟨b, hb⟩
    rwa [show (⟨π b, Finset.mem_image_of_mem π hb⟩ : ↥((B i).image π)) = c from Subtype.ext hbc]
      at hmb
  · rw [Function.onFun, hspace_eq i, hspace_eq j, Set.disjoint_left]
    rintro s ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact Set.disjoint_left.mp (hdisj hij) hx (hinj_range (hsub i hx) (hsub j hy) hyx.symm ▸ hy)
  · ext s; rw [Set.mem_iUnion]
    refine ⟨fun _ ↦ ?_, fun _ ↦ Set.mem_univ s⟩
    rcases Set.mem_iUnion.mp (hrange ▸ Set.mem_range_self s) with ⟨i, hσi⟩
    exact ⟨i, (hspace_eq i).symm ▸ ⟨σ s, hσi, hsec s⟩⟩

/-- Specialization of `isStanleyDecomposition_of_section` to coordinate Stanley spaces
`(natPiIndicator (A i), natPiBasis (C i))` with `A i ⊆ C i`. -/
theorem isStanleyDecomposition_of_section_natPiBasis {S X ι : Type*} [AddCommMonoid S]
    [Fintype X] [DecidableEq S] {ι_map : X → S} {σ : S → (X → ℕ)}
    (hsec : ∀ s : S, freeMonoidLift ι_map (σ s) = s)
    {A C : ι → Finset X} (hAC : ∀ i : ι, A i ⊆ C i)
    (hD : IsStanleyDecomposition (Set.range σ)
      (fun i ↦ natPiIndicator (A i)) (fun i ↦ natPiBasis (C i))) :
    (∀ i : ι, ((C i).image ι_map).card = (C i).card) ∧
      IsStanleyDecomposition (Set.univ : Set S)
        (fun i ↦ finsetSumElem ((A i).image ι_map))
        (fun i ↦ (C i).image ι_map) := by
  classical
  rcases isStanleyDecomposition_of_section hsec hD with ⟨hinjB, hDS⟩
  have hsingle : ∀ x : X, freeMonoidLift ι_map (natPiUnit x) = ι_map x := fun x ↦ by
    rw [freeMonoidLift_apply, Finset.sum_eq_single x]
    · rw [natPiUnit_self, one_smul]
    · intro y _ hy; rw [natPiUnit_of_ne hy, zero_smul]
    · intro h; exact (h (Finset.mem_univ x)).elim
  have hinjC : ∀ i : ι, Set.InjOn ι_map (C i : Set X) := fun i x hx y hy hxy ↦
    natPiUnit_injective X <| hinjB i (mem_natPiBasis_iff.mpr ⟨x, hx, rfl⟩)
      (mem_natPiBasis_iff.mpr ⟨y, hy, rfl⟩) (by rw [hsingle x, hsingle y, hxy])
  have himgB : ∀ i : ι, (natPiBasis (C i)).image (freeMonoidLift ι_map) = (C i).image ι_map := by
    intro i; ext s; simp only [Finset.mem_image, mem_natPiBasis_iff]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hs⟩ ↦ ⟨x, hx, (hsingle x).symm.trans hs⟩,
      fun ⟨x, hx, hs⟩ ↦ ⟨natPiUnit x, ⟨x, hx, rfl⟩, (hsingle x).trans hs⟩⟩
  have himgA : ∀ i : ι,
      freeMonoidLift ι_map (natPiIndicator (A i)) = finsetSumElem ((A i).image ι_map) := by
    intro i
    rw [freeMonoidLift_apply, finsetSumElem_def, Finset.sum_image ((hinjC i).mono (hAC i))]
    have hterm : ∀ x ∈ (Finset.univ : Finset X),
        natPiIndicator (A i) x • ι_map x = if x ∈ A i then ι_map x else 0 := fun x _ ↦ by
      split_ifs with hx
      · rw [natPiIndicator_eq_one hx, one_smul]
      · rw [natPiIndicator_eq_zero hx, zero_smul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
  refine ⟨fun i ↦ Finset.card_image_of_injOn (hinjC i), ?_⟩
  convert hDS using 1 <;> funext i
  · exact (himgA i).symm
  · exact (himgB i).symm

end CombinatorialConstructions

end AddMonoidAlgebra

/-! ### 5. Finite Poset Lower-Set Partition -/

namespace LowerSet

open Function

section FinitePoset

variable {P : Type*} [PartialOrder P] [Fintype P]

/-- The finite set of maximal elements of a lower set `I` in a finite partially ordered set `P`. -/
noncomputable def maximals (I : LowerSet P) : Finset P :=
  @Finset.filter P (fun x ↦ x ∈ I ∧ ∀ y ∈ I, x ≤ y → x = y) (Classical.decPred _) Finset.univ

theorem maximals_def (I : LowerSet P) :
    I.maximals = @Finset.filter P (fun x ↦ x ∈ I ∧ ∀ y ∈ I, x ≤ y → x = y)
      (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_maximals_iff {I : LowerSet P} {x : P} :
    x ∈ I.maximals ↔ x ∈ I ∧ ∀ y ∈ I, x ≤ y → x = y := by
  rw [maximals_def, @Finset.mem_filter _ _ (Classical.decPred _)]; simp

/-- The underlying finite set of elements of a lower set `I` in a finite poset `P`. -/
noncomputable def toFinset' (I : LowerSet P) : Finset P :=
  @Finset.filter P (· ∈ I) (Classical.decPred _) Finset.univ

theorem toFinset'_def (I : LowerSet P) :
    I.toFinset' = @Finset.filter P (· ∈ I) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_toFinset'_iff {I : LowerSet P} {x : P} : x ∈ I.toFinset' ↔ x ∈ I := by
  rw [toFinset'_def, @Finset.mem_filter _ _ (Classical.decPred _)]; simp

/-- Every subset `Q : Finset P` of a finite poset `P` belongs to `[I.maximals, I.toFinset']` for a
unique lower set `I : LowerSet P`, namely `lowerClosure (Q : Set P)`. -/
theorem existsUnique_mem_Icc_maximals (Q : Finset P) :
    ∃! I : LowerSet P, I.maximals ⊆ Q ∧ Q ⊆ I.toFinset' := by
  refine ⟨lowerClosure (Q : Set P), ⟨fun x hx ↦ ?_, fun q hq ↦ ?_⟩, fun J ⟨hJmax, hQJ⟩ ↦ ?_⟩
  · rcases mem_maximals_iff.mp hx with ⟨hxI, hxmax⟩
    rcases mem_lowerClosure.mp hxI with ⟨q, hqQ, hxq⟩
    exact hxmax q (subset_lowerClosure hqQ) hxq ▸ hqQ
  · exact mem_toFinset'_iff.mpr (subset_lowerClosure hq)
  · refine le_antisymm (fun x hxJ ↦ ?_)
      (lowerClosure_le.mpr fun q hq ↦ mem_toFinset'_iff.mp (hQJ hq))
    rcases Finite.exists_le_maximal (p := (· ∈ J)) hxJ with ⟨m, hxm, hmmax⟩
    exact mem_lowerClosure.mpr ⟨m, hJmax (mem_maximals_iff.mpr
      ⟨hmmax.prop, fun y hyJ hmy ↦ le_antisymm hmy (hmmax.le_of_ge hyJ hmy)⟩), hxm⟩

/-- The boolean intervals `[I.maximals, I.toFinset']` indexed by `I : LowerSet P` are pairwise
disjoint. -/
theorem pairwiseDisjoint_Icc_maximals :
    Pairwise (Disjoint on fun I : LowerSet P ↦ Set.Icc I.maximals I.toFinset') :=
  fun _ _ hIJ ↦ Set.disjoint_left.mpr fun Q hQI hQJ ↦
    hIJ ((existsUnique_mem_Icc_maximals Q).unique hQI hQJ)

/-- The boolean intervals `[I.maximals, I.toFinset']` indexed by `I : LowerSet P` partition the
power set of `P`. -/
theorem univ_eq_iUnion_Icc_maximals :
    (Set.univ : Set (Finset P)) = ⋃ I : LowerSet P, Set.Icc I.maximals I.toFinset' := by
  ext Q; rw [Set.mem_iUnion]
  exact ⟨fun _ ↦ (existsUnique_mem_Icc_maximals Q).exists, fun _ ↦ Set.mem_univ Q⟩

end FinitePoset

end LowerSet

/-! ### 6. Concrete Graded Monoid Benchmarks -/

namespace AddMonoidAlgebra

open scoped Pointwise

/-- Total-degree homomorphism `(x, y) ↦ x + y` on `ℕ × ℕ`. -/
def natProdTotalDeg : ℕ × ℕ →+ ℕ where
  toFun p := p.1 + p.2
  map_zero' := rfl
  map_add' _ _ := by dsimp; omega

/-- Base shifts of the two-piece lower/upper triangle Stanley decomposition of `ℕ × ℕ`. -/
def natProdStanleyShift : Bool → ℕ × ℕ | false => (0, 0) | true => (1, 0)

/-- Generator sets of the two-piece lower/upper triangle Stanley decomposition of `ℕ × ℕ`. -/
def natProdStanleyGen : Bool → Finset (ℕ × ℕ)
  | false => {(1, 1), (0, 1)}
  | true => {(1, 1), (1, 0)}

private lemma sum_natProdStanleyGen_false (m : natProdStanleyGen false → ℕ) :
    ∑ b : natProdStanleyGen false, m b • (b : ℕ × ℕ) =
      (m ⟨(1, 1), by decide⟩, m ⟨(1, 1), by decide⟩ + m ⟨(0, 1), by decide⟩) := by
  have huniv : (Finset.univ : Finset (natProdStanleyGen false)) =
      {⟨(1, 1), by decide⟩, ⟨(0, 1), by decide⟩} := by decide
  rw [huniv, Finset.sum_pair (by decide)]; ext <;> simp

private lemma sum_natProdStanleyGen_true (m : natProdStanleyGen true → ℕ) :
    ∑ b : natProdStanleyGen true, m b • (b : ℕ × ℕ) =
      (m ⟨(1, 1), by decide⟩ + m ⟨(1, 0), by decide⟩, m ⟨(1, 1), by decide⟩) := by
  have huniv : (Finset.univ : Finset (natProdStanleyGen true)) =
      {⟨(1, 1), by decide⟩, ⟨(1, 0), by decide⟩} := by decide
  rw [huniv, Finset.sum_pair (by decide)]; ext <;> simp

/-- Non-trivial two-piece Stanley decomposition of `ℕ × ℕ` into `{(x, y) | x ≤ y}` and
`{(x, y) | y < x}`. -/
theorem isStanleyDecomposition_natProd :
    IsStanleyDecomposition (Set.univ : Set (ℕ × ℕ)) natProdStanleyShift natProdStanleyGen := by
  have hfalse : stanleySpace (natProdStanleyShift false) (natProdStanleyGen false) =
      {p : ℕ × ℕ | p.1 ≤ p.2} := by
    ext ⟨x, y⟩; rw [mem_stanleySpace_iff, Set.mem_ofPred]
    refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun hxy ↦ ⟨fun b ↦ if b.1 = (1, 1) then x else y - x, ?_⟩⟩
    · rw [sum_natProdStanleyGen_false] at hm
      have hx := congrArg Prod.fst hm; have hy := congrArg Prod.snd hm
      dsimp [natProdStanleyShift] at hx hy; omega
    · rw [sum_natProdStanleyGen_false]; ext <;> dsimp [natProdStanleyShift] <;> omega
  have htrue : stanleySpace (natProdStanleyShift true) (natProdStanleyGen true) =
      {p : ℕ × ℕ | p.2 < p.1} := by
    ext ⟨x, y⟩; rw [mem_stanleySpace_iff, Set.mem_ofPred]
    refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun hxy ↦ ⟨fun b ↦ if b.1 = (1, 1) then y else x - 1 - y, ?_⟩⟩
    · rw [sum_natProdStanleyGen_true] at hm
      have hx := congrArg Prod.fst hm; have hy := congrArg Prod.snd hm
      dsimp [natProdStanleyShift] at hx hy; omega
    · rw [sum_natProdStanleyGen_true]; ext <;> dsimp [natProdStanleyShift] <;> omega
  refine ⟨inferInstance, fun i ↦ (isStanleySpace_iff_of_isCancelAdd _ _).mpr fun m₁ m₂ hm ↦ ?_,
    fun i j hij ↦ ?_, ?_⟩
  · cases i <;> dsimp only at hm
    · rw [sum_natProdStanleyGen_false, sum_natProdStanleyGen_false, Prod.mk.injEq] at hm
      funext u
      have hu : u = ⟨(1, 1), by decide⟩ ∨ u = ⟨(0, 1), by decide⟩ := by decide +revert
      rcases hu with rfl | rfl <;> omega
    · rw [sum_natProdStanleyGen_true, sum_natProdStanleyGen_true, Prod.mk.injEq] at hm
      funext u
      have hu : u = ⟨(1, 1), by decide⟩ ∨ u = ⟨(1, 0), by decide⟩ := by decide +revert
      rcases hu with rfl | rfl <;> omega
  · cases i <;> cases j
    · exact (hij rfl).elim
    · rw [Function.onFun, hfalse, htrue, Set.disjoint_left]; intro p h1 h2; dsimp at h1 h2; omega
    · rw [Function.onFun, htrue, hfalse, Set.disjoint_left]; intro p h1 h2; dsimp at h1 h2; omega
    · exact (hij rfl).elim
  · ext p; rw [Set.mem_iUnion]
    exact ⟨fun _ ↦ if h : p.1 ≤ p.2 then ⟨false, hfalse.symm ▸ h⟩ else
      ⟨true, htrue.symm ▸ lt_of_not_ge h⟩, fun _ ↦ Set.mem_univ p⟩

private lemma natProd_pos_deg :
    ∀ (i : Bool), ∀ b ∈ natProdStanleyGen i, 0 < natProdTotalDeg b := by decide

/-- The Hilbert series of `ℕ × ℕ` under total degree has pole order `2` at `z = 1`. -/
theorem poleOrderAtOne_natProd :
    (monoidHilbertSeries natProdTotalDeg).poleOrderAtOne = 2 :=
  (isStanleyDecomposition_natProd.poleOrderAtOne_monoidHilbertSeries natProd_pos_deg).trans
    (by decide)

/-- The Hilbert series of `ℕ × ℕ` under total degree has multiplicity `1` at `z = 1`. -/
theorem multiplicityAtOne_natProd :
    (monoidHilbertSeries natProdTotalDeg).multiplicityAtOne = 1 := by
  rw [isStanleyDecomposition_natProd.multiplicityAtOne_monoidHilbertSeries natProd_pos_deg]
  have hsup : (Finset.univ.sup fun j : Bool ↦ (natProdStanleyGen j).card) = 2 := by decide
  have hfilt : Finset.univ.filter (fun i : Bool ↦ (natProdStanleyGen i).card = 2) =
      {false, true} := by decide
  rw [hsup, hfilt, Finset.sum_pair (by decide)]; simp only [natProdStanleyGen]
  rw [Finset.prod_pair (by decide), Finset.prod_pair (by decide)]; norm_num [natProdTotalDeg]

private abbrev evenNatSubmonoid : AddSubmonoid ℕ := (2 : ℕ) • ⊤

private lemma evenNatSubmonoid_decomp :
    ∃ g2 : evenNatSubmonoid, g2.1 = 2 ∧
      IsStanleyDecomposition (Set.univ : Set evenNatSubmonoid)
        (fun _ : Unit ↦ 0) (fun _ : Unit ↦ {g2}) := by
  have h2 : (2 : ℕ) ∈ evenNatSubmonoid :=
    (AddSubmonoid.mem_smul_pointwise_iff_exists 2 2 ⊤).mpr ⟨1, trivial, rfl⟩
  let g2 : evenNatSubmonoid := ⟨2, h2⟩
  let u₀ : ({g2} : Finset evenNatSubmonoid) := ⟨g2, Finset.mem_singleton_self g2⟩
  refine ⟨g2, rfl, ⟨inferInstance,
    fun _ ↦ (isStanleySpace_iff_of_isCancelAdd _ _).mpr fun m₁ m₂ hm ↦ ?_,
    fun _ _ h ↦ (h rfl).elim, ?_⟩⟩
  · dsimp only at hm; funext u
    have hu : u = u₀ := Subsingleton.elim _ _; subst hu
    have huniv : (Finset.univ : Finset ({g2} : Finset evenNatSubmonoid)) = {u₀} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun _ _ ↦ Subsingleton.elim _ _⟩
    rw [huniv, Finset.sum_singleton, Finset.sum_singleton] at hm
    have hv : m₁ u₀ * 2 = m₂ u₀ * 2 := by
      simpa [u₀, g2, smul_eq_mul] using congrArg evenNatSubmonoid.subtype hm
    omega
  · ext ⟨s, hs⟩; rw [Set.mem_iUnion]
    refine ⟨fun _ ↦ ⟨(), mem_stanleySpace_iff.mpr ?_⟩, fun _ ↦ Set.mem_univ _⟩
    rcases (AddSubmonoid.mem_smul_pointwise_iff_exists s 2 ⊤).mp hs with ⟨k, -, hk⟩
    have huniv : (Finset.univ : Finset ({g2} : Finset evenNatSubmonoid)) = {u₀} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun _ _ ↦ Subsingleton.elim _ _⟩
    refine ⟨fun _ ↦ k, Subtype.ext ?_⟩
    rw [huniv, Finset.sum_singleton, zero_add]
    change k * 2 = s; change 2 * k = s at hk; omega

/-- For the even numerical submonoid `2 • ⊤ : AddSubmonoid ℕ` graded by inclusion, the Hilbert
series has pole order `1` at `z = 1`. -/
theorem poleOrderAtOne_evenNatSubmonoid :
    (monoidHilbertSeries ((2 : ℕ) • (⊤ : AddSubmonoid ℕ)).subtype).poleOrderAtOne = 1 := by
  rcases evenNatSubmonoid_decomp with ⟨g2, hg2, hD⟩
  have hpos : ∀ (_ : Unit), ∀ b ∈ ({g2} : Finset evenNatSubmonoid),
      0 < evenNatSubmonoid.subtype b := fun _ b hb ↦ by
    rw [Finset.mem_singleton.mp hb]; change 0 < g2.1; omega
  exact (hD.poleOrderAtOne_monoidHilbertSeries hpos).trans (by simp)

/-- For the even numerical submonoid `2 • ⊤ : AddSubmonoid ℕ` graded by inclusion, the Hilbert
series has multiplicity `1 / 2` at `z = 1`. -/
theorem multiplicityAtOne_evenNatSubmonoid :
    (monoidHilbertSeries ((2 : ℕ) • (⊤ : AddSubmonoid ℕ)).subtype).multiplicityAtOne = 1 / 2 := by
  rcases evenNatSubmonoid_decomp with ⟨g2, hg2, hD⟩
  have hpos : ∀ (_ : Unit), ∀ b ∈ ({g2} : Finset evenNatSubmonoid),
      0 < evenNatSubmonoid.subtype b := fun _ b hb ↦ by
    rw [Finset.mem_singleton.mp hb]; change 0 < g2.1; omega
  exact (hD.multiplicityAtOne_monoidHilbertSeries hpos).trans
    (by simp [AddSubmonoid.subtype_apply, hg2])

end AddMonoidAlgebra
