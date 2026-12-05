module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Nakayama

import Mathlib.Tactic

/-!
# Partial Reducibility Ideals and Cross-Partition Submodule Quotients Across Block Bipartitions

Develops tables of `A`-submodules (`PartitGmaLattice`) in a commutative `A`-algebra `K`, their
pairwise trace ideals and partial reducibility ideals $I_{\mathcal{P}_1, \mathcal{P}_2}$, and
cross-partition quotient `(A ⧸ J)`-modules (`blockExtQuot`) with their linear duals
(`galoisExtDual`), motivated by the submodule-lattice formalism of Bellaïche–Chenevier (2009,
*Astérisque* **324**, §1.5.2, Prop. 1.5.9, Cor. 1.7.3, §1.8) and Chenevier (2011, *Ann. Sci. École
Norm. Sup.* **44**, 963–1019).

The general submodule-lattice theory includes Nakayama nonvanishing over local rings. The
bidirectional nonvanishing, dual nontriviality, and `F`-dimension lower bounds are formalized for
the monomial-ideal model `valLattice F tbl` over `Polynomial F` attached to `ℕ`-valued exponent
tables `ValuedGmaTable`, rather than for general GMA algebras, representations, or `Ext¹` groups.

## Main definitions
- `BlockCutPartition`, `IsProperBlockCut`: proper bipartitions of `Fin (m + 2)`.
- `PartitGmaLattice`, `IsGmaSubmoduleFamily`, `partRedIdeal`: submodule tables and partial
  reducibility ideals.
- `blockExtQuot`, `galoisExtDual`, `totalForwardExt`: cross-partition quotient modules, their
  linear duals, and direct products.
- `ValuedGmaTable`, `valLattice`, `IsConjDualSymmetric`: `ℕ`-exponent tables, monomial-ideal
  lattices over `Polynomial F`, and involution symmetry.

## Main results
- `nontrivial_blockExtQuot_of_isLocalRing`: Nakayama nonvanishing of `blockExtQuot` over a local
  ring.
- `bidirectional_ext_nonvanishing`, `bidirectional_galoisExtDual_nontrivial`: simultaneous forward
  and backward nonvanishing for `valLattice F tbl` over `Polynomial F`.
- `card_le_finrank_totalForwardExt`, `card_le_finrank_of_parallel_min`: `F`-dimension lower bounds
  on `totalForwardExt` for `valLattice F tbl`.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.SplitPartitExtns

/-! ### 1. Proper block bipartitions on `Fin (m + 2)` -/
/-- Ordered pair of block index subsets `(partOne, partTwo)` on `Fin (m + 2)`. -/
@[scoped ext]
structure BlockCutPartition (m : ℕ) where
  /-- First block index subset `𝒫₁ ⊆ Fin (m + 2)`. -/
  partOne : Finset (Fin (m + 2))
  /-- Second block index subset `𝒫₂ ⊆ Fin (m + 2)`. -/
  partTwo : Finset (Fin (m + 2))
/-- Reverses the two parts `(𝒫₁, 𝒫₂) ↦ (𝒫₂, 𝒫₁)` of a block cut partition. -/
def swapCut {m : ℕ} (cut : BlockCutPartition m) : BlockCutPartition m :=
  ⟨cut.partTwo, cut.partOne⟩
/-- First part of `swapCut cut` equals `cut.partTwo`. -/
@[scoped simp] theorem swapCut_partOne {m : ℕ} (cut : BlockCutPartition m) : (swapCut cut).partOne
    = cut.partTwo := rfl
/-- Second part of `swapCut cut` equals `cut.partOne`. -/
@[scoped simp] theorem swapCut_partTwo {m : ℕ} (cut : BlockCutPartition m) : (swapCut cut).partTwo
    = cut.partOne := rfl
/-- Swapping a block cut partition twice returns the original partition. -/
@[scoped simp] theorem swapCut_swapCut {m : ℕ} (cut : BlockCutPartition m) : swapCut (swapCut cut)
    = cut := rfl
/-- Directed cross-partition index pairs `𝒫₁ ×ˢ 𝒫₂` of a block cut. -/
def crossPairs {m : ℕ} (cut : BlockCutPartition m) : Finset (Fin (m + 2) × Fin (m + 2)) :=
  cut.partOne ×ˢ cut.partTwo
/-- Membership characterization for `crossPairs cut`. -/
@[scoped simp] theorem mem_crossPairs {m : ℕ} {cut : BlockCutPartition m} {p : Fin (m + 2) × Fin (m
    + 2)} : p ∈ crossPairs cut ↔ p.1 ∈ cut.partOne ∧ p.2 ∈ cut.partTwo := Finset.mem_product
/-- A block cut `(𝒫₁, 𝒫₂)` on `Fin (m + 2)` is proper if both parts are nonempty, disjoint, and
cover `Fin (m + 2)`. -/
def IsProperBlockCut {m : ℕ} (cut : BlockCutPartition m) : Prop :=
  cut.partOne.Nonempty ∧ cut.partTwo.Nonempty ∧
    Disjoint cut.partOne cut.partTwo ∧ cut.partOne ∪ cut.partTwo = Finset.univ
/-- Swapping the two parts preserves `IsProperBlockCut`. -/
theorem isProperBlockCut_swapCut {m : ℕ} {cut : BlockCutPartition m} (hcut : IsProperBlockCut cut)
    : IsProperBlockCut (swapCut cut) :=
  ⟨hcut.2.1, hcut.1, hcut.2.2.1.symm, by simpa [Finset.union_comm] using hcut.2.2.2⟩
/-- Every proper block cut has at least one directed cross-partition pair. -/
theorem crossPairs_nonempty {m : ℕ} {cut : BlockCutPartition m} (hcut : IsProperBlockCut cut) :
    (crossPairs cut).Nonempty := hcut.1.product hcut.2.1
private theorem ne_of_mem_cuts {m : ℕ} {cut : BlockCutPartition m} (hcut : IsProperBlockCut cut) {i
    j : Fin (m + 2)} (hi : i ∈ cut.partOne) (hj : j ∈ cut.partTwo) : i ≠ j :=
  Finset.disjoint_left.mp hcut.2.2.1 hi ∘ (· ▸ hj)

/-! ### 2. GMA submodule lattices and partial reducibility ideals -/
private theorem le_finset_sum_submod {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (s
    : Finset ι) (f : ι → Submodule R M) {i : ι} (hi : i ∈ s) : f i ≤ ∑ j ∈ s, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.notMem_empty i hi)
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Submodule.add_eq_sup]
    exact (Finset.mem_insert.mp hi).elim (· ▸ le_sup_left) fun hit ↦ (ih hit).trans le_sup_right
private theorem finset_sum_submod_le {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {s
    : Finset ι} {f : ι → Submodule R M} {N : Submodule R M} (h : ∀ i ∈ s, f i ≤ N) : (∑ i ∈ s, f i)
    ≤ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Submodule.add_eq_sup]
    exact sup_le (h a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
private theorem mem_add_submod_left {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {P Q
    : Submodule R M} {x : M} (hx : x ∈ P) : x ∈ P + Q :=
  Submodule.add_eq_sup P Q ▸ Submodule.mem_sup_left hx
private theorem mem_add_submod_right {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {P Q
    : Submodule R M} {x : M} (hx : x ∈ Q) : x ∈ P + Q :=
  Submodule.add_eq_sup P Q ▸ Submodule.mem_sup_right hx
/-- Table of `A`-submodules `A_{i, j} ≤ K` indexed by pairs in `Fin (m + 2)`, modeling the
off-diagonal submodule family of a GMA without formalizing the ambient GMA algebra. -/
@[scoped ext]
structure PartitGmaLattice (m : ℕ) (A K : Type*) [CommRing A] [CommRing K] [Algebra A K] where
  /-- Fractional `A`-submodule `A_{i, j} ≤ K` at block coordinates `(i, j)`. -/
  offMod : Fin (m + 2) → Fin (m + 2) → Submodule A K
/-- Structural GMA axioms: diagonal submodules equal the image of `A`, multiplication is
transitive, and opposite off-diagonal products land in the image of `A`. -/
def IsGmaSubmoduleFamily {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] (L :
    PartitGmaLattice m A K) : Prop :=
  (∀ i : Fin (m + 2), L.offMod i i = LinearMap.range (Algebra.linearMap A K)) ∧
    (∀ i l j : Fin (m + 2), ∀ x ∈ L.offMod i l, ∀ y ∈ L.offMod l j, x * y ∈ L.offMod i j) ∧
    (∀ i j : Fin (m + 2), ∀ x ∈ L.offMod i j, ∀ y ∈ L.offMod j i,
      x * y ∈ LinearMap.range (Algebra.linearMap A K))
/-- Every diagonal submodule of a GMA submodule family contains `1`. -/
theorem one_mem_diag_of_isGmaSubmoduleFamily {m : ℕ} {A K : Type*} [CommRing A] [CommRing K]
    [Algebra A K] {L : PartitGmaLattice m A K} (hL : IsGmaSubmoduleFamily L) (i : Fin (m + 2)) : (1
    : K) ∈ L.offMod i i := (hL.1 i).symm ▸ ⟨1, map_one (algebraMap A K)⟩
/-- Pairwise trace ideal `I_{i, j} ◁ A` generated by elements factoring as `x * y` (`x ∈ A_{i, j}`,
`y ∈ A_{j, i}`). -/
def pairTraceIdeal {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] (L :
    PartitGmaLattice m A K) (i j : Fin (m + 2)) : Ideal A :=
  Ideal.span {a : A | ∃ x : L.offMod i j, ∃ y : L.offMod j i, algebraMap A K a = x.1 * y.1}
/-- Symmetry `I_{i, j} = I_{j, i}` of the pairwise trace ideals over a commutative algebra `K`. -/
theorem pairTraceIdeal_symm {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] (L :
    PartitGmaLattice m A K) (i j : Fin (m + 2)) : pairTraceIdeal L i j = pairTraceIdeal L j i := by
  unfold pairTraceIdeal
  exact congrArg Ideal.span (Set.ext fun _ ↦
    ⟨fun ⟨x, y, ha⟩ ↦ ⟨y, x, ha.trans (mul_comm x.1 y.1)⟩,
     fun ⟨y, x, ha⟩ ↦ ⟨x, y, ha.trans (mul_comm y.1 x.1)⟩⟩)
/-- Bellaïche–Chenevier partial reducibility ideal `I_{𝒫₁, 𝒫₂} = ∑_{i ∈ 𝒫₁} ∑_{j ∈ 𝒫₂} I_{i, j}`. -/
def partRedIdeal {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] (L :
    PartitGmaLattice m A K) (cut : BlockCutPartition m) : Ideal A :=
  ∑ i ∈ cut.partOne, ∑ j ∈ cut.partTwo, pairTraceIdeal L i j
/-- Total reducibility ideal `I_tot = ∑_{i} ∑_{j ≠ i} I_{i, j}` across all distinct block pairs. -/
def totalRedIdeal {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] (L :
    PartitGmaLattice m A K) : Ideal A :=
  ∑ i : Fin (m + 2), ∑ j ∈ Finset.univ.erase i, pairTraceIdeal L i j
/-- Symmetry `I_{𝒫₂, 𝒫₁} = I_{𝒫₁, 𝒫₂}` of the partial reducibility ideal under `swapCut`. -/
theorem partRedIdeal_swapCut {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] (L :
    PartitGmaLattice m A K) (cut : BlockCutPartition m) : partRedIdeal L (swapCut cut) =
    partRedIdeal L cut := by
  unfold partRedIdeal
  rw [swapCut_partOne, swapCut_partTwo, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ pairTraceIdeal_symm L j i
private theorem pairTraceIdeal_le_partRedIdeal {m : ℕ} {A K : Type*} [CommRing A] [CommRing K]
    [Algebra A K] {L : PartitGmaLattice m A K} {cut : BlockCutPartition m} {i j : Fin (m + 2)} (hi
    : i ∈ cut.partOne) (hj : j ∈ cut.partTwo) : pairTraceIdeal L i j ≤ partRedIdeal L cut :=
  (le_finset_sum_submod cut.partTwo (fun j' ↦ pairTraceIdeal L i j') hj).trans
    (le_finset_sum_submod cut.partOne (fun i' ↦ ∑ j' ∈ cut.partTwo, pairTraceIdeal L i' j') hi)
/-- Containment characterization `partRedIdeal L cut ≤ J` via cross-block trace ideals. -/
theorem partRedIdeal_le_iff {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] {L :
    PartitGmaLattice m A K} {cut : BlockCutPartition m} {J : Ideal A} : partRedIdeal L cut ≤ J ↔ ∀
    i ∈ cut.partOne, ∀ j ∈ cut.partTwo, pairTraceIdeal L i j ≤ J :=
  ⟨fun h _ hi _ hj ↦ (pairTraceIdeal_le_partRedIdeal hi hj).trans h,
    fun h ↦ finset_sum_submod_le fun i hi ↦ finset_sum_submod_le fun j hj ↦ h i hi j hj⟩
/-- Monotonicity of `partRedIdeal` under entrywise inclusion of off-diagonal submodules. -/
theorem partRedIdeal_mono_offMod {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] {L₁
    L₂ : PartitGmaLattice m A K} (cut : BlockCutPartition m) (hle : ∀ i j : Fin (m + 2), L₁.offMod
    i j ≤ L₂.offMod i j) : partRedIdeal L₁ cut ≤ partRedIdeal L₂ cut := by
  rw [partRedIdeal_le_iff]
  intro i hi j hj
  refine (Ideal.span_mono ?_).trans (pairTraceIdeal_le_partRedIdeal hi hj)
  rintro a ⟨x, y, ha⟩
  exact ⟨⟨x.1, hle i j x.2⟩, ⟨y.1, hle j i y.2⟩, ha⟩
/-- Every proper cut's partial reducibility ideal is contained in `totalRedIdeal L`. -/
theorem partRedIdeal_le_totalRedIdeal {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    {L : PartitGmaLattice m A K} {cut : BlockCutPartition m} (hcut : IsProperBlockCut cut) :
    partRedIdeal L cut ≤ totalRedIdeal L :=
  partRedIdeal_le_iff.mpr fun i hi j hj ↦
    (le_finset_sum_submod (Finset.univ.erase i) (fun j' ↦ pairTraceIdeal L i j')
      (Finset.mem_erase.mpr ⟨(ne_of_mem_cuts hcut hi hj).symm, Finset.mem_univ j⟩)).trans
      (le_finset_sum_submod Finset.univ
        (fun i' ↦ ∑ j' ∈ Finset.univ.erase i', pairTraceIdeal L i' j') (Finset.mem_univ i))
/-- Properness `I_{𝒫₁, 𝒫₂} < ⊤` whenever every cross-block trace ideal lies inside `𝔪 < ⊤`. -/
theorem partRedIdeal_lt_top_of_le_properIdeal {m : ℕ} {A K : Type*} [CommRing A] [CommRing K]
    [Algebra A K] {L : PartitGmaLattice m A K} {cut : BlockCutPartition m} {𝔪 : Ideal A} (h𝔪 : 𝔪 <
    ⊤) (hle : ∀ i ∈ cut.partOne, ∀ j ∈ cut.partTwo, pairTraceIdeal L i j ≤ 𝔪) : partRedIdeal L cut
    < ⊤ := lt_of_le_of_lt (partRedIdeal_le_iff.mpr hle) h𝔪
/-- Cross-partition products `x * y` lift to `J` whenever `partRedIdeal L cut ≤ J`. -/
theorem exists_mem_ideal_eq_cross_mul {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    {L : PartitGmaLattice m A K} {cut : BlockCutPartition m} {J : Ideal A} (hL :
    IsGmaSubmoduleFamily L) (hJ : partRedIdeal L cut ≤ J) {i j : Fin (m + 2)} (hi : i ∈
    cut.partOne) (hj : j ∈ cut.partTwo) {x y : K} (hx : x ∈ L.offMod i j) (hy : y ∈ L.offMod j i) :
    ∃ a ∈ J, algebraMap A K a = x * y := by
  rcases hL.2.2 i j x hx y hy with ⟨a, ha⟩
  exact ⟨a, hJ (pairTraceIdeal_le_partRedIdeal hi hj (Ideal.subset_span ⟨⟨x, hx⟩, ⟨y, hy⟩, ha⟩)),
    ha⟩
/-- Sharpness of `partRedIdeal L cut ≤ J`: failure yields a cross-product nonzero modulo `J`. -/
theorem exists_cross_mul_of_not_partRedIdeal_le {m : ℕ} {A K : Type*} [CommRing A] [CommRing K]
    [Algebra A K] {L : PartitGmaLattice m A K} {cut : BlockCutPartition m} {J : Ideal A} (hnot : ¬
    partRedIdeal L cut ≤ J) : ∃ p : crossPairs cut, ∃ x : L.offMod p.1.1 p.1.2, ∃ y : L.offMod
    p.1.2 p.1.1, ∃ a : A, algebraMap A K a = x.1 * y.1 ∧ Ideal.Quotient.mk J a ≠ 0 := by
  rw [partRedIdeal_le_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨i, hi, j, hj, hij⟩
  rcases Set.not_subset.mp (fun hs ↦ hij (Ideal.span_le.mpr hs)) with ⟨a, ⟨x, y, ha⟩, haJ⟩
  exact ⟨⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩⟩, x, y, a, ha,
    haJ ∘ Ideal.Quotient.eq_zero_iff_mem.mp⟩

/-! ### 3. Cross-partition quotient modules and Nakayama nonvanishing -/
/-- Ambient `A`-submodule generated by `J • A_{i, j}` and two-step intermediate products. -/
def crossDecompRaw {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] (L :
    PartitGmaLattice m A K) (cut : BlockCutPartition m) (J : Ideal A) (i j : Fin (m + 2)) :
    Submodule A K :=
  J • L.offMod i j + (∑ k ∈ cut.partOne.erase i, L.offMod i k * L.offMod k j) +
    (∑ l ∈ cut.partTwo.erase j, L.offMod i l * L.offMod l j)
/-- Under `IsGmaSubmoduleFamily L`, `crossDecompRaw L cut J i j` lies inside `L.offMod i j`. -/
theorem crossDecompRaw_le_offMod {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] {L :
    PartitGmaLattice m A K} (hL : IsGmaSubmoduleFamily L) (cut : BlockCutPartition m) (J : Ideal A)
    (i j : Fin (m + 2)) : crossDecompRaw L cut J i j ≤ L.offMod i j := by
  unfold crossDecompRaw
  simp only [Submodule.add_eq_sup, sup_le_iff]
  exact ⟨⟨Submodule.smul_le_right, finset_sum_submod_le fun k _ ↦ Submodule.mul_le.mpr
    (hL.2.1 i k j)⟩, finset_sum_submod_le fun l _ ↦ Submodule.mul_le.mpr (hL.2.1 i l j)⟩
/-- Pullback of `crossDecompRaw L cut J i j` into an `A`-submodule of `L.offMod i j`. -/
def crossDecompSubmod {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] (L :
    PartitGmaLattice m A K) (cut : BlockCutPartition m) (J : Ideal A) (i j : Fin (m + 2)) :
    Submodule A (L.offMod i j) :=
  (crossDecompRaw L cut J i j).comap (L.offMod i j).subtype
/-- Quotient `(A ⧸ J)`-module `A_{i, j} ⧸ D_J(i, j)` where `D_J(i, j)` is generated by
`J • A_{i, j}` and two-step products, modeling the submodule quotient of Bellaïche–Chenevier
§1.5.2. -/
def blockExtQuot {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] (L :
    PartitGmaLattice m A K) (cut : BlockCutPartition m) (J : Ideal A) (j i : Fin (m + 2)) : Type _
    := (L.offMod i j) ⧸ crossDecompSubmod L cut J i j
/-- Additive group structure on `blockExtQuot L cut J j i`. -/
scoped instance instAddCommGroupBlockExtQuot {m : ℕ} {A K : Type*} [CommRing A] [CommRing K]
    [Algebra A K] (L : PartitGmaLattice m A K) (cut : BlockCutPartition m) (J : Ideal A) (j i : Fin
    (m + 2)) : AddCommGroup (blockExtQuot L cut J j i) :=
  Submodule.Quotient.addCommGroup (crossDecompSubmod L cut J i j)
/-- Canonical `(A ⧸ J)`-module structure on `blockExtQuot L cut J j i`. -/
scoped instance instModuleQuotBlockExtQuot {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra
    A K] (L : PartitGmaLattice m A K) (cut : BlockCutPartition m) (J : Ideal A) (j i : Fin (m + 2))
    : Module (A ⧸ J) (blockExtQuot L cut J j i) :=
  let N : Submodule A (L.offMod i j) := crossDecompSubmod L cut J i j
  have hJ : ∀ r ∈ J, ∀ v : L.offMod i j ⧸ N, r • v = 0 := fun r hr v ↦ by
    induction v using Submodule.Quotient.induction_on N with
    | H x =>
      change Submodule.Quotient.mk (r • x) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      change (r • x).1 ∈ J • L.offMod i j +
        (∑ k ∈ cut.partOne.erase i, L.offMod i k * L.offMod k j) +
        (∑ l ∈ cut.partTwo.erase j, L.offMod i l * L.offMod l j)
      rw [Submodule.add_eq_sup]
      refine Submodule.mem_sup_left ?_
      rw [Submodule.add_eq_sup]
      exact Submodule.mem_sup_left (Submodule.smul_mem_smul hr x.2)
  let instQ : Module (A ⧸ J) (L.offMod i j ⧸ N) :=
    { smul := fun q v ↦ Quotient.liftOn' q (· • v) fun r₁ r₂ hrel ↦ sub_eq_zero.mp (by
        rw [← sub_smul, hJ (r₁ - r₂) (Ideal.Quotient.eq.mp (Quotient.sound hrel)) v])
      one_smul := fun v ↦ one_smul A v
      mul_smul := fun q₁ q₂ v ↦ Quotient.inductionOn₂' q₁ q₂ fun r₁ r₂ ↦ mul_smul r₁ r₂ v
      smul_zero := fun q ↦ Quotient.inductionOn' q fun r ↦ smul_zero r
      smul_add := fun q v₁ v₂ ↦ Quotient.inductionOn' q fun r ↦ smul_add r v₁ v₂
      add_smul := fun q₁ q₂ v ↦ Quotient.inductionOn₂' q₁ q₂ fun r₁ r₂ ↦ add_smul r₁ r₂ v
      zero_smul := fun v ↦ zero_smul A v }
  instQ
/-- Quotient projection `A_{i, j} → E_J(j, i)` into `blockExtQuot L cut J j i`. -/
def blockExtMk {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] (L : PartitGmaLattice
    m A K) (cut : BlockCutPartition m) (J : Ideal A) (j i : Fin (m + 2)) (x : L.offMod i j) :
    blockExtQuot L cut J j i := Submodule.Quotient.mk x
/-- `blockExtMk` vanishes iff `x.1` belongs to `crossDecompRaw L cut J i j`. -/
@[scoped simp] theorem blockExtMk_eq_zero_iff {m : ℕ} {A K : Type*} [CommRing A] [CommRing K]
    [Algebra A K] {L : PartitGmaLattice m A K} {cut : BlockCutPartition m} {J : Ideal A} {j i : Fin
    (m + 2)} {x : L.offMod i j} : blockExtMk L cut J j i x = 0 ↔ x.1 ∈ crossDecompRaw L cut J i j
    :=
  Submodule.Quotient.mk_eq_zero (crossDecompSubmod L cut J i j)
/-- Linear dual `Module.Dual (A ⧸ J) (blockExtQuot L cut J j i)`, i.e.,
`Hom_{A/J}(A_{i, j} ⧸ D_J(i, j), A ⧸ J)` (motivated by Bellaïche–Chenevier Prop. 1.5.9). -/
def galoisExtDual {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] (L :
    PartitGmaLattice m A K) (cut : BlockCutPartition m) (J : Ideal A) (j i : Fin (m + 2)) : Type _
    := Module.Dual (A ⧸ J) (blockExtQuot L cut J j i)
/-- Additive group structure on `galoisExtDual L cut J j i`. -/
scoped instance instAddCommGroupGaloisExtDual {m : ℕ} {A K : Type*} [CommRing A] [CommRing K]
    [Algebra A K] (L : PartitGmaLattice m A K) (cut : BlockCutPartition m) (J : Ideal A) (j i : Fin
    (m + 2)) : AddCommGroup (galoisExtDual L cut J j i) := LinearMap.addCommGroup
/-- Canonical `(A ⧸ J)`-module structure on `galoisExtDual L cut J j i`. -/
scoped instance instModuleQuotGaloisExtDual {m : ℕ} {A K : Type*} [CommRing A] [CommRing K]
    [Algebra A K] (L : PartitGmaLattice m A K) (cut : BlockCutPartition m) (J : Ideal A) (j i : Fin
    (m + 2)) : Module (A ⧸ J) (galoisExtDual L cut J j i) := LinearMap.module
private theorem subsingleton_blockExtQuot_of_le_raw {m : ℕ} {A K : Type*} [CommRing A] [CommRing K]
    [Algebra A K] {L : PartitGmaLattice m A K} {cut : BlockCutPartition m} {J : Ideal A} {j i : Fin
    (m + 2)} (hle : L.offMod i j ≤ crossDecompRaw L cut J i j) : Subsingleton (blockExtQuot L cut J
    j i) := by
  let N := crossDecompSubmod L cut J i j
  change Subsingleton (L.offMod i j ⧸ N)
  refine ⟨fun u v ↦ ?_⟩
  induction u using Submodule.Quotient.induction_on N with
  | H x =>
    induction v using Submodule.Quotient.induction_on N with
    | H y =>
      exact ((Submodule.Quotient.mk_eq_zero N).mpr (hle x.2)).trans
        ((Submodule.Quotient.mk_eq_zero N).mpr (hle y.2)).symm
/-- `blockExtQuot` is nontrivial iff `L.offMod i j` is not contained in `crossDecompRaw`. -/
theorem nontrivial_blockExtQuot_iff {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    {L : PartitGmaLattice m A K} {cut : BlockCutPartition m} {J : Ideal A} {j i : Fin (m + 2)} :
    Nontrivial (blockExtQuot L cut J j i) ↔ ∃ x ∈ L.offMod i j, x ∉ crossDecompRaw L cut J i j :=
    by
  let N := crossDecompSubmod L cut J i j
  change Nontrivial (L.offMod i j ⧸ N) ↔ _
  refine ⟨fun _ ↦ ?_, fun ⟨x, hx, hnot⟩ ↦
    ⟨⟨Submodule.Quotient.mk ⟨x, hx⟩, 0, hnot ∘ (Submodule.Quotient.mk_eq_zero N).mp⟩⟩⟩
  rcases exists_ne (0 : L.offMod i j ⧸ N) with ⟨v, hv⟩
  induction v using Submodule.Quotient.induction_on N with
  | H x => exact ⟨x.1, x.2, hv ∘ (Submodule.Quotient.mk_eq_zero N).mpr⟩
/-- Abstract Nakayama nonvanishing over `J ≤ Ring.jacobson A` for finitely generated `offMod`. -/
theorem nontrivial_blockExtQuot_of_jacobson {m : ℕ} {A K : Type*} [CommRing A] [CommRing K]
    [Algebra A K] {L : PartitGmaLattice m A K} {cut : BlockCutPartition m} {J : Ideal A} {j i : Fin
    (m + 2)} [Module.Finite A (L.offMod i j)] (hne : L.offMod i j ≠ ⊥) (hjac : J ≤ Ring.jacobson A)
    (hk : ∀ k ∈ cut.partOne.erase i, L.offMod i k * L.offMod k j ≤ J • L.offMod i j) (hl : ∀ l ∈
    cut.partTwo.erase j, L.offMod i l * L.offMod l j ≤ J • L.offMod i j) : Nontrivial (blockExtQuot
    L cut J j i) := by
  rw [nontrivial_blockExtQuot_iff]
  have hraw : crossDecompRaw L cut J i j ≤ J • L.offMod i j := by
    unfold crossDecompRaw
    simp only [Submodule.add_eq_sup, sup_le_iff]
    exact ⟨⟨le_rfl, finset_sum_submod_le hk⟩, finset_sum_submod_le hl⟩
  by_contra hall
  push Not at hall
  have htop_le : (⊤ : Submodule A (L.offMod i j)) ≤ J • (⊤ : Submodule A (L.offMod i j)) := by
    intro x _
    have hxmem : x.1 ∈ Submodule.map (L.offMod i j).subtype
        (J • (⊤ : Submodule A (L.offMod i j))) := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
      exact hraw (hall x.1 x.2)
    rcases hxmem with ⟨y, hy, hyx⟩
    exact Subtype.ext hyx ▸ hy
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson J _ Module.Finite.fg_top htop_le hjac
  refine hne (eq_bot_iff.mpr fun z hz ↦ ?_)
  have hztop : (⟨z, hz⟩ : L.offMod i j) ∈ (⊤ : Submodule A (L.offMod i j)) := trivial
  rw [hbot, Submodule.mem_bot] at hztop
  exact congrArg Subtype.val hztop
/-- Local-ring specialization of Nakayama nonvanishing over `[IsLocalRing A]` for `J ≠ ⊤`. -/
theorem nontrivial_blockExtQuot_of_isLocalRing {m : ℕ} {A K : Type*} [CommRing A] [IsLocalRing A]
    [CommRing K] [Algebra A K] {L : PartitGmaLattice m A K} {cut : BlockCutPartition m} {J : Ideal
    A} {j i : Fin (m + 2)} [Module.Finite A (L.offMod i j)] (hne : L.offMod i j ≠ ⊥) (hJ : J ≠ ⊤)
    (hk : ∀ k ∈ cut.partOne.erase i, L.offMod i k * L.offMod k j ≤ J • L.offMod i j) (hl : ∀ l ∈
    cut.partTwo.erase j, L.offMod i l * L.offMod l j ≤ J • L.offMod i j) : Nontrivial (blockExtQuot
    L cut J j i) := by
  have hjac_eq : Ring.jacobson A = IsLocalRing.maximalIdeal A := by
    simpa [Ring.jacobson] using (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) bot_ne_top)
  exact nontrivial_blockExtQuot_of_jacobson hne (hjac_eq.symm ▸ IsLocalRing.le_maximalIdeal hJ)
    hk hl
/-- Sharpness of `J ≠ ⊤`: at the improper ideal `⊤`, `blockExtQuot` collapses to a subsingleton. -/
theorem subsingleton_blockExtQuot_top {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    (L : PartitGmaLattice m A K) (cut : BlockCutPartition m) (j i : Fin (m + 2)) : Subsingleton
    (blockExtQuot L cut ⊤ j i) :=
  subsingleton_blockExtQuot_of_le_raw fun _ hx ↦
    mem_add_submod_left (mem_add_submod_left (by simp [hx]))
/-- Sharpness of `J ≠ ⊤` on duals: `galoisExtDual L cut ⊤ j i` collapses to a subsingleton. -/
theorem subsingleton_galoisExtDual_top {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A
    K] (L : PartitGmaLattice m A K) (cut : BlockCutPartition m) (j i : Fin (m + 2)) : Subsingleton
    (galoisExtDual L cut ⊤ j i) := by
  have : Subsingleton (blockExtQuot L cut ⊤ j i) := subsingleton_blockExtQuot_top L cut j i
  change Subsingleton (blockExtQuot L cut ⊤ j i →ₗ[A ⧸ (⊤ : Ideal A)] (A ⧸ (⊤ : Ideal A)))
  exact ⟨fun f g ↦ LinearMap.ext fun v ↦ by
    rw [Subsingleton.elim v 0, LinearMap.map_zero, LinearMap.map_zero]⟩

/-! ### 4. Monomial-ideal tables over `Polynomial F` and bidirectional nonvanishing -/
/-- Nonnegative exponent matrix `expMat : Fin (m + 2) → Fin (m + 2) → ℕ` defining a monomial-ideal
lattice over `Polynomial F`. -/
@[scoped ext]
structure ValuedGmaTable (m : ℕ) where
  /-- Off-diagonal valuation exponent `w(i, j)` in `ℕ` for block `(i, j)`. -/
  expMat : Fin (m + 2) → Fin (m + 2) → ℕ
/-- Structural axioms on `ValuedGmaTable m`: zero diagonal, triangle inequality, and positive
off-diagonal trace exponents `1 ≤ w(i, j) + w(j, i)` for `i ≠ j`. -/
def IsValuedGmaTable {m : ℕ} (tbl : ValuedGmaTable m) : Prop :=
  (∀ i : Fin (m + 2), tbl.expMat i i = 0) ∧
    (∀ i l j : Fin (m + 2), tbl.expMat i j ≤ tbl.expMat i l + tbl.expMat l j) ∧
    (∀ i j : Fin (m + 2), i ≠ j → 1 ≤ tbl.expMat i j + tbl.expMat j i)
/-- Monomial-ideal `PartitGmaLattice` over `Polynomial F` with `(i, j)`-entry
`Ideal.span {X ^ w(i, j)}`. -/
noncomputable def valLattice {m : ℕ} (F : Type*) [CommRing F] (tbl : ValuedGmaTable m) :
    PartitGmaLattice m (Polynomial F) (Polynomial F) :=
  ⟨fun i j ↦ Ideal.span {Polynomial.X ^ tbl.expMat i j}⟩
/-- Entrywise formula for `(valLattice F tbl).offMod i j`. -/
@[scoped simp] theorem valLattice_offMod {m : ℕ} (F : Type*) [CommRing F] (tbl : ValuedGmaTable m)
    (i j : Fin (m + 2)) :
    (valLattice F tbl).offMod i j = Ideal.span {Polynomial.X ^ tbl.expMat i j} := rfl
/-- Every `IsValuedGmaTable` induces a genuine `IsGmaSubmoduleFamily` over `Polynomial F`. -/
theorem isGmaSubmoduleFamily_valLattice {m : ℕ} (F : Type*) [CommRing F] {tbl : ValuedGmaTable m}
    (htbl : IsValuedGmaTable tbl) : IsGmaSubmoduleFamily (valLattice F tbl) := by
  refine ⟨fun i ↦ by simp [valLattice, htbl.1 i, Ideal.span_singleton_one],
    fun i l j x hx y hy ↦ ?_, fun _ _ x _ y _ ↦ ⟨x * y, rfl⟩⟩
  simp only [valLattice_offMod, Ideal.mem_span_singleton] at hx hy ⊢
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  refine ⟨Polynomial.X ^ (tbl.expMat i l + tbl.expMat l j - tbl.expMat i j) * (a * b), ?_⟩
  have hpow : (Polynomial.X : Polynomial F) ^ tbl.expMat i j *
      Polynomial.X ^ (tbl.expMat i l + tbl.expMat l j - tbl.expMat i j) =
      Polynomial.X ^ tbl.expMat i l * Polynomial.X ^ tbl.expMat l j := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le (htbl.2.1 i l j)]
  rw [← mul_assoc (Polynomial.X ^ tbl.expMat i j), hpow]
  ring
/-- Pairwise trace ideal formula `I_{i, j} = (X ^ (w(i, j) + w(j, i)))` in `Polynomial F`. -/
theorem pairTraceIdeal_valLattice {m : ℕ} (F : Type*) [CommRing F] (tbl : ValuedGmaTable m) (i j :
    Fin (m + 2)) : pairTraceIdeal (valLattice F tbl) i j = Ideal.span {Polynomial.X ^ (tbl.expMat i
    j + tbl.expMat j i)} := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro a ⟨⟨x, hx⟩, ⟨y, hy⟩, ha⟩
    change a = x * y at ha
    rcases Ideal.mem_span_singleton.mp hx with ⟨u, rfl⟩
    rcases Ideal.mem_span_singleton.mp hy with ⟨v, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton, ha, pow_add]
    exact ⟨u * v, by ring⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span ⟨⟨_, Ideal.mem_span_singleton_self _⟩,
      ⟨_, Ideal.mem_span_singleton_self _⟩, pow_add Polynomial.X _ _⟩
private theorem span_X_lt_top (F : Type*) [CommRing F] [Nontrivial F] : (Ideal.span {Polynomial.X}
    : Ideal (Polynomial F)) < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  have h1 : (1 : Polynomial F) ∈ Ideal.span {Polynomial.X} := htop ▸ trivial
  rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff] at h1
  simp at h1
/-- Properness `partRedIdeal (valLattice F tbl) cut < ⊤` over any nontrivial commutative ring. -/
theorem partRedIdeal_valLattice_lt_top {m : ℕ} (F : Type*) [CommRing F] [Nontrivial F] {tbl :
    ValuedGmaTable m} (htbl : IsValuedGmaTable tbl) {cut : BlockCutPartition m} (hcut :
    IsProperBlockCut cut) : partRedIdeal (valLattice F tbl) cut < ⊤ := by
  refine partRedIdeal_lt_top_of_le_properIdeal (span_X_lt_top F) fun i hi j hj ↦ ?_
  rw [pairTraceIdeal_valLattice, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  have hpos := htbl.2.2 i j (ne_of_mem_cuts hcut hi hj)
  exact ⟨Polynomial.X ^ (tbl.expMat i j + tbl.expMat j i - 1),
    by rw [← pow_succ', Nat.sub_add_cancel hpos]⟩
/-- Coefficient-field `F`-vector space structure on `blockExtQuot` over `Polynomial F`. -/
noncomputable scoped instance instModuleCoeffFieldBlockExtQuot {m : ℕ} {F : Type*} [Field F] (L :
    PartitGmaLattice m (Polynomial F) (Polynomial F)) (cut : BlockCutPartition m) (J : Ideal
    (Polynomial F)) (j i : Fin (m + 2)) : Module F (blockExtQuot L cut J j i) :=
  Submodule.Quotient.module' (S := F) (crossDecompSubmod L cut J i j)
private noncomputable def blockExtLinearEquiv {m : ℕ} (F : Type*) [Field F] (L : PartitGmaLattice m
    (Polynomial F) (Polynomial F)) (cut : BlockCutPartition m) (J : Ideal (Polynomial F)) (j i :
    Fin (m + 2)) : (L.offMod i j ⧸ crossDecompSubmod L cut J i j) ≃ₗ[F] blockExtQuot L cut J j i
    where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Indecomposable cross-pair `(i, j) ∈ 𝒫₁ × 𝒫₂`: `w(i, j)` is strictly smaller than every two-step
factorization through `𝒫₁ \ {i}` and through `𝒫₂ \ {j}`. -/
def IsIndecomposableCrossPair {m : ℕ} (tbl : ValuedGmaTable m) (cut : BlockCutPartition m) (i j :
    Fin (m + 2)) : Prop :=
  i ∈ cut.partOne ∧ j ∈ cut.partTwo ∧
    (∀ k ∈ cut.partOne.erase i, tbl.expMat i j < tbl.expMat i k + tbl.expMat k j) ∧
    (∀ l ∈ cut.partTwo.erase j, tbl.expMat i j < tbl.expMat i l + tbl.expMat l j)
private def transposeValTable {m : ℕ} (tbl : ValuedGmaTable m) : ValuedGmaTable m :=
  ⟨fun a b ↦ tbl.expMat b a⟩
private theorem isValuedGmaTable_transpose {m : ℕ} {tbl : ValuedGmaTable m} (htbl :
    IsValuedGmaTable tbl) : IsValuedGmaTable (transposeValTable tbl) :=
  ⟨htbl.1, fun i l j ↦ Nat.add_comm _ _ ▸ htbl.2.1 j l i,
    fun i j hij ↦ Nat.add_comm _ _ ▸ htbl.2.2 j i hij.symm⟩
private def outZeroCard {m : ℕ} (tbl : ValuedGmaTable m) (a : Fin (m + 2)) : ℕ :=
  (Finset.univ.filter fun b : Fin (m + 2) ↦ tbl.expMat a b = 0).card
private theorem outZeroCard_lt_of_exp_eq_zero {m : ℕ} {tbl : ValuedGmaTable m} (htbl :
    IsValuedGmaTable tbl) {i k : Fin (m + 2)} (hik_ne : k ≠ i) (hik0 : tbl.expMat i k = 0) :
    outZeroCard tbl k < outZeroCard tbl i := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩)
  · rw [Finset.mem_filter] at hz ⊢
    have htri := htbl.2.1 i k z
    exact ⟨Finset.mem_univ z, by omega⟩
  · have hi_in : i ∈ Finset.univ.filter (fun b ↦ tbl.expMat i b = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, htbl.1 i⟩
    rw [← heq, Finset.mem_filter] at hi_in
    have hsum := htbl.2.2 i k hik_ne.symm
    omega
private theorem exp_lt_step_of_min_score {m : ℕ} {tbl : ValuedGmaTable m} (htbl : IsValuedGmaTable
    tbl) {i j k : Fin (m + 2)} (hki : k ≠ i) (hmin : (2 * m + 5) * tbl.expMat i j + outZeroCard tbl
    i + outZeroCard (transposeValTable tbl) j ≤ (2 * m + 5) * tbl.expMat k j + outZeroCard tbl k +
    outZeroCard (transposeValTable tbl) j) : tbl.expMat i j < tbl.expMat i k + tbl.expMat k j := by
  have hi_le : outZeroCard tbl i ≤ m + 2 := by
    simpa [outZeroCard] using Finset.card_le_univ
      (Finset.univ.filter fun c : Fin (m + 2) ↦ tbl.expMat i c = 0)
  have hk_le : outZeroCard tbl k ≤ m + 2 := by
    simpa [outZeroCard] using Finset.card_le_univ
      (Finset.univ.filter fun c : Fin (m + 2) ↦ tbl.expMat k c = 0)
  have hj_le : outZeroCard (transposeValTable tbl) j ≤ m + 2 := by
    simpa [outZeroCard] using Finset.card_le_univ
      (Finset.univ.filter fun c : Fin (m + 2) ↦ (transposeValTable tbl).expMat j c = 0)
  have hle_exp : tbl.expMat i j ≤ tbl.expMat k j := by
    by_contra hlt
    have hmul := Nat.mul_le_mul_left (2 * m + 5)
      (show tbl.expMat k j + 1 ≤ tbl.expMat i j by omega)
    nlinarith
  by_cases hik0 : tbl.expMat i k = 0
  · have hout := outZeroCard_lt_of_exp_eq_zero htbl hki hik0
    have hne : tbl.expMat k j ≠ tbl.expMat i j := fun heq ↦ by
      rw [heq] at hmin
      omega
    omega
  · omega
/-- Existence of an indecomposable cross-pair on `𝒫₁ ×ˢ 𝒫₂` via `Finset.exists_min_image`. -/
theorem exists_indecomposableCrossPair {m : ℕ} {tbl : ValuedGmaTable m} (htbl : IsValuedGmaTable
    tbl) {cut : BlockCutPartition m} (hcut : IsProperBlockCut cut) : ∃ p : crossPairs cut,
    IsIndecomposableCrossPair tbl cut p.1.1 p.1.2 := by
  let score : Fin (m + 2) × Fin (m + 2) → ℕ := fun p ↦
    (2 * m + 5) * tbl.expMat p.1 p.2 + outZeroCard tbl p.1 +
      outZeroCard (transposeValTable tbl) p.2
  rcases Finset.exists_min_image (crossPairs cut) score (crossPairs_nonempty hcut) with
    ⟨⟨i, j⟩, hp_mem, hp_min⟩
  rcases Finset.mem_product.mp hp_mem with ⟨hi, hj⟩
  refine ⟨⟨(i, j), hp_mem⟩, show IsIndecomposableCrossPair tbl cut i j from
    ⟨hi, hj, fun k hk ↦ ?_, fun l hl ↦ ?_⟩⟩
  · rcases Finset.mem_erase.mp hk with ⟨hki, hk1⟩
    exact exp_lt_step_of_min_score htbl hki (hp_min (k, j) (Finset.mem_product.mpr ⟨hk1, hj⟩))
  · rcases Finset.mem_erase.mp hl with ⟨hlj, hl2⟩
    have hmin_l : (2 * m + 5) * tbl.expMat i j + outZeroCard tbl i +
        outZeroCard (transposeValTable tbl) j ≤
        (2 * m + 5) * tbl.expMat i l + outZeroCard tbl i +
        outZeroCard (transposeValTable tbl) l := hp_min (i, l) (Finset.mem_product.mpr ⟨hi, hl2⟩)
    have hstep := exp_lt_step_of_min_score (isValuedGmaTable_transpose htbl) (i := j) (j := i)
      (k := l) hlj (by
        change (2 * m + 5) * tbl.expMat i j + outZeroCard (transposeValTable tbl) j +
            outZeroCard tbl i ≤
          (2 * m + 5) * tbl.expMat i l + outZeroCard (transposeValTable tbl) l +
            outZeroCard tbl i
        omega)
    dsimp [transposeValTable] at hstep
    omega
private theorem one_sub_pow_mem_ideal {R : Type*} [CommRing R] {I : Ideal R} {u : R}
    (hu : 1 - u ∈ I) : ∀ n : ℕ, 1 - u ^ n ∈ I
  | 0 => by simp
  | n + 1 => by
    rw [show 1 - u ^ (n + 1) = (1 - u) + u * (1 - u ^ n) by ring]
    exact I.add_mem hu (I.mul_mem_left u (one_sub_pow_mem_ideal hu n))
private theorem ideal_le_span_X_of_X_pow_mem {F : Type*} [Field F] {J : Ideal (Polynomial F)} (hJ :
    J ≠ ⊤) {M : ℕ} (hXM : Polynomial.X ^ M ∈ J) : J ≤ Ideal.span {Polynomial.X} := by
  intro f hf
  rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff]
  by_contra hc
  let a : Polynomial F := Polynomial.C (f.coeff 0)⁻¹ * f
  have ha : a ∈ J := J.mul_mem_left _ hf
  let u : Polynomial F := 1 - a
  rcases Polynomial.X_dvd_iff.mpr (by simp [u, a, inv_mul_cancel₀ hc] : u.coeff 0 = 0) with
    ⟨g, hg⟩
  have huM : u ^ M ∈ J := by
    rw [hg, mul_pow]
    exact J.mul_mem_right (g ^ M) hXM
  have h1sub : 1 - u ^ M ∈ J := one_sub_pow_mem_ideal (by simpa [u] using ha) M
  exact hJ ((Ideal.eq_top_iff_one J).mpr (by simpa using J.add_mem h1sub huM))
private theorem exists_X_pow_mem_of_partRedIdeal_le {m : ℕ} {F : Type*} [CommRing F] {tbl :
    ValuedGmaTable m} {cut : BlockCutPartition m} (hcut : IsProperBlockCut cut) {J : Ideal
    (Polynomial F)} (hred : partRedIdeal (valLattice F tbl) cut ≤ J) : ∃ M : ℕ, 1 ≤ M ∧
    (Polynomial.X : Polynomial F) ^ M ∈ J := by
  rcases crossPairs_nonempty hcut with ⟨⟨i₀, j₀⟩, hp⟩
  rcases Finset.mem_product.mp hp with ⟨hi₀, hj₀⟩
  have hij := (pairTraceIdeal_le_partRedIdeal hi₀ hj₀).trans hred
  rw [pairTraceIdeal_valLattice, Ideal.span_singleton_le_iff_mem] at hij
  by_cases h0 : tbl.expMat i₀ j₀ + tbl.expMat j₀ i₀ = 0
  · rw [h0, pow_zero] at hij
    exact ⟨1, le_refl 1, by simpa using J.mul_mem_left Polynomial.X hij⟩
  · exact ⟨tbl.expMat i₀ j₀ + tbl.expMat j₀ i₀, by omega, hij⟩
private theorem coeff_fin_sum_X_pow {F : Type*} [CommRing F] {a d : ℕ} (c : Fin d → F) (k : ℕ) : (∑
    t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (a + t.1)).coeff k = if h : a ≤ k ∧ k < a + d
    then c ⟨k - a, by omega⟩ else 0 := by
  change (Polynomial.lcoeff F k) _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  split_ifs with h
  · let idx : Fin d := ⟨k - a, by omega⟩
    rw [Finset.sum_eq_single idx]
    · simp [idx, Nat.add_sub_of_le h.1]
    · intro s _ hs
      have hne : k ≠ a + s.1 := fun heq ↦ hs (Fin.ext (by
        change s.1 = k - a
        omega))
      simp [hne]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ idx))
  · refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hne : k ≠ a + s.1 := by omega
    simp [hne]
private theorem poly_sub_coeff_sum_mem_span_X_pow {F : Type*} [CommRing F] {a d : ℕ} {p :
    Polynomial F} (hp : p ∈ Ideal.span {Polynomial.X ^ a}) : p - ∑ t : Fin d, Polynomial.C (p.coeff
    (a + t.1)) * Polynomial.X ^ (a + t.1) ∈ Ideal.span {Polynomial.X ^ (a + d)} := by
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro k hk
  rw [Polynomial.coeff_sub, coeff_fin_sum_X_pow]
  by_cases ha : a ≤ k
  · have hcond : a ≤ k ∧ k < a + d := ⟨ha, hk⟩
    simp [hcond, Nat.add_sub_of_le ha]
  · have hcond : ¬ (a ≤ k ∧ k < a + d) := fun hc ↦ ha hc.1
    rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
    have hlt : k < a := by omega
    simp [hcond, Polynomial.coeff_X_pow_mul', hlt]
private theorem coeff_eq_zero_of_mem_span_X_pow {F : Type*} [CommRing F] {n t : ℕ} {p : Polynomial
    F} (hp : p ∈ Ideal.span {Polynomial.X ^ n}) (ht : t < n) : p.coeff t = 0 :=
  (Polynomial.X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp hp)) t ht
private theorem surj_from_fin_of_span_le_raw {m : ℕ} (F : Type*) [Field F] {a d : ℕ} {L :
    PartitGmaLattice m (Polynomial F) (Polynomial F)} {cut : BlockCutPartition m} {J : Ideal
    (Polynomial F)} {j i : Fin (m + 2)} (hoff : L.offMod i j = Ideal.span {Polynomial.X ^ a})
    (hraw_ge : Ideal.span {Polynomial.X ^ (a + d)} ≤ crossDecompRaw L cut J i j) : ∃ f : (Fin d →
    F) →ₗ[F] (L.offMod i j ⧸ crossDecompSubmod L cut J i j), Function.Surjective f ∧ (∀ c : Fin d →
    F, (∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (a + t.1)) ∈ crossDecompRaw L cut J i j ↔
    f c = 0) := by
  let N := crossDecompSubmod L cut J i j
  let projF : L.offMod i j →ₗ[F] (L.offMod i j ⧸ N) := N.mkQ.restrictScalars F
  let bSub : Fin d → L.offMod i j := fun t ↦ ⟨Polynomial.X ^ (a + t.1), by
    rw [hoff]
    exact Ideal.mem_span_singleton.mpr ⟨Polynomial.X ^ t.1, pow_add _ a t.1⟩⟩
  let f : (Fin d → F) →ₗ[F] (L.offMod i j ⧸ N) :=
    Fintype.linearCombination F (fun t : Fin d ↦ projF (bSub t))
  have hval_sum : ∀ c : Fin d → F, (∑ t : Fin d, c t • bSub t).1 =
      ∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (a + t.1) := fun c ↦ by
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by simp [bSub, Algebra.smul_def, Polynomial.algebraMap_eq]
  have hf_apply : ∀ c : Fin d → F, f c = projF (∑ t : Fin d, c t • bSub t) := fun c ↦ by
    simp [f, Fintype.linearCombination_apply, map_sum]
  refine ⟨f, fun v ↦ ?_, fun c ↦ ?_⟩
  · induction v using Submodule.Quotient.induction_on N with
    | H x =>
      let c : Fin d → F := fun t ↦ x.1.coeff (a + t.1)
      refine ⟨c, eq_of_sub_eq_zero ?_⟩
      rw [hf_apply]
      change projF (∑ t : Fin d, c t • bSub t) - projF x = 0
      rw [← map_sub]
      refine (Submodule.Quotient.mk_eq_zero N).mpr (hraw_ge ?_)
      have hx_span : x.1 ∈ Ideal.span {Polynomial.X ^ a} := by
        rw [← hoff]
        exact x.2
      have hneg : (∑ t : Fin d, c t • bSub t - x).1 =
          -(x.1 - ∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (a + t.1)) := by
        rw [Submodule.coe_sub, hval_sum, neg_sub]
      change (∑ t : Fin d, c t • bSub t - x).1 ∈ Ideal.span {Polynomial.X ^ (a + d)}
      rw [hneg]
      exact Submodule.neg_mem _ (poly_sub_coeff_sum_mem_span_X_pow (d := d) hx_span)
  · rw [hf_apply, ← hval_sum c]
    exact (Submodule.Quotient.mk_eq_zero N).symm
private theorem finrank_blockExtQuot_of_span_eq {m : ℕ} (F : Type*) [Field F] (a d : ℕ) {L :
    PartitGmaLattice m (Polynomial F) (Polynomial F)} {cut : BlockCutPartition m} {J : Ideal
    (Polynomial F)} {j i : Fin (m + 2)} (hoff : L.offMod i j = Ideal.span {Polynomial.X ^ a}) (hraw
    : crossDecompRaw L cut J i j = Ideal.span {Polynomial.X ^ (a + d)}) : Module.Finite F
    (blockExtQuot L cut J j i) ∧ Module.finrank F (blockExtQuot L cut J j i) = d := by
  rcases surj_from_fin_of_span_le_raw F hoff hraw.ge with ⟨f, hsurj, hker⟩
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc
    have hmem : (∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (a + t.1)) ∈
        Ideal.span {Polynomial.X ^ (a + d)} := hraw ▸ (hker c).mpr hc
    ext t
    have hc0 := coeff_eq_zero_of_mem_span_X_pow hmem (t := a + t.1) (by omega)
    rw [coeff_fin_sum_X_pow] at hc0
    have hcond : a ≤ a + t.1 ∧ a + t.1 < a + d := by omega
    simpa [hcond] using hc0
  let eqv := (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).trans (blockExtLinearEquiv F L cut J j i)
  exact ⟨Module.Finite.equiv eqv, by rw [← LinearEquiv.finrank_eq eqv, Module.finrank_fin_fun]⟩
/-- Finite-dimensionality over `F` of `blockExtQuot (valLattice F tbl) cut J j i` whenever
`partRedIdeal ≤ J`. -/
theorem module_finite_blockExtQuot_valLattice {m : ℕ} (F : Type*) [Field F] {tbl : ValuedGmaTable
    m} {cut : BlockCutPartition m} (hcut : IsProperBlockCut cut) {J : Ideal (Polynomial F)} (hred :
    partRedIdeal (valLattice F tbl) cut ≤ J) (j i : Fin (m + 2)) : Module.Finite F (blockExtQuot
    (valLattice F tbl) cut J j i) := by
  rcases exists_X_pow_mem_of_partRedIdeal_le hcut hred with ⟨M, _, hXM⟩
  have hge : Ideal.span {Polynomial.X ^ (tbl.expMat i j + M)} ≤
      crossDecompRaw (valLattice F tbl) cut J i j := by
    rw [Ideal.span_singleton_le_iff_mem]
    have hsmul : Polynomial.X ^ M * Polynomial.X ^ tbl.expMat i j ∈
        J • (valLattice F tbl).offMod i j :=
      Submodule.smul_mem_smul hXM (Ideal.mem_span_singleton_self _)
    rw [← pow_add, add_comm] at hsmul
    exact mem_add_submod_left (mem_add_submod_left hsmul)
  rcases surj_from_fin_of_span_le_raw F (valLattice_offMod F tbl i j) hge with ⟨f, hsurj, _⟩
  have : Module.Finite F ((valLattice F tbl).offMod i j ⧸
      crossDecompSubmod (valLattice F tbl) cut J i j) := Module.Finite.of_surjective f hsurj
  exact Module.Finite.equiv (blockExtLinearEquiv F (valLattice F tbl) cut J j i)
private theorem crossDecompRaw_le_span_succ_of_indecomposable {m : ℕ} (F : Type*) [Field F] {tbl :
    ValuedGmaTable m} {cut : BlockCutPartition m} (hcut : IsProperBlockCut cut) {J : Ideal
    (Polynomial F)} (hJ : J ≠ ⊤) (hred : partRedIdeal (valLattice F tbl) cut ≤ J) {i j : Fin (m +
    2)} (hind : IsIndecomposableCrossPair tbl cut i j) : crossDecompRaw (valLattice F tbl) cut J i
    j ≤ Ideal.span {Polynomial.X ^ (tbl.expMat i j + 1)} := by
  rcases exists_X_pow_mem_of_partRedIdeal_le hcut hred with ⟨M, _, hXM⟩
  have hJX := ideal_le_span_X_of_X_pow_mem hJ hXM
  unfold crossDecompRaw
  simp only [Submodule.add_eq_sup, sup_le_iff]
  refine ⟨⟨?_, finset_sum_submod_le fun k hk ↦ ?_⟩, finset_sum_submod_le fun l hl ↦ ?_⟩
  · rw [valLattice_offMod]
    refine (Submodule.smul_mono_left hJX).trans ?_
    rw [smul_eq_mul, Ideal.span_singleton_mul_span_singleton, ← pow_succ']
  · rw [valLattice_offMod, valLattice_offMod, Ideal.span_singleton_mul_span_singleton, ← pow_add,
      Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨Polynomial.X ^ (tbl.expMat i k + tbl.expMat k j - (tbl.expMat i j + 1)),
      by rw [← pow_add, Nat.add_sub_of_le (hind.2.2.1 k hk)]⟩
  · rw [valLattice_offMod, valLattice_offMod, Ideal.span_singleton_mul_span_singleton, ← pow_add,
      Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨Polynomial.X ^ (tbl.expMat i l + tbl.expMat l j - (tbl.expMat i j + 1)),
      by rw [← pow_add, Nat.add_sub_of_le (hind.2.2.2 l hl)]⟩
private theorem coeff_mul_at_min_exp {F : Type*} [CommRing F] {r p : Polynomial F} {w : ℕ} (hp : p
    ∈ Ideal.span {Polynomial.X ^ w}) : (r * p).coeff w = p.coeff w * r.coeff 0 := by
  rw [mul_comm (p.coeff w), Polynomial.coeff_mul, Finset.sum_eq_single (0, w)]
  · intro ab hab hne
    rw [Finset.mem_antidiagonal] at hab
    have hlt : ab.2 < w := by
      by_cases h0 : ab.1 = 0
      · exact False.elim (hne (Prod.ext h0 (by omega)))
      · omega
    rw [coeff_eq_zero_of_mem_span_X_pow hp hlt, mul_zero]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_antidiagonal.mpr (zero_add w)))
/-- Every indecomposable cross-pair yields `1 ≤ Module.finrank F` on `blockExtQuot` and nontrivial
`galoisExtDual` for proper `J ≠ ⊤` containing `partRedIdeal`. -/
theorem finrank_pos_of_isIndecomposableCrossPair {m : ℕ} (F : Type*) [Field F] {tbl :
    ValuedGmaTable m} {cut : BlockCutPartition m} (hcut : IsProperBlockCut cut) {J : Ideal
    (Polynomial F)} (hJ : J ≠ ⊤) (hred : partRedIdeal (valLattice F tbl) cut ≤ J) {i j : Fin (m +
    2)} (hind : IsIndecomposableCrossPair tbl cut i j) : Module.Finite F (blockExtQuot (valLattice
    F tbl) cut J j i) ∧ 1 ≤ Module.finrank F (blockExtQuot (valLattice F tbl) cut J j i) ∧
    Nontrivial (galoisExtDual (valLattice F tbl) cut J j i) := by
  classical
  have hfin := module_finite_blockExtQuot_valLattice F hcut hred j i
  have : Module.Finite F (blockExtQuot (valLattice F tbl) cut J j i) := hfin
  have hsub_le := crossDecompRaw_le_span_succ_of_indecomposable F hcut hJ hred hind
  let w : ℕ := tbl.expMat i j
  let genSub : (valLattice F tbl).offMod i j :=
    ⟨Polynomial.X ^ w, Ideal.mem_span_singleton_self (Polynomial.X ^ w)⟩
  let genQuot := blockExtMk (valLattice F tbl) cut J j i genSub
  have hgen_ne : genQuot ≠ 0 := fun h0 ↦ by
    have hc0 := coeff_eq_zero_of_mem_span_X_pow
      (hsub_le ((blockExtMk_eq_zero_iff (L := valLattice F tbl) (cut := cut) (J := J)
        (j := j) (i := i)).mp h0)) (Nat.lt_succ_self w)
    simp [genSub] at hc0
  have hrank : 1 ≤ Module.finrank F (blockExtQuot (valLattice F tbl) cut J j i) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨genQuot, hgen_ne⟩
  rcases exists_X_pow_mem_of_partRedIdeal_le hcut hred with ⟨M, _, hXM⟩
  have hex : ∃ n : ℕ, (Polynomial.X : Polynomial F) ^ n ∈ J := ⟨M, hXM⟩
  let d : ℕ := Nat.find hex
  have hd_mem : (Polynomial.X : Polynomial F) ^ d ∈ J := Nat.find_spec hex
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    rw [show d = 0 by omega, pow_zero] at hd_mem
    exact hJ ((Ideal.eq_top_iff_one J).mpr hd_mem)
  let e : ℕ := d - 1
  have he_not_mem : (Polynomial.X : Polynomial F) ^ e ∉ J := Nat.find_min hex (by omega)
  have he_succ_mem : (Polynomial.X : Polynomial F) ^ (e + 1) ∈ J :=
    Nat.sub_add_cancel hd_pos ▸ hd_mem
  let socleElem : Polynomial F ⧸ J := Ideal.Quotient.mk J (Polynomial.X ^ e)
  have hsocle_ne : socleElem ≠ 0 := he_not_mem ∘ Ideal.Quotient.eq_zero_iff_mem.mp
  have hsocle_mul : ∀ r : Polynomial F, Ideal.Quotient.mk J r * socleElem =
      Ideal.Quotient.mk J (Polynomial.C (r.coeff 0)) * socleElem := fun r ↦ by
    rcases Polynomial.X_dvd_iff.mpr (by simp : (r - Polynomial.C (r.coeff 0)).coeff 0 = 0) with
      ⟨g, hg⟩
    have hmul : (r - Polynomial.C (r.coeff 0)) * Polynomial.X ^ e = g * Polynomial.X ^ (e + 1) := by
      rw [hg, pow_succ']
      ring
    have hq0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hmul ▸ J.mul_mem_left g he_succ_mem)
    rw [map_mul, map_sub, sub_mul, sub_eq_zero] at hq0
    exact hq0
  let N := crossDecompSubmod (valLattice F tbl) cut J i j
  let rawFun : (valLattice F tbl).offMod i j → (Polynomial F ⧸ J) :=
    fun x ↦ Ideal.Quotient.mk J (Polynomial.C (x.1.coeff w)) * socleElem
  have hraw_well : ∀ x y : (valLattice F tbl).offMod i j,
      N.quotientRel.r x y → rawFun x = rawFun y := fun x y hrel ↦ by
    have hdiff : x.1 - y.1 ∈ crossDecompRaw (valLattice F tbl) cut J i j :=
      (Submodule.Quotient.eq N).mp (Quotient.sound hrel)
    have hc0 := coeff_eq_zero_of_mem_span_X_pow (hsub_le hdiff) (Nat.lt_succ_self w)
    rw [Polynomial.coeff_sub, sub_eq_zero] at hc0
    simp [rawFun, hc0]
  let phi : blockExtQuot (valLattice F tbl) cut J j i →ₗ[Polynomial F ⧸ J] (Polynomial F ⧸ J) :=
    { toFun := fun v ↦ Quotient.liftOn' v rawFun hraw_well
      map_add' := fun u v ↦ by
        induction u using Submodule.Quotient.induction_on N with
        | H x =>
          induction v using Submodule.Quotient.induction_on N with
          | H y =>
            change rawFun (x + y) = rawFun x + rawFun y
            simp only [rawFun, Submodule.coe_add, Polynomial.coeff_add, map_add, add_mul]
      map_smul' := fun q v ↦ by
        induction q using Submodule.Quotient.induction_on J with
        | H r =>
          induction v using Submodule.Quotient.induction_on N with
          | H x =>
            change rawFun (r • x) = Ideal.Quotient.mk J r * rawFun x
            simp only [rawFun, SetLike.val_smul, smul_eq_mul]
            rw [coeff_mul_at_min_exp x.2, Polynomial.C_mul, map_mul, mul_assoc, ← hsocle_mul r,
              ← mul_assoc, mul_comm (Ideal.Quotient.mk J (Polynomial.C (x.1.coeff w))), mul_assoc] }
  have hphi_gen : phi genQuot = socleElem := by
    change rawFun genSub = socleElem
    simp [rawFun, genSub]
  exact ⟨hfin, hrank, ⟨⟨phi, 0, fun h0 ↦ hsocle_ne (hphi_gen ▸ LinearMap.congr_fun h0 genQuot)⟩⟩⟩
/-- Simultaneous forward and backward nonvanishing (`1 ≤ Module.finrank F` of `blockExtQuot`)
across any proper block cut for the monomial-ideal model `valLattice F tbl` over `Polynomial F`,
an analogue of Bellaïche–Chenevier Prop. 1.5.9 and Cor. 1.7.3. -/
theorem bidirectional_ext_nonvanishing {m : ℕ} (F : Type*) [Field F] {tbl : ValuedGmaTable m} (htbl
    : IsValuedGmaTable tbl) {cut : BlockCutPartition m} (hcut : IsProperBlockCut cut) {J : Ideal
    (Polynomial F)} (hJ : J ≠ ⊤) (hred : partRedIdeal (valLattice F tbl) cut ≤ J) : ∃ p :
    crossPairs cut, ∃ q : crossPairs (swapCut cut), Module.Finite F (blockExtQuot (valLattice F
    tbl) cut J p.1.2 p.1.1) ∧ 1 ≤ Module.finrank F (blockExtQuot (valLattice F tbl) cut J p.1.2
    p.1.1) ∧ Module.Finite F (blockExtQuot (valLattice F tbl) (swapCut cut) J q.1.2 q.1.1) ∧ 1 ≤
    Module.finrank F (blockExtQuot (valLattice F tbl) (swapCut cut) J q.1.2 q.1.1) := by
  have hcut_swap := isProperBlockCut_swapCut hcut
  have hred_swap : partRedIdeal (valLattice F tbl) (swapCut cut) ≤ J :=
    (partRedIdeal_swapCut (valLattice F tbl) cut).symm ▸ hred
  rcases exists_indecomposableCrossPair htbl hcut with ⟨p, hp⟩
  rcases exists_indecomposableCrossPair htbl hcut_swap with ⟨q, hq⟩
  have h1 := finrank_pos_of_isIndecomposableCrossPair F hcut hJ hred hp
  have h2 := finrank_pos_of_isIndecomposableCrossPair F hcut_swap hJ hred_swap hq
  exact ⟨p, q, h1.1, h1.2.1, h2.1, h2.2.1⟩
/-- Simultaneous forward and backward nontriviality of `galoisExtDual` across any proper block cut
for the monomial-ideal model `valLattice F tbl` over `Polynomial F`. -/
theorem bidirectional_galoisExtDual_nontrivial {m : ℕ} (F : Type*) [Field F] {tbl : ValuedGmaTable
    m} (htbl : IsValuedGmaTable tbl) {cut : BlockCutPartition m} (hcut : IsProperBlockCut cut) {J :
    Ideal (Polynomial F)} (hJ : J ≠ ⊤) (hred : partRedIdeal (valLattice F tbl) cut ≤ J) : ∃ p :
    crossPairs cut, ∃ q : crossPairs (swapCut cut), Nontrivial (galoisExtDual (valLattice F tbl)
    cut J p.1.2 p.1.1) ∧ Nontrivial (galoisExtDual (valLattice F tbl) (swapCut cut) J q.1.2 q.1.1)
    := by
  have hcut_swap := isProperBlockCut_swapCut hcut
  have hred_swap : partRedIdeal (valLattice F tbl) (swapCut cut) ≤ J :=
    (partRedIdeal_swapCut (valLattice F tbl) cut).symm ▸ hred
  rcases exists_indecomposableCrossPair htbl hcut with ⟨p, hp⟩
  rcases exists_indecomposableCrossPair htbl hcut_swap with ⟨q, hq⟩
  exact ⟨p, q, (finrank_pos_of_isIndecomposableCrossPair F hcut hJ hred hp).2.2,
    (finrank_pos_of_isIndecomposableCrossPair F hcut_swap hJ hred_swap hq).2.2⟩

/-! ### 5. Multi-dimensional rank lower bounds and conjugate-dual symmetry -/
/-- Direct product of all forward cross-partition extension modules over `crossPairs cut`. -/
def totalForwardExt {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] (L :
    PartitGmaLattice m A K) (cut : BlockCutPartition m) (J : Ideal A) : Type _ :=
  ∀ p : crossPairs cut, blockExtQuot L cut J p.1.2 p.1.1
/-- Additive group structure on `totalForwardExt L cut J`. -/
scoped instance instAddCommGroupTotalForwardExt {m : ℕ} {A K : Type*} [CommRing A] [CommRing K]
    [Algebra A K] (L : PartitGmaLattice m A K) (cut : BlockCutPartition m) (J : Ideal A) :
    AddCommGroup (totalForwardExt L cut J) := Pi.addCommGroup
/-- Canonical `(A ⧸ J)`-module structure on `totalForwardExt L cut J`. -/
scoped instance instModuleQuotTotalForwardExt {m : ℕ} {A K : Type*} [CommRing A] [CommRing K]
    [Algebra A K] (L : PartitGmaLattice m A K) (cut : BlockCutPartition m) (J : Ideal A) : Module
    (A ⧸ J) (totalForwardExt L cut J) := Pi.module _ _ _
/-- Coefficient-field `F`-module structure on `totalForwardExt` over `Polynomial F`. -/
noncomputable scoped instance instModuleCoeffFieldTotalForwardExt {m : ℕ} {F : Type*} [Field F] (L
    : PartitGmaLattice m (Polynomial F) (Polynomial F)) (cut : BlockCutPartition m) (J : Ideal
    (Polynomial F)) : Module F (totalForwardExt L cut J) := Pi.module _ _ _
/-- Additive `F`-dimension formula for `totalForwardExt (valLattice F tbl) cut J`. -/
theorem finrank_totalForwardExt_eq_sum {m : ℕ} (F : Type*) [Field F] {tbl : ValuedGmaTable m} {cut
    : BlockCutPartition m} (hcut : IsProperBlockCut cut) {J : Ideal (Polynomial F)} (hred :
    partRedIdeal (valLattice F tbl) cut ≤ J) : Module.Finite F (totalForwardExt (valLattice F tbl)
    cut J) ∧ Module.finrank F (totalForwardExt (valLattice F tbl) cut J) = ∑ p : crossPairs cut,
    Module.finrank F (blockExtQuot (valLattice F tbl) cut J p.1.2 p.1.1) := by
  have : ∀ p : crossPairs cut,
      Module.Finite F (blockExtQuot (valLattice F tbl) cut J p.1.2 p.1.1) :=
    fun p ↦ module_finite_blockExtQuot_valLattice F hcut hred p.1.2 p.1.1
  exact ⟨inferInstanceAs (Module.Finite F
    (∀ p : crossPairs cut, blockExtQuot (valLattice F tbl) cut J p.1.2 p.1.1)),
    Module.finrank_pi_fintype F⟩
/-- `F`-dimension lower bound `S.card ≤ Module.finrank F (totalForwardExt ...)` for a set `S` of
indecomposable cross-pairs in the monomial-ideal model `valLattice F tbl` over `Polynomial F`. -/
theorem card_le_finrank_totalForwardExt {m : ℕ} (F : Type*) [Field F] {tbl : ValuedGmaTable m} {cut
    : BlockCutPartition m} (hcut : IsProperBlockCut cut) {J : Ideal (Polynomial F)} (hJ : J ≠ ⊤)
    (hred : partRedIdeal (valLattice F tbl) cut ≤ J) {S : Finset (Fin (m + 2) × Fin (m + 2))} (hS :
    S ⊆ crossPairs cut) (hind : ∀ p ∈ S, IsIndecomposableCrossPair tbl cut p.1 p.2) : Module.Finite
    F (totalForwardExt (valLattice F tbl) cut J) ∧ S.card ≤ Module.finrank F (totalForwardExt
    (valLattice F tbl) cut J) := by
  have htot := finrank_totalForwardExt_eq_sum F hcut hred
  have hsum_eq : (∑ p ∈ crossPairs cut,
      Module.finrank F (blockExtQuot (valLattice F tbl) cut J p.2 p.1)) =
      ∑ p : crossPairs cut,
        Module.finrank F (blockExtQuot (valLattice F tbl) cut J p.1.2 p.1.1) := by
    rw [← Finset.sum_attach (crossPairs cut)
      (fun p ↦ Module.finrank F (blockExtQuot (valLattice F tbl) cut J p.2 p.1))]
    rfl
  refine ⟨htot.1, ?_⟩
  rw [htot.2, ← hsum_eq]
  exact (by simp : S.card = ∑ _p ∈ S, 1).le.trans
    ((Finset.sum_le_sum fun p hp ↦
      (finrank_pos_of_isIndecomposableCrossPair F hcut hJ hred (hind p hp)).2.1).trans
      (Finset.sum_le_sum_of_subset hS))
/-- `F`-dimension lower bound `S.card ≤ Module.finrank F (totalForwardExt ...)` for `S.card`
parallel minimal-exponent cross-pairs in `valLattice F tbl` over `Polynomial F`. -/
theorem card_le_finrank_of_parallel_min {m : ℕ} (F : Type*) [Field F] {tbl : ValuedGmaTable m}
    (hpos : ∀ a b : Fin (m + 2), a ≠ b → 1 ≤ tbl.expMat a b) {cut : BlockCutPartition m} (hcut :
    IsProperBlockCut cut) {J : Ideal (Polynomial F)} (hJ : J ≠ ⊤) (hred : partRedIdeal (valLattice
    F tbl) cut ≤ J) {S : Finset (Fin (m + 2) × Fin (m + 2))} (hS : S ⊆ crossPairs cut) (hmin : ∀ p
    ∈ S, ∀ q ∈ crossPairs cut, tbl.expMat p.1 p.2 ≤ tbl.expMat q.1 q.2) : Module.Finite F
    (totalForwardExt (valLattice F tbl) cut J) ∧ S.card ≤ Module.finrank F (totalForwardExt
    (valLattice F tbl) cut J) := by
  refine card_le_finrank_totalForwardExt F hcut hJ hred hS fun p hp ↦ ?_
  rcases Finset.mem_product.mp (hS hp) with ⟨hp1, hp2⟩
  refine ⟨hp1, hp2, fun k hk ↦ ?_, fun l hl ↦ ?_⟩
  · rcases Finset.mem_erase.mp hk with ⟨hki, hk1⟩
    have h1 : 1 ≤ tbl.expMat p.1 k := hpos p.1 k hki.symm
    have h2 : tbl.expMat p.1 p.2 ≤ tbl.expMat k p.2 :=
      hmin p hp (k, p.2) (Finset.mem_product.mpr ⟨hk1, hp2⟩)
    omega
  · rcases Finset.mem_erase.mp hl with ⟨hlj, hl2⟩
    have h1 : 1 ≤ tbl.expMat l p.2 := hpos l p.2 hlj
    have h2 : tbl.expMat p.1 p.2 ≤ tbl.expMat p.1 l :=
      hmin p hp (p.1, l) (Finset.mem_product.mpr ⟨hp1, hl2⟩)
    omega
/-- Combinatorial involution symmetry `w(i, j) = w(dualPerm j, dualPerm i)` on a `ValuedGmaTable`
under an involution `dualPerm`, motivated by Bellaïche–Chenevier §1.8 and Chenevier (2011). -/
def IsConjDualSymmetric {m : ℕ} (tbl : ValuedGmaTable m) (dualPerm : Equiv.Perm (Fin (m + 2))) :
    Prop :=
  (∀ i : Fin (m + 2), dualPerm (dualPerm i) = i) ∧
    (∀ i j : Fin (m + 2), tbl.expMat i j = tbl.expMat (dualPerm j) (dualPerm i))
/-- Dual block cut `(dualPerm(𝒫₂), dualPerm(𝒫₁))` associated to a permutation `dualPerm`. -/
def dualBlockCut {m : ℕ} (dualPerm : Equiv.Perm (Fin (m + 2))) (cut : BlockCutPartition m) :
    BlockCutPartition m :=
  ⟨cut.partTwo.map dualPerm.toEmbedding, cut.partOne.map dualPerm.toEmbedding⟩
/-- `dualBlockCut dualPerm` preserves `IsProperBlockCut`. -/
theorem isProperBlockCut_dualBlockCut {m : ℕ} (dualPerm : Equiv.Perm (Fin (m + 2))) {cut :
    BlockCutPartition m} (hcut : IsProperBlockCut cut) : IsProperBlockCut (dualBlockCut dualPerm
    cut) := by
  rcases hcut with ⟨h1, h2, hdisj, hunion⟩
  refine ⟨h2.map, h1.map, Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_, Finset.ext fun x ↦ ?_⟩
  · rw [dualBlockCut, Finset.mem_map_equiv] at hx1 hx2
    exact Finset.disjoint_left.mp hdisj hx2 hx1
  · simp only [dualBlockCut, Finset.mem_union, Finset.mem_map_equiv, Finset.mem_univ, iff_true]
    exact (Finset.mem_union.mp (hunion ▸ Finset.mem_univ (dualPerm.symm x))).symm
/-- Conjugate-dual invariance of `partRedIdeal` under `IsConjDualSymmetric`. -/
theorem partRedIdeal_dualBlockCut {m : ℕ} (F : Type*) [CommRing F] {tbl : ValuedGmaTable m}
    {dualPerm : Equiv.Perm (Fin (m + 2))} (hsym : IsConjDualSymmetric tbl dualPerm) (cut :
    BlockCutPartition m) : partRedIdeal (valLattice F tbl) (dualBlockCut dualPerm cut) =
    partRedIdeal (valLattice F tbl) cut := by
  unfold partRedIdeal dualBlockCut
  simp only [Finset.sum_map, Equiv.coe_toEmbedding]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pairTraceIdeal_valLattice, pairTraceIdeal_valLattice, ← hsym.2 i j, ← hsym.2 j i, add_comm]
private theorem isIndecomposableCrossPair_dual_forward {m : ℕ} {tbl : ValuedGmaTable m} {dualPerm :
    Equiv.Perm (Fin (m + 2))} (hsym : IsConjDualSymmetric tbl dualPerm) {cut : BlockCutPartition m}
    {i j : Fin (m + 2)} (h : IsIndecomposableCrossPair tbl cut i j) : IsIndecomposableCrossPair tbl
    (dualBlockCut dualPerm cut) (dualPerm j) (dualPerm i) := by
  have hsa : ∀ x : Fin (m + 2), dualPerm.symm x = dualPerm x := fun x ↦
    dualPerm.injective (by rw [Equiv.apply_symm_apply, hsym.1 x])
  rcases h with ⟨hi1, hj2, hk_orig, hl_orig⟩
  refine ⟨by simpa [dualBlockCut, hsa, hsym.1] using hj2,
    by simpa [dualBlockCut, hsa, hsym.1] using hi1, fun k' hk' ↦ ?_, fun l' hl' ↦ ?_⟩
  · rcases Finset.mem_erase.mp hk' with ⟨hk'j, hk'1⟩
    rw [dualBlockCut, Finset.mem_map_equiv, hsa] at hk'1
    have hlt := hl_orig (dualPerm k')
      (Finset.mem_erase.mpr ⟨fun heq ↦ hk'j (by rw [← heq, hsym.1 k']), hk'1⟩)
    have he1 := (hsym.2 i j).symm
    have he2 : tbl.expMat (dualPerm j) k' = tbl.expMat (dualPerm k') j := by
      simpa [hsym.1 k', hsym.1 j] using hsym.2 (dualPerm j) k'
    have he3 : tbl.expMat k' (dualPerm i) = tbl.expMat i (dualPerm k') := by
      simpa [hsym.1 i, hsym.1 k'] using hsym.2 k' (dualPerm i)
    omega
  · rcases Finset.mem_erase.mp hl' with ⟨hl'i, hl'2⟩
    rw [dualBlockCut, Finset.mem_map_equiv, hsa] at hl'2
    have hlt := hk_orig (dualPerm l')
      (Finset.mem_erase.mpr ⟨fun heq ↦ hl'i (by rw [← heq, hsym.1 l']), hl'2⟩)
    have he1 := (hsym.2 i j).symm
    have he2 : tbl.expMat (dualPerm j) l' = tbl.expMat (dualPerm l') j := by
      simpa [hsym.1 l', hsym.1 j] using hsym.2 (dualPerm j) l'
    have he3 : tbl.expMat l' (dualPerm i) = tbl.expMat i (dualPerm l') := by
      simpa [hsym.1 i, hsym.1 l'] using hsym.2 l' (dualPerm i)
    omega
/-- Under `IsConjDualSymmetric`, `(i, j)` is indecomposable for `cut` iff `(dualPerm j, dualPerm
i)` is indecomposable for `dualBlockCut dualPerm cut`. -/
theorem isIndecomposableCrossPair_dualBlockCut_iff {m : ℕ} {tbl : ValuedGmaTable m} {dualPerm :
    Equiv.Perm (Fin (m + 2))} (hsym : IsConjDualSymmetric tbl dualPerm) {cut : BlockCutPartition m}
    {i j : Fin (m + 2)} : IsIndecomposableCrossPair tbl (dualBlockCut dualPerm cut) (dualPerm j)
    (dualPerm i) ↔ IsIndecomposableCrossPair tbl cut i j := by
  have hsa : ∀ y : Fin (m + 2), dualPerm.symm y = dualPerm y := fun y ↦
    dualPerm.injective (by rw [Equiv.apply_symm_apply, hsym.1 y])
  have hd_inv : dualBlockCut dualPerm (dualBlockCut dualPerm cut) = cut :=
    BlockCutPartition.ext (Finset.ext fun x ↦ by simp [dualBlockCut, hsa])
      (Finset.ext fun x ↦ by simp [dualBlockCut, hsa])
  refine ⟨fun h ↦ ?_, isIndecomposableCrossPair_dual_forward hsym⟩
  have h' := isIndecomposableCrossPair_dual_forward hsym h
  rwa [hd_inv, hsym.1 i, hsym.1 j] at h'

/-! ### 6. Closed ground realizations on `Fin 3` and `Fin 4` and hypothesis sharpness -/
private theorem fin3_all {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i :=
  fun i ↦ by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
private theorem fin4_all {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin
    4, P i := fun i ↦ by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
/-- Canonical `3`-block cut `{0} ⊔ {1, 2}` on `Fin 3`. -/
def cutThreeBlockZero : BlockCutPartition 1 := ⟨{0}, {1, 2}⟩
/-- Canonical balanced `4`-block cut `{0, 1} ⊔ {2, 3}` on `Fin 4`. -/
def cutFourBlockBalanced : BlockCutPartition 2 := ⟨{0, 1}, {2, 3}⟩
/-- `cutThreeBlockZero` (`{0} ⊔ {1, 2}`) is a proper block cut on `Fin 3`. -/
theorem isProperBlockCut_cutThreeBlockZero : IsProperBlockCut cutThreeBlockZero :=
  ⟨⟨0, by simp [cutThreeBlockZero]⟩, ⟨1, by simp [cutThreeBlockZero]⟩,
    Finset.disjoint_left.mpr (fin3_all (by simp [cutThreeBlockZero])
      (by simp [cutThreeBlockZero]) (by simp [cutThreeBlockZero])),
    Finset.ext (fin3_all (by simp [cutThreeBlockZero]) (by simp [cutThreeBlockZero])
      (by simp [cutThreeBlockZero]))⟩
/-- `cutFourBlockBalanced` (`{0, 1} ⊔ {2, 3}`) is a proper block cut on `Fin 4`. -/
theorem isProperBlockCut_cutFourBlockBalanced : IsProperBlockCut cutFourBlockBalanced :=
  ⟨⟨0, by simp [cutFourBlockBalanced]⟩, ⟨2, by simp [cutFourBlockBalanced]⟩,
    Finset.disjoint_left.mpr (fin4_all (by simp [cutFourBlockBalanced])
      (by simp [cutFourBlockBalanced]) (by simp [cutFourBlockBalanced])
      (by simp [cutFourBlockBalanced])),
    Finset.ext (fin4_all (by simp [cutFourBlockBalanced]) (by simp [cutFourBlockBalanced])
      (by simp [cutFourBlockBalanced]) (by simp [cutFourBlockBalanced]))⟩
/-- Part and cross-pair cardinalities for `cutThreeBlockZero`. -/
theorem cutThreeBlockZero_cards : cutThreeBlockZero.partOne.card = 1 ∧
    cutThreeBlockZero.partTwo.card = 2 ∧ (crossPairs cutThreeBlockZero).card = 2 := by
  have h1 : cutThreeBlockZero.partOne.card = 1 := rfl
  have h2 : cutThreeBlockZero.partTwo.card = 2 := Finset.card_pair (by norm_num : (1 : Fin 3) ≠ 2)
  exact ⟨h1, h2, by rw [crossPairs, Finset.card_product, h1, h2]⟩
/-- Three-block specialization (`Fin 3`, cut `{0} ⊔ {1, 2}`): simultaneous extension nonvanishing
leaving and entering `{0}`. -/
theorem three_block_cut_zero_bidirectional_ext (F : Type*) [Field F] {tbl : ValuedGmaTable 1} (htbl
    : IsValuedGmaTable tbl) {J : Ideal (Polynomial F)} (hJ : J ≠ ⊤) (hred : partRedIdeal
    (valLattice F tbl) cutThreeBlockZero ≤ J) : ∃ j ∈ ({1, 2} : Finset (Fin 3)), ∃ u ∈ ({1, 2} :
    Finset (Fin 3)), Module.Finite F (blockExtQuot (valLattice F tbl) cutThreeBlockZero J j 0) ∧ 1
    ≤ Module.finrank F (blockExtQuot (valLattice F tbl) cutThreeBlockZero J j 0) ∧ Module.Finite F
    (blockExtQuot (valLattice F tbl) (swapCut cutThreeBlockZero) J 0 u) ∧ 1 ≤ Module.finrank F
    (blockExtQuot (valLattice F tbl) (swapCut cutThreeBlockZero) J 0 u) := by
  rcases bidirectional_ext_nonvanishing F htbl isProperBlockCut_cutThreeBlockZero hJ hred with
    ⟨p, q, hf1, hr1, hf2, hr2⟩
  rcases Finset.mem_product.mp p.2 with ⟨hp1, hp2⟩
  rcases Finset.mem_product.mp q.2 with ⟨hq1, hq2⟩
  rw [Finset.mem_singleton.mp hp1] at hf1 hr1
  rw [Finset.mem_singleton.mp hq2] at hf2 hr2
  exact ⟨p.1.2, hp2, q.1.1, hq1, hf1, hr1, hf2, hr2⟩
/-- Ground Realization 1: symmetric `3`-block valuation table on `Fin 3`. -/
def hermThreeBlockTable : ValuedGmaTable 1 := ⟨![![0, 1, 2], ![1, 0, 1], ![2, 1, 0]]⟩
private theorem hermThreeBlockTable_eq_natAbs : ∀ i j : Fin 3, hermThreeBlockTable.expMat i j =
    Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) :=
  fin3_all (fin3_all rfl rfl rfl) (fin3_all rfl rfl rfl) (fin3_all rfl rfl rfl)
/-- Ground Realization 1 GMA lattice over `Polynomial ℚ` attached to `hermThreeBlockTable`. -/
noncomputable def hermThreeBlockLattice : PartitGmaLattice 1 (Polynomial ℚ) (Polynomial ℚ) :=
  valLattice ℚ hermThreeBlockTable
private theorem hermThreeBlockLattice_offMod_eq (i j : Fin 3) : hermThreeBlockLattice.offMod i j =
    Ideal.span {Polynomial.X ^ hermThreeBlockTable.expMat i j} := rfl
private theorem hermThreeBlockLattice_offMod_zero_one : hermThreeBlockLattice.offMod 0 1 =
    Ideal.span {Polynomial.X} := by
  simp [hermThreeBlockLattice_offMod_eq, hermThreeBlockTable]
/-- Off-diagonal valuation entries of `hermThreeBlockTable`. -/
theorem hermThreeBlockTable_expMat_entries : hermThreeBlockTable.expMat 0 1 = 1 ∧
    hermThreeBlockTable.expMat 0 2 = 2 ∧ hermThreeBlockTable.expMat 1 2 = 1 := ⟨rfl, rfl, rfl⟩
/-- `hermThreeBlockTable` satisfies all `IsValuedGmaTable` axioms. -/
theorem isValuedGmaTable_hermThreeBlockTable : IsValuedGmaTable hermThreeBlockTable := by
  refine ⟨fun i ↦ ?_, fun i l j ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [hermThreeBlockTable_eq_natAbs]
    omega
  · rw [hermThreeBlockTable_eq_natAbs i j, hermThreeBlockTable_eq_natAbs i l,
      hermThreeBlockTable_eq_natAbs l j]
    omega
  · rw [hermThreeBlockTable_eq_natAbs i j, hermThreeBlockTable_eq_natAbs j i]
    have hne : i.1 ≠ j.1 := hij ∘ Fin.ext
    omega
/-- `hermThreeBlockTable` is conjugate-dual symmetric under `Equiv.refl (Fin 3)`. -/
theorem isConjDualSymmetric_hermThreeBlockTable : IsConjDualSymmetric hermThreeBlockTable
    (Equiv.refl (Fin 3)) := by
  refine ⟨fun _ ↦ rfl, fun i j ↦ ?_⟩
  change hermThreeBlockTable.expMat i j = hermThreeBlockTable.expMat j i
  rw [hermThreeBlockTable_eq_natAbs i j, hermThreeBlockTable_eq_natAbs j i]
  omega
/-- `hermThreeBlockLattice` satisfies `IsGmaSubmoduleFamily` over `Polynomial ℚ`. -/
theorem isGmaSubmoduleFamily_hermThreeBlockLattice : IsGmaSubmoduleFamily hermThreeBlockLattice :=
  isGmaSubmoduleFamily_valLattice ℚ isValuedGmaTable_hermThreeBlockTable
/-- `(0, 1)` is an indecomposable cross-pair of `hermThreeBlockTable` for `{0} ⊔ {1, 2}`. -/
theorem isIndecomposable_hermThreeBlock_zero_one : IsIndecomposableCrossPair hermThreeBlockTable
    cutThreeBlockZero 0 1 :=
  ⟨by simp [cutThreeBlockZero], by simp [cutThreeBlockZero],
    fun _ hk ↦ False.elim ((Finset.mem_erase.mp hk).1
      (Finset.mem_singleton.mp (Finset.mem_erase.mp hk).2)),
    fin3_all (by simp [cutThreeBlockZero]) (by simp [cutThreeBlockZero])
      (by simp [cutThreeBlockZero, hermThreeBlockTable])⟩
private theorem pairTraceIdeal_hermThreeBlock_le_X_sq {i j : Fin 3} (hne : i ≠ j) : pairTraceIdeal
    hermThreeBlockLattice i j ≤ Ideal.span {Polynomial.X ^ 2} := by
  have hval_ne : i.1 ≠ j.1 := hne ∘ Fin.ext
  have hsum_ge : 2 ≤ hermThreeBlockTable.expMat i j + hermThreeBlockTable.expMat j i := by
    rw [hermThreeBlockTable_eq_natAbs i j, hermThreeBlockTable_eq_natAbs j i]
    omega
  change pairTraceIdeal (valLattice ℚ hermThreeBlockTable) i j ≤ Ideal.span {Polynomial.X ^ 2}
  rw [pairTraceIdeal_valLattice, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  exact ⟨Polynomial.X ^ (hermThreeBlockTable.expMat i j + hermThreeBlockTable.expMat j i - 2),
    by rw [← pow_add, Nat.add_sub_of_le hsum_ge]⟩
/-- Exact computation `I_{{0}, {1, 2}} = (X ^ 2)` in `Polynomial ℚ` for `hermThreeBlockLattice`. -/
theorem partRedIdeal_hermThreeBlockLattice : partRedIdeal hermThreeBlockLattice cutThreeBlockZero =
    Ideal.span {Polynomial.X ^ 2} := by
  refine le_antisymm (partRedIdeal_le_iff.mpr fun _ hi _ hj ↦ pairTraceIdeal_hermThreeBlock_le_X_sq
    (ne_of_mem_cuts isProperBlockCut_cutThreeBlockZero hi hj)) ?_
  have h01 : pairTraceIdeal hermThreeBlockLattice 0 1 = Ideal.span {Polynomial.X ^ 2} := by
    change pairTraceIdeal (valLattice ℚ hermThreeBlockTable) 0 1 = _
    rw [pairTraceIdeal_valLattice]
    rfl
  exact h01 ▸ pairTraceIdeal_le_partRedIdeal (by simp [cutThreeBlockZero])
    (by simp [cutThreeBlockZero])
/-- Total reducibility ideal of `hermThreeBlockLattice` equals `(X ^ 2)` in `Polynomial ℚ`. -/
theorem totalRedIdeal_hermThreeBlockLattice : totalRedIdeal hermThreeBlockLattice = Ideal.span
    {Polynomial.X ^ 2} :=
  le_antisymm
    (finset_sum_submod_le fun _ _ ↦ finset_sum_submod_le fun _ hj ↦
      pairTraceIdeal_hermThreeBlock_le_X_sq (Finset.mem_erase.mp hj).1.symm)
    (partRedIdeal_hermThreeBlockLattice ▸
      partRedIdeal_le_totalRedIdeal isProperBlockCut_cutThreeBlockZero)
private theorem crossDecompRaw_swapCut_of_offMod_symm {m : ℕ} {A K : Type*} [CommRing A] [CommRing
    K] [Algebra A K] {L : PartitGmaLattice m A K} (hsym : ∀ a b : Fin (m + 2), L.offMod a b =
    L.offMod b a) (cut : BlockCutPartition m) (J : Ideal A) (i j : Fin (m + 2)) : crossDecompRaw L
    (swapCut cut) J j i = crossDecompRaw L cut J i j := by
  unfold crossDecompRaw
  simp only [swapCut_partOne, swapCut_partTwo, hsym j i]
  have h1 : (∑ k ∈ cut.partTwo.erase j, L.offMod j k * L.offMod k i) =
      ∑ k ∈ cut.partTwo.erase j, L.offMod i k * L.offMod k j :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hsym j k, hsym k i, mul_comm]
  have h2 : (∑ l ∈ cut.partOne.erase i, L.offMod j l * L.offMod l i) =
      ∑ l ∈ cut.partOne.erase i, L.offMod i l * L.offMod l j :=
    Finset.sum_congr rfl fun l _ ↦ by rw [hsym j l, hsym l i, mul_comm]
  rw [h1, h2, add_assoc, add_comm (∑ k ∈ cut.partTwo.erase j, _), ← add_assoc]
private theorem crossDecompRaw_hermThreeBlock_pow_fwd {d : ℕ} (hd2 : d ≤ 2) : crossDecompRaw
    hermThreeBlockLattice cutThreeBlockZero (Ideal.span {Polynomial.X ^ d}) 0 1 = Ideal.span
    {Polynomial.X ^ (1 + d)} := by
  apply le_antisymm
  · unfold crossDecompRaw
    simp only [Submodule.add_eq_sup, sup_le_iff]
    refine ⟨⟨?_, finset_sum_submod_le fun k hk ↦ ?_⟩, finset_sum_submod_le ?_⟩
    · rw [hermThreeBlockLattice_offMod_zero_one, smul_eq_mul,
        Ideal.span_singleton_mul_span_singleton, ← pow_succ, add_comm]
    · exact False.elim ((Finset.mem_erase.mp hk).1
        (Finset.mem_singleton.mp (Finset.mem_erase.mp hk).2))
    · refine fin3_all (by simp [cutThreeBlockZero]) (by simp [cutThreeBlockZero]) fun _ ↦ ?_
      rw [hermThreeBlockLattice_offMod_eq 0 2, hermThreeBlockLattice_offMod_eq 2 1,
        Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem,
        Ideal.mem_span_singleton]
      exact ⟨Polynomial.X ^ (2 - d), by
        change (Polynomial.X : Polynomial ℚ) ^ 2 * Polynomial.X ^ 1 =
          Polynomial.X ^ (1 + d) * Polynomial.X ^ (2 - d)
        rw [← pow_add, ← pow_add, show 1 + d + (2 - d) = 2 + 1 by omega]⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have hx : (Polynomial.X : Polynomial ℚ) ∈ hermThreeBlockLattice.offMod 0 1 := by
      rw [hermThreeBlockLattice_offMod_zero_one]
      exact Ideal.mem_span_singleton_self Polynomial.X
    have hsm : Polynomial.X ^ d * Polynomial.X ∈
        (Ideal.span {Polynomial.X ^ d} : Ideal (Polynomial ℚ)) •
          hermThreeBlockLattice.offMod 0 1 :=
      Submodule.mul_mem_mul (Ideal.mem_span_singleton_self (Polynomial.X ^ d)) hx
    rw [← pow_succ, add_comm d 1] at hsm
    exact mem_add_submod_left (mem_add_submod_left hsm)
private theorem crossDecompRaw_hermThreeBlock_pow_back {d : ℕ} (hd2 : d ≤ 2) : crossDecompRaw
    hermThreeBlockLattice (swapCut cutThreeBlockZero) (Ideal.span {Polynomial.X ^ d}) 1 0 =
    Ideal.span {Polynomial.X ^ (1 + d)} := by
  rw [crossDecompRaw_swapCut_of_offMod_symm (fun a b ↦ by
    rw [hermThreeBlockLattice_offMod_eq, hermThreeBlockLattice_offMod_eq,
      isConjDualSymmetric_hermThreeBlockTable.2 a b]
    rfl)]
  exact crossDecompRaw_hermThreeBlock_pow_fwd hd2
/-- Exact computation of `crossDecompRaw` at `(0, 1)` modulo `J = (X)` on `hermThreeBlockLattice`.
-/
theorem crossDecompRaw_hermThreeBlock_mod_X : crossDecompRaw hermThreeBlockLattice
    cutThreeBlockZero (Ideal.span {Polynomial.X}) 0 1 = Ideal.span {Polynomial.X ^ 2} := by
  simpa using crossDecompRaw_hermThreeBlock_pow_fwd (d := 1) (by norm_num)
/-- At `J = ⊤`, `crossDecompSubmod hermThreeBlockLattice cutThreeBlockZero ⊤ 0 1` equals `⊤`. -/
theorem crossDecompSubmod_hermThreeBlock_top : crossDecompSubmod hermThreeBlockLattice
    cutThreeBlockZero ⊤ 0 1 = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ mem_add_submod_left (mem_add_submod_left (by simp [x.2]))
/-- The image of `X` under `blockExtMk` spans `blockExtQuot` over `ℚ` modulo `J = (X)`. -/
theorem span_blockExtMk_hermThreeBlock_mod_X :
    Submodule.span ℚ {(blockExtMk hermThreeBlockLattice cutThreeBlockZero
      (Ideal.span {Polynomial.X}) 1 0 ⟨Polynomial.X, by
        rw [hermThreeBlockLattice_offMod_zero_one]
        exact Ideal.mem_span_singleton_self Polynomial.X⟩)} = ⊤ := by
  let J₀ : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X}
  let gen : hermThreeBlockLattice.offMod 0 1 := ⟨Polynomial.X, by
    rw [hermThreeBlockLattice_offMod_zero_one]
    exact Ideal.mem_span_singleton_self Polynomial.X⟩
  refine eq_top_iff.mpr fun w _ ↦ ?_
  induction w using Submodule.Quotient.induction_on
      (crossDecompSubmod hermThreeBlockLattice cutThreeBlockZero J₀ 0 1) with
  | H x =>
    have hx_span : x.1 ∈ Ideal.span {Polynomial.X ^ 1} := by
      rw [pow_one, ← hermThreeBlockLattice_offMod_zero_one]
      exact x.2
    have hdiff : x - (x.1.coeff 1) • gen ∈
        crossDecompSubmod hermThreeBlockLattice cutThreeBlockZero J₀ 0 1 := by
      change (x - (x.1.coeff 1) • gen).1 ∈
        crossDecompRaw hermThreeBlockLattice cutThreeBlockZero J₀ 0 1
      rw [crossDecompRaw_hermThreeBlock_mod_X, Submodule.coe_sub]
      simpa [gen, Algebra.smul_def, Polynomial.algebraMap_eq] using
        poly_sub_coeff_sum_mem_span_X_pow (d := 1) hx_span
    have heq : blockExtMk hermThreeBlockLattice cutThreeBlockZero J₀ 1 0 x =
        (x.1.coeff 1) • blockExtMk hermThreeBlockLattice cutThreeBlockZero J₀ 1 0 gen :=
      sub_eq_zero.mp ((Submodule.Quotient.mk_eq_zero _).mpr hdiff)
    change blockExtMk hermThreeBlockLattice cutThreeBlockZero J₀ 1 0 x ∈ _
    rw [heq]
    exact Submodule.smul_mem _ (x.1.coeff 1) (Submodule.subset_span rfl)
/-- Exact `ℚ`-dimensions modulo `J = (X)` on `hermThreeBlockLattice` (`finrank ℚ = 1`). -/
theorem finrank_hermThreeBlockLattice_mod_X : Module.Finite ℚ (blockExtQuot hermThreeBlockLattice
    cutThreeBlockZero (Ideal.span {Polynomial.X}) 1 0) ∧ Module.finrank ℚ (blockExtQuot
    hermThreeBlockLattice cutThreeBlockZero (Ideal.span {Polynomial.X}) 1 0) = 1 ∧ Module.Finite ℚ
    (blockExtQuot hermThreeBlockLattice (swapCut cutThreeBlockZero) (Ideal.span {Polynomial.X}) 0
    1) ∧ Module.finrank ℚ (blockExtQuot hermThreeBlockLattice (swapCut cutThreeBlockZero)
    (Ideal.span {Polynomial.X}) 0 1) = 1 := by
  have h1 := finrank_blockExtQuot_of_span_eq ℚ 1 1 (L := hermThreeBlockLattice) (j := 1) (i := 0)
    rfl crossDecompRaw_hermThreeBlock_mod_X
  have h2 := finrank_blockExtQuot_of_span_eq ℚ 1 1 (L := hermThreeBlockLattice) (j := 0) (i := 1)
    rfl (by simpa using crossDecompRaw_hermThreeBlock_pow_back (d := 1) (by norm_num))
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩
/-- Exact `ℚ`-dimensions modulo `J = (X ^ 2)` on `hermThreeBlockLattice` (`finrank ℚ = 2`). -/
theorem finrank_hermThreeBlockLattice_mod_X_sq : Module.Finite ℚ (blockExtQuot
    hermThreeBlockLattice cutThreeBlockZero (Ideal.span {Polynomial.X ^ 2}) 1 0) ∧ Module.finrank ℚ
    (blockExtQuot hermThreeBlockLattice cutThreeBlockZero (Ideal.span {Polynomial.X ^ 2}) 1 0) = 2
    ∧ Module.Finite ℚ (blockExtQuot hermThreeBlockLattice (swapCut cutThreeBlockZero) (Ideal.span
    {Polynomial.X ^ 2}) 0 1) ∧ Module.finrank ℚ (blockExtQuot hermThreeBlockLattice (swapCut
    cutThreeBlockZero) (Ideal.span {Polynomial.X ^ 2}) 0 1) = 2 := by
  have h1 := finrank_blockExtQuot_of_span_eq ℚ 1 2 (L := hermThreeBlockLattice) (j := 1) (i := 0)
    rfl (crossDecompRaw_hermThreeBlock_pow_fwd (le_refl 2))
  have h2 := finrank_blockExtQuot_of_span_eq ℚ 1 2 (L := hermThreeBlockLattice) (j := 0) (i := 1)
    rfl (crossDecompRaw_hermThreeBlock_pow_back (le_refl 2))
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩
/-- Nontriviality of `galoisExtDual` on `hermThreeBlockLattice` modulo `J = (X)`. -/
theorem nontrivial_galoisExtDual_hermThree_mod_X : Nontrivial (galoisExtDual hermThreeBlockLattice
    cutThreeBlockZero (Ideal.span {Polynomial.X}) 1 0) :=
  (finrank_pos_of_isIndecomposableCrossPair ℚ isProperBlockCut_cutThreeBlockZero
    (span_X_lt_top ℚ).ne (by
      change partRedIdeal hermThreeBlockLattice cutThreeBlockZero ≤ Ideal.span {Polynomial.X}
      rw [partRedIdeal_hermThreeBlockLattice, Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_span_singleton.mpr ⟨Polynomial.X, by ring⟩)
    isIndecomposable_hermThreeBlock_zero_one).2.2
/-- Ground Realization 2: `4`-block square-graph valuation table on `Fin 4`. -/
def balancedFourBlockTable : ValuedGmaTable 2 :=
  ⟨![![0, 1, 1, 2], ![1, 0, 2, 1], ![1, 2, 0, 1], ![2, 1, 1, 0]]⟩
private theorem balancedFourBlockTable_eq_hamming : ∀ i j : Fin 4, balancedFourBlockTable.expMat i
    j = Int.natAbs (((i.1 / 2 : ℕ) : ℤ) - ((j.1 / 2 : ℕ) : ℤ)) + Int.natAbs (((i.1 % 2 : ℕ) : ℤ) -
    ((j.1 % 2 : ℕ) : ℤ)) := fin4_all (fin4_all rfl rfl rfl rfl) (fin4_all rfl rfl rfl rfl)
  (fin4_all rfl rfl rfl rfl) (fin4_all rfl rfl rfl rfl)
/-- Ground Realization 2 GMA lattice over `Polynomial ℚ` attached to `balancedFourBlockTable`. -/
noncomputable def balancedFourBlockLattice : PartitGmaLattice 2 (Polynomial ℚ) (Polynomial ℚ) :=
  valLattice ℚ balancedFourBlockTable
private theorem balancedFourBlockTable_pos_of_ne {a b : Fin 4} (hab : a ≠ b) : 1 ≤
    balancedFourBlockTable.expMat a b := by
  rw [balancedFourBlockTable_eq_hamming a b]
  have hval_ne : a.1 ≠ b.1 := hab ∘ Fin.ext
  omega
/-- `balancedFourBlockTable` satisfies all `IsValuedGmaTable` axioms. -/
theorem isValuedGmaTable_balancedFourBlockTable : IsValuedGmaTable balancedFourBlockTable := by
  refine ⟨fun i ↦ ?_, fun i l j ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [balancedFourBlockTable_eq_hamming i i]
    omega
  · rw [balancedFourBlockTable_eq_hamming i j, balancedFourBlockTable_eq_hamming i l,
      balancedFourBlockTable_eq_hamming l j]
    omega
  · have hp := balancedFourBlockTable_pos_of_ne hij
    omega
/-- `balancedFourBlockLattice` satisfies `IsGmaSubmoduleFamily` over `Polynomial ℚ`. -/
theorem isGmaSubmoduleFamily_balancedFourBlock : IsGmaSubmoduleFamily balancedFourBlockLattice :=
  isGmaSubmoduleFamily_valLattice ℚ isValuedGmaTable_balancedFourBlockTable
/-- Partial reducibility ideal `I_{{0, 1}, {2, 3}} = (X ^ 2)` for `balancedFourBlockLattice`. -/
theorem partRedIdeal_balancedFourBlockLattice : partRedIdeal balancedFourBlockLattice
    cutFourBlockBalanced = Ideal.span {Polynomial.X ^ 2} := by
  refine le_antisymm (partRedIdeal_le_iff.mpr fun i hi j hj ↦ ?_) ?_
  · have hne := ne_of_mem_cuts isProperBlockCut_cutFourBlockBalanced hi hj
    have h1 := balancedFourBlockTable_pos_of_ne hne
    have h2 := balancedFourBlockTable_pos_of_ne hne.symm
    have hsum_ge : 2 ≤ balancedFourBlockTable.expMat i j + balancedFourBlockTable.expMat j i :=
      by omega
    change pairTraceIdeal (valLattice ℚ balancedFourBlockTable) i j ≤ Ideal.span {Polynomial.X ^ 2}
    rw [pairTraceIdeal_valLattice, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨Polynomial.X ^ (balancedFourBlockTable.expMat i j +
      balancedFourBlockTable.expMat j i - 2), by rw [← pow_add, Nat.add_sub_of_le hsum_ge]⟩
  · have h02 : pairTraceIdeal balancedFourBlockLattice 0 2 = Ideal.span {Polynomial.X ^ 2} := by
      change pairTraceIdeal (valLattice ℚ balancedFourBlockTable) 0 2 = _
      rw [pairTraceIdeal_valLattice]
      rfl
    exact h02 ▸ pairTraceIdeal_le_partRedIdeal (by simp [cutFourBlockBalanced])
      (by simp [cutFourBlockBalanced])
private theorem two_le_finrank_balanced_aux {cut : BlockCutPartition 2} (hcut : IsProperBlockCut
    cut) (hred : partRedIdeal balancedFourBlockLattice cut ≤ Ideal.span {Polynomial.X}) {p₁ p₂ :
    Fin 4 × Fin 4} (hne : p₁.1 ≠ p₂.1) (hm₁ : p₁ ∈ crossPairs cut) (hm₂ : p₂ ∈ crossPairs cut) (he₁
    : balancedFourBlockTable.expMat p₁.1 p₁.2 = 1) (he₂ : balancedFourBlockTable.expMat p₂.1 p₂.2 =
    1) : Module.Finite ℚ (totalForwardExt balancedFourBlockLattice cut (Ideal.span {Polynomial.X}))
    ∧ 2 ≤ Module.finrank ℚ (totalForwardExt balancedFourBlockLattice cut (Ideal.span
    {Polynomial.X})) := by
  let S : Finset (Fin 4 × Fin 4) := {p₁, p₂}
  have hS_sub : S ⊆ crossPairs cut := fun p hp ↦
    (Finset.mem_insert.mp hp).elim (· ▸ hm₁) fun h ↦ (Finset.mem_singleton.mp h) ▸ hm₂
  have hS_min : ∀ p ∈ S, ∀ q ∈ crossPairs cut,
      balancedFourBlockTable.expMat p.1 p.2 ≤ balancedFourBlockTable.expMat q.1 q.2 :=
    fun p hp q hq ↦ by
      rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
      have hq_ge := balancedFourBlockTable_pos_of_ne (ne_of_mem_cuts hcut hq1 hq2)
      exact (Finset.mem_insert.mp hp).elim (fun h ↦ h ▸ he₁ ▸ hq_ge)
        fun h ↦ (Finset.mem_singleton.mp h) ▸ he₂ ▸ hq_ge
  have hcard : S.card = 2 := Finset.card_pair (hne ∘ congrArg Prod.fst)
  have hr := card_le_finrank_of_parallel_min ℚ (fun _ _ hab ↦ balancedFourBlockTable_pos_of_ne hab)
    hcut (span_X_lt_top ℚ).ne hred hS_sub hS_min
  exact ⟨hr.1, hcard.symm.le.trans hr.2⟩
/-- Multi-dimensional `Ext¹` rank `≥ 2` in both directions across `{0, 1} ⊔ {2, 3}` modulo `(X)`. -/
theorem two_le_finrank_balancedFourBlockLattice : Module.Finite ℚ (totalForwardExt
    balancedFourBlockLattice cutFourBlockBalanced (Ideal.span {Polynomial.X})) ∧ 2 ≤ Module.finrank
    ℚ (totalForwardExt balancedFourBlockLattice cutFourBlockBalanced (Ideal.span {Polynomial.X})) ∧
    Module.Finite ℚ (totalForwardExt balancedFourBlockLattice (swapCut cutFourBlockBalanced)
    (Ideal.span {Polynomial.X})) ∧ 2 ≤ Module.finrank ℚ (totalForwardExt balancedFourBlockLattice
    (swapCut cutFourBlockBalanced) (Ideal.span {Polynomial.X})) := by
  have hred : partRedIdeal balancedFourBlockLattice cutFourBlockBalanced ≤
      Ideal.span {Polynomial.X} := by
    rw [partRedIdeal_balancedFourBlockLattice, Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_span_singleton.mpr ⟨Polynomial.X, by ring⟩
  have h1 := two_le_finrank_balanced_aux isProperBlockCut_cutFourBlockBalanced hred (p₁ := (0, 2))
    (p₂ := (1, 3)) (by norm_num) (by simp [crossPairs, cutFourBlockBalanced])
    (by simp [crossPairs, cutFourBlockBalanced]) rfl rfl
  have h2 := two_le_finrank_balanced_aux (isProperBlockCut_swapCut
    isProperBlockCut_cutFourBlockBalanced) ((partRedIdeal_swapCut balancedFourBlockLattice
    cutFourBlockBalanced).symm ▸ hred) (p₁ := (2, 0)) (p₂ := (3, 1)) (by norm_num)
    (by simp [crossPairs, cutFourBlockBalanced]) (by simp [crossPairs, cutFourBlockBalanced])
    rfl rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩
/-- Sharpness Example 1 (`J = ⊤`): both forward and backward extension modules collapse at `⊤`. -/
theorem sharpness_improper_ideal_top : Subsingleton (blockExtQuot hermThreeBlockLattice
    cutThreeBlockZero ⊤ 1 0) ∧ Subsingleton (blockExtQuot hermThreeBlockLattice (swapCut
    cutThreeBlockZero) ⊤ 0 1) :=
  ⟨subsingleton_blockExtQuot_top hermThreeBlockLattice cutThreeBlockZero 1 0,
   subsingleton_blockExtQuot_top hermThreeBlockLattice (swapCut cutThreeBlockZero) 0 1⟩
/-- Sharpness Example 2 (`¬ partRedIdeal ≤ J`): `J = (X - 1)` fails cross-product vanishing and
collapses `blockExtQuot` at `(0, 1)`. -/
theorem sharpness_uncontained_partRedIdeal : (Ideal.span {Polynomial.X - 1} : Ideal (Polynomial ℚ))
    ≠ ⊤ ∧ ¬ partRedIdeal hermThreeBlockLattice cutThreeBlockZero ≤ Ideal.span {Polynomial.X - 1} ∧
    Ideal.Quotient.mk (Ideal.span {Polynomial.X - 1}) (Polynomial.X * Polynomial.X : Polynomial ℚ)
    ≠ 0 ∧ Subsingleton (blockExtQuot hermThreeBlockLattice cutThreeBlockZero (Ideal.span
    {Polynomial.X - 1}) 1 0) := by
  let J₁ : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X - 1}
  have hX2_not : (Polynomial.X ^ 2 : Polynomial ℚ) ∉ J₁ := fun hmem ↦ by
    rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
    have hev := congrArg (Polynomial.eval (1 : ℚ)) hq
    simp at hev
  have hJ_ne : J₁ ≠ ⊤ := fun htop ↦ hX2_not (htop ▸ trivial)
  have hnot_le : ¬ partRedIdeal hermThreeBlockLattice cutThreeBlockZero ≤ J₁ := by
    rw [partRedIdeal_hermThreeBlockLattice, Ideal.span_singleton_le_iff_mem]
    exact hX2_not
  refine ⟨hJ_ne, hnot_le,
    fun h0 ↦ hX2_not (sq (Polynomial.X : Polynomial ℚ) ▸ Ideal.Quotient.eq_zero_iff_mem.mp h0),
    subsingleton_blockExtQuot_of_le_raw ?_⟩
  rw [hermThreeBlockLattice_offMod_zero_one, Ideal.span_singleton_le_iff_mem]
  have hid : (Polynomial.X : Polynomial ℚ) = -(Polynomial.X - 1) * ((Polynomial.X + 1) *
      Polynomial.X) + Polynomial.X ^ 2 * Polynomial.X := by ring
  have hterm1 : -(Polynomial.X - 1) * ((Polynomial.X + 1) * Polynomial.X) ∈
      J₁ • hermThreeBlockLattice.offMod 0 1 :=
    Submodule.smul_mem_smul (J₁.neg_mem (Ideal.mem_span_singleton_self (Polynomial.X - 1))) (by
      rw [hermThreeBlockLattice_offMod_zero_one]
      exact Ideal.mem_span_singleton.mpr ⟨Polynomial.X + 1, by ring⟩)
  have herase : cutThreeBlockZero.partTwo.erase 1 = {2} := Finset.ext (fin3_all
    (by simp [cutThreeBlockZero]) (by simp [cutThreeBlockZero]) (by simp [cutThreeBlockZero]))
  have hterm2 : (Polynomial.X ^ 2 * Polynomial.X : Polynomial ℚ) ∈ ∑ l ∈
      cutThreeBlockZero.partTwo.erase 1, hermThreeBlockLattice.offMod 0 l *
      hermThreeBlockLattice.offMod l 1 := by
    rw [herase, Finset.sum_singleton, hermThreeBlockLattice_offMod_eq 0 2,
      hermThreeBlockLattice_offMod_eq 2 1]
    exact Submodule.mul_mem_mul (Ideal.mem_span_singleton_self _) (by simp [hermThreeBlockTable])
  have hsum_mem : -(Polynomial.X - 1) * ((Polynomial.X + 1) * Polynomial.X) + Polynomial.X ^ 2 *
      Polynomial.X ∈ crossDecompRaw hermThreeBlockLattice cutThreeBlockZero J₁ 0 1 :=
    add_mem (mem_add_submod_left (mem_add_submod_left hterm1)) (mem_add_submod_right hterm2)
  rwa [← hid] at hsum_mem
/-- Strictly upper-triangular (generically reducible) `3`-block GMA lattice over `Polynomial ℚ`. -/
noncomputable def upperTriThreeBlockLattice : PartitGmaLattice 1 (Polynomial ℚ) (Polynomial ℚ) :=
  ⟨![![⊤, Ideal.span {Polynomial.X}, Ideal.span {Polynomial.X ^ 2}],
     ![⊥, ⊤, Ideal.span {Polynomial.X}], ![⊥, ⊥, ⊤]]⟩
private theorem upperTriThreeBlockLattice_offMod_eq : ∀ i j : Fin 3,
    upperTriThreeBlockLattice.offMod i j = if j.1 < i.1 then ⊥ else Ideal.span {Polynomial.X ^ (j.1
    - i.1)} :=
  fin3_all (fin3_all (by simp [upperTriThreeBlockLattice, Ideal.span_singleton_one])
      (by simp [upperTriThreeBlockLattice]) (by simp [upperTriThreeBlockLattice]))
    (fin3_all (by simp [upperTriThreeBlockLattice])
      (by simp [upperTriThreeBlockLattice, Ideal.span_singleton_one])
      (by simp [upperTriThreeBlockLattice]))
    (fin3_all (by simp [upperTriThreeBlockLattice]) (by simp [upperTriThreeBlockLattice])
      (by simp [upperTriThreeBlockLattice, Ideal.span_singleton_one]))
/-- `upperTriThreeBlockLattice` satisfies `IsGmaSubmoduleFamily` over `Polynomial ℚ`. -/
theorem isGmaSubmoduleFamily_upperTriThreeBlock :
    IsGmaSubmoduleFamily upperTriThreeBlockLattice := by
  refine ⟨fun i ↦ ?_, fun i l j x hx y hy ↦ ?_, fun _ _ x _ y _ ↦ ⟨x * y, rfl⟩⟩
  · rw [upperTriThreeBlockLattice_offMod_eq]
    simp [Ideal.span_singleton_one]
  · rw [upperTriThreeBlockLattice_offMod_eq] at hx hy ⊢
    by_cases hli : l.1 < i.1
    · simp only [hli, ↓reduceIte, Submodule.mem_bot] at hx
      exact hx ▸ (zero_mul y).symm ▸ zero_mem _
    · by_cases hjl : j.1 < l.1
      · simp only [hjl, ↓reduceIte, Submodule.mem_bot] at hy
        exact hy ▸ (mul_zero x).symm ▸ zero_mem _
      · have hji : ¬ j.1 < i.1 := by omega
        simp only [hli, hjl, hji, ↓reduceIte, Ideal.mem_span_singleton] at hx hy ⊢
        rcases hx with ⟨a, rfl⟩
        rcases hy with ⟨b, rfl⟩
        exact ⟨a * b, by rw [show Polynomial.X ^ (l.1 - i.1) * a * (Polynomial.X ^ (j.1 - l.1) * b)
          = (Polynomial.X ^ (l.1 - i.1) * Polynomial.X ^ (j.1 - l.1)) * (a * b) by ring,
          ← pow_add, show (l.1 - i.1) + (j.1 - l.1) = j.1 - i.1 by omega]⟩
/-- Partial reducibility ideal `I_{{0}, {1, 2}} = ⊥` for `upperTriThreeBlockLattice`. -/
theorem partRedIdeal_upperTriThreeBlock_eq_bot :
    partRedIdeal upperTriThreeBlockLattice cutThreeBlockZero = ⊥ := by
  refine eq_bot_iff.mpr (partRedIdeal_le_iff.mpr fun i hi j hj ↦ Ideal.span_le.mpr ?_)
  rintro a ⟨⟨x, _⟩, ⟨y, hy⟩, ha⟩
  change a = x * y at ha
  have hj_pos : 0 < j.1 := fin3_all (P := fun b : Fin 3 ↦ b ∈ cutThreeBlockZero.partTwo → 0 < b.1)
    (by simp [cutThreeBlockZero]) (by simp [cutThreeBlockZero]) (by simp [cutThreeBlockZero]) j hj
  rw [upperTriThreeBlockLattice_offMod_eq, Finset.mem_singleton.mp hi] at hy
  simp only [Fin.val_zero, hj_pos, ↓reduceIte, Submodule.mem_bot] at hy
  rw [SetLike.mem_coe, Ideal.mem_bot, ha, hy, mul_zero]
/-- Sharpness Example 3 (generic irreducibility): on `upperTriThreeBlockLattice` modulo `J = (X)`,
forward `blockExtQuot` at `(0, 1)` is nontrivial while all backward quotients vanish. -/
theorem sharpness_upperTri_backward_zero : partRedIdeal upperTriThreeBlockLattice cutThreeBlockZero
    ≤ Ideal.span {Polynomial.X} ∧ Nontrivial (blockExtQuot upperTriThreeBlockLattice
    cutThreeBlockZero (Ideal.span {Polynomial.X}) 1 0) ∧ Subsingleton (blockExtQuot
    upperTriThreeBlockLattice (swapCut cutThreeBlockZero) (Ideal.span {Polynomial.X}) 0 1) ∧
    Subsingleton (blockExtQuot upperTriThreeBlockLattice (swapCut cutThreeBlockZero) (Ideal.span
    {Polynomial.X}) 0 2) := by
  refine ⟨partRedIdeal_upperTriThreeBlock_eq_bot.le.trans bot_le, nontrivial_blockExtQuot_iff.mpr
    ⟨Polynomial.X, Ideal.mem_span_singleton_self Polynomial.X, fun hmem ↦ ?_⟩,
    subsingleton_blockExtQuot_of_le_raw (show upperTriThreeBlockLattice.offMod 1 0 ≤ _ from bot_le),
    subsingleton_blockExtQuot_of_le_raw (show upperTriThreeBlockLattice.offMod 2 0 ≤ _ from bot_le)⟩
  have hraw_le : crossDecompRaw upperTriThreeBlockLattice cutThreeBlockZero
      (Ideal.span {Polynomial.X}) 0 1 ≤ Ideal.span {Polynomial.X ^ 2} := by
    unfold crossDecompRaw
    simp only [Submodule.add_eq_sup, sup_le_iff]
    refine ⟨⟨?_, finset_sum_submod_le fun k hk ↦ False.elim ((Finset.mem_erase.mp hk).1
      (Finset.mem_singleton.mp (Finset.mem_erase.mp hk).2))⟩, finset_sum_submod_le ?_⟩
    · change Ideal.span {Polynomial.X} • Ideal.span {Polynomial.X} ≤ Ideal.span {Polynomial.X ^ 2}
      rw [smul_eq_mul, Ideal.span_singleton_mul_span_singleton, sq]
    · refine fin3_all (by simp [cutThreeBlockZero]) (by simp [cutThreeBlockZero]) fun _ ↦ ?_
      change Ideal.span {Polynomial.X ^ 2} * (⊥ : Ideal (Polynomial ℚ)) ≤
        Ideal.span {Polynomial.X ^ 2}
      simp
  have hc0 := coeff_eq_zero_of_mem_span_X_pow (hraw_le hmem) (t := 1) (by norm_num)
  simp at hc0

end NumberTheory.GaloisDeformation.SplitPartitExtns
