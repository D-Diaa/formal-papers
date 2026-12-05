module

public import PaperLib.Analysis.MatrixWeight.Basic
public import Mathlib.Logic.Equiv.Nat

import TauCeti.Analysis.Matrix.PosDef

/-!
# Full-Line Dyadic Intervals $\mathcal{D}(\mathbb{R})$ and Matrix Series Testing Helpers

Canonical combinatorial lattice `MeasureTheory.DyadicInterval` of all half-open 1D dyadic intervals
$[a 2^{-\ell}, (a + 1) 2^{-\ell}) \subset \mathbb{R}$ (`\ell, a \in \mathbb{Z}`), together with:

* explicit bijection `DyadicInterval.equivNat : DyadicInterval ≃ ℕ` and monotone finite exhaustions
  `DyadicInterval.finiteSet`,
* dyadic child/parent operations, level disjointness, and nesting trichotomy `subset_or_disjoint`,
* canonical embedding `DyadicInterval.ofUnitDyadic` of `[0, 1)` dyadic intervals `UnitDyadic` and
  the `[0, 1)` containment trichotomy,
* finite-subinterval level partitions `DyadicInterval.subLevelFinset` inside any `K ∈ D(ℝ)`,
* geometric scale-sum bound `∑' ℓ : ℤ, (2 : ℝ) ^ (-|ℓ| - 2) ≤ 1`,
* positive-semidefinite matrix series summation helper
  `DyadicInterval.posSemidef_testing_of_finset`.
-/

@[expose] public section

open MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
  RealInnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Full-Line Dyadic Intervals $\mathcal{D}(\mathbb{R})$ -/

/-- Canonical combinatorial index for a full-line half-open dyadic interval
`[idx · 2^{-level}, (idx + 1) · 2^{-level}) ⊂ ℝ` with `level, idx ∈ ℤ`. -/
@[ext] structure DyadicInterval where
  /-- Dyadic generation (level) `ℓ ∈ ℤ`; length is `2 ^ (-level)`. -/
  level : ℤ
  /-- Integer position index `a ∈ ℤ`. -/
  idx : ℤ
  deriving DecidableEq

namespace DyadicInterval

/-- Explicit equivalence `DyadicInterval ≃ ℤ × ℤ`. -/
def equivIntProd : DyadicInterval ≃ ℤ × ℤ where
  toFun I := (I.level, I.idx)
  invFun p := ⟨p.1, p.2⟩
  left_inv I := by cases I; rfl
  right_inv p := by cases p; rfl

@[simp, grind =] theorem equivIntProd_apply (I : DyadicInterval) :
    equivIntProd I = (I.level, I.idx) := rfl

@[simp, grind =] theorem equivIntProd_symm_apply (p : ℤ × ℤ) :
    equivIntProd.symm p = ⟨p.1, p.2⟩ := rfl

/-- Explicit equivalence `DyadicInterval ≃ ℕ` used for countable enumerations and truncations. -/
def equivNat : DyadicInterval ≃ ℕ :=
  equivIntProd.trans ((Equiv.prodCongr Equiv.intEquivNat Equiv.intEquivNat).trans Nat.pairEquiv)

theorem equivNat_def :
    equivNat = equivIntProd.trans
      ((Equiv.prodCongr Equiv.intEquivNat Equiv.intEquivNat).trans Nat.pairEquiv) := rfl

/-- `DyadicInterval` is countable via `equivNat`. -/
instance instCountable : Countable DyadicInterval := equivNat.injective.countable

/-- The unit dyadic interval `[0, 1)` in `DyadicInterval` at `level = 0`, `idx = 0`. -/
def unit : DyadicInterval := ⟨0, 0⟩

@[simp, grind =] theorem unit_level : unit.level = 0 := rfl

@[simp, grind =] theorem unit_idx : unit.idx = 0 := rfl

/-- Monotone finite exhaustion `{I ∈ D(ℝ) | equivNat I ≤ n}` of `DyadicInterval`. -/
def finiteSet (n : ℕ) : Finset DyadicInterval :=
  (Finset.range (n + 1)).map equivNat.symm.toEmbedding

@[simp, grind =] theorem mem_finiteSet {n : ℕ} {I : DyadicInterval} :
    I ∈ finiteSet n ↔ equivNat I ≤ n := by
  simp only [finiteSet, Finset.mem_map, Finset.mem_range, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨k, hk, hEq⟩ ↦ by subst hEq; simp; omega,
    fun h ↦ ⟨equivNat I, by omega, by simp⟩⟩

theorem finiteSet_mono {m n : ℕ} (hmn : m ≤ n) : finiteSet m ⊆ finiteSet n :=
  fun _ h ↦ mem_finiteSet.mpr ((mem_finiteSet.mp h).trans hmn)

theorem mem_finiteSet_equivNat (I : DyadicInterval) : I ∈ finiteSet (equivNat I) :=
  mem_finiteSet.mpr le_rfl

/-- The dyadic length `2 ^ (-level)` of `I ∈ D(ℝ)`. -/
noncomputable def length (I : DyadicInterval) : ℝ := (2 : ℝ) ^ (-I.level)

theorem length_def (I : DyadicInterval) : I.length = (2 : ℝ) ^ (-I.level) := rfl

@[simp, grind =] theorem length_unit : unit.length = 1 := by simp [length_def]

theorem length_pos (I : DyadicInterval) : 0 < I.length := zpow_pos two_pos _

/-- Left endpoint `idx · 2^{-level}` of `I`. -/
noncomputable def leftEndpoint (I : DyadicInterval) : ℝ := (I.idx : ℝ) * I.length

theorem leftEndpoint_def (I : DyadicInterval) : I.leftEndpoint = (I.idx : ℝ) * I.length := rfl

/-- Right endpoint `(idx + 1) · 2^{-level}` of `I`. -/
noncomputable def rightEndpoint (I : DyadicInterval) : ℝ := ((I.idx : ℝ) + 1) * I.length

theorem rightEndpoint_def (I : DyadicInterval) :
    I.rightEndpoint = ((I.idx : ℝ) + 1) * I.length := rfl

theorem leftEndpoint_lt_rightEndpoint (I : DyadicInterval) :
    I.leftEndpoint < I.rightEndpoint := by
  rw [leftEndpoint_def, rightEndpoint_def]; linarith [I.length_pos]

/-- Underlying half-open real interval `[leftEndpoint, rightEndpoint)` via `dyadicInterval1D`. -/
noncomputable def toSet (I : DyadicInterval) : Set ℝ := dyadicInterval1D I.level I.idx

theorem toSet_def (I : DyadicInterval) : I.toSet = dyadicInterval1D I.level I.idx := rfl

theorem toSet_eq_Ico (I : DyadicInterval) : I.toSet = Set.Ico I.leftEndpoint I.rightEndpoint := by
  simp [toSet_def, dyadicInterval1D_def, leftEndpoint_def, rightEndpoint_def, length_def]

@[simp, grind =] theorem mem_toSet {I : DyadicInterval} {x : ℝ} :
    x ∈ I.toSet ↔ I.leftEndpoint ≤ x ∧ x < I.rightEndpoint := by rw [toSet_eq_Ico, Set.mem_Ico]

theorem toSet_unit : unit.toSet = Set.Ico (0 : ℝ) 1 := by
  simp [toSet_eq_Ico, leftEndpoint_def, rightEndpoint_def]

@[measurability] theorem measurableSet_toSet (I : DyadicInterval) : MeasurableSet I.toSet :=
  measurableSet_dyadicInterval1D _ _

theorem volume_toSet (I : DyadicInterval) : volume I.toSet = ENNReal.ofReal I.length :=
  volume_dyadicInterval1D _ _

theorem volume_real_toSet (I : DyadicInterval) : volume.real I.toSet = I.length :=
  volume_real_dyadicInterval1D _ _

theorem volume_toSet_pos (I : DyadicInterval) : 0 < volume I.toSet :=
  volume_toSet I ▸ ENNReal.ofReal_pos.mpr I.length_pos

theorem volume_toSet_ne_top (I : DyadicInterval) : volume I.toSet ≠ ⊤ :=
  volume_toSet I ▸ ENNReal.ofReal_ne_top

theorem nonempty_toSet (I : DyadicInterval) : I.toSet.Nonempty :=
  ⟨I.leftEndpoint, mem_toSet.mpr ⟨le_rfl, I.leftEndpoint_lt_rightEndpoint⟩⟩

theorem toSet_injective : Function.Injective DyadicInterval.toSet := fun I J hEq ↦ by
  have hlen : I.length = J.length := by rw [← volume_real_toSet, ← volume_real_toSet, hEq]
  have hlev : I.level = J.level := by
    have := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hlen; omega
  have hleft : I.leftEndpoint = J.leftEndpoint := le_antisymm
    (mem_toSet.mp (hEq.symm ▸ mem_toSet.mpr ⟨le_rfl, J.leftEndpoint_lt_rightEndpoint⟩)).1
    (mem_toSet.mp (hEq ▸ mem_toSet.mpr ⟨le_rfl, I.leftEndpoint_lt_rightEndpoint⟩)).1
  rw [leftEndpoint_def, leftEndpoint_def, hlen] at hleft
  exact DyadicInterval.ext hlev (by exact_mod_cast mul_right_cancel₀ J.length_pos.ne' hleft)

/-- Left dyadic child `⟨level + 1, 2 * idx⟩`. -/
def leftChild (I : DyadicInterval) : DyadicInterval := ⟨I.level + 1, 2 * I.idx⟩

/-- Right dyadic child `⟨level + 1, 2 * idx + 1⟩`. -/
def rightChild (I : DyadicInterval) : DyadicInterval := ⟨I.level + 1, 2 * I.idx + 1⟩

/-- Dyadic parent `⟨level - 1, idx / 2⟩` (using Euclidean floor division `Int.ediv`). -/
def parent (I : DyadicInterval) : DyadicInterval := ⟨I.level - 1, I.idx / 2⟩

@[simp, grind =] theorem leftChild_level (I : DyadicInterval) :
    I.leftChild.level = I.level + 1 := rfl

@[simp, grind =] theorem leftChild_idx (I : DyadicInterval) : I.leftChild.idx = 2 * I.idx := rfl

@[simp, grind =] theorem rightChild_level (I : DyadicInterval) :
    I.rightChild.level = I.level + 1 := rfl

@[simp, grind =] theorem rightChild_idx (I : DyadicInterval) :
    I.rightChild.idx = 2 * I.idx + 1 := rfl

@[simp, grind =] theorem parent_level (I : DyadicInterval) : I.parent.level = I.level - 1 := rfl

@[simp, grind =] theorem parent_idx (I : DyadicInterval) : I.parent.idx = I.idx / 2 := rfl

/-- `DyadicInterval` is nontrivial, witnessed by `unit` and `unit.leftChild`. -/
instance instNontrivial : Nontrivial DyadicInterval :=
  ⟨⟨unit, unit.leftChild, fun h ↦ by have := congrArg level h; simp at this⟩⟩

theorem length_leftChild (I : DyadicInterval) : I.leftChild.length = I.length / 2 := by
  rw [length_def, length_def, leftChild_level, neg_add, zpow_add₀ two_ne_zero]; norm_num; ring

theorem length_rightChild (I : DyadicInterval) : I.rightChild.length = I.length / 2 := by
  rw [length_def, length_def, rightChild_level, neg_add, zpow_add₀ two_ne_zero]; norm_num; ring

theorem toSet_eq_leftChild_union_rightChild (I : DyadicInterval) :
    I.toSet = I.leftChild.toSet ∪ I.rightChild.toSet := by
  simpa [toSet_def, dyadicInterval1DEven_def, dyadicInterval1DOdd_def] using
    dyadicInterval1D_eq_even_union_odd I.level I.idx

theorem disjoint_leftChild_rightChild (I : DyadicInterval) :
    Disjoint I.leftChild.toSet I.rightChild.toSet := by
  simpa [toSet_def, dyadicInterval1DEven_def, dyadicInterval1DOdd_def] using
    disjoint_dyadicInterval1DEven_odd I.level I.idx

theorem leftChild_toSet_subset (I : DyadicInterval) : I.leftChild.toSet ⊆ I.toSet :=
  I.toSet_eq_leftChild_union_rightChild ▸ Set.subset_union_left

theorem rightChild_toSet_subset (I : DyadicInterval) : I.rightChild.toSet ⊆ I.toSet :=
  I.toSet_eq_leftChild_union_rightChild ▸ Set.subset_union_right

/-- Distinct `DyadicInterval`s of the same level are disjoint. -/
theorem disjoint_of_level_eq_ne {I J : DyadicInterval} (hlev : I.level = J.level) (hne : I ≠ J) :
    Disjoint I.toSet J.toSet := by
  rw [toSet_def, toSet_def, hlev]
  exact disjoint_dyadicInterval1D_of_ne fun h ↦ hne (DyadicInterval.ext hlev h)

/-- Full-line dyadic nesting trichotomy: `I ⊆ J`, `J ⊆ I`, or `Disjoint I J`. -/
theorem subset_or_disjoint (I J : DyadicInterval) :
    I.toSet ⊆ J.toSet ∨ J.toSet ⊆ I.toSet ∨ Disjoint I.toSet J.toSet := by
  wlog h : J.level ≤ I.level generalizing I J
  · rcases this J I (by omega) with h1 | h2 | h3
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr h3.symm)
  rcases dyadicInterval1D_subset_or_disjoint h with hsub | hdisj
  · exact Or.inl hsub
  · exact Or.inr (Or.inr hdisj)

/-- If `I.toSet ⊆ J.toSet`, then `J.level ≤ I.level`. -/
theorem level_le_of_subset {I J : DyadicInterval} (h : I.toSet ⊆ J.toSet) : J.level ≤ I.level := by
  have hlen : I.length ≤ J.length := by
    rw [← volume_real_toSet, ← volume_real_toSet]
    exact measureReal_mono h J.volume_toSet_ne_top
  rw [length_def, length_def] at hlen
  have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlen
  omega

/-- Arithmetic characterization of set inclusion `I.toSet ⊆ K.toSet` for `DyadicInterval`. -/
theorem subset_toSet_iff {I K : DyadicInterval} :
    I.toSet ⊆ K.toSet ↔
      K.level ≤ I.level ∧
        K.idx * (2 : ℤ) ^ (I.level - K.level).toNat ≤ I.idx ∧
        I.idx + 1 ≤ (K.idx + 1) * (2 : ℤ) ^ (I.level - K.level).toNat := by
  by_cases hlev : K.level ≤ I.level
  · set m : ℕ := (I.level - K.level).toNat
    have h2m : (2 : ℝ) ^ m * (2 : ℝ) ^ (-I.level) = (2 : ℝ) ^ (-K.level) := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
      congr 1
      have := Int.toNat_of_nonneg (sub_nonneg.mpr hlev); omega
    have h2l : (0 : ℝ) < (2 : ℝ) ^ (-I.level) := zpow_pos two_pos _
    rw [toSet_eq_Ico, toSet_eq_Ico, Set.Ico_subset_Ico_iff I.leftEndpoint_lt_rightEndpoint,
      leftEndpoint_def, leftEndpoint_def, rightEndpoint_def, rightEndpoint_def,
      length_def, length_def, ← h2m, ← mul_assoc, ← mul_assoc,
      mul_le_mul_iff_left₀ h2l, mul_le_mul_iff_left₀ h2l]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hlev, by exact_mod_cast h1, by exact_mod_cast h2⟩,
      fun ⟨_, h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩
  · exact ⟨fun hsub ↦ (hlev (level_le_of_subset hsub)).elim, fun h ↦ (hlev h.1).elim⟩

/-- Computable decidability of `I.toSet ⊆ K.toSet` for `DyadicInterval`. -/
instance instDecidableSubsetToSet (I K : DyadicInterval) : Decidable (I.toSet ⊆ K.toSet) :=
  decidable_of_iff' _ subset_toSet_iff

/-- Unique level-`ℓ` dyadic interval containing `x ∈ ℝ`. -/
noncomputable def containing (ℓ : ℤ) (x : ℝ) : DyadicInterval :=
  ⟨ℓ, ⌊x * (2 : ℝ) ^ ℓ⌋⟩

@[simp, grind =] theorem containing_level (ℓ : ℤ) (x : ℝ) : (containing ℓ x).level = ℓ := rfl

theorem mem_containing (ℓ : ℤ) (x : ℝ) : x ∈ (containing ℓ x).toSet := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ ℓ := zpow_pos two_pos ℓ
  rw [mem_toSet, leftEndpoint_def, rightEndpoint_def, length_def, containing_level, zpow_neg,
    ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ h2, lt_div_iff₀ h2]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

/-! ### Section 2: Embedding of `UnitDyadic` and Subinterval Partitions -/

/-- Canonical embedding of a `[0, 1)` dyadic interval `I : UnitDyadic` into `DyadicInterval`. -/
def ofUnitDyadic (I : UnitDyadic) : DyadicInterval := ⟨I.level, I.idx⟩

@[simp, grind =] theorem ofUnitDyadic_level (I : UnitDyadic) :
    (ofUnitDyadic I).level = (I.level : ℤ) := rfl

@[simp, grind =] theorem ofUnitDyadic_idx (I : UnitDyadic) :
    (ofUnitDyadic I).idx = (I.idx : ℤ) := rfl

@[simp, grind =] theorem ofUnitDyadic_root : ofUnitDyadic UnitDyadic.root = unit := rfl

theorem ofUnitDyadic_injective : Function.Injective ofUnitDyadic := by
  intro I J h
  exact UnitDyadic.ext (Int.ofNat.inj (congrArg level h)) (Int.ofNat.inj (congrArg idx h))

@[simp, grind =] theorem toSet_ofUnitDyadic (I : UnitDyadic) :
    (ofUnitDyadic I).toSet = I.toSet := rfl

@[simp, grind =] theorem length_ofUnitDyadic (I : UnitDyadic) :
    (ofUnitDyadic I).length = I.length := rfl

@[simp, grind =] theorem ofUnitDyadic_leftChild (I : UnitDyadic) :
    ofUnitDyadic I.leftChild = (ofUnitDyadic I).leftChild := by ext <;> simp

@[simp, grind =] theorem ofUnitDyadic_rightChild (I : UnitDyadic) :
    ofUnitDyadic I.rightChild = (ofUnitDyadic I).rightChild := by ext <;> simp

/-- Every `I : DyadicInterval` with `I.toSet ⊆ [0, 1)` arises uniquely from `UnitDyadic`. -/
theorem subset_Ico_zero_one_iff (I : DyadicInterval) :
    I.toSet ⊆ Set.Ico (0 : ℝ) 1 ↔ 0 ≤ I.level ∧ 0 ≤ I.idx ∧ I.idx < 2 ^ I.level.toNat := by
  constructor
  · intro hsub
    have hlev : 0 ≤ I.level := by
      simpa using level_le_of_subset (J := unit) (by rwa [toSet_unit])
    have hl_eq : (I.level.toNat : ℤ) = I.level := Int.toNat_of_nonneg hlev
    have hpos : 0 < I.length := I.length_pos
    have hlo : 0 ≤ I.leftEndpoint :=
      (Set.mem_Ico.mp (hsub (mem_toSet.mpr ⟨le_rfl, I.leftEndpoint_lt_rightEndpoint⟩))).1
    have hhi : I.rightEndpoint ≤ 1 := by
      by_contra hgt
      have hgt' : 1 < I.rightEndpoint := not_le.mp hgt
      let m := max I.leftEndpoint 1
      have hmI : m ∈ I.toSet := mem_toSet.mpr ⟨le_max_left _ _, max_lt
        I.leftEndpoint_lt_rightEndpoint hgt'⟩
      have hm01 := (Set.mem_Ico.mp (hsub hmI)).2
      linarith [le_max_right I.leftEndpoint 1]
    have hidx0 : 0 ≤ I.idx := by
      rw [leftEndpoint_def] at hlo
      exact_mod_cast nonneg_of_mul_nonneg_left hlo hpos
    have hidx_lt : I.idx < 2 ^ I.level.toNat := by
      rw [rightEndpoint_def, length_def, ← hl_eq, zpow_neg, zpow_natCast] at hhi
      have h2 : (0 : ℝ) < (2 : ℝ) ^ I.level.toNat := by positivity
      have hmul := (mul_le_mul_iff_left₀ h2).mpr hhi
      rw [mul_assoc, inv_mul_cancel₀ h2.ne', mul_one, one_mul] at hmul
      have hle_int : I.idx + 1 ≤ (2 : ℤ) ^ I.level.toNat := by exact_mod_cast hmul
      omega
    exact ⟨hlev, hidx0, hidx_lt⟩
  · rintro ⟨hlev, hidx0, hidx_lt⟩
    have hl_eq : (I.level.toNat : ℤ) = I.level := Int.toNat_of_nonneg hlev
    rw [toSet_def, ← hl_eq]
    exact dyadicInterval1D_subset_Ico hidx0 (by exact_mod_cast hidx_lt)

/-- Extract the underlying `UnitDyadic` from `I : DyadicInterval` when `I.toSet ⊆ [0, 1)`. -/
def toUnitDyadic (I : DyadicInterval) (hI : I.toSet ⊆ Set.Ico (0 : ℝ) 1) : UnitDyadic :=
  ⟨I.level.toNat, I.idx.toNat, by
    obtain ⟨_, hidx0, hlt⟩ := (subset_Ico_zero_one_iff I).mp hI
    have hcast : (I.idx.toNat : ℤ) = I.idx := Int.toNat_of_nonneg hidx0
    have hpow : (((2 ^ I.level.toNat : ℕ) : ℤ)) = (2 : ℤ) ^ I.level.toNat := by simp
    omega⟩

theorem toUnitDyadic_level (I : DyadicInterval) (hI : I.toSet ⊆ Set.Ico (0 : ℝ) 1) :
    (I.toUnitDyadic hI).level = I.level.toNat := rfl

theorem toUnitDyadic_idx (I : DyadicInterval) (hI : I.toSet ⊆ Set.Ico (0 : ℝ) 1) :
    (I.toUnitDyadic hI).idx = I.idx.toNat := rfl

@[simp, grind =] theorem ofUnitDyadic_toUnitDyadic (I : DyadicInterval)
    (hI : I.toSet ⊆ Set.Ico (0 : ℝ) 1) : ofUnitDyadic (I.toUnitDyadic hI) = I := by
  obtain ⟨hlev, hidx0, _⟩ := (subset_Ico_zero_one_iff I).mp hI
  exact DyadicInterval.ext (Int.toNat_of_nonneg hlev) (Int.toNat_of_nonneg hidx0)

@[simp, grind =] theorem toUnitDyadic_ofUnitDyadic (I : UnitDyadic) :
    (ofUnitDyadic I).toUnitDyadic I.toSet_subset_Ico = I :=
  UnitDyadic.ext (Int.toNat_natCast I.level) (Int.toNat_natCast I.idx)

/-- Containment trichotomy of any `I : DyadicInterval` relative to `[0, 1)`. -/
theorem subset_or_superset_or_disjoint_Ico_zero_one (I : DyadicInterval) :
    I.toSet ⊆ Set.Ico (0 : ℝ) 1 ∨ Set.Ico (0 : ℝ) 1 ⊆ I.toSet ∨
      Disjoint I.toSet (Set.Ico (0 : ℝ) 1) := by
  simpa only [toSet_unit] using subset_or_disjoint I unit

/-- Finite set of level-`ℓ` dyadic subintervals of `K : DyadicInterval` (empty if `ℓ < K.level`). -/
def subLevelFinset (K : DyadicInterval) (ℓ : ℤ) : Finset DyadicInterval :=
  if K.level ≤ ℓ then
    (Finset.range (2 ^ (ℓ - K.level).toNat)).map
      ⟨fun j : ℕ ↦ ⟨ℓ, K.idx * (2 : ℤ) ^ (ℓ - K.level).toNat + (j : ℤ)⟩,
        fun _ _ hEq ↦ by
          have := congrArg idx hEq; dsimp only at this; omega⟩
  else ∅

theorem mem_subLevelFinset {K I : DyadicInterval} {ℓ : ℤ} :
    I ∈ subLevelFinset K ℓ ↔ I.level = ℓ ∧ I.toSet ⊆ K.toSet := by
  by_cases hK : K.level ≤ ℓ
  · set m : ℕ := (ℓ - K.level).toNat
    have hm : (m : ℤ) = ℓ - K.level := Int.toNat_of_nonneg (sub_nonneg.mpr hK)
    have h2m : (2 : ℝ) ^ m * (2 : ℝ) ^ (-ℓ) = (2 : ℝ) ^ (-K.level) := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
    have h2l : (0 : ℝ) < (2 : ℝ) ^ (-ℓ) := zpow_pos two_pos _
    have hsub_iff (J : DyadicInterval) (hlev : J.level = ℓ) :
        J.toSet ⊆ K.toSet ↔ K.idx * (2 : ℤ) ^ m ≤ J.idx ∧
          J.idx + 1 ≤ (K.idx + 1) * (2 : ℤ) ^ m := by
      rw [toSet_eq_Ico, toSet_eq_Ico, Set.Ico_subset_Ico_iff J.leftEndpoint_lt_rightEndpoint,
        leftEndpoint_def, leftEndpoint_def, rightEndpoint_def, rightEndpoint_def,
        length_def, length_def, hlev, ← h2m, ← mul_assoc, ← mul_assoc,
        mul_le_mul_iff_left₀ h2l, mul_le_mul_iff_left₀ h2l]
      exact_mod_cast Iff.rfl
    simp only [subLevelFinset, hK, ↓reduceIte, Finset.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨rfl, (hsub_iff _ rfl).mpr ?_⟩
      have hj0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
      have hj' : (j : ℤ) < (2 : ℤ) ^ m := by exact_mod_cast hj
      change K.idx * (2 : ℤ) ^ m ≤ K.idx * (2 : ℤ) ^ m + (j : ℤ) ∧
        K.idx * (2 : ℤ) ^ m + (j : ℤ) + 1 ≤ (K.idx + 1) * (2 : ℤ) ^ m
      rw [add_mul, one_mul]; omega
    · rintro ⟨hlev, hsub⟩
      obtain ⟨hlo, hhi⟩ := (hsub_iff I hlev).mp hsub
      rw [add_mul, one_mul] at hhi
      have hnn : 0 ≤ I.idx - K.idx * (2 : ℤ) ^ m := sub_nonneg.mpr hlo
      have hlt : I.idx - K.idx * (2 : ℤ) ^ m < (2 : ℤ) ^ m := by omega
      refine ⟨(I.idx - K.idx * (2 : ℤ) ^ m).toNat, ?_, ?_⟩
      · exact (Int.toNat_lt hnn).mpr (by simpa using hlt)
      · exact DyadicInterval.ext hlev.symm (by
          change K.idx * (2 : ℤ) ^ m + ↑(I.idx - K.idx * (2 : ℤ) ^ m).toNat = I.idx
          rw [Int.toNat_of_nonneg hnn]; ring)
  · simp only [subLevelFinset, hK, ↓reduceIte, Finset.notMem_empty, false_iff, not_and]
    intro hlev hsub; exact hK (hlev ▸ level_le_of_subset hsub)

theorem pairwiseDisjoint_subLevelFinset (K : DyadicInterval) (ℓ : ℤ) :
    Set.PairwiseDisjoint (subLevelFinset K ℓ : Set DyadicInterval) DyadicInterval.toSet :=
  fun _ hI _ hJ hne ↦ disjoint_of_level_eq_ne
    ((mem_subLevelFinset.mp hI).1.trans (mem_subLevelFinset.mp hJ).1.symm) hne

/-- Cardinality `2 ^ (ℓ - K.level).toNat` of `subLevelFinset K ℓ` when `K.level ≤ ℓ`. -/
theorem card_subLevelFinset {K : DyadicInterval} {ℓ : ℤ} (hK : K.level ≤ ℓ) :
    (subLevelFinset K ℓ).card = 2 ^ (ℓ - K.level).toNat := by
  simp [subLevelFinset, hK]

/-- The level-`ℓ` dyadic subintervals `subLevelFinset K ℓ` cover `K.toSet` when `K.level ≤ ℓ`. -/
theorem biUnion_subLevelFinset {K : DyadicInterval} {ℓ : ℤ} (hK : K.level ≤ ℓ) :
    ⋃ I ∈ subLevelFinset K ℓ, I.toSet = K.toSet := by
  ext x
  simp only [Set.mem_iUnion, exists_prop, mem_subLevelFinset]
  refine ⟨fun ⟨_, ⟨_, hsub⟩, hxI⟩ ↦ hsub hxI, fun hxK ↦ ?_⟩
  let I := containing ℓ x
  have hxI : x ∈ I.toSet := mem_containing ℓ x
  have hKI : K.level ≤ I.level := hK
  rcases dyadicInterval1D_subset_or_disjoint hKI with hsub | hdisj
  · exact ⟨I, ⟨rfl, hsub⟩, hxI⟩
  · exact (Set.disjoint_left.mp hdisj hxI hxK).elim

theorem sum_length_subLevelFinset {K : DyadicInterval} {ℓ : ℤ} (hK : K.level ≤ ℓ) :
    ∑ I ∈ subLevelFinset K ℓ, I.length = K.length := by
  rw [Finset.sum_congr rfl fun I hI ↦ by rw [length_def, (mem_subLevelFinset.mp hI).1],
    Finset.sum_const, card_subLevelFinset hK, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (sub_nonneg.mpr hK), length_def]
  congr 1; ring

/-- Additivity of Bochner set integrals over the generation-`ℓ` partition `subLevelFinset K ℓ` of
`K : DyadicInterval`. -/
theorem setIntegral_eq_sum_subLevelFinset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : DyadicInterval} {ℓ : ℤ} (hK : K.level ≤ ℓ) {g : ℝ → E}
    (hg : IntegrableOn g K.toSet volume) :
    ∫ x in K.toSet, g x ∂volume =
      ∑ I ∈ subLevelFinset K ℓ, ∫ x in I.toSet, g x ∂volume := by
  conv_lhs => rw [← biUnion_subLevelFinset hK]
  exact integral_biUnion_finset (subLevelFinset K ℓ) (fun I _ ↦ I.measurableSet_toSet)
    (pairwiseDisjoint_subLevelFinset K ℓ)
    (fun I hI ↦ hg.mono_set (mem_subLevelFinset.mp hI).2)

/-! ### Section 3: Geometric Scale Sum and PSD Matrix Series Testing -/

private lemma finset_sum_zpow_neg_abs_sub_two_le_one (s : Finset ℤ) :
    ∑ ℓ ∈ s, (2 : ℝ) ^ (-|ℓ| - 2) ≤ 1 := by
  classical
  set N : ℕ := s.sup Int.natAbs
  have hsub : s ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := fun ℓ hℓ ↦ by
    have habs : |ℓ| ≤ (N : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast Finset.le_sup (f := Int.natAbs) hℓ
    exact Finset.mem_Icc.mpr (abs_le.mp habs)
  have hgeom : ∑ k ∈ Finset.range (N + 1), ((2 : ℝ)⁻¹) ^ k ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1), div_le_iff_of_neg (by norm_num)]
    have hnn : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (N + 1) := by positivity
    linarith
  have hpos_sum : ∑ k ∈ Finset.range (N + 1), (2 : ℝ) ^ (-|((k : ℕ) : ℤ)| - 2) ≤ 1 / 2 := by
    have hEq : ∑ k ∈ Finset.range (N + 1), (2 : ℝ) ^ (-|((k : ℕ) : ℤ)| - 2) =
        (1 / 4 : ℝ) * ∑ k ∈ Finset.range (N + 1), ((2 : ℝ)⁻¹) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [abs_of_nonneg (Int.natCast_nonneg k), show -(k : ℤ) - 2 = (-2 : ℤ) + -(k : ℤ) by ring,
        zpow_add₀ two_ne_zero, show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num,
        zpow_neg, zpow_natCast, inv_pow]
    linarith
  have hneg_sum : ∑ k ∈ Finset.range N, (2 : ℝ) ^ (-|(-((k : ℤ) + 1))| - 2) ≤ 1 / 4 := by
    have hsubN : Finset.range N ⊆ Finset.range (N + 1) := Finset.range_mono (Nat.le_succ N)
    have hEq : ∑ k ∈ Finset.range N, (2 : ℝ) ^ (-|(-((k : ℤ) + 1))| - 2) =
        (1 / 8 : ℝ) * ∑ k ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hnn : (0 : ℤ) ≤ (k : ℤ) + 1 := by omega
      rw [abs_neg, abs_of_nonneg hnn, show -((k : ℤ) + 1) - 2 = (-3 : ℤ) + -(k : ℤ) by ring,
        zpow_add₀ two_ne_zero, show (2 : ℝ) ^ (-3 : ℤ) = 1 / 8 by norm_num,
        zpow_neg, zpow_natCast, inv_pow]
    have hleN : ∑ k ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ k ≤ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsubN fun _ _ _ ↦ by positivity).trans hgeom
    linarith
  let P : Finset ℤ := (Finset.range (N + 1)).map ⟨Nat.cast, Nat.cast_injective⟩
  let M : Finset ℤ := (Finset.range N).map
    ⟨fun k : ℕ ↦ -((k : ℤ) + 1), fun _ _ h ↦ by dsimp only at h; omega⟩
  have hdisj : Disjoint P M := Finset.disjoint_left.mpr fun z hzP hzM ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hzP
    obtain ⟨b, _, hEq⟩ := Finset.mem_map.mp hzM
    change -((b : ℤ) + 1) = (a : ℤ) at hEq; omega
  have hIcc_sub : Finset.Icc (-(N : ℤ)) (N : ℤ) ⊆ P ∪ M := fun z hz ↦ by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hz
    by_cases hz0 : 0 ≤ z
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨z.toNat,
        Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hz0⟩)
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨(-z - 1).toNat,
        Finset.mem_range.mpr (by omega), by
          change -(((-z - 1).toNat : ℤ) + 1) = z
          rw [Int.toNat_of_nonneg (by omega)]; ring⟩)
  calc ∑ ℓ ∈ s, (2 : ℝ) ^ (-|ℓ| - 2)
      ≤ ∑ ℓ ∈ P ∪ M, (2 : ℝ) ^ (-|ℓ| - 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (hsub.trans hIcc_sub) fun _ _ _ ↦ by positivity
    _ = (∑ ℓ ∈ P, (2 : ℝ) ^ (-|ℓ| - 2)) + ∑ ℓ ∈ M, (2 : ℝ) ^ (-|ℓ| - 2) :=
        Finset.sum_union hdisj
    _ = (∑ k ∈ Finset.range (N + 1), (2 : ℝ) ^ (-|((k : ℕ) : ℤ)| - 2)) +
          ∑ k ∈ Finset.range N, (2 : ℝ) ^ (-|(-((k : ℤ) + 1))| - 2) := by
        rw [Finset.sum_map, Finset.sum_map]; rfl
    _ ≤ 1 / 2 + 1 / 4 := add_le_add hpos_sum hneg_sum
    _ ≤ 1 := by norm_num

/-- Summability of the two-sided dyadic geometric weight `ℓ ↦ 2 ^ (-|ℓ| - 2)` over `ℤ`. -/
theorem summable_zpow_neg_abs_sub_two :
    Summable fun ℓ : ℤ ↦ (2 : ℝ) ^ (-|ℓ| - 2) :=
  summable_of_sum_le (fun _ ↦ by positivity) finset_sum_zpow_neg_abs_sub_two_le_one

/-- Explicit upper bound `∑' ℓ : ℤ, 2 ^ (-|ℓ| - 2) ≤ 1` (in fact `= 3 / 4`). -/
theorem tsum_zpow_neg_abs_sub_two_le_one :
    ∑' ℓ : ℤ, (2 : ℝ) ^ (-|ℓ| - 2) ≤ 1 :=
  summable_zpow_neg_abs_sub_two.tsum_le_of_sum_le finset_sum_zpow_neg_abs_sub_two_le_one

private noncomputable def quadFormCLM {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun M ↦ inner ℝ v (M.toEuclideanLin v)
    map_add' := fun _ _ ↦ by simp [inner_add_right]
    map_smul' := fun _ _ ↦ by simp [inner_smul_right] }

private lemma cstar_norm_one_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 :=
  Matrix.cstar_norm_def (1 : Matrix ι ι ℝ) ▸
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp

/-- Trace-diagonal bound `‖M‖ ≤ ∑ j, ⟪e_j, M e_j⟫` for a positive-semidefinite real matrix `M`. -/
theorem _root_.Matrix.l2_opNorm_le_sum_diag_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    ‖M‖ ≤ ∑ j : ι, ⟪EuclideanSpace.single j (1 : ℝ),
      M.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))⟫_ℝ := by
  let e : ι → EuclideanSpace ℝ ι := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  let tr : ℝ := ∑ j : ι, ⟪e j, M.toEuclideanLin (e j)⟫_ℝ
  have htr_nn : 0 ≤ tr := Finset.sum_nonneg fun j _ ↦
    (Matrix.weightedNorm_sq_of_posSemidef hM (e j)).symm ▸ sq_nonneg _
  have hle : M ≤ tr • 1 := (Matrix.le_smul_one_iff_forall_weightedNorm_sq_le hM).mpr fun x ↦ by
    have htri : ‖(CFC.sqrt M).toEuclideanLin x‖ ≤
        ∑ j : ι, |x j| * ‖(CFC.sqrt M).toEuclideanLin (e j)‖ := by
      conv_lhs => rw [show x = ∑ j : ι, x j • e j by ext i; simp [e, Pi.single_apply], map_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [map_smul, norm_smul, Real.norm_eq_abs])
    rw [Matrix.weightedNorm_eq_norm_sqrt hM]
    refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans_eq ?_)
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, mul_comm, tr,
      ← Matrix.weightedNorm_sq_of_posSemidef hM, Matrix.weightedNorm_eq_norm_sqrt hM]
  exact (Matrix.l2_opNorm_le_of_le hM hle).trans (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htr_nn]
    exact mul_le_of_le_one_right htr_nn cstar_norm_one_le_one)

/-- If a countable family of positive-semidefinite matrices `(f i)` has all finite partial sums
bounded in Loewner order by `c • C` (`c > 0`, `C.IsHermitian`), then `f` is summable in matrix
norm and `c⁻¹ • ∑' i, f i ≤ C`. -/
theorem posSemidef_tsum_le_of_finset {ι : Type*} {d : ℕ} {c : ℝ} (hc : 0 < c)
    {f : ι → Matrix (Fin d) (Fin d) ℝ} (hf : ∀ i, (f i).PosSemidef)
    {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsHermitian)
    (hle : ∀ s : Finset ι, ∑ i ∈ s, f i ≤ c • C) :
    Summable f ∧ c⁻¹ • ∑' i, f i ≤ C := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  have hcC : (c • C).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hC.eq]
  have hs_psd (s : Finset ι) : (∑ i ∈ s, f i).PosSemidef :=
    Finset.sum_induction f Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero
      fun i _ ↦ hf i
  have hf_sum : Summable f := (summable_sum fun j _ ↦ summable_of_sum_le
    (c := ⟪e j, (c • C).toEuclideanLin (e j)⟫_ℝ)
    (fun i ↦ (Matrix.weightedNorm_sq_of_posSemidef (hf i) (e j)).symm ▸ sq_nonneg _) fun s ↦ by
      simpa only [map_sum, LinearMap.sum_apply, inner_sum] using
        (Matrix.le_iff_forall_inner_toEuclideanLin_le (hs_psd s).isHermitian hcC).mp (hle s)
          (e j)).of_norm_bounded fun i ↦ Matrix.l2_opNorm_le_sum_diag_of_posSemidef (hf i)
  let Hconj : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.conjTranspose
        map_add' := Matrix.conjTranspose_add
        map_smul' := fun _ _ ↦ by simp }
  have htsum_herm : (∑' i, f i).IsHermitian := by
    change Hconj (∑' i, f i) = ∑' i, f i; rw [Hconj.map_tsum hf_sum]
    exact tsum_congr fun i ↦ (hf i).isHermitian.eq
  have htsum_le : ∑' i, f i ≤ c • C :=
    (Matrix.le_iff_forall_inner_toEuclideanLin_le htsum_herm hcC).mpr fun v ↦ by
      change quadFormCLM v (∑' i, f i) ≤ quadFormCLM v (c • C)
      rw [(quadFormCLM v).map_tsum hf_sum]
      refine ((quadFormCLM v).summable hf_sum).tsum_le_of_sum_le fun s ↦ ?_
      rw [← map_sum (quadFormCLM v)]
      exact (Matrix.le_iff_forall_inner_toEuclideanLin_le (hs_psd s).isHermitian hcC).mp (hle s) v
  have hfin : c⁻¹ • ∑' i, f i ≤ c⁻¹ • (c • C) :=
    Matrix.le_iff.mpr (smul_sub c⁻¹ (c • C) (∑' i, f i) ▸
      (Matrix.le_iff.mp htsum_le).smul (inv_nonneg.mpr hc.le))
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hfin
  exact ⟨hf_sum, hfin⟩

/-- Specialization of `posSemidef_tsum_le_of_finset` to Carleson testing sums over `{I ⊆ K}`. -/
theorem posSemidef_testing_of_finset {d : ℕ} (K : DyadicInterval)
    {f : {I : DyadicInterval // I.toSet ⊆ K.toSet} → Matrix (Fin d) (Fin d) ℝ}
    (hf : ∀ i, (f i).PosSemidef) {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsHermitian)
    (hle : ∀ s : Finset {I : DyadicInterval // I.toSet ⊆ K.toSet}, ∑ i ∈ s, f i ≤ K.length • C) :
    Summable f ∧ K.length⁻¹ • ∑' i, f i ≤ C :=
  posSemidef_tsum_le_of_finset K.length_pos hf hC hle

/-- Nontrivial witness (under standard Lean axioms) for `DyadicInterval`: `[0, 1)` embeds from
  `UnitDyadic.root`,
`[-1, 0)` does not lie in `[0, 1)`, `[0, 2)` strictly contains `[0, 1)`, and `[-1, 0)` is disjoint
from `[0, 1)`. -/
theorem dyadicInterval_witness :
    Nontrivial DyadicInterval ∧
      unit.toSet = Set.Ico (0 : ℝ) 1 ∧
      Set.Ico (0 : ℝ) 1 ⊆ (⟨-1, 0⟩ : DyadicInterval).toSet ∧
      ¬ (⟨-1, 0⟩ : DyadicInterval).toSet ⊆ Set.Ico (0 : ℝ) 1 ∧
      Disjoint (⟨0, -1⟩ : DyadicInterval).toSet (Set.Ico (0 : ℝ) 1) := by
  refine ⟨inferInstance, toSet_unit, ?_, ?_, ?_⟩
  · intro x hx
    rw [mem_toSet, leftEndpoint_def, rightEndpoint_def, length_def]
    norm_num at hx ⊢; constructor <;> linarith [hx.1, hx.2]
  · intro hsub
    have hmem : (1 : ℝ) ∈ (⟨-1, 0⟩ : DyadicInterval).toSet := by
      rw [mem_toSet, leftEndpoint_def, rightEndpoint_def, length_def]; norm_num
    linarith [(Set.mem_Ico.mp (hsub hmem)).2]
  · rw [Set.disjoint_left]
    intro x hx1 hx2
    rw [mem_toSet, leftEndpoint_def, rightEndpoint_def, length_def] at hx1
    norm_num at hx1 hx2; linarith

end DyadicInterval

theorem MemMatrixWeightedL2.memMatrixWeightedL2On {d : ℕ} {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : MemMatrixWeightedL2 W f) (s : Set ℝ) :
    MemMatrixWeightedL2On s W f :=
  ⟨hf.1, lt_of_le_of_lt (by
    rw [matrixWeightedL2ENormSqOn_def, matrixWeightedL2ENormSq_def, matrixWeightedL2ENormSqOn_def]
    exact lintegral_mono_set (Set.subset_univ s)) hf.2⟩

/-- Cauchy–Schwarz integrability bridge: if `W` is a matrix weight on `s` (`W ∈ L^1(s)`) and
`f ∈ L^2_W(s)`, then `x ↦ (W x).toEuclideanLin (f x)` is Bochner-integrable on `s`. -/
theorem IsMatrixWeightOn.integrableOn_toEuclideanLin_of_memMatrixWeightedL2On {d : ℕ} {s : Set ℝ}
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hW : IsMatrixWeightOn s W) (hf : MemMatrixWeightedL2On s W f) :
    IntegrableOn (fun x ↦ (W x).toEuclideanLin (f x)) s volume := by
  have hmeas : Measurable fun x ↦ (W x).toEuclideanLin (f x) := by
    simpa only [Matrix.toEuclideanCLM_apply, Function.comp_def] using
      Matrix.continuous_uncurry_toEuclideanCLM.measurable.comp (hW.1.prodMk hf.1)
  have hw_meas : Measurable fun x ↦ Matrix.weightedNorm (W x) (f x) ^ 2 :=
    (Matrix.measurable_weightedNorm hW.1 hf.1).pow_const 2
  have hw_int : IntegrableOn (fun x ↦ Matrix.weightedNorm (W x) (f x) ^ 2) s volume :=
    ⟨hw_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr hf.2⟩
  have hdom : IntegrableOn (fun x ↦ (2 : ℝ)⁻¹ * (‖W x‖ + Matrix.weightedNorm (W x) (f x) ^ 2))
      s volume := (hW.2.1.norm.add hw_int).const_mul (2 : ℝ)⁻¹
  have hP_ae : ∀ᵐ x ∂(volume.restrict s), (W x).PosDef := by
    rw [ae_iff]; change (volume.restrict s) (W ⁻¹' {M : Matrix (Fin d) (Fin d) ℝ | M.PosDef})ᶜ = 0
    rw [Measure.restrict_apply (hW.1 TauCeti.measurableSet_setOfPred_posDef).compl]
    exact measure_mono_null (fun x ⟨hxP, hxs⟩ ↦ (hxP (hW.2.2 x hxs)).elim) measure_empty
  refine hdom.mono' hmeas.aestronglyMeasurable (hP_ae.mono fun x hx ↦ ?_)
  have hpsd := hx.posSemidef
  have hcs := Matrix.norm_toEuclideanLin_sq_le_l2_opNorm_mul_weightedNorm_sq hpsd (f x)
  have hsq : (2 * ‖(W x).toEuclideanLin (f x)‖) ^ 2 ≤
      (‖W x‖ + Matrix.weightedNorm (W x) (f x) ^ 2) ^ 2 := by
    calc (2 * ‖(W x).toEuclideanLin (f x)‖) ^ 2
        = 4 * ‖(W x).toEuclideanLin (f x)‖ ^ 2 := by ring
      _ ≤ 4 * (‖W x‖ * Matrix.weightedNorm (W x) (f x) ^ 2) := by linarith
      _ ≤ (‖W x‖ + Matrix.weightedNorm (W x) (f x) ^ 2) ^ 2 := by
          nlinarith [sq_nonneg (‖W x‖ - Matrix.weightedNorm (W x) (f x) ^ 2)]
  have hle : 2 * ‖(W x).toEuclideanLin (f x)‖ ≤ ‖W x‖ + Matrix.weightedNorm (W x) (f x) ^ 2 := by
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at habs
  linarith

/-- Global matrix weights make `x ↦ (W x).toEuclideanLin (f x)` integrable on every half-open
interval `[a, b)` whenever `f ∈ L^2_W(ℝ)`. -/
theorem IsMatrixWeight.integrableOn_Ico_toEuclideanLin {d : ℕ} {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hW : IsMatrixWeight W) (hf : MemMatrixWeightedL2 W f)
    (a b : ℝ) : IntegrableOn (fun x ↦ (W x).toEuclideanLin (f x)) (Set.Ico a b) volume :=
  (hW.isMatrixWeightOn_Ico a b).integrableOn_toEuclideanLin_of_memMatrixWeightedL2On
    (hf.memMatrixWeightedL2On _)

/-- Global matrix weights make `x ↦ (W x).toEuclideanLin (f x)` integrable on every 1D dyadic
interval whenever `f ∈ L^2_W(ℝ)`. -/
theorem IsMatrixWeight.integrableOn_dyadicInterval1D_toEuclideanLin {d : ℕ}
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hW : IsMatrixWeight W) (hf : MemMatrixWeightedL2 W f) (ℓ a : ℤ) :
    IntegrableOn (fun x ↦ (W x).toEuclideanLin (f x)) (dyadicInterval1D ℓ a) volume :=
  dyadicInterval1D_def ℓ a ▸ hW.integrableOn_Ico_toEuclideanLin hf _ _

theorem IsMatrixWeight.isMatrixWeightOn_dyadicInterval1D {d : ℕ} {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsMatrixWeight W) (ℓ a : ℤ) : IsMatrixWeightOn (dyadicInterval1D ℓ a) W :=
  dyadicInterval1D_def ℓ a ▸ hW.isMatrixWeightOn_Ico _ _

/-- Global matrix weights restrict to matrix weights on every `I : DyadicInterval`. -/
theorem IsMatrixWeight.isMatrixWeightOn_dyadicInterval {d : ℕ} {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsMatrixWeight W) (I : DyadicInterval) : IsMatrixWeightOn I.toSet W :=
  I.toSet_def ▸ hW.isMatrixWeightOn_dyadicInterval1D I.level I.idx

/-- Global matrix weights make `x ↦ (W x).toEuclideanLin (f x)` integrable on every
`I : DyadicInterval` whenever `f ∈ L^2_W(ℝ)`. -/
theorem IsMatrixWeight.integrableOn_dyadicInterval_toEuclideanLin {d : ℕ}
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hW : IsMatrixWeight W) (hf : MemMatrixWeightedL2 W f) (I : DyadicInterval) :
    IntegrableOn (fun x ↦ (W x).toEuclideanLin (f x)) I.toSet volume :=
  I.toSet_def ▸ hW.integrableOn_dyadicInterval1D_toEuclideanLin hf I.level I.idx

end MeasureTheory
