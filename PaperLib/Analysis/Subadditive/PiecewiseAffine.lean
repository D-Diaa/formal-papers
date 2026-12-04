module

public import Mathlib.Analysis.Subadditive
public import TauCeti.Analysis.Convex.Sequence.Interpolation
public import TauCeti.Topology.PL.Map

import PaperLib.Topology.PL.Interval

/-!
# Knot Sets, Piecewise Affine Profiles, and Uniform-Grid Interpolation

Unbounded locally finite knot sets and adjacent breakpoint intervals on `ℝ`, globally defined
one-dimensional piecewise affine functions with explicit breakpoint sets, equivalence with
`TauCeti.IsPLOn` on `ℝ` and `TauCeti.IsPiecewiseAffineOn` on compact intervals, and uniform-grid
secant affine interpolation of two-sided discrete profiles `u : ℤ → ℝ` preserving piecewise
affineness, periodicity, subadditivity, reflection symmetry, and uniform oscillation bounds.

## Main declarations

- `Subadditive.IsKnotSet`, `Subadditive.IsAdjacentPair`, `Subadditive.isKnotSet_periodic_finite`,
  `Subadditive.isKnotSet_zmultiples`, `Subadditive.IsKnotSet.exists_isAdjacentPair_mem_Ico`,
  `Subadditive.IsAdjacentPair.eq_of_mem_Ico`,
  `Subadditive.IsKnotSet.existsUnique_isAdjacentPair_mem_Ico`,
  `Subadditive.IsKnotSet.finite_adjacentPair_inter_isBounded`,
  `Subadditive.periodic_knot_subinterval_of_isAdjacentPair`
- `Subadditive.IsPiecewiseAffineWith`, `Subadditive.IsPiecewiseAffine`,
  `Subadditive.IsPiecewiseAffineWith.of_cover`, `Subadditive.IsPiecewiseAffine.continuous`,
  `Subadditive.IsKnotSet.isPiecewiseAffineWith_iff`, `Subadditive.IsPiecewiseAffineWith.add_union`,
  `Subadditive.IsPiecewiseAffineWith.sub_union`,
  `Subadditive.IsPiecewiseAffineWith.comp_affine`, `Subadditive.IsPiecewiseAffineWith.ite_le`,
  `Subadditive.IsPiecewiseAffineWith.of_periodic_eqOn_Icc`
- `Subadditive.IsPiecewiseAffine.isPLOn_univ`,
  `Subadditive.IsPiecewiseAffine.isPiecewiseAffineOn_Icc`,
  `Subadditive.IsPiecewiseAffine.exists_partition_Icc`,
  `Subadditive.isPiecewiseAffine_iff_isPLOn_univ`
- `Subadditive.gridAffineInterp`, `Subadditive.gridAffineInterp_one_eq_linearInterpolate`,
  `Subadditive.isPiecewiseAffineWith_gridAffineInterp`, `Subadditive.periodic_gridAffineInterp`,
  `Subadditive.subadditive_gridAffineInterp`, `Subadditive.gridAffineInterp_add_reflect_eq`,
  `Subadditive.abs_gridAffineInterp_sample_sub_le`
-/

public section

namespace Subadditive

open Set

section KnotSets

/-- A subset `U ⊆ ℝ` is a knot set if `U ∩ K` is finite for bounded `K ⊆ ℝ` and `U` is unbounded
both above and below. -/
def IsKnotSet (U : Set ℝ) : Prop :=
  (∀ K : Set ℝ, Bornology.IsBounded K → (U ∩ K).Finite) ∧
    (∀ M : ℝ, ∃ u ∈ U, M < u) ∧ ∀ M : ℝ, ∃ u ∈ U, u < M

/-- Definitional equality expanding `IsKnotSet U`. -/
theorem isKnotSet_def (U : Set ℝ) :
    IsKnotSet U = ((∀ K : Set ℝ, Bornology.IsBounded K → (U ∩ K).Finite) ∧
      (∀ M : ℝ, ∃ u ∈ U, M < u) ∧ ∀ M : ℝ, ∃ u ∈ U, u < M) := by rfl

/-- Unfolding equivalence for `IsKnotSet U`: local finiteness on bounded sets and unboundedness
both above and below. -/
@[simp, grind =]
theorem isKnotSet_iff {U : Set ℝ} :
    IsKnotSet U ↔ (∀ K : Set ℝ, Bornology.IsBounded K → (U ∩ K).Finite) ∧
      (∀ M : ℝ, ∃ u ∈ U, M < u) ∧ ∀ M : ℝ, ∃ u ∈ U, u < M := by rfl

/-- Real numbers `a < b` in `U` form an adjacent pair of `U` if `(a, b)` is disjoint from `U`. -/
def IsAdjacentPair (U : Set ℝ) (a b : ℝ) : Prop :=
  a < b ∧ a ∈ U ∧ b ∈ U ∧ Disjoint (Ioo a b) U

/-- Definitional equality expanding `IsAdjacentPair U a b`. -/
theorem isAdjacentPair_def (U : Set ℝ) (a b : ℝ) :
    IsAdjacentPair U a b = (a < b ∧ a ∈ U ∧ b ∈ U ∧ Disjoint (Ioo a b) U) := by rfl

/-- Unfolding equivalence for `IsAdjacentPair U a b`: `a < b`, `a, b ∈ U`, and `(a, b)` is disjoint
from `U`. -/
@[simp, grind =]
theorem isAdjacentPair_iff {U : Set ℝ} {a b : ℝ} :
    IsAdjacentPair U a b ↔ a < b ∧ a ∈ U ∧ b ∈ U ∧ Disjoint (Ioo a b) U := by rfl

/-- The union of two knot sets in `ℝ` is a knot set. -/
theorem IsKnotSet.union {U₁ U₂ : Set ℝ} (h₁ : IsKnotSet U₁) (h₂ : IsKnotSet U₂) :
    IsKnotSet (U₁ ∪ U₂) :=
  ⟨fun K hK ↦ union_inter_distrib_right U₁ U₂ K ▸ (h₁.1 K hK).union (h₂.1 K hK),
    fun M ↦ (h₁.2.1 M).imp fun _ ⟨hu, hM⟩ ↦ ⟨Or.inl hu, hM⟩,
    fun M ↦ (h₁.2.2 M).imp fun _ ⟨hu, hM⟩ ↦ ⟨Or.inl hu, hM⟩⟩

/-- Adjoining a single real point `c` to a knot set `U` yields a knot set. -/
theorem IsKnotSet.insert {U : Set ℝ} (hU : IsKnotSet U) (c : ℝ) : IsKnotSet (insert c U) := by
  refine ⟨fun K hK ↦ ((hU.1 K hK).insert c).subset ?_,
    fun M ↦ (hU.2.1 M).imp fun _ ⟨hu, hM⟩ ↦ ⟨mem_insert_of_mem c hu, hM⟩,
    fun M ↦ (hU.2.2 M).imp fun _ ⟨hu, hM⟩ ↦ ⟨mem_insert_of_mem c hu, hM⟩⟩
  rintro x ⟨rfl | hu, hxK⟩
  · exact mem_insert x _
  · exact mem_insert_of_mem c ⟨hu, hxK⟩

/-- For nonempty finite `F₀ ⊆ ℝ` and `T > 0`, `{u + k * T | u ∈ F₀, k ∈ ℤ}` is a knot set. -/
theorem isKnotSet_periodic_finite {F₀ : Set ℝ} (hfin : F₀.Finite) (hne : F₀.Nonempty) {T : ℝ}
    (hT : 0 < T) : IsKnotSet {x : ℝ | ∃ u ∈ F₀, ∃ k : ℤ, x = u + (k : ℝ) * T} := by
  have hF_sub : F₀ ⊆ Icc (sInf F₀) (sSup F₀) := hfin.isBounded.subset_Icc_sInf_sSup
  rcases hne with ⟨u₀, hu₀⟩
  refine ⟨fun K hK ↦ ?_, fun M ↦ ?_, fun M ↦ ?_⟩
  · rcases K.eq_empty_or_nonempty with rfl | _
    · simp
    · refine ((hfin.prod (finite_Icc ⌊(sInf K - sSup F₀) / T⌋ ⌈(sSup K - sInf F₀) / T⌉)).image
        fun p : ℝ × ℤ ↦ p.1 + (p.2 : ℝ) * T).subset ?_
      rintro x ⟨⟨u, hu, k, rfl⟩, hxK⟩
      have hu_bd := hF_sub hu
      have hx_bd := hK.subset_Icc_sInf_sSup hxK
      exact ⟨(u, k), ⟨hu, Int.cast_le.mp ((Int.floor_le _).trans
        ((div_le_iff₀ hT).mpr (by linarith [hu_bd.2, hx_bd.1]))),
        Int.cast_le.mp (((le_div_iff₀ hT).mpr (by linarith [hu_bd.1, hx_bd.2])).trans
          (Int.le_ceil _))⟩, rfl⟩
  · refine ⟨u₀ + ((⌊(M - u₀) / T⌋ + 1 : ℤ) : ℝ) * T, ⟨u₀, hu₀, ⌊(M - u₀) / T⌋ + 1, rfl⟩, ?_⟩
    push_cast
    linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one ((M - u₀) / T))]
  · refine ⟨u₀ + ((⌈(M - u₀) / T⌉ - 1 : ℤ) : ℝ) * T, ⟨u₀, hu₀, ⌈(M - u₀) / T⌉ - 1, rfl⟩, ?_⟩
    have hceil : (⌈(M - u₀) / T⌉ : ℝ) - 1 < (M - u₀) / T := by
      linarith [Int.ceil_lt_add_one ((M - u₀) / T)]
    push_cast
    linarith [(lt_div_iff₀ hT).mp hceil]

/-- For every step size `δ > 0`, the uniform grid `{i * δ | i ∈ ℤ}` is a knot set in `ℝ`. -/
theorem isKnotSet_range_int_mul {δ : ℝ} (hδ : 0 < δ) :
    IsKnotSet (range fun i : ℤ ↦ (i : ℝ) * δ) := by
  have heq : (range fun i : ℤ ↦ (i : ℝ) * δ) =
      {x : ℝ | ∃ u ∈ ({0} : Set ℝ), ∃ k : ℤ, x = u + (k : ℝ) * δ} := by
    ext x
    simp only [mem_range, mem_ofPred_eq, mem_singleton_iff, exists_eq_left, zero_add]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩
  exact heq ▸ isKnotSet_periodic_finite (finite_singleton 0) (singleton_nonempty 0) hδ

/-- For every `δ > 0`, the additive subgroup `AddSubgroup.zmultiples δ` is a knot set in `ℝ`. -/
theorem isKnotSet_zmultiples {δ : ℝ} (hδ : 0 < δ) :
    IsKnotSet (AddSubgroup.zmultiples δ : Set ℝ) := by
  have heq : (AddSubgroup.zmultiples δ : Set ℝ) = range fun i : ℤ ↦ (i : ℝ) * δ := by
    ext x; simp only [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, mem_range, zsmul_eq_mul]
  exact heq ▸ isKnotSet_range_int_mul hδ

/-- The integer lattice `ℤ ⊆ ℝ` is a knot set. -/
theorem isKnotSet_range_int : IsKnotSet (range (Int.cast : ℤ → ℝ)) := by
  simpa only [mul_one] using isKnotSet_range_int_mul zero_lt_one

/-- Non-tautology witness: `[0, 1] ⊆ ℝ` is not a knot set. -/
theorem not_isKnotSet_Icc : ¬ IsKnotSet (Icc (0 : ℝ) 1) := by
  rintro ⟨-, h_up, -⟩; rcases h_up 1 with ⟨u, hu, hlt⟩; linarith [hu.2]

/-- Non-tautology witness: `∅ ⊆ ℝ` is not a knot set. -/
theorem not_isKnotSet_empty : ¬ IsKnotSet ∅ := by
  rintro ⟨-, h_up, -⟩; rcases h_up 0 with ⟨_, hu, -⟩; exact hu

/-- Non-vacuity witness: `0 < 1` form an adjacent pair of `ℤ ⊆ ℝ`. -/
theorem isAdjacentPair_zero_one_range_int : IsAdjacentPair (range (Int.cast : ℤ → ℝ)) 0 1 := by
  refine ⟨zero_lt_one, ⟨0, Int.cast_zero⟩, ⟨1, Int.cast_one⟩, disjoint_left.mpr ?_⟩
  rintro x ⟨hx0, hx1⟩ ⟨k, rfl⟩
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hx0
  have hk1 : k < (1 : ℤ) := by exact_mod_cast hx1
  omega

/-- Non-tautology witness: `0 < 2` do not form an adjacent pair of `ℤ ⊆ ℝ`. -/
theorem not_isAdjacentPair_zero_two_range_int :
    ¬ IsAdjacentPair (range (Int.cast : ℤ → ℝ)) 0 2 :=
  fun h ↦ disjoint_left.mp h.2.2.2 ⟨zero_lt_one, by norm_num⟩ ⟨1, Int.cast_one⟩

/-- Every real number `x` belongs to `[a, b)` for some adjacent pair `(a, b)` of a knot set `U`. -/
theorem IsKnotSet.exists_isAdjacentPair_mem_Ico {U : Set ℝ} (hU : IsKnotSet U) (x : ℝ) :
    ∃ a b : ℝ, IsAdjacentPair U a b ∧ x ∈ Ico a b := by
  rcases hU.2.2 x with ⟨u₀, hu₀U, hu₀x⟩
  rcases hU.2.1 x with ⟨u₁, hu₁U, hxu₁⟩
  have hL : ({u : ℝ | u ∈ U ∧ u₀ ≤ u ∧ u ≤ x}).Finite :=
    (hU.1 (Icc u₀ x) (Metric.isBounded_Icc u₀ x)).subset fun u hu ↦ ⟨hu.1, hu.2.1, hu.2.2⟩
  have hR : ({u : ℝ | u ∈ U ∧ x < u ∧ u ≤ u₁}).Finite :=
    (hU.1 (Icc x u₁) (Metric.isBounded_Icc x u₁)).subset fun u hu ↦ ⟨hu.1, hu.2.1.le, hu.2.2⟩
  have hL_ne : hL.toFinset.Nonempty := ⟨u₀, hL.mem_toFinset.mpr ⟨hu₀U, le_rfl, hu₀x.le⟩⟩
  have hR_ne : hR.toFinset.Nonempty := ⟨u₁, hR.mem_toFinset.mpr ⟨hu₁U, hxu₁, le_rfl⟩⟩
  have ha := hL.mem_toFinset.mp (Finset.max'_mem _ hL_ne)
  have hb := hR.mem_toFinset.mp (Finset.min'_mem _ hR_ne)
  refine ⟨hL.toFinset.max' hL_ne, hR.toFinset.min' hR_ne,
    ⟨lt_of_le_of_lt ha.2.2 hb.2.1, ha.1, hb.1, disjoint_left.mpr fun z hz hzU ↦ ?_⟩,
    ha.2.2, hb.2.1⟩
  rcases le_or_gt z x with hzx | hxz
  · exact not_lt_of_ge
      (Finset.le_max' _ z (hL.mem_toFinset.mpr ⟨hzU, ha.2.1.trans hz.1.le, hzx⟩)) hz.1
  · exact not_lt_of_ge
      (Finset.min'_le _ z (hR.mem_toFinset.mpr ⟨hzU, hxz, hz.2.le.trans hb.2.2⟩)) hz.2

/-- Two adjacent pairs `(a₁, b₁)` and `(a₂, b₂)` of `U` whose half-open intervals `[a₁, b₁)` and
`[a₂, b₂)` share a point `x` coincide. -/
theorem IsAdjacentPair.eq_of_mem_Ico {U : Set ℝ} {a₁ b₁ a₂ b₂ x : ℝ}
    (h₁ : IsAdjacentPair U a₁ b₁) (h₂ : IsAdjacentPair U a₂ b₂)
    (hx₁ : x ∈ Ico a₁ b₁) (hx₂ : x ∈ Ico a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := le_antisymm
    (le_of_not_gt fun hlt ↦ disjoint_left.mp h₂.2.2.2 ⟨hlt, hx₁.1.trans_lt hx₂.2⟩ h₁.2.1)
    (le_of_not_gt fun hlt ↦ disjoint_left.mp h₁.2.2.2 ⟨hlt, hx₂.1.trans_lt hx₁.2⟩ h₂.2.1)
  refine ⟨ha, le_antisymm ?_ ?_⟩
  · exact le_of_not_gt fun hlt ↦ disjoint_left.mp h₁.2.2.2 ⟨ha ▸ h₂.1, hlt⟩ h₂.2.2.1
  · exact le_of_not_gt fun hlt ↦ disjoint_left.mp h₂.2.2.2 ⟨ha.symm ▸ h₁.1, hlt⟩ h₁.2.2.1

/-- Every real number `x` belongs to `[p.1, p.2)` for a unique adjacent pair `p` of a knot set
`U`. -/
theorem IsKnotSet.existsUnique_isAdjacentPair_mem_Ico {U : Set ℝ} (hU : IsKnotSet U) (x : ℝ) :
    ∃! p : ℝ × ℝ, IsAdjacentPair U p.1 p.2 ∧ x ∈ Ico p.1 p.2 := by
  rcases hU.exists_isAdjacentPair_mem_Ico x with ⟨a, b, hab, hx⟩
  refine ⟨(a, b), ⟨hab, hx⟩, fun p ⟨hp, hxp⟩ ↦ ?_⟩
  have heq := hp.eq_of_mem_Ico hab hxp hx
  exact Prod.ext heq.1 heq.2

/-- Every real number `x` belongs to `[a, b]` for some adjacent pair `(a, b)` of a knot set `U`. -/
theorem IsKnotSet.exists_isAdjacentPair_mem_Icc {U : Set ℝ} (hU : IsKnotSet U) (x : ℝ) :
    ∃ a b : ℝ, IsAdjacentPair U a b ∧ x ∈ Icc a b := by
  rcases hU.exists_isAdjacentPair_mem_Ico x with ⟨a, b, hab, hx⟩
  exact ⟨a, b, hab, hx.1, hx.2.le⟩

/-- Every knot `u ∈ U` admits an immediate right successor `b ∈ U` forming `(u, b)`. -/
theorem IsKnotSet.exists_isAdjacentPair_left {U : Set ℝ} (hU : IsKnotSet U) {u : ℝ} (hu : u ∈ U) :
    ∃ b : ℝ, IsAdjacentPair U u b := by
  rcases hU.exists_isAdjacentPair_mem_Ico u with ⟨a, b, hab, hau, hub⟩
  have ha_eq : a = u := le_antisymm hau (le_of_not_gt fun hlt ↦
    disjoint_left.mp hab.2.2.2 ⟨hlt, hub⟩ hu)
  exact ⟨b, ha_eq ▸ hab⟩

/-- Given knots `a < b` in `U` and `x ∈ [a, b]`, some adjacent pair `[u₁, u₂] ⊆ [a, b]` contains
`x`. -/
theorem IsKnotSet.exists_isAdjacentPair_subset_Icc {U : Set ℝ} (hU : IsKnotSet U) {a b x : ℝ}
    (hab : a < b) (ha : a ∈ U) (hb : b ∈ U) (hx : x ∈ Icc a b) :
    ∃ u₁ u₂ : ℝ, IsAdjacentPair U u₁ u₂ ∧ x ∈ Icc u₁ u₂ ∧ a ≤ u₁ ∧ u₂ ≤ b := by
  rcases lt_or_eq_of_le hx.2 with hxb | rfl
  · rcases hU.exists_isAdjacentPair_mem_Ico x with ⟨u₁, u₂, hu, hx₁, hx₂⟩
    have hau₁ : a ≤ u₁ := le_of_not_gt fun hlt ↦
      disjoint_left.mp hu.2.2.2 ⟨hlt, hx.1.trans_lt hx₂⟩ ha
    have hu₂b : u₂ ≤ b := le_of_not_gt fun hlt ↦
      disjoint_left.mp hu.2.2.2 ⟨hx₁.trans_lt hxb, hlt⟩ hb
    exact ⟨u₁, u₂, hu, ⟨hx₁, hx₂.le⟩, hau₁, hu₂b⟩
  · have hL : ({u : ℝ | u ∈ U ∧ a ≤ u ∧ u < x}).Finite :=
      (hU.1 (Icc a x) (Metric.isBounded_Icc a x)).subset fun u hu ↦ ⟨hu.1, hu.2.1, hu.2.2.le⟩
    have hL_ne : hL.toFinset.Nonempty := ⟨a, hL.mem_toFinset.mpr ⟨ha, le_rfl, hab⟩⟩
    have hm := hL.mem_toFinset.mp (Finset.max'_mem _ hL_ne)
    refine ⟨hL.toFinset.max' hL_ne, x,
      ⟨hm.2.2, hm.1, hb, disjoint_left.mpr fun z hz hzU ↦
        not_lt_of_ge
          (Finset.le_max' _ z (hL.mem_toFinset.mpr ⟨hzU, hm.2.1.trans hz.1.le, hz.2⟩)) hz.1⟩,
      ⟨hm.2.2.le, le_rfl⟩, hm.2.1, le_rfl⟩

/-- For bounded `K ⊆ ℝ`, only finitely many adjacent pairs `(a, b)` of `U` have `[a, b]` meeting
`K`. -/
theorem IsKnotSet.finite_adjacentPair_inter_isBounded {U : Set ℝ} (hU : IsKnotSet U)
    {K : Set ℝ} (hK : Bornology.IsBounded K) :
    {p : ℝ × ℝ | IsAdjacentPair U p.1 p.2 ∧ (Icc p.1 p.2 ∩ K).Nonempty}.Finite := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · simp
  · rcases hU.2.2 (sInf K) with ⟨u₀, hu₀U, hu₀⟩
    rcases hU.2.1 (sSup K) with ⟨u₁, hu₁U, hu₁⟩
    have hF : (U ∩ Icc u₀ u₁).Finite := hU.1 (Icc u₀ u₁) (Metric.isBounded_Icc u₀ u₁)
    refine (hF.prod hF).subset fun ⟨a, b⟩ ⟨⟨hab, haU, hbU, hdisj⟩, z, hzI, hzK⟩ ↦ ?_
    have hz_bd := hK.subset_Icc_sInf_sSup hzK
    have hu₀a : u₀ ≤ a := le_of_not_gt fun hlt ↦
      disjoint_left.mp hdisj ⟨hlt, lt_of_lt_of_le hu₀ (hz_bd.1.trans hzI.2)⟩ hu₀U
    have hbu₁ : b ≤ u₁ := le_of_not_gt fun hlt ↦
      disjoint_left.mp hdisj ⟨lt_of_le_of_lt (hzI.1.trans hz_bd.2) hu₁, hlt⟩ hu₁U
    exact ⟨⟨haU, hu₀a, hab.le.trans hbu₁⟩, ⟨hbU, hu₀a.trans hab.le, hbu₁⟩⟩

/-- For any locally finite covering `ℝ = ⋃ j, [a j, b j]` with `a j < b j`, `range a ∪ range b` is
a knot set. -/
theorem isKnotSet_range_union_of_cover {ι : Type*} {a b : ι → ℝ} (hab : ∀ j, a j < b j)
    (hcov : (⋃ j, Icc (a j) (b j)) = univ)
    (hfin : ∀ K : Set ℝ, Bornology.IsBounded K → {j : ι | (Icc (a j) (b j) ∩ K).Nonempty}.Finite) :
    IsKnotSet (range a ∪ range b) := by
  refine ⟨fun K hK ↦ (((hfin K hK).image a).union ((hfin K hK).image b)).subset ?_,
    fun M ↦ ?_, fun M ↦ ?_⟩
  · rintro x ⟨⟨j, rfl⟩ | ⟨j, rfl⟩, hxK⟩
    · exact Or.inl ⟨j, ⟨a j, ⟨le_rfl, (hab j).le⟩, hxK⟩, rfl⟩
    · exact Or.inr ⟨j, ⟨b j, ⟨(hab j).le, le_rfl⟩, hxK⟩, rfl⟩
  · rcases mem_iUnion.mp (hcov.symm ▸ mem_univ (M + 1)) with ⟨j, -, hbj⟩
    exact ⟨b j, Or.inr ⟨j, rfl⟩, by linarith⟩
  · rcases mem_iUnion.mp (hcov.symm ▸ mem_univ (M - 1)) with ⟨j, haj, -⟩
    exact ⟨a j, Or.inl ⟨j, rfl⟩, by linarith⟩

private lemma mem_Icc_floor_mul {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    x ∈ Icc ((⌊x / δ⌋ : ℝ) * δ) (((⌊x / δ⌋ : ℝ) + 1) * δ) :=
  ⟨sub_nonneg.mp (Int.sub_floor_div_mul_nonneg x hδ),
    by linarith [Int.sub_floor_div_mul_lt x hδ]⟩

/-- Every adjacent pair `(a, b)` of the `T`-periodic knot extension of `(U ∩ [0, T]) ∪ {0, T}`
(`T > 0`) translates by some `k * T` into `[0, T]` with interior disjoint from `U`. -/
theorem periodic_knot_subinterval_of_isAdjacentPair {T : ℝ} (hT : 0 < T) {U : Set ℝ} {a b : ℝ}
    (hab : IsAdjacentPair
      {x : ℝ | ∃ u ∈ (U ∩ Icc 0 T) ∪ ({0, T} : Set ℝ), ∃ k : ℤ, x = u + (k : ℝ) * T} a b) :
    ∃ k : ℤ, a - (k : ℝ) * T ∈ Icc 0 T ∧ b - (k : ℝ) * T ∈ Icc 0 T ∧
      Disjoint (Ioo (a - (k : ℝ) * T) (b - (k : ℝ) * T)) U := by
  let k : ℤ := ⌊((a + b) / 2) / T⌋
  have hmid := mem_Icc_floor_mul hT ((a + b) / 2)
  have hk_mem : (k : ℝ) * T ∈
      {x : ℝ | ∃ u ∈ (U ∩ Icc 0 T) ∪ ({0, T} : Set ℝ), ∃ j : ℤ, x = u + (j : ℝ) * T} :=
    ⟨0, Or.inr (Or.inl rfl), k, by ring⟩
  have hk1_mem : ((k : ℝ) + 1) * T ∈
      {x : ℝ | ∃ u ∈ (U ∩ Icc 0 T) ∪ ({0, T} : Set ℝ), ∃ j : ℤ, x = u + (j : ℝ) * T} :=
    ⟨T, Or.inr (Or.inr (mem_singleton T)), k, by ring⟩
  have hka : (k : ℝ) * T ≤ a := le_of_not_gt fun hlt ↦
    disjoint_left.mp hab.2.2.2 ⟨hlt, by linarith [hmid.1, hab.1]⟩ hk_mem
  have hbk : b ≤ ((k : ℝ) + 1) * T := le_of_not_gt fun hlt ↦
    disjoint_left.mp hab.2.2.2 ⟨by linarith [hmid.2, hab.1], hlt⟩ hk1_mem
  refine ⟨k, ⟨by linarith, by linarith [hab.1]⟩, ⟨by linarith [hab.1], by linarith⟩,
    disjoint_left.mpr fun z hz hzU ↦ ?_⟩
  exact disjoint_left.mp hab.2.2.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
    ⟨z, Or.inl ⟨hzU, by linarith [hz.1], by linarith [hz.2]⟩, k, rfl⟩

end KnotSets

section PiecewiseAffine

/-- A function `φ : ℝ → ℝ` is piecewise affine with breakpoints in `B ⊆ ℝ` if `ℝ` is covered by a
locally finite family of nondegenerate closed intervals with endpoints in `B` on which `φ` is
affine. -/
def IsPiecewiseAffineWith (B : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  ∃ (ι : Type) (a b : ι → ℝ),
    (∀ j, a j < b j) ∧ (∀ j, a j ∈ B ∧ b j ∈ B) ∧ (⋃ j, Icc (a j) (b j)) = univ ∧
      (∀ K : Set ℝ, Bornology.IsBounded K → {j : ι | (Icc (a j) (b j) ∩ K).Nonempty}.Finite) ∧
      ∀ j, ∃ m c : ℝ, ∀ x ∈ Icc (a j) (b j), φ x = m * x + c

/-- Definitional equality expanding `IsPiecewiseAffineWith B φ`. -/
theorem isPiecewiseAffineWith_def (B : Set ℝ) (φ : ℝ → ℝ) :
    IsPiecewiseAffineWith B φ = (∃ (ι : Type) (a b : ι → ℝ),
      (∀ j, a j < b j) ∧ (∀ j, a j ∈ B ∧ b j ∈ B) ∧ (⋃ j, Icc (a j) (b j)) = univ ∧
        (∀ K : Set ℝ, Bornology.IsBounded K → {j : ι | (Icc (a j) (b j) ∩ K).Nonempty}.Finite) ∧
        ∀ j, ∃ m c : ℝ, ∀ x ∈ Icc (a j) (b j), φ x = m * x + c) := by rfl

/-- Unfolding equivalence for `IsPiecewiseAffineWith B φ`. -/
@[simp, grind =]
theorem isPiecewiseAffineWith_iff {B : Set ℝ} {φ : ℝ → ℝ} :
    IsPiecewiseAffineWith B φ ↔ ∃ (ι : Type) (a b : ι → ℝ),
      (∀ j, a j < b j) ∧ (∀ j, a j ∈ B ∧ b j ∈ B) ∧ (⋃ j, Icc (a j) (b j)) = univ ∧
        (∀ K : Set ℝ, Bornology.IsBounded K → {j : ι | (Icc (a j) (b j) ∩ K).Nonempty}.Finite) ∧
        ∀ j, ∃ m c : ℝ, ∀ x ∈ Icc (a j) (b j), φ x = m * x + c := by rfl

/-- A function `φ : ℝ → ℝ` is piecewise affine if `IsPiecewiseAffineWith B φ` holds for some
`B ⊆ ℝ`. -/
def IsPiecewiseAffine (φ : ℝ → ℝ) : Prop :=
  ∃ B : Set ℝ, IsPiecewiseAffineWith B φ

/-- Definitional equality expanding `IsPiecewiseAffine φ`. -/
theorem isPiecewiseAffine_def (φ : ℝ → ℝ) :
    IsPiecewiseAffine φ = (∃ B : Set ℝ, IsPiecewiseAffineWith B φ) := by rfl

/-- Unfolding equivalence for `IsPiecewiseAffine φ`: existence of a breakpoint set `B` with
`IsPiecewiseAffineWith B φ`. -/
@[simp, grind =]
theorem isPiecewiseAffine_iff {φ : ℝ → ℝ} :
    IsPiecewiseAffine φ ↔ ∃ B : Set ℝ, IsPiecewiseAffineWith B φ := by rfl

/-- Every function satisfying `IsPiecewiseAffineWith B φ` is piecewise affine. -/
theorem IsPiecewiseAffineWith.isPiecewiseAffine {B : Set ℝ} {φ : ℝ → ℝ}
    (h : IsPiecewiseAffineWith B φ) : IsPiecewiseAffine φ :=
  ⟨B, h⟩

/-- Enlarging the breakpoint set `B₁ ⊆ B₂` preserves `IsPiecewiseAffineWith`. -/
theorem IsPiecewiseAffineWith.mono {B₁ B₂ : Set ℝ} {φ : ℝ → ℝ} (hsub : B₁ ⊆ B₂)
    (h : IsPiecewiseAffineWith B₁ φ) : IsPiecewiseAffineWith B₂ φ :=
  let ⟨ι, a, b, hab, hB, hcov, hfin, haff⟩ := h
  ⟨ι, a, b, hab, fun j ↦ ⟨hsub (hB j).1, hsub (hB j).2⟩, hcov, hfin, haff⟩

/-- Every piecewise affine function `φ : ℝ → ℝ` is continuous. -/
theorem IsPiecewiseAffine.continuous {φ : ℝ → ℝ} (h : IsPiecewiseAffine φ) : Continuous φ := by
  rcases h with ⟨_, ι, a, b, -, -, hcov, hfin, haff⟩
  have hlf : LocallyFinite fun j ↦ Icc (a j) (b j) := fun x ↦
    ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
      hfin _ (Metric.isBounded_Ioo (x - 1) (x + 1))⟩
  refine hlf.continuous hcov (fun _ ↦ isClosed_Icc) fun j ↦ ?_
  rcases haff j with ⟨m, c, hmc⟩
  exact ((continuous_const.mul continuous_id).add continuous_const).continuousOn.congr
    fun x hx ↦ hmc x hx

private lemma subset_Icc_of_mid_mem_of_disjoint {x y u v : ℝ} {B : Set ℝ}
    (hmid : (x + y) / 2 ∈ Icc u v) (hdisj : Disjoint (Ioo x y) B) (hu : u ∈ B) (hv : v ∈ B) :
    Icc x y ⊆ Icc u v :=
  Icc_subset_Icc
    (le_of_not_gt fun hlt ↦ disjoint_left.mp hdisj ⟨hlt, by linarith [hmid.1]⟩ hu)
    (le_of_not_gt fun hlt ↦ disjoint_left.mp hdisj ⟨by linarith [hmid.2], hlt⟩ hv)

/-- If `φ` satisfies `IsPiecewiseAffineWith B φ` and `x ≤ y` has `(x, y)` disjoint from `B`, then
`φ` is affine on `[x, y]`. -/
theorem IsPiecewiseAffineWith.exists_affine_on_Icc_of_disjoint_Ioo {B : Set ℝ} {φ : ℝ → ℝ}
    (h : IsPiecewiseAffineWith B φ) {x y : ℝ} (hxy : x ≤ y) (hdisj : Disjoint (Ioo x y) B) :
    ∃ m c : ℝ, ∀ r ∈ Icc x y, φ r = m * r + c := by
  rcases eq_or_lt_of_le hxy with rfl | _
  · refine ⟨0, φ x, fun r hr ↦ ?_⟩
    obtain rfl : r = x := le_antisymm hr.2 hr.1
    ring
  · rcases h with ⟨ι, a, b, -, hB, hcov, -, haff⟩
    rcases mem_iUnion.mp (hcov.symm ▸ mem_univ ((x + y) / 2)) with ⟨j, hj⟩
    have hsub := subset_Icc_of_mid_mem_of_disjoint hj hdisj (hB j).1 (hB j).2
    exact (haff j).imp fun m hm ↦ hm.imp fun c hmc r hr ↦ hmc r (hsub hr)

/-- Every `IsPiecewiseAffineWith B φ` admits a knot-set refinement `B' ⊆ B`. -/
theorem IsPiecewiseAffineWith.exists_isKnotSet_subset {B : Set ℝ} {φ : ℝ → ℝ}
    (h : IsPiecewiseAffineWith B φ) :
    ∃ B' : Set ℝ, B' ⊆ B ∧ IsKnotSet B' ∧ IsPiecewiseAffineWith B' φ := by
  rcases h with ⟨ι, a, b, hab, hB, hcov, hfin, haff⟩
  exact ⟨range a ∪ range b,
    fun _ hx ↦ hx.elim (fun ⟨j, hj⟩ ↦ hj ▸ (hB j).1) (fun ⟨j, hj⟩ ↦ hj ▸ (hB j).2),
    isKnotSet_range_union_of_cover hab hcov hfin,
    ι, a, b, hab, fun j ↦ ⟨Or.inl ⟨j, rfl⟩, Or.inr ⟨j, rfl⟩⟩, hcov, hfin, haff⟩

/-- On a knot set `U`, `IsPiecewiseAffineWith U φ` holds iff `φ` is affine on `[a, b]` for every
adjacent pair `(a, b)` of `U`. -/
theorem IsKnotSet.isPiecewiseAffineWith_iff {U : Set ℝ} (hU : IsKnotSet U) {φ : ℝ → ℝ} :
    IsPiecewiseAffineWith U φ ↔
      ∀ a b : ℝ, IsAdjacentPair U a b → ∃ m c : ℝ, ∀ x ∈ Icc a b, φ x = m * x + c := by
  refine ⟨fun h a b hab ↦ h.exists_affine_on_Icc_of_disjoint_Ioo hab.1.le hab.2.2.2, fun h ↦ ?_⟩
  let ι : Type := {p : ℝ × ℝ // IsAdjacentPair U p.1 p.2}
  refine ⟨ι, fun p ↦ p.1.1, fun p ↦ p.1.2, fun p ↦ p.2.1, fun p ↦ ⟨p.2.2.1, p.2.2.2.1⟩, ?_,
    fun K hK ↦ ((hU.finite_adjacentPair_inter_isBounded hK).preimage
      Subtype.val_injective.injOn).subset fun p hp ↦ ⟨p.2, hp⟩, fun p ↦ h p.1.1 p.1.2 p.2⟩
  refine eq_univ_iff_forall.mpr fun x ↦ ?_
  rcases hU.exists_isAdjacentPair_mem_Icc x with ⟨a, b, hab, hx⟩
  exact mem_iUnion.mpr ⟨⟨(a, b), hab⟩, hx⟩

/-- Universe-polymorphic constructor for `IsPiecewiseAffineWith` from a cover indexed by
`ι : Type*`. -/
theorem IsPiecewiseAffineWith.of_cover {ι : Type*} {B : Set ℝ} {φ : ℝ → ℝ} {a b : ι → ℝ}
    (hab : ∀ j, a j < b j) (hB : ∀ j, a j ∈ B ∧ b j ∈ B) (hcov : (⋃ j, Icc (a j) (b j)) = univ)
    (hfin : ∀ K : Set ℝ, Bornology.IsBounded K → {j : ι | (Icc (a j) (b j) ∩ K).Nonempty}.Finite)
    (haff : ∀ j, ∃ m c : ℝ, ∀ x ∈ Icc (a j) (b j), φ x = m * x + c) :
    IsPiecewiseAffineWith B φ := by
  have hU := isKnotSet_range_union_of_cover hab hcov hfin
  have hUB : range a ∪ range b ⊆ B :=
    fun _ hx ↦ hx.elim (fun ⟨j, hj⟩ ↦ hj ▸ (hB j).1) (fun ⟨j, hj⟩ ↦ hj ▸ (hB j).2)
  refine IsPiecewiseAffineWith.mono hUB (hU.isPiecewiseAffineWith_iff.mpr fun u₁ u₂ hu ↦ ?_)
  rcases mem_iUnion.mp (hcov.symm ▸ mem_univ ((u₁ + u₂) / 2)) with ⟨j, hj⟩
  have hsub := subset_Icc_of_mid_mem_of_disjoint hj hu.2.2.2 (Or.inl ⟨j, rfl⟩) (Or.inr ⟨j, rfl⟩)
  exact (haff j).imp fun m hm ↦ hm.imp fun c hmc x hx ↦ hmc x (hsub hx)

/-- Every affine function `x ↦ m * x + c` satisfies `IsPiecewiseAffineWith U` on a knot set `U`. -/
theorem IsKnotSet.isPiecewiseAffineWith_affine {U : Set ℝ} (hU : IsKnotSet U) (m c : ℝ) :
    IsPiecewiseAffineWith U (fun x ↦ m * x + c) :=
  hU.isPiecewiseAffineWith_iff.mpr fun _ _ _ ↦ ⟨m, c, fun _ _ ↦ rfl⟩

/-- Every affine function `x ↦ m * x + c` on `ℝ` is piecewise affine. -/
theorem isPiecewiseAffine_affine (m c : ℝ) : IsPiecewiseAffine (fun x ↦ m * x + c) :=
  ⟨_, isKnotSet_range_int.isPiecewiseAffineWith_affine m c⟩

/-- Multiplying by a real scalar `r` preserves `IsPiecewiseAffineWith` on `B`. -/
theorem IsPiecewiseAffineWith.smul {B : Set ℝ} {φ : ℝ → ℝ} (r : ℝ)
    (h : IsPiecewiseAffineWith B φ) : IsPiecewiseAffineWith B (r • φ) := by
  rcases h with ⟨ι, a, b, hab, hB, hcov, hfin, haff⟩
  refine ⟨ι, a, b, hab, hB, hcov, hfin, fun j ↦ ?_⟩
  rcases haff j with ⟨m, c, hmc⟩
  refine ⟨r * m, r * c, fun x hx ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hmc x hx]
  ring

/-- Multiplying a piecewise affine function by a real scalar yields a piecewise affine function. -/
theorem IsPiecewiseAffine.smul {φ : ℝ → ℝ} (r : ℝ) (h : IsPiecewiseAffine φ) :
    IsPiecewiseAffine (r • φ) :=
  let ⟨B, hB⟩ := h; ⟨B, hB.smul r⟩

/-- Negating a function preserves `IsPiecewiseAffineWith` on `B`. -/
theorem IsPiecewiseAffineWith.neg {B : Set ℝ} {φ : ℝ → ℝ}
    (h : IsPiecewiseAffineWith B φ) : IsPiecewiseAffineWith B (-φ) :=
  neg_one_smul ℝ φ ▸ h.smul (-1)

/-- Negating a piecewise affine function yields a piecewise affine function. -/
theorem IsPiecewiseAffine.neg {φ : ℝ → ℝ} (h : IsPiecewiseAffine φ) : IsPiecewiseAffine (-φ) :=
  let ⟨B, hB⟩ := h; ⟨B, hB.neg⟩

/-- The sum of functions piecewise affine on `B₁` and `B₂` has breakpoints in `B₁ ∪ B₂`. -/
theorem IsPiecewiseAffineWith.add_union {B₁ B₂ : Set ℝ} {φ ψ : ℝ → ℝ}
    (hφ : IsPiecewiseAffineWith B₁ φ) (hψ : IsPiecewiseAffineWith B₂ ψ) :
    IsPiecewiseAffineWith (B₁ ∪ B₂) (φ + ψ) := by
  rcases hφ.exists_isKnotSet_subset with ⟨U₁, hU₁B, hU₁, hφ'⟩
  rcases hψ.exists_isKnotSet_subset with ⟨U₂, hU₂B, hU₂, hψ'⟩
  refine IsPiecewiseAffineWith.mono (union_subset_union hU₁B hU₂B)
    ((hU₁.union hU₂).isPiecewiseAffineWith_iff.mpr fun a b hab ↦ ?_)
  rcases hφ'.exists_affine_on_Icc_of_disjoint_Ioo hab.1.le
    (hab.2.2.2.mono_right subset_union_left) with ⟨m₁, c₁, h₁⟩
  rcases hψ'.exists_affine_on_Icc_of_disjoint_Ioo hab.1.le
    (hab.2.2.2.mono_right subset_union_right) with ⟨m₂, c₂, h₂⟩
  refine ⟨m₁ + m₂, c₁ + c₂, fun x hx ↦ ?_⟩
  simp only [Pi.add_apply, h₁ x hx, h₂ x hx]
  ring

/-- Addition preserves `IsPiecewiseAffineWith` on a common breakpoint set `B`. -/
theorem IsPiecewiseAffineWith.add {B : Set ℝ} {φ ψ : ℝ → ℝ}
    (hφ : IsPiecewiseAffineWith B φ) (hψ : IsPiecewiseAffineWith B ψ) :
    IsPiecewiseAffineWith B (φ + ψ) := by
  simpa only [union_self] using hφ.add_union hψ

/-- The sum of two piecewise affine functions is piecewise affine. -/
theorem IsPiecewiseAffine.add {φ ψ : ℝ → ℝ} (hφ : IsPiecewiseAffine φ)
    (hψ : IsPiecewiseAffine ψ) : IsPiecewiseAffine (φ + ψ) :=
  let ⟨_, h₁⟩ := hφ; let ⟨_, h₂⟩ := hψ; ⟨_, h₁.add_union h₂⟩

/-- The difference of functions piecewise affine on `B₁` and `B₂` has breakpoints in `B₁ ∪ B₂`. -/
theorem IsPiecewiseAffineWith.sub_union {B₁ B₂ : Set ℝ} {φ ψ : ℝ → ℝ}
    (hφ : IsPiecewiseAffineWith B₁ φ) (hψ : IsPiecewiseAffineWith B₂ ψ) :
    IsPiecewiseAffineWith (B₁ ∪ B₂) (φ - ψ) :=
  sub_eq_add_neg φ ψ ▸ hφ.add_union hψ.neg

/-- Subtraction preserves `IsPiecewiseAffineWith` on a common breakpoint set `B`. -/
theorem IsPiecewiseAffineWith.sub {B : Set ℝ} {φ ψ : ℝ → ℝ}
    (hφ : IsPiecewiseAffineWith B φ) (hψ : IsPiecewiseAffineWith B ψ) :
    IsPiecewiseAffineWith B (φ - ψ) := by
  simpa only [union_self] using hφ.sub_union hψ

/-- The difference of two piecewise affine functions is piecewise affine. -/
theorem IsPiecewiseAffine.sub {φ ψ : ℝ → ℝ} (hφ : IsPiecewiseAffine φ)
    (hψ : IsPiecewiseAffine ψ) : IsPiecewiseAffine (φ - ψ) :=
  sub_eq_add_neg φ ψ ▸ hφ.add hψ.neg

private lemma IsPiecewiseAffineWith.comp_neg {B : Set ℝ} {φ : ℝ → ℝ}
    (h : IsPiecewiseAffineWith B φ) :
    IsPiecewiseAffineWith ((fun x ↦ -x) ⁻¹' B) (fun x ↦ φ (-x)) := by
  rcases h with ⟨ι, a, b, hab, hB, hcov, hfin, haff⟩
  refine ⟨ι, fun j ↦ -b j, fun j ↦ -a j, fun j ↦ neg_lt_neg (hab j),
    fun j ↦ by simp only [mem_preimage, neg_neg]; exact ⟨(hB j).2, (hB j).1⟩,
    eq_univ_iff_forall.mpr fun x ↦ ?_, fun K hK ↦ ?_, fun j ↦ ?_⟩
  · rcases mem_iUnion.mp (hcov.symm ▸ mem_univ (-x)) with ⟨j, hj⟩
    exact mem_iUnion.mpr ⟨j, by linarith [hj.2], by linarith [hj.1]⟩
  · rcases K.eq_empty_or_nonempty with rfl | _
    · simp
    · refine (hfin (Icc (-sSup K) (-sInf K)) (Metric.isBounded_Icc _ _)).subset
        fun j ⟨x, hxI, hxK⟩ ↦ ?_
      have hx_bd := hK.subset_Icc_sInf_sSup hxK
      exact ⟨-x, ⟨by linarith [hxI.2], by linarith [hxI.1]⟩,
        by linarith [hx_bd.2], by linarith [hx_bd.1]⟩
  · rcases haff j with ⟨m, c, hmc⟩
    refine ⟨-m, c, fun x hx ↦ ?_⟩
    dsimp only
    rw [hmc (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
    ring

private lemma IsPiecewiseAffineWith.comp_affine_pos {B : Set ℝ} {φ : ℝ → ℝ}
    (h : IsPiecewiseAffineWith B φ) {α : ℝ} (hα : 0 < α) (d : ℝ) :
    IsPiecewiseAffineWith ((fun x ↦ α * x + d) ⁻¹' B) (fun x ↦ φ (α * x + d)) := by
  rcases h with ⟨ι, a, b, hab, hB, hcov, hfin, haff⟩
  let a' : ι → ℝ := fun j ↦ (a j - d) / α
  let b' : ι → ℝ := fun j ↦ (b j - d) / α
  have hmap : ∀ j x, x ∈ Icc (a' j) (b' j) ↔ α * x + d ∈ Icc (a j) (b j) := fun j x ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [(div_le_iff₀ hα).mp h1], by linarith [(le_div_iff₀ hα).mp h2]⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(div_le_iff₀ hα).mpr (by linarith), (le_div_iff₀ hα).mpr (by linarith)⟩⟩
  refine ⟨ι, a', b', fun j ↦ (div_lt_div_iff_of_pos_right hα).mpr (by linarith [hab j]),
    fun j ↦ ?_, eq_univ_iff_forall.mpr fun x ↦ ?_, fun K hK ↦ ?_, fun j ↦ ?_⟩
  · dsimp only [a', b']
    have ha_eq : α * ((a j - d) / α) + d = a j := by field_simp [hα.ne']; ring
    have hb_eq : α * ((b j - d) / α) + d = b j := by field_simp [hα.ne']; ring
    rw [mem_preimage, mem_preimage, ha_eq, hb_eq]
    exact hB j
  · rcases mem_iUnion.mp (hcov.symm ▸ mem_univ (α * x + d)) with ⟨j, hj⟩
    exact mem_iUnion.mpr ⟨j, (hmap j x).mpr hj⟩
  · rcases K.eq_empty_or_nonempty with rfl | _
    · simp
    · refine (hfin (Icc (α * sInf K + d) (α * sSup K + d)) (Metric.isBounded_Icc _ _)).subset
        fun j ⟨x, hxI, hxK⟩ ↦ ?_
      have hx_bd := hK.subset_Icc_sInf_sSup hxK
      exact ⟨α * x + d, (hmap j x).mp hxI, by nlinarith [hx_bd.1], by nlinarith [hx_bd.2]⟩
  · rcases haff j with ⟨m, c, hmc⟩
    refine ⟨m * α, m * d + c, fun x hx ↦ ?_⟩
    dsimp only
    rw [hmc (α * x + d) ((hmap j x).mp hx)]
    ring

/-- Precomposing `φ` (`IsPiecewiseAffineWith B φ`) with `x ↦ α * x + d` (`α ≠ 0`) pulls breakpoints
back to `(fun x ↦ α * x + d) ⁻¹' B`. -/
theorem IsPiecewiseAffineWith.comp_affine {B : Set ℝ} {φ : ℝ → ℝ}
    (h : IsPiecewiseAffineWith B φ) {α : ℝ} (hα : α ≠ 0) (d : ℝ) :
    IsPiecewiseAffineWith ((fun x ↦ α * x + d) ⁻¹' B) (fun x ↦ φ (α * x + d)) := by
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · have hfun : (fun x ↦ φ (-((-α) * x + -d))) = fun x ↦ φ (α * x + d) := by
      funext x; congr 1; ring
    have hset : ((fun x ↦ (-α) * x + -d) ⁻¹' ((fun y ↦ -y) ⁻¹' B)) =
        (fun x ↦ α * x + d) ⁻¹' B := by
      ext x
      have hx : -((-α) * x + -d) = α * x + d := by ring
      simp only [mem_preimage, hx]
    simpa only [hfun, hset] using h.comp_neg.comp_affine_pos (neg_pos.mpr hneg) (-d)
  · exact h.comp_affine_pos hpos d

/-- Precomposing a piecewise affine function with `x ↦ α * x + d` (`α ≠ 0`) preserves piecewise
affineness. -/
theorem IsPiecewiseAffine.comp_affine {φ : ℝ → ℝ} (h : IsPiecewiseAffine φ) {α : ℝ} (hα : α ≠ 0)
    (d : ℝ) : IsPiecewiseAffine (fun x ↦ φ (α * x + d)) :=
  let ⟨_, hB⟩ := h; ⟨_, hB.comp_affine hα d⟩

/-- Pasting `φ` and `ψ` at `c` where `φ c = ψ c` yields `IsPiecewiseAffineWith` on
`insert c (B₁ ∪ B₂)`. -/
theorem IsPiecewiseAffineWith.ite_le {B₁ B₂ : Set ℝ} {φ ψ : ℝ → ℝ} {c : ℝ}
    (hφ : IsPiecewiseAffineWith B₁ φ) (hψ : IsPiecewiseAffineWith B₂ ψ) (hc : φ c = ψ c) :
    IsPiecewiseAffineWith (insert c (B₁ ∪ B₂)) (fun x ↦ if x ≤ c then φ x else ψ x) := by
  rcases hφ.exists_isKnotSet_subset with ⟨U₁, hU₁B, hU₁, hφ'⟩
  rcases hψ.exists_isKnotSet_subset with ⟨U₂, hU₂B, hU₂, hψ'⟩
  have hUB : insert c (U₁ ∪ U₂) ⊆ insert c (B₁ ∪ B₂) :=
    insert_subset_insert (union_subset_union hU₁B hU₂B)
  refine IsPiecewiseAffineWith.mono hUB (((hU₁.union hU₂).insert c).isPiecewiseAffineWith_iff.mpr
    fun a b hab ↦ ?_)
  have hc_not : c ∉ Ioo a b := fun hm ↦ disjoint_left.mp hab.2.2.2 hm (mem_insert c _)
  rcases le_or_gt b c with hbc | hcb
  · rcases hφ'.exists_affine_on_Icc_of_disjoint_Ioo hab.1.le (hab.2.2.2.mono_right
      (subset_union_left.trans (subset_insert c _))) with ⟨m₀, c₀, h₀⟩
    refine ⟨m₀, c₀, fun x hx ↦ ?_⟩
    have hxc : x ≤ c := hx.2.trans hbc
    simp only [hxc, ↓reduceIte, h₀ x hx]
  · have hca : c ≤ a := le_of_not_gt fun hac ↦ hc_not ⟨hac, hcb⟩
    rcases hψ'.exists_affine_on_Icc_of_disjoint_Ioo hab.1.le (hab.2.2.2.mono_right
      (subset_union_right.trans (subset_insert c _))) with ⟨m₀, c₀, h₀⟩
    refine ⟨m₀, c₀, fun x hx ↦ ?_⟩
    split_ifs with hxc
    · obtain rfl : x = c := le_antisymm hxc (hca.trans hx.1)
      exact hc.trans (h₀ x hx)
    · exact h₀ x hx

/-- Pasting two piecewise affine functions at `c` where `φ c = ψ c` preserves piecewise
affineness. -/
theorem IsPiecewiseAffine.ite_le {φ ψ : ℝ → ℝ} {c : ℝ} (hφ : IsPiecewiseAffine φ)
    (hψ : IsPiecewiseAffine ψ) (hc : φ c = ψ c) :
    IsPiecewiseAffine (fun x ↦ if x ≤ c then φ x else ψ x) :=
  let ⟨_, h₁⟩ := hφ; let ⟨_, h₂⟩ := hψ; ⟨_, h₁.ite_le h₂ hc⟩

/-- Any `T`-periodic function (`T > 0`) agreeing on `[0, T]` with `φ` (`IsPiecewiseAffineWith B φ`)
has breakpoints in `((B ∩ [0, T]) ∪ {0, T}) + ℤ * T`. -/
theorem IsPiecewiseAffineWith.of_periodic_eqOn_Icc {B : Set ℝ} {φ ψ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic ψ T) (hφ : IsPiecewiseAffineWith B φ) (heq : EqOn ψ φ (Icc 0 T)) :
    IsPiecewiseAffineWith
      {x : ℝ | ∃ u ∈ (B ∩ Icc 0 T) ∪ ({0, T} : Set ℝ), ∃ k : ℤ, x = u + (k : ℝ) * T} ψ := by
  rcases hφ.exists_isKnotSet_subset with ⟨U, hUB, hU, hφ'⟩
  have hF_fin : ((U ∩ Icc 0 T) ∪ ({0, T} : Set ℝ)).Finite :=
    (hU.1 (Icc 0 T) (Metric.isBounded_Icc 0 T)).union ((finite_singleton T).insert 0)
  have hUT := isKnotSet_periodic_finite hF_fin ⟨0, Or.inr (Or.inl rfl)⟩ hT
  have hsub_B : {x : ℝ | ∃ u ∈ (U ∩ Icc 0 T) ∪ ({0, T} : Set ℝ), ∃ k : ℤ, x = u + (k : ℝ) * T} ⊆
      {x : ℝ | ∃ u ∈ (B ∩ Icc 0 T) ∪ ({0, T} : Set ℝ), ∃ k : ℤ, x = u + (k : ℝ) * T} := by
    rintro _ ⟨u, hu, k, rfl⟩
    exact ⟨u, hu.imp (fun h ↦ ⟨hUB h.1, h.2⟩) id, k, rfl⟩
  refine IsPiecewiseAffineWith.mono hsub_B (hUT.isPiecewiseAffineWith_iff.mpr fun a b hab ↦ ?_)
  rcases periodic_knot_subinterval_of_isAdjacentPair hT hab with ⟨k, ha0, hb0, hdisj⟩
  rcases hφ'.exists_affine_on_Icc_of_disjoint_Ioo (by linarith [hab.1]) hdisj with ⟨m, c, hmc⟩
  refine ⟨m, c - m * ((k : ℝ) * T), fun x hx ↦ ?_⟩
  have hx_sub : x - (k : ℝ) * T ∈ Icc 0 T :=
    ⟨by linarith [hx.1, ha0.1], by linarith [hx.2, hb0.2]⟩
  have hsh : ψ x = ψ (x - (k : ℝ) * T) := by
    simpa only [zsmul_eq_mul, sub_add_cancel] using hper.zsmul k (x - (k : ℝ) * T)
  rw [hsh, heq hx_sub, hmc (x - (k : ℝ) * T) ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  ring

/-- Any `T`-periodic function (`T > 0`) agreeing on `[0, T]` with a piecewise affine function is
piecewise affine. -/
theorem IsPiecewiseAffine.of_periodic_eqOn_Icc {φ ψ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic ψ T) (hφ : IsPiecewiseAffine φ) (heq : EqOn ψ φ (Icc 0 T)) :
    IsPiecewiseAffine ψ :=
  let ⟨_, hB⟩ := hφ; ⟨_, hB.of_periodic_eqOn_Icc hT hper heq⟩

/-- Non-vacuity witness: `x ↦ |x|` is piecewise affine with breakpoints in `ℤ ⊆ ℝ`. -/
theorem isPiecewiseAffineWith_abs :
    IsPiecewiseAffineWith (range (Int.cast : ℤ → ℝ)) (fun x : ℝ ↦ |x|) := by
  refine isKnotSet_range_int.isPiecewiseAffineWith_iff.mpr fun a b hab ↦ ?_
  have h0_not : (0 : ℝ) ∉ Ioo a b := fun hm ↦ disjoint_left.mp hab.2.2.2 hm ⟨0, Int.cast_zero⟩
  rcases le_or_gt b 0 with hb0 | h0b
  · refine ⟨-1, 0, fun x hx ↦ ?_⟩; rw [abs_of_nonpos (hx.2.trans hb0)]; ring
  · have h0a : 0 ≤ a := le_of_not_gt fun ha0 ↦ h0_not ⟨ha0, h0b⟩
    refine ⟨1, 0, fun x hx ↦ ?_⟩; rw [abs_of_nonneg (h0a.trans hx.1)]; ring

/-- Non-vacuity witness: `x ↦ |x|` on `ℝ` is piecewise affine. -/
theorem isPiecewiseAffine_abs : IsPiecewiseAffine (fun x : ℝ ↦ |x|) :=
  isPiecewiseAffineWith_abs.isPiecewiseAffine

/-- Non-tautology witness: `x ↦ x ^ 2` on `ℝ` is not piecewise affine. -/
theorem not_isPiecewiseAffine_sq : ¬ IsPiecewiseAffine (fun x : ℝ ↦ x ^ 2) := by
  rintro ⟨_, ι, a, b, hab, -, hcov, -, haff⟩
  rcases mem_iUnion.mp (hcov.symm ▸ mem_univ (0 : ℝ)) with ⟨j, -⟩
  rcases haff j with ⟨m, c, hmc⟩
  have hlt := hab j
  nlinarith [hmc (a j) ⟨le_rfl, hlt.le⟩, hmc (b j) ⟨hlt.le, le_rfl⟩,
    hmc ((a j + b j) / 2) ⟨by linarith, by linarith⟩, sq_pos_of_pos (sub_pos.mpr hlt)]

/-- Non-tautology witness: `x ↦ x ^ 2` satisfies `¬ IsPiecewiseAffineWith B` for every `B ⊆ ℝ`. -/
theorem not_isPiecewiseAffineWith_sq (B : Set ℝ) :
    ¬ IsPiecewiseAffineWith B (fun x : ℝ ↦ x ^ 2) :=
  fun h ↦ not_isPiecewiseAffine_sq ⟨B, h⟩

end PiecewiseAffine

section TauCetiBridges

/-- Every piecewise affine function `φ : ℝ → ℝ` satisfies `TauCeti.IsPLOn φ Set.univ`. -/
theorem IsPiecewiseAffine.isPLOn_univ {φ : ℝ → ℝ} (h : IsPiecewiseAffine φ) :
    TauCeti.IsPLOn φ univ := by
  classical
  rcases h with ⟨_, ι, a, b, -, -, hcov, hfin, haff⟩
  choose m c hmc using haff
  let A : ι → (ℝ →ᴬ[ℝ] ℝ) :=
    fun j ↦ m j • ContinuousAffineMap.id ℝ ℝ + ContinuousAffineMap.const ℝ ℝ (c j)
  refine TauCeti.isPLOn_of_locallyFinite (C := fun j ↦ Icc (a j) (b j)) (A := A) ?_
    (fun j ↦ TauCeti.isConvexPolyhedron_Icc (a j) (b j)) hcov.ge ?_
  · exact fun x _ ↦ ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
      hfin _ (Metric.isBounded_Ioo (x - 1) (x + 1))⟩
  · intro j x hx; simp [A, hmc j x hx.2]

/-- Every piecewise affine function `φ : ℝ → ℝ` satisfies `TauCeti.IsPiecewiseAffineOn φ [a, b]` on
every closed interval `[a, b]`. -/
theorem IsPiecewiseAffine.isPiecewiseAffineOn_Icc {φ : ℝ → ℝ} (h : IsPiecewiseAffine φ)
    (a b : ℝ) : TauCeti.IsPiecewiseAffineOn φ (Icc a b) :=
  TauCeti.isPLOn_Icc_iff_isPiecewiseAffineOn.mp (h.isPLOn_univ.mono (subset_univ _))

/-- Every piecewise affine function `φ : ℝ → ℝ` on a nondegenerate closed interval `[a, b]`
(`a < b`) admits a finite strict partition `a = t 0 < t 1 < ⋯ < t k = b` (`0 < k`) on each closed
subinterval `[t i, t (i + 1)]` of which `φ` is affine. -/
theorem IsPiecewiseAffine.exists_partition_Icc {φ : ℝ → ℝ} (hφ : IsPiecewiseAffine φ)
    {a b : ℝ} (hab : a < b) :
    ∃ (k : ℕ) (t : ℕ → ℝ), 0 < k ∧ t 0 = a ∧ t k = b ∧
      ∀ i < k, t i < t (i + 1) ∧
        ∃ m c : ℝ, ∀ r ∈ Icc (t i) (t (i + 1)), φ r = m * r + c := by
  obtain ⟨N, s, A, hs, hA⟩ :=
    (hφ.isPiecewiseAffineOn_Icc a b).exists_strictIntervalSubdivision_eqOn hab
  refine ⟨N + 1, fun i ↦ if hi : i < N + 2 then s ⟨i, hi⟩ else b, Nat.succ_pos N, ?_, ?_, ?_⟩
  · simpa using hs.isIntervalSubdivision.apply_zero
  · have hlast : (⟨N + 1, Nat.lt_succ_self (N + 1)⟩ : Fin (N + 2)) = Fin.last (N + 1) := rfl
    simp [hlast, hs.isIntervalSubdivision.apply_last]
  · intro i hi
    have hi1 : i < N + 2 := Nat.lt_succ_of_lt hi
    have hi2 : i + 1 < N + 2 := Nat.add_lt_add_right hi 1
    let j : Fin (N + 1) := ⟨i, hi⟩
    have hj_cast : (⟨i, hi1⟩ : Fin (N + 2)) = j.castSucc := rfl
    have hj_succ : (⟨i + 1, hi2⟩ : Fin (N + 2)) = j.succ := rfl
    simp only [hi1, hi2, ↓reduceDIte, hj_cast, hj_succ]
    refine ⟨hs.apply_castSucc_lt_succ j, (A j) 1 - (A j) 0, (A j) 0, fun r hr ↦ ?_⟩
    have hr_lm : AffineMap.lineMap (0 : ℝ) (1 : ℝ) r = r := by
      rw [AffineMap.lineMap_apply_ring]; ring
    rw [hA j hr, ← hr_lm, ContinuousAffineMap.apply_lineMap, hr_lm, AffineMap.lineMap_apply_ring]
    ring

/-- Equivalence between `Subadditive.IsPiecewiseAffine φ` and `TauCeti.IsPLOn φ Set.univ`. -/
theorem isPiecewiseAffine_iff_isPLOn_univ {φ : ℝ → ℝ} :
    IsPiecewiseAffine φ ↔ TauCeti.IsPLOn φ univ := by
  refine ⟨IsPiecewiseAffine.isPLOn_univ, fun hPL ↦ ?_⟩
  classical
  have hunit : ∀ n : ℤ,
      ∃ (N : ℕ) (s : Fin (N + 2) → ℝ) (A : Fin (N + 1) → (ℝ →ᴬ[ℝ] ℝ)),
        Order.IsStrictIntervalSubdivision s (n : ℝ) ((n : ℝ) + 1) ∧
          ∀ k : Fin (N + 1), EqOn φ (A k) (Icc (s k.castSucc) (s k.succ)) := fun n ↦
    (TauCeti.isPLOn_Icc_iff_isPiecewiseAffineOn.mp
      (hPL.mono (subset_univ _))).exists_strictIntervalSubdivision_eqOn (lt_add_one (n : ℝ))
  choose N s A hs hA using hunit
  let ι : Type := Σ n : ℤ, Fin (N n + 1)
  refine ⟨univ, ι, fun p ↦ s p.1 p.2.castSucc, fun p ↦ s p.1 p.2.succ,
    fun p ↦ (hs p.1).apply_castSucc_lt_succ p.2, fun _ ↦ ⟨mem_univ _, mem_univ _⟩, ?_, ?_, ?_⟩
  · refine eq_univ_iff_forall.mpr fun x ↦ ?_
    let n : ℤ := ⌊x⌋
    have hx : x ∈ Icc (n : ℝ) ((n : ℝ) + 1) := ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
    rw [← (hs n).isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos (N n))] at hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨n, k⟩, hk⟩
  · intro K hK
    rcases K.eq_empty_or_nonempty with rfl | _
    · simp
    · let S : Finset ℤ := Finset.Icc (⌊sInf K⌋ - 1) ⌈sSup K⌉
      refine (S.sigma fun n ↦ (Finset.univ : Finset (Fin (N n + 1)))).finite_toSet.subset ?_
      rintro ⟨n, k⟩ ⟨z, hzI, hzK⟩
      dsimp only at hzI
      have hz_bd := hK.subset_Icc_sInf_sSup hzK
      have hn_lo : (n : ℝ) ≤ s n k.castSucc := ((hs n).isIntervalSubdivision.mem_Icc k.castSucc).1
      have hn_hi : s n k.succ ≤ (n : ℝ) + 1 := ((hs n).isIntervalSubdivision.mem_Icc k.succ).2
      have h1 : ((⌊sInf K⌋ - 1 : ℤ) : ℝ) ≤ (n : ℝ) := by
        push_cast; linarith [Int.floor_le (sInf K), hz_bd.1, hzI.2, hn_hi]
      have hhi : n ≤ ⌈sSup K⌉ :=
        Int.cast_le.mp ((hn_lo.trans (hzI.1.trans hz_bd.2)).trans (Int.le_ceil (sSup K)))
      exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr
        ⟨Int.cast_le.mp h1, hhi⟩, Finset.mem_univ k⟩)
  · rintro ⟨n, k⟩
    let L : ℝ →ᴬ[ℝ] ℝ := A n k
    refine ⟨L 1 - L 0, L 0, fun x hx ↦ ?_⟩
    have hx_lm : AffineMap.lineMap (0 : ℝ) (1 : ℝ) x = x := by
      rw [AffineMap.lineMap_apply_ring]; ring
    rw [hA n k hx, ← hx_lm, ContinuousAffineMap.apply_lineMap, hx_lm, AffineMap.lineMap_apply_ring]
    ring

end TauCetiBridges

section GridInterpolation

/-- Uniform-grid secant affine interpolant of `u : ℤ → ℝ` at step size `δ : ℝ` (taking the
constant value `u 0` at `δ = 0` via totalized division `x / 0 = 0`). -/
noncomputable def gridAffineInterp (δ : ℝ) (u : ℤ → ℝ) (x : ℝ) : ℝ :=
  u ⌊x / δ⌋ + (u (⌊x / δ⌋ + 1) - u ⌊x / δ⌋) * (x / δ - (⌊x / δ⌋ : ℝ))

/-- Evaluation formula for `gridAffineInterp δ u x`. -/
theorem gridAffineInterp_def (δ : ℝ) (u : ℤ → ℝ) (x : ℝ) :
    gridAffineInterp δ u x =
      u ⌊x / δ⌋ + (u (⌊x / δ⌋ + 1) - u ⌊x / δ⌋) * (x / δ - (⌊x / δ⌋ : ℝ)) := by rfl

/-- At degenerate step size `δ = 0`, `gridAffineInterp 0 u` takes the constant value `u 0`. -/
@[simp, grind =]
theorem gridAffineInterp_zero_step (u : ℤ → ℝ) (x : ℝ) : gridAffineInterp 0 u x = u 0 := by
  simp [gridAffineInterp_def]

/-- For `δ ≠ 0`, `gridAffineInterp δ u` interpolates `u i` at every grid point `i * δ` (`i : ℤ`). -/
theorem gridAffineInterp_mul_intCast {δ : ℝ} (hδ : δ ≠ 0) (u : ℤ → ℝ) (i : ℤ) :
    gridAffineInterp δ u ((i : ℝ) * δ) = u i := by
  rw [gridAffineInterp_def, mul_div_cancel_right₀ (i : ℝ) hδ, Int.floor_intCast, sub_self,
    mul_zero, add_zero]

/-- At unit step size `δ = 1`, `gridAffineInterp 1 u` recovers `u i` at every integer `i : ℤ`. -/
@[simp, grind =]
theorem gridAffineInterp_intCast_one (u : ℤ → ℝ) (i : ℤ) : gridAffineInterp 1 u (i : ℝ) = u i := by
  simpa using gridAffineInterp_mul_intCast one_ne_zero u i

/-- Representation of `gridAffineInterp δ u x` via `AffineMap.lineMap` and `Int.fract (x / δ)`. -/
theorem gridAffineInterp_eq_lineMap (δ : ℝ) (u : ℤ → ℝ) (x : ℝ) :
    gridAffineInterp δ u x =
      AffineMap.lineMap (u ⌊x / δ⌋) (u (⌊x / δ⌋ + 1)) (Int.fract (x / δ)) := by
  rw [gridAffineInterp_def, Int.fract, AffineMap.lineMap_apply_ring]; ring

/-- On every closed grid cell `[i * δ, (i + 1) * δ]` (`0 < δ`), `gridAffineInterp δ u` agrees with
the secant affine formula through `(i * δ, u i)` and `((i + 1) * δ, u (i + 1))`. -/
theorem gridAffineInterp_eq_on_Icc {δ : ℝ} (hδ : 0 < δ) (u : ℤ → ℝ) (i : ℤ) {x : ℝ}
    (hx : x ∈ Icc ((i : ℝ) * δ) (((i : ℝ) + 1) * δ)) :
    gridAffineInterp δ u x = u i + (u (i + 1) - u i) * (x / δ - (i : ℝ)) := by
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · have hfl : ⌊x / δ⌋ = i :=
      Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hδ).mpr hx.1, (div_lt_iff₀ hδ).mpr hlt⟩
    rw [gridAffineInterp_def, hfl]
  · have hcast : ((i : ℝ) + 1) * δ = ((i + 1 : ℤ) : ℝ) * δ := by push_cast; ring
    rw [hcast, gridAffineInterp_mul_intCast hδ.ne' u (i + 1),
      mul_div_cancel_right₀ ((i + 1 : ℤ) : ℝ) hδ.ne']
    push_cast; ring

/-- Lower bound on `gridAffineInterp δ u x` by the minimum of adjacent grid values. -/
theorem min_le_gridAffineInterp (δ : ℝ) (u : ℤ → ℝ) (x : ℝ) :
    min (u ⌊x / δ⌋) (u (⌊x / δ⌋ + 1)) ≤ gridAffineInterp δ u x := by
  rw [gridAffineInterp_eq_lineMap, AffineMap.lineMap_apply_ring]
  nlinarith [Int.fract_nonneg (x / δ), Int.fract_lt_one (x / δ),
    min_le_left (u ⌊x / δ⌋) (u (⌊x / δ⌋ + 1)), min_le_right (u ⌊x / δ⌋) (u (⌊x / δ⌋ + 1))]

/-- Upper bound on `gridAffineInterp δ u x` by the maximum of adjacent grid values. -/
theorem gridAffineInterp_le_max (δ : ℝ) (u : ℤ → ℝ) (x : ℝ) :
    gridAffineInterp δ u x ≤ max (u ⌊x / δ⌋) (u (⌊x / δ⌋ + 1)) := by
  rw [gridAffineInterp_eq_lineMap, AffineMap.lineMap_apply_ring]
  nlinarith [Int.fract_nonneg (x / δ), Int.fract_lt_one (x / δ),
    le_max_left (u ⌊x / δ⌋) (u (⌊x / δ⌋ + 1)), le_max_right (u ⌊x / δ⌋) (u (⌊x / δ⌋ + 1))]

/-- On `[0, ∞)`, `gridAffineInterp 1 u` agrees with `TauCeti.linearInterpolate` on `n ↦ u n`. -/
theorem gridAffineInterp_one_eq_linearInterpolate (u : ℤ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    gridAffineInterp 1 u x = TauCeti.linearInterpolate (fun n : ℕ ↦ u (n : ℤ)) x := by
  let n : ℕ := ⌊x⌋₊
  have hx_nat : x ∈ Icc (n : ℝ) ((n : ℝ) + 1) := ⟨Nat.floor_le hx, (Nat.lt_floor_add_one x).le⟩
  have hx_int : x ∈ Icc (((n : ℤ) : ℝ) * 1) ((((n : ℤ) : ℝ) + 1) * 1) := by
    simpa only [Int.cast_natCast, mul_one] using hx_nat
  rw [gridAffineInterp_eq_on_Icc zero_lt_one u (n : ℤ) hx_int,
    TauCeti.linearInterpolate_of_mem_Icc (fun k : ℕ ↦ u (k : ℤ)) hx_nat, Nat.cast_succ,
    Int.cast_natCast, div_one]
  ring

/-- For `δ > 0`, `gridAffineInterp δ u` has breakpoints in the uniform grid `{i * δ | i ∈ ℤ}`. -/
theorem isPiecewiseAffineWith_gridAffineInterp {δ : ℝ} (hδ : 0 < δ) (u : ℤ → ℝ) :
    IsPiecewiseAffineWith (range fun i : ℤ ↦ (i : ℝ) * δ) (gridAffineInterp δ u) := by
  refine (isKnotSet_range_int_mul hδ).isPiecewiseAffineWith_iff.mpr fun a b hab ↦ ?_
  let i : ℤ := ⌊((a + b) / 2) / δ⌋
  have hsub := subset_Icc_of_mid_mem_of_disjoint (mem_Icc_floor_mul hδ ((a + b) / 2)) hab.2.2.2
    ⟨i, rfl⟩ ⟨i + 1, by push_cast; ring⟩
  refine ⟨(u (i + 1) - u i) / δ, u i - (u (i + 1) - u i) * (i : ℝ), fun x hx ↦ ?_⟩
  rw [gridAffineInterp_eq_on_Icc hδ u i (hsub hx)]
  field_simp [hδ.ne']; ring

/-- For `δ > 0`, `gridAffineInterp δ u` is piecewise affine on `ℝ`. -/
theorem isPiecewiseAffine_gridAffineInterp {δ : ℝ} (hδ : 0 < δ) (u : ℤ → ℝ) :
    IsPiecewiseAffine (gridAffineInterp δ u) :=
  (isPiecewiseAffineWith_gridAffineInterp hδ u).isPiecewiseAffine

/-- If `δ ≠ 0` and `u (i + q) = u i` for all `i : ℤ`, `gridAffineInterp δ u` has period `q * δ`. -/
theorem periodic_gridAffineInterp {δ : ℝ} (hδ : δ ≠ 0) {u : ℤ → ℝ} {q : ℤ}
    (hu : ∀ i : ℤ, u (i + q) = u i) :
    Function.Periodic (gridAffineInterp δ u) ((q : ℝ) * δ) := by
  intro x
  have hdiv : (x + (q : ℝ) * δ) / δ = x / δ + (q : ℝ) := by field_simp [hδ]
  have hfl : ⌊(x + (q : ℝ) * δ) / δ⌋ = ⌊x / δ⌋ + q := by rw [hdiv, Int.floor_add_intCast]
  have hidx : ⌊x / δ⌋ + q + 1 = (⌊x / δ⌋ + 1) + q := by omega
  have hu1 : u (⌊x / δ⌋ + q + 1) = u (⌊x / δ⌋ + 1) := by rw [hidx, hu]
  rw [gridAffineInterp_def, gridAffineInterp_def, hfl, hdiv, hu ⌊x / δ⌋, hu1]
  push_cast; ring

/-- If `q ≠ 0` and `u (i + q) = u i` for `i : ℤ`, `gridAffineInterp (1 / q) u` has period `1`. -/
theorem periodic_one_gridAffineInterp_one_div {u : ℤ → ℝ} {q : ℤ} (hq : q ≠ 0)
    (hu : ∀ i : ℤ, u (i + q) = u i) :
    Function.Periodic (gridAffineInterp (1 / (q : ℝ)) u) 1 := by
  have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  simpa only [mul_one_div_cancel hqR] using periodic_gridAffineInterp (one_div_ne_zero hqR) hu

/-- If `u : ℤ → ℝ` is subadditive on `ℤ`, then for every `δ : ℝ` (including `δ ≤ 0`),
`gridAffineInterp δ u` is globally subadditive on `ℝ`. -/
theorem subadditive_gridAffineInterp (δ : ℝ) {u : ℤ → ℝ} (hu : Subadditive u) :
    Subadditive (gridAffineInterp δ u) := by
  intro x y
  let i : ℤ := ⌊x / δ⌋
  let j : ℤ := ⌊y / δ⌋
  let α : ℝ := Int.fract (x / δ)
  let β : ℝ := Int.fract (y / δ)
  have hα0 := Int.fract_nonneg (x / δ); have hα1 := Int.fract_lt_one (x / δ)
  have hβ0 := Int.fract_nonneg (y / δ); have hβ1 := Int.fract_lt_one (y / δ)
  have hsum_div : (x + y) / δ = (i : ℝ) + (j : ℝ) + α + β := by
    dsimp only [i, j, α, β]; rw [Int.fract, Int.fract, add_div]; ring
  have hx_eq : gridAffineInterp δ u x = u i * (1 - α) + u (i + 1) * α := by
    rw [gridAffineInterp_eq_lineMap, AffineMap.lineMap_apply_ring]; ring
  have hy_eq : gridAffineInterp δ u y = u j * (1 - β) + u (j + 1) * β := by
    rw [gridAffineInterp_eq_lineMap, AffineMap.lineMap_apply_ring]; ring
  have h1 : u (i + j + 1) ≤ u i + u (j + 1) := by simpa only [add_assoc] using hu i (j + 1)
  have h2 : u (i + j + 1) ≤ u (i + 1) + u j := by
    simpa only [add_right_comm i 1 j] using hu (i + 1) j
  have hsum_ij : (x + y) / δ = ((i + j : ℤ) : ℝ) + (α + β) := by rw [hsum_div]; push_cast; ring
  rcases lt_or_ge (α + β) 1 with hlt | hge
  · have hfl : ⌊(x + y) / δ⌋ = i + j := Int.floor_eq_iff.mpr
      ⟨by linarith [hsum_ij], by linarith [hsum_ij]⟩
    rw [gridAffineInterp_def, hfl, hsum_div, hx_eq, hy_eq]; push_cast; nlinarith [hu i j]
  · have hsum_ij1 : (x + y) / δ = ((i + j + 1 : ℤ) : ℝ) + (α + β - 1) := by
      rw [hsum_div]; push_cast; ring
    have hfl : ⌊(x + y) / δ⌋ = i + j + 1 := Int.floor_eq_iff.mpr
      ⟨by linarith [hsum_ij1], by linarith [hsum_ij1]⟩
    have hij2 : (i + 1) + (j + 1) = i + j + 2 := by omega
    have hstep2 : i + j + 1 + 1 = i + j + 2 := by omega
    have h3 : u (i + j + 2) ≤ u (i + 1) + u (j + 1) := by
      simpa only [hij2] using hu (i + 1) (j + 1)
    rw [gridAffineInterp_def, hfl, hsum_div, hstep2, hx_eq, hy_eq]; push_cast; nlinarith

/-- If `δ > 0` and `u i + u (N - i) = c` for all `i : ℤ`, then
`gridAffineInterp δ u x + gridAffineInterp δ u (N * δ - x) = c` for all `x : ℝ`. -/
theorem gridAffineInterp_add_reflect_eq {δ : ℝ} (hδ : 0 < δ) {u : ℤ → ℝ} {N : ℤ} {c : ℝ}
    (hsym : ∀ i : ℤ, u i + u (N - i) = c) (x : ℝ) :
    gridAffineInterp δ u x + gridAffineInterp δ u ((N : ℝ) * δ - x) = c := by
  let i : ℤ := ⌊x / δ⌋
  have hx : x ∈ Icc ((i : ℝ) * δ) (((i : ℝ) + 1) * δ) := mem_Icc_floor_mul hδ x
  have hy : (N : ℝ) * δ - x ∈
      Icc (((N - i - 1 : ℤ) : ℝ) * δ) ((((N - i - 1 : ℤ) : ℝ) + 1) * δ) := by
    push_cast; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hn1 : N - i - 1 + 1 = N - i := by omega
  have hn2 : N - i - 1 = N - (i + 1) := by omega
  rw [gridAffineInterp_eq_on_Icc hδ u i hx, gridAffineInterp_eq_on_Icc hδ u (N - i - 1) hy,
    hn1, hn2]
  have hdiv : ((N : ℝ) * δ - x) / δ = (N : ℝ) - x / δ := by field_simp [hδ.ne']
  rw [hdiv, eq_sub_of_add_eq' (hsym i), eq_sub_of_add_eq' (hsym (i + 1))]
  push_cast; ring

/-- If `δ > 0` and `|f x - f y| ≤ ε` whenever `|x - y| ≤ δ`, then `gridAffineInterp δ` of
`i ↦ f (i * δ)` approximates `f` within `ε` uniformly on `ℝ`. -/
theorem abs_gridAffineInterp_sample_sub_le {δ ε : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf : ∀ x y : ℝ, |x - y| ≤ δ → |f x - f y| ≤ ε) (x : ℝ) :
    |gridAffineInterp δ (fun i : ℤ ↦ f ((i : ℝ) * δ)) x - f x| ≤ ε := by
  let i : ℤ := ⌊x / δ⌋
  have hx := mem_Icc_floor_mul hδ x
  have hf0 := abs_sub_le_iff.mp
    (hf ((i : ℝ) * δ) x (abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩))
  have hd1 : |((i + 1 : ℤ) : ℝ) * δ - x| ≤ δ := by
    push_cast; exact abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hf1 := abs_sub_le_iff.mp (hf (((i + 1 : ℤ) : ℝ) * δ) x hd1)
  have hmax := gridAffineInterp_le_max δ (fun k : ℤ ↦ f ((k : ℝ) * δ)) x
  refine abs_sub_le_iff.mpr ⟨(le_max_iff.mp hmax).elim (fun _ ↦ by linarith [hf0.1])
    (fun _ ↦ by linarith [hf1.1]), ?_⟩
  have hlo0 : f x - ε ≤ f ((i : ℝ) * δ) := by linarith [hf0.2]
  have hlo1 : f x - ε ≤ f (((i + 1 : ℤ) : ℝ) * δ) := by linarith [hf1.2]
  linarith [min_le_gridAffineInterp δ (fun k : ℤ ↦ f ((k : ℝ) * δ)) x, le_min hlo0 hlo1]

end GridInterpolation

end Subadditive
