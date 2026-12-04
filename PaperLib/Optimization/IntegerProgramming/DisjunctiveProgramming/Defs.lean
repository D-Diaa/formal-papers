module

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import PaperLib.Optimization.BigM.IntervalIndicator

/-!
# Foundations of Generalized Disjunctive Programming

Core definitions and foundational lemmas for Generalized Disjunctive Programming (GDP),
covering exclusive-or binary and continuous unit simplices, coordinate hyperrectangle boxes and
their perspective-scaled counterparts, single-disjunction feasibility and Big-$M$ / Binary
Multiplication / Convex-Combination / Hull reformulations, and Furman's $\varepsilon$-perspective
approximation.

## Main declarations

- **Exclusive-or and continuous unit simplices**: `PaperLib.Optimization.IsBinarySimplex`,
  `PaperLib.Optimization.isBinarySimplex_def`, `PaperLib.Optimization.isBinarySimplex_iff`,
  `PaperLib.Optimization.IsUnitSimplex`, `PaperLib.Optimization.isUnitSimplex_def`,
  `PaperLib.Optimization.isUnitSimplex_iff`, `PaperLib.Optimization.unitSimplexSet`,
  `PaperLib.Optimization.unitSimplexSet_def`, `PaperLib.Optimization.mem_unitSimplexSet_iff`,
  `PaperLib.Optimization.isUnitSimplex_iff_nonneg_and_sum`,
  `PaperLib.Optimization.IsBinarySimplex.isUnitSimplex`,
  `PaperLib.Optimization.isBinarySimplex_single`,
  `PaperLib.Optimization.IsBinarySimplex.existsUnique_eq_one`,
  `PaperLib.Optimization.IsBinarySimplex.eq_zero_of_ne`,
  `PaperLib.Optimization.isBinarySimplex_iff_exists_single`,
  `PaperLib.Optimization.IsUnitSimplex.exists_pos`, `PaperLib.Optimization.convex_unitSimplexSet`.
- **Coordinate boxes and perspective-scaled boxes**: `PaperLib.Optimization.InCoordBox`,
  `PaperLib.Optimization.inCoordBox_def`, `PaperLib.Optimization.inCoordBox_iff`,
  `PaperLib.Optimization.coordBoxSet`, `PaperLib.Optimization.coordBoxSet_def`,
  `PaperLib.Optimization.mem_coordBoxSet_iff`, `PaperLib.Optimization.convex_coordBoxSet`,
  `PaperLib.Optimization.InScaledBox`, `PaperLib.Optimization.inScaledBox_def`,
  `PaperLib.Optimization.inScaledBox_iff`, `PaperLib.Optimization.inScaledBox_zero_iff`,
  `PaperLib.Optimization.inScaledBox_one_iff`, `PaperLib.Optimization.inScaledBox_pos_iff`,
  `PaperLib.Optimization.InCoordBox.smul_inScaledBox`,
  `PaperLib.Optimization.InScaledBox.le_coord_of_nonneg`,
  `PaperLib.Optimization.InScaledBox.sum_inCoordBox`,
  `PaperLib.Optimization.InScaledBox.bounds_of_unit_interval`.
- **Single-disjunction sets and reformulations**: `PaperLib.Optimization.IsDisjunctFeasible`,
  `PaperLib.Optimization.isDisjunctFeasible_def`, `PaperLib.Optimization.isDisjunctFeasible_iff`,
  `PaperLib.Optimization.disjunctSet`, `PaperLib.Optimization.disjunctSet_def`,
  `PaperLib.Optimization.mem_disjunctSet_iff`, `PaperLib.Optimization.disjunctionSet`,
  `PaperLib.Optimization.disjunctionSet_def`, `PaperLib.Optimization.mem_disjunctionSet_iff`,
  `PaperLib.Optimization.IsBigMDisjunctionFeasible`,
  `PaperLib.Optimization.isBigMDisjunctionFeasible_def`,
  `PaperLib.Optimization.isBigMDisjunctionFeasible_iff`,
  `PaperLib.Optimization.IsBinMulDisjunctionFeasible`,
  `PaperLib.Optimization.isBinMulDisjunctionFeasible_def`,
  `PaperLib.Optimization.isBinMulDisjunctionFeasible_iff`,
  `PaperLib.Optimization.IsConvexCombDisjunctionFeasible`,
  `PaperLib.Optimization.isConvexCombDisjunctionFeasible_def`,
  `PaperLib.Optimization.isConvexCombDisjunctionFeasible_iff`,
  `PaperLib.Optimization.IsHullDisjunctionFeasible`,
  `PaperLib.Optimization.isHullDisjunctionFeasible_def`,
  `PaperLib.Optimization.isHullDisjunctionFeasible_iff`,
  `PaperLib.Optimization.IsHullDisjunctionFeasible.inCoordBox`.
- **Furman $\varepsilon$-perspective approximation**: `PaperLib.Optimization.furmanScale`,
  `PaperLib.Optimization.furmanScale_def`, `PaperLib.Optimization.furmanScale_apply`,
  `PaperLib.Optimization.furmanScale_eq_add`, `PaperLib.Optimization.furmanScale_zero`,
  `PaperLib.Optimization.furmanScale_one`, `PaperLib.Optimization.furmanScale_pos`,
  `PaperLib.Optimization.furmanScale_mono_eps`, `PaperLib.Optimization.furmanPerspective`,
  `PaperLib.Optimization.furmanPerspective_def`, `PaperLib.Optimization.furmanPerspective_apply`,
  `PaperLib.Optimization.furmanPerspective_zero_zero`,
  `PaperLib.Optimization.furmanPerspective_one`.

## References

- E. Balas, *Disjunctive Programming*, Annals of Discrete Mathematics 5, 1979,
  `doi:10.1016/s0167-5060(08)70342-x`; SIAM J. Alg. Disc. Meth. 6, 1985,
  `doi:10.1137/0606047`.
- R. Raman and I. E. Grossmann, *Modelling and computational techniques for logic based integer
  programming*, Comput. Chem. Eng. 18, 1994, `doi:10.1016/0098-1354(93)e0010-7`.
- S. Ceria and J. Soares, *Convex programming for disjunctive convex optimization*, Math. Program.
  86, 1999, `doi:10.1007/s101070050106`.
- K. C. Furman, N. W. Sawaya, and I. E. Grossmann, *A computationally useful algebraic
  representation of nonlinear disjunctive convex sets using the perspective function*, Comput.
  Optim. Appl. 76, 2020, `doi:10.1007/s10589-020-00176-0`.
-/

public section

namespace PaperLib.Optimization

open _root_.Optimization (IsBinary)

/-! ### 1. Exclusive-or and continuous unit simplices -/

section Simplices

variable {D : Type*}

/-- Exclusive-or binary simplex predicate: every coordinate `y i` is binary (`0` or `1`) and
`∑ i, y i = 1`. -/
def IsBinarySimplex [Fintype D] (y : D → ℝ) : Prop :=
  (∀ i, IsBinary (y i)) ∧ ∑ i, y i = 1

/-- Definitional equality for `IsBinarySimplex`. -/
theorem isBinarySimplex_def [Fintype D] (y : D → ℝ) :
    IsBinarySimplex y = ((∀ i, IsBinary (y i)) ∧ ∑ i, y i = 1) := by rfl

/-- Characterization of `IsBinarySimplex`. -/
@[grind =]
theorem isBinarySimplex_iff [Fintype D] (y : D → ℝ) :
    IsBinarySimplex y ↔ (∀ i, IsBinary (y i)) ∧ ∑ i, y i = 1 := Iff.rfl

/-- Continuous unit simplex predicate: every coordinate `y i` lies in `[0, 1]` and
`∑ i, y i = 1`. -/
def IsUnitSimplex [Fintype D] (y : D → ℝ) : Prop :=
  (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ ∑ i, y i = 1

/-- Definitional equality for `IsUnitSimplex`. -/
theorem isUnitSimplex_def [Fintype D] (y : D → ℝ) :
    IsUnitSimplex y = ((∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ ∑ i, y i = 1) := by rfl

/-- Characterization of `IsUnitSimplex`. -/
@[grind =]
theorem isUnitSimplex_iff [Fintype D] (y : D → ℝ) :
    IsUnitSimplex y ↔ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ ∑ i, y i = 1 := Iff.rfl

/-- The continuous unit simplex `{y : D → ℝ | IsUnitSimplex y}` as a subset of `D → ℝ`. -/
def unitSimplexSet (D : Type*) [Fintype D] : Set (D → ℝ) :=
  {y | IsUnitSimplex y}

/-- Definitional equality for `unitSimplexSet`. -/
theorem unitSimplexSet_def (D : Type*) [Fintype D] :
    unitSimplexSet D = {y | IsUnitSimplex y} := by rfl

/-- Membership characterization for `unitSimplexSet`. -/
@[simp, grind =]
theorem mem_unitSimplexSet_iff [Fintype D] (y : D → ℝ) :
    y ∈ unitSimplexSet D ↔ IsUnitSimplex y := Iff.rfl

/-- A vector `y : D → ℝ` lies in `IsUnitSimplex` if and only if its coordinates are nonnegative
and sum to `1`. -/
theorem isUnitSimplex_iff_nonneg_and_sum [Fintype D] {y : D → ℝ} :
    IsUnitSimplex y ↔ (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 := by
  constructor
  · rintro ⟨hy, hsum⟩
    exact ⟨fun i ↦ (hy i).1, hsum⟩
  · rintro ⟨hy0, hsum⟩
    refine ⟨fun i ↦ ⟨hy0 i, ?_⟩, hsum⟩
    calc
      y i ≤ ∑ j, y j := Finset.single_le_sum (fun j _ ↦ hy0 j) (Finset.mem_univ i)
      _ = 1 := hsum

/-- Every binary simplex vector lies in the continuous unit simplex. -/
theorem IsBinarySimplex.isUnitSimplex [Fintype D] {y : D → ℝ} (hy : IsBinarySimplex y) :
    IsUnitSimplex y :=
  ⟨fun i ↦ ⟨(hy.1 i).nonneg, (hy.1 i).le_one⟩, hy.2⟩

/-- The canonical indicator vector `Pi.single i₀ (1 : ℝ)` belongs to `IsBinarySimplex`. -/
theorem isBinarySimplex_single [Fintype D] [DecidableEq D] (i₀ : D) :
    IsBinarySimplex (Pi.single i₀ (1 : ℝ)) := by
  refine ⟨fun i ↦ ?_, by simp⟩
  by_cases h : i = i₀
  · simp [h]
  · simp [h]

/-- If `y` satisfies `IsBinarySimplex` and `y i = 1`, then `y j = 0` for all `j ≠ i`. -/
theorem IsBinarySimplex.eq_zero_of_ne [Fintype D] {y : D → ℝ} {i j : D}
    (hy : IsBinarySimplex y) (hi : y i = 1) (hne : j ≠ i) : y j = 0 := by
  classical
  have hy0 : ∀ k, 0 ≤ y k := fun k ↦ (hy.1 k).nonneg
  have hle : y i + y j ≤ ∑ k, y k := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i, j} : Finset D)) fun k _ _ ↦ hy0 k
    rwa [Finset.sum_pair hne.symm] at hsub
  have hjle : y j ≤ 0 := by linarith [hy.2]
  exact le_antisymm hjle (hy0 j)

/-- A binary simplex vector equals `1` at a unique coordinate. -/
theorem IsBinarySimplex.existsUnique_eq_one [Fintype D] {y : D → ℝ} (hy : IsBinarySimplex y) :
    ∃! i, y i = 1 := by
  by_contra hnone
  have hne_one : ∃ i, y i = 1 := by
    by_contra h0
    push Not at h0
    have hall0 : ∀ i, y i = 0 := fun i ↦ (hy.1 i).eq_zero_of_ne_one (h0 i)
    have hsum := hy.2
    simp [hall0] at hsum
  obtain ⟨i, hi⟩ := hne_one
  exact hnone ⟨i, hi, fun j hj ↦ by
    by_contra hji
    have h0 := hy.eq_zero_of_ne hi hji
    linarith⟩

/-- A vector satisfies `IsBinarySimplex` if and only if it is `Pi.single i₀ (1 : ℝ)` for some
`i₀ : D`. -/
theorem isBinarySimplex_iff_exists_single [Fintype D] [DecidableEq D] {y : D → ℝ} :
    IsBinarySimplex y ↔ ∃ i₀, y = Pi.single i₀ (1 : ℝ) := by
  constructor
  · intro hy
    obtain ⟨i₀, hi₀, _⟩ := hy.existsUnique_eq_one
    refine ⟨i₀, funext fun j ↦ ?_⟩
    by_cases hji : j = i₀
    · simp [hji, hi₀]
    · simp [hji, hy.eq_zero_of_ne hi₀ hji]
  · rintro ⟨i₀, rfl⟩
    exact isBinarySimplex_single i₀

/-- Every vector in the continuous unit simplex has at least one strictly positive coordinate. -/
theorem IsUnitSimplex.exists_pos [Fintype D] {y : D → ℝ} (hy : IsUnitSimplex y) :
    ∃ i, 0 < y i := by
  by_contra hle
  push Not at hle
  have h0 : ∀ i, y i = 0 := fun i ↦ le_antisymm (hle i) (hy.1 i).1
  have hsum := hy.2
  simp [h0] at hsum

/-- The continuous unit simplex `unitSimplexSet D` is convex over `ℝ`. -/
theorem convex_unitSimplexSet [Fintype D] : Convex ℝ (unitSimplexSet D) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_unitSimplexSet_iff, isUnitSimplex_iff_nonneg_and_sum] at hy₁ hy₂ ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      add_nonneg (mul_nonneg ha (hy₁.1 i)) (mul_nonneg hb (hy₂.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hy₁.2, hy₂.2, mul_one, hab]

end Simplices

/-! ### 2. Coordinate boxes and perspective-scaled boxes -/

section Boxes

variable {ι : Type*}

/-- Coordinate hyperrectangle membership: `xLo j ≤ x j ∧ x j ≤ xHi j` for every coordinate
`j : ι`. -/
def InCoordBox (xLo xHi x : ι → ℝ) : Prop :=
  ∀ j, xLo j ≤ x j ∧ x j ≤ xHi j

/-- Definitional equality for `InCoordBox`. -/
theorem inCoordBox_def (xLo xHi x : ι → ℝ) :
    InCoordBox xLo xHi x = ∀ j, xLo j ≤ x j ∧ x j ≤ xHi j := by rfl

/-- Characterization of `InCoordBox`. -/
@[grind =]
theorem inCoordBox_iff (xLo xHi x : ι → ℝ) :
    InCoordBox xLo xHi x ↔ ∀ j, xLo j ≤ x j ∧ x j ≤ xHi j := Iff.rfl

/-- The coordinate hyperrectangle `{x : ι → ℝ | InCoordBox xLo xHi x}` as a set. -/
def coordBoxSet (xLo xHi : ι → ℝ) : Set (ι → ℝ) :=
  {x | InCoordBox xLo xHi x}

/-- Definitional equality for `coordBoxSet`. -/
theorem coordBoxSet_def (xLo xHi : ι → ℝ) :
    coordBoxSet xLo xHi = {x | InCoordBox xLo xHi x} := by rfl

/-- Membership characterization for `coordBoxSet`. -/
@[simp, grind =]
theorem mem_coordBoxSet_iff (xLo xHi x : ι → ℝ) :
    x ∈ coordBoxSet xLo xHi ↔ InCoordBox xLo xHi x := Iff.rfl

/-- Every coordinate hyperrectangle `coordBoxSet xLo xHi` is convex over `ℝ`. -/
theorem convex_coordBoxSet (xLo xHi : ι → ℝ) : Convex ℝ (coordBoxSet xLo xHi) := by
  have hEq : coordBoxSet xLo xHi = Set.pi Set.univ fun j ↦ Set.Icc (xLo j) (xHi j) := by
    ext x
    simp [mem_coordBoxSet_iff, inCoordBox_iff, Pi.le_def, forall_and]
  rw [hEq]
  exact convex_pi fun j _ ↦ convex_Icc (xLo j) (xHi j)

/-- Perspective-scaled coordinate box predicate: `xLo j * y ≤ v j ∧ v j ≤ xHi j * y` for every
coordinate `j : ι`. -/
def InScaledBox (xLo xHi v : ι → ℝ) (y : ℝ) : Prop :=
  ∀ j, xLo j * y ≤ v j ∧ v j ≤ xHi j * y

/-- Definitional equality for `InScaledBox`. -/
theorem inScaledBox_def (xLo xHi v : ι → ℝ) (y : ℝ) :
    InScaledBox xLo xHi v y = ∀ j, xLo j * y ≤ v j ∧ v j ≤ xHi j * y := by rfl

/-- Characterization of `InScaledBox`. -/
@[grind =]
theorem inScaledBox_iff (xLo xHi v : ι → ℝ) (y : ℝ) :
    InScaledBox xLo xHi v y ↔ ∀ j, xLo j * y ≤ v j ∧ v j ≤ xHi j * y := Iff.rfl

/-- At scale `y = 0`, `InScaledBox xLo xHi v 0` holds if and only if `v = 0`, regardless of the
box bounds `xLo` and `xHi`. -/
theorem inScaledBox_zero_iff (xLo xHi v : ι → ℝ) :
    InScaledBox xLo xHi v 0 ↔ v = 0 := by
  simp only [inScaledBox_iff, mul_zero]
  constructor
  · intro hv
    ext j
    exact le_antisymm (hv j).2 (hv j).1
  · rintro rfl j
    exact ⟨le_rfl, le_rfl⟩

/-- At scale `y = 1`, `InScaledBox xLo xHi v 1` reduces to `InCoordBox xLo xHi v`. -/
theorem inScaledBox_one_iff (xLo xHi v : ι → ℝ) :
    InScaledBox xLo xHi v 1 ↔ InCoordBox xLo xHi v := by
  simp only [inScaledBox_iff, inCoordBox_iff, mul_one]

/-- For a strictly positive scale `0 < y`, `InScaledBox xLo xHi v y` is equivalent to
`InCoordBox xLo xHi (y⁻¹ • v)`. -/
theorem inScaledBox_pos_iff {y : ℝ} (hy : 0 < y) (xLo xHi v : ι → ℝ) :
    InScaledBox xLo xHi v y ↔ InCoordBox xLo xHi (y⁻¹ • v) := by
  simp only [inScaledBox_iff, inCoordBox_iff, Pi.smul_apply, smul_eq_mul]
  refine forall_congr' fun j ↦ ?_
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · calc
        xLo j = y⁻¹ * (xLo j * y) := by field_simp [hy.ne']
        _ ≤ y⁻¹ * v j := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hy.le)
    · calc
        y⁻¹ * v j ≤ y⁻¹ * (xHi j * y) := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hy.le)
        _ = xHi j := by field_simp [hy.ne']
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · calc
        xLo j * y ≤ (y⁻¹ * v j) * y := mul_le_mul_of_nonneg_right hlo hy.le
        _ = v j := by field_simp [hy.ne']
    · calc
        v j = (y⁻¹ * v j) * y := by field_simp [hy.ne']
        _ ≤ xHi j * y := mul_le_mul_of_nonneg_right hhi hy.le

/-- Scaling a point `x` in `InCoordBox xLo xHi` by a nonnegative scalar `y` produces a point
`y • x` in `InScaledBox xLo xHi · y`. -/
theorem InCoordBox.smul_inScaledBox {xLo xHi x : ι → ℝ} (hx : InCoordBox xLo xHi x)
    {y : ℝ} (hy : 0 ≤ y) :
    InScaledBox xLo xHi (y • x) y := fun j ↦ by
  simp only [Pi.smul_apply, smul_eq_mul]
  exact ⟨(mul_le_mul_of_nonneg_right (hx j).1 hy).trans_eq (mul_comm _ _),
    (mul_comm y (x j)).symm ▸ mul_le_mul_of_nonneg_right (hx j).2 hy⟩

/-- Feasibility in `InScaledBox xLo xHi v y` at any strictly positive scale `0 < y` implies
`xLo j ≤ xHi j` for all coordinates `j`. -/
theorem InScaledBox.le_coord_of_nonneg {xLo xHi v : ι → ℝ} {y : ℝ}
    (hv : InScaledBox xLo xHi v y) (hy : 0 < y) :
    ∀ j, xLo j ≤ xHi j := fun j ↦ by
  have hxy : xLo j * y ≤ xHi j * y := (hv j).1.trans (hv j).2
  exact le_of_mul_le_mul_right hxy hy

/-- Summing disaggregated variables `v i` satisfying `InScaledBox xLo xHi (v i) (y i)` over a
unit-simplex weight vector `y` yields a point `∑ i, v i` in `InCoordBox xLo xHi`. -/
theorem InScaledBox.sum_inCoordBox {D : Type*} [Fintype D] {xLo xHi : ι → ℝ}
    {v : D → ι → ℝ} {y : D → ℝ} (hy : IsUnitSimplex y)
    (hv : ∀ i, InScaledBox xLo xHi (v i) (y i)) :
    InCoordBox xLo xHi (∑ i, v i) := fun j ↦ by
  have hlo : ∑ i, xLo j * y i ≤ ∑ i, v i j :=
    Finset.sum_le_sum fun i _ ↦ (hv i j).1
  have hhi : ∑ i, v i j ≤ ∑ i, xHi j * y i :=
    Finset.sum_le_sum fun i _ ↦ (hv i j).2
  simp only [Finset.sum_apply, ← Finset.mul_sum, hy.2, mul_one] at hlo hhi ⊢
  exact ⟨hlo, hhi⟩

/-- For `y ∈ [0, 1]`, any point `v` satisfying `InScaledBox xLo xHi v y` is coordinatewise bounded
between `min 0 (xLo j)` and `max 0 (xHi j)`. -/
theorem InScaledBox.bounds_of_unit_interval {xLo xHi v : ι → ℝ} {y : ℝ}
    (hv : InScaledBox xLo xHi v y) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (j : ι) :
    min 0 (xLo j) ≤ v j ∧ v j ≤ max 0 (xHi j) := by
  refine ⟨?_, ?_⟩
  · have hmin : min 0 (xLo j) ≤ 0 := min_le_left _ _
    have hle : min 0 (xLo j) ≤ xLo j := min_le_right _ _
    calc
      min 0 (xLo j) = min 0 (xLo j) * 1 := (mul_one _).symm
      _ ≤ min 0 (xLo j) * y := mul_le_mul_of_nonpos_left hy1 hmin
      _ ≤ xLo j * y := mul_le_mul_of_nonneg_right hle hy0
      _ ≤ v j := (hv j).1
  · have hmax : 0 ≤ max 0 (xHi j) := le_max_left _ _
    have hle : xHi j ≤ max 0 (xHi j) := le_max_right _ _
    calc
      v j ≤ xHi j * y := (hv j).2
      _ ≤ max 0 (xHi j) * y := mul_le_mul_of_nonneg_right hle hy0
      _ ≤ max 0 (xHi j) * 1 := mul_le_mul_of_nonneg_left hy1 hmax
      _ = max 0 (xHi j) := mul_one _

end Boxes

/-! ### 3. Single-disjunction sets and reformulation predicates -/

section Disjunctions

variable {ι D : Type*} {J : D → Type*}

/-- Feasibility of `x : ι → ℝ` in disjunct `i : D`: `x` lies in the coordinate box `[xLo, xHi]`
and satisfies all constraints `h i l x ≤ 0`. -/
def IsDisjunctFeasible (xLo xHi : ι → ℝ) (h : (i : D) → J i → (ι → ℝ) → ℝ)
    (i : D) (x : ι → ℝ) : Prop :=
  InCoordBox xLo xHi x ∧ ∀ l, h i l x ≤ 0

/-- Definitional equality for `IsDisjunctFeasible`. -/
theorem isDisjunctFeasible_def (xLo xHi : ι → ℝ) (h : (i : D) → J i → (ι → ℝ) → ℝ)
    (i : D) (x : ι → ℝ) :
    IsDisjunctFeasible xLo xHi h i x = (InCoordBox xLo xHi x ∧ ∀ l, h i l x ≤ 0) := by rfl

/-- Characterization of `IsDisjunctFeasible`. -/
@[grind =]
theorem isDisjunctFeasible_iff (xLo xHi : ι → ℝ) (h : (i : D) → J i → (ι → ℝ) → ℝ)
    (i : D) (x : ι → ℝ) :
    IsDisjunctFeasible xLo xHi h i x ↔ InCoordBox xLo xHi x ∧ ∀ l, h i l x ≤ 0 := Iff.rfl

/-- Feasible set of disjunct `i : D` inside the coordinate box `[xLo, xHi]`. -/
def disjunctSet (xLo xHi : ι → ℝ) (h : (i : D) → J i → (ι → ℝ) → ℝ)
    (i : D) : Set (ι → ℝ) :=
  {x | IsDisjunctFeasible xLo xHi h i x}

/-- Definitional equality for `disjunctSet`. -/
theorem disjunctSet_def (xLo xHi : ι → ℝ) (h : (i : D) → J i → (ι → ℝ) → ℝ) (i : D) :
    disjunctSet xLo xHi h i = {x | IsDisjunctFeasible xLo xHi h i x} := by rfl

/-- Membership characterization for `disjunctSet`. -/
@[simp, grind =]
theorem mem_disjunctSet_iff (xLo xHi : ι → ℝ) (h : (i : D) → J i → (ι → ℝ) → ℝ)
    (i : D) (x : ι → ℝ) :
    x ∈ disjunctSet xLo xHi h i ↔ IsDisjunctFeasible xLo xHi h i x := Iff.rfl

/-- Union of all disjunct feasible sets `disjunctSet xLo xHi h i` over `i : D`. -/
def disjunctionSet (xLo xHi : ι → ℝ) (h : (i : D) → J i → (ι → ℝ) → ℝ) : Set (ι → ℝ) :=
  ⋃ i, disjunctSet xLo xHi h i

/-- Definitional equality for `disjunctionSet`. -/
theorem disjunctionSet_def (xLo xHi : ι → ℝ) (h : (i : D) → J i → (ι → ℝ) → ℝ) :
    disjunctionSet xLo xHi h = ⋃ i, disjunctSet xLo xHi h i := by rfl

/-- Membership characterization for `disjunctionSet`. -/
@[grind =]
theorem mem_disjunctionSet_iff (xLo xHi : ι → ℝ) (h : (i : D) → J i → (ι → ℝ) → ℝ)
    (x : ι → ℝ) :
    x ∈ disjunctionSet xLo xHi h ↔ ∃ i, IsDisjunctFeasible xLo xHi h i x := by
  simp [disjunctionSet]

/-- Big-$M$ reformulation feasibility for a single disjunction: `x` lies in `[xLo, xHi]` and
`h i l x ≤ M i l * (1 - y i)` for all `i : D` and `l : J i`. -/
def IsBigMDisjunctionFeasible (xLo xHi : ι → ℝ) (h : (i : D) → J i → (ι → ℝ) → ℝ)
    (M : (i : D) → J i → ℝ) (x : ι → ℝ) (y : D → ℝ) : Prop :=
  InCoordBox xLo xHi x ∧ ∀ i l, h i l x ≤ M i l * (1 - y i)

/-- Definitional equality for `IsBigMDisjunctionFeasible`. -/
theorem isBigMDisjunctionFeasible_def (xLo xHi : ι → ℝ) (h : (i : D) → J i → (ι → ℝ) → ℝ)
    (M : (i : D) → J i → ℝ) (x : ι → ℝ) (y : D → ℝ) :
    IsBigMDisjunctionFeasible xLo xHi h M x y =
      (InCoordBox xLo xHi x ∧ ∀ i l, h i l x ≤ M i l * (1 - y i)) := by rfl

/-- Characterization of `IsBigMDisjunctionFeasible`. -/
@[grind =]
theorem isBigMDisjunctionFeasible_iff (xLo xHi : ι → ℝ) (h : (i : D) → J i → (ι → ℝ) → ℝ)
    (M : (i : D) → J i → ℝ) (x : ι → ℝ) (y : D → ℝ) :
    IsBigMDisjunctionFeasible xLo xHi h M x y ↔
      InCoordBox xLo xHi x ∧ ∀ i l, h i l x ≤ M i l * (1 - y i) := Iff.rfl

/-- Binary-multiplication reformulation feasibility for a single disjunction: `x` lies in
`[xLo, xHi]` and `y i * h i l x ≤ 0` for all `i : D` and `l : J i`. -/
def IsBinMulDisjunctionFeasible (xLo xHi : ι → ℝ) (h : (i : D) → J i → (ι → ℝ) → ℝ)
    (x : ι → ℝ) (y : D → ℝ) : Prop :=
  InCoordBox xLo xHi x ∧ ∀ i l, y i * h i l x ≤ 0

/-- Definitional equality for `IsBinMulDisjunctionFeasible`. -/
theorem isBinMulDisjunctionFeasible_def (xLo xHi : ι → ℝ) (h : (i : D) → J i → (ι → ℝ) → ℝ)
    (x : ι → ℝ) (y : D → ℝ) :
    IsBinMulDisjunctionFeasible xLo xHi h x y =
      (InCoordBox xLo xHi x ∧ ∀ i l, y i * h i l x ≤ 0) := by rfl

/-- Characterization of `IsBinMulDisjunctionFeasible`. -/
@[grind =]
theorem isBinMulDisjunctionFeasible_iff (xLo xHi : ι → ℝ) (h : (i : D) → J i → (ι → ℝ) → ℝ)
    (x : ι → ℝ) (y : D → ℝ) :
    IsBinMulDisjunctionFeasible xLo xHi h x y ↔
      InCoordBox xLo xHi x ∧ ∀ i l, y i * h i l x ≤ 0 := Iff.rfl

/-- Convex-combination lifted feasibility for a single disjunction: `x = ∑ i, y i • xCopy i`,
each copy `xCopy i` lies in `[xLo, xHi]`, and `y i * h i l (xCopy i) ≤ 0`. -/
def IsConvexCombDisjunctionFeasible [Fintype D] (xLo xHi : ι → ℝ)
    (h : (i : D) → J i → (ι → ℝ) → ℝ) (x : ι → ℝ) (xCopy : D → ι → ℝ) (y : D → ℝ) : Prop :=
  x = ∑ i, y i • xCopy i ∧ ∀ i, InCoordBox xLo xHi (xCopy i) ∧ ∀ l, y i * h i l (xCopy i) ≤ 0

/-- Definitional equality for `IsConvexCombDisjunctionFeasible`. -/
theorem isConvexCombDisjunctionFeasible_def [Fintype D] (xLo xHi : ι → ℝ)
    (h : (i : D) → J i → (ι → ℝ) → ℝ) (x : ι → ℝ) (xCopy : D → ι → ℝ) (y : D → ℝ) :
    IsConvexCombDisjunctionFeasible xLo xHi h x xCopy y =
      (x = ∑ i, y i • xCopy i ∧
        ∀ i, InCoordBox xLo xHi (xCopy i) ∧ ∀ l, y i * h i l (xCopy i) ≤ 0) := by rfl

/-- Characterization of `IsConvexCombDisjunctionFeasible`. -/
@[grind =]
theorem isConvexCombDisjunctionFeasible_iff [Fintype D] (xLo xHi : ι → ℝ)
    (h : (i : D) → J i → (ι → ℝ) → ℝ) (x : ι → ℝ) (xCopy : D → ι → ℝ) (y : D → ℝ) :
    IsConvexCombDisjunctionFeasible xLo xHi h x xCopy y ↔
      x = ∑ i, y i • xCopy i ∧
        ∀ i, InCoordBox xLo xHi (xCopy i) ∧ ∀ l, y i * h i l (xCopy i) ≤ 0 := Iff.rfl

/-- Hull reformulation feasibility for a single disjunction: `x = ∑ i, v i`, each disaggregated
vector `v i` satisfies `InScaledBox xLo xHi (v i) (y i)`, and the closure perspective
`TauCeti.realPerspective (h i l) (v i, y i) ≤ 0` holds for every constraint `l : J i`. -/
def IsHullDisjunctionFeasible [Fintype D] (xLo xHi : ι → ℝ)
    (h : (i : D) → J i → (ι → ℝ) → ℝ) (x : ι → ℝ) (v : D → ι → ℝ) (y : D → ℝ) : Prop :=
  x = ∑ i, v i ∧
    ∀ i, InScaledBox xLo xHi (v i) (y i) ∧ ∀ l, TauCeti.realPerspective (h i l) (v i, y i) ≤ 0

/-- Definitional equality for `IsHullDisjunctionFeasible`. -/
theorem isHullDisjunctionFeasible_def [Fintype D] (xLo xHi : ι → ℝ)
    (h : (i : D) → J i → (ι → ℝ) → ℝ) (x : ι → ℝ) (v : D → ι → ℝ) (y : D → ℝ) :
    IsHullDisjunctionFeasible xLo xHi h x v y =
      (x = ∑ i, v i ∧
        ∀ i, InScaledBox xLo xHi (v i) (y i) ∧
          ∀ l, TauCeti.realPerspective (h i l) (v i, y i) ≤ 0) := by rfl

/-- Characterization of `IsHullDisjunctionFeasible`. -/
@[grind =]
theorem isHullDisjunctionFeasible_iff [Fintype D] (xLo xHi : ι → ℝ)
    (h : (i : D) → J i → (ι → ℝ) → ℝ) (x : ι → ℝ) (v : D → ι → ℝ) (y : D → ℝ) :
    IsHullDisjunctionFeasible xLo xHi h x v y ↔
      x = ∑ i, v i ∧
        ∀ i, InScaledBox xLo xHi (v i) (y i) ∧
          ∀ l, TauCeti.realPerspective (h i l) (v i, y i) ≤ 0 := Iff.rfl

/-- Any Hull-feasible point `x` paired with a unit-simplex weight vector `y` lies in the
coordinate box `InCoordBox xLo xHi`. -/
theorem IsHullDisjunctionFeasible.inCoordBox [Fintype D] {xLo xHi : ι → ℝ}
    {h : (i : D) → J i → (ι → ℝ) → ℝ} {x : ι → ℝ} {v : D → ι → ℝ} {y : D → ℝ}
    (hx : IsHullDisjunctionFeasible xLo xHi h x v y) (hy : IsUnitSimplex y) :
    InCoordBox xLo xHi x := by
  rw [hx.1]
  exact InScaledBox.sum_inCoordBox hy fun i ↦ (hx.2 i).1

end Disjunctions

/-! ### 4. Furman $\varepsilon$-perspective approximation -/

section FurmanPerspective

/-- Furman's regularized perspective scale `(1 - ε) * y + ε`. -/
def furmanScale (ε y : ℝ) : ℝ :=
  (1 - ε) * y + ε

/-- Definitional equality for `furmanScale`. -/
theorem furmanScale_def (ε y : ℝ) : furmanScale ε y = (1 - ε) * y + ε := by rfl

/-- Evaluation formula for `furmanScale`. -/
@[grind =]
theorem furmanScale_apply (ε y : ℝ) : furmanScale ε y = (1 - ε) * y + ε := by rfl

/-- Alternative form `furmanScale ε y = y + ε * (1 - y)`. -/
theorem furmanScale_eq_add (ε y : ℝ) : furmanScale ε y = y + ε * (1 - y) := by
  simp only [furmanScale_apply]
  ring

/-- At `y = 0`, `furmanScale ε 0 = ε`. -/
@[grind =]
theorem furmanScale_zero (ε : ℝ) : furmanScale ε 0 = ε := by
  simp [furmanScale_apply]

/-- At `y = 1`, `furmanScale ε 1 = 1`. -/
@[grind =]
theorem furmanScale_one (ε : ℝ) : furmanScale ε 1 = 1 := by
  simp [furmanScale_apply]

/-- For `0 < ε` and `y ∈ [0, 1]`, Furman's regularized scale `furmanScale ε y` is strictly
positive. -/
theorem furmanScale_pos {ε y : ℝ} (hε : 0 < ε) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 < furmanScale ε y := by
  rw [furmanScale_eq_add]
  rcases eq_or_lt_of_le hy1 with rfl | hy1'
  · simp
  · exact add_pos_of_nonneg_of_pos hy0 (mul_pos hε (sub_pos.mpr hy1'))

/-- Monotonicity of `furmanScale ε y` in `ε` whenever `y ≤ 1`. -/
theorem furmanScale_mono_eps {ε₁ ε₂ y : ℝ} (hε : ε₁ ≤ ε₂) (hy1 : y ≤ 1) :
    furmanScale ε₁ y ≤ furmanScale ε₂ y := by
  rw [furmanScale_eq_add, furmanScale_eq_add]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hε (sub_nonneg.mpr hy1)) y

/-- Furman's $\varepsilon$-approximation to the closure of the perspective of `g : E → ℝ`:
`furmanScale ε y * g ((furmanScale ε y)⁻¹ • v) - ε * g 0 * (1 - y)`. -/
noncomputable def furmanPerspective {E : Type*} [Zero E] [SMul ℝ E] (ε : ℝ) (g : E → ℝ) (v : E)
    (y : ℝ) : ℝ :=
  furmanScale ε y * g ((furmanScale ε y)⁻¹ • v) - ε * g 0 * (1 - y)

/-- Definitional equality for `furmanPerspective`. -/
theorem furmanPerspective_def {E : Type*} [Zero E] [SMul ℝ E] (ε : ℝ) (g : E → ℝ) (v : E)
    (y : ℝ) :
    furmanPerspective ε g v y =
      furmanScale ε y * g ((furmanScale ε y)⁻¹ • v) - ε * g 0 * (1 - y) := by rfl

/-- Evaluation formula for `furmanPerspective`. -/
@[grind =]
theorem furmanPerspective_apply {E : Type*} [Zero E] [SMul ℝ E] (ε : ℝ) (g : E → ℝ) (v : E)
    (y : ℝ) :
    furmanPerspective ε g v y =
      furmanScale ε y * g ((furmanScale ε y)⁻¹ • v) - ε * g 0 * (1 - y) := by rfl

/-- At `(v, y) = (0, 0)`, Furman's $\varepsilon$-perspective evaluates to `0` for every `ε : ℝ`. -/
@[grind =]
theorem furmanPerspective_zero_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ε : ℝ) (g : E → ℝ) :
    furmanPerspective ε g 0 0 = 0 := by
  simp [furmanPerspective_apply, furmanScale_zero]

/-- At `y = 1`, Furman's $\varepsilon$-perspective recovers `g v` for every `ε : ℝ`. -/
@[grind =]
theorem furmanPerspective_one {E : Type*} [MulAction ℝ E] [Zero E] (ε : ℝ) (g : E → ℝ)
    (v : E) :
    furmanPerspective ε g v 1 = g v := by
  simp [furmanPerspective_apply, furmanScale_one]

end FurmanPerspective

end PaperLib.Optimization
