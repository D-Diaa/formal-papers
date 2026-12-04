module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Tent-Transformed Rank-1 Lattice Rules and Algebraic-Decay Weights

This module develops the foundational definitions and Fourier–analytic identities for
tent-transformed rank-1 lattice point sets in quasi-Monte Carlo integration (Hickernell, Kritzer,
Kuo, and Nuyens, *Math. Comp.* 2012; Dick, Nuyens, and Pillichshammer, *J. Complexity* 2014;
Sloan and Joe, *Lattice Methods for Multiple Integration*, 1994).

## Main declarations

- `QMC.tentMap`, `QMC.tentMapMulti`: univariate and multivariate tent transformations
  `x ↦ 1 - |2x - 1|` on `[0, 1]` and `[0, 1]^s`, with symmetry and cosine-folding identities
  `QMC.cos_pi_mul_tentMap` and `QMC.cos_int_pi_mul_tentMap`.
- `QMC.fractLatticePoint`, `QMC.tentLatticePoint`: `N`-point rank-1 lattice nodes
  `{n g / N}` and their tent-transformed counterparts in `[0, 1]^s`.
- `QMC.boxClosed`, `QMC.boxScale`, `QMC.tentLatticeBoxPoint`: closed axis-aligned boxes
  `∏_j [a_j, b_j]`, affine rescaling from `[0, 1]^s`, and cosine evaluation
  `QMC.cos_scaled_tentLatticeBoxPoint` for half-period cosine series on boxes.
- `QMC.dualLattice`, `QMC.rootOfUnity_sum_eq_ite`, `QMC.rootOfUnity_sum_dualLattice`: dual
  lattice `{h ∈ ℤ^s : N ∣ h · g}` and exact character-sum orthogonality.
- `QMC.supportCard`, `QMC.algDecayWeight1D`, `QMC.algDecayWeight`,
  `QMC.tsum_algDecayWeight_eq_prod`: coordinate support cardinality and product-form algebraic
  decay weights `∏_j (1 + γ_j |k_j|^{-2α})` with closed-form Riemann zeta evaluation for
  `α > 1 / 2`.
- `QMC.tentLattice_witness_nontrivial`: explicit non-degenerate verification for `s = 2`, `N = 5`,
  and generating vector `g = (1, 2)`.
-/

public section

open scoped BigOperators

namespace QMC

/-! ### Tent transformation and cosine folding -/

/-- Univariate tent transformation `φ(x) = 1 - |2x - 1|`, mapping `[0, 1]` onto `[0, 1]`
symmetrically about `x = 1 / 2`. -/
def tentMap (x : ℝ) : ℝ :=
  1 - |2 * x - 1|

theorem tentMap_def : tentMap = fun x ↦ 1 - |2 * x - 1| := by
  unfold tentMap
  rfl

@[simp, grind =]
theorem tentMap_apply (x : ℝ) : tentMap x = 1 - |2 * x - 1| := by
  unfold tentMap
  rfl

theorem tentMap_zero : tentMap 0 = 0 := by
  norm_num [tentMap_apply]

theorem tentMap_one : tentMap 1 = 0 := by
  norm_num [tentMap_apply]

theorem tentMap_half : tentMap (1 / 2) = 1 := by
  norm_num [tentMap_apply]

/-- The tent map takes nonnegative values on `[0, 1]`. -/
theorem tentMap_nonneg {x : ℝ} (hx : x ∈ Set.Icc 0 1) : 0 ≤ tentMap x := by
  have habs : |2 * x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  linarith [tentMap_apply x]

/-- The tent map is bounded above by `1` everywhere on `ℝ`. -/
theorem tentMap_le_one (x : ℝ) : tentMap x ≤ 1 := by
  linarith [abs_nonneg (2 * x - 1), tentMap_apply x]

/-- The tent map maps `[0, 1]` into `[0, 1]`. -/
theorem tentMap_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 1) : tentMap x ∈ Set.Icc 0 1 :=
  ⟨tentMap_nonneg hx, tentMap_le_one x⟩

/-- Reflection symmetry `φ(1 - x) = φ(x)` of the tent map about `x = 1 / 2`. -/
theorem tentMap_symm (x : ℝ) : tentMap (1 - x) = tentMap x := by
  simp only [tentMap_apply]
  have h : 2 * (1 - x) - 1 = -(2 * x - 1) := by ring
  rw [h, abs_neg]

/-- Integer-frequency cosine folding identity: `cos(π k φ(y)) = cos(2 π k y)` for all `k ∈ ℤ`
and `y ∈ [0, 1]`. -/
theorem cos_int_pi_mul_tentMap (k : ℤ) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    Real.cos (Real.pi * (k : ℝ) * tentMap y) = Real.cos (2 * Real.pi * (k : ℝ) * y) := by
  have h0 : 0 ≤ y := hy.1
  rcases le_or_gt y (1 / 2) with hy1 | hy2
  · have habs : |2 * y - 1| = 1 - 2 * y := by
      rw [abs_of_nonpos (by linarith)]
      ring
    have htent : tentMap y = 2 * y := by
      rw [tentMap_apply, habs]
      ring
    rw [htent]
    congr 1
    ring
  · have habs : |2 * y - 1| = 2 * y - 1 := abs_of_pos (by linarith)
    have htent : tentMap y = 2 - 2 * y := by
      rw [tentMap_apply, habs]
      ring
    have harg : Real.pi * (k : ℝ) * tentMap y =
        -(2 * Real.pi * (k : ℝ) * y) + (k : ℝ) * (2 * Real.pi) := by
      rw [htent]
      ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]

/-- Natural-frequency cosine folding identity: `cos(π k φ(y)) = cos(2 π k y)` for all `k ∈ ℕ`
and `y ∈ [0, 1]`. -/
theorem cos_pi_mul_tentMap (k : ℕ) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    Real.cos (Real.pi * (k : ℝ) * tentMap y) = Real.cos (2 * Real.pi * (k : ℝ) * y) := by
  simpa using cos_int_pi_mul_tentMap (k : ℤ) hy

/-! ### Closed boxes, affine box scaling, and multivariate tent map -/

/-- Closed axis-aligned box `∏_{j=1}^s [a_j, b_j]` in `ℝ^s`. -/
def boxClosed {s : ℕ} (a b : Fin s → ℝ) : Set (Fin s → ℝ) :=
  Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j)

theorem boxClosed_def {s : ℕ} (a b : Fin s → ℝ) :
    boxClosed a b = Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j) := by
  unfold boxClosed
  rfl

@[simp, grind =]
theorem mem_boxClosed_iff {s : ℕ} (a b x : Fin s → ℝ) :
    x ∈ boxClosed a b ↔ ∀ j, x j ∈ Set.Icc (a j) (b j) := by
  rw [boxClosed_def, Set.mem_univ_pi]

/-- Coordinatewise tent transformation on `ℝ^s`. -/
def tentMapMulti {s : ℕ} (x : Fin s → ℝ) : Fin s → ℝ :=
  fun j ↦ tentMap (x j)

theorem tentMapMulti_def {s : ℕ} :
    (tentMapMulti : (Fin s → ℝ) → Fin s → ℝ) = fun x j ↦ tentMap (x j) := by
  unfold tentMapMulti
  rfl

@[simp, grind =]
theorem tentMapMulti_apply {s : ℕ} (x : Fin s → ℝ) (j : Fin s) :
    tentMapMulti x j = tentMap (x j) := by
  unfold tentMapMulti
  rfl

/-- The multivariate tent map carries `[0, 1]^s` into `[0, 1]^s`. -/
theorem tentMapMulti_mem_boxClosed {s : ℕ} {x : Fin s → ℝ} (hx : ∀ j, x j ∈ Set.Icc 0 1) :
    tentMapMulti x ∈ boxClosed (fun _ ↦ 0) (fun _ ↦ 1) := by
  rw [mem_boxClosed_iff]
  exact fun j ↦ tentMap_mem_Icc (hx j)

/-- Affine map rescaling `[0, 1]^s` onto `∏_{j=1}^s [a_j, b_j]`
via `x_j ↦ x_j (b_j - a_j) + a_j`. -/
def boxScale {s : ℕ} (a b : Fin s → ℝ) (x : Fin s → ℝ) : Fin s → ℝ :=
  fun j ↦ x j * (b j - a j) + a j

theorem boxScale_def {s : ℕ} (a b : Fin s → ℝ) :
    boxScale a b = fun x j ↦ x j * (b j - a j) + a j := by
  unfold boxScale
  rfl

@[simp, grind =]
theorem boxScale_apply {s : ℕ} (a b x : Fin s → ℝ) (j : Fin s) :
    boxScale a b x j = x j * (b j - a j) + a j := by
  unfold boxScale
  rfl

/-- Affine box rescaling maps `[0, 1]^s` into `boxClosed a b` whenever `a_j ≤ b_j` for all `j`. -/
theorem boxScale_mem_boxClosed {s : ℕ} {a b x : Fin s → ℝ}
    (hab : ∀ j, a j ≤ b j) (hx : ∀ j, x j ∈ Set.Icc 0 1) :
    boxScale a b x ∈ boxClosed a b := by
  rw [mem_boxClosed_iff]
  intro j
  have hlen : 0 ≤ b j - a j := sub_nonneg.mpr (hab j)
  have hlo : 0 ≤ x j * (b j - a j) := mul_nonneg (hx j).1 hlen
  have hhi : x j * (b j - a j) ≤ 1 * (b j - a j) := mul_le_mul_of_nonneg_right (hx j).2 hlen
  exact ⟨by linarith [boxScale_apply a b x j], by linarith [boxScale_apply a b x j]⟩

/-- Normalizing coordinate `j` of `boxScale a b x` recovers `x_j` when `a_j ≠ b_j`. -/
theorem boxScale_sub_div {s : ℕ} {a b : Fin s → ℝ} (x : Fin s → ℝ) {j : Fin s} (hj : a j ≠ b j) :
    (boxScale a b x j - a j) / (b j - a j) = x j := by
  have hne : b j - a j ≠ 0 := sub_ne_zero.mpr hj.symm
  simp [boxScale_apply, mul_div_cancel_right₀ _ hne]

/-! ### Rank-1 lattice points and tent-transformed lattice rules -/

/-- The `n`-th node of an `N`-point rank-1 lattice rule with generating vector `g ∈ ℤ^s`,
defined coordinatewise by fractional parts `{n g_j / N}`. -/
noncomputable def fractLatticePoint {s : ℕ} (g : Fin s → ℤ) (N n : ℕ) : Fin s → ℝ :=
  fun j ↦ Int.fract ((n : ℝ) * (g j : ℝ) / (N : ℝ))

theorem fractLatticePoint_def {s : ℕ} (g : Fin s → ℤ) (N n : ℕ) :
    fractLatticePoint g N n = fun j ↦ Int.fract ((n : ℝ) * (g j : ℝ) / (N : ℝ)) := by
  unfold fractLatticePoint
  rfl

@[simp, grind =]
theorem fractLatticePoint_apply {s : ℕ} (g : Fin s → ℤ) (N n : ℕ) (j : Fin s) :
    fractLatticePoint g N n j = Int.fract ((n : ℝ) * (g j : ℝ) / (N : ℝ)) := by
  unfold fractLatticePoint
  rfl

/-- Every coordinate of a rank-1 lattice node is nonnegative. -/
theorem fractLatticePoint_nonneg {s : ℕ} (g : Fin s → ℤ) (N n : ℕ) (j : Fin s) :
    0 ≤ fractLatticePoint g N n j :=
  Int.fract_nonneg _

/-- Every coordinate of a rank-1 lattice node is strictly less than `1`. -/
theorem fractLatticePoint_lt_one {s : ℕ} (g : Fin s → ℤ) (N n : ℕ) (j : Fin s) :
    fractLatticePoint g N n j < 1 :=
  Int.fract_lt_one _

/-- Every coordinate of a rank-1 lattice node belongs to `[0, 1]`. -/
theorem fractLatticePoint_mem_Icc {s : ℕ} (g : Fin s → ℤ) (N n : ℕ) (j : Fin s) :
    fractLatticePoint g N n j ∈ Set.Icc 0 1 :=
  ⟨fractLatticePoint_nonneg g N n j, (fractLatticePoint_lt_one g N n j).le⟩

/-- The `n`-th tent-transformed rank-1 lattice node `φ({n g / N})` in `[0, 1]^s`. -/
noncomputable def tentLatticePoint {s : ℕ} (g : Fin s → ℤ) (N n : ℕ) : Fin s → ℝ :=
  tentMapMulti (fractLatticePoint g N n)

theorem tentLatticePoint_def {s : ℕ} (g : Fin s → ℤ) (N n : ℕ) :
    tentLatticePoint g N n = tentMapMulti (fractLatticePoint g N n) := by
  unfold tentLatticePoint
  rfl

@[simp, grind =]
theorem tentLatticePoint_apply {s : ℕ} (g : Fin s → ℤ) (N n : ℕ) (j : Fin s) :
    tentLatticePoint g N n j = tentMap (fractLatticePoint g N n j) := by
  unfold tentLatticePoint
  rfl

/-- Every coordinate of a tent-transformed rank-1 lattice node belongs to `[0, 1]`. -/
theorem tentLatticePoint_mem_Icc {s : ℕ} (g : Fin s → ℤ) (N n : ℕ) (j : Fin s) :
    tentLatticePoint g N n j ∈ Set.Icc 0 1 :=
  tentMap_mem_Icc (fractLatticePoint_mem_Icc g N n j)

/-- The `n`-th tent-transformed rank-1 lattice node rescaled onto `boxClosed a b`. -/
noncomputable def tentLatticeBoxPoint {s : ℕ} (g : Fin s → ℤ) (N n : ℕ) (a b : Fin s → ℝ) :
    Fin s → ℝ :=
  boxScale a b (tentLatticePoint g N n)

theorem tentLatticeBoxPoint_def {s : ℕ} (g : Fin s → ℤ) (N n : ℕ) (a b : Fin s → ℝ) :
    tentLatticeBoxPoint g N n a b = boxScale a b (tentLatticePoint g N n) := by
  unfold tentLatticeBoxPoint
  rfl

@[simp, grind =]
theorem tentLatticeBoxPoint_apply {s : ℕ} (g : Fin s → ℤ) (N n : ℕ) (a b : Fin s → ℝ) (j : Fin s) :
    tentLatticeBoxPoint g N n a b j = tentLatticePoint g N n j * (b j - a j) + a j := by
  unfold tentLatticeBoxPoint
  rfl

/-- Every rescaled tent-transformed rank-1 lattice node lies in `boxClosed a b` when `a ≤ b`. -/
theorem tentLatticeBoxPoint_mem_boxClosed {s : ℕ} (g : Fin s → ℤ) (N n : ℕ) {a b : Fin s → ℝ}
    (hab : ∀ j, a j ≤ b j) :
    tentLatticeBoxPoint g N n a b ∈ boxClosed a b :=
  boxScale_mem_boxClosed hab (tentLatticePoint_mem_Icc g N n)

/-- Half-period cosine evaluation at a rescaled tent-transformed rank-1 lattice node:
`cos(π k (x_j^{(n)} - a_j) / (b_j - a_j)) = cos(2 π k n g_j / N)` whenever `a_j ≠ b_j`. -/
theorem cos_scaled_tentLatticeBoxPoint {s : ℕ} (g : Fin s → ℤ) (N n : ℕ) {a b : Fin s → ℝ}
    {j : Fin s} (hj : a j ≠ b j) (k : ℤ) :
    Real.cos (Real.pi * (k : ℝ) * ((tentLatticeBoxPoint g N n a b j - a j) / (b j - a j))) =
      Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) * (g j : ℝ) / (N : ℝ)) := by
  rw [tentLatticeBoxPoint_def, boxScale_sub_div _ hj, tentLatticePoint_apply,
    cos_int_pi_mul_tentMap k (fractLatticePoint_mem_Icc g N n j), fractLatticePoint_apply]
  set x : ℝ := (n : ℝ) * (g j : ℝ) / (N : ℝ)
  have harg : 2 * Real.pi * (k : ℝ) * Int.fract x =
      2 * Real.pi * (k : ℝ) * x + ((-k * ⌊x⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
    unfold Int.fract
    push_cast
    ring
  rw [harg, Real.cos_add_int_mul_two_pi]
  congr 1
  dsimp [x]
  ring

/-! ### Dual lattice and root-of-unity character sums -/

/-- Dual lattice `Λ^⊥(g, N) = {h ∈ ℤ^s : N ∣ ∑_{j=1}^s h_j g_j}` of a rank-1 lattice rule. -/
def dualLattice {s : ℕ} (g : Fin s → ℤ) (N : ℕ) : Set (Fin s → ℤ) :=
  {h | (N : ℤ) ∣ ∑ j : Fin s, h j * g j}

theorem dualLattice_def {s : ℕ} (g : Fin s → ℤ) (N : ℕ) :
    dualLattice g N = {h | (N : ℤ) ∣ ∑ j : Fin s, h j * g j} := by
  unfold dualLattice
  rfl

@[simp, grind =]
theorem mem_dualLattice_iff {s : ℕ} (g : Fin s → ℤ) (N : ℕ) (h : Fin s → ℤ) :
    h ∈ dualLattice g N ↔ (N : ℤ) ∣ ∑ j : Fin s, h j * g j :=
  Iff.rfl

/-- Decidability of membership in the dual lattice `Λ^⊥(g, N)`. -/
instance instDecidableMemDualLattice {s : ℕ} (g : Fin s → ℤ) (N : ℕ) (h : Fin s → ℤ) :
    Decidable (h ∈ dualLattice g N) :=
  decidable_of_iff ((N : ℤ) ∣ ∑ j : Fin s, h j * g j) (mem_dualLattice_iff g N h).symm

/-- The zero frequency vector lies in the dual lattice. -/
theorem zero_mem_dualLattice {s : ℕ} (g : Fin s → ℤ) (N : ℕ) :
    (0 : Fin s → ℤ) ∈ dualLattice g N := by
  simp

/-- The dual lattice is closed under negation. -/
theorem neg_mem_dualLattice {s : ℕ} {g : Fin s → ℤ} {N : ℕ} {h : Fin s → ℤ}
    (hh : h ∈ dualLattice g N) :
    -h ∈ dualLattice g N := by
  rw [mem_dualLattice_iff] at hh ⊢
  have hsum : (∑ j : Fin s, (-h) j * g j) = -(∑ j : Fin s, h j * g j) := by
    simp [Finset.sum_neg_distrib]
  rw [hsum]
  exact dvd_neg.mpr hh

/-- The dual lattice is closed under addition. -/
theorem add_mem_dualLattice {s : ℕ} {g : Fin s → ℤ} {N : ℕ} {h₁ h₂ : Fin s → ℤ}
    (hh₁ : h₁ ∈ dualLattice g N) (hh₂ : h₂ ∈ dualLattice g N) :
    h₁ + h₂ ∈ dualLattice g N := by
  rw [mem_dualLattice_iff] at hh₁ hh₂ ⊢
  have hsum : (∑ j : Fin s, (h₁ + h₂) j * g j) =
      (∑ j : Fin s, h₁ j * g j) + ∑ j : Fin s, h₂ j * g j := by
    simp [add_mul, Finset.sum_add_distrib]
  rw [hsum]
  exact dvd_add hh₁ hh₂

/-- The dual lattice is closed under subtraction. -/
theorem sub_mem_dualLattice {s : ℕ} {g : Fin s → ℤ} {N : ℕ} {h₁ h₂ : Fin s → ℤ}
    (hh₁ : h₁ ∈ dualLattice g N) (hh₂ : h₂ ∈ dualLattice g N) :
    h₁ - h₂ ∈ dualLattice g N := by
  rw [sub_eq_add_neg]
  exact add_mem_dualLattice hh₁ (neg_mem_dualLattice hh₂)

/-- Orthogonality of `N`-th roots of unity: for `0 < N` and `m ∈ ℤ`, the normalized sum
`(1 / N) ∑_{n=0}^{N-1} exp(2 π i n m / N)` equals `1` if `N ∣ m` and `0` otherwise. -/
theorem rootOfUnity_sum_eq_ite {N : ℕ} (hN : 0 < N) (m : ℤ) :
    (1 / (N : ℂ)) * ∑ n ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (m : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ m then 1 else 0 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))
  have hterm : ∀ n : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (m : ℂ) / (N : ℂ)) = ζ ^ n := by
    intro n
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    have hζ : ζ = 1 := by
      dsimp [ζ]
      have harg : 2 * Real.pi * Complex.I * (((N : ℤ) * q : ℤ) : ℂ) / (N : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hN_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ, hN_ne]
  · have hζ_ne : ζ ≠ 1 := by
      intro hζ
      rw [Complex.exp_eq_one_iff] at hζ
      rcases hζ with ⟨q, hq⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul : (m : ℂ) = (((N : ℤ) * q : ℤ) : ℂ) := by
        have hq' : 2 * Real.pi * Complex.I * (m : ℂ) =
            2 * Real.pi * Complex.I * (((N : ℤ) * q : ℤ) : ℂ) := by
          calc 2 * Real.pi * Complex.I * (m : ℂ)
              = (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) * (N : ℂ) := by
                rw [div_mul_cancel₀ _ hN_ne]
            _ = ((q : ℂ) * (2 * Real.pi * Complex.I)) * (N : ℂ) := by rw [hq]
            _ = 2 * Real.pi * Complex.I * (((N : ℤ) * q : ℤ) : ℂ) := by
                push_cast
                ring
        exact mul_left_cancel₀ hpi hq'
      exact hdvd ⟨q, Int.cast_injective hmul⟩
    have hζ_pow : ζ ^ N = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : (∑ n ∈ Finset.range N, ζ ^ n) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζ_pow, sub_self]
    have hsum_zero : ∑ n ∈ Finset.range N, ζ ^ n = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)
    rw [hsum_zero, mul_zero]

/-- Character-sum indicator of the dual lattice `Λ^⊥(g, N)`. -/
theorem rootOfUnity_sum_dualLattice {s N : ℕ} (hN : 0 < N) (g h : Fin s → ℤ) :
    (1 / (N : ℂ)) * ∑ n ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) *
        ((∑ j : Fin s, h j * g j : ℤ) : ℂ) / (N : ℂ)) =
      if h ∈ dualLattice g N then 1 else 0 := by
  simpa [mem_dualLattice_iff] using rootOfUnity_sum_eq_ite hN (∑ j : Fin s, h j * g j)

/-! ### Support cardinality and algebraic-decay product weights -/

/-- Number of nonzero coordinates `|{j : k_j ≠ 0}|` of an integer multi-index `k ∈ ℤ^s`. -/
def supportCard {s : ℕ} (k : Fin s → ℤ) : ℕ :=
  (Finset.univ.filter fun j ↦ k j ≠ 0).card

theorem supportCard_def {s : ℕ} (k : Fin s → ℤ) :
    supportCard k = (Finset.univ.filter fun j ↦ k j ≠ 0).card := by
  unfold supportCard
  rfl

@[simp, grind =]
theorem supportCard_zero (s : ℕ) : supportCard (0 : Fin s → ℤ) = 0 := by
  simp [supportCard_def]

@[simp, grind =]
theorem supportCard_neg {s : ℕ} (k : Fin s → ℤ) : supportCard (-k) = supportCard k := by
  simp [supportCard_def]

/-- Support cardinality of an integer-cast natural multi-index coincides with the number of
nonzero coordinates. -/
theorem supportCard_natAbs {s : ℕ} (k : Fin s → ℕ) :
    supportCard (fun j ↦ (k j : ℤ)) = (Finset.univ.filter fun j ↦ k j ≠ 0).card := by
  simp [supportCard_def]

/-- The support cardinality of a vector in `ℤ^s` is at most `s`. -/
theorem supportCard_le {s : ℕ} (k : Fin s → ℤ) : supportCard k ≤ s := by
  simpa [supportCard_def] using (Finset.card_filter_le Finset.univ fun j : Fin s ↦ k j ≠ 0)

/-- Univariate algebraic-decay Fourier weight `r_1(α, γ; k)` equal to `1` for `k = 0` and
`γ |k|^{-2α}` for `k ≠ 0`. -/
noncomputable def algDecayWeight1D (α γ : ℝ) (k : ℤ) : ℝ :=
  if k = 0 then 1 else γ * (|k| : ℝ) ^ (-2 * α)

theorem algDecayWeight1D_def (α γ : ℝ) (k : ℤ) :
    algDecayWeight1D α γ k = if k = 0 then 1 else γ * (|k| : ℝ) ^ (-2 * α) := by
  unfold algDecayWeight1D
  rfl

@[simp, grind =]
theorem algDecayWeight1D_zero (α γ : ℝ) : algDecayWeight1D α γ 0 = 1 := by
  unfold algDecayWeight1D
  rfl

/-- Evaluation of `algDecayWeight1D` at nonzero frequencies `k ≠ 0`. -/
theorem algDecayWeight1D_of_ne_zero (α γ : ℝ) {k : ℤ} (hk : k ≠ 0) :
    algDecayWeight1D α γ k = γ * (|k| : ℝ) ^ (-2 * α) := by
  rw [algDecayWeight1D_def, ite_eq_right]
  intro h
  exact absurd h hk

@[simp, grind =]
theorem algDecayWeight1D_neg (α γ : ℝ) (k : ℤ) :
    algDecayWeight1D α γ (-k) = algDecayWeight1D α γ k := by
  by_cases hk : k = 0 <;> simp [algDecayWeight1D_def, hk]

/-- Positivity of `algDecayWeight1D` for strictly positive coordinate weight `γ > 0`. -/
theorem algDecayWeight1D_pos {α γ : ℝ} (hγ : 0 < γ) (k : ℤ) :
    0 < algDecayWeight1D α γ k := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [algDecayWeight1D_of_ne_zero α γ hk]
    have habs : (0 : ℝ) < (|k| : ℝ) := by exact_mod_cast abs_pos.mpr hk
    exact mul_pos hγ (Real.rpow_pos_of_pos habs _)

/-- Nonnegativity of `algDecayWeight1D` for nonnegative coordinate weight `γ ≥ 0`. -/
theorem algDecayWeight1D_nonneg {α γ : ℝ} (hγ : 0 ≤ γ) (k : ℤ) :
    0 ≤ algDecayWeight1D α γ k := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [algDecayWeight1D_of_ne_zero α γ hk]
    exact mul_nonneg hγ (Real.rpow_nonneg (by positivity) _)

private lemma hasSum_inv_nat_rpow_zeta {α : ℝ} (hα : 1 / 2 < α) :
    HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else ((n : ℝ) ^ (2 * α))⁻¹)
      (riemannZeta (2 * α)).re := by
  have hs : 1 < ((2 * α : ℝ) : ℂ).re := by
    simp
    linarith
  have hzeta := Complex.reCLM.hasSum (LSeriesHasSum_one hs)
  rw [Complex.reCLM_apply, Complex.ofReal_mul, Complex.ofReal_ofNat] at hzeta
  convert hzeta using 1
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte, Complex.reCLM_apply, LSeries.term_of_ne_zero hn,
      Pi.one_apply, one_div]
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_inv, Complex.ofReal_re]

/-- Summability of the univariate algebraic-decay Fourier weight over `ℤ` for `α > 1 / 2`. -/
theorem summable_algDecayWeight1D {α : ℝ} (hα : 1 / 2 < α) (γ : ℝ) :
    Summable (algDecayWeight1D α γ) := by
  set g : ℕ → ℝ := fun n ↦ if n = 0 then (0 : ℝ) else ((n : ℝ) ^ (2 * α))⁻¹
  have hg : Summable g := (hasSum_inv_nat_rpow_zeta hα).summable
  have hnat : Summable (fun n : ℕ ↦ algDecayWeight1D α γ (n : ℤ)) := by
    have h0 : Summable (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) :=
      (hasSum_ite_eq 0 1).summable
    convert h0.add (hg.mul_left γ) using 1
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [g]
    · have hnz : (n : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hn
      rw [algDecayWeight1D_of_ne_zero α γ hnz]
      simp only [hn, ↓reduceIte, zero_add, g, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      rw [show (-2 * α : ℝ) = -(2 * α) by ring, Real.rpow_neg (Nat.cast_nonneg n)]
  have hneg : Summable (fun n : ℕ ↦ algDecayWeight1D α γ (-(n : ℤ))) := by
    simpa [algDecayWeight1D_neg] using hnat
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, hneg⟩

/-- Exact Riemann zeta evaluation `∑_{k ∈ ℤ} r_1(α, γ; k) = 1 + 2 γ Re(ζ(2α))` for `α > 1 / 2`. -/
theorem tsum_algDecayWeight1D_eq_zeta {α : ℝ} (hα : 1 / 2 < α) (γ : ℝ) :
    ∑' k : ℤ, algDecayWeight1D α γ k = 1 + 2 * γ * (riemannZeta (2 * α)).re := by
  set g : ℕ → ℝ := fun n ↦ if n = 0 then (0 : ℝ) else ((n : ℝ) ^ (2 * α))⁻¹
  have hg : HasSum g (riemannZeta (2 * α)).re := hasSum_inv_nat_rpow_zeta hα
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (algDecayWeight1D_neg α γ)
    (summable_algDecayWeight1D hα γ), algDecayWeight1D_zero, nsmul_eq_mul, Nat.cast_ofNat]
  have hpnat : (∑' n : ℕ+, algDecayWeight1D α γ (n : ℤ)) = ∑' n : ℕ+, γ * g n := by
    refine tsum_congr fun n ↦ ?_
    have hnz : ((n : ℕ) : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr n.ne_zero
    rw [algDecayWeight1D_of_ne_zero α γ hnz]
    simp only [n.ne_zero, ↓reduceIte, g, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (n : ℕ) : (0 : ℝ) ≤ (n : ℕ))]
    rw [show (-2 * α : ℝ) = -(2 * α) by ring, Real.rpow_neg (Nat.cast_nonneg (n : ℕ))]
  rw [hpnat, tsum_pnat_eq_tsum_of_eq_zero (f := fun n : ℕ ↦ γ * g n) (by simp [g]),
    tsum_mul_left, hg.tsum_eq]
  ring

/-- Multivariate product-form algebraic-decay Fourier weight
`r_s(α, γ; k) = ∏_{j=1}^s r_1(α, γ_j; k_j)` on `ℤ^s`. -/
noncomputable def algDecayWeight {s : ℕ} (α : ℝ) (γ : Fin s → ℝ) (k : Fin s → ℤ) : ℝ :=
  ∏ j : Fin s, algDecayWeight1D α (γ j) (k j)

theorem algDecayWeight_def {s : ℕ} (α : ℝ) (γ : Fin s → ℝ) (k : Fin s → ℤ) :
    algDecayWeight α γ k = ∏ j : Fin s, algDecayWeight1D α (γ j) (k j) := by
  unfold algDecayWeight
  rfl

@[simp, grind =]
theorem algDecayWeight_zero {s : ℕ} (α : ℝ) (γ : Fin s → ℝ) :
    algDecayWeight α γ 0 = 1 := by
  simp [algDecayWeight_def]

@[simp, grind =]
theorem algDecayWeight_neg {s : ℕ} (α : ℝ) (γ : Fin s → ℝ) (k : Fin s → ℤ) :
    algDecayWeight α γ (-k) = algDecayWeight α γ k := by
  simp [algDecayWeight_def]

/-- Positivity of `algDecayWeight` when all coordinate weights satisfy `γ_j > 0`. -/
theorem algDecayWeight_pos {s : ℕ} {α : ℝ} {γ : Fin s → ℝ} (hγ : ∀ j, 0 < γ j) (k : Fin s → ℤ) :
    0 < algDecayWeight α γ k :=
  Finset.prod_pos fun j _ ↦ algDecayWeight1D_pos (hγ j) (k j)

/-- Nonnegativity of `algDecayWeight` when all coordinate weights satisfy `γ_j ≥ 0`. -/
theorem algDecayWeight_nonneg {s : ℕ} {α : ℝ} {γ : Fin s → ℝ} (hγ : ∀ j, 0 ≤ γ j) (k : Fin s → ℤ) :
    0 ≤ algDecayWeight α γ k :=
  Finset.prod_nonneg fun j _ ↦ algDecayWeight1D_nonneg (hγ j) (k j)

/-- Summability of the multivariate product-form algebraic-decay weight over `ℤ^s` for
`α > 1 / 2`. -/
theorem summable_algDecayWeight {s : ℕ} {α : ℝ} (hα : 1 / 2 < α) (γ : Fin s → ℝ) :
    Summable (algDecayWeight α γ) := by
  induction s with
  | zero =>
    exact Summable.of_finite
  | succ s ih =>
    let e : ℤ × (Fin s → ℤ) ≃ (Fin (s + 1) → ℤ) :=
      Fin.consEquiv (fun _ : Fin (s + 1) ↦ ℤ)
    rw [← e.summable_iff]
    have h0 : Summable (algDecayWeight1D α (γ 0)) := summable_algDecayWeight1D hα (γ 0)
    have htail : Summable (algDecayWeight α (Fin.tail γ)) := ih (Fin.tail γ)
    have hprod : Summable fun p : ℤ × (Fin s → ℤ) ↦
        algDecayWeight1D α (γ 0) p.1 * algDecayWeight α (Fin.tail γ) p.2 :=
      summable_mul_of_summable_norm h0.norm htail.norm
    convert hprod using 1
    ext ⟨k₀, k'⟩
    simp [e, algDecayWeight_def, Fin.prod_univ_succ, Fin.tail]

/-- Product-form Riemann zeta evaluation
`∑_{k ∈ ℤ^s} r_s(α, γ; k) = ∏_{j=1}^s (1 + 2 γ_j Re(ζ(2α)))` for `α > 1 / 2`. -/
theorem tsum_algDecayWeight_eq_prod {s : ℕ} {α : ℝ} (hα : 1 / 2 < α) (γ : Fin s → ℝ) :
    ∑' k : Fin s → ℤ, algDecayWeight α γ k =
      ∏ j : Fin s, (1 + 2 * γ j * (riemannZeta (2 * α)).re) := by
  induction s with
  | zero =>
    simp [algDecayWeight_def]
  | succ s ih =>
    let e : ℤ × (Fin s → ℤ) ≃ (Fin (s + 1) → ℤ) :=
      Fin.consEquiv (fun _ : Fin (s + 1) ↦ ℤ)
    have h0 : Summable (algDecayWeight1D α (γ 0)) := summable_algDecayWeight1D hα (γ 0)
    have htail : Summable (algDecayWeight α (Fin.tail γ)) :=
      summable_algDecayWeight hα (Fin.tail γ)
    rw [← e.tsum_eq]
    have hcongr : (fun p : ℤ × (Fin s → ℤ) ↦ algDecayWeight α γ (e p)) =
        fun p ↦ algDecayWeight1D α (γ 0) p.1 * algDecayWeight α (Fin.tail γ) p.2 := by
      ext ⟨k₀, k'⟩
      simp [e, algDecayWeight_def, Fin.prod_univ_succ, Fin.tail]
    rw [hcongr, ← tsum_mul_tsum_of_summable_norm h0.norm htail.norm,
      tsum_algDecayWeight1D_eq_zeta hα (γ 0), ih (Fin.tail γ), Fin.prod_univ_succ]
    rfl

/-! ### Non-degenerate concrete witness (`s = 2`, `N = 5`, `g = (1, 2)`) -/

private lemma tentLatticePoint_two_eq (g : Fin 2 → ℤ) (N n : ℕ) (x₀ x₁ : ℝ)
    (h₀ : Int.fract ((n : ℝ) * (g 0 : ℝ) / (N : ℝ)) = x₀)
    (h₁ : Int.fract ((n : ℝ) * (g 1 : ℝ) / (N : ℝ)) = x₁) :
    tentLatticePoint g N n = ![1 - |2 * x₀ - 1|, 1 - |2 * x₁ - 1|] := by
  ext j
  fin_cases j
  · simp [tentLatticePoint_apply, fractLatticePoint_apply, tentMap_apply, h₀]
  · simp [tentLatticePoint_apply, fractLatticePoint_apply, tentMap_apply, h₁]

/-- Explicit verification of tent-transformed rank-1 lattice points and dual lattice membership
for dimension `s = 2`, size `N = 5`, and generating vector `g = (1, 2)`. -/
theorem tentLattice_witness_nontrivial :
    tentLatticePoint (![1, 2] : Fin 2 → ℤ) 5 0 = ![0, 0] ∧
      tentLatticePoint (![1, 2] : Fin 2 → ℤ) 5 1 = ![2 / 5, 4 / 5] ∧
      tentLatticePoint (![1, 2] : Fin 2 → ℤ) 5 2 = ![4 / 5, 2 / 5] ∧
      tentLatticePoint (![1, 2] : Fin 2 → ℤ) 5 3 = ![4 / 5, 2 / 5] ∧
      tentLatticePoint (![1, 2] : Fin 2 → ℤ) 5 4 = ![2 / 5, 4 / 5] ∧
      (![2, -1] : Fin 2 → ℤ) ∈ dualLattice (![1, 2] : Fin 2 → ℤ) 5 ∧
      (![1, 0] : Fin 2 → ℤ) ∉ dualLattice (![1, 2] : Fin 2 → ℤ) 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext j; fin_cases j <;> simp
  · rw [tentLatticePoint_two_eq _ _ _ (1 / 5) (2 / 5)]
    · ext j; fin_cases j <;> norm_num
    · rw [Int.fract_eq_self.mpr (by norm_num)]; norm_num
    · rw [Int.fract_eq_self.mpr (by norm_num)]; norm_num
  · rw [tentLatticePoint_two_eq _ _ _ (2 / 5) (4 / 5)]
    · ext j; fin_cases j <;> norm_num
    · rw [Int.fract_eq_self.mpr (by norm_num)]; norm_num
    · rw [Int.fract_eq_self.mpr (by norm_num)]; norm_num
  · rw [tentLatticePoint_two_eq _ _ _ (3 / 5) (1 / 5)]
    · ext j; fin_cases j <;> norm_num
    · rw [Int.fract_eq_self.mpr (by norm_num)]; norm_num
    · have h : ((3 : ℕ) : ℝ) * ((![1, 2] : Fin 2 → ℤ) 1 : ℝ) / (5 : ℕ) = 1 / 5 + (1 : ℤ) := by
        norm_num
      rw [h, Int.fract_add_intCast, Int.fract_eq_self.mpr (by norm_num)]
  · rw [tentLatticePoint_two_eq _ _ _ (4 / 5) (3 / 5)]
    · ext j; fin_cases j <;> norm_num
    · rw [Int.fract_eq_self.mpr (by norm_num)]; norm_num
    · have h : ((4 : ℕ) : ℝ) * ((![1, 2] : Fin 2 → ℤ) 1 : ℝ) / (5 : ℕ) = 3 / 5 + (1 : ℤ) := by
        norm_num
      rw [h, Int.fract_add_intCast, Int.fract_eq_self.mpr (by norm_num)]
  · decide
  · decide

end QMC
