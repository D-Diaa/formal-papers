module

public import PaperLib.Analysis.Fourier.BoundaryWavelet.Basic
public import PaperLib.Analysis.Fourier.BoundaryWavelet.HermiteSpline
public import PaperLib.Analysis.Fourier.BoundaryWavelet.HermiteSplineDensity
public import PaperLib.Analysis.Fourier.BoundaryWavelet.AffineRescale

import PaperLib.Analysis.Fourier.BoundaryWavelet.ProjectionLift
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Orthogonal $C^m$ Spline Boundary Blocks on `[0, 1]`

Construction and structural theory of an orthogonal boundary-adapted $C^m$ Hermite spline seed
block on `Set.Icc (0 : ℝ) 1` equipped with `PaperLib.MeasureTheory.unitIccComapMeasure`, proved
under standard Lean axioms:

1. **Seed structure (`PaperLib.MeasureTheory.OrthogonalSplineSeed`)**: packages a dyadic refinement
   level
   `K ≥ 2` and left-boundary Hermite knot jets `leftJets : Fin (m + 1) → Fin (2 ^ K + 1) →
   Fin (m + 1) → ℝ` matching the canonical jet basis at `0`, vanishing on `[1 / 2, 1]`, and
   satisfying the exact polynomial orthogonal-projection identity for all polynomials of degree
   `≤ 2 * m + 1`.
2. **Symmetric right-boundary block and orthogonal bubble decomposition**: constructs reflected
   right-boundary splines `rightSpline` supported in `[1 / 2, 1]` orthogonal to `leftSpline`,
   defines `leftEdgeSubmodule`, `rightEdgeSubmodule`, `zeroJetSubmodule`, and `bubbleSubmodule`,
   proves linear independence, exact `finrank = m + 1`, finite-dimensionality, polynomial
   reproduction in `leftEdgeSubmodule ⊔ rightEdgeSubmodule ⊔ bubbleSubmodule`, and unique knot-jet
   representation for bubble elements.
3. **Unconditional existence (`PaperLib.MeasureTheory.exists_orthogonalSplineSeed`)**: proves
   `Nonempty (OrthogonalSplineSeed m)` for every `m : ℕ` by lifting an orthonormal basis of the
   orthogonal complement of zero-left-jet half-restricted polynomials via
   `PaperLib.MeasureTheory.exists_orthogonal_poly_lift` and density of
   `dyadicHermiteHalfZeroSubmodule`.

## Main declarations

- `PaperLib.MeasureTheory.OrthogonalSplineSeed`
- `PaperLib.MeasureTheory.OrthogonalSplineSeed.leftSpline`,
  `PaperLib.MeasureTheory.OrthogonalSplineSeed.rightJets`,
  `PaperLib.MeasureTheory.OrthogonalSplineSeed.rightSpline`,
  `PaperLib.MeasureTheory.OrthogonalSplineSeed.inner_leftSpline_rightSpline`,
  `PaperLib.MeasureTheory.OrthogonalSplineSeed.inner_poly_sub_rightEdge`,
  `PaperLib.MeasureTheory.OrthogonalSplineSeed.inner_poly_leftSpline_of_zero_jet`,
  `PaperLib.MeasureTheory.OrthogonalSplineSeed.inner_poly_rightSpline_of_zero_jet`
- `PaperLib.MeasureTheory.OrthogonalSplineSeed.leftEdgeSubmodule`,
  `PaperLib.MeasureTheory.OrthogonalSplineSeed.rightEdgeSubmodule`,
  `PaperLib.MeasureTheory.OrthogonalSplineSeed.zeroJetSubmodule`,
  `PaperLib.MeasureTheory.OrthogonalSplineSeed.bubbleSubmodule`,
  `PaperLib.MeasureTheory.OrthogonalSplineSeed.finrank_leftEdgeSubmodule`,
  `PaperLib.MeasureTheory.OrthogonalSplineSeed.finrank_rightEdgeSubmodule`,
  `PaperLib.MeasureTheory.OrthogonalSplineSeed.poly_sub_edges_mem_bubbleSubmodule`,
  `PaperLib.MeasureTheory.OrthogonalSplineSeed.poly_mem_edges_sup_bubble`,
  `PaperLib.MeasureTheory.OrthogonalSplineSeed.mem_bubbleSubmodule_exists_jets`
- `PaperLib.MeasureTheory.exists_orthogonalSplineSeed`
-/

public section

noncomputable section

open Finset Function Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

open MeasureTheory

namespace PaperLib.MeasureTheory

/-! ### 1. Private helpers for dyadic half-vanishing and polynomial reflection -/

private theorem two_pow_mul_zpow_neg (n : ℕ) :
    ((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) = 1 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]

private theorem two_pow_sub_one_le_iff {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    (1 / 2 : ℝ) ≤ (j : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) ↔ 2 ^ (n - 1) ≤ j := by
  have hhalf : ((2 ^ (n - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) = 1 / 2 := by
    have hn_eq : (n : ℤ) = ((n - 1 : ℕ) : ℤ) + 1 := by omega
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ), ← zpow_add₀ two_ne_zero, hn_eq]
    have hexp : ((n - 1 : ℕ) : ℤ) + -(((n - 1 : ℕ) : ℤ) + 1) = -1 := by omega
    rw [hexp, zpow_neg_one, one_div]
  rw [← hhalf, mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)))]
  exact Nat.cast_le

private theorem dyadicHermiteSpline_eq_zero_of_half_le_of_one_le {m n : ℕ} (hn : 1 ≤ n)
    {jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ}
    (hhalf : ∀ j : Fin (2 ^ n + 1), (1 / 2 : ℝ) ≤ (j.1 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) → jets j = 0)
    {x : ℝ} (hx : (1 / 2 : ℝ) ≤ x) :
    dyadicHermiteSpline m n jets x = 0 := by
  have htop : jets ⟨2 ^ n, Nat.lt_succ_self _⟩ = 0 :=
    hhalf ⟨2 ^ n, Nat.lt_succ_self _⟩ (by linarith [two_pow_mul_zpow_neg n])
  by_cases hx1 : 1 ≤ x
  · exact dyadicHermiteSpline_eq_zero_of_one_le htop hx1
  · have hx_lt1 : x < 1 := lt_of_not_ge hx1
    have hnn : 0 ≤ (2 : ℝ) ^ n * x := mul_nonneg (by positivity) (by linarith)
    set k : ℕ := Nat.floor ((2 : ℝ) ^ n * x)
    have hk_lt : k < 2 ^ n := by
      have hlt : (2 : ℝ) ^ n * x < (2 : ℝ) ^ n := by
        simpa using mul_lt_mul_of_pos_left hx_lt1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
      have hlt' : (k : ℝ) < ((2 ^ n : ℕ) : ℝ) :=
        (Nat.floor_le hnn).trans_lt (by simpa using hlt)
      exact_mod_cast hlt'
    have hk_ge : 2 ^ (n - 1) ≤ k := by
      refine Nat.le_floor ?_
      have hpow : (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n * (1 / 2 : ℝ) := by
        conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        ring
      rw [Nat.cast_pow, Nat.cast_ofNat, hpow]
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    have h2pow : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
    have hx_mem : x ∈ Set.Icc ((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))
        (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) := by
      refine ⟨?_, ?_⟩
      · calc (k : ℝ) * (2 : ℝ) ^ (-(n : ℤ))
            ≤ ((2 : ℝ) ^ n * x) * (2 : ℝ) ^ (-(n : ℤ)) :=
              mul_le_mul_of_nonneg_right (Nat.floor_le hnn) (by positivity)
          _ = x := by rw [mul_right_comm, h2pow, one_mul]
      · push_cast
        calc x = ((2 : ℝ) ^ n * x) * (2 : ℝ) ^ (-(n : ℤ)) := by rw [mul_right_comm, h2pow, one_mul]
          _ ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ (-(n : ℤ)) :=
              mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (by positivity)
    exact dyadicHermiteSpline_eq_zero_on_interval hk_lt
      (hhalf ⟨k, by omega⟩ ((two_pow_sub_one_le_iff hn k).2 hk_ge))
      (hhalf ⟨k + 1, by omega⟩ ((two_pow_sub_one_le_iff hn (k + 1)).2 (by omega))) hx_mem

private theorem iteratedDeriv_comp_one_sub (f : ℝ → ℝ) (r : ℕ) (x : ℝ) :
    iteratedDeriv r (fun y : ℝ ↦ f (1 - y)) x = (-1 : ℝ) ^ r * iteratedDeriv r f (1 - x) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv r (fun y : ℝ ↦ f (1 - y)) =
        fun y : ℝ ↦ (-1 : ℝ) ^ r * iteratedDeriv r f (1 - y) := funext ih
    rw [hfun, deriv_const_mul_field, deriv_comp_const_sub]
    ring

private def zeroBoundaryJetSubmodule (m n : ℕ) :
    Submodule ℝ (Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) where
  carrier := {jets | jets ⟨0, Nat.succ_pos _⟩ = 0 ∧ jets ⟨2 ^ n, Nat.lt_succ_self _⟩ = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {_ _} h₁ h₂ :=
    ⟨by simp only [Pi.add_apply, h₁.1, h₂.1, add_zero],
      by simp only [Pi.add_apply, h₁.2, h₂.2, add_zero]⟩
  smul_mem' _ {_} h₁ :=
    ⟨by simp only [Pi.smul_apply, h₁.1, smul_zero],
      by simp only [Pi.smul_apply, h₁.2, smul_zero]⟩

/-! ### 2. Orthogonal spline boundary seed structure and symmetric block decomposition -/

/-- A dyadic $C^m$ Hermite spline seed block on `[0, 1]` at refinement level `refinementExp ≥ 2`
whose `m + 1` left-boundary splines match the canonical Hermite jet basis at `x = 0`, vanish on
`[1 / 2, 1]`, and satisfy the exact polynomial orthogonal-projection relation for all polynomials
of degree `≤ 2 * m + 1`. -/
structure OrthogonalSplineSeed (m : ℕ) where
  /-- Dyadic refinement exponent $K \ge 2$. -/
  refinementExp : ℕ
  /-- Refinement level satisfies $2 \le K$. -/
  two_le_refinementExp : 2 ≤ refinementExp
  /-- Level-$K$ Hermite knot jets for the `m + 1` left-boundary splines. -/
  leftJets : Fin (m + 1) → Fin (2 ^ refinementExp + 1) → Fin (m + 1) → ℝ
  /-- Canonical Kronecker-delta jet values at $x = 0$. -/
  leftJets_zero : ∀ r s : Fin (m + 1),
    leftJets r ⟨0, Nat.succ_pos _⟩ s = if r = s then 1 else 0
  /-- Vanishing of all knot jets at dyadic knots $j \cdot 2^{-K} \ge 1/2$. -/
  leftJets_half : ∀ (r : Fin (m + 1)) (j : Fin (2 ^ refinementExp + 1)),
    (1 / 2 : ℝ) ≤ (j.1 : ℝ) * (2 : ℝ) ^ (-(refinementExp : ℤ)) → leftJets r j = 0
  /-- Exact $L^2([0, 1])$ orthogonality of `p - ∑ r, p^{(r)}(0) • leftSpline r` against every
  `leftSpline s` for polynomials `p` of degree `≤ 2 * m + 1`. -/
  inner_poly_sub_leftEdge : ∀ (p : Polynomial ℝ), p.natDegree ≤ 2 * m + 1 → ∀ s : Fin (m + 1),
    ⟪(⟨fun x : Set.Icc (0 : ℝ) 1 ↦ p.eval (x : ℝ),
        p.continuous.comp continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)).toLp 2
          unitIccComapMeasure ℝ -
        ∑ r : Fin (m + 1), (iteratedDeriv r.1 p.eval 0) •
          dyadicHermiteToLp m refinementExp (leftJets r),
      dyadicHermiteToLp m refinementExp (leftJets s)⟫_ℝ = 0

namespace OrthogonalSplineSeed

variable {m : ℕ} (S : OrthogonalSplineSeed m)

/-- The `r`-th continuous left-boundary spline on `[0, 1]`. -/
def leftSpline (r : Fin (m + 1)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  dyadicHermiteSplineC m S.refinementExp (S.leftJets r)

/-- Definitional unfolding of `leftSpline`. -/
theorem leftSpline_def (r : Fin (m + 1)) :
    S.leftSpline r = dyadicHermiteSplineC m S.refinementExp (S.leftJets r) := by rfl

/-- Pointwise evaluation of `leftSpline`. -/
@[simp]
theorem leftSpline_apply (r : Fin (m + 1)) (x : Set.Icc (0 : ℝ) 1) :
    S.leftSpline r x = dyadicHermiteSpline m S.refinementExp (S.leftJets r) x := by
  rw [leftSpline_def, dyadicHermiteSplineC_apply]

/-- `L^2` realization of `leftSpline r` coincides with `dyadicHermiteToLp` of `S.leftJets r`. -/
theorem leftSpline_toLp (r : Fin (m + 1)) :
    (S.leftSpline r).toLp 2 unitIccComapMeasure ℝ =
      dyadicHermiteToLp m S.refinementExp (S.leftJets r) := by
  rw [dyadicHermiteToLp_apply, leftSpline_def]

/-- Level-`S.refinementExp` Hermite knot jets for the `r`-th reflected right-boundary spline,
scaled by `(-1) ^ r` so that its `s`-th derivative at `x = 1` equals `δ_{r, s}`. -/
def rightJets (r : Fin (m + 1)) : Fin (2 ^ S.refinementExp + 1) → Fin (m + 1) → ℝ :=
  ((-1 : ℝ) ^ r.1) • reflectJets m S.refinementExp (S.leftJets r)

/-- Definitional unfolding of `rightJets`. -/
theorem rightJets_def (r : Fin (m + 1)) :
    S.rightJets r = ((-1 : ℝ) ^ r.1) • reflectJets m S.refinementExp (S.leftJets r) := by rfl

/-- Coordinatewise formula for `rightJets`. -/
@[simp]
theorem rightJets_apply (r : Fin (m + 1)) (k : Fin (2 ^ S.refinementExp + 1)) (s : Fin (m + 1)) :
    S.rightJets r k s =
      (-1 : ℝ) ^ r.1 * ((-1 : ℝ) ^ s.1 * S.leftJets r ⟨2 ^ S.refinementExp - k.1, by omega⟩ s) := by
  simp only [rightJets_def, Pi.smul_apply, smul_eq_mul, reflectJets_apply]

/-- The `r`-th continuous right-boundary spline on `[0, 1]`. -/
def rightSpline (r : Fin (m + 1)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  dyadicHermiteSplineC m S.refinementExp (S.rightJets r)

/-- Definitional unfolding of `rightSpline`. -/
theorem rightSpline_def (r : Fin (m + 1)) :
    S.rightSpline r = dyadicHermiteSplineC m S.refinementExp (S.rightJets r) := by rfl

/-- Pointwise evaluation of `rightSpline`. -/
@[simp]
theorem rightSpline_apply (r : Fin (m + 1)) (x : Set.Icc (0 : ℝ) 1) :
    S.rightSpline r x = dyadicHermiteSpline m S.refinementExp (S.rightJets r) x := by
  rw [rightSpline_def, dyadicHermiteSplineC_apply]

/-- `L^2` realization of `rightSpline r` coincides with `dyadicHermiteToLp` of `S.rightJets r`. -/
theorem rightSpline_toLp (r : Fin (m + 1)) :
    (S.rightSpline r).toLp 2 unitIccComapMeasure ℝ =
      dyadicHermiteToLp m S.refinementExp (S.rightJets r) := by
  rw [dyadicHermiteToLp_apply, rightSpline_def]

/-- Global vanishing of the `r`-th left-boundary spline on `[1 / 2, ∞)`. -/
theorem leftSpline_eq_zero_of_half_le (r : Fin (m + 1)) {x : ℝ} (hx : (1 / 2 : ℝ) ≤ x) :
    dyadicHermiteSpline m S.refinementExp (S.leftJets r) x = 0 :=
  dyadicHermiteSpline_eq_zero_of_half_le_of_one_le (by have := S.two_le_refinementExp; omega)
    (S.leftJets_half r) hx

/-- Vanishing of `S.leftSpline r` on `[1 / 2, 1]`. -/
theorem leftSpline_apply_eq_zero_of_half_le (r : Fin (m + 1)) {x : Set.Icc (0 : ℝ) 1}
    (hx : (1 / 2 : ℝ) ≤ (x : ℝ)) :
    S.leftSpline r x = 0 := by
  rw [leftSpline_apply]
  exact S.leftSpline_eq_zero_of_half_le r hx

/-- Canonical Kronecker-delta jet values of `S.rightJets r` at the right endpoint `x = 1`. -/
theorem rightJets_one (r s : Fin (m + 1)) :
    S.rightJets r ⟨2 ^ S.refinementExp, Nat.lt_succ_self _⟩ s = if r = s then 1 else 0 := by
  rw [rightJets_apply]
  have hsub : (⟨2 ^ S.refinementExp - 2 ^ S.refinementExp,
      Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : Fin (2 ^ S.refinementExp + 1)) =
      ⟨0, Nat.succ_pos _⟩ := by
    ext
    simp
  rw [hsub, S.leftJets_zero r s]
  split_ifs with h
  · subst h
    rw [mul_one, ← mul_pow]
    norm_num
  · simp

/-- Vanishing of `S.rightJets r` at all dyadic knots `j * 2 ^ (-K) ≤ 1 / 2`. -/
theorem rightJets_half (r : Fin (m + 1)) (j : Fin (2 ^ S.refinementExp + 1))
    (hj : (j.1 : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ)) ≤ (1 / 2 : ℝ)) :
    S.rightJets r j = 0 := by
  ext s
  rw [rightJets_apply]
  have hge : (1 / 2 : ℝ) ≤
      (((⟨2 ^ S.refinementExp - j.1, by omega⟩ : Fin (2 ^ S.refinementExp + 1)).1 : ℝ)) *
        (2 : ℝ) ^ (-(S.refinementExp : ℤ)) := by
    dsimp only
    rw [Nat.cast_sub (Nat.lt_succ_iff.1 j.2), sub_mul, two_pow_mul_zpow_neg]
    linarith
  have hzero_s : S.leftJets r ⟨2 ^ S.refinementExp - j.1, by omega⟩ s = 0 :=
    congrFun (S.leftJets_half r ⟨2 ^ S.refinementExp - j.1, by omega⟩ hge) s
  simp [hzero_s]

/-- Symmetry identity `S.rightSpline r = (-1) ^ r • reflectUnitIccC (S.leftSpline r)`. -/
theorem rightSpline_eq_smul_reflect (r : Fin (m + 1)) :
    S.rightSpline r = ((-1 : ℝ) ^ r.1) • reflectUnitIccC (S.leftSpline r) := by
  ext x
  rw [rightSpline_apply, rightJets_def, dyadicHermiteSpline_smul, Pi.smul_apply, smul_eq_mul,
    ← dyadicHermiteSpline_reflect, ContinuousMap.smul_apply, smul_eq_mul, reflectUnitIccC_apply,
    leftSpline_apply]

/-- Global vanishing of the `r`-th right-boundary spline on `(-∞, 1 / 2]`. -/
theorem rightSpline_eq_zero_of_le_half (r : Fin (m + 1)) {x : ℝ} (hx : x ≤ (1 / 2 : ℝ)) :
    dyadicHermiteSpline m S.refinementExp (S.rightJets r) x = 0 := by
  rw [rightJets_def, dyadicHermiteSpline_smul, Pi.smul_apply, smul_eq_mul,
    ← dyadicHermiteSpline_reflect, S.leftSpline_eq_zero_of_half_le r (by linarith), mul_zero]

/-- Vanishing of `S.rightSpline r` on `[0, 1 / 2]`. -/
theorem rightSpline_apply_eq_zero_of_le_half (r : Fin (m + 1)) {x : Set.Icc (0 : ℝ) 1}
    (hx : (x : ℝ) ≤ (1 / 2 : ℝ)) :
    S.rightSpline r x = 0 := by
  rw [rightSpline_apply]
  exact S.rightSpline_eq_zero_of_le_half r hx

/-- Left-boundary and right-boundary splines are mutually orthogonal in $L^2([0, 1])$. -/
theorem inner_leftSpline_rightSpline (r s : Fin (m + 1)) :
    ⟪(S.leftSpline r).toLp 2 unitIccComapMeasure ℝ,
      (S.rightSpline s).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 := by
  rw [inner_toLp_unitIccComapMeasure]
  have hzero : ∀ x : Set.Icc (0 : ℝ) 1, S.leftSpline r x * S.rightSpline s x = 0 := fun x ↦ by
    rcases le_total (x : ℝ) (1 / 2 : ℝ) with hx | hx
    · simp [S.rightSpline_apply_eq_zero_of_le_half s hx]
    · simp [S.leftSpline_apply_eq_zero_of_half_le r hx]
  simp only [hzero, integral_zero]

/-- Exact right-boundary polynomial orthogonal-projection identity symmetric to
`S.inner_poly_sub_leftEdge`. -/
theorem inner_poly_sub_rightEdge (p : Polynomial ℝ) (hp : p.natDegree ≤ 2 * m + 1)
    (s : Fin (m + 1)) :
    ⟪(⟨fun x : Set.Icc (0 : ℝ) 1 ↦ p.eval (x : ℝ),
        p.continuous.comp continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)).toLp 2
          unitIccComapMeasure ℝ -
        ∑ r : Fin (m + 1), (iteratedDeriv r.1 p.eval 1) •
          dyadicHermiteToLp m S.refinementExp (S.rightJets r),
      dyadicHermiteToLp m S.refinementExp (S.rightJets s)⟫_ℝ = 0 := by
  let q : Polynomial ℝ := p.comp (1 - Polynomial.X)
  have hq_deg : q.natDegree ≤ 2 * m + 1 := by
    have h1 : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le 1 Polynomial.X).trans (by simp)
    exact Polynomial.natDegree_comp_le.trans (by nlinarith)
  have hq_eval : ∀ x : ℝ, q.eval x = p.eval (1 - x) := fun x ↦ by
    simp [q, Polynomial.eval_comp]
  have hq_deriv : ∀ r : Fin (m + 1),
      iteratedDeriv r.1 q.eval 0 = (-1 : ℝ) ^ r.1 * iteratedDeriv r.1 p.eval 1 := fun r ↦ by
    rw [show q.eval = fun y : ℝ ↦ p.eval (1 - y) from funext hq_eval]
    exact (iteratedDeriv_comp_one_sub p.eval r.1 0).trans (by simp)
  have href_poly :
      reflectUnitIccL2 ((⟨fun x : Set.Icc (0 : ℝ) 1 ↦ p.eval (x : ℝ),
        p.continuous.comp continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)).toLp 2
          unitIccComapMeasure ℝ) =
      (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ q.eval (x : ℝ),
        q.continuous.comp continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)).toLp 2
          unitIccComapMeasure ℝ := by
    rw [reflectUnitIccL2_toLp]
    congr 1
    ext x
    simp [reflectUnitIccC_apply, hq_eval]
  have href_right : ∀ r : Fin (m + 1),
      reflectUnitIccL2 (dyadicHermiteToLp m S.refinementExp (S.rightJets r)) =
        ((-1 : ℝ) ^ r.1) • dyadicHermiteToLp m S.refinementExp (S.leftJets r) := fun r ↦ by
    rw [← S.rightSpline_toLp r, ← S.leftSpline_toLp r, reflectUnitIccL2_toLp,
      S.rightSpline_eq_smul_reflect r, reflectUnitIccC_smul, reflectUnitIccC_reflectUnitIccC,
      map_smul]
  rw [← reflectUnitIccL2.inner_map_map, map_sub, map_sum, href_poly, href_right s]
  have hsum : ∑ r : Fin (m + 1),
      reflectUnitIccL2 ((iteratedDeriv r.1 p.eval 1) •
        dyadicHermiteToLp m S.refinementExp (S.rightJets r)) =
      ∑ r : Fin (m + 1), (iteratedDeriv r.1 q.eval 0) •
        dyadicHermiteToLp m S.refinementExp (S.leftJets r) :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [map_smul, href_right r, smul_smul, hq_deriv r, mul_comm]
  rw [hsum, inner_smul_right, S.inner_poly_sub_leftEdge q hq_deg s, mul_zero]

/-- A polynomial of degree `≤ 2 * m + 1` with vanishing `m`-jet at `0` is orthogonal to every
left-boundary spline. -/
theorem inner_poly_leftSpline_of_zero_jet (p : Polynomial ℝ) (hp : p.natDegree ≤ 2 * m + 1)
    (h0 : ∀ r : Fin (m + 1), iteratedDeriv r.1 p.eval 0 = 0) (s : Fin (m + 1)) :
    ⟪(⟨fun x : Set.Icc (0 : ℝ) 1 ↦ p.eval (x : ℝ),
        p.continuous.comp continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)).toLp 2
          unitIccComapMeasure ℝ,
      (S.leftSpline s).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 := by
  have h := S.inner_poly_sub_leftEdge p hp s
  simp only [h0, zero_smul, Finset.sum_const_zero, sub_zero] at h
  rwa [S.leftSpline_toLp s]

/-- A polynomial of degree `≤ 2 * m + 1` with vanishing `m`-jet at `1` is orthogonal to every
right-boundary spline. -/
theorem inner_poly_rightSpline_of_zero_jet (p : Polynomial ℝ) (hp : p.natDegree ≤ 2 * m + 1)
    (h1 : ∀ r : Fin (m + 1), iteratedDeriv r.1 p.eval 1 = 0) (s : Fin (m + 1)) :
    ⟪(⟨fun x : Set.Icc (0 : ℝ) 1 ↦ p.eval (x : ℝ),
        p.continuous.comp continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)).toLp 2
          unitIccComapMeasure ℝ,
      (S.rightSpline s).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 := by
  have h := S.inner_poly_sub_rightEdge p hp s
  simp only [h1, zero_smul, Finset.sum_const_zero, sub_zero] at h
  rwa [S.rightSpline_toLp s]

/-- Subspace of $L^2([0, 1])$ spanned by the `m + 1` left-boundary splines. -/
def leftEdgeSubmodule : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure) :=
  Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
    (S.leftSpline r).toLp 2 unitIccComapMeasure ℝ)

/-- Definitional unfolding of `leftEdgeSubmodule`. -/
theorem leftEdgeSubmodule_def :
    S.leftEdgeSubmodule = Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
      (S.leftSpline r).toLp 2 unitIccComapMeasure ℝ) := by rfl

/-- Subspace of $L^2([0, 1])$ spanned by the `m + 1` right-boundary splines. -/
def rightEdgeSubmodule : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure) :=
  Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
    (S.rightSpline r).toLp 2 unitIccComapMeasure ℝ)

/-- Definitional unfolding of `rightEdgeSubmodule`. -/
theorem rightEdgeSubmodule_def :
    S.rightEdgeSubmodule = Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦
      (S.rightSpline r).toLp 2 unitIccComapMeasure ℝ) := by rfl

/-- Subspace of level-`S.refinementExp` dyadic $C^m$ Hermite splines whose `m`-jets vanish at both
endpoints `0` and `1`. -/
def zeroJetSubmodule : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure) :=
  (zeroBoundaryJetSubmodule m S.refinementExp).map (dyadicHermiteToLp m S.refinementExp)

/-- Membership characterization for `zeroJetSubmodule`. -/
theorem mem_zeroJetSubmodule_iff (f : Lp ℝ 2 unitIccComapMeasure) :
    f ∈ S.zeroJetSubmodule ↔
      ∃ jets : Fin (2 ^ S.refinementExp + 1) → Fin (m + 1) → ℝ,
        jets ⟨0, Nat.succ_pos _⟩ = 0 ∧
        jets ⟨2 ^ S.refinementExp, Nat.lt_succ_self _⟩ = 0 ∧
        dyadicHermiteToLp m S.refinementExp jets = f := by
  simp only [zeroJetSubmodule, Submodule.mem_map, zeroBoundaryJetSubmodule, Submodule.mem_mk,
    AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, and_assoc]

/-- Interior bubble subspace: level-`S.refinementExp` splines with vanishing endpoint jets that are
orthogonal to both `leftEdgeSubmodule` and `rightEdgeSubmodule`. -/
def bubbleSubmodule : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure) :=
  S.zeroJetSubmodule ⊓ (S.leftEdgeSubmodule ⊔ S.rightEdgeSubmodule)ᗮ

/-- Definitional unfolding of `bubbleSubmodule`. -/
theorem bubbleSubmodule_def :
    S.bubbleSubmodule = S.zeroJetSubmodule ⊓ (S.leftEdgeSubmodule ⊔ S.rightEdgeSubmodule)ᗮ := by
  rfl

/-- Membership characterization for `bubbleSubmodule`. -/
theorem mem_bubbleSubmodule_iff (f : Lp ℝ 2 unitIccComapMeasure) :
    f ∈ S.bubbleSubmodule ↔
      f ∈ S.zeroJetSubmodule ∧ f ∈ (S.leftEdgeSubmodule ⊔ S.rightEdgeSubmodule)ᗮ := Iff.rfl

/-- Linear independence of the `m + 1` left-boundary splines in $L^2([0, 1])$. -/
theorem linearIndependent_leftSpline_toLp :
    LinearIndependent ℝ (fun r : Fin (m + 1) ↦ (S.leftSpline r).toLp 2 unitIccComapMeasure ℝ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  have hlp : dyadicHermiteToLp m S.refinementExp (∑ r : Fin (m + 1), c r • S.leftJets r) = 0 := by
    rw [map_sum]
    simpa only [map_smul, ← S.leftSpline_toLp] using hc
  have hjets : ∑ r : Fin (m + 1), c r • S.leftJets r = 0 :=
    dyadicHermiteToLp_injective m S.refinementExp (hlp.trans (map_zero _).symm)
  have heval := congrFun (congrFun hjets ⟨0, Nat.succ_pos _⟩) s
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, S.leftJets_zero, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using heval

/-- Linear independence of the `m + 1` right-boundary splines in $L^2([0, 1])$. -/
theorem linearIndependent_rightSpline_toLp :
    LinearIndependent ℝ (fun r : Fin (m + 1) ↦ (S.rightSpline r).toLp 2 unitIccComapMeasure ℝ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  have hlp : dyadicHermiteToLp m S.refinementExp (∑ r : Fin (m + 1), c r • S.rightJets r) = 0 := by
    rw [map_sum]
    simpa only [map_smul, ← S.rightSpline_toLp] using hc
  have hjets : ∑ r : Fin (m + 1), c r • S.rightJets r = 0 :=
    dyadicHermiteToLp_injective m S.refinementExp (hlp.trans (map_zero _).symm)
  have heval := congrFun (congrFun hjets ⟨2 ^ S.refinementExp, Nat.lt_succ_self _⟩) s
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, S.rightJets_one, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using heval

/-- Exact dimension `m + 1` of `leftEdgeSubmodule`. -/
theorem finrank_leftEdgeSubmodule : Module.finrank ℝ S.leftEdgeSubmodule = m + 1 := by
  rw [leftEdgeSubmodule_def, finrank_span_eq_card S.linearIndependent_leftSpline_toLp,
    Fintype.card_fin]

/-- Exact dimension `m + 1` of `rightEdgeSubmodule`. -/
theorem finrank_rightEdgeSubmodule : Module.finrank ℝ S.rightEdgeSubmodule = m + 1 := by
  rw [rightEdgeSubmodule_def, finrank_span_eq_card S.linearIndependent_rightSpline_toLp,
    Fintype.card_fin]

/-- `leftEdgeSubmodule` is contained in the level-`S.refinementExp` dyadic Hermite spline space. -/
theorem leftEdgeSubmodule_le_dyadicHermiteSubmodule :
    S.leftEdgeSubmodule ≤ dyadicHermiteSubmodule m S.refinementExp := by
  rw [leftEdgeSubmodule_def, Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  dsimp only
  rw [S.leftSpline_toLp r]
  exact (mem_dyadicHermiteSubmodule_iff m S.refinementExp _).2 ⟨S.leftJets r, rfl⟩

/-- `rightEdgeSubmodule` is contained in the level-`S.refinementExp` dyadic Hermite spline space. -/
theorem rightEdgeSubmodule_le_dyadicHermiteSubmodule :
    S.rightEdgeSubmodule ≤ dyadicHermiteSubmodule m S.refinementExp := by
  rw [rightEdgeSubmodule_def, Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  dsimp only
  rw [S.rightSpline_toLp r]
  exact (mem_dyadicHermiteSubmodule_iff m S.refinementExp _).2 ⟨S.rightJets r, rfl⟩

/-- `zeroJetSubmodule` is contained in the level-`S.refinementExp` dyadic Hermite spline space. -/
theorem zeroJetSubmodule_le_dyadicHermiteSubmodule :
    S.zeroJetSubmodule ≤ dyadicHermiteSubmodule m S.refinementExp := by
  intro f hf
  rcases (S.mem_zeroJetSubmodule_iff f).1 hf with ⟨jets, _, _, rfl⟩
  exact (mem_dyadicHermiteSubmodule_iff m S.refinementExp _).2 ⟨jets, rfl⟩

/-- `bubbleSubmodule` is contained in the level-`S.refinementExp` dyadic Hermite spline space. -/
theorem bubbleSubmodule_le_dyadicHermiteSubmodule :
    S.bubbleSubmodule ≤ dyadicHermiteSubmodule m S.refinementExp :=
  inf_le_left.trans S.zeroJetSubmodule_le_dyadicHermiteSubmodule

/-- `leftEdgeSubmodule` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_leftEdgeSubmodule : FiniteDimensional ℝ S.leftEdgeSubmodule := by
  have := finiteDimensional_dyadicHermiteSubmodule m S.refinementExp
  exact Submodule.finiteDimensional_of_le S.leftEdgeSubmodule_le_dyadicHermiteSubmodule

/-- `rightEdgeSubmodule` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_rightEdgeSubmodule : FiniteDimensional ℝ S.rightEdgeSubmodule := by
  have := finiteDimensional_dyadicHermiteSubmodule m S.refinementExp
  exact Submodule.finiteDimensional_of_le S.rightEdgeSubmodule_le_dyadicHermiteSubmodule

/-- `zeroJetSubmodule` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_zeroJetSubmodule : FiniteDimensional ℝ S.zeroJetSubmodule := by
  have := finiteDimensional_dyadicHermiteSubmodule m S.refinementExp
  exact Submodule.finiteDimensional_of_le S.zeroJetSubmodule_le_dyadicHermiteSubmodule

/-- `bubbleSubmodule` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_bubbleSubmodule : FiniteDimensional ℝ S.bubbleSubmodule := by
  have := finiteDimensional_dyadicHermiteSubmodule m S.refinementExp
  exact Submodule.finiteDimensional_of_le S.bubbleSubmodule_le_dyadicHermiteSubmodule

/-- Subtracting the left- and right-boundary spline jet expansions from any polynomial of degree
`≤ 2 * m + 1` lands in `S.bubbleSubmodule`. -/
theorem poly_sub_edges_mem_bubbleSubmodule (p : Polynomial ℝ) (hp : p.natDegree ≤ 2 * m + 1) :
    (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ p.eval (x : ℝ),
        p.continuous.comp continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)).toLp 2
          unitIccComapMeasure ℝ -
        ∑ r : Fin (m + 1), (iteratedDeriv r.1 p.eval 0) •
          (S.leftSpline r).toLp 2 unitIccComapMeasure ℝ -
        ∑ r : Fin (m + 1), (iteratedDeriv r.1 p.eval 1) •
          (S.rightSpline r).toLp 2 unitIccComapMeasure ℝ ∈ S.bubbleSubmodule := by
  set pLp : Lp ℝ 2 unitIccComapMeasure :=
    (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ p.eval (x : ℝ),
      p.continuous.comp continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)).toLp 2
        unitIccComapMeasure ℝ
  set leftSum : Lp ℝ 2 unitIccComapMeasure :=
    ∑ r : Fin (m + 1), (iteratedDeriv r.1 p.eval 0) •
      (S.leftSpline r).toLp 2 unitIccComapMeasure ℝ
  set rightSum : Lp ℝ 2 unitIccComapMeasure :=
    ∑ r : Fin (m + 1), (iteratedDeriv r.1 p.eval 1) •
      (S.rightSpline r).toLp 2 unitIccComapMeasure ℝ
  refine ⟨?_, (Submodule.mem_orthogonal _ _).2 ?_⟩
  · let pJets : Fin (2 ^ S.refinementExp + 1) → Fin (m + 1) → ℝ :=
      fun k r ↦ iteratedDeriv r.1 p.eval ((k.1 : ℝ) * (2 : ℝ) ^ (-(S.refinementExp : ℤ)))
    let bJets : Fin (2 ^ S.refinementExp + 1) → Fin (m + 1) → ℝ :=
      pJets - ∑ r : Fin (m + 1), (iteratedDeriv r.1 p.eval 0) • S.leftJets r -
        ∑ r : Fin (m + 1), (iteratedDeriv r.1 p.eval 1) • S.rightJets r
    have hpLp_eq : dyadicHermiteToLp m S.refinementExp pJets = pLp := by
      have hC : dyadicHermiteSplineC m S.refinementExp pJets =
          ⟨fun x : Set.Icc (0 : ℝ) 1 ↦ p.eval (x : ℝ),
            p.continuous.comp continuous_subtype_val⟩ := by
        ext x
        rw [dyadicHermiteSplineC_apply]
        exact dyadicHermiteSpline_eq_eval_of_natDegree_le hp x.2
      rw [dyadicHermiteToLp_apply, hC]
    refine (S.mem_zeroJetSubmodule_iff _).2 ⟨bJets, ?_, ?_, ?_⟩
    · ext s
      have hr0 : ∀ r : Fin (m + 1), S.rightJets r ⟨0, Nat.succ_pos _⟩ s = 0 := fun r ↦
        congrFun (S.rightJets_half r ⟨0, Nat.succ_pos _⟩ (by norm_num)) s
      simp only [bJets, pJets, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        S.leftJets_zero, hr0, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Finset.sum_const_zero, Nat.cast_zero, zero_mul, sub_self, Pi.zero_apply]
    · ext s
      have h1 := two_pow_mul_zpow_neg S.refinementExp
      have hl1 : ∀ r : Fin (m + 1),
          S.leftJets r ⟨2 ^ S.refinementExp, Nat.lt_succ_self _⟩ s = 0 := fun r ↦
        congrFun (S.leftJets_half r ⟨2 ^ S.refinementExp, Nat.lt_succ_self _⟩ (by linarith)) s
      simp only [bJets, pJets, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        S.rightJets_one, hl1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Finset.sum_const_zero, sub_zero, h1, sub_self, Pi.zero_apply]
    · simp only [bJets, map_sub, map_sum, map_smul, hpLp_eq, ← S.leftSpline_toLp,
        ← S.rightSpline_toLp, leftSum, rightSum]
  · have horth_left : ∀ s : Fin (m + 1),
        ⟪(S.leftSpline s).toLp 2 unitIccComapMeasure ℝ, pLp - leftSum - rightSum⟫_ℝ = 0 :=
          fun s ↦ by
      rw [real_inner_comm, inner_sub_left]
      have h1 : ⟪pLp - leftSum, (S.leftSpline s).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 := by
        simpa only [leftSum, S.leftSpline_toLp] using S.inner_poly_sub_leftEdge p hp s
      have h2 : ⟪rightSum, (S.leftSpline s).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 := by
        simp only [rightSum, sum_inner, inner_smul_left, RCLike.conj_to_real]
        exact Finset.sum_eq_zero fun r _ ↦ by
          rw [real_inner_comm, S.inner_leftSpline_rightSpline s r, mul_zero]
      rw [h1, h2, sub_zero]
    have horth_right : ∀ s : Fin (m + 1),
        ⟪(S.rightSpline s).toLp 2 unitIccComapMeasure ℝ, pLp - leftSum - rightSum⟫_ℝ = 0 :=
      fun s ↦ by
        rw [real_inner_comm, sub_right_comm, inner_sub_left]
        have h1 : ⟪pLp - rightSum, (S.rightSpline s).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 := by
          simpa only [rightSum, S.rightSpline_toLp] using S.inner_poly_sub_rightEdge p hp s
        have h2 : ⟪leftSum, (S.rightSpline s).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 := by
          simp only [leftSum, sum_inner, inner_smul_left, RCLike.conj_to_real]
          exact Finset.sum_eq_zero fun r _ ↦ by rw [S.inner_leftSpline_rightSpline r s, mul_zero]
        rw [h1, h2, sub_zero]
    intro v hv
    rcases Submodule.mem_sup.1 hv with ⟨u, hu, w, hw, rfl⟩
    rw [inner_add_left]
    have hu0 : ⟪u, pLp - leftSum - rightSum⟫_ℝ = 0 :=
      Submodule.span_induction (p := fun z _ ↦ ⟪z, pLp - leftSum - rightSum⟫_ℝ = 0)
        (by rintro _ ⟨s, rfl⟩; exact horth_left s) (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun _ _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
    have hw0 : ⟪w, pLp - leftSum - rightSum⟫_ℝ = 0 :=
      Submodule.span_induction (p := fun z _ ↦ ⟪z, pLp - leftSum - rightSum⟫_ℝ = 0)
        (by rintro _ ⟨s, rfl⟩; exact horth_right s) (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun _ _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hw
    rw [hu0, hw0, add_zero]

/-- Every polynomial of degree `≤ 2 * m + 1` belongs to
`S.leftEdgeSubmodule ⊔ S.rightEdgeSubmodule ⊔ S.bubbleSubmodule`. -/
theorem poly_mem_edges_sup_bubble (p : Polynomial ℝ) (hp : p.natDegree ≤ 2 * m + 1) :
    (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ p.eval (x : ℝ),
        p.continuous.comp continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)).toLp 2
          unitIccComapMeasure ℝ ∈
      S.leftEdgeSubmodule ⊔ S.rightEdgeSubmodule ⊔ S.bubbleSubmodule := by
  set pLp : Lp ℝ 2 unitIccComapMeasure :=
    (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ p.eval (x : ℝ),
      p.continuous.comp continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)).toLp 2
        unitIccComapMeasure ℝ
  set leftSum : Lp ℝ 2 unitIccComapMeasure :=
    ∑ r : Fin (m + 1), (iteratedDeriv r.1 p.eval 0) •
      (S.leftSpline r).toLp 2 unitIccComapMeasure ℝ
  set rightSum : Lp ℝ 2 unitIccComapMeasure :=
    ∑ r : Fin (m + 1), (iteratedDeriv r.1 p.eval 1) •
      (S.rightSpline r).toLp 2 unitIccComapMeasure ℝ
  have hleft : leftSum ∈ S.leftEdgeSubmodule :=
    Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have hright : rightSum ∈ S.rightEdgeSubmodule :=
    Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  rw [show pLp = (leftSum + rightSum) + (pLp - leftSum - rightSum) by abel]
  exact Submodule.add_mem_sup (Submodule.add_mem_sup hleft hright)
    (S.poly_sub_edges_mem_bubbleSubmodule p hp)

/-- Every element of `S.bubbleSubmodule` is represented by a unique level-`S.refinementExp`
knot-jet array vanishing at both endpoints `0` and `1` and orthogonal to all left- and
right-boundary splines. -/
theorem mem_bubbleSubmodule_exists_jets {b : Lp ℝ 2 unitIccComapMeasure}
    (hb : b ∈ S.bubbleSubmodule) :
    ∃! jets : Fin (2 ^ S.refinementExp + 1) → Fin (m + 1) → ℝ,
      jets ⟨0, Nat.succ_pos _⟩ = 0 ∧
      jets ⟨2 ^ S.refinementExp, Nat.lt_succ_self _⟩ = 0 ∧
      dyadicHermiteToLp m S.refinementExp jets = b ∧
      (∀ r : Fin (m + 1),
        ⟪dyadicHermiteToLp m S.refinementExp jets,
          (S.leftSpline r).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0) ∧
      (∀ r : Fin (m + 1),
        ⟪dyadicHermiteToLp m S.refinementExp jets,
          (S.rightSpline r).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0) := by
  rcases (S.mem_zeroJetSubmodule_iff b).1 hb.1 with ⟨jets, h0, h1, hEq⟩
  refine ⟨jets, ⟨h0, h1, hEq, ?_, ?_⟩, fun jets' ⟨_, _, hEq', _, _⟩ ↦
    dyadicHermiteToLp_injective m S.refinementExp (hEq'.trans hEq.symm)⟩
  · intro r
    rw [hEq, real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 hb.2 _
      (Submodule.mem_sup_left (Submodule.subset_span ⟨r, rfl⟩))
  · intro r
    rw [hEq, real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 hb.2 _
      (Submodule.mem_sup_right (Submodule.subset_span ⟨r, rfl⟩))

end OrthogonalSplineSeed

/-! ### 3. Unconditional existence of an orthogonal spline boundary seed -/

private def halfIntervalSet : Set (Set.Icc (0 : ℝ) 1) :=
  {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) < (1 / 2 : ℝ)}

private theorem isOpen_halfIntervalSet : IsOpen halfIntervalSet :=
  isOpen_Iio.preimage continuous_subtype_val

private theorem memLp_halfRestrictPoly_fn (m : ℕ)
    (v : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    MemLp (halfIntervalSet.indicator fun x : Set.Icc (0 : ℝ) 1 ↦
      (hermiteUnitPoly m v.1 v.2).eval (x : ℝ)) 2 unitIccComapMeasure := by
  let f : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x : Set.Icc (0 : ℝ) 1 ↦ (hermiteUnitPoly m v.1 v.2).eval (x : ℝ),
      (hermiteUnitPoly m v.1 v.2).continuous.comp continuous_subtype_val⟩
  exact (ContinuousMap.memLp (p := 2) unitIccComapMeasure ℝ f).indicator
    isOpen_halfIntervalSet.measurableSet.nullMeasurableSet

private def halfRestrictPoly (m : ℕ) :
    (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) →ₗ[ℝ] Lp ℝ 2 unitIccComapMeasure where
  toFun v := (memLp_halfRestrictPoly_fn m v).toLp _
  map_add' v w := by
    have hfun : halfIntervalSet.indicator (fun x : Set.Icc (0 : ℝ) 1 ↦
          (hermiteUnitPoly m (v + w).1 (v + w).2).eval (x : ℝ)) =
        halfIntervalSet.indicator (fun x : Set.Icc (0 : ℝ) 1 ↦
          (hermiteUnitPoly m v.1 v.2).eval (x : ℝ)) +
        halfIntervalSet.indicator (fun x : Set.Icc (0 : ℝ) 1 ↦
          (hermiteUnitPoly m w.1 w.2).eval (x : ℝ)) := by
      ext x
      by_cases hx : x ∈ halfIntervalSet <;> simp [hx, hermiteUnitPoly_add, Polynomial.eval_add]
    rw [← MemLp.toLp_add (memLp_halfRestrictPoly_fn m v) (memLp_halfRestrictPoly_fn m w)]
    congr 1
  map_smul' c v := by
    have hfun : halfIntervalSet.indicator (fun x : Set.Icc (0 : ℝ) 1 ↦
          (hermiteUnitPoly m (c • v).1 (c • v).2).eval (x : ℝ)) =
        c • halfIntervalSet.indicator (fun x : Set.Icc (0 : ℝ) 1 ↦
          (hermiteUnitPoly m v.1 v.2).eval (x : ℝ)) := by
      ext x
      by_cases hx : x ∈ halfIntervalSet <;> simp [hx, hermiteUnitPoly_smul, Polynomial.eval_smul]
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (memLp_halfRestrictPoly_fn m v)]
    congr 1

private theorem halfRestrictPoly_mem_halfZeroL2Submodule (m : ℕ)
    (v : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    halfRestrictPoly m v ∈ halfZeroL2Submodule := by
  rw [mem_halfZeroL2Submodule_iff]
  filter_upwards [(memLp_halfRestrictPoly_fn m v).coeFn_toLp] with x hx hx_ge
  change ((memLp_halfRestrictPoly_fn m v).toLp _ : Set.Icc (0 : ℝ) 1 → ℝ) x = 0
  rw [hx, Set.indicator_of_notMem]
  change ¬ ((x : ℝ) < (1 / 2 : ℝ))
  linarith

private theorem halfRestrictPoly_injective (m : ℕ) :
    Function.Injective (halfRestrictPoly m) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  set p : Polynomial ℝ := hermiteUnitPoly m v.1 v.2
  have hmem : (memLp_halfRestrictPoly_fn m v).toLp _ = (0 : Lp ℝ 2 unitIccComapMeasure) := hv
  have hae : halfIntervalSet.indicator (fun x : Set.Icc (0 : ℝ) 1 ↦ p.eval (x : ℝ)) =ᵐ[
      unitIccComapMeasure] 0 := by
    filter_upwards [(memLp_halfRestrictPoly_fn m v).coeFn_toLp,
      Lp.coeFn_zero ℝ 2 unitIccComapMeasure] with x hx h0
    rw [← hx, hmem, h0]
  let U : Set (Set.Icc (0 : ℝ) 1) :=
    halfIntervalSet ∩ {x : Set.Icc (0 : ℝ) 1 | p.eval (x : ℝ) ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_halfIntervalSet.inter (isOpen_ne.preimage (p.continuous.comp continuous_subtype_val))
  have hU_zero : unitIccComapMeasure U = 0 := by
    have hae_not : ∀ᵐ x ∂unitIccComapMeasure, x ∉ U := by
      filter_upwards [hae] with x hx hmemU
      have hval : p.eval (x : ℝ) = 0 := by
        have h' : halfIntervalSet.indicator (fun y : Set.Icc (0 : ℝ) 1 ↦ p.eval (y : ℝ)) x = 0 := hx
        rwa [Set.indicator_of_mem hmemU.1] at h'
      exact hmemU.2 hval
    simpa [ae_iff] using hae_not
  have hU_empty : U = ∅ := (hU_open.measure_eq_zero_iff unitIccComapMeasure).1 hU_zero
  have hroots : Set.Ico (0 : ℝ) (1 / 2 : ℝ) ⊆ {x : ℝ | p.IsRoot x} := fun x hx ↦ by
    change p.eval x = 0
    by_contra hne
    have hmemU : (⟨x, hx.1, by linarith [hx.2]⟩ : Set.Icc (0 : ℝ) 1) ∈ U := ⟨hx.2, hne⟩
    rw [hU_empty] at hmemU
    exact hmemU
  have hp_zero : p = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot p
      ((Set.Ico_infinite (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))).mono hroots)
  ext r
  · have := iteratedDeriv_hermiteUnitPoly_zero m v.1 v.2 r
    rw [show hermiteUnitPoly m v.1 v.2 = 0 from hp_zero] at this
    simpa [iteratedDeriv_const_zero] using this.symm
  · have := iteratedDeriv_hermiteUnitPoly_one m v.1 v.2 r
    rw [show hermiteUnitPoly m v.1 v.2 = 0 from hp_zero] at this
    simpa [iteratedDeriv_const_zero] using this.symm

private theorem inner_poly_eq_inner_halfRestrictPoly (m : ℕ) {p : Polynomial ℝ}
    (hp : p.natDegree ≤ 2 * m + 1) {u : Lp ℝ 2 unitIccComapMeasure}
    (hu : u ∈ halfZeroL2Submodule) :
    ⟪(⟨fun x : Set.Icc (0 : ℝ) 1 ↦ p.eval (x : ℝ),
        p.continuous.comp continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)).toLp 2
          unitIccComapMeasure ℝ, u⟫_ℝ =
      ⟪halfRestrictPoly m (fun r ↦ iteratedDeriv r.1 p.eval 0,
        fun r ↦ iteratedDeriv r.1 p.eval 1), u⟫_ℝ := by
  let v : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
    (fun r ↦ iteratedDeriv r.1 p.eval 0, fun r ↦ iteratedDeriv r.1 p.eval 1)
  have hp_eq : hermiteUnitPoly m v.1 v.2 = p := hermiteUnitPoly_eq_of_natDegree_le hp
  let f : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x : Set.Icc (0 : ℝ) 1 ↦ p.eval (x : ℝ), p.continuous.comp continuous_subtype_val⟩
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp (p := 2) (μ := unitIccComapMeasure) (𝕜 := ℝ),
    (memLp_halfRestrictPoly_fn m v).coeFn_toLp, (mem_halfZeroL2Submodule_iff u).1 hu]
    with x hfx hvx hux
  rw [hfx]
  have hvx' : (halfRestrictPoly m v : Set.Icc (0 : ℝ) 1 → ℝ) x =
      halfIntervalSet.indicator (fun y : Set.Icc (0 : ℝ) 1 ↦ p.eval (y : ℝ)) x := by
    simpa only [halfRestrictPoly, LinearMap.coe_mk, AddHom.coe_mk, hp_eq] using hvx
  rw [hvx']
  by_cases hx : (x : ℝ) < (1 / 2 : ℝ)
  · have hx_mem : x ∈ halfIntervalSet := hx
    simp [f, hx_mem]
  · simp [hux (not_lt.1 hx)]

/-- Unconditional existence of an orthogonal $C^m$ Hermite spline boundary seed block on `[0, 1]`
for every regularity order `m : ℕ`. -/
theorem exists_orthogonalSplineSeed (m : ℕ) : Nonempty (OrthogonalSplineSeed m) := by
  let Q_all : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure) := LinearMap.range (halfRestrictPoly m)
  let inrMap : (Fin (m + 1) → ℝ) →ₗ[ℝ] Lp ℝ 2 unitIccComapMeasure :=
    (halfRestrictPoly m).comp (LinearMap.inr ℝ (Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ))
  let P₂ : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure) := LinearMap.range inrMap
  let P₁ : Submodule ℝ (Lp ℝ 2 unitIccComapMeasure) := Q_all ⊓ P₂ᗮ
  have hQ_le : Q_all ≤ halfZeroL2Submodule := by
    rintro _ ⟨v, rfl⟩; exact halfRestrictPoly_mem_halfZeroL2Submodule m v
  have hP₂_le_Q : P₂ ≤ Q_all := by rintro _ ⟨v₁, rfl⟩; exact ⟨(0, v₁), rfl⟩
  have hP₁_le_Q : P₁ ≤ Q_all := inf_le_left
  have hP_orth : ∀ x ∈ P₁, ∀ y ∈ P₂, ⟪x, y⟫_ℝ = 0 := fun x hx y hy ↦ by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).1 hx.2 y hy
  have : FiniteDimensional ℝ Q_all := LinearMap.finiteDimensional_range (halfRestrictPoly m)
  have : FiniteDimensional ℝ P₂ := Submodule.finiteDimensional_of_le hP₂_le_Q
  have : FiniteDimensional ℝ P₁ := Submodule.finiteDimensional_of_le hP₁_le_Q
  have hP₁P₂_inf : P₁ ⊓ P₂ = ⊥ :=
    eq_bot_iff.2 fun x hx ↦ inner_self_eq_zero.1 (hP_orth x hx.1 x hx.2)
  have hP₁P₂_sup : P₁ ⊔ P₂ = Q_all := by
    refine le_antisymm (sup_le hP₁_le_Q hP₂_le_Q) fun x hx ↦ ?_
    have hproj : (P₂.starProjection x : Lp ℝ 2 unitIccComapMeasure) ∈ P₂ := Submodule.coe_mem _
    have hsub : x - (P₂.starProjection x : Lp ℝ 2 unitIccComapMeasure) ∈ P₁ :=
      ⟨Submodule.sub_mem Q_all hx (hP₂_le_Q hproj), Submodule.sub_starProjection_mem_orthogonal x⟩
    rw [show x = (x - (P₂.starProjection x : Lp ℝ 2 unitIccComapMeasure)) +
      (P₂.starProjection x : Lp ℝ 2 unitIccComapMeasure) by abel]
    exact Submodule.add_mem_sup hsub hproj
  have hfin_P₁ : Module.finrank ℝ P₁ = m + 1 := by
    have hfin_Q : Module.finrank ℝ Q_all = 2 * (m + 1) := by
      rw [LinearMap.finrank_range_of_inj (halfRestrictPoly_injective m), Module.finrank_prod,
        Module.finrank_fin_fun]
      ring
    have hinr_inj : Function.Injective inrMap :=
      (halfRestrictPoly_injective m).comp fun _ _ h ↦ by simpa using h
    have hfin_P₂ : Module.finrank ℝ P₂ = m + 1 := by
      rw [LinearMap.finrank_range_of_inj hinr_inj, Module.finrank_fin_fun]
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
    rw [hP₁P₂_sup, hP₁P₂_inf, finrank_bot, add_zero, hfin_Q, hfin_P₂] at hsum
    omega
  let bP₁ : OrthonormalBasis (Fin (m + 1)) ℝ P₁ :=
    (stdOrthonormalBasis ℝ P₁).reindex (finCongr hfin_P₁)
  let p : Fin (m + 1) → Lp ℝ 2 unitIccComapMeasure := fun i ↦ (bP₁ i : Lp ℝ 2 unitIccComapMeasure)
  have hp_mem : ∀ i, p i ∈ P₁ := fun i ↦ (bP₁ i).2
  have hp_orth : Orthonormal ℝ p := orthonormal_iff_ite.2 fun i j ↦ by
    simpa [p] using (orthonormal_iff_ite.1 bP₁.orthonormal) i j
  have hp_span : Submodule.span ℝ (Set.range p) = P₁ := by
    have hmap := congrArg (Submodule.map P₁.subtype) bP₁.toBasis.span_eq
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at hmap
  choose v hv using fun i ↦ hP₁_le_Q (hp_mem i)
  let v₀ : Fin (m + 1) → Fin (m + 1) → ℝ := fun i ↦ (v i).1
  let v₁ : Fin (m + 1) → Fin (m + 1) → ℝ := fun i ↦ (v i).2
  have hv₀_li : LinearIndependent ℝ v₀ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum_eq : ∑ i : Fin (m + 1), c i • p i =
        halfRestrictPoly m (0, ∑ i : Fin (m + 1), c i • v₁ i) := by
      have h1 : ∑ i : Fin (m + 1), c i • p i =
          halfRestrictPoly m (∑ i : Fin (m + 1), c i • v i) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hv i]
      rw [h1]
      congr 1
      refine Prod.ext ?_ ?_
      · simpa only [Prod.fst_sum, Prod.smul_fst] using hc
      · simp only [Prod.snd_sum, Prod.smul_snd, v₁]
    have hzero : ∑ i : Fin (m + 1), c i • p i = 0 := by
      have hmem : ∑ i : Fin (m + 1), c i • p i ∈ P₁ ⊓ P₂ :=
        ⟨Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hp_mem i),
          by rw [hsum_eq]; exact ⟨∑ i : Fin (m + 1), c i • v₁ i, rfl⟩⟩
      rwa [hP₁P₂_inf, Submodule.mem_bot] at hmem
    exact (Fintype.linearIndependent_iff.1 hp_orth.linearIndependent) c hzero
  let h₀Jets : Fin (m + 1) → Fin (2 ^ 1 + 1) → Fin (m + 1) → ℝ :=
    fun i k ↦ if k.1 = 0 then v₀ i else 0
  let h₀ : Fin (m + 1) → Lp ℝ 2 unitIccComapMeasure :=
    fun i ↦ dyadicHermiteToLp m 1 (h₀Jets i)
  have hh₀_half : ∀ (i : Fin (m + 1)) (j : Fin (2 ^ 1 + 1)),
      (1 / 2 : ℝ) ≤ (j.1 : ℝ) * (2 : ℝ) ^ (-(1 : ℤ)) → h₀Jets i j = 0 := fun i j hj ↦ by
    have hj0 : j.1 ≠ 0 := by intro h0; rw [h0] at hj; norm_num at hj
    simp only [h₀Jets, hj0, ↓reduceIte]
  have hh₀_mem : ∀ i, h₀ i ∈ halfZeroL2Submodule := fun i ↦ by
    rw [mem_halfZeroL2Submodule_iff]
    filter_upwards [(dyadicHermiteSplineC m 1 (h₀Jets i)).coeFn_toLp (p := 2)
      (μ := unitIccComapMeasure) (𝕜 := ℝ)] with x hx hx_ge
    rw [show h₀ i = (dyadicHermiteSplineC m 1 (h₀Jets i)).toLp 2 unitIccComapMeasure ℝ from
      dyadicHermiteToLp_apply m 1 (h₀Jets i), hx, dyadicHermiteSplineC_apply]
    exact dyadicHermiteSpline_eq_zero_of_half_le_of_one_le le_rfl (hh₀_half i) hx_ge
  obtain ⟨K, hK, z, hz_mem, hcross, horthP₂, hgram⟩ :=
    exists_orthogonal_poly_lift isClosed_halfZeroL2Submodule
      (dyadicHermiteHalfZeroSubmodule_mono m)
      (dyadicHermiteHalfZeroSubmodule_le_halfZeroL2Submodule m)
      (finiteDimensional_dyadicHermiteHalfZeroSubmodule m)
      (exists_finrank_le_dyadicHermiteHalfZeroSubmodule m)
      (halfZeroL2Submodule_le_topologicalClosure_iSup_dyadicHermiteHalfZeroSubmodule m)
      (hP₁_le_Q.trans hQ_le) (hP₂_le_Q.trans hQ_le) hP_orth p hp_mem hp_orth hp_span h₀ hh₀_mem
  choose zJets hzJets_zero hzJets_half hzJets_lp using
    fun i ↦ (mem_dyadicHermiteHalfZeroSubmodule_iff m K (z i)).1 (hz_mem i)
  let h₀RefJets : Fin (m + 1) → Fin (2 ^ K + 1) → Fin (m + 1) → ℝ :=
    fun i k r ↦ iteratedDeriv r.1 (dyadicHermiteSpline m 1 (h₀Jets i))
      ((k.1 : ℝ) * (2 : ℝ) ^ (-(K : ℤ)))
  have hh₀Ref_lp : ∀ i, dyadicHermiteToLp m K (h₀RefJets i) = h₀ i := fun i ↦ by
    have hC : dyadicHermiteSplineC m K (h₀RefJets i) = dyadicHermiteSplineC m 1 (h₀Jets i) := by
      ext x
      rw [dyadicHermiteSplineC_apply, dyadicHermiteSplineC_apply]
      exact dyadicHermiteSpline_refine_eq (by omega : 1 ≤ K) (h₀Jets i) x
    rw [dyadicHermiteToLp_apply, hC, ← dyadicHermiteToLp_apply]
  have hh₀Ref_zero : ∀ i, h₀RefJets i ⟨0, Nat.succ_pos _⟩ = v₀ i := fun i ↦ by
    ext r
    simpa [h₀RefJets, h₀Jets] using
      iteratedDeriv_dyadicHermiteSpline_knot m 1 (h₀Jets i) ⟨0, Nat.succ_pos _⟩ r
  have hh₀Ref_half : ∀ (i : Fin (m + 1)) (j : Fin (2 ^ K + 1)),
      (1 / 2 : ℝ) ≤ (j.1 : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) → h₀RefJets i j = 0 := fun i j hj ↦ by
    ext r
    have hcd : ContDiff ℝ r.1 (dyadicHermiteSpline m 1 (h₀Jets i)) :=
      (contDiff_dyadicHermiteSpline m 1 (h₀Jets i)).of_le (by exact_mod_cast Nat.le_of_lt_succ r.2)
    have hcongr : iteratedDeriv r.1 (dyadicHermiteSpline m 1 (h₀Jets i))
          ((j.1 : ℝ) * (2 : ℝ) ^ (-(K : ℤ))) =
        iteratedDeriv r.1 (fun _ : ℝ ↦ (0 : ℝ)) ((j.1 : ℝ) * (2 : ℝ) ^ (-(K : ℤ))) := by
      rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici (1 / 2 : ℝ)) hcd.contDiffAt hj,
        ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici (1 / 2 : ℝ))
          contDiff_const.contDiffAt hj]
      exact iteratedDerivWithin_congr
        (fun y hy ↦ dyadicHermiteSpline_eq_zero_of_half_le_of_one_le le_rfl (hh₀_half i) hy) hj
    simpa [h₀RefJets, iteratedDeriv_const_zero] using hcongr
  let uJets : Fin (m + 1) → Fin (2 ^ K + 1) → Fin (m + 1) → ℝ := fun i ↦ h₀RefJets i + zJets i
  have huJets_zero : ∀ i, uJets i ⟨0, Nat.succ_pos _⟩ = v₀ i := fun i ↦ by
    change h₀RefJets i ⟨0, Nat.succ_pos _⟩ + zJets i ⟨0, Nat.succ_pos _⟩ = v₀ i
    rw [hh₀Ref_zero i, hzJets_zero i, add_zero]
  have huJets_half : ∀ (i : Fin (m + 1)) (j : Fin (2 ^ K + 1)),
      (1 / 2 : ℝ) ≤ (j.1 : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) → uJets i j = 0 := fun i j hj ↦ by
    change h₀RefJets i j + zJets i j = 0
    rw [hh₀Ref_half i j hj, hzJets_half i j hj, add_zero]
  have huJets_lp : ∀ i, dyadicHermiteToLp m K (uJets i) = h₀ i + z i := fun i ↦ by
    rw [map_add, hh₀Ref_lp i, hzJets_lp i]
  let b₀ : Module.Basis (Fin (m + 1)) ℝ (Fin (m + 1) → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hv₀_li (by simp)
  let B : Fin (m + 1) → Fin (m + 1) → ℝ := fun r i ↦ b₀.repr (Pi.single r 1) i
  have hB_inv : ∀ r : Fin (m + 1), ∑ i : Fin (m + 1), B r i • v₀ i = Pi.single r (1 : ℝ) :=
    fun r ↦ by simpa [B, b₀, coe_basisOfLinearIndependentOfCardEqFinrank] using
      b₀.sum_repr (Pi.single r (1 : ℝ))
  let leftJets : Fin (m + 1) → Fin (2 ^ K + 1) → Fin (m + 1) → ℝ :=
    fun r ↦ ∑ i : Fin (m + 1), B r i • uJets i
  refine ⟨⟨K, hK, leftJets, ?_, ?_, ?_⟩⟩
  · intro r s
    have h0 : leftJets r ⟨0, Nat.succ_pos _⟩ = Pi.single r (1 : ℝ) := by
      rw [← hB_inv r]
      ext t
      simp only [leftJets, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, huJets_zero]
    rw [h0, Pi.single_apply]
    simp only [eq_comm]
  · intro r j hj
    ext s
    simp only [leftJets, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, huJets_half _ j hj,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  · intro poly hpoly s
    let w₀ : Fin (m + 1) → ℝ := fun r ↦ iteratedDeriv r.1 poly.eval 0
    let w₁ : Fin (m + 1) → ℝ := fun r ↦ iteratedDeriv r.1 poly.eval 1
    let c : Fin (m + 1) → ℝ := fun i ↦ ∑ r : Fin (m + 1), w₀ r * B r i
    have hw₀_eq : ∑ i : Fin (m + 1), c i • v₀ i = w₀ := by
      ext t
      have h1 : ∑ i : Fin (m + 1), c i * v₀ i t =
          ∑ r : Fin (m + 1), w₀ r * (∑ i : Fin (m + 1), B r i * v₀ i t) := by
        simp only [c, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : ∀ r : Fin (m + 1),
          ∑ i : Fin (m + 1), B r i * v₀ i t = (Pi.single r (1 : ℝ) : Fin (m + 1) → ℝ) t := by
        intro r
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun (hB_inv r) t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h1, h2, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hleft_lp : ∀ r : Fin (m + 1),
        dyadicHermiteToLp m K (leftJets r) = ∑ i : Fin (m + 1), B r i • (h₀ i + z i) := fun r ↦ by
      simp only [leftJets, map_sum, map_smul, huJets_lp]
    have hsum_left : ∑ r : Fin (m + 1), w₀ r • dyadicHermiteToLp m K (leftJets r) =
        ∑ i : Fin (m + 1), c i • (h₀ i + z i) := by
      simp only [hleft_lp, Finset.smul_sum, smul_smul, c, Finset.sum_smul]
      rw [Finset.sum_comm]
    have hrem_P₂ : halfRestrictPoly m (w₀, w₁) - ∑ i : Fin (m + 1), c i • p i ∈ P₂ := by
      have hsum_p : ∑ i : Fin (m + 1), c i • p i =
          halfRestrictPoly m (w₀, ∑ i : Fin (m + 1), c i • v₁ i) := by
        have h1 : ∑ i : Fin (m + 1), c i • p i =
            halfRestrictPoly m (∑ i : Fin (m + 1), c i • v i) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hv i]
        rw [h1]
        congr 1
        refine Prod.ext ?_ ?_
        · simpa only [Prod.fst_sum, Prod.smul_fst] using hw₀_eq
        · simp only [Prod.snd_sum, Prod.smul_snd, v₁]
      rw [hsum_p, ← map_sub]
      refine ⟨w₁ - ∑ i : Fin (m + 1), c i • v₁ i, ?_⟩
      change halfRestrictPoly m (0, w₁ - ∑ i : Fin (m + 1), c i • v₁ i) = _
      congr 1
      exact Prod.ext (by simp) (by simp)
    have horth_u : ∀ j : Fin (m + 1),
        ⟪(⟨fun x : Set.Icc (0 : ℝ) 1 ↦ poly.eval (x : ℝ),
            poly.continuous.comp continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)).toLp 2
              unitIccComapMeasure ℝ -
          ∑ i : Fin (m + 1), c i • (h₀ i + z i), h₀ j + z j⟫_ℝ = 0 := fun j ↦ by
      have huj_mem : h₀ j + z j ∈ halfZeroL2Submodule :=
        Submodule.add_mem _ (hh₀_mem j)
          (dyadicHermiteHalfZeroSubmodule_le_halfZeroL2Submodule m K (hz_mem j))
      rw [inner_sub_left, inner_poly_eq_inner_halfRestrictPoly m hpoly huj_mem]
      have hpoly_inner : ⟪halfRestrictPoly m (w₀, w₁), h₀ j + z j⟫_ℝ = c j * (1 / 2 : ℝ) := by
        have hsplit : halfRestrictPoly m (w₀, w₁) =
            (∑ i : Fin (m + 1), c i • p i) +
              (halfRestrictPoly m (w₀, w₁) - ∑ i : Fin (m + 1), c i • p i) := by abel
        rw [hsplit, inner_add_left,
          real_inner_comm (h₀ j + z j) (halfRestrictPoly m (w₀, w₁) - _),
          horthP₂ j _ hrem_P₂, add_zero, sum_inner]
        have hterm : ∀ i : Fin (m + 1),
            ⟪c i • p i, h₀ j + z j⟫_ℝ = c i * (if i = j then (1 / 2 : ℝ) else 0) := fun i ↦ by
          rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm, hcross j i]
          simp only [eq_comm]
        simp only [hterm, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hu_inner : ⟪∑ i : Fin (m + 1), c i • (h₀ i + z i), h₀ j + z j⟫_ℝ =
          c j * (1 / 2 : ℝ) := by
        rw [sum_inner]
        have hterm : ∀ i : Fin (m + 1),
            ⟪c i • (h₀ i + z i), h₀ j + z j⟫_ℝ = c i * (if i = j then (1 / 2 : ℝ) else 0) :=
          fun i ↦ by rw [inner_smul_left, RCLike.conj_to_real, hgram i j]
        simp only [hterm, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hpoly_inner, hu_inner, sub_self]
    rw [show (∑ r : Fin (m + 1), (iteratedDeriv r.1 poly.eval 0) •
          dyadicHermiteToLp m K (leftJets r)) = ∑ i : Fin (m + 1), c i • (h₀ i + z i) from
        hsum_left, hleft_lp s, inner_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [inner_smul_right, horth_u j, mul_zero]

end PaperLib.MeasureTheory
