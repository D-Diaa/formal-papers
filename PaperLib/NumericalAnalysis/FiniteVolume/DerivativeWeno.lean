module

public import PaperLib.NumericalAnalysis.FiniteDifference.Stencil
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Arbitrary-Order Central WENO Derivative Reconstruction and Cell-Average Primitives

Reusable finite-volume infrastructure for arbitrary-order Central WENO (CWENO) derivative
reconstruction, cell-average primitive reconstruction, smoothness indicators, and nonlinear weights
on canonical `Polynomial ℝ`, `Fin r → K`, and `MeasureTheory.volume` interval integrals:

1. **Ideal linear weights and substencil geometry** (`cwenoDerivIdealWeight`,
   `cwenoSubstencilNodes`, `cwenoCentralNodes`): for arbitrary order parameter `r ≥ 1`, the
   squared-binomial ideal weights $c_k^r = \binom{r-1}{k}^2 / \binom{2r-2}{r-1}$ form a strictly
   positive partition of unity (`sum_cwenoDerivIdealWeight_eq_one`, `cwenoDerivIdealWeight_pos`,
   `cwenoDerivIdealWeight_lt_one`). Over any characteristic-zero field `K`, for `r ≥ 2` and
   nonzero mesh spacing `h ≠ 0`, the ideal weighted combination of first derivatives at `x₀` of the
   `r` substencil Lagrange interpolants reproduces the derivative of the `(2r - 1)`-node central
   Lagrange interpolant (`cwenoDeriv_substencil_combination`).
2. **Constructive cell-average polynomials and primitive bridge** (`cwenoInterfaceNodes`,
   `cwenoCumSum`, `cwenoCellAvgPoly`): builds the degree-`< r` polynomial `p` whose cell averages
   over `[x_j - h/2, x_j + h/2]` on substencil `k` equal `f j` (`cwenoCellAvgPoly_degree_lt`,
   `cwenoCellAvgPoly_integral_eq`), as the formal derivative of the `(r + 1)`-node interface
   interpolant of cumulative sums. Any antiderivative `P` of `p` satisfies the exact primitive-to-
   interpolant difference identity (`cwenoPrimitive_diff_eq_interpolant`).
3. **1D derivative smoothness indicators and nonlinear weights** (`cwenoDerivSmoothnessIndicator`,
   `cwenoDerivRawWeight`, `cwenoDerivNonlinearWeight`): nonnegativity
   (`cwenoDerivSmoothnessIndicator_nonneg`), vanishing on constants
   (`cwenoDerivSmoothnessIndicator_C`), constant-shift invariance
   (`cwenoDerivSmoothnessIndicator_add_C`), simplex partition of unity
   (`cwenoDerivNonlinearWeight_pos`, `cwenoDerivNonlinearWeight_lt_one`,
   `sum_cwenoDerivNonlinearWeight_eq_one`), smooth recovery
   (`cwenoDerivNonlinearWeight_eq_ideal_of_const_si`), and relative discontinuity suppression.
4. **Concrete witnesses**: closed-form ideal weights for `r = 2, 3, 4` and a step-discontinuity
   nonlinear weight suppression witness.

## Main declarations

- Ideal weights & substencil nodes: `NumericalAnalysis.FiniteVolume.cwenoDerivIdealWeight`,
  `NumericalAnalysis.FiniteVolume.cwenoSubstencilNodes`,
  `NumericalAnalysis.FiniteVolume.cwenoCentralNodes`,
  `NumericalAnalysis.FiniteVolume.sum_cwenoDerivIdealWeight_eq_one`,
  `NumericalAnalysis.FiniteVolume.cwenoDerivIdealWeight_pos`,
  `NumericalAnalysis.FiniteVolume.cwenoDerivIdealWeight_lt_one`,
  `NumericalAnalysis.FiniteVolume.cwenoDeriv_substencil_combination`.
- Cell-average primitives & bridge: `NumericalAnalysis.FiniteVolume.cwenoInterfaceNodes`,
  `NumericalAnalysis.FiniteVolume.cwenoCumSum`, `NumericalAnalysis.FiniteVolume.cwenoCellAvgPoly`,
  `NumericalAnalysis.FiniteVolume.cwenoCellAvgPoly_degree_lt`,
  `NumericalAnalysis.FiniteVolume.cwenoCellAvgPoly_integral_eq`,
  `NumericalAnalysis.FiniteVolume.cwenoPrimitive_diff_eq_interpolant`.
- Smoothness indicators & nonlinear weights:
  `NumericalAnalysis.FiniteVolume.cwenoDerivSmoothnessIndicator`,
  `NumericalAnalysis.FiniteVolume.cwenoDerivRawWeight`,
  `NumericalAnalysis.FiniteVolume.cwenoDerivNonlinearWeight`,
  `NumericalAnalysis.FiniteVolume.cwenoDerivSmoothnessIndicator_nonneg`,
  `NumericalAnalysis.FiniteVolume.cwenoDerivSmoothnessIndicator_C`,
  `NumericalAnalysis.FiniteVolume.cwenoDerivSmoothnessIndicator_add_C`,
  `NumericalAnalysis.FiniteVolume.cwenoDerivNonlinearWeight_pos`,
  `NumericalAnalysis.FiniteVolume.cwenoDerivNonlinearWeight_lt_one`,
  `NumericalAnalysis.FiniteVolume.sum_cwenoDerivNonlinearWeight_eq_one`,
  `NumericalAnalysis.FiniteVolume.cwenoDerivNonlinearWeight_eq_ideal_of_const_si`.
- Concrete witnesses: `NumericalAnalysis.FiniteVolume.cwenoDerivIdealWeight_two`,
  `NumericalAnalysis.FiniteVolume.cwenoDerivIdealWeight_three`,
  `NumericalAnalysis.FiniteVolume.cwenoDerivIdealWeight_four`,
  `NumericalAnalysis.FiniteVolume.cwenoDerivNonlinearWeight_step_witness`.
-/

@[expose] public section

open scoped Polynomial

namespace NumericalAnalysis.FiniteVolume

/-! ### Ideal Weights and Substencil Geometry -/

section IdealWeightsAndNodes

/-- Ideal linear weight $c_k^r = \binom{r - 1}{k}^2 / \binom{2r - 2}{r - 1}$ for the `k`-th
`r`-point substencil in arbitrary-order Central WENO derivative reconstruction. -/
noncomputable def cwenoDerivIdealWeight (K : Type*) [Field K] (r : ℕ) (k : Fin r) : K :=
  ((Nat.choose (r - 1) k.1 : K) ^ 2) / (Nat.choose (2 * r - 2) (r - 1) : K)

/-- Uniform substencil node coordinates $x_0 + (j + k - (r - 1)) h$ (`j : Fin r`) for the
`k`-th `r`-point substencil centered at `x₀` with spacing `h`. -/
def cwenoSubstencilNodes (K : Type*) [Ring K] (r : ℕ) (x₀ h : K) (k : Fin r) : Fin r → K :=
  fun j ↦ x₀ + (((j.1 : ℤ) + (k.1 : ℤ) - (r - 1 : ℤ)) : K) * h

/-- Full central stencil node coordinates $x_0 + (j - (r - 1)) h$ (`j : Fin (2 * r - 1)`)
centered at `x₀` with spacing `h`. -/
def cwenoCentralNodes (K : Type*) [Ring K] (r : ℕ) (x₀ h : K) : Fin (2 * r - 1) → K :=
  fun j ↦ x₀ + (((j.1 : ℤ) - (r - 1 : ℤ)) : K) * h

/-- Definitional characterization of `cwenoDerivIdealWeight`. -/
theorem cwenoDerivIdealWeight_def (K : Type*) [Field K] (r : ℕ) (k : Fin r) :
    cwenoDerivIdealWeight K r k =
      ((Nat.choose (r - 1) k.1 : K) ^ 2) / (Nat.choose (2 * r - 2) (r - 1) : K) :=
  rfl

/-- Definitional characterization of `cwenoSubstencilNodes`. -/
theorem cwenoSubstencilNodes_def (K : Type*) [Ring K] (r : ℕ) (x₀ h : K) (k : Fin r) :
    cwenoSubstencilNodes K r x₀ h k =
      fun j ↦ x₀ + (((j.1 : ℤ) + (k.1 : ℤ) - (r - 1 : ℤ)) : K) * h :=
  rfl

/-- Definitional characterization of `cwenoCentralNodes`. -/
theorem cwenoCentralNodes_def (K : Type*) [Ring K] (r : ℕ) (x₀ h : K) :
    cwenoCentralNodes K r x₀ h =
      fun j ↦ x₀ + (((j.1 : ℤ) - (r - 1 : ℤ)) : K) * h :=
  rfl

@[simp, grind =]
theorem cwenoSubstencilNodes_apply (K : Type*) [Ring K] (r : ℕ) (x₀ h : K) (k j : Fin r) :
    cwenoSubstencilNodes K r x₀ h k j =
      x₀ + (((j.1 : ℤ) + (k.1 : ℤ) - (r - 1 : ℤ)) : K) * h :=
  rfl

@[simp, grind =]
theorem cwenoCentralNodes_apply (K : Type*) [Ring K] (r : ℕ) (x₀ h : K) (j : Fin (2 * r - 1)) :
    cwenoCentralNodes K r x₀ h j = x₀ + (((j.1 : ℤ) - (r - 1 : ℤ)) : K) * h :=
  rfl

/-- Symmetry of the ideal weights under substencil reversal `k ↦ r - 1 - k`. -/
theorem cwenoDerivIdealWeight_rev (K : Type*) [Field K] (r : ℕ) (k : Fin r) :
    cwenoDerivIdealWeight K r k.rev = cwenoDerivIdealWeight K r k := by
  simp only [cwenoDerivIdealWeight_def, Fin.val_rev]
  have hk : k.1 ≤ r - 1 := Nat.le_pred_of_lt k.2
  rw [show r - (k.1 + 1) = r - 1 - k.1 by omega, Nat.choose_symm hk]

/-- For `1 ≤ r` over a characteristic-zero field, the ideal derivative WENO weights sum to `1`
via Vandermonde's identity. -/
theorem sum_cwenoDerivIdealWeight_eq_one {K : Type*} [Field K] [CharZero K]
    {r : ℕ} (hr : 1 ≤ r) :
    ∑ k : Fin r, cwenoDerivIdealWeight K r k = 1 := by
  simp only [cwenoDerivIdealWeight_def, ← Finset.sum_div]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hsum_nat :
      ∑ k : Fin (n + 1), Nat.choose n k.1 ^ 2 = Nat.choose (2 * n) n := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ Nat.choose n j ^ 2), Nat.sum_range_choose_sq]
  have hsum_K :
      ∑ k : Fin (n + 1), (Nat.choose (n + 1 - 1) k.1 : K) ^ 2 =
        (Nat.choose (2 * (n + 1) - 2) (n + 1 - 1) : K) := by
    simpa [Nat.succ_sub_one, show 2 * (n + 1) - 2 = 2 * n by omega] using
      congrArg (Nat.cast (R := K)) hsum_nat
  have hden_ne : (Nat.choose (2 * (n + 1) - 2) (n + 1 - 1) : K) ≠ 0 := by
    refine Nat.cast_ne_zero.mpr (Nat.ne_of_gt ?_)
    exact Nat.choose_pos (by omega)
  rw [hsum_K, div_self hden_ne]

/-- For `1 ≤ r` over an ordered field, every ideal derivative WENO weight is strictly positive. -/
theorem cwenoDerivIdealWeight_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {r : ℕ} (hr : 1 ≤ r) (k : Fin r) :
    0 < cwenoDerivIdealWeight K r k := by
  rw [cwenoDerivIdealWeight_def]
  have hnum : 0 < (Nat.choose (r - 1) k.1 : K) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_pred_of_lt k.2))
  have hden : 0 < (Nat.choose (2 * r - 2) (r - 1) : K) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  exact div_pos (sq_pos_of_pos hnum) hden

/-- For `2 ≤ r` over an ordered field, every ideal derivative WENO weight is strictly less than
`1`. -/
theorem cwenoDerivIdealWeight_lt_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {r : ℕ} (hr : 2 ≤ r) (k : Fin r) :
    cwenoDerivIdealWeight K r k < 1 := by
  have hsum : ∑ l : Fin r, cwenoDerivIdealWeight K r l = 1 :=
    sum_cwenoDerivIdealWeight_eq_one (by omega)
  let k' : Fin r := ⟨if k.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hne : k' ≠ k := by
    intro h
    have hval := congrArg Fin.val h
    dsimp only [k'] at hval
    split_ifs at hval with h0 <;> omega
  have hk'_pos : 0 < cwenoDerivIdealWeight K r k' := cwenoDerivIdealWeight_pos (by omega) k'
  have htail_le :
      cwenoDerivIdealWeight K r k' ≤
        ∑ l ∈ Finset.univ.erase k, cwenoDerivIdealWeight K r l :=
    Finset.single_le_sum (f := fun l : Fin r ↦ cwenoDerivIdealWeight K r l)
      (fun l _ ↦ le_of_lt (cwenoDerivIdealWeight_pos (by omega) l))
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k'⟩)
  have hsplit :
      cwenoDerivIdealWeight K r k + ∑ l ∈ Finset.univ.erase k, cwenoDerivIdealWeight K r l = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ k), hsum]
  linarith

/-- Injectivity of `cwenoSubstencilNodes` over a characteristic-zero ring with nonzero step `h`. -/
theorem cwenoSubstencilNodes_injective {K : Type*} [Ring K] [IsDomain K] [CharZero K]
    (r : ℕ) (x₀ : K) {h : K} (hh : h ≠ 0) (k : Fin r) :
    Function.Injective (cwenoSubstencilNodes K r x₀ h k) := by
  intro j₁ j₂ hj
  simp only [cwenoSubstencilNodes_apply] at hj
  have h1 := mul_right_cancel₀ hh (add_left_cancel hj)
  have h2 : (((j₁.1 : ℤ) + (k.1 : ℤ) - ((r : ℤ) - 1) : ℤ) : K) =
      (((j₂.1 : ℤ) + (k.1 : ℤ) - ((r : ℤ) - 1) : ℤ) : K) := by
    push_cast at h1 ⊢
    exact h1
  have h3 : (j₁.1 : ℤ) + (k.1 : ℤ) - ((r : ℤ) - 1) = (j₂.1 : ℤ) + (k.1 : ℤ) - ((r : ℤ) - 1) :=
    Int.cast_injective h2
  exact Fin.ext (by omega)

/-- Injectivity of `cwenoCentralNodes` over a characteristic-zero ring with nonzero step `h`. -/
theorem cwenoCentralNodes_injective {K : Type*} [Ring K] [IsDomain K] [CharZero K]
    (r : ℕ) (x₀ : K) {h : K} (hh : h ≠ 0) :
    Function.Injective (cwenoCentralNodes K r x₀ h) := by
  intro j₁ j₂ hj
  simp only [cwenoCentralNodes_apply] at hj
  have h1 := mul_right_cancel₀ hh (add_left_cancel hj)
  have h2 : (((j₁.1 : ℤ) - ((r : ℤ) - 1) : ℤ) : K) =
      (((j₂.1 : ℤ) - ((r : ℤ) - 1) : ℤ) : K) := by
    push_cast at h1 ⊢
    exact h1
  have h3 : (j₁.1 : ℤ) - ((r : ℤ) - 1) = (j₂.1 : ℤ) - ((r : ℤ) - 1) := Int.cast_injective h2
  exact Fin.ext (by omega)

end IdealWeightsAndNodes

/-! ### Ideal Derivative Reconstruction Identity -/

section IdealReconstruction

private theorem derivative_lagrangeInterpLinearMap_affine {K : Type*} [Field K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → K} (hu : Function.Injective u) (x₀ : K) {h : K} (hh : h ≠ 0) (v : ι → K) :
    (Polynomial.derivative (lagrangeInterpLinearMap (fun j ↦ x₀ + u j * h) v).1).eval x₀ =
      h⁻¹ * (Polynomial.derivative (lagrangeInterpLinearMap u v).1).eval 0 := by
  set Q : K[X] := (lagrangeInterpLinearMap u v).1
  set L : K[X] := Polynomial.C h⁻¹ * (Polynomial.X - Polynomial.C x₀)
  have hL_deg : L.natDegree = 1 := by
    have hL_eq : L = Polynomial.C h⁻¹ * Polynomial.X - Polynomial.C (h⁻¹ * x₀) := by
      simp only [L, mul_sub, ← map_mul]
    rw [hL_eq, Polynomial.natDegree_sub_C, Polynomial.natDegree_C_mul_X _ (inv_ne_zero hh)]
  set R : K[X] := Q.comp L
  have hR_deg : R.degree < Fintype.card ι := by
    have hQ_deg : Q.degree < Fintype.card ι :=
      Polynomial.mem_degreeLT.mp (lagrangeInterpLinearMap u v).2
    by_cases hQ0 : Q = 0
    · simp only [R, hQ0, Polynomial.zero_comp, Polynomial.degree_zero]
      exact lt_of_lt_of_le (WithBot.bot_lt_coe 0) (WithBot.coe_le_coe.mpr (Nat.zero_le _))
    · have hQ_nat : Q.natDegree < Fintype.card ι := by
        rw [Polynomial.degree_eq_natDegree hQ0] at hQ_deg
        exact WithBot.coe_lt_coe.mp hQ_deg
      have hR_nat : R.natDegree < Fintype.card ι := by
        simpa [R, Polynomial.natDegree_comp, hL_deg] using hQ_nat
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hR_nat)
  have hu' : Function.Injective (fun j ↦ x₀ + u j * h) := fun j₁ j₂ hj ↦
    hu (mul_right_cancel₀ hh (add_left_cancel hj))
  have hR_eq : (lagrangeInterpLinearMap (fun j ↦ x₀ + u j * h) v).1 = R := by
    rw [lagrangeInterpLinearMap_apply]
    refine (Lagrange.eq_interpolate_of_eval_eq (v := fun j ↦ x₀ + u j * h)
      (s := Finset.univ) (r := v) hu'.injOn (by simpa using hR_deg) ?_).symm
    intro j _
    simp only [R, L, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, add_sub_cancel_left, mul_comm (u j) h, ← mul_assoc,
      inv_mul_cancel₀ hh, one_mul]
    exact lagrangeInterpLinearMap_eval_node hu v j
  rw [hR_eq]
  have hL_deriv : Polynomial.derivative L = Polynomial.C h⁻¹ := by
    simp [L, Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_X]
  rw [show R = Q.comp L from rfl, Polynomial.derivative_comp, hL_deriv,
    Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C]
  have hLx : L.eval x₀ = 0 := by simp [L]
  rw [hLx, mul_comm]

private theorem prod_Ico_sub_eq_factorial (K : Type*) [Field K] (a b : ℤ) (hab : a ≤ b) :
    ∏ n ∈ Finset.Ico a b, ((b : K) - (n : K)) = (((b - a).toNat).factorial : K) := by
  have hbij : ∏ n ∈ Finset.Ico a b, ((b : K) - (n : K)) =
      ∏ j ∈ Finset.range (b - a).toNat, ((j + 1 : ℕ) : K) := by
    refine Finset.prod_bij (fun n _ ↦ (b - n - 1).toNat) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Ico] at hn
      simp only [Finset.mem_range]
      omega
    · intro n₁ hn₁ n₂ hn₂ h
      simp only [Finset.mem_Ico] at hn₁ hn₂
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨b - ((j : ℤ) + 1), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      simp only [Finset.mem_Ico] at hn
      have hnat : (((b - n - 1).toNat + 1 : ℕ) : ℤ) = b - n := by omega
      have hK : (((((b - n - 1).toNat + 1 : ℕ) : ℤ)) : K) = ((b - n : ℤ) : K) :=
        congrArg Int.cast hnat
      push_cast at hK ⊢
      exact hK.symm
  rw [hbij, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]

private theorem prod_Ioc_sub_eq_factorial (K : Type*) [Field K] (a b : ℤ) (hab : a ≤ b) :
    ∏ n ∈ Finset.Ioc a b, ((n : K) - (a : K)) = (((b - a).toNat).factorial : K) := by
  have hbij : ∏ n ∈ Finset.Ioc a b, ((n : K) - (a : K)) =
      ∏ j ∈ Finset.range (b - a).toNat, ((j + 1 : ℕ) : K) := by
    refine Finset.prod_bij (fun n _ ↦ (n - a - 1).toNat) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Ioc] at hn
      simp only [Finset.mem_range]
      omega
    · intro n₁ hn₁ n₂ hn₂ h
      simp only [Finset.mem_Ioc] at hn₁ hn₂
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨a + (j : ℤ) + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      simp only [Finset.mem_Ioc] at hn
      have hnat : (((n - a - 1).toNat + 1 : ℕ) : ℤ) = n - a := by omega
      have hK : (((((n - a - 1).toNat + 1 : ℕ) : ℤ)) : K) = ((n - a : ℤ) : K) :=
        congrArg Int.cast hnat
      push_cast at hK ⊢
      exact hK.symm
  rw [hbij, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]

private theorem prod_Icc_erase_zero_neg {K : Type*} [Field K] (u v : ℕ) :
    ∏ n ∈ (Finset.Icc (-(u : ℤ)) (v : ℤ)).erase 0, (-(n : K)) =
      (-1 : K) ^ v * (u.factorial : K) * (v.factorial : K) := by
  have hsplit : (Finset.Icc (-(u : ℤ)) (v : ℤ)).erase 0 =
      Finset.Ico (-(u : ℤ)) 0 ∪ Finset.Ioc 0 (v : ℤ) := by
    ext n
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Ico (-(u : ℤ)) 0) (Finset.Ioc 0 (v : ℤ)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_Ico, Finset.mem_Ioc] at hn1 hn2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  have hneg : ∏ n ∈ Finset.Ico (-(u : ℤ)) 0, (-(n : K)) = (u.factorial : K) := by
    simpa [Int.cast_zero, zero_sub] using prod_Ico_sub_eq_factorial K (-(u : ℤ)) 0 (by omega)
  have hpos : ∏ n ∈ Finset.Ioc 0 (v : ℤ), (-(n : K)) = (-1 : K) ^ v * (v.factorial : K) := by
    have hfac := prod_Ioc_sub_eq_factorial K 0 (v : ℤ) (by omega)
    simp only [Int.cast_zero, sub_zero, Int.toNat_natCast] at hfac
    rw [Finset.prod_neg, hfac, show (Finset.Ioc (0 : ℤ) (v : ℤ)).card = v by simp]
  rw [hneg, hpos]
  ring

private theorem prod_Icc_erase_pos_sub {K : Type*} [Field K] (u v d : ℕ) (hd : 1 ≤ d)
    (hdv : d ≤ v) :
    ∏ n ∈ (Finset.Icc (-(u : ℤ)) (v : ℤ)).erase (d : ℤ), ((d : K) - (n : K)) =
      (-1 : K) ^ (v - d) * ((u + d).factorial : K) * ((v - d).factorial : K) := by
  have hsplit : (Finset.Icc (-(u : ℤ)) (v : ℤ)).erase (d : ℤ) =
      Finset.Ico (-(u : ℤ)) (d : ℤ) ∪ Finset.Ioc (d : ℤ) (v : ℤ) := by
    ext n
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Ico (-(u : ℤ)) (d : ℤ)) (Finset.Ioc (d : ℤ) (v : ℤ)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_Ico, Finset.mem_Ioc] at hn1 hn2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  have hleft : ∏ n ∈ Finset.Ico (-(u : ℤ)) (d : ℤ), ((d : K) - (n : K)) =
      ((u + d).factorial : K) := by
    have hfac := prod_Ico_sub_eq_factorial K (-(u : ℤ)) (d : ℤ) (by omega)
    simp only [Int.cast_natCast] at hfac
    rw [hfac, show ((d : ℤ) - -(u : ℤ)).toNat = u + d by omega]
  have hright : ∏ n ∈ Finset.Ioc (d : ℤ) (v : ℤ), ((d : K) - (n : K)) =
      (-1 : K) ^ (v - d) * ((v - d).factorial : K) := by
    have hrew : ∏ n ∈ Finset.Ioc (d : ℤ) (v : ℤ), ((d : K) - (n : K)) =
        ∏ n ∈ Finset.Ioc (d : ℤ) (v : ℤ), (-((n : K) - (d : K))) :=
      Finset.prod_congr rfl fun n _ ↦ by ring
    have hfac := prod_Ioc_sub_eq_factorial K (d : ℤ) (v : ℤ) (by omega)
    simp only [Int.cast_natCast] at hfac
    rw [hrew, Finset.prod_neg, hfac, show ((v : ℤ) - (d : ℤ)).toNat = v - d by omega,
      show (Finset.Ioc (d : ℤ) (v : ℤ)).card = v - d by rw [Int.card_Ioc]; omega]
  rw [hleft, hright]
  ring

private theorem eval_zero_lagrange_basis_Icc_erase_zero {K : Type*} [Field K] [CharZero K]
    (u v d : ℕ) (hd : 1 ≤ d) (hdv : d ≤ v) :
    (Lagrange.basis ((Finset.Icc (-(u : ℤ)) (v : ℤ)).erase 0) (fun n : ℤ ↦ (n : K))
        (d : ℤ)).eval 0 =
      -((-1 : K) ^ d) * ((u.factorial : K) * (v.factorial : K)) /
        (((u + d).factorial : K) * ((v - d).factorial : K)) := by
  set s : Finset ℤ := (Finset.Icc (-(u : ℤ)) (v : ℤ)).erase 0
  have hd_mem : (d : ℤ) ∈ s := by
    simp only [s, Finset.mem_erase, Finset.mem_Icc]
    omega
  have h0_not_mem : (0 : ℤ) ∉ s.erase (d : ℤ) := by simp [s]
  have hd_not_mem : (d : ℤ) ∉ s.erase (d : ℤ) := Finset.notMem_erase _ _
  have hinsert_d : insert (d : ℤ) (s.erase (d : ℤ)) = s :=
    Finset.insert_erase hd_mem
  have hinsert_0 :
      insert (0 : ℤ) (s.erase (d : ℤ)) = (Finset.Icc (-(u : ℤ)) (v : ℤ)).erase (d : ℤ) := by
    ext n
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc, s]
    omega
  have hnum_mul :
      (-((d : ℤ) : K)) * ∏ n ∈ s.erase (d : ℤ), (-(n : K)) =
        (-1 : K) ^ v * (u.factorial : K) * (v.factorial : K) := by
    rw [← Finset.prod_insert (f := fun n : ℤ ↦ -(n : K)) hd_not_mem, hinsert_d]
    exact prod_Icc_erase_zero_neg u v
  have hden_mul :
      ((d : ℤ) : K) * ∏ n ∈ s.erase (d : ℤ), (((d : ℤ) : K) - (n : K)) =
        (-1 : K) ^ (v - d) * ((u + d).factorial : K) * ((v - d).factorial : K) := by
    have h0term : (((d : ℤ) : K) - ((0 : ℤ) : K)) *
        ∏ n ∈ s.erase (d : ℤ), (((d : ℤ) : K) - (n : K)) =
        ∏ n ∈ (Finset.Icc (-(u : ℤ)) (v : ℤ)).erase (d : ℤ), (((d : ℤ) : K) - (n : K)) := by
      rw [← hinsert_0]
      exact (Finset.prod_insert (f := fun n : ℤ ↦ ((d : ℤ) : K) - (n : K)) h0_not_mem).symm
    have h0sub : (((d : ℤ) : K) - ((0 : ℤ) : K)) = ((d : ℤ) : K) := by simp
    nth_rw 1 [← h0sub]
    rw [h0term]
    simpa using prod_Icc_erase_pos_sub (K := K) u v d hd hdv
  have hbasis_eval :
      (Lagrange.basis s (fun n : ℤ ↦ (n : K)) (d : ℤ)).eval 0 =
        (∏ n ∈ s.erase (d : ℤ), (-(n : K))) /
          (∏ n ∈ s.erase (d : ℤ), (((d : ℤ) : K) - (n : K))) := by
    simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      zero_sub, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib, mul_comm]
  rw [hbasis_eval]
  have hd_ne : ((d : ℤ) : K) ≠ 0 := by
    simp only [Int.cast_natCast]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hPden_ne : (∏ n ∈ s.erase (d : ℤ), (((d : ℤ) : K) - (n : K))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro n hn
    simp only [Finset.mem_erase] at hn
    exact sub_ne_zero.mpr (fun heq ↦ hn.1 (Int.cast_injective heq).symm)
  have hfac_ne : (((u + d).factorial : K) * ((v - d).factorial : K)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hpow_rel : (-1 : K) ^ v = (-1 : K) ^ d * (-1 : K) ^ (v - d) := by
    rw [← pow_add, Nat.add_sub_of_le hdv]
  rw [div_eq_div_iff hPden_ne hfac_ne]
  have hkey :
      ((d : ℤ) : K) * (-((d : ℤ) : K)) *
          ((∏ n ∈ s.erase (d : ℤ), (-(n : K))) *
            (((u + d).factorial : K) * ((v - d).factorial : K))) =
        ((d : ℤ) : K) * (-((d : ℤ) : K)) *
          (-((-1 : K) ^ d) * ((u.factorial : K) * (v.factorial : K)) *
            ∏ n ∈ s.erase (d : ℤ), (((d : ℤ) : K) - (n : K))) := by
    calc
      ((d : ℤ) : K) * (-((d : ℤ) : K)) *
          ((∏ n ∈ s.erase (d : ℤ), (-(n : K))) *
            (((u + d).factorial : K) * ((v - d).factorial : K)))
          = ((d : ℤ) : K) * ((-((d : ℤ) : K)) * ∏ n ∈ s.erase (d : ℤ), (-(n : K))) *
              (((u + d).factorial : K) * ((v - d).factorial : K)) := by ring
      _ = ((d : ℤ) : K) * ((-1 : K) ^ v * (u.factorial : K) * (v.factorial : K)) *
            (((u + d).factorial : K) * ((v - d).factorial : K)) := by rw [hnum_mul]
      _ = -((-1 : K) ^ d) * ((u.factorial : K) * (v.factorial : K)) *
            ((-((d : ℤ) : K)) * ((-1 : K) ^ (v - d) * ((u + d).factorial : K) *
              ((v - d).factorial : K))) := by
            rw [hpow_rel]; ring
      _ = -((-1 : K) ^ d) * ((u.factorial : K) * (v.factorial : K)) *
            ((-((d : ℤ) : K)) *
              (((d : ℤ) : K) * ∏ n ∈ s.erase (d : ℤ), (((d : ℤ) : K) - (n : K)))) := by
            rw [hden_mul]
      _ = ((d : ℤ) : K) * (-((d : ℤ) : K)) *
            (-((-1 : K) ^ d) * ((u.factorial : K) * (v.factorial : K)) *
              ∏ n ∈ s.erase (d : ℤ), (((d : ℤ) : K) - (n : K))) := by ring
  exact mul_left_cancel₀ (mul_ne_zero hd_ne (neg_ne_zero.mpr hd_ne)) hkey

private theorem eval_zero_lagrange_basis_Icc_erase_zero_neg {K : Type*} [Field K]
    (u v d : ℕ) :
    (Lagrange.basis ((Finset.Icc (-(u : ℤ)) (v : ℤ)).erase 0) (fun n : ℤ ↦ (n : K))
        (-(d : ℤ))).eval 0 =
      (Lagrange.basis ((Finset.Icc (-(v : ℤ)) (u : ℤ)).erase 0) (fun n : ℤ ↦ (n : K))
        (d : ℤ)).eval 0 := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, zero_sub]
  refine Finset.prod_bij (fun n _ ↦ -n) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_erase, Finset.mem_Icc] at hn ⊢
    omega
  · intro n₁ _ n₂ _ h
    omega
  · intro n hn
    refine ⟨-n, ?_, neg_neg n⟩
    simp only [Finset.mem_erase, Finset.mem_Icc] at hn ⊢
    omega
  · intro n _
    push_cast
    rw [show (-(d : K) - (n : K)) = -((d : K) + (n : K)) by ring, inv_neg, mul_neg, neg_neg,
      show ((d : K) - -(n : K)) = (d : K) + (n : K) by ring]
    ring

private theorem sum_choose_mul_choose_eq {r d : ℕ} (hd : 1 ≤ d) (hdr : d ≤ r - 1) :
    ∑ k : Fin r, Nat.choose (r - 1) (r - 1 + d - k.1) * Nat.choose (r - 1) k.1 =
      Nat.choose (2 * r - 2) (r - 1 + d) := by
  rw [show 2 * r - 2 = (r - 1) + (r - 1) by omega, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  dsimp only
  have hsplit : (r - 1 + d).succ = r + d := by omega
  have hrange :
      ∑ j ∈ Finset.range (r + d),
          Nat.choose (r - 1) j * Nat.choose (r - 1) (r - 1 + d - j) =
        ∑ j ∈ Finset.range r,
          Nat.choose (r - 1) (r - 1 + d - j) * Nat.choose (r - 1) j := by
    have hsub : Finset.range r ⊆ Finset.range (r + d) := Finset.range_mono (by omega)
    calc
      ∑ j ∈ Finset.range (r + d),
          Nat.choose (r - 1) j * Nat.choose (r - 1) (r - 1 + d - j)
          = ∑ j ∈ Finset.range r,
              Nat.choose (r - 1) j * Nat.choose (r - 1) (r - 1 + d - j) := by
            refine (Finset.sum_subset hsub fun j hj hnot ↦ ?_).symm
            simp only [Finset.mem_range, not_lt] at hj hnot
            rw [Nat.choose_eq_zero_of_lt (by omega : r - 1 < j), zero_mul]
      _ = ∑ j ∈ Finset.range r,
            Nat.choose (r - 1) (r - 1 + d - j) * Nat.choose (r - 1) j := by
          refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hsplit, hrange, ← Fin.sum_univ_eq_sum_range
    (fun j ↦ Nat.choose (r - 1) (r - 1 + d - j) * Nat.choose (r - 1) j)]

private theorem sum_cwenoDerivIdealWeight_mul_basis_pos {K : Type*} [Field K] [CharZero K]
    {r d : ℕ} (hd : 1 ≤ d) (hdr : d ≤ r - 1) :
    ∑ k : Fin r,
      (if d ≤ k.1 then
        cwenoDerivIdealWeight K r k *
          (Lagrange.basis ((Finset.Icc (-((r - 1 - k.1 : ℕ) : ℤ)) (k.1 : ℤ)).erase 0)
            (fun n : ℤ ↦ (n : K)) (d : ℤ)).eval 0
      else 0) =
      (Lagrange.basis ((Finset.Icc (-((r - 1 : ℕ) : ℤ)) ((r - 1 : ℕ) : ℤ)).erase 0)
        (fun n : ℤ ↦ (n : K)) (d : ℤ)).eval 0 := by
  have hden_ne : (Nat.choose (2 * r - 2) (r - 1) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have hterm : ∀ k : Fin r,
      (if d ≤ k.1 then
        cwenoDerivIdealWeight K r k *
          (Lagrange.basis ((Finset.Icc (-((r - 1 - k.1 : ℕ) : ℤ)) (k.1 : ℤ)).erase 0)
            (fun n : ℤ ↦ (n : K)) (d : ℤ)).eval 0
      else 0) =
      (-((-1 : K) ^ d) / (Nat.choose (2 * r - 2) (r - 1) : K)) *
        ((Nat.choose (r - 1) (r - 1 + d - k.1) * Nat.choose (r - 1) k.1 : ℕ) : K) := by
    intro k
    by_cases hdk : d ≤ k.1
    · simp only [hdk, ↓reduceIte]
      rw [cwenoDerivIdealWeight_def,
        eval_zero_lagrange_basis_Icc_erase_zero (r - 1 - k.1) k.1 d hd hdk]
      have hk_le : k.1 ≤ r - 1 := Nat.le_pred_of_lt k.2
      have hk_d_le : r - 1 + d - k.1 ≤ r - 1 := by omega
      have hfac1_nat :
          Nat.choose (r - 1) k.1 * k.1.factorial * (r - 1 - k.1).factorial = (r - 1).factorial :=
        Nat.choose_mul_factorial_mul_factorial hk_le
      have hfac2_nat :
          Nat.choose (r - 1) (r - 1 + d - k.1) *
              (r - 1 + d - k.1).factorial * (r - 1 - (r - 1 + d - k.1)).factorial =
            (r - 1).factorial :=
        Nat.choose_mul_factorial_mul_factorial hk_d_le
      have hsub1 : r - 1 - k.1 + d = r - 1 + d - k.1 := by omega
      have hsub2 : r - 1 - (r - 1 + d - k.1) = k.1 - d := by omega
      have hfac1 :
          (Nat.choose (r - 1) k.1 : K) * ((r - 1 - k.1).factorial : K) * (k.1.factorial : K) =
            ((r - 1).factorial : K) := by
        exact_mod_cast (by linarith [hfac1_nat] :
          Nat.choose (r - 1) k.1 * (r - 1 - k.1).factorial * k.1.factorial = (r - 1).factorial)
      have hfac2 :
          (Nat.choose (r - 1) (r - 1 + d - k.1) : K) *
              ((r - 1 - k.1 + d).factorial : K) * ((k.1 - d).factorial : K) =
            ((r - 1).factorial : K) := by
        rw [hsub1]
        rw [hsub2] at hfac2_nat
        exact_mod_cast (by linarith [hfac2_nat] :
          Nat.choose (r - 1) (r - 1 + d - k.1) * (r - 1 + d - k.1).factorial *
              (k.1 - d).factorial =
            (r - 1).factorial)
      have hf_ne :
          (((r - 1 - k.1 + d).factorial : K) * ((k.1 - d).factorial : K)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      push_cast
      rw [div_mul_div_comm, div_mul_eq_mul_div,
        div_eq_div_iff (mul_ne_zero hden_ne hf_ne) hden_ne]
      calc
        (Nat.choose (r - 1) k.1 : K) ^ 2 *
            (-((-1 : K) ^ d) * (((r - 1 - k.1).factorial : K) * (k.1.factorial : K))) *
            (Nat.choose (2 * r - 2) (r - 1) : K)
            = -((-1 : K) ^ d) * (Nat.choose (2 * r - 2) (r - 1) : K) *
                (Nat.choose (r - 1) k.1 : K) *
                ((Nat.choose (r - 1) k.1 : K) * ((r - 1 - k.1).factorial : K) *
                  (k.1.factorial : K)) := by ring
        _ = -((-1 : K) ^ d) * (Nat.choose (2 * r - 2) (r - 1) : K) *
              (Nat.choose (r - 1) k.1 : K) * ((r - 1).factorial : K) := by rw [hfac1]
        _ = -((-1 : K) ^ d) * (Nat.choose (2 * r - 2) (r - 1) : K) *
              (Nat.choose (r - 1) k.1 : K) *
              ((Nat.choose (r - 1) (r - 1 + d - k.1) : K) *
                ((r - 1 - k.1 + d).factorial : K) * ((k.1 - d).factorial : K)) := by rw [hfac2]
        _ = -((-1 : K) ^ d) * (Nat.choose (r - 1) (r - 1 + d - k.1) : K) *
              (Nat.choose (r - 1) k.1 : K) *
              ((Nat.choose (2 * r - 2) (r - 1) : K) *
                (((r - 1 - k.1 + d).factorial : K) * ((k.1 - d).factorial : K))) := by ring
        _ = -((-1 : K) ^ d) *
              ((Nat.choose (r - 1) (r - 1 + d - k.1) : K) * (Nat.choose (r - 1) k.1 : K)) *
              ((Nat.choose (2 * r - 2) (r - 1) : K) *
                (((r - 1 - k.1 + d).factorial : K) * ((k.1 - d).factorial : K))) := by ring
    · simp only [hdk, ↓reduceIte]
      have hnot : r - 1 < r - 1 + d - k.1 := by omega
      rw [Nat.choose_eq_zero_of_lt hnot, zero_mul, Nat.cast_zero, mul_zero]
  simp_rw [hterm, ← Finset.mul_sum, ← Nat.cast_sum, sum_choose_mul_choose_eq hd hdr]
  rw [eval_zero_lagrange_basis_Icc_erase_zero (r - 1) (r - 1) d hd hdr]
  have hfac_cent1_nat :
      Nat.choose (2 * r - 2) (r - 1) * (r - 1).factorial * (r - 1).factorial =
        (2 * r - 2).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : r - 1 ≤ 2 * r - 2)
    rwa [show 2 * r - 2 - (r - 1) = r - 1 by omega] at h
  have hfac_cent2_nat :
      Nat.choose (2 * r - 2) (r - 1 + d) * (r - 1 + d).factorial * (r - 1 - d).factorial =
        (2 * r - 2).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : r - 1 + d ≤ 2 * r - 2)
    rwa [show 2 * r - 2 - (r - 1 + d) = r - 1 - d by omega] at h
  have hf_cent_ne : (((r - 1 + d).factorial : K) * ((r - 1 - d).factorial : K)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [div_mul_eq_mul_div, div_eq_div_iff hden_ne hf_cent_ne]
  have hfac_eq :
      (Nat.choose (2 * r - 2) (r - 1) : K) *
          (((r - 1).factorial : K) * ((r - 1).factorial : K)) =
        (Nat.choose (2 * r - 2) (r - 1 + d) : K) *
          (((r - 1 + d).factorial : K) * ((r - 1 - d).factorial : K)) := by
    exact_mod_cast (by linarith [hfac_cent1_nat, hfac_cent2_nat] :
      Nat.choose (2 * r - 2) (r - 1) * ((r - 1).factorial * (r - 1).factorial) =
        Nat.choose (2 * r - 2) (r - 1 + d) * ((r - 1 + d).factorial * (r - 1 - d).factorial))
  calc
    -((-1 : K) ^ d) * (Nat.choose (2 * r - 2) (r - 1 + d) : K) *
        (((r - 1 + d).factorial : K) * ((r - 1 - d).factorial : K))
        = -((-1 : K) ^ d) *
            ((Nat.choose (2 * r - 2) (r - 1 + d) : K) *
              (((r - 1 + d).factorial : K) * ((r - 1 - d).factorial : K))) := by ring
    _ = -((-1 : K) ^ d) *
          ((Nat.choose (2 * r - 2) (r - 1) : K) *
            (((r - 1).factorial : K) * ((r - 1).factorial : K))) := by rw [hfac_eq]
    _ = -((-1 : K) ^ d) * (((r - 1).factorial : K) * ((r - 1).factorial : K)) *
          (Nat.choose (2 * r - 2) (r - 1) : K) := by ring

private theorem sum_cwenoDerivIdealWeight_mul_basis {K : Type*} [Field K] [CharZero K]
    {r : ℕ} {m : ℤ}
    (hm : m ∈ (Finset.Icc (-((r - 1 : ℕ) : ℤ)) ((r - 1 : ℕ) : ℤ)).erase 0) :
    ∑ k : Fin r,
      (if m ∈ Finset.Icc (-((r - 1 - k.1 : ℕ) : ℤ)) (k.1 : ℤ) then
        cwenoDerivIdealWeight K r k *
          (Lagrange.basis ((Finset.Icc (-((r - 1 - k.1 : ℕ) : ℤ)) (k.1 : ℤ)).erase 0)
            (fun n : ℤ ↦ (n : K)) m).eval 0
      else 0) =
      (Lagrange.basis ((Finset.Icc (-((r - 1 : ℕ) : ℤ)) ((r - 1 : ℕ) : ℤ)).erase 0)
        (fun n : ℤ ↦ (n : K)) m).eval 0 := by
  simp only [Finset.mem_erase, Finset.mem_Icc] at hm
  rcases hm with ⟨hm0, hm_lo, hm_hi⟩
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · obtain ⟨d, hd_eq⟩ : ∃ d : ℕ, m = -(d : ℤ) := ⟨(-m).toNat, by omega⟩
    have hd : 1 ≤ d := by omega
    have hdr : d ≤ r - 1 := by omega
    subst hd_eq
    have hlhs :
        ∑ k : Fin r,
          (if -(d : ℤ) ∈ Finset.Icc (-((r - 1 - k.1 : ℕ) : ℤ)) (k.1 : ℤ) then
            cwenoDerivIdealWeight K r k *
              (Lagrange.basis ((Finset.Icc (-((r - 1 - k.1 : ℕ) : ℤ)) (k.1 : ℤ)).erase 0)
                (fun n : ℤ ↦ (n : K)) (-(d : ℤ))).eval 0
          else 0) =
          ∑ k : Fin r,
            (if d ≤ k.1 then
              cwenoDerivIdealWeight K r k *
                (Lagrange.basis ((Finset.Icc (-((r - 1 - k.1 : ℕ) : ℤ)) (k.1 : ℤ)).erase 0)
                  (fun n : ℤ ↦ (n : K)) (d : ℤ)).eval 0
            else 0) := by
      rw [← Equiv.sum_comp (Fin.revPerm)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Fin.revPerm_apply, Fin.val_rev, cwenoDerivIdealWeight_rev,
        eval_zero_lagrange_basis_Icc_erase_zero_neg]
      have hk_le : k.1 ≤ r - 1 := Nat.le_pred_of_lt k.2
      have hrev_sub : r - (k.1 + 1) = r - 1 - k.1 := by omega
      have hrev_sub2 : r - 1 - (r - (k.1 + 1)) = k.1 := by omega
      rw [hrev_sub2]
      simp only [Finset.mem_Icc, hrev_sub]
      by_cases hdk : d ≤ k.1
      · have hmem : -(d : ℤ) ≤ (r - 1 - k.1 : ℕ) ∧ -((k.1 : ℕ) : ℤ) ≤ -(d : ℤ) := by omega
        simp [hdk, hmem]
      · simp [hdk]
    rw [hlhs, sum_cwenoDerivIdealWeight_mul_basis_pos hd hdr,
      eval_zero_lagrange_basis_Icc_erase_zero_neg]
  · exact absurd rfl hm0
  · obtain ⟨d, hd_eq⟩ : ∃ d : ℕ, m = (d : ℤ) := ⟨m.toNat, by omega⟩
    have hd : 1 ≤ d := by omega
    have hdr : d ≤ r - 1 := by omega
    subst hd_eq
    have hlhs :
        ∑ k : Fin r,
          (if (d : ℤ) ∈ Finset.Icc (-((r - 1 - k.1 : ℕ) : ℤ)) (k.1 : ℤ) then
            cwenoDerivIdealWeight K r k *
              (Lagrange.basis ((Finset.Icc (-((r - 1 - k.1 : ℕ) : ℤ)) (k.1 : ℤ)).erase 0)
                (fun n : ℤ ↦ (n : K)) (d : ℤ)).eval 0
          else 0) =
          ∑ k : Fin r,
            (if d ≤ k.1 then
              cwenoDerivIdealWeight K r k *
                (Lagrange.basis ((Finset.Icc (-((r - 1 - k.1 : ℕ) : ℤ)) (k.1 : ℤ)).erase 0)
                  (fun n : ℤ ↦ (n : K)) (d : ℤ)).eval 0
            else 0) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Finset.mem_Icc]
      by_cases hdk : d ≤ k.1
      · have hmem : -((r - 1 - k.1 : ℕ) : ℤ) ≤ (d : ℤ) ∧ (d : ℤ) ≤ (k.1 : ℤ) := by omega
        simp [hdk, hmem]
      · simp [hdk]
    rw [hlhs]
    exact sum_cwenoDerivIdealWeight_mul_basis_pos hd hdr

/-- **Ideal CWENO derivative substencil combination**: for `2 ≤ r` over any characteristic-zero
field `K`, nonzero spacing `h ≠ 0`, center `x₀`, and grid profile `f : ℤ → K`, the ideal weighted
combination of the first derivatives at `x₀` of the `r` substencil Lagrange interpolants equals
the first derivative at `x₀` of the `(2r - 1)`-node central Lagrange interpolant. -/
theorem cwenoDeriv_substencil_combination {K : Type*} [Field K] [CharZero K]
    {r : ℕ} (hr : 2 ≤ r) (x₀ : K) {h : K} (hh : h ≠ 0) (f : ℤ → K) :
    ∑ k : Fin r, cwenoDerivIdealWeight K r k *
      (Polynomial.derivative
        (lagrangeInterpLinearMap (cwenoSubstencilNodes K r x₀ h k)
          (fun j ↦ f (j.1 + k.1 - (r - 1 : ℤ)))).1).eval x₀ =
      (Polynomial.derivative
        (lagrangeInterpLinearMap (cwenoCentralNodes K r x₀ h)
          (fun j ↦ f (j.1 - (r - 1 : ℤ)))).1).eval x₀ := by
  have huCent : Function.Injective (cwenoCentralNodes K r 0 1) :=
    cwenoCentralNodes_injective r 0 one_ne_zero
  have huSub : ∀ k : Fin r, Function.Injective (cwenoSubstencilNodes K r 0 1 k) :=
    fun k ↦ cwenoSubstencilNodes_injective r 0 one_ne_zero k
  have hSub_aff : ∀ k : Fin r,
      cwenoSubstencilNodes K r x₀ h k = fun j ↦ x₀ + cwenoSubstencilNodes K r 0 1 k j * h := by
    intro k
    ext j
    simp [cwenoSubstencilNodes_apply]
  have hCent_aff :
      cwenoCentralNodes K r x₀ h = fun j ↦ x₀ + cwenoCentralNodes K r 0 1 j * h := by
    ext j
    simp [cwenoCentralNodes_apply]
  simp_rw [hSub_aff, derivative_lagrangeInterpLinearMap_affine (huSub _) x₀ hh,
    ← mul_assoc, mul_comm (cwenoDerivIdealWeight K r _) h⁻¹, mul_assoc, ← Finset.mul_sum]
  rw [hCent_aff, derivative_lagrangeInterpLinearMap_affine huCent x₀ hh]
  congr 1
  set P : K[X] :=
    (lagrangeInterpLinearMap (cwenoCentralNodes K r 0 1) (fun j ↦ f (j.1 - (r - 1 : ℤ)))).1
  have hP_deg : P.degree < ((2 * r - 1 : ℕ) : WithBot ℕ) := by
    simpa [P] using Polynomial.mem_degreeLT.mp
      (lagrangeInterpLinearMap (cwenoCentralNodes K r 0 1) (fun j ↦ f (j.1 - (r - 1 : ℤ)))).2
  have hX_dvd : Polynomial.X ∣ (P - Polynomial.C (P.eval 0)) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      Polynomial.coeff_zero_eq_eval_zero, sub_self]
  obtain ⟨Q, hQ⟩ := hX_dvd
  have hP_eq : P = Polynomial.C (P.eval 0) + Polynomial.X * Q := by
    linear_combination hQ
  have hQ_deg : Q.degree < ((2 * r - 2 : ℕ) : WithBot ℕ) := by
    by_cases hQ0 : Q = 0
    · simp only [hQ0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · have hsub_deg : (P - Polynomial.C (P.eval 0)).degree < ((2 * r - 1 : ℕ) : WithBot ℕ) := by
        refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hP_deg ?_)
        refine lt_of_le_of_lt Polynomial.degree_C_le ?_
        exact_mod_cast (by omega : 0 < 2 * r - 1)
      rw [hQ, Polynomial.degree_mul, Polynomial.degree_X] at hsub_deg
      rcases WithBot.ne_bot_iff_exists.mp (Polynomial.degree_ne_bot.mpr hQ0) with ⟨d, hd⟩
      rw [← hd, ← WithBot.coe_one, ← WithBot.coe_add, Nat.cast_withBot, WithBot.coe_lt_coe]
        at hsub_deg
      rw [← hd, Nat.cast_withBot, WithBot.coe_lt_coe]
      omega
  have hP_deriv : (Polynomial.derivative P).eval 0 = Q.eval 0 := by
    rw [hP_eq, Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
      Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
    simp
  rw [hP_deriv]
  set S_cent : Finset ℤ := Finset.Icc (-((r - 1 : ℕ) : ℤ)) ((r - 1 : ℕ) : ℤ)
  have hS_cent_card : (S_cent.erase 0).card = 2 * r - 2 := by
    have h0_mem : (0 : ℤ) ∈ S_cent := by simp only [S_cent, Finset.mem_Icc]; omega
    rw [Finset.card_erase_of_mem h0_mem, Int.card_Icc]
    omega
  have hQ_interp :
      Q = Lagrange.interpolate (S_cent.erase 0) (fun n : ℤ ↦ (n : K)) (fun n ↦ Q.eval (n : K)) :=
    Lagrange.eq_interpolate (Int.cast_injective (α := K)).injOn
      (by rwa [hS_cent_card])
  have hQ_eval0 :
      Q.eval 0 =
        ∑ m ∈ S_cent.erase 0, Q.eval (m : K) *
          (Lagrange.basis (S_cent.erase 0) (fun n : ℤ ↦ (n : K)) m).eval 0 := by
    conv_lhs => rw [hQ_interp, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
  have hsub_eval : ∀ k : Fin r,
      (Polynomial.derivative
        (lagrangeInterpLinearMap (cwenoSubstencilNodes K r 0 1 k)
          (fun j ↦ f (j.1 + k.1 - (r - 1 : ℤ)))).1).eval 0 =
        ∑ m ∈ S_cent.erase 0,
          (if m ∈ Finset.Icc (-((r - 1 - k.1 : ℕ) : ℤ)) (k.1 : ℤ) then
            Q.eval (m : K) *
              (Lagrange.basis ((Finset.Icc (-((r - 1 - k.1 : ℕ) : ℤ)) (k.1 : ℤ)).erase 0)
                (fun n : ℤ ↦ (n : K)) m).eval 0
          else 0) := by
    intro k
    set S_k : Finset ℤ := Finset.Icc (-((r - 1 - k.1 : ℕ) : ℤ)) (k.1 : ℤ)
    set Q_k : K[X] :=
      Lagrange.interpolate (S_k.erase 0) (fun n : ℤ ↦ (n : K)) (fun n ↦ Q.eval (n : K))
    have hS_k_card : (S_k.erase 0).card = r - 1 := by
      have h0_mem : (0 : ℤ) ∈ S_k := by simp only [S_k, Finset.mem_Icc]; omega
      rw [Finset.card_erase_of_mem h0_mem, Int.card_Icc]
      omega
    have hQk_deg : Q_k.degree < ((r - 1 : ℕ) : WithBot ℕ) := by
      simpa [Q_k, hS_k_card] using
        Lagrange.degree_interpolate_lt (fun n ↦ Q.eval (n : K))
          (Int.cast_injective (α := K)).injOn (s := S_k.erase 0)
    have hPk_deg : (Polynomial.C (P.eval 0) + Polynomial.X * Q_k).degree < (r : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt Polynomial.degree_C_le ?_
        exact_mod_cast (by omega : 0 < r)
      · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
        rw [Polynomial.degree_X]
        rcases eq_or_ne Q_k 0 with h0 | hne
        · simp [h0]
        · rcases WithBot.ne_bot_iff_exists.mp (Polynomial.degree_ne_bot.mpr hne) with ⟨d, hd⟩
          rw [← hd] at hQk_deg
          have hd_lt : d < r - 1 := WithBot.coe_lt_coe.mp hQk_deg
          rw [← hd, ← WithBot.coe_one, ← WithBot.coe_add, Nat.cast_withBot, WithBot.coe_lt_coe]
          omega
    have hPk_interp :
        (lagrangeInterpLinearMap (cwenoSubstencilNodes K r 0 1 k)
          (fun j ↦ f (j.1 + k.1 - (r - 1 : ℤ)))).1 =
          Polynomial.C (P.eval 0) + Polynomial.X * Q_k := by
      rw [lagrangeInterpLinearMap_apply]
      refine (Lagrange.eq_interpolate_of_eval_eq (s := Finset.univ)
        (fun j ↦ f (j.1 + k.1 - (r - 1 : ℤ))) (huSub k).injOn
        (by simpa [Finset.card_univ, Fintype.card_fin] using hPk_deg) ?_).symm
      intro j _
      have hj_cent : j.1 + k.1 < 2 * r - 1 := by omega
      let jC : Fin (2 * r - 1) := ⟨j.1 + k.1, hj_cent⟩
      have hnode_eq :
          cwenoSubstencilNodes K r 0 1 k j = cwenoCentralNodes K r 0 1 jC := by
        simp only [cwenoSubstencilNodes_apply, cwenoCentralNodes_apply, jC]
        push_cast
        ring
      have hP_at_j : P.eval (cwenoSubstencilNodes K r 0 1 k j) = f (j.1 + k.1 - (r - 1 : ℤ)) := by
        rw [hnode_eq]
        simpa [P, jC, add_comm] using
          lagrangeInterpLinearMap_eval_node huCent (fun i ↦ f (i.1 - (r - 1 : ℤ))) jC
      let n : ℤ := (j.1 : ℤ) + (k.1 : ℤ) - ((r - 1 : ℕ) : ℤ)
      have hn_cast : (n : K) = cwenoSubstencilNodes K r 0 1 k j := by
        simp only [cwenoSubstencilNodes_apply, n]
        push_cast
        have hrr : ((r - 1 : ℕ) : K) = (r : K) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
        rw [hrr]
        ring
      have hn_mem : n ∈ S_k := by
        simp only [S_k, Finset.mem_Icc, n]
        omega
      rw [← hP_at_j, ← hn_cast]
      by_cases hn0 : n = 0
      · simp [hn0]
      · have hn_mem' : n ∈ S_k.erase 0 := Finset.mem_erase.mpr ⟨hn0, hn_mem⟩
        have hQk_at_n : Q_k.eval (n : K) = Q.eval (n : K) :=
          Lagrange.eval_interpolate_at_node (s := S_k.erase 0) (v := fun t : ℤ ↦ (t : K))
            (fun t : ℤ ↦ Q.eval (t : K)) (Int.cast_injective (α := K)).injOn hn_mem'
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
          hQk_at_n]
        rw [hP_eq]
        simp
    rw [hPk_interp, Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
      Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, zero_mul, add_zero]
    rw [show Q_k = Lagrange.interpolate (S_k.erase 0) (fun n : ℤ ↦ (n : K)) (fun n ↦ Q.eval (n : K))
      from rfl, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    have hsub_S : S_k.erase 0 ⊆ S_cent.erase 0 := by
      intro x hx
      simp only [Finset.mem_erase, Finset.mem_Icc, S_k, S_cent] at hx ⊢
      omega
    rw [← Finset.sum_subset hsub_S]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_mem : m ∈ S_k := (Finset.mem_erase.mp hm).2
      simp [hm_mem]
    · intro m hm hm_not
      have hm_not_k : m ∉ S_k :=
        fun hmem ↦ hm_not (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hm).1, hmem⟩)
      simp [hm_not_k]
  simp_rw [hsub_eval, Finset.mul_sum]
  rw [Finset.sum_comm, hQ_eval0]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hfactor : ∀ k : Fin r,
      cwenoDerivIdealWeight K r k *
        (if m ∈ Finset.Icc (-((r - 1 - k.1 : ℕ) : ℤ)) (k.1 : ℤ) then
          Q.eval (m : K) *
            (Lagrange.basis ((Finset.Icc (-((r - 1 - k.1 : ℕ) : ℤ)) (k.1 : ℤ)).erase 0)
              (fun n : ℤ ↦ (n : K)) m).eval 0
        else 0) =
      Q.eval (m : K) *
        (if m ∈ Finset.Icc (-((r - 1 - k.1 : ℕ) : ℤ)) (k.1 : ℤ) then
          cwenoDerivIdealWeight K r k *
            (Lagrange.basis ((Finset.Icc (-((r - 1 - k.1 : ℕ) : ℤ)) (k.1 : ℤ)).erase 0)
              (fun n : ℤ ↦ (n : K)) m).eval 0
        else 0) := by
    intro k
    split_ifs <;> ring
  simp_rw [hfactor, ← Finset.mul_sum]
  rw [sum_cwenoDerivIdealWeight_mul_basis hm]

end IdealReconstruction

/-! ### Constructive Cell-Average Polynomials and Primitive Bridge -/

section CellAveragePrimitive

/-- Interface nodes $x_0 + (j + k - r + \frac{1}{2}) h$ (`j : Fin (r + 1)`) bounding the `r`
cells of substencil `k`. -/
noncomputable def cwenoInterfaceNodes (r : ℕ) (x₀ h : ℝ) (k : Fin r) : Fin (r + 1) → ℝ :=
  fun j ↦ x₀ + (((j.1 : ℤ) + (k.1 : ℤ) - (r : ℤ) : ℝ) + 1 / 2) * h

/-- Cumulative cell-average partial sums `0, h * f 0, ..., h * ∑ i, f i` at the `r + 1`
interface nodes. -/
def cwenoCumSum (r : ℕ) (h : ℝ) (f : Fin r → ℝ) : Fin (r + 1) → ℝ :=
  fun j ↦ h * ∑ i : Fin r, if i.1 < j.1 then f i else 0

/-- Constructive cell-average polynomial of degree `< r` on substencil `k` for cell averages
`f : Fin r → ℝ`, defined as the formal derivative of the `(r + 1)`-node Lagrange interpolant of
the cumulative sums `cwenoCumSum r h f` at the interface nodes `cwenoInterfaceNodes r x₀ h k`. -/
noncomputable def cwenoCellAvgPoly (r : ℕ) (x₀ h : ℝ) (k : Fin r) (f : Fin r → ℝ) :
    Polynomial ℝ :=
  Polynomial.derivative
    (lagrangeInterpLinearMap (cwenoInterfaceNodes r x₀ h k) (cwenoCumSum r h f)).1

/-- Definitional characterization of `cwenoInterfaceNodes`. -/
theorem cwenoInterfaceNodes_def (r : ℕ) (x₀ h : ℝ) (k : Fin r) :
    cwenoInterfaceNodes r x₀ h k =
      fun j ↦ x₀ + (((j.1 : ℤ) + (k.1 : ℤ) - (r : ℤ) : ℝ) + 1 / 2) * h :=
  rfl

/-- Definitional characterization of `cwenoCumSum`. -/
theorem cwenoCumSum_def (r : ℕ) (h : ℝ) (f : Fin r → ℝ) :
    cwenoCumSum r h f = fun j ↦ h * ∑ i : Fin r, if i.1 < j.1 then f i else 0 :=
  rfl

/-- Definitional characterization of `cwenoCellAvgPoly`. -/
theorem cwenoCellAvgPoly_def (r : ℕ) (x₀ h : ℝ) (k : Fin r) (f : Fin r → ℝ) :
    cwenoCellAvgPoly r x₀ h k f =
      Polynomial.derivative
        (lagrangeInterpLinearMap (cwenoInterfaceNodes r x₀ h k) (cwenoCumSum r h f)).1 :=
  rfl

@[simp, grind =]
theorem cwenoInterfaceNodes_apply (r : ℕ) (x₀ h : ℝ) (k : Fin r) (j : Fin (r + 1)) :
    cwenoInterfaceNodes r x₀ h k j =
      x₀ + (((j.1 : ℤ) + (k.1 : ℤ) - (r : ℤ) : ℝ) + 1 / 2) * h :=
  rfl

@[simp, grind =]
theorem cwenoCumSum_apply (r : ℕ) (h : ℝ) (f : Fin r → ℝ) (j : Fin (r + 1)) :
    cwenoCumSum r h f j = h * ∑ i : Fin r, if i.1 < j.1 then f i else 0 :=
  rfl

@[grind =]
theorem cwenoCumSum_zero (r : ℕ) (h : ℝ) (f : Fin r → ℝ) : cwenoCumSum r h f 0 = 0 := by
  simp [cwenoCumSum_apply]

/-- Successive difference of `cwenoCumSum` across cell `j` equals `h * f j`. -/
theorem cwenoCumSum_succ_sub_castSucc (r : ℕ) (h : ℝ) (f : Fin r → ℝ) (j : Fin r) :
    cwenoCumSum r h f j.succ - cwenoCumSum r h f j.castSucc = h * f j := by
  simp only [cwenoCumSum_apply, Fin.val_succ, Fin.val_castSucc, ← mul_sub, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin r,
      (if i.1 < j.1 + 1 then f i else 0) - (if i.1 < j.1 then f i else 0) =
        if i = j then f i else 0 := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : i.1 ≠ j.1 := fun heq ↦ hij (Fin.ext heq)
      have hiff : i.1 < j.1 + 1 ↔ i.1 < j.1 := by omega
      simp [hij, hiff]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
  simp

private theorem cwenoInterfaceNodes_injective {r : ℕ} (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) (k : Fin r) :
    Function.Injective (cwenoInterfaceNodes r x₀ h k) := by
  intro j₁ j₂ hj
  simp only [cwenoInterfaceNodes_apply] at hj
  have h1 := mul_right_cancel₀ hh (add_left_cancel hj)
  have h2 : (j₁.1 : ℝ) = (j₂.1 : ℝ) := by
    push_cast at h1
    linarith
  exact Fin.ext (Nat.cast_injective h2)

private theorem cwenoInterfaceNodes_castSucc (r : ℕ) (x₀ h : ℝ) (k j : Fin r) :
    cwenoInterfaceNodes r x₀ h k j.castSucc = cwenoSubstencilNodes ℝ r x₀ h k j - h / 2 := by
  simp only [cwenoInterfaceNodes_apply, cwenoSubstencilNodes_apply, Fin.val_castSucc]
  push_cast
  ring

private theorem cwenoInterfaceNodes_succ (r : ℕ) (x₀ h : ℝ) (k j : Fin r) :
    cwenoInterfaceNodes r x₀ h k j.succ = cwenoSubstencilNodes ℝ r x₀ h k j + h / 2 := by
  simp only [cwenoInterfaceNodes_apply, cwenoSubstencilNodes_apply, Fin.val_succ]
  push_cast
  ring

/-- The constructive cell-average polynomial `cwenoCellAvgPoly r x₀ h k f` has degree strictly
less than `r`. -/
theorem cwenoCellAvgPoly_degree_lt (r : ℕ) (x₀ h : ℝ) (k : Fin r) (f : Fin r → ℝ) :
    (cwenoCellAvgPoly r x₀ h k f).degree < r := by
  rw [cwenoCellAvgPoly_def]
  set P := (lagrangeInterpLinearMap (cwenoInterfaceNodes r x₀ h k) (cwenoCumSum r h f)).1
  have hP_deg : P.degree < (r + 1 : ℕ) := by
    simpa [P] using Polynomial.mem_degreeLT.mp
      (lagrangeInterpLinearMap (cwenoInterfaceNodes r x₀ h k) (cwenoCumSum r h f)).2
  by_cases hP0 : P = 0
  · simp only [hP0, Polynomial.derivative_zero, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe r
  · have hP_le : P.degree ≤ r := by
      rw [Polynomial.degree_eq_natDegree hP0] at hP_deg ⊢
      exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hP_deg))
    exact lt_of_lt_of_le (Polynomial.degree_derivative_lt hP0) hP_le

/-- Exact cell-average recovery: for `h ≠ 0`, the average of `cwenoCellAvgPoly r x₀ h k f` over
cell `[x_j - h/2, x_j + h/2]` on substencil `k` equals `f j`. -/
theorem cwenoCellAvgPoly_integral_eq (r : ℕ) (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (k : Fin r) (f : Fin r → ℝ) (j : Fin r) :
    h⁻¹ * ∫ x in (cwenoSubstencilNodes ℝ r x₀ h k j - h / 2)..
        (cwenoSubstencilNodes ℝ r x₀ h k j + h / 2),
      (cwenoCellAvgPoly r x₀ h k f).eval x = f j := by
  set P := (lagrangeInterpLinearMap (cwenoInterfaceNodes r x₀ h k) (cwenoCumSum r h f)).1
  have hderiv : ∀ x ∈ Set.uIcc (cwenoSubstencilNodes ℝ r x₀ h k j - h / 2)
      (cwenoSubstencilNodes ℝ r x₀ h k j + h / 2),
      HasDerivAt (fun t ↦ P.eval t) ((cwenoCellAvgPoly r x₀ h k f).eval x) x :=
    fun x _ ↦ P.hasDerivAt x
  have hint : IntervalIntegrable (fun x ↦ (cwenoCellAvgPoly r x₀ h k f).eval x)
      MeasureTheory.volume (cwenoSubstencilNodes ℝ r x₀ h k j - h / 2)
      (cwenoSubstencilNodes ℝ r x₀ h k j + h / 2) :=
    (cwenoCellAvgPoly r x₀ h k f).continuous.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    ← cwenoInterfaceNodes_succ, ← cwenoInterfaceNodes_castSucc]
  have hinj := cwenoInterfaceNodes_injective x₀ hh k
  rw [show P = (lagrangeInterpLinearMap (cwenoInterfaceNodes r x₀ h k) (cwenoCumSum r h f)).1
      from rfl,
    lagrangeInterpLinearMap_eval_node hinj _ j.succ,
    lagrangeInterpLinearMap_eval_node hinj _ j.castSucc,
    cwenoCumSum_succ_sub_castSucc, inv_mul_cancel_left₀ hh]

/-- **Primitive-to-interpolant bridge**: if `P` is any antiderivative of
`p := cwenoCellAvgPoly r x₀ h k f` (`Polynomial.derivative P = p`) with `h ≠ 0`, then the shifted
difference polynomial `Q := h⁻¹ • (P.comp (X + C (h / 2)) - P.comp (X - C (h / 2)))` has
degree `< r`, equals the nodal Lagrange interpolant
`(lagrangeInterpLinearMap (cwenoSubstencilNodes ℝ r x₀ h k) f).1`, and its derivative at every
substencil node `x_j` equals `(p.eval (x_j + h / 2) - p.eval (x_j - h / 2)) / h`. -/
theorem cwenoPrimitive_diff_eq_interpolant {r : ℕ} (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (k : Fin r) (f : Fin r → ℝ) {P : Polynomial ℝ}
    (hP : Polynomial.derivative P = cwenoCellAvgPoly r x₀ h k f) :
    let Q : Polynomial ℝ :=
      h⁻¹ • (P.comp (Polynomial.X + Polynomial.C (h / 2)) -
        P.comp (Polynomial.X - Polynomial.C (h / 2)))
    Q.degree < r ∧
      Q = (lagrangeInterpLinearMap (cwenoSubstencilNodes ℝ r x₀ h k) f).1 ∧
      ∀ j : Fin r,
        (Polynomial.derivative Q).eval (cwenoSubstencilNodes ℝ r x₀ h k j) =
          ((cwenoCellAvgPoly r x₀ h k f).eval (cwenoSubstencilNodes ℝ r x₀ h k j + h / 2) -
            (cwenoCellAvgPoly r x₀ h k f).eval (cwenoSubstencilNodes ℝ r x₀ h k j - h / 2)) /
            h := by
  dsimp only
  set p : Polynomial ℝ := cwenoCellAvgPoly r x₀ h k f
  set D : Polynomial ℝ :=
    P.comp (Polynomial.X + Polynomial.C (h / 2)) - P.comp (Polynomial.X - Polynomial.C (h / 2))
  set Q : Polynomial ℝ := h⁻¹ • D
  have hp_deg : p.degree < r := cwenoCellAvgPoly_degree_lt r x₀ h k f
  have hQ_deg : Q.degree < r := by
    refine lt_of_le_of_lt (Polynomial.degree_smul_le _ _) ?_
    by_cases hP0 : P = 0
    · simp only [D, hP0, Polynomial.zero_comp, sub_self, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe r
    · by_cases hPdeg0 : P.natDegree = 0
      · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hPdeg0
        simp only [D, Polynomial.C_comp, sub_self, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe r
      · have hP_nat : P.natDegree ≤ r := by
          have hp_coeff : p.coeff (P.natDegree - 1) ≠ 0 := by
            rw [← hP, Polynomial.coeff_derivative,
              show ((P.natDegree - 1 : ℕ) : ℝ) + 1 = (P.natDegree : ℝ) by
                exact_mod_cast (by omega : P.natDegree - 1 + 1 = P.natDegree)]
            refine mul_ne_zero ?_ (Nat.cast_ne_zero.mpr hPdeg0)
            rw [show P.natDegree - 1 + 1 = P.natDegree by omega]
            exact P.leadingCoeff_ne_zero.mpr hP0
          have hp0 : p ≠ 0 := fun hzero ↦ hp_coeff (by simp [hzero])
          have hp_nat : p.natDegree < r := by
            rw [Polynomial.degree_eq_natDegree hp0] at hp_deg
            exact WithBot.coe_lt_coe.mp hp_deg
          have hle : P.natDegree - 1 ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero hp_coeff
          omega
        set P1 := P.comp (Polynomial.X + Polynomial.C (h / 2))
        set P2 := P.comp (Polynomial.X - Polynomial.C (h / 2))
        have hX1_deg : (Polynomial.X + Polynomial.C (h / 2)).natDegree = 1 :=
          Polynomial.natDegree_X_add_C _
        have hX2_deg : (Polynomial.X - Polynomial.C (h / 2)).natDegree = 1 :=
          Polynomial.natDegree_X_sub_C _
        have hX1_lc : (Polynomial.X + Polynomial.C (h / 2)).leadingCoeff = 1 := by
          simp
        have hX2_lc : (Polynomial.X - Polynomial.C (h / 2)).leadingCoeff = 1 := by
          simp
        have hP1_nat : P1.natDegree = P.natDegree := by
          simp [P1, Polynomial.natDegree_comp, hX1_deg]
        have hP2_nat : P2.natDegree = P.natDegree := by
          simp [P2, Polynomial.natDegree_comp, hX2_deg]
        have hP1_ne : P1 ≠ 0 := by
          intro hzero
          have : P1.natDegree = 0 := by simp [hzero]
          omega
        have hP1_deg : P1.degree = P2.degree := by
          have hP2_ne : P2 ≠ 0 := by
            intro hzero
            have : P2.natDegree = 0 := by simp [hzero]
            omega
          rw [Polynomial.degree_eq_natDegree hP1_ne, Polynomial.degree_eq_natDegree hP2_ne,
            hP1_nat, hP2_nat]
        have hP1_lc : P1.leadingCoeff = P2.leadingCoeff := by
          rw [show P1 = P.comp (Polynomial.X + Polynomial.C (h / 2)) from rfl,
            Polynomial.leadingCoeff_comp (by rw [hX1_deg]; omega),
            show P2 = P.comp (Polynomial.X - Polynomial.C (h / 2)) from rfl,
            Polynomial.leadingCoeff_comp (by rw [hX2_deg]; omega), hX1_lc, hX2_lc]
        have hD_lt : D.degree < P1.degree := Polynomial.degree_sub_lt_left hP1_deg hP1_ne hP1_lc
        have hP1_le : P1.degree ≤ r := by
          rw [Polynomial.degree_eq_natDegree hP1_ne, hP1_nat]
          exact WithBot.coe_le_coe.mpr hP_nat
        exact lt_of_lt_of_le hD_lt hP1_le
  have hQ_eq : Q = (lagrangeInterpLinearMap (cwenoSubstencilNodes ℝ r x₀ h k) f).1 := by
    rw [lagrangeInterpLinearMap_apply]
    refine Lagrange.eq_interpolate_of_eval_eq f (cwenoSubstencilNodes_injective r x₀ hh k).injOn
      (by simpa using hQ_deg) ?_
    intro j _
    set xj := cwenoSubstencilNodes ℝ r x₀ h k j
    have hderiv : ∀ x ∈ Set.uIcc (xj - h / 2) (xj + h / 2),
        HasDerivAt (fun t ↦ P.eval t) (p.eval x) x := by
      intro x _
      simpa [hP] using P.hasDerivAt x
    have hint : IntervalIntegrable (fun x ↦ p.eval x) MeasureTheory.volume
        (xj - h / 2) (xj + h / 2) := p.continuous.intervalIntegrable _ _
    have hftc : P.eval (xj + h / 2) - P.eval (xj - h / 2) =
        ∫ x in (xj - h / 2)..(xj + h / 2), p.eval x :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
    have heval_Q : Q.eval xj = h⁻¹ * (P.eval (xj + h / 2) - P.eval (xj - h / 2)) := by
      simp [Q, D, Polynomial.eval_smul, smul_eq_mul]
    rw [heval_Q, hftc]
    exact cwenoCellAvgPoly_integral_eq r x₀ hh k f j
  refine ⟨hQ_deg, hQ_eq, ?_⟩
  intro j
  have hderiv_Q :
      Polynomial.derivative Q =
        h⁻¹ • (p.comp (Polynomial.X + Polynomial.C (h / 2)) -
          p.comp (Polynomial.X - Polynomial.C (h / 2))) := by
    simp only [Q, D, Polynomial.derivative_smul, Polynomial.derivative_sub,
      Polynomial.derivative_comp, Polynomial.derivative_X_add_C, hP]
    simp
  rw [hderiv_Q, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_sub,
    Polynomial.eval_comp, Polynomial.eval_comp]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  ring

end CellAveragePrimitive

/-! ### 1D Smoothness Indicators and Nonlinear Weights -/

section SmoothnessAndNonlinearWeights

/-- Arbitrary-order 1D CWENO derivative smoothness indicator over cell `[x₀ - h/2, x₀ + h/2]`:
$$SI_r(h, x_0, p) = \sum_{\ell = 1}^{r - 1}
  \int_{x_0 - h/2}^{x_0 + h/2} h^{2\ell - 1} \bigl(p^{(\ell)}(x)\bigr)^2\,dx.$$ -/
noncomputable def cwenoDerivSmoothnessIndicator (r : ℕ) (h x₀ : ℝ) (p : Polynomial ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 (r - 1),
    ∫ x in (x₀ - h / 2)..(x₀ + h / 2), h ^ (2 * l - 1) * ((Polynomial.derivative^[l] p).eval x) ^ 2

/-- Unnormalized nonlinear WENO weight $\alpha_k = c_k / (SI_k + \varepsilon)^m$. -/
noncomputable def cwenoDerivRawWeight (r m : ℕ) (ε : ℝ) (c si : Fin r → ℝ) (k : Fin r) : ℝ :=
  c k / (si k + ε) ^ m

/-- Normalized nonlinear CWENO derivative weight $\omega_k = \alpha_k / \sum_\ell \alpha_\ell$. -/
noncomputable def cwenoDerivNonlinearWeight (r m : ℕ) (ε : ℝ) (c si : Fin r → ℝ) (k : Fin r) :
    ℝ :=
  cwenoDerivRawWeight r m ε c si k / ∑ l : Fin r, cwenoDerivRawWeight r m ε c si l

/-- Definitional characterization of `cwenoDerivSmoothnessIndicator`. -/
theorem cwenoDerivSmoothnessIndicator_def (r : ℕ) (h x₀ : ℝ) (p : Polynomial ℝ) :
    cwenoDerivSmoothnessIndicator r h x₀ p =
      ∑ l ∈ Finset.Icc 1 (r - 1),
        ∫ x in (x₀ - h / 2)..(x₀ + h / 2),
          h ^ (2 * l - 1) * ((Polynomial.derivative^[l] p).eval x) ^ 2 :=
  rfl

/-- Definitional characterization of `cwenoDerivRawWeight`. -/
theorem cwenoDerivRawWeight_def (r m : ℕ) (ε : ℝ) (c si : Fin r → ℝ) (k : Fin r) :
    cwenoDerivRawWeight r m ε c si k = c k / (si k + ε) ^ m :=
  rfl

/-- Definitional characterization of `cwenoDerivNonlinearWeight`. -/
theorem cwenoDerivNonlinearWeight_def (r m : ℕ) (ε : ℝ) (c si : Fin r → ℝ) (k : Fin r) :
    cwenoDerivNonlinearWeight r m ε c si k =
      cwenoDerivRawWeight r m ε c si k / ∑ l : Fin r, cwenoDerivRawWeight r m ε c si l :=
  rfl

private theorem derivative_iterate_C (c : ℝ) :
    ∀ {l : ℕ}, 1 ≤ l → Polynomial.derivative^[l] (Polynomial.C c) = 0
  | 0, hl => by omega
  | l + 1, _ => by
      rw [Function.iterate_succ_apply, Polynomial.derivative_C]
      clear ‹1 ≤ l + 1›
      induction l with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, Polynomial.derivative_zero]

private theorem derivative_iterate_add_C (p : Polynomial ℝ) (c : ℝ) :
    ∀ {l : ℕ}, 1 ≤ l →
      Polynomial.derivative^[l] (p + Polynomial.C c) = Polynomial.derivative^[l] p
  | 0, hl => by omega
  | l + 1, _ => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        Polynomial.derivative_add, Polynomial.derivative_C, add_zero]

/-- For nonnegative cell width `0 ≤ h`, `cwenoDerivSmoothnessIndicator` is nonnegative. -/
theorem cwenoDerivSmoothnessIndicator_nonneg (r : ℕ) {h : ℝ} (hh : 0 ≤ h) (x₀ : ℝ)
    (p : Polynomial ℝ) :
    0 ≤ cwenoDerivSmoothnessIndicator r h x₀ p := by
  rw [cwenoDerivSmoothnessIndicator_def]
  refine Finset.sum_nonneg fun l _ ↦ ?_
  refine intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ ?_
  exact mul_nonneg (pow_nonneg hh _) (sq_nonneg _)

@[simp, grind =]
theorem cwenoDerivSmoothnessIndicator_zero_of_le_one {r : ℕ} (hr : r ≤ 1) (h x₀ : ℝ)
    (p : Polynomial ℝ) :
    cwenoDerivSmoothnessIndicator r h x₀ p = 0 := by
  rw [cwenoDerivSmoothnessIndicator_def,
    show Finset.Icc 1 (r - 1) = ∅ by ext l; simp; omega, Finset.sum_empty]

@[simp, grind =]
theorem cwenoDerivSmoothnessIndicator_C (r : ℕ) (h x₀ c : ℝ) :
    cwenoDerivSmoothnessIndicator r h x₀ (Polynomial.C c) = 0 := by
  rw [cwenoDerivSmoothnessIndicator_def]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  simp only [Finset.mem_Icc] at hl
  rw [derivative_iterate_C c hl.1]
  simp

@[simp, grind =]
theorem cwenoDerivSmoothnessIndicator_add_C (r : ℕ) (h x₀ : ℝ) (p : Polynomial ℝ) (c : ℝ) :
    cwenoDerivSmoothnessIndicator r h x₀ (p + Polynomial.C c) =
      cwenoDerivSmoothnessIndicator r h x₀ p := by
  rw [cwenoDerivSmoothnessIndicator_def, cwenoDerivSmoothnessIndicator_def]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp only [Finset.mem_Icc] at hl
  rw [derivative_iterate_add_C p c hl.1]

/-- For `0 < ε`, `0 ≤ si k`, and `0 ≤ c k`, the unnormalized weight `cwenoDerivRawWeight` is
nonnegative. -/
theorem cwenoDerivRawWeight_nonneg {r m : ℕ} {ε : ℝ} {c si : Fin r → ℝ} {k : Fin r}
    (hc : 0 ≤ c k) (hε : 0 < ε) (hsi : 0 ≤ si k) :
    0 ≤ cwenoDerivRawWeight r m ε c si k :=
  div_nonneg hc (pow_nonneg (by linarith) m)

/-- For `0 < ε`, `0 ≤ si k`, and `0 < c k`, the unnormalized weight `cwenoDerivRawWeight` is
strictly positive. -/
theorem cwenoDerivRawWeight_pos {r m : ℕ} {ε : ℝ} {c si : Fin r → ℝ} {k : Fin r}
    (hc : 0 < c k) (hε : 0 < ε) (hsi : 0 ≤ si k) :
    0 < cwenoDerivRawWeight r m ε c si k :=
  div_pos hc (pow_pos (by linarith) m)

/-- Under nonnegative ideal weights with at least one strictly positive entry, `0 < ε`, and
nonnegative smoothness indicators, the sum of unnormalized weights is strictly positive. -/
theorem sum_cwenoDerivRawWeight_pos {r m : ℕ} {ε : ℝ} {c si : Fin r → ℝ}
    (hc : ∀ l, 0 ≤ c l) {j : Fin r} (hcj : 0 < c j) (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) :
    0 < ∑ l : Fin r, cwenoDerivRawWeight r m ε c si l := by
  refine lt_of_lt_of_le (cwenoDerivRawWeight_pos (m := m) hcj hε (hsi j)) ?_
  exact Finset.single_le_sum (fun l _ ↦ cwenoDerivRawWeight_nonneg (hc l) hε (hsi l))
    (Finset.mem_univ j)

/-- A normalized nonlinear weight `cwenoDerivNonlinearWeight` is strictly positive whenever all
ideal weights are nonnegative, `0 < c k`, `0 < ε`, and all smoothness indicators are nonnegative.
-/
theorem cwenoDerivNonlinearWeight_pos {r m : ℕ} {ε : ℝ} {c si : Fin r → ℝ} {k : Fin r}
    (hc : ∀ l, 0 ≤ c l) (hck : 0 < c k) (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) :
    0 < cwenoDerivNonlinearWeight r m ε c si k :=
  div_pos (cwenoDerivRawWeight_pos hck hε (hsi k))
    (sum_cwenoDerivRawWeight_pos hc hck hε hsi)

/-- For `2 ≤ r`, every normalized nonlinear weight is strictly less than `1` whenever all ideal
weights are strictly positive, `0 < ε`, and all smoothness indicators are nonnegative. -/
theorem cwenoDerivNonlinearWeight_lt_one {r m : ℕ} (hr : 2 ≤ r) {ε : ℝ} {c si : Fin r → ℝ}
    (hc : ∀ l, 0 < c l) (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (k : Fin r) :
    cwenoDerivNonlinearWeight r m ε c si k < 1 := by
  rw [cwenoDerivNonlinearWeight_def]
  have hsum_pos : 0 < ∑ l : Fin r, cwenoDerivRawWeight r m ε c si l :=
    sum_cwenoDerivRawWeight_pos (fun l ↦ le_of_lt (hc l)) (hc k) hε hsi
  rw [div_lt_one hsum_pos]
  let k' : Fin r := ⟨if k.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hne : k' ≠ k := by
    intro h
    have hval := congrArg Fin.val h
    dsimp only [k'] at hval
    split_ifs at hval with h0 <;> omega
  have hk'_pos : 0 < cwenoDerivRawWeight r m ε c si k' :=
    cwenoDerivRawWeight_pos (hc k') hε (hsi k')
  have htail_le :
      cwenoDerivRawWeight r m ε c si k' ≤
        ∑ l ∈ Finset.univ.erase k, cwenoDerivRawWeight r m ε c si l :=
    Finset.single_le_sum (f := fun l : Fin r ↦ cwenoDerivRawWeight r m ε c si l)
      (fun l _ ↦ le_of_lt (cwenoDerivRawWeight_pos (hc l) hε (hsi l)))
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k'⟩)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  linarith

/-- The normalized nonlinear weights form a partition of unity whenever all ideal weights are
nonnegative with at least one strictly positive entry, `0 < ε`, and all smoothness indicators
are nonnegative. -/
theorem sum_cwenoDerivNonlinearWeight_eq_one {r m : ℕ} {ε : ℝ} {c si : Fin r → ℝ}
    (hc : ∀ l, 0 ≤ c l) {j : Fin r} (hcj : 0 < c j) (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) :
    ∑ k : Fin r, cwenoDerivNonlinearWeight r m ε c si k = 1 := by
  simp only [cwenoDerivNonlinearWeight_def, ← Finset.sum_div]
  exact div_self (ne_of_gt (sum_cwenoDerivRawWeight_pos hc hcj hε hsi))

/-- When all substencil smoothness indicators share a common value `a` with `0 < a + ε` and the
ideal weights sum to `1`, the nonlinear weights recover the ideal weights identically. -/
theorem cwenoDerivNonlinearWeight_eq_ideal_of_const_si {r m : ℕ} {ε a : ℝ} {c si : Fin r → ℝ}
    (hsum : ∑ l : Fin r, c l = 1) (haε : 0 < a + ε) (hsi : ∀ l, si l = a) (k : Fin r) :
    cwenoDerivNonlinearWeight r m ε c si k = c k := by
  have hden_pos : 0 < (a + ε) ^ m := pow_pos haε m
  have hden_ne : (a + ε) ^ m ≠ 0 := ne_of_gt hden_pos
  rw [cwenoDerivNonlinearWeight_def]
  simp only [cwenoDerivRawWeight_def, hsi, ← Finset.sum_div, hsum]
  rw [div_div, one_div, mul_inv_cancel₀ hden_ne, div_one]

/-- Strict relative weight suppression: for `1 ≤ m`, `0 < ε`, and nonnegative smoothness
indicators, a rougher substencil (`si j < si k`) receives a strictly smaller normalized weight
relative to its ideal weight than a smoother substencil (`j`). -/
theorem cwenoDerivNonlinearWeight_div_ideal_lt_of_lt {r m : ℕ} (hm : 1 ≤ m) {ε : ℝ}
    {c si : Fin r → ℝ} {j k : Fin r} (hc : ∀ l, 0 ≤ c l) (hcj : 0 < c j) (hck : 0 < c k)
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (hjk : si j < si k) :
    cwenoDerivNonlinearWeight r m ε c si k / c k <
      cwenoDerivNonlinearWeight r m ε c si j / c j := by
  have hsum_pos : 0 < ∑ l : Fin r, cwenoDerivRawWeight r m ε c si l :=
    sum_cwenoDerivRawWeight_pos hc hcj hε hsi
  have hdiv : ∀ l : Fin r, c l ≠ 0 →
      cwenoDerivNonlinearWeight r m ε c si l / c l =
        ((si l + ε) ^ m)⁻¹ / ∑ t : Fin r, cwenoDerivRawWeight r m ε c si t := by
    intro l hcl
    rw [cwenoDerivNonlinearWeight_def, cwenoDerivRawWeight_def]
    field_simp [hcl]
  rw [hdiv k (ne_of_gt hck), hdiv j (ne_of_gt hcj)]
  refine div_lt_div_of_pos_right ?_ hsum_pos
  refine inv_strictAnti₀ (pow_pos (by linarith [hsi j]) m) ?_
  exact pow_lt_pow_left₀ (by linarith) (by linarith [hsi j]) (by omega)

end SmoothnessAndNonlinearWeights

/-! ### Concrete Witnesses -/

section Witnesses

/-- Closed-form ideal weights for `r = 2`: `(1/2, 1/2)`. -/
theorem cwenoDerivIdealWeight_two (K : Type*) [Field K] [CharZero K] :
    cwenoDerivIdealWeight K 2 0 = 1 / 2 ∧ cwenoDerivIdealWeight K 2 1 = 1 / 2 := by
  simp only [cwenoDerivIdealWeight_def, Fin.val_zero, Fin.val_one]
  refine ⟨?_, ?_⟩ <;> norm_num

/-- Closed-form ideal weights for `r = 3`: `(1/6, 2/3, 1/6)`. -/
theorem cwenoDerivIdealWeight_three (K : Type*) [Field K] [CharZero K] :
    cwenoDerivIdealWeight K 3 0 = 1 / 6 ∧
      cwenoDerivIdealWeight K 3 1 = 2 / 3 ∧
      cwenoDerivIdealWeight K 3 2 = 1 / 6 := by
  simp only [cwenoDerivIdealWeight_def, Fin.val_zero, Fin.val_one]
  rw [show Nat.choose 4 2 = 6 by decide]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Closed-form ideal weights for `r = 4`: `(1/20, 9/20, 9/20, 1/20)`. -/
theorem cwenoDerivIdealWeight_four (K : Type*) [Field K] [CharZero K] :
    cwenoDerivIdealWeight K 4 0 = 1 / 20 ∧
      cwenoDerivIdealWeight K 4 1 = 9 / 20 ∧
      cwenoDerivIdealWeight K 4 2 = 9 / 20 ∧
      cwenoDerivIdealWeight K 4 3 = 1 / 20 := by
  simp only [cwenoDerivIdealWeight_def, Fin.val_zero, Fin.val_one]
  rw [show Nat.choose 6 3 = 20 by decide]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Step-discontinuity witness (`r = 3`, `m = 2`, `ε = 1/10`): on constant smoothness indicators
(`si ≡ 0`), `cwenoDerivNonlinearWeight` recovers the exact ideal weights `(1/6, 2/3, 1/6)`; when
substencils `0` and `1` cross a step discontinuity (`si 0 = 10, si 1 = 10`) while substencil `2`
lies in the smooth region (`si 2 = 0`), the rough substencils are strictly suppressed relative to
their ideal weights (`w 0 < c 0`, `w 1 < c 1`, and `w 2 > 9/10`). -/
theorem cwenoDerivNonlinearWeight_step_witness :
    let c : Fin 3 → ℝ := cwenoDerivIdealWeight ℝ 3
    let siSmooth : Fin 3 → ℝ := fun _ ↦ 0
    let siStep : Fin 3 → ℝ := fun k ↦ if k = 2 then 0 else 10
    (∀ k : Fin 3, cwenoDerivNonlinearWeight 3 2 (1 / 10) c siSmooth k = c k) ∧
      cwenoDerivNonlinearWeight 3 2 (1 / 10) c siStep 0 < c 0 ∧
      cwenoDerivNonlinearWeight 3 2 (1 / 10) c siStep 1 < c 1 ∧
      9 / 10 < cwenoDerivNonlinearWeight 3 2 (1 / 10) c siStep 2 := by
  dsimp only
  have hc := cwenoDerivIdealWeight_three ℝ
  have hsum : ∑ l : Fin 3, cwenoDerivIdealWeight ℝ 3 l = 1 :=
    sum_cwenoDerivIdealWeight_eq_one (by omega)
  refine ⟨fun k ↦ cwenoDerivNonlinearWeight_eq_ideal_of_const_si hsum (by norm_num)
    (fun _ ↦ rfl) k, ?_⟩
  rw [cwenoDerivNonlinearWeight_def, cwenoDerivNonlinearWeight_def, cwenoDerivNonlinearWeight_def]
  simp only [cwenoDerivRawWeight_def, Fin.sum_univ_three, Fin.isValue, hc.1, hc.2.1, hc.2.2]
  norm_num

end Witnesses

end NumericalAnalysis.FiniteVolume

