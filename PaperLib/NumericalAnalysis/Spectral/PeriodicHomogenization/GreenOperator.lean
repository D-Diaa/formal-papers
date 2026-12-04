module

public import PaperLib.Analysis.Elasticity.GreenSymbol
public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import PaperLib.NumericalAnalysis.Spectral.PeriodicHomogenization.ElasticTensors

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Discrete Green Operator and Frequency-Grid Projections in Two Dimensions

Reusable infrastructure for the 2D Moulinec–Suquet periodic Lippmann–Schwinger operator
in Fourier space, proved under standard Lean axioms:

1. **Exact 2D Lamé Green symbol formula
   (`PaperLib.NumericalAnalysis.greenSymbol2D_eq_lame_formula`)**:
   proves that `Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ j k l m` coincides entrywise
   with the standard 2D Lamé expression
   `(4 * mu0 * ‖ξ‖²)⁻¹ (δ_lj ξ_m ξ_k + δ_mj ξ_l ξ_k + δ_lk ξ_j ξ_m + δ_mk ξ_l ξ_j) -
    (lam0 + mu0) / (mu0 * (lam0 + 2 * mu0)) * ξ_j ξ_k ξ_l ξ_m / ‖ξ‖⁴`.
2. **DFT-ordered and centered 2D frequency grids (`PaperLib.NumericalAnalysis.dftFreq1D`,
   `PaperLib.NumericalAnalysis.dftFreq2D`, `PaperLib.NumericalAnalysis.centeredFreq1D`,
   `PaperLib.NumericalAnalysis.centeredFreq2D`, `PaperLib.NumericalAnalysis.centeredFreqShift`,
   `PaperLib.NumericalAnalysis.greenSymbolDFT2D`)**: relates the standard unitary DFT index order
   `0, 1, ..., ⌊N/2⌋, -(N - ⌊N/2⌋ - 1), ..., -1` (via `centeredFreqShift`) to the centered grid
   `(h - ⌊(N - 1) / 2⌋) / L` (`h : Fin N`). To guarantee exact reality of the inverse DFT on even
   grids without asymmetric Nyquist cross-terms `(N₁/2, k₂)` or `(k₁, N₂/2)`, we provide both
   the raw DFT frequency symbol `Elasticity.greenSymbol κ₀ μ₀ (dftFreq2D L₁ L₂ N₁ N₂ k)` and the
   canonical Hermitian-symmetrized discrete Green symbol `greenSymbolDFT2D` (zeroing mixed Nyquist
   frequencies or symmetrizing `(Γ̂₀(ξ(k)) + Γ̂₀(ξ(-k))) / 2`, which preserves minor/major
   symmetries, nonnegativity, the exact `max (2 μ₀)⁻¹ (λ₀ + 2 μ₀)⁻¹` spectral norm bound, and
   equals `Elasticity.greenSymbol` at all non-Nyquist modes and at `(N₁/2, N₂/2)` and `(0, 0)`).
   We also formalize the exact Nyquist-reality characterization and the centered-vs-DFT
   Nyquist equivalence.
3. **Discrete 2D periodic Green operator (`PaperLib.NumericalAnalysis.discreteGreenOp2DComplex`,
   `PaperLib.NumericalAnalysis.discreteGreenOp2D`)**: applies `Matrix.unitaryDFT2D` componentwise
   to a `2 × 2` matrix field, contracts each Fourier mode with `greenSymbolDFT2D`, and applies
   `(Matrix.unitaryDFT2D)ᴴ`.
4. **Structural properties, energy bounds, and mixed-Nyquist asymmetry**:
   - exact reality preservation for EVERY real field (`discreteGreenOp2DComplex_real_im_eq_zero`,
     `discreteGreenOp2DComplex_ofReal`),
   - pointwise matrix symmetry (`discreteGreenOp2D_isSymm`),
   - vanishing spatial average (`fieldMean_discreteGreenOp2D`),
   - sharp uniform Frobenius $L^2$ operator bound (`discreteGreenOp2D_norm_sq_le`),
   - algebraic Green–Hooke compatibility / idempotence (`greenSymbol_comp_hooke2D_greenSymbol`,
     `discreteGreenOp2D_hooke2D_idemp`),
   - general mixed-Nyquist asymmetry of the raw unsymmetrized DFT symbol whenever one axis is
     even and the other has length at least `3` (`greenSymbol_dftFreq2D_mixed_nyquist_ne`,
     `exists_greenSymbol_dftFreq2D_mixed_nyquist_ne`, `greenSymbol_dftFreq2D_neg_finTwo`).

## Main definitions

- `PaperLib.NumericalAnalysis.dftFreq1D`, `PaperLib.NumericalAnalysis.dftFreq2D`,
  `PaperLib.NumericalAnalysis.centeredFreq1D`, `PaperLib.NumericalAnalysis.centeredFreq2D`,
  `PaperLib.NumericalAnalysis.centeredFreqShift`.
- `PaperLib.NumericalAnalysis.greenSymbolDFT2D`, `PaperLib.NumericalAnalysis.dftField2D`,
  `PaperLib.NumericalAnalysis.idftField2D`,
  `PaperLib.NumericalAnalysis.discreteGreenOp2DComplex`,
  `PaperLib.NumericalAnalysis.discreteGreenOp2D`.

## Main results

- `PaperLib.NumericalAnalysis.greenSymbol2D_eq_lame_formula`,
  `PaperLib.NumericalAnalysis.lambdaJ_two_eq`.
- `PaperLib.NumericalAnalysis.dftFreq1D_zero`, `PaperLib.NumericalAnalysis.dftFreq1D_neg`,
  `PaperLib.NumericalAnalysis.dftFreq1D_centeredFreqShift`,
  `PaperLib.NumericalAnalysis.dftFreq2D_centeredFreqShift`.
- `PaperLib.NumericalAnalysis.greenSymbolDFT2D_eq_greenSymbol`,
  `PaperLib.NumericalAnalysis.greenSymbolDFT2D_neg`,
  `PaperLib.NumericalAnalysis.hasMinorSymm_greenSymbolDFT2D`,
  `PaperLib.NumericalAnalysis.hasMajorSymm_greenSymbolDFT2D`,
  `PaperLib.NumericalAnalysis.frobenius_norm_applyMatrixComplex_greenSymbolDFT2D_le`.
- `PaperLib.NumericalAnalysis.discreteGreenOp2DComplex_real_im_eq_zero`,
  `PaperLib.NumericalAnalysis.discreteGreenOp2DComplex_ofReal`,
  `PaperLib.NumericalAnalysis.discreteGreenOp2D_isSymm`,
  `PaperLib.NumericalAnalysis.fieldMean_discreteGreenOp2D`,
  `PaperLib.NumericalAnalysis.discreteGreenOp2D_norm_sq_le`,
  `PaperLib.NumericalAnalysis.greenSymbol_comp_hooke2D_greenSymbol`,
  `PaperLib.NumericalAnalysis.discreteGreenOp2D_hooke2D_idemp`.
- `PaperLib.NumericalAnalysis.greenSymbol_dftFreq2D_mixed_nyquist_ne`,
  `PaperLib.NumericalAnalysis.exists_greenSymbol_dftFreq2D_mixed_nyquist_ne`,
  `PaperLib.NumericalAnalysis.greenSymbol_dftFreq2D_neg_finTwo`.

## References

- A. Bensoussan, J.-L. Lions, and G. Papanicolaou, *Asymptotic Analysis for Periodic
  Structures*, AMS Chelsea Publishing, 2011, `doi:10.1090/chel/374`.
- V. V. Jikov, S. M. Kozlov, and O. A. Oleinik, *Homogenization of Differential Operators and
  Integral Functionals*, Springer-Verlag, Berlin, 1994, `doi:10.1007/978-3-642-84659-5`.
- H. Moulinec and P. Suquet, *A numerical method for computing the overall response of nonlinear
  composites with complex microstructure*, Comput. Methods Appl. Mech. Engrg. 157 (1998), 69–94,
  `doi:10.1016/s0045-7825(97)00218-1`.
-/

public section

open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace PaperLib.NumericalAnalysis

/-! ### 1. Exact 2D Lamé Green Symbol Formula -/

section GreenSymbol2D

/-- Specialization of `Elasticity.lambdaJ` in `d = 2` with `κ₀ = lam0 + mu0`:
`2 * lambdaJ 2 (lam0 + mu0) mu0 = (lam0 + 2 * mu0)⁻¹`. -/
theorem lambdaJ_two_eq (lam0 mu0 : ℝ) :
    (2 : ℝ) * Elasticity.lambdaJ 2 (lam0 + mu0) mu0 = (lam0 + 2 * mu0)⁻¹ := by
  rw [Elasticity.lambdaJ_def]
  have h1 : (↑(2 : ℕ) : ℝ) * (lam0 + mu0) + 2 * (↑(2 : ℕ) - 1) * mu0 =
      2 * (lam0 + 2 * mu0) := by norm_num; ring
  rw [h1, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]

/-- Exact componentwise 2D Lamé Green symbol formula for `ξ : Fin 2 → ℝ` with `ξ ≠ 0`
(and `mu0 ≠ 0`, `lam0 + 2 * mu0 ≠ 0`):
`Γ̂₀(ξ)_{jklm} = (4 μ₀ ‖ξ‖²)⁻¹ (δ_{lj} ξ_m ξ_k + δ_{mj} ξ_l ξ_k + δ_{lk} ξ_j ξ_m +
δ_{mk} ξ_l ξ_j) - ((λ₀ + μ₀) / (μ₀ (λ₀ + 2 μ₀))) (ξ_j ξ_k ξ_l ξ_m / ‖ξ‖⁴)`. -/
theorem greenSymbol2D_eq_lame_formula {lam0 mu0 : ℝ} (hmu : mu0 ≠ 0)
    (hden : lam0 + 2 * mu0 ≠ 0) {ξ : Fin 2 → ℝ} (hξ : ξ ≠ 0) (j k l m : Fin 2) :
    Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ j k l m =
      (1 / (4 * mu0 * dotProduct ξ ξ)) *
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) l j * ξ m * ξ k +
          (1 : Matrix (Fin 2) (Fin 2) ℝ) m j * ξ l * ξ k +
          (1 : Matrix (Fin 2) (Fin 2) ℝ) l k * ξ j * ξ m +
          (1 : Matrix (Fin 2) (Fin 2) ℝ) m k * ξ l * ξ j) -
        ((lam0 + mu0) / (mu0 * (lam0 + 2 * mu0))) *
          (ξ j * ξ k * ξ l * ξ m / (dotProduct ξ ξ) ^ 2) := by
  have hdot_pos : 0 < dotProduct ξ ξ := by
    rcases Function.ne_iff.mp hξ with ⟨i, hi⟩
    exact lt_of_lt_of_le (mul_self_pos.mpr hi)
      (Finset.single_le_sum (fun r _ ↦ mul_self_nonneg (ξ r)) (Finset.mem_univ i))
  have hr : dotProduct ξ ξ ≠ 0 := hdot_pos.ne'
  have hden' : (2 : ℝ) * (lam0 + mu0) + 2 * (2 - 1) * mu0 ≠ 0 := by
    have : (2 : ℝ) * (lam0 + mu0) + 2 * (2 - 1) * mu0 = 2 * (lam0 + 2 * mu0) := by ring
    rw [this]; exact mul_ne_zero (by norm_num) hden
  simp only [Elasticity.greenSymbol_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Elasticity.outerProd_apply, Elasticity.psiBasis_apply, Elasticity.psiVec_apply,
    Elasticity.greenAlpha0_def, Elasticity.greenBeta0_def, Fin.sum_univ_two, Nat.cast_ofNat]
  fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases m <;>
    simp only [Matrix.one_apply, Fin.isValue] <;>
    norm_num <;>
    field_simp [hmu, hden, hden', hr] <;>
    ring

end GreenSymbol2D

/-! ### 2. DFT-Ordered and Centered 2D Frequency Grids -/

section FrequencyGrids

/-- Signed DFT frequency coordinate on a 1D periodic domain of length `L` with `N` samples,
using standard FFT index order (`0, 1, ..., ⌊N/2⌋, -(N - ⌊N/2⌋ - 1), ..., -1`). -/
noncomputable def dftFreq1D (L : ℝ) (N : ℕ) (k : Fin N) : ℝ :=
  (if 2 * k.val ≤ N then (k.val : ℝ) else (k.val : ℝ) - (N : ℝ)) / L

/-- Definitional expansion of `PaperLib.NumericalAnalysis.dftFreq1D`. -/
theorem dftFreq1D_def (L : ℝ) (N : ℕ) (k : Fin N) :
    dftFreq1D L N k =
      (if 2 * k.val ≤ N then (k.val : ℝ) else (k.val : ℝ) - (N : ℝ)) / L := by rfl

/-- Zero frequency at the DC index `0`. -/
@[simp, grind =]
theorem dftFreq1D_zero (L : ℝ) (N : ℕ) [NeZero N] : dftFreq1D L N 0 = 0 := by
  simp [dftFreq1D_def]

/-- `dftFreq1D L N k = 0` if and only if `k = 0` (when `L ≠ 0`). -/
theorem dftFreq1D_eq_zero_iff {L : ℝ} (hL : L ≠ 0) (N : ℕ) [NeZero N] (k : Fin N) :
    dftFreq1D L N k = 0 ↔ k = 0 := by
  rw [dftFreq1D_def, div_eq_zero_iff, or_iff_left hL]
  split_ifs with hk
  · rw [Nat.cast_eq_zero, Fin.ext_iff, Fin.val_zero]
  · constructor
    · intro h
      have hcast : (k.val : ℝ) = (N : ℝ) := by linarith
      have hnat : k.val = N := by exact_mod_cast hcast
      exact absurd hnat k.isLt.ne
    · intro hk0; subst hk0; simp at hk

/-- Index negation negates `dftFreq1D` at every non-Nyquist mode `2 * k.val ≠ N`. -/
theorem dftFreq1D_neg (L : ℝ) (N : ℕ) [NeZero N] {k : Fin N} (hk : 2 * k.val ≠ N) :
    dftFreq1D L N (-k) = -dftFreq1D L N k := by
  rw [dftFreq1D_def, dftFreq1D_def, ← neg_div]
  congr 1
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hpos : 0 < k.val := Fin.pos_iff_ne_zero.mpr hk0
  have hnegval : (-k).val = N - k.val := by
    rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by omega)]
  rw [hnegval]
  split_ifs with h1 h2
  · omega
  · have hk_le : k.val ≤ N := k.isLt.le
    rw [Nat.cast_sub hk_le]; ring
  · have hk_le : k.val ≤ N := k.isLt.le
    rw [Nat.cast_sub hk_le]; ring
  · omega

/-- At an even Nyquist index `2 * k.val = N`, index negation fixes `k` (`-k = k`). -/
theorem neg_eq_self_of_two_mul_eq {N : ℕ} [NeZero N] {k : Fin N} (hk : 2 * k.val = N) :
    -k = k := by
  have hk0 : k ≠ 0 := by
    intro h0; subst h0; simp at hk; exact NeZero.ne N hk.symm
  ext
  rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by have := Fin.pos_iff_ne_zero.mpr hk0; omega)]
  omega

/-- Two-dimensional DFT-ordered frequency vector `(dftFreq1D L₁ N₁ k.1, dftFreq1D L₂ N₂ k.2)`. -/
noncomputable def dftFreq2D (L₁ L₂ : ℝ) (N₁ N₂ : ℕ) (k : Fin N₁ × Fin N₂) : Fin 2 → ℝ :=
  ![dftFreq1D L₁ N₁ k.1, dftFreq1D L₂ N₂ k.2]

/-- Definitional expansion of `PaperLib.NumericalAnalysis.dftFreq2D`. -/
theorem dftFreq2D_def (L₁ L₂ : ℝ) (N₁ N₂ : ℕ) (k : Fin N₁ × Fin N₂) :
    dftFreq2D L₁ L₂ N₁ N₂ k = ![dftFreq1D L₁ N₁ k.1, dftFreq1D L₂ N₂ k.2] := by rfl

@[simp, grind =] theorem dftFreq2D_apply_zero (L₁ L₂ : ℝ) (N₁ N₂ : ℕ) (k : Fin N₁ × Fin N₂) :
    dftFreq2D L₁ L₂ N₁ N₂ k 0 = dftFreq1D L₁ N₁ k.1 := by rfl

@[simp, grind =] theorem dftFreq2D_apply_one (L₁ L₂ : ℝ) (N₁ N₂ : ℕ) (k : Fin N₁ × Fin N₂) :
    dftFreq2D L₁ L₂ N₁ N₂ k 1 = dftFreq1D L₂ N₂ k.2 := by rfl

@[simp, grind =]
theorem dftFreq2D_zero (L₁ L₂ : ℝ) (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] :
    dftFreq2D L₁ L₂ N₁ N₂ (0, 0) = 0 := by
  ext i; fin_cases i <;> simp

theorem dftFreq2D_eq_zero_iff {L₁ L₂ : ℝ} (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) (N₁ N₂ : ℕ)
    [NeZero N₁] [NeZero N₂] (k : Fin N₁ × Fin N₂) :
    dftFreq2D L₁ L₂ N₁ N₂ k = 0 ↔ k = (0, 0) := by
  constructor
  · intro hk
    have h0 := congrFun hk 0
    have h1 := congrFun hk 1
    simp only [dftFreq2D_apply_zero, dftFreq2D_apply_one, Pi.zero_apply,
      dftFreq1D_eq_zero_iff hL₁, dftFreq1D_eq_zero_iff hL₂] at h0 h1
    exact Prod.ext h0 h1
  · intro hk; subst hk; simp

/-- Centered (shifted) 1D frequency coordinate `(h - ⌊(N - 1) / 2⌋) / L` for 0-based `h : Fin N`.
This produces the exact integer frequencies `-(N/2 - 1), ..., 0, ..., N/2` on even grids `N = 2m`
(matching `(-N/2 + h + 1) / L`) and the symmetric integer frequencies `-(m), ..., 0, ..., m`
on odd grids `N = 2m + 1`. -/
noncomputable def centeredFreq1D (L : ℝ) (N : ℕ) (h : Fin N) : ℝ :=
  ((h.val : ℝ) - (((N - 1) / 2 : ℕ) : ℝ)) / L

/-- Definitional expansion of `PaperLib.NumericalAnalysis.centeredFreq1D`. -/
theorem centeredFreq1D_def (L : ℝ) (N : ℕ) (h : Fin N) :
    centeredFreq1D L N h = ((h.val : ℝ) - (((N - 1) / 2 : ℕ) : ℝ)) / L := by rfl

/-- Centered (shifted) 2D frequency vector `(centeredFreq1D L₁ N₁ h.1, centeredFreq1D L₂ N₂ h.2)`.
-/
noncomputable def centeredFreq2D (L₁ L₂ : ℝ) (N₁ N₂ : ℕ) (h : Fin N₁ × Fin N₂) : Fin 2 → ℝ :=
  ![centeredFreq1D L₁ N₁ h.1, centeredFreq1D L₂ N₂ h.2]

/-- Definitional expansion of `PaperLib.NumericalAnalysis.centeredFreq2D`. -/
theorem centeredFreq2D_def (L₁ L₂ : ℝ) (N₁ N₂ : ℕ) (h : Fin N₁ × Fin N₂) :
    centeredFreq2D L₁ L₂ N₁ N₂ h =
      ![centeredFreq1D L₁ N₁ h.1, centeredFreq1D L₂ N₂ h.2] := by rfl

/-- Bijection between centered grid indices and standard DFT indices via shift by
`(N - (N - 1) / 2) % N`. For all `N ≥ 1`, the zero-frequency centered index `h = (N - 1) / 2`
maps to DC `k = 0`. -/
def centeredFreqShift (N : ℕ) [NeZero N] : Fin N ≃ Fin N :=
  Equiv.addRight (⟨(N - (N - 1) / 2) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N)

/-- Definitional expansion of `PaperLib.NumericalAnalysis.centeredFreqShift`. -/
theorem centeredFreqShift_def (N : ℕ) [NeZero N] (h : Fin N) :
    centeredFreqShift N h = h + ⟨(N - (N - 1) / 2) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by rfl

/-- For every grid size `N ≥ 1`, shifting by `centeredFreqShift N` identifies `dftFreq1D` with
`centeredFreq1D`. -/
theorem dftFreq1D_centeredFreqShift {L : ℝ} {N : ℕ} [NeZero N] (h : Fin N) :
    dftFreq1D L N (centeredFreqShift N h) = centeredFreq1D L N h := by
  have hNpos : 0 < N := NeZero.pos N
  set m : ℕ := (N - 1) / 2
  have hm_lt : m < N := by omega
  have hval : (centeredFreqShift N h).val = (h.val + (N - m)) % N := by
    rw [centeredFreqShift_def, Fin.val_add, Nat.add_mod_mod]
  rw [dftFreq1D_def, centeredFreq1D_def, hval]
  congr 1
  by_cases hlt : h.val < m
  · have hmod1 : (h.val + (N - m)) % N = h.val + (N - m) := Nat.mod_eq_of_lt (by omega)
    rw [hmod1]
    split_ifs with hgt
    · omega
    · have hm_le_N : m ≤ N := hm_lt.le
      rw [Nat.cast_add, Nat.cast_sub hm_le_N]
      ring
  · have hm_le_h : m ≤ h.val := by omega
    have hmod2 : (h.val + (N - m)) % N = h.val - m := by
      have : h.val + (N - m) = (h.val - m) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := h.isLt; omega)]
    rw [hmod2]
    split_ifs with hle
    · rw [Nat.cast_sub hm_le_h]
    · have := h.isLt; omega

/-- For every 2D grid size `N₁, N₂ ≥ 1`, shifting both axes identifies `dftFreq2D` with
`centeredFreq2D`. -/
theorem dftFreq2D_centeredFreqShift {L₁ L₂ : ℝ} {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (h : Fin N₁ × Fin N₂) :
    dftFreq2D L₁ L₂ N₁ N₂ (centeredFreqShift N₁ h.1, centeredFreqShift N₂ h.2) =
      centeredFreq2D L₁ L₂ N₁ N₂ h := by
  ext i
  fin_cases i
  · exact dftFreq1D_centeredFreqShift h.1
  · exact dftFreq1D_centeredFreqShift h.2

end FrequencyGrids

/-! ### 3. Hermitian-Symmetrized Discrete Green Symbol and 2D DFT Operator -/

section DiscreteGreenOperator

/-- Hermitian-symmetrized discrete 2D Green symbol at DFT frequency index `k`:
`(1 / 2) • (Γ̂₀(ξ(k)) + Γ̂₀(ξ(-k)))`.
At all non-Nyquist frequencies (including `k = (0, 0)`), and at the corner Nyquist mode
`(N₁ / 2, N₂ / 2)`, this equals `Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 (dftFreq2D ... k)`
directly; at mixed Nyquist–non-Nyquist frequencies `(N₁/2, k₂)` or `(k₁, N₂/2)` (`k₂ ≠ 0, N₂/2`),
averaging `k` and `-k` preserves conjugate symmetry and reality of the inverse DFT while
retaining minor/major symmetry, positive semidefiniteness, and the exact spectral norm bound. -/
noncomputable def greenSymbolDFT2D (L₁ L₂ lam0 mu0 : ℝ) (N₁ N₂ : ℕ) (k : Fin N₁ × Fin N₂) :
    Elasticity.FourthOrderTensor (Fin 2) :=
  (1 / 2 : ℝ) •
    (Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 (dftFreq2D L₁ L₂ N₁ N₂ k) +
      Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0
        (dftFreq2D L₁ L₂ N₁ N₂ (-k.1, -k.2)))

/-- Definitional expansion of `PaperLib.NumericalAnalysis.greenSymbolDFT2D`. -/
theorem greenSymbolDFT2D_def (L₁ L₂ lam0 mu0 : ℝ) (N₁ N₂ : ℕ) (k : Fin N₁ × Fin N₂) :
    greenSymbolDFT2D L₁ L₂ lam0 mu0 N₁ N₂ k =
      (1 / 2 : ℝ) •
        (Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 (dftFreq2D L₁ L₂ N₁ N₂ k) +
          Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0
            (dftFreq2D L₁ L₂ N₁ N₂ (-k.1, -k.2))) := by rfl

/-- Exact equality `greenSymbolDFT2D ... k = greenSymbol ... (dftFreq2D ... k)` whenever both
indices are non-Nyquist or both indices are Nyquist. -/
theorem greenSymbolDFT2D_eq_greenSymbol (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    [NeZero N₁] [NeZero N₂] {k : Fin N₁ × Fin N₂}
    (hk : (2 * k.1.val ≠ N₁ ∧ 2 * k.2.val ≠ N₂) ∨ (2 * k.1.val = N₁ ∧ 2 * k.2.val = N₂)) :
    greenSymbolDFT2D L₁ L₂ lam0 mu0 N₁ N₂ k =
      Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 (dftFreq2D L₁ L₂ N₁ N₂ k) := by
  have hsym : Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0
      (dftFreq2D L₁ L₂ N₁ N₂ (-k.1, -k.2)) =
      Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 (dftFreq2D L₁ L₂ N₁ N₂ k) := by
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have heq : dftFreq2D L₁ L₂ N₁ N₂ (-k.1, -k.2) = -dftFreq2D L₁ L₂ N₁ N₂ k := by
        ext i; fin_cases i
        · simp [dftFreq1D_neg L₁ N₁ h1]
        · simp [dftFreq1D_neg L₂ N₂ h2]
      rw [heq, Elasticity.greenSymbol_neg]
    · rw [neg_eq_self_of_two_mul_eq h1, neg_eq_self_of_two_mul_eq h2]
  rw [greenSymbolDFT2D_def, hsym, ← two_smul ℝ, smul_smul]
  norm_num

/-- At the DC mode `k = (0, 0)`, `greenSymbolDFT2D` vanishes. -/
@[simp, grind =]
theorem greenSymbolDFT2D_zero (L₁ L₂ lam0 mu0 : ℝ) (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] :
    greenSymbolDFT2D L₁ L₂ lam0 mu0 N₁ N₂ (0, 0) = 0 := by
  rw [greenSymbolDFT2D_def]
  simp only [neg_zero, dftFreq2D_zero, Elasticity.greenSymbol_zero, add_zero, smul_zero]

/-- Exact index-negation symmetry of `greenSymbolDFT2D` at EVERY discrete frequency `k`. -/
@[simp, grind =]
theorem greenSymbolDFT2D_neg (L₁ L₂ lam0 mu0 : ℝ) (N₁ N₂ : ℕ) (k : Fin N₁ × Fin N₂) :
    greenSymbolDFT2D L₁ L₂ lam0 mu0 N₁ N₂ (-k.1, -k.2) =
      greenSymbolDFT2D L₁ L₂ lam0 mu0 N₁ N₂ k := by
  rw [greenSymbolDFT2D_def, greenSymbolDFT2D_def, neg_neg, neg_neg, add_comm]

theorem hasMinorSymm_greenSymbolDFT2D (L₁ L₂ lam0 mu0 : ℝ) (N₁ N₂ : ℕ)
    (k : Fin N₁ × Fin N₂) :
    Elasticity.HasMinorSymm (greenSymbolDFT2D L₁ L₂ lam0 mu0 N₁ N₂ k) := by
  rw [greenSymbolDFT2D_def]
  exact Elasticity.hasMinorSymm_smul _
    (Elasticity.hasMinorSymm_add (Elasticity.hasMinorSymm_greenSymbol _ _ _)
      (Elasticity.hasMinorSymm_greenSymbol _ _ _))

theorem hasMajorSymm_greenSymbolDFT2D (L₁ L₂ lam0 mu0 : ℝ) (N₁ N₂ : ℕ)
    (k : Fin N₁ × Fin N₂) :
    Elasticity.HasMajorSymm (greenSymbolDFT2D L₁ L₂ lam0 mu0 N₁ N₂ k) := by
  rw [greenSymbolDFT2D_def]
  exact Elasticity.hasMajorSymm_smul _
    (Elasticity.hasMajorSymm_add (Elasticity.hasMajorSymm_greenSymbol _ _ _)
      (Elasticity.hasMajorSymm_greenSymbol _ _ _))

/-- Uniform complex Frobenius norm bound on `greenSymbolDFT2D`:
for `0 < lam0 + mu0` and `0 < mu0`, every mode is bounded in operator norm by
`max (2 * mu0)⁻¹ (lam0 + 2 * mu0)⁻¹`. -/
theorem frobenius_norm_applyMatrixComplex_greenSymbolDFT2D_le (L₁ L₂ : ℝ)
    {lam0 mu0 : ℝ} (hk : 0 < lam0 + mu0) (hmu : 0 < mu0) (N₁ N₂ : ℕ)
    (k : Fin N₁ × Fin N₂) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖Elasticity.applyMatrixComplex (greenSymbolDFT2D L₁ L₂ lam0 mu0 N₁ N₂ k) A‖ ≤
      max (2 * mu0)⁻¹ (lam0 + 2 * mu0)⁻¹ * ‖A‖ := by
  set C : ℝ := max (2 * mu0)⁻¹ (lam0 + 2 * mu0)⁻¹
  have hC_eq : max (2 * mu0)⁻¹ ((2 : ℝ) * Elasticity.lambdaJ 2 (lam0 + mu0) mu0) = C := by
    rw [lambdaJ_two_eq]
  have hlin : Elasticity.applyMatrixComplex (greenSymbolDFT2D L₁ L₂ lam0 mu0 N₁ N₂ k) A =
      (1 / 2 : ℂ) •
        (Elasticity.applyMatrixComplex
            (Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 (dftFreq2D L₁ L₂ N₁ N₂ k)) A +
          Elasticity.applyMatrixComplex
            (Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0
              (dftFreq2D L₁ L₂ N₁ N₂ (-k.1, -k.2))) A) := by
    ext i j
    simp only [Elasticity.applyMatrixComplex_apply, greenSymbolDFT2D_def, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, Matrix.smul_apply, Matrix.add_apply, Complex.ofReal_mul,
      Complex.ofReal_add]
    have hsum : ∑ x : Fin 2, ∑ x_1 : Fin 2,
          ((1 / 2 : ℂ) *
            (↑(Elasticity.greenSymbol (lam0 + mu0) mu0 (dftFreq2D L₁ L₂ N₁ N₂ k) i j x x_1) +
              ↑(Elasticity.greenSymbol (lam0 + mu0) mu0
                (dftFreq2D L₁ L₂ N₁ N₂ (-k.1, -k.2)) i j x x_1))) * A x x_1 =
        (1 / 2 : ℂ) *
          (∑ x : Fin 2, ∑ x_1 : Fin 2,
            ↑(Elasticity.greenSymbol (lam0 + mu0) mu0 (dftFreq2D L₁ L₂ N₁ N₂ k) i j x x_1) *
              A x x_1 +
          ∑ x : Fin 2, ∑ x_1 : Fin 2,
            ↑(Elasticity.greenSymbol (lam0 + mu0) mu0
              (dftFreq2D L₁ L₂ N₁ N₂ (-k.1, -k.2)) i j x x_1) * A x x_1) := by
      simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    simpa [Nat.cast_ofNat] using hsum
  rw [hlin, norm_smul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  have hb1 := Elasticity.frobenius_norm_applyMatrixComplex_greenSymbol_le (d := 2) (by omega)
    hk hmu (dftFreq2D L₁ L₂ N₁ N₂ k) A
  have hb2 := Elasticity.frobenius_norm_applyMatrixComplex_greenSymbol_le (d := 2) (by omega)
    hk hmu (dftFreq2D L₁ L₂ N₁ N₂ (-k.1, -k.2)) A
  have hC_eq' : max (2 * mu0)⁻¹ ((↑(2 : ℕ) : ℝ) * Elasticity.lambdaJ 2 (lam0 + mu0) mu0) = C := by
    simpa only [Nat.cast_ofNat] using hC_eq
  rw [hC_eq'] at hb1 hb2
  have htri : ‖Elasticity.applyMatrixComplex
        (Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 (dftFreq2D L₁ L₂ N₁ N₂ k)) A +
      Elasticity.applyMatrixComplex
        (Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0
          (dftFreq2D L₁ L₂ N₁ N₂ (-k.1, -k.2))) A‖ ≤ 2 * (C * ‖A‖) := by
    linarith [norm_add_le
      (Elasticity.applyMatrixComplex
        (Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 (dftFreq2D L₁ L₂ N₁ N₂ k)) A)
      (Elasticity.applyMatrixComplex
        (Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0
          (dftFreq2D L₁ L₂ N₁ N₂ (-k.1, -k.2))) A)]
  linarith

/-- Componentwise 2D unitary DFT of a complex `2 × 2` matrix field. -/
noncomputable def dftField2D {N₁ N₂ : ℕ}
    (τ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℂ) :
    Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℂ :=
  fun k ↦ Matrix.of fun i j ↦ (Matrix.unitaryDFT2D N₁ N₂ *ᵥ (fun p ↦ τ p i j)) k

/-- Definitional expansion of `PaperLib.NumericalAnalysis.dftField2D`. -/
theorem dftField2D_def {N₁ N₂ : ℕ}
    (τ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℂ) :
    dftField2D τ =
      fun k ↦ Matrix.of fun i j ↦ (Matrix.unitaryDFT2D N₁ N₂ *ᵥ (fun p ↦ τ p i j)) k := by rfl

@[simp, grind =]
theorem dftField2D_apply {N₁ N₂ : ℕ}
    (τ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℂ) (k : Fin N₁ × Fin N₂) (i j : Fin 2) :
    dftField2D τ k i j = (Matrix.unitaryDFT2D N₁ N₂ *ᵥ (fun p ↦ τ p i j)) k := by rfl

/-- Componentwise inverse 2D unitary DFT of a complex `2 × 2` matrix field. -/
noncomputable def idftField2D {N₁ N₂ : ℕ}
    (τHat : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℂ) :
    Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℂ :=
  fun p ↦ Matrix.of fun i j ↦ ((Matrix.unitaryDFT2D N₁ N₂)ᴴ *ᵥ (fun k ↦ τHat k i j)) p

/-- Definitional expansion of `PaperLib.NumericalAnalysis.idftField2D`. -/
theorem idftField2D_def {N₁ N₂ : ℕ}
    (τHat : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℂ) :
    idftField2D τHat =
      fun p ↦ Matrix.of fun i j ↦
        ((Matrix.unitaryDFT2D N₁ N₂)ᴴ *ᵥ (fun k ↦ τHat k i j)) p := by rfl

@[simp, grind =]
theorem idftField2D_apply {N₁ N₂ : ℕ}
    (τHat : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℂ) (p : Fin N₁ × Fin N₂) (i j : Fin 2) :
    idftField2D τHat p i j = ((Matrix.unitaryDFT2D N₁ N₂)ᴴ *ᵥ (fun k ↦ τHat k i j)) p := by rfl

@[simp, grind =]
theorem idftField2D_dftField2D {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (τ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℂ) :
    idftField2D (dftField2D τ) = τ := by
  ext p i j
  simp [idftField2D_apply, dftField2D_apply]

@[simp, grind =]
theorem dftField2D_idftField2D {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (τHat : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℂ) :
    dftField2D (idftField2D τHat) = τHat := by
  ext k i j
  simp [dftField2D_apply, idftField2D_apply]

/-- Parseval identity for `dftField2D`:
`fieldNormSqComplex (dftField2D τ) = fieldNormSqComplex τ`. -/
theorem fieldNormSqComplex_dftField2D {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (τ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℂ) :
    fieldNormSqComplex (dftField2D τ) = fieldNormSqComplex τ := by
  rw [fieldNormSqComplex_eq_sum_entries, fieldNormSqComplex_eq_sum_entries]
  have hswap : ∀ f : Fin N₁ × Fin N₂ → Fin 2 → Fin 2 → ℝ,
      ∑ p : Fin N₁ × Fin N₂, ∑ i : Fin 2, ∑ j : Fin 2, f p i j =
        ∑ i : Fin 2, ∑ j : Fin 2, ∑ p : Fin N₁ × Fin N₂, f p i j := fun f ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hswap, hswap]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact Matrix.sum_norm_sq_unitaryDFT2D_mulVec N₁ N₂ (fun p ↦ τ p i j)

/-- Parseval identity for `idftField2D`:
`fieldNormSqComplex (idftField2D τHat) = fieldNormSqComplex τHat`. -/
theorem fieldNormSqComplex_idftField2D {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (τHat : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℂ) :
    fieldNormSqComplex (idftField2D τHat) = fieldNormSqComplex τHat := by
  conv_rhs => rw [← dftField2D_idftField2D τHat]
  exact (fieldNormSqComplex_dftField2D (idftField2D τHat)).symm

/-- Complex discrete 2D periodic Green operator `Γ₀ * τ`: takes the 2D unitary DFT of `τ`,
contracts each mode `k` with `greenSymbolDFT2D`, and transforms back via `idftField2D`. -/
noncomputable def discreteGreenOp2DComplex (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    (τ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℂ) :
    Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℂ :=
  idftField2D fun k ↦
    Elasticity.applyMatrixComplex (greenSymbolDFT2D L₁ L₂ lam0 mu0 N₁ N₂ k) (dftField2D τ k)

/-- Definitional expansion of `PaperLib.NumericalAnalysis.discreteGreenOp2DComplex`. -/
theorem discreteGreenOp2DComplex_def (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    (τ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℂ) :
    discreteGreenOp2DComplex L₁ L₂ lam0 mu0 τ =
      idftField2D fun k ↦
        Elasticity.applyMatrixComplex (greenSymbolDFT2D L₁ L₂ lam0 mu0 N₁ N₂ k)
          (dftField2D τ k) := by rfl

/-- Real discrete 2D periodic Green operator `Γ₀ * τ` taking the real part of
`discreteGreenOp2DComplex` applied to the complexification of a real matrix field `τ`. -/
noncomputable def discreteGreenOp2D (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    (τ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ :=
  fun p ↦ Matrix.of fun i j ↦
    (discreteGreenOp2DComplex L₁ L₂ lam0 mu0 (fun q ↦ (τ q).map Complex.ofReal) p i j).re

/-- Definitional expansion of `PaperLib.NumericalAnalysis.discreteGreenOp2D`. -/
theorem discreteGreenOp2D_def (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    (τ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    discreteGreenOp2D L₁ L₂ lam0 mu0 τ =
      fun p ↦ Matrix.of fun i j ↦
        (discreteGreenOp2DComplex L₁ L₂ lam0 mu0
          (fun q ↦ (τ q).map Complex.ofReal) p i j).re := by rfl

@[simp, grind =]
theorem discreteGreenOp2D_apply (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    (τ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) (p : Fin N₁ × Fin N₂) (i j : Fin 2) :
    discreteGreenOp2D L₁ L₂ lam0 mu0 τ p i j =
      (discreteGreenOp2DComplex L₁ L₂ lam0 mu0
        (fun q ↦ (τ q).map Complex.ofReal) p i j).re := by rfl

private lemma idft_hermitian_im_eq_zero {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (xHat : Fin N₁ × Fin N₂ → ℂ) (hsym : ∀ k : Fin N₁ × Fin N₂, star (xHat k) = xHat (-k.1, -k.2))
    (p : Fin N₁ × Fin N₂) :
    (((Matrix.unitaryDFT2D N₁ N₂)ᴴ *ᵥ xHat) p).im = 0 := by
  set y := (Matrix.unitaryDFT2D N₁ N₂)ᴴ *ᵥ xHat
  have hy_star : star (y p) = y p := by
    simp only [y, Matrix.mulVec, dotProduct, star_sum, star_mul']
    have hbij : ∑ k : Fin N₁ × Fin N₂,
          star ((Matrix.unitaryDFT2D N₁ N₂)ᴴ p k) * star (xHat k) =
        ∑ k : Fin N₁ × Fin N₂,
          star ((Matrix.unitaryDFT2D N₁ N₂)ᴴ p (-k.1, -k.2)) * star (xHat (-k.1, -k.2)) :=
      (Fintype.sum_equiv (Equiv.neg (Fin N₁ × Fin N₂)) _ _ fun ⟨_, _⟩ ↦ rfl).symm
    rw [hbij]
    refine Finset.sum_congr rfl fun ⟨k1, k2⟩ _ ↦ ?_
    have hx : star (xHat (-k1, -k2)) = xHat (k1, k2) := by
      have h := hsym (-k1, -k2)
      simpa only [neg_neg] using h
    have hF : star ((Matrix.unitaryDFT2D N₁ N₂)ᴴ p (-k1, -k2)) =
        (Matrix.unitaryDFT2D N₁ N₂)ᴴ p (k1, k2) := by
      have hid := Matrix.star_unitaryDFT2D_mulVec_real N₁ N₂
        (fun q ↦ if q = p then (1 : ℝ) else 0) (k1, k2)
      have hval : ∀ m : Fin N₁ × Fin N₂,
          (Matrix.unitaryDFT2D N₁ N₂ *ᵥ (fun q ↦ if q = p then (1 : ℂ) else 0)) m =
            Matrix.unitaryDFT2D N₁ N₂ m p := fun m ↦ by
        simp [Matrix.mulVec, dotProduct]
      have hfun : (fun q ↦ ((if q = p then (1 : ℝ) else 0 : ℝ) : ℂ)) =
          (fun q ↦ if q = p then (1 : ℂ) else 0) := by
        ext q; split_ifs <;> simp
      rw [hfun, hval, hval] at hid
      change star ((Matrix.unitaryDFT2D N₁ N₂)ᴴ p (-k1, -k2)) =
        (Matrix.unitaryDFT2D N₁ N₂)ᴴ p (k1, k2)
      rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, star_star]
      exact hid.symm
    rw [hx, hF]
  have him : (star (y p)).im = (y p).im := congrArg Complex.im hy_star
  rw [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Reality preservation: when `τ` is a real `2 × 2` matrix field, `discreteGreenOp2DComplex`
has identically zero imaginary part at every grid point and entry. -/
theorem discreteGreenOp2DComplex_real_im_eq_zero (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    [NeZero N₁] [NeZero N₂] (τ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ)
    (p : Fin N₁ × Fin N₂) (i j : Fin 2) :
    (discreteGreenOp2DComplex L₁ L₂ lam0 mu0 (fun q ↦ (τ q).map Complex.ofReal) p i j).im = 0 := by
  rw [discreteGreenOp2DComplex_def, idftField2D_apply]
  refine idft_hermitian_im_eq_zero _ (fun k ↦ ?_) p
  simp only [Elasticity.applyMatrixComplex_apply, star_sum, star_mul', Complex.star_def,
    Complex.conj_ofReal, greenSymbolDFT2D_neg]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  simp only [dftField2D_apply, Matrix.map_apply]
  simpa only [Complex.star_def] using
    Matrix.star_unitaryDFT2D_mulVec_real N₁ N₂ (fun q ↦ τ q a b) k

/-- Exact compatibility of `discreteGreenOp2D` with `discreteGreenOp2DComplex`:
complexifying the output of `discreteGreenOp2D` recovers `discreteGreenOp2DComplex` on real
inputs. -/
theorem discreteGreenOp2DComplex_ofReal (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    [NeZero N₁] [NeZero N₂] (τ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ)
    (p : Fin N₁ × Fin N₂) :
    (discreteGreenOp2D L₁ L₂ lam0 mu0 τ p).map Complex.ofReal =
      discreteGreenOp2DComplex L₁ L₂ lam0 mu0 (fun q ↦ (τ q).map Complex.ofReal) p := by
  ext i j
  rw [Matrix.map_apply, discreteGreenOp2D_apply]
  apply Complex.ext
  · simp
  · simpa using (discreteGreenOp2DComplex_real_im_eq_zero L₁ L₂ lam0 mu0 τ p i j).symm

/-- `discreteGreenOp2D` produces pointwise symmetric `2 × 2` strain matrices. -/
theorem discreteGreenOp2D_isSymm (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    (τ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) (p : Fin N₁ × Fin N₂) :
    (discreteGreenOp2D L₁ L₂ lam0 mu0 τ p).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, discreteGreenOp2D_apply, discreteGreenOp2DComplex_def,
    idftField2D_apply, Matrix.mulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg Complex.re (congrArg _ ?_)
  simp only [Elasticity.applyMatrixComplex_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [(Elasticity.hasMinorSymm_iff.mp (hasMinorSymm_greenSymbolDFT2D L₁ L₂ lam0 mu0 N₁ N₂ k)
    i j a b).1]

/-- Spatial average of `discreteGreenOp2D` is identically zero because `greenSymbolDFT2D`
vanishes at the DC frequency `(0, 0)`. -/
theorem fieldMean_discreteGreenOp2D (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (τ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    fieldMean (discreteGreenOp2D L₁ L₂ lam0 mu0 τ) = 0 := by
  have hsum_c : ∀ i j : Fin 2,
      ∑ p : Fin N₁ × Fin N₂,
        discreteGreenOp2DComplex L₁ L₂ lam0 mu0 (fun q ↦ (τ q).map Complex.ofReal) p i j = 0 := by
    intro i j
    set xHat : Fin N₁ × Fin N₂ → ℂ := fun k ↦
      Elasticity.applyMatrixComplex (greenSymbolDFT2D L₁ L₂ lam0 mu0 N₁ N₂ k)
        (dftField2D (fun q ↦ (τ q).map Complex.ofReal) k) i j
    have hzero : xHat (0, 0) = 0 := by simp [xHat, greenSymbolDFT2D_zero]
    have h0 : ∀ p : Fin N₁ × Fin N₂,
        Matrix.unitaryDFT2D N₁ N₂ (0, 0) p = (Real.sqrt ((N₁ * N₂ : ℕ) : ℝ) : ℂ)⁻¹ := by
      intro p
      rw [Matrix.unitaryDFT2D_apply, Matrix.unitaryDFT1D_apply, Matrix.unitaryDFT1D_apply]
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, mul_zero, zero_mul,
        zero_div, neg_zero, Complex.exp_zero, mul_one]
      rw [← mul_inv, ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg N₁), Nat.cast_mul]
    have hcol : ∀ k : Fin N₁ × Fin N₂,
        (∑ p : Fin N₁ × Fin N₂, (Matrix.unitaryDFT2D N₁ N₂)ᴴ p k) =
          (Real.sqrt ((N₁ * N₂ : ℕ) : ℝ) : ℂ) *
            (1 : Matrix (Fin N₁ × Fin N₂) (Fin N₁ × Fin N₂) ℂ) (0, 0) k := by
      intro k
      have hrow : ∀ p : Fin N₁ × Fin N₂,
          (Matrix.unitaryDFT2D N₁ N₂)ᴴ p k =
            (Real.sqrt ((N₁ * N₂ : ℕ) : ℝ) : ℂ) *
              (Matrix.unitaryDFT2D N₁ N₂ (0, 0) p * (Matrix.unitaryDFT2D N₁ N₂)ᴴ p k) := fun p ↦ by
        rw [h0 p, ← mul_assoc, mul_inv_cancel₀ (by
          have hpos : (0 : ℝ) < Real.sqrt ((N₁ * N₂ : ℕ) : ℝ) :=
            Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos N₁) (NeZero.pos N₂)))
          exact_mod_cast hpos.ne'), one_mul]
      calc ∑ p : Fin N₁ × Fin N₂, (Matrix.unitaryDFT2D N₁ N₂)ᴴ p k
          = ∑ p : Fin N₁ × Fin N₂, (Real.sqrt ((N₁ * N₂ : ℕ) : ℝ) : ℂ) *
              (Matrix.unitaryDFT2D N₁ N₂ (0, 0) p * (Matrix.unitaryDFT2D N₁ N₂)ᴴ p k) :=
            Finset.sum_congr rfl fun p _ ↦ hrow p
        _ = (Real.sqrt ((N₁ * N₂ : ℕ) : ℝ) : ℂ) *
              ∑ p : Fin N₁ × Fin N₂,
                Matrix.unitaryDFT2D N₁ N₂ (0, 0) p * (Matrix.unitaryDFT2D N₁ N₂)ᴴ p k :=
            (Finset.mul_sum _ _ _).symm
        _ = (Real.sqrt ((N₁ * N₂ : ℕ) : ℝ) : ℂ) *
              (1 : Matrix (Fin N₁ × Fin N₂) (Fin N₁ × Fin N₂) ℂ) (0, 0) k := by
            congr 1
            simpa only [Matrix.mul_apply] using
              congrFun (congrFun (Matrix.unitaryDFT2D_mul_conjTranspose N₁ N₂) (0, 0)) k
    calc ∑ p : Fin N₁ × Fin N₂,
          discreteGreenOp2DComplex L₁ L₂ lam0 mu0 (fun q ↦ (τ q).map Complex.ofReal) p i j
        = ∑ p : Fin N₁ × Fin N₂, ∑ k : Fin N₁ × Fin N₂,
            (Matrix.unitaryDFT2D N₁ N₂)ᴴ p k * xHat k := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [discreteGreenOp2DComplex_def, idftField2D_apply, Matrix.mulVec, dotProduct,
            xHat]
      _ = ∑ k : Fin N₁ × Fin N₂, (∑ p : Fin N₁ × Fin N₂, (Matrix.unitaryDFT2D N₁ N₂)ᴴ p k) *
            xHat k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ k : Fin N₁ × Fin N₂,
            ((Real.sqrt ((N₁ * N₂ : ℕ) : ℝ) : ℂ) *
              (1 : Matrix (Fin N₁ × Fin N₂) (Fin N₁ × Fin N₂) ℂ) (0, 0) k) * xHat k :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hcol k]
      _ = (Real.sqrt ((N₁ * N₂ : ℕ) : ℝ) : ℂ) * xHat (0, 0) := by
          rw [Finset.sum_eq_single ((0, 0) : Fin N₁ × Fin N₂)]
          · simp only [Matrix.one_apply, ↓reduceIte, mul_one]
          · intro k _ hk; simp only [Matrix.one_apply, Ne.symm hk, ↓reduceIte, mul_zero, zero_mul]
          · intro h00; exact absurd (Finset.mem_univ ((0, 0) : Fin N₁ × Fin N₂)) h00
      _ = 0 := by rw [hzero, mul_zero]
  ext i j
  rw [fieldMean_def, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  have hsum0 : (∑ p : Fin N₁ × Fin N₂, discreteGreenOp2D L₁ L₂ lam0 mu0 τ p) i j = 0 := by
    rw [Matrix.sum_apply]
    simp_rw [discreteGreenOp2D_apply]
    rw [← Complex.re_sum, hsum_c i j, Complex.zero_re]
  rw [hsum0, mul_zero]

/-- Sharp uniform Frobenius $L^2$ norm bound for the discrete periodic Green operator:
for `0 < lam0 + mu0` and `0 < mu0`,
`fieldNormSq (discreteGreenOp2D L₁ L₂ lam0 mu0 τ) ≤
  (max (2 * mu0)⁻¹ (lam0 + 2 * mu0)⁻¹) ^ 2 * fieldNormSq τ`. -/
theorem discreteGreenOp2D_norm_sq_le (L₁ L₂ : ℝ) {lam0 mu0 : ℝ} (hk : 0 < lam0 + mu0)
    (hmu : 0 < mu0) {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (τ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    fieldNormSq (discreteGreenOp2D L₁ L₂ lam0 mu0 τ) ≤
      (max (2 * mu0)⁻¹ (lam0 + 2 * mu0)⁻¹) ^ 2 * fieldNormSq τ := by
  set C : ℝ := max (2 * mu0)⁻¹ (lam0 + 2 * mu0)⁻¹
  have hLHS : fieldNormSq (discreteGreenOp2D L₁ L₂ lam0 mu0 τ) =
      fieldNormSqComplex
        (discreteGreenOp2DComplex L₁ L₂ lam0 mu0 (fun q ↦ (τ q).map Complex.ofReal)) := by
    rw [fieldNormSq_eq_sum_entries, fieldNormSqComplex_eq_sum_entries]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← discreteGreenOp2DComplex_ofReal, Matrix.map_apply, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hRHS : fieldNormSq τ =
      fieldNormSqComplex (fun q ↦ (τ q).map Complex.ofReal) := by
    rw [fieldNormSq_eq_sum_entries, fieldNormSqComplex_eq_sum_entries]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hLHS, hRHS, discreteGreenOp2DComplex_def, fieldNormSqComplex_idftField2D,
    ← fieldNormSqComplex_dftField2D (fun q ↦ (τ q).map Complex.ofReal)]
  simp only [fieldNormSqComplex_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hle := frobenius_norm_applyMatrixComplex_greenSymbolDFT2D_le L₁ L₂ hk hmu N₁ N₂ k
    (dftField2D (fun q ↦ (τ q).map Complex.ofReal) k)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rwa [mul_pow] at hsq

/-- Exact Fourier-symbol compatibility/projection identity:
`Γ̂₀(ξ) : C₀ : Γ̂₀(ξ) = Γ̂₀(ξ)` for `C₀ = hooke2D lam0 mu0`, `mu0 ≠ 0`, `lam0 + 2 * mu0 ≠ 0`. -/
theorem greenSymbol_comp_hooke2D_greenSymbol {lam0 mu0 : ℝ} (hmu : mu0 ≠ 0)
    (hden : lam0 + 2 * mu0 ≠ 0) (ξ : Fin 2 → ℝ) :
    Elasticity.tensorComp
        (Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ)
        (Elasticity.tensorComp (hooke2D lam0 mu0)
          (Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ)) =
      Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ := by
  by_cases hξ : ξ = 0
  · subst hξ
    funext i j k l
    simp [Elasticity.tensorComp_apply]
  have hr : dotProduct ξ ξ ≠ 0 := by
    rcases Function.ne_iff.mp hξ with ⟨i, hi⟩
    exact (lt_of_lt_of_le (mul_self_pos.mpr hi)
      (Finset.single_le_sum (fun r _ ↦ mul_self_nonneg (ξ r)) (Finset.mem_univ i))).ne'
  have hact : ∀ A : Matrix (Fin 2) (Fin 2) ℝ,
      Elasticity.applyMatrix (Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ)
        (Elasticity.applyMatrix (hooke2D lam0 mu0)
          (Elasticity.applyMatrix (Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ) A)) =
      Elasticity.applyMatrix (Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ) A := by
    intro A
    set G := Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ
    have hminor : Elasticity.HasMinorSymm G := Elasticity.hasMinorSymm_greenSymbol _ _ _
    have hsym : (Elasticity.applyMatrix G A).IsSymm :=
      Elasticity.isSymm_applyMatrix_of_hasMinorSymm hminor A
    have hsymA : (Matrix.infinitesimalStrain A).IsSymm := Matrix.isSymm_infinitesimalStrain A
    have hGA_eq : Elasticity.applyMatrix G A =
        Elasticity.applyMatrix G (Matrix.infinitesimalStrain A) :=
      (Elasticity.applyMatrix_infinitesimalStrain_of_hasMinorSymm hminor A).symm
    have hCG : Elasticity.applyMatrix (hooke2D lam0 mu0) (Elasticity.applyMatrix G A) =
        (lam0 * (Elasticity.applyMatrix G A).trace) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (2 * mu0) • Elasticity.applyMatrix G A :=
      applyMatrix_hooke2D_of_isSymm lam0 mu0 hsym
    have hG_entry : ∀ a b : Fin 2,
        Elasticity.applyMatrix G A a b =
          (2 * Elasticity.greenAlpha0 mu0 / dotProduct ξ ξ) *
            (ξ a * (Matrix.infinitesimalStrain A).mulVec ξ b +
              ξ b * (Matrix.infinitesimalStrain A).mulVec ξ a) +
          (Elasticity.greenBeta0 2 (lam0 + mu0) mu0 / dotProduct ξ ξ ^ 2) *
            dotProduct ξ ((Matrix.infinitesimalStrain A).mulVec ξ) * (ξ a * ξ b) := by
      intro a b
      rw [hGA_eq]
      exact Elasticity.applyMatrix_greenSymbol_of_isSymm (lam0 + mu0) mu0 ξ hsymA a b
    have halpha : Elasticity.greenAlpha0 mu0 = 1 / (4 * mu0) := by
      rw [Elasticity.greenAlpha0_def, one_div]
    have hbeta : Elasticity.greenBeta0 2 (lam0 + mu0) mu0 =
        -((lam0 + mu0) / (mu0 * (lam0 + 2 * mu0))) := by
      rw [Elasticity.greenBeta0_def]
      norm_num
      field_simp [hmu, hden]
      ring
    have hsq : dotProduct ξ ξ = ξ 0 * ξ 0 + ξ 1 * ξ 1 := by simp [dotProduct, Fin.sum_univ_two]
    have hsq2 : dotProduct ξ ξ = ξ 0 ^ 2 + ξ 1 ^ 2 := by rw [hsq, sq, sq]
    have hr2 : ξ 0 ^ 2 + ξ 1 ^ 2 ≠ 0 := by rw [← hsq2]; exact hr
    set m0 := (Matrix.infinitesimalStrain A).mulVec ξ 0
    set m1 := (Matrix.infinitesimalStrain A).mulVec ξ 1
    have hdot : dotProduct ξ ((Matrix.infinitesimalStrain A).mulVec ξ) = ξ 0 * m0 + ξ 1 * m1 := by
      simp [dotProduct, Fin.sum_univ_two, m0, m1]
    have hG_trace : (Elasticity.applyMatrix G A).trace =
        (lam0 + 2 * mu0)⁻¹ * ((ξ 0 * m0 + ξ 1 * m1) / dotProduct ξ ξ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
      rw [hG_entry 0 0, hG_entry 1 1, hdot, halpha, hbeta]
      change (2 * (1 / (4 * mu0)) / dotProduct ξ ξ * (ξ 0 * m0 + ξ 0 * m0) +
          -((lam0 + mu0) / (mu0 * (lam0 + 2 * mu0))) / dotProduct ξ ξ ^ 2 *
            (ξ 0 * m0 + ξ 1 * m1) * (ξ 0 * ξ 0)) +
        (2 * (1 / (4 * mu0)) / dotProduct ξ ξ * (ξ 1 * m1 + ξ 1 * m1) +
          -((lam0 + mu0) / (mu0 * (lam0 + 2 * mu0))) / dotProduct ξ ξ ^ 2 *
            (ξ 0 * m0 + ξ 1 * m1) * (ξ 1 * ξ 1)) =
        (lam0 + 2 * mu0)⁻¹ * ((ξ 0 * m0 + ξ 1 * m1) / dotProduct ξ ξ)
      rw [hsq2]
      field_simp [hmu, hden, hr2]
      ring
    have hG_mulVec : ∀ i : Fin 2,
        (Elasticity.applyMatrix G A).mulVec ξ i =
          (2 * mu0)⁻¹ * (Matrix.infinitesimalStrain A).mulVec ξ i +
            ((lam0 + 2 * mu0)⁻¹ - (2 * mu0)⁻¹) *
              ((ξ 0 * m0 + ξ 1 * m1) / dotProduct ξ ξ) * ξ i := by
      intro i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hG_entry i 0, hG_entry i 1, hdot, halpha,
        hbeta, hsq2]
      fin_cases i
      · change (2 * (1 / (4 * mu0)) / (ξ 0 ^ 2 + ξ 1 ^ 2) * (ξ 0 * m0 + ξ 0 * m0) +
            -((lam0 + mu0) / (mu0 * (lam0 + 2 * mu0))) / (ξ 0 ^ 2 + ξ 1 ^ 2) ^ 2 *
              (ξ 0 * m0 + ξ 1 * m1) * (ξ 0 * ξ 0)) * ξ 0 +
          (2 * (1 / (4 * mu0)) / (ξ 0 ^ 2 + ξ 1 ^ 2) * (ξ 0 * m1 + ξ 1 * m0) +
            -((lam0 + mu0) / (mu0 * (lam0 + 2 * mu0))) / (ξ 0 ^ 2 + ξ 1 ^ 2) ^ 2 *
              (ξ 0 * m0 + ξ 1 * m1) * (ξ 0 * ξ 1)) * ξ 1 =
          (2 * mu0)⁻¹ * m0 + ((lam0 + 2 * mu0)⁻¹ - (2 * mu0)⁻¹) *
            ((ξ 0 * m0 + ξ 1 * m1) / (ξ 0 ^ 2 + ξ 1 ^ 2)) * ξ 0
        field_simp [hmu, hden, hr2]
        ring
      · change (2 * (1 / (4 * mu0)) / (ξ 0 ^ 2 + ξ 1 ^ 2) * (ξ 1 * m0 + ξ 0 * m1) +
            -((lam0 + mu0) / (mu0 * (lam0 + 2 * mu0))) / (ξ 0 ^ 2 + ξ 1 ^ 2) ^ 2 *
              (ξ 0 * m0 + ξ 1 * m1) * (ξ 1 * ξ 0)) * ξ 0 +
          (2 * (1 / (4 * mu0)) / (ξ 0 ^ 2 + ξ 1 ^ 2) * (ξ 1 * m1 + ξ 1 * m1) +
            -((lam0 + mu0) / (mu0 * (lam0 + 2 * mu0))) / (ξ 0 ^ 2 + ξ 1 ^ 2) ^ 2 *
              (ξ 0 * m0 + ξ 1 * m1) * (ξ 1 * ξ 1)) * ξ 1 =
          (2 * mu0)⁻¹ * m1 + ((lam0 + 2 * mu0)⁻¹ - (2 * mu0)⁻¹) *
            ((ξ 0 * m0 + ξ 1 * m1) / (ξ 0 ^ 2 + ξ 1 ^ 2)) * ξ 1
        field_simp [hmu, hden, hr2]
        ring
    have hG_one : Elasticity.applyMatrix G (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        ((lam0 + 2 * mu0)⁻¹ / dotProduct ξ ξ) • Elasticity.psiVec ξ := by
      ext i j
      rw [Elasticity.applyMatrix_greenSymbol_of_isSymm (lam0 + mu0) mu0 ξ Matrix.isSymm_one i j,
        halpha, hbeta]
      simp only [Matrix.smul_apply, smul_eq_mul, Elasticity.psiVec_apply, Matrix.one_mulVec]
      field_simp [hmu, hden, hr]; ring
    have hG_self : Elasticity.applyMatrix G (Elasticity.applyMatrix G A) =
        (2 * mu0)⁻¹ • Elasticity.applyMatrix G A +
          ((lam0 + 2 * mu0)⁻¹ * ((lam0 + 2 * mu0)⁻¹ - (2 * mu0)⁻¹) *
            ((ξ 0 * m0 + ξ 1 * m1) / dotProduct ξ ξ) /
            dotProduct ξ ξ) • Elasticity.psiVec ξ := by
      ext i j
      rw [Elasticity.applyMatrix_greenSymbol_of_isSymm (lam0 + mu0) mu0 ξ hsym i j, halpha, hbeta]
      have hd_mv : dotProduct ξ ((Elasticity.applyMatrix G A).mulVec ξ) =
          (lam0 + 2 * mu0)⁻¹ * (ξ 0 * m0 + ξ 1 * m1) := by
        simp only [dotProduct, Fin.sum_univ_two, hG_mulVec 0, hG_mulVec 1]
        have hstep : ξ 0 * ((2 * mu0)⁻¹ * m0 +
              ((lam0 + 2 * mu0)⁻¹ - (2 * mu0)⁻¹) *
                ((ξ 0 * m0 + ξ 1 * m1) / (ξ 0 * ξ 0 + ξ 1 * ξ 1)) * ξ 0) +
            ξ 1 * ((2 * mu0)⁻¹ * m1 +
              ((lam0 + 2 * mu0)⁻¹ - (2 * mu0)⁻¹) *
                ((ξ 0 * m0 + ξ 1 * m1) / (ξ 0 * ξ 0 + ξ 1 * ξ 1)) * ξ 1) =
            (2 * mu0)⁻¹ * (ξ 0 * m0 + ξ 1 * m1) +
              ((lam0 + 2 * mu0)⁻¹ - (2 * mu0)⁻¹) *
                ((ξ 0 * m0 + ξ 1 * m1) / (ξ 0 * ξ 0 + ξ 1 * ξ 1)) *
                (ξ 0 * ξ 0 + ξ 1 * ξ 1) := by ring
        change ξ 0 * ((2 * mu0)⁻¹ * m0 + _) + ξ 1 * ((2 * mu0)⁻¹ * m1 + _) = _
        rw [hstep]
        have hr1 : ξ 0 * ξ 0 + ξ 1 * ξ 1 ≠ 0 := by rw [← hsq]; exact hr
        field_simp [hmu, hden, hr1]; ring
      rw [hd_mv, hG_mulVec i, hG_mulVec j]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Elasticity.psiVec_apply]
      rw [hG_entry i j, hdot, halpha, hbeta]
      field_simp [hmu, hden, hr]; ring
    rw [hCG, Elasticity.applyMatrix_add_right, Elasticity.applyMatrix_smul_right,
      Elasticity.applyMatrix_smul_right, hG_one, hG_self]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Elasticity.psiVec_apply]
    rw [hG_trace, hG_entry i j, hdot, halpha, hbeta]
    field_simp [hmu, hden, hr]; ring
  funext j k l m
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ if a = l ∧ b = m then 1 else 0
  have hE := congrFun (congrFun (hact E) j) k
  have hL : Elasticity.applyMatrix
      (Elasticity.tensorComp (Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ)
        (Elasticity.tensorComp (hooke2D lam0 mu0)
          (Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ))) E j k =
      Elasticity.tensorComp (Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ)
        (Elasticity.tensorComp (hooke2D lam0 mu0)
          (Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ)) j k l m := by
    simp only [Elasticity.applyMatrix_apply, Fin.sum_univ_two, E, Matrix.of_apply]
    fin_cases l <;> fin_cases m <;> simp
  have hR : Elasticity.applyMatrix (Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ) E j k =
      Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ j k l m := by
    simp only [Elasticity.applyMatrix_apply, Fin.sum_univ_two, E, Matrix.of_apply]
    fin_cases l <;> fin_cases m <;> simp
  have hcomp : Elasticity.applyMatrix (Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ)
      (Elasticity.applyMatrix (hooke2D lam0 mu0)
        (Elasticity.applyMatrix (Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ) E)) =
      Elasticity.applyMatrix
        (Elasticity.tensorComp (Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ)
          (Elasticity.tensorComp (hooke2D lam0 mu0)
            (Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ))) E := by
    ext a b
    simp only [Elasticity.applyMatrix_apply, Elasticity.tensorComp_apply, Fin.sum_univ_two]
    ring
  rw [← hL, ← hcomp, hE, hR]

/-- Idempotence of the discrete Green–Hooke projector `Γ₀ * (C₀ : Γ₀ * τ) = Γ₀ * τ` on all
grids where every mode is non-Nyquist or doubly Nyquist (e.g., odd grids, or grids where
`greenSymbolDFT2D` matches `greenSymbol` directly). -/
theorem discreteGreenOp2D_hooke2D_idemp (L₁ L₂ : ℝ) {lam0 mu0 : ℝ} (hmu : mu0 ≠ 0)
    (hden : lam0 + 2 * mu0 ≠ 0) {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hN : Odd N₁ ∧ Odd N₂) (τ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    discreteGreenOp2D L₁ L₂ lam0 mu0
        (fun p ↦ Elasticity.applyMatrix (hooke2D lam0 mu0)
          (discreteGreenOp2D L₁ L₂ lam0 mu0 τ p)) =
      discreteGreenOp2D L₁ L₂ lam0 mu0 τ := by
  have hnonnyq : ∀ k : Fin N₁ × Fin N₂,
      greenSymbolDFT2D L₁ L₂ lam0 mu0 N₁ N₂ k =
        Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 (dftFreq2D L₁ L₂ N₁ N₂ k) := fun k ↦ by
    refine greenSymbolDFT2D_eq_greenSymbol L₁ L₂ lam0 mu0 (Or.inl ⟨?_, ?_⟩)
    · rcases hN.1 with ⟨m, hm⟩; omega
    · rcases hN.2 with ⟨m, hm⟩; omega
  have hcomp_c : ∀ C : Elasticity.FourthOrderTensor (Fin 2),
      ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      ∀ B : Elasticity.FourthOrderTensor (Fin 2),
      Elasticity.applyMatrixComplex B (Elasticity.applyMatrixComplex C A) =
        Elasticity.applyMatrixComplex (Elasticity.tensorComp B C) A := fun C A B ↦ by
    ext i j
    simp only [Elasticity.applyMatrixComplex_apply, Elasticity.tensorComp_apply, Fin.sum_univ_two,
      Complex.ofReal_add, Complex.ofReal_mul]
    have hsum : ∑ k : Fin 2, ∑ l : Fin 2,
          (↑(B i j k l) : ℂ) * ∑ a : Fin 2, ∑ b : Fin 2, (↑(C k l a b) : ℂ) * A a b =
        ∑ a : Fin 2, ∑ b : Fin 2,
          ((∑ k : Fin 2, ∑ l : Fin 2, (↑(B i j k l) : ℂ) * (↑(C k l a b) : ℂ)) * A a b) := by
      simp only [Fin.sum_univ_two]; ring
    simpa only [Fin.sum_univ_two] using hsum
  have hC_map : dftField2D (fun p ↦ (Elasticity.applyMatrix (hooke2D lam0 mu0)
      (discreteGreenOp2D L₁ L₂ lam0 mu0 τ p)).map Complex.ofReal) =
      fun k ↦ Elasticity.applyMatrixComplex (hooke2D lam0 mu0)
        (Elasticity.applyMatrixComplex (greenSymbolDFT2D L₁ L₂ lam0 mu0 N₁ N₂ k)
          (dftField2D (fun q ↦ (τ q).map Complex.ofReal) k)) := by
    have hpt : (fun p ↦ (Elasticity.applyMatrix (hooke2D lam0 mu0)
        (discreteGreenOp2D L₁ L₂ lam0 mu0 τ p)).map Complex.ofReal) =
        fun p ↦ Elasticity.applyMatrixComplex (hooke2D lam0 mu0)
          (discreteGreenOp2DComplex L₁ L₂ lam0 mu0 (fun q ↦ (τ q).map Complex.ofReal) p) := by
      ext p i j
      rw [Matrix.map_apply, ← discreteGreenOp2DComplex_ofReal]
      simp [Elasticity.applyMatrix_apply, Elasticity.applyMatrixComplex_apply]
    rw [hpt]
    have hdft_lin : dftField2D (fun p ↦ Elasticity.applyMatrixComplex (hooke2D lam0 mu0)
        (discreteGreenOp2DComplex L₁ L₂ lam0 mu0 (fun q ↦ (τ q).map Complex.ofReal) p)) =
        fun k ↦ Elasticity.applyMatrixComplex (hooke2D lam0 mu0)
          (dftField2D (discreteGreenOp2DComplex L₁ L₂ lam0 mu0
            (fun q ↦ (τ q).map Complex.ofReal)) k) := by
      ext k i j
      simp only [dftField2D_apply, Elasticity.applyMatrixComplex_apply, Matrix.mulVec, dotProduct]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hdft_lin, discreteGreenOp2DComplex_def, dftField2D_idftField2D]
  ext p i j
  simp only [discreteGreenOp2D_apply, discreteGreenOp2DComplex_def]
  congr 2
  rw [hC_map]
  ext k a b
  dsimp only
  rw [hcomp_c, hcomp_c, hnonnyq k]
  have hcomp_assoc : ∀ A B C : Elasticity.FourthOrderTensor (Fin 2),
      Elasticity.tensorComp (Elasticity.tensorComp A B) C =
        Elasticity.tensorComp A (Elasticity.tensorComp B C) := fun A B C ↦ by
    funext w x y z
    simp only [Elasticity.tensorComp_apply, Fin.sum_univ_two]; ring
  rw [hcomp_assoc, greenSymbol_comp_hooke2D_greenSymbol hmu hden]

end DiscreteGreenOperator

/-! ### 4. Mixed-Nyquist Asymmetry of Raw DFT Symbols -/

section MixedNyquistAsymmetry

/-- On a `2 × 2` grid, every index `k : Fin 2 × Fin 2` satisfies `-k = k`, so the raw DFT symbol
is automatically negation-symmetric:
`Elasticity.greenSymbol κ₀ μ₀ (dftFreq2D L₁ L₂ 2 2 (-k.1, -k.2)) =
 Elasticity.greenSymbol κ₀ μ₀ (dftFreq2D L₁ L₂ 2 2 k)`. -/
theorem greenSymbol_dftFreq2D_neg_finTwo (L₁ L₂ κ₀ μ₀ : ℝ) (k : Fin 2 × Fin 2) :
    Elasticity.greenSymbol (d := 2) κ₀ μ₀ (dftFreq2D L₁ L₂ 2 2 (-k.1, -k.2)) =
      Elasticity.greenSymbol (d := 2) κ₀ μ₀ (dftFreq2D L₁ L₂ 2 2 k) := by
  rcases k with ⟨k1, k2⟩
  have hk1 : -k1 = k1 := by fin_cases k1 <;> rfl
  have hk2 : -k2 = k2 := by fin_cases k2 <;> rfl
  rw [hk1, hk2]

private lemma greenSymbol2D_shear_sum {lam0 mu0 : ℝ} (hmu : mu0 ≠ 0) (hden : lam0 + 2 * mu0 ≠ 0)
    {ξ : Fin 2 → ℝ} (hξ : ξ ≠ 0) :
    Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ 0 0 0 1 +
        Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ 1 1 0 1 =
      (ξ 0 * ξ 1) / ((lam0 + 2 * mu0) * dotProduct ξ ξ) := by
  have hr : dotProduct ξ ξ ≠ 0 := by
    rcases Function.ne_iff.mp hξ with ⟨i, hi⟩
    exact (lt_of_lt_of_le (mul_self_pos.mpr hi)
      (Finset.single_le_sum (fun r _ ↦ mul_self_nonneg (ξ r)) (Finset.mem_univ i))).ne'
  have hsq : ξ 0 * ξ 0 + ξ 1 * ξ 1 = dotProduct ξ ξ := by
    simp [dotProduct, Fin.sum_univ_two]
  rw [greenSymbol2D_eq_lame_formula hmu hden hξ 0 0 0 1,
    greenSymbol2D_eq_lame_formula hmu hden hξ 1 1 0 1]
  simp only [Matrix.one_apply, Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte,
    one_mul, zero_mul, add_zero, zero_add]
  set r := dotProduct ξ ξ
  have hsum_num :
      (1 / (4 * mu0 * r) * (ξ 1 * ξ 0 + ξ 0 * ξ 1) -
          (lam0 + mu0) / (mu0 * (lam0 + 2 * mu0)) * (ξ 0 * ξ 0 * ξ 0 * ξ 1 / r ^ 2)) +
        (1 / (4 * mu0 * r) * (ξ 0 * ξ 1 + ξ 0 * ξ 1) -
          (lam0 + mu0) / (mu0 * (lam0 + 2 * mu0)) * (ξ 1 * ξ 1 * ξ 0 * ξ 1 / r ^ 2)) =
      (ξ 0 * ξ 1) / (mu0 * r) -
        ((lam0 + mu0) / (mu0 * (lam0 + 2 * mu0))) *
          ((ξ 0 * ξ 1 * (ξ 0 * ξ 0 + ξ 1 * ξ 1)) / r ^ 2) := by
    ring
  rw [hsum_num, hsq]
  have hr2 : r ^ 2 = r * r := sq r
  rw [hr2, mul_div_mul_right _ _ hr]
  have hcoeff :
      (ξ 0 * ξ 1) / (mu0 * r) -
        ((lam0 + mu0) / (mu0 * (lam0 + 2 * mu0))) * ((ξ 0 * ξ 1) / r) =
      ((lam0 + 2 * mu0) - (lam0 + mu0)) / (mu0 * (lam0 + 2 * mu0)) * ((ξ 0 * ξ 1) / r) := by
    have h1 : (ξ 0 * ξ 1) / (mu0 * r) =
        ((lam0 + 2 * mu0) / (mu0 * (lam0 + 2 * mu0))) * ((ξ 0 * ξ 1) / r) := by
      rw [div_mul_cancel_right₀ hden]; ring
    rw [h1, ← sub_mul, div_sub_div_same]
  have hcoeff2 : ((lam0 + 2 * mu0) - (lam0 + mu0)) / (mu0 * (lam0 + 2 * mu0)) =
      1 / (lam0 + 2 * mu0) := by
    have hdiff : (lam0 + 2 * mu0) - (lam0 + mu0) = mu0 := by ring
    rw [hdiff, mul_comm mu0, div_mul_cancel_right₀ hmu, one_div]
  rw [hcoeff, hcoeff2, div_mul_div_comm, one_mul]

/-- General mixed-Nyquist asymmetry of the raw unsymmetrized 2D Lamé DFT Green symbol:
whenever one axis is at its Nyquist mode (`2 * k.1.val = N₁`) while the other axis has a
non-zero, non-Nyquist frequency (`k.2 ≠ 0` and `2 * k.2.val ≠ N₂`), or symmetrically with the
axes swapped, and the physical parameters satisfy `L₁, L₂ ≠ 0`, `mu0 ≠ 0`, and
`lam0 + 2 * mu0 ≠ 0`, the raw DFT symbol at `(-k.1, -k.2)` differs from that at `k`.
Specifically, the sum of the two shear cross-entries `(0, 0, 0, 1)` and `(1, 1, 0, 1)` of `Γ̂₀(ξ)`
equals `ξ₁ * ξ₂ / ((lam0 + 2 * mu0) * (ξ₁ ^ 2 + ξ₂ ^ 2)) ≠ 0`, which changes sign
under `ξ₂ ↦ -ξ₂` or `ξ₁ ↦ -ξ₁`. -/
theorem greenSymbol_dftFreq2D_mixed_nyquist_ne {L₁ L₂ lam0 mu0 : ℝ}
    (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) (hmu : mu0 ≠ 0) (hden : lam0 + 2 * mu0 ≠ 0)
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] {k : Fin N₁ × Fin N₂}
    (hmix : (2 * k.1.val = N₁ ∧ k.2 ≠ 0 ∧ 2 * k.2.val ≠ N₂) ∨
      (k.1 ≠ 0 ∧ 2 * k.1.val ≠ N₁ ∧ 2 * k.2.val = N₂)) :
    Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0
        (dftFreq2D L₁ L₂ N₁ N₂ (-k.1, -k.2)) ≠
      Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0
        (dftFreq2D L₁ L₂ N₁ N₂ k) := by
  set ξ := dftFreq2D L₁ L₂ N₁ N₂ k
  have hξ0 : ξ 0 ≠ 0 := by
    have hk1 : k.1 ≠ 0 := by
      rcases hmix with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      · intro h0; rw [h0] at h1; simp at h1; exact NeZero.ne N₁ h1.symm
      · exact h1
    simpa [ξ, dftFreq2D_apply_zero] using
      (dftFreq1D_eq_zero_iff hL₁ N₁ k.1).not.mpr hk1
  have hξ1 : ξ 1 ≠ 0 := by
    have hk2 : k.2 ≠ 0 := by
      rcases hmix with ⟨_, h2, _⟩ | ⟨_, _, h2⟩
      · exact h2
      · intro h0; rw [h0] at h2; simp at h2; exact NeZero.ne N₂ h2.symm
    simpa [ξ, dftFreq2D_apply_one] using
      (dftFreq1D_eq_zero_iff hL₂ N₂ k.2).not.mpr hk2
  have hξ_ne : ξ ≠ 0 := fun h ↦ hξ0 (by simp [h])
  have hr_pos : 0 < dotProduct ξ ξ := by
    rw [dotProduct, Fin.sum_univ_two]
    have h00 : 0 < ξ 0 * ξ 0 := mul_self_pos.mpr hξ0
    have h11 : 0 ≤ ξ 1 * ξ 1 := mul_self_nonneg (ξ 1)
    linarith
  have hr_ne : dotProduct ξ ξ ≠ 0 := hr_pos.ne'
  have hη : dftFreq2D L₁ L₂ N₁ N₂ (-k.1, -k.2) = ![ξ 0, -ξ 1] ∨
      dftFreq2D L₁ L₂ N₁ N₂ (-k.1, -k.2) = ![-ξ 0, ξ 1] := by
    rcases hmix with ⟨h1, _, h2⟩ | ⟨_, h1, h2⟩
    · left
      ext i; fin_cases i
      · simp [ξ, dftFreq2D_apply_zero, neg_eq_self_of_two_mul_eq h1]
      · simp [ξ, dftFreq2D_apply_one, dftFreq1D_neg L₂ N₂ h2]
    · right
      ext i; fin_cases i
      · simp [ξ, dftFreq2D_apply_zero, dftFreq1D_neg L₁ N₁ h1]
      · simp [ξ, dftFreq2D_apply_one, neg_eq_self_of_two_mul_eq h2]
  have hsum_ξ := greenSymbol2D_shear_sum hmu hden hξ_ne
  have hneg_apply_ne : ∀ η : Fin 2 → ℝ,
      (η = ![ξ 0, -ξ 1] ∨ η = ![-ξ 0, ξ 1]) →
      Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 η 0 0 0 1 +
        Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 η 1 1 0 1 =
      -(Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ 0 0 0 1 +
          Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ 1 1 0 1) := by
    intro η hη'
    have hη_ne : η ≠ 0 := by
      rcases hη' with rfl | rfl
      · intro hz; exact hξ0 (by simpa using congrFun hz 0)
      · intro hz; exact hξ0 (by simpa using neg_eq_zero.mp (congrFun hz 0))
    have hdot_η : dotProduct η η = dotProduct ξ ξ := by
      rcases hη' with rfl | rfl <;>
        simp [dotProduct, Fin.sum_univ_two]
    have hprod_η : η 0 * η 1 = -(ξ 0 * ξ 1) := by
      rcases hη' with rfl | rfl <;> simp
    rw [greenSymbol2D_shear_sum hmu hden hη_ne, hsum_ξ, hdot_η, hprod_η, neg_div]
  have hsum_nz : Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ 0 0 0 1 +
      Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ 1 1 0 1 ≠ 0 := by
    rw [hsum_ξ]
    exact div_ne_zero (mul_ne_zero hξ0 hξ1) (mul_ne_zero hden hr_ne)
  intro heq
  have h00 : Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0
      (dftFreq2D L₁ L₂ N₁ N₂ (-k.1, -k.2)) 0 0 0 1 =
      Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ 0 0 0 1 :=
    congrFun (congrFun (congrFun (congrFun heq 0) 0) 0) 1
  have h11 : Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0
      (dftFreq2D L₁ L₂ N₁ N₂ (-k.1, -k.2)) 1 1 0 1 =
      Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ 1 1 0 1 :=
    congrFun (congrFun (congrFun (congrFun heq 1) 1) 0) 1
  have hneg_sum := hneg_apply_ne _ hη
  rw [h00, h11] at hneg_sum
  have hzero : Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ 0 0 0 1 +
      Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ 1 1 0 1 = 0 := by linarith
  exact hsum_nz hzero

/-- Existence of a mixed-Nyquist asymmetry mode on EVERY `N₁ × N₂` grid with one even axis and
the other axis of length at least `3` (e.g., `2 × 3`, `2 × 4`, or `4 × 4`), for arbitrary
non-degenerate physical parameters `L₁, L₂ ≠ 0`, `mu0 ≠ 0`, `lam0 + 2 * mu0 ≠ 0`. -/
theorem exists_greenSymbol_dftFreq2D_mixed_nyquist_ne {L₁ L₂ lam0 mu0 : ℝ}
    (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) (hmu : mu0 ≠ 0) (hden : lam0 + 2 * mu0 ≠ 0)
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hgrid : (2 ∣ N₁ ∧ 3 ≤ N₂) ∨ (3 ≤ N₁ ∧ 2 ∣ N₂)) :
    ∃ k : Fin N₁ × Fin N₂,
      Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0
          (dftFreq2D L₁ L₂ N₁ N₂ (-k.1, -k.2)) ≠
        Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0
          (dftFreq2D L₁ L₂ N₁ N₂ k) := by
  rcases hgrid with ⟨⟨m₁, rfl⟩, hN₂⟩ | ⟨hN₁, ⟨m₂, rfl⟩⟩
  · have hm₁ : 0 < m₁ := by have := NeZero.pos (2 * m₁); omega
    refine ⟨(⟨m₁, by omega⟩, ⟨1, by omega⟩),
      greenSymbol_dftFreq2D_mixed_nyquist_ne hL₁ hL₂ hmu hden (Or.inl ⟨by simp, ?_, ?_⟩)⟩
    · simp [Fin.ext_iff]
    · simp; omega
  · have hm₂ : 0 < m₂ := by have := NeZero.pos (2 * m₂); omega
    refine ⟨(⟨1, by omega⟩, ⟨m₂, by omega⟩),
      greenSymbol_dftFreq2D_mixed_nyquist_ne hL₁ hL₂ hmu hden (Or.inr ⟨?_, ?_, by simp⟩)⟩
    · simp [Fin.ext_iff]
    · simp; omega

end MixedNyquistAsymmetry

end PaperLib.NumericalAnalysis
