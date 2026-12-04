module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.UniformSpace.Matrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Nonnegative Matrix Spectral Radius Bounds and Resolvent Neumann Series

Reusable optimization and dynamical-systems infrastructure for entrywise nonnegative real square
matrices `A : Matrix n n ℝ` in the Perron–Frobenius spectral radius `ρ(A) < 1` regime:

1. **Real spectral radius wrapper (`PaperLib.Optimization.nonnegSpectralRadius`)**: bridges
   Mathlib's `ℝ≥0∞`-valued `spectralRadius ℂ (A.map Complex.ofReal)` to `ℝ` via `ENNReal.toReal`
   and `ENNReal.ofReal`, together with Collatz–Wielandt bounds and entrywise monotonicity.
2. **Sub-invariance characterization of `ρ(A) < 1`**:
   - `PaperLib.Optimization.spectralRadius_lt_one_of_mulVec_lt` and
     `PaperLib.Optimization.nonnegSpectralRadius_lt_one_of_mulVec_lt`: `A ≥ 0` and
     `∃ v > 0, A *ᵥ v < v` implies `ρ(A) < 1`.
   - `PaperLib.Optimization.exists_pos_mulVec_lt_of_spectralRadius_lt_one`: conversely, `A ≥ 0`
     and `ρ(A) < 1` yields `θ ∈ [0, 1)` and `w > 0` with `A *ᵥ w ≤ θ • w`.
   - `PaperLib.Optimization.spectralRadius_lt_one_iff_exists_pos_mulVec_lt`: full equivalence.
3. **Matrix powers, Neumann series, and resolvent positivity**:
   - `PaperLib.Optimization.summable_pow_apply_of_spectralRadius_lt_one` and
     `PaperLib.Optimization.tendsto_pow_apply_zero_of_spectralRadius_lt_one`: entrywise geometric
     domination `(A ^ k) i j ≤ (w i / w j) * θ ^ k`, summability, and convergence to zero.
   - `PaperLib.Optimization.isUnit_one_sub_of_spectralRadius_lt_one`,
     `PaperLib.Optimization.inv_one_sub_eq_tsum_of_spectralRadius_lt_one`, and
     `PaperLib.Optimization.inv_one_sub_nonneg_of_spectralRadius_lt_one`: invertibility of `1 - A`,
     the entrywise Neumann series `((1 - A)⁻¹) i j = ∑' k, (A ^ k) i j`, entrywise nonnegativity
     `(1 - A)⁻¹ ≥ 0`, and strict positivity `(1 - A)⁻¹ *ᵥ b > 0` for `b > 0`.
4. **Linear and affine iteration convergence**:
   - `PaperLib.Optimization.exists_geometric_bound_pow_mulVec_of_spectralRadius_lt_one` and
     `PaperLib.Optimization.tendsto_pow_mulVec_zero_of_spectralRadius_lt_one`: geometric decay of
     `A ^ k *ᵥ x₀`.
   - `PaperLib.Optimization.tendsto_affine_iterate_of_tendsto_of_spectralRadius_lt_one`: convergence
     of perturbed affine iterations `x (t + 1) = b t + A t *ᵥ x t` to `(1 - A*)⁻¹ *ᵥ b*` whenever
     `b t → b*` and `A t → A*` with `A* ≥ 0` and `ρ(A*) < 1`.

## Main definitions

- `PaperLib.Optimization.nonnegSpectralRadius`: real-valued spectral radius wrapper for a real
  square matrix.

## Main results

- `PaperLib.Optimization.nonnegSpectralRadius_def`,
  `PaperLib.Optimization.nonnegSpectralRadius_nonneg`,
  `PaperLib.Optimization.nonnegSpectralRadius_zero`,
  `PaperLib.Optimization.nonnegSpectralRadius_transpose`,
  `PaperLib.Optimization.nonnegSpectralRadius_of_isEmpty`,
  `PaperLib.Optimization.ofReal_nonnegSpectralRadius_eq`,
  `PaperLib.Optimization.spectralRadius_ne_top_of_nonneg`,
  `PaperLib.Optimization.spectralRadius_lt_iff_nonnegSpectralRadius_lt`,
  `PaperLib.Optimization.spectralRadius_lt_one_iff_nonnegSpectralRadius_lt_one`,
  `PaperLib.Optimization.spectralRadius_le_iff_nonnegSpectralRadius_le`,
  `PaperLib.Optimization.nonnegSpectralRadius_eq_of_mulVec_eq_smul`.
- `PaperLib.Optimization.spectralRadius_le_of_mulVec_le_smul`,
  `PaperLib.Optimization.nonnegSpectralRadius_le_of_mulVec_le_smul`,
  `PaperLib.Optimization.le_nonnegSpectralRadius_of_smul_le_mulVec`,
  `PaperLib.Optimization.spectralRadius_mono_of_nonneg`,
  `PaperLib.Optimization.nonnegSpectralRadius_mono_of_nonneg`.
- `PaperLib.Optimization.spectralRadius_lt_one_of_mulVec_lt`,
  `PaperLib.Optimization.nonnegSpectralRadius_lt_one_of_mulVec_lt`,
  `PaperLib.Optimization.exists_pos_mulVec_lt_of_spectralRadius_lt_one`,
  `PaperLib.Optimization.exists_pos_mulVec_lt_of_nonnegSpectralRadius_lt_one`,
  `PaperLib.Optimization.exists_pos_mulVec_strict_lt_of_spectralRadius_lt_one`,
  `PaperLib.Optimization.spectralRadius_lt_one_iff_exists_pos_mulVec_lt`,
  `PaperLib.Optimization.nonnegSpectralRadius_lt_one_iff_exists_pos_mulVec_lt`.
- `PaperLib.Optimization.pow_nonneg_of_nonneg`, `PaperLib.Optimization.pow_mono_of_nonneg`,
  `PaperLib.Optimization.pow_mulVec_le_pow_smul_of_nonneg`,
  `PaperLib.Optimization.pow_apply_le_of_mulVec_le_smul`,
  `PaperLib.Optimization.exists_geometric_bound_pow_of_spectralRadius_lt_one`,
  `PaperLib.Optimization.summable_pow_apply_of_spectralRadius_lt_one`,
  `PaperLib.Optimization.tendsto_pow_apply_zero_of_spectralRadius_lt_one`,
  `PaperLib.Optimization.summable_pow_of_spectralRadius_lt_one`,
  `PaperLib.Optimization.tendsto_pow_zero_of_spectralRadius_lt_one`.
- `PaperLib.Optimization.isUnit_one_sub_of_spectralRadius_lt_one`,
  `PaperLib.Optimization.inv_one_sub_eq_tsum_pow_of_spectralRadius_lt_one`,
  `PaperLib.Optimization.inv_one_sub_eq_tsum_of_spectralRadius_lt_one`,
  `PaperLib.Optimization.inv_one_sub_nonneg_of_spectralRadius_lt_one`,
  `PaperLib.Optimization.one_le_inv_one_sub_apply_of_spectralRadius_lt_one`,
  `PaperLib.Optimization.inv_one_sub_mulVec_nonneg`,
  `PaperLib.Optimization.le_inv_one_sub_mulVec_of_nonneg`,
  `PaperLib.Optimization.inv_one_sub_mulVec_pos`,
  `PaperLib.Optimization.inv_one_sub_mono_of_nonneg`,
  `PaperLib.Optimization.inv_one_sub_mulVec_mono`,
  `PaperLib.Optimization.eq_inv_one_sub_mulVec_iff`.
- `PaperLib.Optimization.exists_geometric_bound_pow_mulVec_of_spectralRadius_lt_one`,
  `PaperLib.Optimization.tendsto_pow_mulVec_zero_of_spectralRadius_lt_one`,
  `PaperLib.Optimization.tendsto_affine_iterate_of_tendsto_of_spectralRadius_lt_one`,
  `PaperLib.Optimization.tendsto_affine_iterate_of_spectralRadius_lt_one`.

## References

- E. Seneta, *Non-negative Matrices and Markov Chains*, Springer, 2006.
- A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994.
  DOI: `10.1137/1.9781611971262`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013.
  DOI: `10.1017/cbo9781139020411`, ISBN `978-0-521-54823-6`.
- U. Krause, *Concave Perron–Frobenius Theory and applications*, Nonlinear Analysis (2001).
  DOI: `10.1016/s0362-546x(01)00281-4`.
- R. D. Nussbaum, *Hilbert's projective metric and iterated nonlinear maps*, Memoirs of the AMS
  (1988). DOI: `10.1090/memo/0391`.
- A. C. Thompson, *On Certain Contraction Mappings in a Partially Ordered Vector Space*, Proc. AMS
  (1963). DOI: `10.1090/s0002-9939-1963-0149237-7`.
-/

public section

open Convexity Filter Matrix Topology
open scoped ENNReal NNReal

namespace PaperLib.Optimization

/-! ### Real spectral radius wrapper and Collatz–Wielandt bounds -/

section SpectralRadiusAPI

variable {n : Type*} [Fintype n]

/-- Real-valued spectral radius of a real square matrix, defined as
`(spectralRadius ℂ (A.map Complex.ofReal)).toReal`. -/
noncomputable def nonnegSpectralRadius (A : Matrix n n ℝ) : ℝ :=
  (spectralRadius ℂ (A.map Complex.ofReal)).toReal

/-- Definitional unfolding of `PaperLib.Optimization.nonnegSpectralRadius`. -/
theorem nonnegSpectralRadius_def (A : Matrix n n ℝ) :
    nonnegSpectralRadius A = (spectralRadius ℂ (A.map Complex.ofReal)).toReal := by
  rfl

/-- `PaperLib.Optimization.nonnegSpectralRadius` is always nonnegative. -/
@[simp]
theorem nonnegSpectralRadius_nonneg (A : Matrix n n ℝ) : 0 ≤ nonnegSpectralRadius A :=
  ENNReal.toReal_nonneg

/-- The real spectral radius of the zero matrix is zero. -/
@[simp]
theorem nonnegSpectralRadius_zero : nonnegSpectralRadius (0 : Matrix n n ℝ) = 0 := by
  simp [nonnegSpectralRadius]

/-- Taking the transpose preserves `PaperLib.Optimization.nonnegSpectralRadius`. -/
@[simp]
theorem nonnegSpectralRadius_transpose (A : Matrix n n ℝ) :
    nonnegSpectralRadius Aᵀ = nonnegSpectralRadius A := by
  rw [nonnegSpectralRadius, Matrix.transpose_map, Matrix.spectralRadius_transpose,
    ← nonnegSpectralRadius]

/-- On an empty index type, `PaperLib.Optimization.nonnegSpectralRadius` vanishes. -/
theorem nonnegSpectralRadius_of_isEmpty [IsEmpty n] (A : Matrix n n ℝ) :
    nonnegSpectralRadius A = 0 := by
  simp [nonnegSpectralRadius]

/-- For an entrywise nonnegative real matrix, `ENNReal.ofReal (nonnegSpectralRadius A)` recovers
`spectralRadius ℂ (A.map Complex.ofReal)`. -/
theorem ofReal_nonnegSpectralRadius_eq {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ENNReal.ofReal (nonnegSpectralRadius A) = spectralRadius ℂ (A.map Complex.ofReal) := by
  rcases isEmpty_or_nonempty n with hempty | hne
  · simp [nonnegSpectralRadius]
  · obtain ⟨r, hr, hρ, -⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
    have hρ' : spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r := hρ
    rw [nonnegSpectralRadius, hρ', ENNReal.toReal_ofReal hr]

/-- The complex spectral radius of an entrywise nonnegative real matrix is finite. -/
theorem spectralRadius_ne_top_of_nonneg {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    spectralRadius ℂ (A.map Complex.ofReal) ≠ ⊤ := by
  rw [← ofReal_nonnegSpectralRadius_eq hA]
  exact ENNReal.ofReal_ne_top

/-- Bridge between `< ENNReal.ofReal c` and `< c` for `nonnegSpectralRadius`. -/
theorem spectralRadius_lt_iff_nonnegSpectralRadius_lt {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {c : ℝ} (hc : 0 ≤ c) :
    spectralRadius ℂ (A.map Complex.ofReal) < ENNReal.ofReal c ↔ nonnegSpectralRadius A < c := by
  rw [← ofReal_nonnegSpectralRadius_eq hA,
    ENNReal.ofReal_lt_iff_lt_toReal (nonnegSpectralRadius_nonneg A) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hc]

/-- Equivalence between `spectralRadius ℂ (A.map Complex.ofReal) < 1` and
`nonnegSpectralRadius A < 1` for an entrywise nonnegative matrix `A`. -/
theorem spectralRadius_lt_one_iff_nonnegSpectralRadius_lt_one {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    spectralRadius ℂ (A.map Complex.ofReal) < 1 ↔ nonnegSpectralRadius A < 1 := by
  simpa using spectralRadius_lt_iff_nonnegSpectralRadius_lt hA zero_le_one

/-- Bridge between `≤ ENNReal.ofReal c` and `≤ c` for `nonnegSpectralRadius`. -/
theorem spectralRadius_le_iff_nonnegSpectralRadius_le {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {c : ℝ} (hc : 0 ≤ c) :
    spectralRadius ℂ (A.map Complex.ofReal) ≤ ENNReal.ofReal c ↔ nonnegSpectralRadius A ≤ c := by
  rw [← ofReal_nonnegSpectralRadius_eq hA, ENNReal.ofReal_le_ofReal_iff hc]

/-- If an entrywise nonnegative real matrix has a strictly positive eigenvector `v` with real
eigenvalue `r`, then `nonnegSpectralRadius A = r`. -/
theorem nonnegSpectralRadius_eq_of_mulVec_eq_smul [Nonempty n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {v : n → ℝ} {r : ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A *ᵥ v = r • v) : nonnegSpectralRadius A = r := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hmul : 0 ≤ r * v i₀ := by
    simpa [hAv] using Matrix.mulVec_nonneg hA (fun i ↦ (hv i).le) i₀
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_left hmul (hv i₀)
  have hρ : spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r :=
    Matrix.spectralRadius_eq_of_mulVec_eq_smul hA hv hAv
  rw [nonnegSpectralRadius, hρ, ENNReal.toReal_ofReal hr]

/-- Upper Collatz–Wielandt bound for `spectralRadius`: if `A ≥ 0` and `A *ᵥ v ≤ r • v` for a
strictly positive vector `v`, then `spectralRadius ℂ (A.map Complex.ofReal) ≤ ENNReal.ofReal r`. -/
theorem spectralRadius_le_of_mulVec_le_smul {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {v : n → ℝ} {r : ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v ≤ r • v) :
    spectralRadius ℂ (A.map Complex.ofReal) ≤ ENNReal.ofReal r := by
  rcases isEmpty_or_nonempty n with hempty | hne
  · simp
  · obtain ⟨μ, -, hρ, y, hy, hy0, hAy⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
    have hρ' : spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal μ := hρ
    rw [hρ']
    exact ENNReal.ofReal_le_ofReal (Matrix.le_of_smul_le_mulVec hA hv hAv hy hy0 hAy.ge)

/-- Upper Collatz–Wielandt bound for `nonnegSpectralRadius`. -/
theorem nonnegSpectralRadius_le_of_mulVec_le_smul [Nonempty n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {v : n → ℝ} {r : ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v ≤ r • v) :
    nonnegSpectralRadius A ≤ r := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_left
    ((Matrix.mulVec_nonneg hA (fun i ↦ (hv i).le) i₀).trans (hAv i₀)) (hv i₀)
  exact (spectralRadius_le_iff_nonnegSpectralRadius_le hA hr).1
    (spectralRadius_le_of_mulVec_le_smul hA hv hAv)

/-- Lower Collatz–Wielandt bound for `nonnegSpectralRadius`. -/
theorem le_nonnegSpectralRadius_of_smul_le_mulVec {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {y : n → ℝ} {t : ℝ} (hy : 0 ≤ y) (hy0 : y ≠ 0) (h : t • y ≤ A *ᵥ y) :
    t ≤ nonnegSpectralRadius A := by
  have hle : ENNReal.ofReal t ≤ spectralRadius ℂ (A.map Complex.ofReal) :=
    Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hA hy hy0 h
  rw [← ofReal_nonnegSpectralRadius_eq hA] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (nonnegSpectralRadius_nonneg A)).1 hle

/-- Entrywise monotonicity of `spectralRadius` for nonnegative real matrices. -/
theorem spectralRadius_mono_of_nonneg {A B : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hAB : ∀ i j, A i j ≤ B i j) :
    spectralRadius ℂ (A.map Complex.ofReal) ≤ spectralRadius ℂ (B.map Complex.ofReal) := by
  rcases isEmpty_or_nonempty n with hempty | hne
  · simp
  · have hB : ∀ i j, 0 ≤ B i j := fun i j ↦ (hA i j).trans (hAB i j)
    obtain ⟨r, -, hρA, v, hv, hv0, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
    have hρA' : spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r := hρA
    rw [hρA']
    refine Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hB hv hv0 fun i ↦ ?_
    rw [← congrFun hAv i]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i j) (hv j)

/-- Entrywise monotonicity of `nonnegSpectralRadius` for nonnegative real matrices. -/
theorem nonnegSpectralRadius_mono_of_nonneg {A B : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hAB : ∀ i j, A i j ≤ B i j) :
    nonnegSpectralRadius A ≤ nonnegSpectralRadius B := by
  have hB : ∀ i j, 0 ≤ B i j := fun i j ↦ (hA i j).trans (hAB i j)
  exact (spectralRadius_le_iff_nonnegSpectralRadius_le hA (nonnegSpectralRadius_nonneg B)).1
    ((spectralRadius_mono_of_nonneg hA hAB).trans_eq (ofReal_nonnegSpectralRadius_eq hB).symm)

end SpectralRadiusAPI

/-! ### Characterization of `ρ(A) < 1` via strictly positive sub-invariant vectors -/

section SubInvariantCharacterization

variable {n : Type*} [Fintype n]

/-- Perturbed Perron eigenvector in the standard simplex for `A + ε J` with `ε > 0`. -/
private theorem exists_mulVec_add_const_eq_smul [Nonempty n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ w : n → ℝ,
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ A *ᵥ w + (fun _ ↦ ε) = r • w := by
  obtain ⟨r, hr, u, hu, hBu⟩ := Matrix.exists_mulVec_eq_smul_of_pos
    (A := A + Matrix.of fun _ _ ↦ ε) fun i j ↦ by
      simpa using add_pos_of_nonneg_of_pos (hA i j) hε
  have hs : 0 < ∑ i, u i := Finset.sum_pos (fun i _ ↦ hu i) Finset.univ_nonempty
  have hw1 : ∑ i, ((∑ j, u j)⁻¹ • u) i = 1 := by simp [← Finset.mul_sum, hs.ne']
  refine ⟨r, hr, (∑ j, u j)⁻¹ • u, fun i ↦ by simpa using mul_pos (inv_pos.2 hs) (hu i), hw1, ?_⟩
  have hB := congrArg ((∑ j, u j)⁻¹ • ·) hBu
  simp only [← Matrix.mulVec_smul, smul_comm _ r] at hB
  rw [← hB, Matrix.add_mulVec]
  congr 1
  ext i
  simpa [Matrix.mulVec, dotProduct, ← Finset.mul_sum] using (congrArg (ε * ·) hw1).symm

/-- If an entrywise nonnegative matrix `A` admits a strictly positive vector `v` satisfying
`(A *ᵥ v) i < v i` for all `i`, then `spectralRadius ℂ (A.map Complex.ofReal) < 1`. -/
theorem spectralRadius_lt_one_of_mulVec_lt {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hv : ∃ v : n → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (A *ᵥ v) i < v i) :
    spectralRadius ℂ (A.map Complex.ofReal) < 1 := by
  rcases isEmpty_or_nonempty n with hempty | hne
  · simp
  · obtain ⟨v, hvpos, hvlt⟩ := hv
    set θ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (A *ᵥ v) i / v i)
    have hθ_lt : θ < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun i _ ↦
      (div_lt_one (hvpos i)).2 (hvlt i)
    have hAv : A *ᵥ v ≤ θ • v := fun i ↦ (div_le_iff₀ (hvpos i)).1
      (Finset.le_sup' (fun j ↦ (A *ᵥ v) j / v j) (Finset.mem_univ i))
    exact (spectralRadius_le_of_mulVec_le_smul hA hvpos hAv).trans_lt
      (ENNReal.ofReal_lt_one.2 hθ_lt)

/-- If an entrywise nonnegative matrix `A` admits a strictly positive vector `v` satisfying
`(A *ᵥ v) i < v i` for all `i`, then `nonnegSpectralRadius A < 1`. -/
theorem nonnegSpectralRadius_lt_one_of_mulVec_lt {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hv : ∃ v : n → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (A *ᵥ v) i < v i) :
    nonnegSpectralRadius A < 1 :=
  (spectralRadius_lt_one_iff_nonnegSpectralRadius_lt_one hA).1
    (spectralRadius_lt_one_of_mulVec_lt hA hv)

/-- Conversely, if `A ≥ 0` and `spectralRadius ℂ (A.map Complex.ofReal) < 1`, then there exist
`θ ∈ [0, 1)` and a strictly positive vector `w` such that `A *ᵥ w ≤ θ • w`. -/
theorem exists_pos_mulVec_lt_of_spectralRadius_lt_one {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : spectralRadius ℂ (A.map Complex.ofReal) < 1) :
    ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∃ w : n → ℝ, (∀ i, 0 < w i) ∧ A *ᵥ w ≤ θ • w := by
  rcases isEmpty_or_nonempty n with hempty | hne
  · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, isEmptyElim, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩
  · set ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
    have hε (m : ℕ) : 0 < ε m := by positivity
    choose r hrpos w hwpos hw1 heq using fun m ↦ exists_mulVec_add_const_eq_smul hA (hε m)
    set S : Set (n → ℝ) := Set.range fun s : StdSimplex ℝ n ↦ ⇑s.weights
    have hmem (x : n → ℝ) : x ∈ S ↔ 0 ≤ x ∧ ∑ i, x i = 1 := by
      simp [S, StdSimplex.range_toFun_comp_weights, Pi.le_def]
    have hS : IsCompact S :=
      isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ n).continuous
    obtain ⟨v, hvS, φ, hφ, hv⟩ :=
      hS.tendsto_subseq fun m ↦ (hmem (w m)).2 ⟨fun i ↦ (hwpos m i).le, hw1 m⟩
    obtain ⟨hv0, hv1⟩ := (hmem v).1 hvS
    have hvne : v ≠ 0 := by rintro rfl; simp at hv1
    have hεφ : Tendsto (ε ∘ φ) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    have hr_eq (m : ℕ) : r m = ∑ i, (A *ᵥ w m) i + Fintype.card n * ε m := by
      have h := congrArg (fun u : n → ℝ ↦ ∑ i, u i) (heq m)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hw1 m, mul_one] at h
      exact h.symm
    have hcont : Continuous fun u : n → ℝ ↦ A *ᵥ u := continuous_const.matrix_mulVec continuous_id
    have hAw : Tendsto (fun m ↦ A *ᵥ w (φ m)) atTop (𝓝 (A *ᵥ v)) := (hcont.tendsto v).comp hv
    set R : ℝ := ∑ i, (A *ᵥ v) i
    have hrφ : Tendsto (r ∘ φ) atTop (𝓝 R) := by
      have hsum : Continuous fun u : n → ℝ ↦ ∑ i, (A *ᵥ u) i :=
        continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp hcont
      have h := ((hsum.tendsto v).comp hv).add (hεφ.const_mul (Fintype.card n : ℝ))
      rw [mul_zero, add_zero] at h
      exact h.congr fun m ↦ (hr_eq (φ m)).symm
    have hAv_eq : A *ᵥ v = R • v := by
      have hL : Tendsto (fun m ↦ A *ᵥ w (φ m) + fun _ ↦ ε (φ m)) atTop
          (𝓝 (A *ᵥ v + fun _ ↦ 0)) := hAw.add (tendsto_pi_nhds.2 fun _ ↦ hεφ)
      have hR : Tendsto (fun m ↦ r (φ m) • w (φ m)) atTop (𝓝 (R • v)) := hrφ.smul hv
      rw [funext fun m ↦ heq (φ m)] at hL
      have h := tendsto_nhds_unique hL hR
      rwa [← Pi.zero_def, add_zero] at h
    have hR_le : ENNReal.ofReal R ≤ spectralRadius ℂ (A.map Complex.ofReal) :=
      Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hA hv0 hvne hAv_eq.ge
    have hR_lt : R < 1 := ENNReal.ofReal_lt_one.1 (hR_le.trans_lt hρ)
    obtain ⟨M, hM⟩ := (hrφ.eventually (Iio_mem_nhds hR_lt)).exists
    refine ⟨r (φ M), ⟨(hrpos (φ M)).le, hM⟩, w (φ M), hwpos (φ M), ?_⟩
    rw [← heq (φ M)]
    exact le_add_of_nonneg_right fun _ ↦ (hε (φ M)).le

/-- Real-spectral-radius form of
`PaperLib.Optimization.exists_pos_mulVec_lt_of_spectralRadius_lt_one`. -/
theorem exists_pos_mulVec_lt_of_nonnegSpectralRadius_lt_one {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hρ : nonnegSpectralRadius A < 1) :
    ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∃ w : n → ℝ, (∀ i, 0 < w i) ∧ A *ᵥ w ≤ θ • w :=
  exists_pos_mulVec_lt_of_spectralRadius_lt_one hA
    ((spectralRadius_lt_one_iff_nonnegSpectralRadius_lt_one hA).2 hρ)

/-- Strict entrywise sub-invariance `∀ i, (A *ᵥ w) i < w i` when `A ≥ 0` and `ρ(A) < 1`. -/
theorem exists_pos_mulVec_strict_lt_of_spectralRadius_lt_one {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hρ : spectralRadius ℂ (A.map Complex.ofReal) < 1) :
    ∃ w : n → ℝ, (∀ i, 0 < w i) ∧ ∀ i, (A *ᵥ w) i < w i := by
  obtain ⟨θ, ⟨_, hθ1⟩, w, hwpos, hAw⟩ := exists_pos_mulVec_lt_of_spectralRadius_lt_one hA hρ
  exact ⟨w, hwpos, fun i ↦ (hAw i).trans_lt (by simpa using mul_lt_mul_of_pos_right hθ1 (hwpos i))⟩

/-- Complete characterization of `spectralRadius ℂ (A.map Complex.ofReal) < 1` for nonnegative
matrices via existence of a strictly positive sub-invariant vector `A *ᵥ w < w`. -/
theorem spectralRadius_lt_one_iff_exists_pos_mulVec_lt {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    spectralRadius ℂ (A.map Complex.ofReal) < 1 ↔
      ∃ w : n → ℝ, (∀ i, 0 < w i) ∧ ∀ i, (A *ᵥ w) i < w i :=
  ⟨exists_pos_mulVec_strict_lt_of_spectralRadius_lt_one hA, spectralRadius_lt_one_of_mulVec_lt hA⟩

/-- Complete characterization of `nonnegSpectralRadius A < 1` for nonnegative matrices via
existence of a strictly positive sub-invariant vector `A *ᵥ w < w`. -/
theorem nonnegSpectralRadius_lt_one_iff_exists_pos_mulVec_lt {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    nonnegSpectralRadius A < 1 ↔ ∃ w : n → ℝ, (∀ i, 0 < w i) ∧ ∀ i, (A *ᵥ w) i < w i :=
  ⟨fun h ↦ exists_pos_mulVec_strict_lt_of_spectralRadius_lt_one hA
      ((spectralRadius_lt_one_iff_nonnegSpectralRadius_lt_one hA).2 h),
    nonnegSpectralRadius_lt_one_of_mulVec_lt hA⟩

end SubInvariantCharacterization

/-! ### Matrix powers, geometric bounds, and summability -/

section MatrixPowers

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- All natural-number powers of an entrywise nonnegative matrix are entrywise nonnegative. -/
theorem pow_nonneg_of_nonneg {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) (i j : n) :
    0 ≤ (A ^ k) i j := by
  induction k generalizing i j with
  | zero => by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hA i l) (ih l j)

/-- Entrywise monotonicity of natural-number powers for nonnegative matrices. -/
theorem pow_mono_of_nonneg {A B : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hAB : ∀ i j, A i j ≤ B i j) (k : ℕ) (i j : n) :
    (A ^ k) i j ≤ (B ^ k) i j := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_le_sum fun l _ ↦
      mul_le_mul (hAB i l) (ih l j) (pow_nonneg_of_nonneg hA k l j) ((hA i l).trans (hAB i l))

/-- Sub-invariance `A *ᵥ w ≤ θ • w` iterates to `(A ^ k) *ᵥ w ≤ θ ^ k • w` for `A ≥ 0` and
`θ ≥ 0`. -/
theorem pow_mulVec_le_pow_smul_of_nonneg {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {w : n → ℝ} {θ : ℝ} (hθ : 0 ≤ θ) (hAw : A *ᵥ w ≤ θ • w) (k : ℕ) :
    (A ^ k) *ᵥ w ≤ θ ^ k • w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc A *ᵥ ((A ^ k) *ᵥ w) ≤ A *ᵥ (θ ^ k • w) := Matrix.mulVec_mono hA ih
      _ = θ ^ k • (A *ᵥ w) := Matrix.mulVec_smul A (θ ^ k) w
      _ ≤ θ ^ k • (θ • w) := smul_le_smul_of_nonneg_left hAw (pow_nonneg hθ k)
      _ = θ ^ (k + 1) • w := by rw [smul_smul, ← pow_succ]

/-- Entrywise geometric upper bound `(A ^ k) i j ≤ (w i / w j) * θ ^ k` from `A *ᵥ w ≤ θ • w`. -/
theorem pow_apply_le_of_mulVec_le_smul {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {w : n → ℝ} {θ : ℝ} (hw : ∀ i, 0 < w i) (hθ : 0 ≤ θ) (hAw : A *ᵥ w ≤ θ • w)
    (k : ℕ) (i j : n) :
    (A ^ k) i j ≤ (w i / w j) * θ ^ k := by
  have hle : (A ^ k) i j * w j ≤ θ ^ k * w i :=
    (Finset.single_le_sum (fun l _ ↦ mul_nonneg (pow_nonneg_of_nonneg hA k i l) (hw l).le)
      (Finset.mem_univ j)).trans (pow_mulVec_le_pow_smul_of_nonneg hA hθ hAw k i)
  rw [div_mul_eq_mul_div, le_div_iff₀ (hw j), mul_comm (w i)]
  exact hle

/-- Existence of a common geometric domination bound `(A ^ k) i j ≤ (w i / w j) * θ ^ k` with
`θ ∈ [0, 1)` and `w > 0` whenever `A ≥ 0` and `spectralRadius ℂ (A.map Complex.ofReal) < 1`. -/
theorem exists_geometric_bound_pow_of_spectralRadius_lt_one {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hρ : spectralRadius ℂ (A.map Complex.ofReal) < 1) :
    ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∃ w : n → ℝ,
      (∀ i, 0 < w i) ∧ ∀ (k : ℕ) (i j : n), (A ^ k) i j ≤ (w i / w j) * θ ^ k := by
  obtain ⟨θ, hθ, w, hwpos, hAw⟩ := exists_pos_mulVec_lt_of_spectralRadius_lt_one hA hρ
  exact ⟨θ, hθ, w, hwpos, fun k i j ↦ pow_apply_le_of_mulVec_le_smul hA hwpos hθ.1 hAw k i j⟩

/-- Entrywise summability of `∑' k, (A ^ k) i j` for an entrywise nonnegative matrix `A` with
`spectralRadius ℂ (A.map Complex.ofReal) < 1`. -/
theorem summable_pow_apply_of_spectralRadius_lt_one {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : spectralRadius ℂ (A.map Complex.ofReal) < 1) (i j : n) :
    Summable (fun k : ℕ ↦ (A ^ k) i j) := by
  obtain ⟨θ, hθ, w, _, hbound⟩ := exists_geometric_bound_pow_of_spectralRadius_lt_one hA hρ
  exact Summable.of_nonneg_of_le (fun k ↦ pow_nonneg_of_nonneg hA k i j)
    (fun k ↦ hbound k i j) ((summable_geometric_of_lt_one hθ.1 hθ.2).mul_left (w i / w j))

/-- Entrywise convergence `(A ^ k) i j → 0` as `k → ∞` when `A ≥ 0` and `ρ(A) < 1`. -/
theorem tendsto_pow_apply_zero_of_spectralRadius_lt_one {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : spectralRadius ℂ (A.map Complex.ofReal) < 1) (i j : n) :
    Tendsto (fun k : ℕ ↦ (A ^ k) i j) atTop (𝓝 0) :=
  (summable_pow_apply_of_spectralRadius_lt_one hA hρ i j).tendsto_atTop_zero

/-- Matrix-valued summability of the Neumann series `∑' k : ℕ, A ^ k` when `A ≥ 0` and
`ρ(A) < 1`. -/
theorem summable_pow_of_spectralRadius_lt_one {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : spectralRadius ℂ (A.map Complex.ofReal) < 1) :
    Summable (fun k : ℕ ↦ A ^ k) :=
  Pi.summable.2 fun i ↦ Pi.summable.2 fun j ↦
    summable_pow_apply_of_spectralRadius_lt_one hA hρ i j

/-- Matrix-valued convergence `A ^ k → 0` as `k → ∞` when `A ≥ 0` and `ρ(A) < 1`. -/
theorem tendsto_pow_zero_of_spectralRadius_lt_one {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : spectralRadius ℂ (A.map Complex.ofReal) < 1) :
    Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0) :=
  (summable_pow_of_spectralRadius_lt_one hA hρ).tendsto_atTop_zero

end MatrixPowers

/-! ### Resolvent invertibility, Neumann series, and entrywise positivity -/

section ResolventNeumann

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `A` is entrywise nonnegative and `spectralRadius ℂ (A.map Complex.ofReal) < 1`, then
`1 - A` is a unit in `Matrix n n ℝ`. -/
theorem isUnit_one_sub_of_spectralRadius_lt_one {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : spectralRadius ℂ (A.map Complex.ofReal) < 1) :
    IsUnit ((1 : Matrix n n ℝ) - A) := by
  have hsum := summable_pow_of_spectralRadius_lt_one hA hρ
  exact ⟨⟨1 - A, ∑' k : ℕ, A ^ k, hsum.one_sub_mul_tsum_pow, hsum.tsum_pow_mul_one_sub⟩, rfl⟩

/-- Matrix Neumann series identity `((1 : Matrix n n ℝ) - A)⁻¹ = ∑' k : ℕ, A ^ k` for `A ≥ 0`
with `spectralRadius ℂ (A.map Complex.ofReal) < 1`. -/
theorem inv_one_sub_eq_tsum_pow_of_spectralRadius_lt_one {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : spectralRadius ℂ (A.map Complex.ofReal) < 1) :
    ((1 : Matrix n n ℝ) - A)⁻¹ = ∑' k : ℕ, A ^ k := by
  have hsum := summable_pow_of_spectralRadius_lt_one hA hρ
  let u : (Matrix n n ℝ)ˣ :=
    ⟨1 - A, ∑' k : ℕ, A ^ k, hsum.one_sub_mul_tsum_pow, hsum.tsum_pow_mul_one_sub⟩
  change (↑u : Matrix n n ℝ)⁻¹ = ∑' k : ℕ, A ^ k
  rw [← Matrix.coe_units_inv u]
  rfl

/-- Entrywise Neumann series identity `((1 : Matrix n n ℝ) - A)⁻¹ i j = ∑' k : ℕ, (A ^ k) i j`
for an entrywise nonnegative matrix `A` with `spectralRadius ℂ (A.map Complex.ofReal) < 1`. -/
theorem inv_one_sub_eq_tsum_of_spectralRadius_lt_one {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : spectralRadius ℂ (A.map Complex.ofReal) < 1) (i j : n) :
    ((1 : Matrix n n ℝ) - A)⁻¹ i j = ∑' k : ℕ, (A ^ k) i j := by
  have hsum := summable_pow_of_spectralRadius_lt_one hA hρ
  let evalIJ : Matrix n n ℝ →+ ℝ :=
    { toFun := fun M ↦ M i j, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  rw [inv_one_sub_eq_tsum_pow_of_spectralRadius_lt_one hA hρ]
  exact (hsum.hasSum.map evalIJ (continuous_apply_apply i j)).tsum_eq.symm

/-- Entrywise nonnegativity of the resolvent inverse `(1 - A)⁻¹` when `A ≥ 0` and `ρ(A) < 1`. -/
theorem inv_one_sub_nonneg_of_spectralRadius_lt_one {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : spectralRadius ℂ (A.map Complex.ofReal) < 1) (i j : n) :
    0 ≤ ((1 : Matrix n n ℝ) - A)⁻¹ i j := by
  rw [inv_one_sub_eq_tsum_of_spectralRadius_lt_one hA hρ i j]
  exact tsum_nonneg fun k ↦ pow_nonneg_of_nonneg hA k i j

/-- Entrywise lower bound `(1 : Matrix n n ℝ) i j ≤ ((1 : Matrix n n ℝ) - A)⁻¹ i j` from the
zeroth term of the Neumann series. -/
theorem one_le_inv_one_sub_apply_of_spectralRadius_lt_one {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hρ : spectralRadius ℂ (A.map Complex.ofReal) < 1) (i j : n) :
    (1 : Matrix n n ℝ) i j ≤ ((1 : Matrix n n ℝ) - A)⁻¹ i j := by
  rw [inv_one_sub_eq_tsum_of_spectralRadius_lt_one hA hρ i j]
  simpa using (summable_pow_apply_of_spectralRadius_lt_one hA hρ i j).le_tsum 0
    fun k _ ↦ pow_nonneg_of_nonneg hA k i j

/-- If `A ≥ 0`, `ρ(A) < 1`, and `b ≥ 0` entrywise, then `(1 - A)⁻¹ *ᵥ b ≥ 0` entrywise. -/
theorem inv_one_sub_mulVec_nonneg {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : spectralRadius ℂ (A.map Complex.ofReal) < 1) {b : n → ℝ} (hb : ∀ i, 0 ≤ b i) (i : n) :
    0 ≤ (((1 : Matrix n n ℝ) - A)⁻¹ *ᵥ b) i :=
  Matrix.mulVec_nonneg (inv_one_sub_nonneg_of_spectralRadius_lt_one hA hρ) hb i

/-- If `A ≥ 0`, `ρ(A) < 1`, and `b ≥ 0` entrywise, then `b i ≤ ((1 - A)⁻¹ *ᵥ b) i` for every
`i`. -/
theorem le_inv_one_sub_mulVec_of_nonneg {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : spectralRadius ℂ (A.map Complex.ofReal) < 1) {b : n → ℝ} (hb : ∀ i, 0 ≤ b i) (i : n) :
    b i ≤ (((1 : Matrix n n ℝ) - A)⁻¹ *ᵥ b) i := by
  have hdiag : (1 : ℝ) ≤ ((1 : Matrix n n ℝ) - A)⁻¹ i i := by
    simpa using one_le_inv_one_sub_apply_of_spectralRadius_lt_one hA hρ i i
  calc b i = 1 * b i := (one_mul (b i)).symm
    _ ≤ ((1 : Matrix n n ℝ) - A)⁻¹ i i * b i := mul_le_mul_of_nonneg_right hdiag (hb i)
    _ ≤ ∑ j, ((1 : Matrix n n ℝ) - A)⁻¹ i j * b j := Finset.single_le_sum (fun j _ ↦
      mul_nonneg (inv_one_sub_nonneg_of_spectralRadius_lt_one hA hρ i j) (hb j))
      (Finset.mem_univ i)

/-- If `A ≥ 0`, `ρ(A) < 1`, and `b > 0` entrywise, then `(1 - A)⁻¹ *ᵥ b > 0` entrywise. -/
theorem inv_one_sub_mulVec_pos {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : spectralRadius ℂ (A.map Complex.ofReal) < 1) {b : n → ℝ} (hb : ∀ i, 0 < b i) (i : n) :
    0 < (((1 : Matrix n n ℝ) - A)⁻¹ *ᵥ b) i :=
  (hb i).trans_le (le_inv_one_sub_mulVec_of_nonneg hA hρ (fun j ↦ (hb j).le) i)

/-- Entrywise monotonicity of `(1 - A)⁻¹` with respect to `A` when `0 ≤ A ≤ B` and `ρ(B) < 1`. -/
theorem inv_one_sub_mono_of_nonneg {A B : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hAB : ∀ i j, A i j ≤ B i j) (hρB : spectralRadius ℂ (B.map Complex.ofReal) < 1) (i j : n) :
    ((1 : Matrix n n ℝ) - A)⁻¹ i j ≤ ((1 : Matrix n n ℝ) - B)⁻¹ i j := by
  have hB : ∀ p q, 0 ≤ B p q := fun p q ↦ (hA p q).trans (hAB p q)
  have hρA : spectralRadius ℂ (A.map Complex.ofReal) < 1 :=
    (spectralRadius_mono_of_nonneg hA hAB).trans_lt hρB
  rw [inv_one_sub_eq_tsum_of_spectralRadius_lt_one hA hρA i j,
    inv_one_sub_eq_tsum_of_spectralRadius_lt_one hB hρB i j]
  exact (summable_pow_apply_of_spectralRadius_lt_one hA hρA i j).tsum_le_tsum
    (fun k ↦ pow_mono_of_nonneg hA hAB k i j)
    (summable_pow_apply_of_spectralRadius_lt_one hB hρB i j)

/-- Monotonicity of `(1 - A)⁻¹ *ᵥ x` in `x` when `A ≥ 0` and `ρ(A) < 1`. -/
theorem inv_one_sub_mulVec_mono {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : spectralRadius ℂ (A.map Complex.ofReal) < 1) {x y : n → ℝ} (hxy : x ≤ y) :
    ((1 : Matrix n n ℝ) - A)⁻¹ *ᵥ x ≤ ((1 : Matrix n n ℝ) - A)⁻¹ *ᵥ y :=
  Matrix.mulVec_mono (inv_one_sub_nonneg_of_spectralRadius_lt_one hA hρ) hxy

/-- Equivalence between the affine fixed-point equation `x = A *ᵥ x + b` and
`x = (1 - A)⁻¹ *ᵥ b` when `A ≥ 0` and `ρ(A) < 1`. -/
theorem eq_inv_one_sub_mulVec_iff {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : spectralRadius ℂ (A.map Complex.ofReal) < 1) (x b : n → ℝ) :
    x = A *ᵥ x + b ↔ x = ((1 : Matrix n n ℝ) - A)⁻¹ *ᵥ b := by
  have hdet : IsUnit ((1 : Matrix n n ℝ) - A).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_one_sub_of_spectralRadius_lt_one hA hρ)
  have hsub : ((1 : Matrix n n ℝ) - A) *ᵥ x = x - A *ᵥ x := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  constructor
  · intro hx
    have hxb : ((1 : Matrix n n ℝ) - A) *ᵥ x = b := by
      calc ((1 : Matrix n n ℝ) - A) *ᵥ x = x - A *ᵥ x := hsub
        _ = (A *ᵥ x + b) - A *ᵥ x := congrArg (· - A *ᵥ x) hx
        _ = b := add_sub_cancel_left (A *ᵥ x) b
    rw [← hxb, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · intro hx
    have hxb : ((1 : Matrix n n ℝ) - A) *ᵥ x = b := by
      rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    rw [hsub, sub_eq_iff_eq_add'] at hxb
    exact hxb

end ResolventNeumann

/-! ### Convergence of powers and perturbed affine iterations -/

section IterationConvergence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Explicit uniform geometric bound `|(A ^ k *ᵥ x₀) i| ≤ C * θ ^ k` with `C ≥ 0` and
`θ ∈ [0, 1)` for `A ≥ 0` and `spectralRadius ℂ (A.map Complex.ofReal) < 1`. -/
theorem exists_geometric_bound_pow_mulVec_of_spectralRadius_lt_one {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hρ : spectralRadius ℂ (A.map Complex.ofReal) < 1) (x₀ : n → ℝ) :
    ∃ C ≥ 0, ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      ∀ (k : ℕ) (i : n), |(A ^ k *ᵥ x₀) i| ≤ C * θ ^ k := by
  obtain ⟨θ, hθ, w, hwpos, hAw⟩ := exists_pos_mulVec_lt_of_spectralRadius_lt_one hA hρ
  set M : ℝ := ∑ j : n, |x₀ j| / w j
  set W : ℝ := ∑ i : n, w i
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ div_nonneg (abs_nonneg (x₀ j)) (hwpos j).le
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ (hwpos i).le
  refine ⟨M * W, mul_nonneg hM hW, θ, hθ, fun k i ↦ ?_⟩
  have hx_le (j : n) : |x₀ j| ≤ M * w j := (div_le_iff₀ (hwpos j)).1 <|
    Finset.single_le_sum (fun l _ ↦ div_nonneg (abs_nonneg (x₀ l)) (hwpos l).le)
      (Finset.mem_univ j)
  have hwi_le : w i ≤ W := Finset.single_le_sum (fun l _ ↦ (hwpos l).le) (Finset.mem_univ i)
  calc |(A ^ k *ᵥ x₀) i|
      ≤ ∑ j, |(A ^ k) i j * x₀ j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, (A ^ k) i j * |x₀ j| := Finset.sum_congr rfl fun j _ ↦ by
      rw [abs_mul, abs_of_nonneg (pow_nonneg_of_nonneg hA k i j)]
    _ ≤ ∑ j, (A ^ k) i j * (M * w j) := Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hx_le j) (pow_nonneg_of_nonneg hA k i j)
    _ = M * ((A ^ k) *ᵥ w) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ M * (θ ^ k * w i) := mul_le_mul_of_nonneg_left
      (pow_mulVec_le_pow_smul_of_nonneg hA hθ.1 hAw k i) hM
    _ = (M * w i) * θ ^ k := by ring
    _ ≤ (M * W) * θ ^ k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwi_le hM) (pow_nonneg hθ.1 k)

/-- For any vector `x₀ : n → ℝ`, `A ^ k *ᵥ x₀ → 0` as `k → ∞` when `A ≥ 0` and `ρ(A) < 1`. -/
theorem tendsto_pow_mulVec_zero_of_spectralRadius_lt_one {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hρ : spectralRadius ℂ (A.map Complex.ofReal) < 1) (x₀ : n → ℝ) :
    Tendsto (fun k : ℕ ↦ A ^ k *ᵥ x₀) atTop (𝓝 0) := by
  have hcont : Continuous fun M : Matrix n n ℝ ↦ M *ᵥ x₀ :=
    continuous_id.matrix_mulVec continuous_const
  simpa only [Function.comp_def, Matrix.zero_mulVec] using
    (hcont.tendsto 0).comp (tendsto_pow_zero_of_spectralRadius_lt_one hA hρ)

private theorem tendsto_univ_sum_zero {ι : Type*} [Fintype ι] {f : ℕ → ι → ℝ}
    (hf : ∀ i, Tendsto (fun t ↦ f t i) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∑ i, f t i) atTop (𝓝 0) := by
  have hcont : Continuous fun u : ι → ℝ ↦ ∑ i, u i :=
    continuous_finsetSum _ fun i _ ↦ continuous_apply i
  simpa only [Function.comp_def, Pi.zero_apply, Finset.sum_const_zero] using
    (hcont.tendsto 0).comp (tendsto_pi_nhds.2 hf)

private noncomputable def weightedMax {ι : Type*} [Fintype ι] [Nonempty ι] (w z : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ |z i| / w i

private theorem weightedMax_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (z : ι → ℝ) : 0 ≤ weightedMax w z := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (div_nonneg (abs_nonneg (z i₀)) (hw i₀).le).trans
    (Finset.le_sup' (fun i ↦ |z i| / w i) (Finset.mem_univ i₀))

private theorem abs_le_weightedMax_mul {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (z : ι → ℝ) (i : ι) : |z i| ≤ weightedMax w z * w i :=
  (div_le_iff₀ (hw i)).1 (Finset.le_sup' (fun j ↦ |z j| / w j) (Finset.mem_univ i))

private theorem weightedMax_le {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {z : ι → ℝ} {c : ℝ} (hc : ∀ i, |z i| ≤ c * w i) :
    weightedMax w z ≤ c :=
  Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (div_le_iff₀ (hw i)).2 (hc i)

private theorem weightedMax_add {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (y z : ι → ℝ) :
    weightedMax w (y + z) ≤ weightedMax w y + weightedMax w z :=
  weightedMax_le hw fun i ↦ (abs_add_le (y i) (z i)).trans
    (by nlinarith [abs_le_weightedMax_mul hw y i, abs_le_weightedMax_mul hw z i])

private theorem weightedMax_mulVec_le {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (M : Matrix ι ι ℝ) (z : ι → ℝ) :
    weightedMax w (M *ᵥ z) ≤ weightedMax w (fun i ↦ ∑ j, |M i j| * w j) * weightedMax w z := by
  refine weightedMax_le hw fun i ↦ ?_
  have hnonneg : 0 ≤ ∑ j, |M i j| * w j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hw j).le
  have hrow : ∑ j, |M i j| * w j ≤ weightedMax w (fun l ↦ ∑ j, |M l j| * w j) * w i := by
    simpa [abs_of_nonneg hnonneg] using
      abs_le_weightedMax_mul hw (fun l ↦ ∑ j, |M l j| * w j) i
  calc |(M *ᵥ z) i|
      ≤ ∑ j, |M i j * z j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |M i j| * |z j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j, |M i j| * (weightedMax w z * w j) := Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (abs_le_weightedMax_mul hw z j) (abs_nonneg _)
    _ = (∑ j, |M i j| * w j) * weightedMax w z := by
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ (weightedMax w (fun l ↦ ∑ j, |M l j| * w j) * w i) * weightedMax w z :=
      mul_le_mul_of_nonneg_right hrow (weightedMax_nonneg hw z)
    _ = (weightedMax w (fun l ↦ ∑ j, |M l j| * w j) * weightedMax w z) * w i := by ring

private theorem tendsto_weightedMax_zero {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {f : ℕ → ι → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun t ↦ weightedMax w (f t)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun t ↦ ∑ i : ι, |f t i| / w i) atTop (𝓝 0) :=
    tendsto_univ_sum_zero fun i ↦ by
      simpa using (((continuous_apply i).tendsto 0).comp hf).abs.div_const (w i)
  refine squeeze_zero (fun t ↦ weightedMax_nonneg hw (f t)) (fun t ↦ ?_) hsum
  exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
    Finset.single_le_sum (f := fun l ↦ |f t l| / w l)
      (fun l _ ↦ div_nonneg (abs_nonneg (f t l)) (hw l).le) (Finset.mem_univ i)

private theorem tendsto_zero_of_le_mul_add {u d : ℕ → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hu : ∀ t, 0 ≤ u t) (T₀ : ℕ) (hrec : ∀ t ≥ T₀, u (t + 1) ≤ q * u t + d t)
    (hd : Tendsto d atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have : 0 < 1 - q := sub_pos.2 hq1
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.1 hd) (((1 - q) / 2) * ε) (by positivity)
  set T₂ : ℕ := max T₀ T₁
  have hstep : ∀ k : ℕ, u (T₂ + k) ≤ q ^ k * u T₂ + (ε / 2) * (1 - q ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hdk : d (T₂ + k) ≤ ((1 - q) / 2) * ε := by
        have hdist := hT₁ (T₂ + k) (le_trans (le_max_right T₀ T₁) (Nat.le_add_right T₂ k))
        rw [Real.dist_eq, sub_zero] at hdist
        exact (le_abs_self _).trans hdist.le
      calc u (T₂ + (k + 1)) = u ((T₂ + k) + 1) := by ring_nf
        _ ≤ q * u (T₂ + k) + d (T₂ + k) :=
          hrec (T₂ + k) (le_trans (le_max_left T₀ T₁) (Nat.le_add_right T₂ k))
        _ ≤ q * (q ^ k * u T₂ + (ε / 2) * (1 - q ^ k)) + ((1 - q) / 2) * ε :=
          add_le_add (mul_le_mul_of_nonneg_left ih hq0) hdk
        _ = q ^ (k + 1) * u T₂ + (ε / 2) * (1 - q ^ (k + 1)) := by rw [pow_succ']; ring
  have hqpow : Tendsto (fun k : ℕ ↦ q ^ k * u T₂) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (u T₂)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hqpow) (ε / 2) (half_pos hε)
  refine ⟨T₂ + K, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu t)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hqlt : q ^ (K + k) * u T₂ < ε / 2 := by
    have hdist := hK (K + k) (Nat.le_add_right K k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hq0 _) (hu T₂))] at hdist
    exact hdist
  have hrem : (ε / 2) * (1 - q ^ (K + k)) ≤ ε / 2 := by
    have h1 : 1 - q ^ (K + k) ≤ 1 := sub_le_self 1 (pow_nonneg hq0 _)
    nlinarith
  have hbound := hstep (K + k)
  rw [← add_assoc] at hbound
  linarith

/-- Convergence of perturbed affine iterations `x (t + 1) = b t + A t *ᵥ x t` to
`(1 - Astar)⁻¹ *ᵥ bstar` whenever `b t → bstar` and `A t → Astar` with `Astar ≥ 0` and
`spectralRadius ℂ (Astar.map Complex.ofReal) < 1`. -/
theorem tendsto_affine_iterate_of_tendsto_of_spectralRadius_lt_one
    {A : ℕ → Matrix n n ℝ} {Astar : Matrix n n ℝ} (hAstar : ∀ i j, 0 ≤ Astar i j)
    (hρ : spectralRadius ℂ (Astar.map Complex.ofReal) < 1)
    (hA : Tendsto A atTop (𝓝 Astar)) {b : ℕ → n → ℝ} {bstar : n → ℝ}
    (hb : Tendsto b atTop (𝓝 bstar)) {x : ℕ → n → ℝ} (hx : ∀ t, x (t + 1) = b t + A t *ᵥ x t) :
    Tendsto x atTop (𝓝 (((1 : Matrix n n ℝ) - Astar)⁻¹ *ᵥ bstar)) := by
  rcases isEmpty_or_nonempty n with hempty | hne
  · simp [Subsingleton.elim (x _) (((1 : Matrix n n ℝ) - Astar)⁻¹ *ᵥ bstar)]
  · obtain ⟨θ₀, hθ₀, w, hwpos, hAw⟩ :=
      exists_pos_mulVec_lt_of_spectralRadius_lt_one hAstar hρ
    have hAstar_norm : weightedMax w (fun i ↦ ∑ j, |Astar i j| * w j) ≤ θ₀ := by
      refine weightedMax_le hwpos fun i ↦ ?_
      have hnonneg : 0 ≤ ∑ j, |Astar i j| * w j :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hwpos j).le
      rw [abs_of_nonneg hnonneg]
      have habs : (∑ j, |Astar i j| * w j) = (Astar *ᵥ w) i :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_of_nonneg (hAstar i j)]
      exact habs ▸ hAw i
    let rowDiff : ℕ → n → ℝ := fun t i ↦ ∑ j, |A t i j - Astar i j| * w j
    have hrowDiff_tendsto : Tendsto rowDiff atTop (𝓝 0) := by
      refine tendsto_pi_nhds.2 fun i ↦ tendsto_univ_sum_zero fun j ↦ ?_
      have hij : Tendsto (fun t ↦ A t i j) atTop (𝓝 (Astar i j)) :=
        ((continuous_apply_apply i j).tendsto Astar).comp hA
      simpa using (hij.sub_const (Astar i j)).abs.mul_const (w j)
    have hη_tendsto : Tendsto (fun t ↦ weightedMax w (rowDiff t)) atTop (𝓝 0) :=
      tendsto_weightedMax_zero hwpos hrowDiff_tendsto
    set q : ℝ := (1 + θ₀) / 2
    have hq0 : 0 ≤ q := by dsimp [q]; linarith [hθ₀.1]
    have hq1 : q < 1 := by dsimp [q]; linarith [hθ₀.2]
    obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.1 hη_tendsto) ((1 - θ₀) / 2) (by linarith [hθ₀.2])
    have hcontr : ∀ t ≥ T₀, ∀ z : n → ℝ, weightedMax w (A t *ᵥ z) ≤ q * weightedMax w z := by
      intro t ht z
      have hAt_eq : A t *ᵥ z = Astar *ᵥ z + (A t - Astar) *ᵥ z := by
        ext i; simp [Matrix.mulVec, dotProduct, sub_mul]
      have hηt : weightedMax w (rowDiff t) ≤ (1 - θ₀) / 2 := by
        have hdist := hT₀ t ht
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedMax_nonneg hwpos (rowDiff t))] at hdist
        exact hdist.le
      calc weightedMax w (A t *ᵥ z)
          = weightedMax w (Astar *ᵥ z + (A t - Astar) *ᵥ z) := by rw [hAt_eq]
        _ ≤ weightedMax w (Astar *ᵥ z) + weightedMax w ((A t - Astar) *ᵥ z) :=
          weightedMax_add hwpos _ _
        _ ≤ θ₀ * weightedMax w z + weightedMax w (rowDiff t) * weightedMax w z := by
          refine add_le_add ?_ (weightedMax_mulVec_le hwpos (A t - Astar) z)
          exact (weightedMax_mulVec_le hwpos Astar z).trans
            (mul_le_mul_of_nonneg_right hAstar_norm (weightedMax_nonneg hwpos z))
        _ ≤ θ₀ * weightedMax w z + ((1 - θ₀) / 2) * weightedMax w z :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hηt (weightedMax_nonneg hwpos z))
        _ = q * weightedMax w z := by dsimp [q]; ring
    set xstar : n → ℝ := ((1 : Matrix n n ℝ) - Astar)⁻¹ *ᵥ bstar
    have hxstar_eq : xstar = Astar *ᵥ xstar + bstar :=
      (eq_inv_one_sub_mulVec_iff hAstar hρ xstar bstar).2 rfl
    set δ : ℕ → n → ℝ := fun t ↦ (b t - bstar) + (A t - Astar) *ᵥ xstar
    have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
      have hcont : Continuous fun M : Matrix n n ℝ ↦ M *ᵥ xstar :=
        continuous_id.matrix_mulVec continuous_const
      have hsub0 : Tendsto (fun t ↦ A t - Astar) atTop (𝓝 0) := by
        simpa only [sub_self] using hA.sub_const Astar
      have hA_sub : Tendsto (fun t ↦ (A t - Astar) *ᵥ xstar) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Matrix.zero_mulVec] using (hcont.tendsto 0).comp hsub0
      simpa [δ] using (hb.sub_const bstar).add hA_sub
    have hrec : ∀ t ≥ T₀,
        weightedMax w (x (t + 1) - xstar) ≤
          q * weightedMax w (x t - xstar) + weightedMax w (δ t) := by
      intro t ht
      have herr : x (t + 1) - xstar = A t *ᵥ (x t - xstar) + δ t := by
        ext i
        have hxt := congrFun (hx t) i
        have hxs := congrFun hxstar_eq i
        simp only [Pi.sub_apply, Pi.add_apply, δ, Matrix.mulVec, dotProduct,
          Matrix.sub_apply] at hxt hxs ⊢
        have hsum_eq : ∑ j, (A t i j * (x t j - xstar j) + (A t i j - Astar i j) * xstar j) =
            ∑ j, (A t i j * x t j - Astar i j * xstar j) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_eq
        linarith
      calc weightedMax w (x (t + 1) - xstar)
          = weightedMax w (A t *ᵥ (x t - xstar) + δ t) := by rw [herr]
        _ ≤ weightedMax w (A t *ᵥ (x t - xstar)) + weightedMax w (δ t) :=
          weightedMax_add hwpos _ _
        _ ≤ q * weightedMax w (x t - xstar) + weightedMax w (δ t) :=
          add_le_add (hcontr t ht (x t - xstar)) le_rfl
    have hu_tendsto : Tendsto (fun t ↦ weightedMax w (x t - xstar)) atTop (𝓝 0) :=
      tendsto_zero_of_le_mul_add hq0 hq1 (fun t ↦ weightedMax_nonneg hwpos (x t - xstar)) T₀
        hrec (tendsto_weightedMax_zero hwpos hδ_tendsto)
    refine tendsto_pi_nhds.2 fun i ↦ ?_
    have habs_tendsto : Tendsto (fun t ↦ |x t i - xstar i|) atTop (𝓝 0) := by
      refine squeeze_zero (fun t ↦ abs_nonneg _)
        (fun t ↦ abs_le_weightedMax_mul hwpos (x t - xstar) i) ?_
      simpa using hu_tendsto.mul_const (w i)
    exact tendsto_sub_nhds_zero_iff.1 ((tendsto_zero_iff_abs_tendsto_zero _).2 habs_tendsto)

/-- Convergence of the stationary affine iteration `x (t + 1) = b + A *ᵥ x t` to
`(1 - A)⁻¹ *ᵥ b` when `A ≥ 0` and `spectralRadius ℂ (A.map Complex.ofReal) < 1`. -/
theorem tendsto_affine_iterate_of_spectralRadius_lt_one {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hρ : spectralRadius ℂ (A.map Complex.ofReal) < 1) (b : n → ℝ)
    {x : ℕ → n → ℝ} (hx : ∀ t, x (t + 1) = b + A *ᵥ x t) :
    Tendsto x atTop (𝓝 (((1 : Matrix n n ℝ) - A)⁻¹ *ᵥ b)) :=
  tendsto_affine_iterate_of_tendsto_of_spectralRadius_lt_one hA hρ tendsto_const_nhds
    tendsto_const_nhds hx

end IterationConvergence

/-! ### Concrete `Fin 2` witnesses -/

section FinTwoWitnesses

/-- Concrete asymmetric entrywise positive `2 × 2` matrix with spectral radius `1 / 2` and
entrywise positive resolvent inverse `(1 - A)⁻¹`. -/
private noncomputable def asymmResolventWitnessMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 4, 1 / 2; 1 / 8, 1 / 4]

/-- `asymmResolventWitnessMatrix` is entrywise nonnegative. -/
private theorem asymmResolventWitnessMatrix_nonneg (i j : Fin 2) :
    0 ≤ asymmResolventWitnessMatrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num [asymmResolventWitnessMatrix]

/-- `asymmResolventWitnessMatrix` is asymmetric (`A ≠ Aᵀ`). -/
private theorem asymmResolventWitnessMatrix_ne_transpose :
    asymmResolventWitnessMatrix ≠ asymmResolventWitnessMatrixᵀ := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  norm_num [asymmResolventWitnessMatrix] at h01

/-- The real spectral radius of `asymmResolventWitnessMatrix` is `1 / 2`, witnessed
by the strictly positive Perron eigenvector `![2, 1]`. -/
private theorem nonnegSpectralRadius_asymmResolventWitnessMatrix :
    nonnegSpectralRadius asymmResolventWitnessMatrix = 1 / 2 := by
  refine nonnegSpectralRadius_eq_of_mulVec_eq_smul asymmResolventWitnessMatrix_nonneg
    (v := ![2, 1]) (fun i ↦ by fin_cases i <;> norm_num) ?_
  ext i
  fin_cases i <;> norm_num [asymmResolventWitnessMatrix, Matrix.mulVec, dotProduct]

/-- Exact closed form for `((1 : Matrix (Fin 2) (Fin 2) ℝ) - asymmResolventWitnessMatrix)⁻¹`. -/
private theorem inv_one_sub_asymmResolventWitnessMatrix_eq :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) - asymmResolventWitnessMatrix)⁻¹ =
      !![3 / 2, 1; 1 / 4, 3 / 2] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [asymmResolventWitnessMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- The resolvent inverse `((1 : Matrix (Fin 2) (Fin 2) ℝ) - asymmResolventWitnessMatrix)⁻¹` is
entrywise nonnegative (and strictly positive). -/
private theorem inv_one_sub_asymmResolventWitnessMatrix_nonneg (i j : Fin 2) :
    0 ≤ ((1 : Matrix (Fin 2) (Fin 2) ℝ) - asymmResolventWitnessMatrix)⁻¹ i j := by
  rw [inv_one_sub_asymmResolventWitnessMatrix_eq]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Sharpness witness at the boundary `nonnegSpectralRadius A = 1`: `1 - A` fails to be a unit. -/
private theorem exists_not_isUnit_one_sub_of_nonnegSpectralRadius_eq_one :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, 0 ≤ A i j) ∧ nonnegSpectralRadius A = 1 ∧
        ¬ IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - A) := by
  refine ⟨!![1 / 2, 1 / 2; 1 / 2, 1 / 2], fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num,
    ?_, ?_⟩
  · refine nonnegSpectralRadius_eq_of_mulVec_eq_smul
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num)
      (v := ![1, 1]) (fun i ↦ by fin_cases i <;> norm_num) ?_
    ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct]
  · rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - !![1 / 2, 1 / 2; 1 / 2, 1 / 2]).det = 0 := by
      norm_num [Matrix.det_fin_two]
    rw [hdet]
    exact not_isUnit_zero

end FinTwoWitnesses

end PaperLib.Optimization
