module

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan

import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten

/-!
# Quantum Trace Distance and Density Operator Spectral Decomposition

This module formalizes the trace distance $D(\rho, \sigma) = \frac{1}{2}\|\rho - \sigma\|_1$ on
finite-dimensional complex inner product spaces $H$, establishes its metric, unitary invariance,
and joint convexity properties, derives the exact pure-state formula
$D(|\psi\rangle\langle\psi|, |\varphi\rangle\langle\varphi|) =
\sqrt{1 - |\langle \psi, \varphi \rangle_{\mathbb{C}}|^2}$, proves the spectral rank-one convex
decomposition of density operators, and deduces the universal diameter bound $D(\rho, \sigma) \le 1$
together with sharpness for orthogonal pure states.

## Main declarations

- `QuantumInformation.traceDistance`, `QuantumInformation.traceDistance_def`: the trace distance
  $D(\rho, \sigma) = \frac{1}{2}\|\rho - \sigma\|_1$ defined via the nuclear seminorm
  `TauCeti.UnitarilyInvariantSeminorm.nuclear`.
- `QuantumInformation.traceDistance_nonneg`, `QuantumInformation.traceDistance_self`,
  `QuantumInformation.traceDistance_symm`, `QuantumInformation.traceDistance_triangle`,
  `QuantumInformation.traceDistance_eq_zero_iff`: metric axioms for `traceDistance`.
- `QuantumInformation.traceDistance_linearIsometryEquiv_conj`: invariance of `traceDistance` under
  unitary conjugation $U \circ (\cdot) \circ U^*$.
- `QuantumInformation.traceDistance_sum_le`: subadditivity / joint convexity of `traceDistance`
  under nonnegative real linear combinations.
- `QuantumInformation.traceDistance_rankOne_eq_sqrt`,
  `QuantumInformation.traceDistance_rankOne_of_inner_eq_zero`: closed-form pure-state trace
  distance $\sqrt{1 - |\langle \psi, \varphi \rangle_{\mathbb{C}}|^2}$ and unit distance for
  orthogonal unit vectors.
- `QuantumInformation.IsDensityOperator.exists_spectral_rankOne_sum`: spectral decomposition of a
  density operator $\rho$ as a convex combination of orthonormal rank-one projections.
- `QuantumInformation.IsDensityOperator.traceDistance_le_one`: universal bound
  $D(\rho, \sigma) \le 1$ for density operators.
-/

public section

open scoped InnerProductSpace ComplexOrder

namespace QuantumInformation

section PrivateHelpers

section NoFinDim

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Scaling a vector by a unimodular complex scalar $r$ ($\|r\| = 1$) leaves $|u\rangle\langle u|$
unchanged. -/
private lemma rankOne_smul_self_of_norm_eq_one {r : ℂ} (hr : ‖r‖ = 1) (u : H) :
    (InnerProductSpace.rankOne ℂ (r • u) (r • u) : H →ₗ[ℂ] H) =
      (InnerProductSpace.rankOne ℂ u u : H →ₗ[ℂ] H) := by
  have hrr : star r * r = 1 := by
    simpa [hr] using Complex.conj_mul' r
  ext x
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_left,
    smul_smul, ← Complex.star_def]
  congr 1
  calc
    star r * ⟪u, x⟫_ℂ * r = (star r * r) * ⟪u, x⟫_ℂ := by ring
    _ = ⟪u, x⟫_ℂ := by rw [hrr, one_mul]

/-- Spectral decomposition of the difference $\Delta = |\psi\rangle\langle\psi| -
|\varphi\rangle\langle\varphi|$ of two unit vectors with $|\langle\psi,\varphi\rangle| < 1$. -/
private lemma exists_orthonormal_eigenvectors_rankOne_sub {ψ φ : H}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (hc : ‖⟪ψ, φ⟫_ℂ‖ < 1) :
    ∃ uPos uNeg : H,
      ‖uPos‖ = 1 ∧ ‖uNeg‖ = 1 ∧ ⟪uPos, uNeg⟫_ℂ = 0 ∧
      let s := Real.sqrt (1 - ‖⟪ψ, φ⟫_ℂ‖ ^ 2)
      let Δ : H →ₗ[ℂ] H :=
        (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) -
          (InnerProductSpace.rankOne ℂ φ φ : H →ₗ[ℂ] H)
      Δ uPos = (s : ℂ) • uPos ∧ Δ uNeg = (-s : ℂ) • uNeg ∧
        Δ = (s : ℂ) • (InnerProductSpace.rankOne ℂ uPos uPos : H →ₗ[ℂ] H) -
          (s : ℂ) • (InnerProductSpace.rankOne ℂ uNeg uNeg : H →ₗ[ℂ] H) := by
  set c : ℂ := ⟪ψ, φ⟫_ℂ
  have hc_sq_lt : ‖c‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg c]
  have hs_sq_pos : 0 < 1 - ‖c‖ ^ 2 := sub_pos.mpr hc_sq_lt
  set s : ℝ := Real.sqrt (1 - ‖c‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs_sq_pos
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = 1 - ‖c‖ ^ 2 := Real.sq_sqrt hs_sq_pos.le
  have hs_le_one : s ≤ 1 := by
    have h1 : s ^ 2 ≤ 1 := by linarith [sq_nonneg ‖c‖]
    nlinarith
  have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hψ]
    simp
  have hφφ : ⟪φ, φ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hφ]
    simp
  have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    simpa using Complex.conj_mul' c
  have hcs : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, hcc]
  set e₂ : H := (s⁻¹ : ℂ) • (φ - c • ψ)
  have hψe₂ : ⟪ψ, e₂⟫_ℂ = 0 := by
    simp only [e₂, inner_smul_right, inner_sub_right, hψψ, mul_one, c]
    ring
  have he₂ψ : ⟪e₂, ψ⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hψe₂, map_zero]
  have hdiff_inner : ⟪φ - c • ψ, φ - c • ψ⟫_ℂ = ((s ^ 2 : ℝ) : ℂ) := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hψψ, hφφ,
      mul_one, ← Complex.star_def]
    have hφψ : ⟪φ, ψ⟫_ℂ = star c := by
      rw [← inner_conj_symm]
      rfl
    rw [hφψ]
    calc
      _ = 1 - star c * c := by ring
      _ = 1 - ((‖c‖ ^ 2 : ℝ) : ℂ) := by rw [hcc]
      _ = ((s ^ 2 : ℝ) : ℂ) := by
          rw [hs_sq]
          push_cast
          ring
  have hdiff_norm : ‖φ - c • ψ‖ = s := by
    have hsqC : ((‖φ - c • ψ‖ ^ 2 : ℝ) : ℂ) = ⟪φ - c • ψ, φ - c • ψ⟫_ℂ := by
      simp [sq]
    have hsqR : ‖φ - c • ψ‖ ^ 2 = s ^ 2 := by
      exact_mod_cast hsqC.trans hdiff_inner
    nlinarith [norm_nonneg (φ - c • ψ)]
  have he₂_norm : ‖e₂‖ = 1 := by
    simp [e₂, norm_smul, abs_of_pos hs_pos, hdiff_norm, inv_mul_cancel₀ hs_ne]
  have he₂e₂ : ⟪e₂, e₂⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he₂_norm]
    simp
  have hφ_decomp : φ = c • ψ + (s : ℂ) • e₂ := by
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
    simp only [e₂, smul_smul, mul_inv_cancel₀ hsC, one_smul]
    abel
  set ω : ℂ := if c = 0 then 1 else c / (‖c‖ : ℂ)
  have hω_norm : ‖ω‖ = 1 := by
    by_cases hc0 : c = 0
    · simp [ω, hc0]
    · simp [ω, hc0]
  have hω_mul : ω * (‖c‖ : ℂ) = c := by
    by_cases hc0 : c = 0
    · simp [ω, hc0]
    · have hcn : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc0)
      simp [ω, hc0, div_mul_cancel₀ _ hcn]
  have hωω : star ω * ω = 1 := by
    simpa [hω_norm] using Complex.conj_mul' ω
  have hωω' : ω * star ω = 1 := by
    rw [mul_comm, hωω]
  set a : ℝ := Real.sqrt ((1 + s) / 2)
  set b : ℝ := Real.sqrt ((1 - s) / 2)
  have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
  have hb_nonneg : 0 ≤ b := Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = (1 + s) / 2 := Real.sq_sqrt (by linarith)
  have hb_sq : b ^ 2 = (1 - s) / 2 := Real.sq_sqrt (by linarith)
  have hab_sum : a ^ 2 + b ^ 2 = 1 := by linarith
  have hab_diff : a ^ 2 - b ^ 2 = s := by linarith
  have hab_prod : 2 * a * b = ‖c‖ := by
    have h4 : (2 * a * b) ^ 2 = ‖c‖ ^ 2 := by
      calc
        (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
        _ = 4 * ((1 + s) / 2) * ((1 - s) / 2) := by rw [ha_sq, hb_sq]
        _ = 1 - s ^ 2 := by ring
        _ = ‖c‖ ^ 2 := by linarith
    have hab_nn : 0 ≤ 2 * a * b := by positivity
    nlinarith [norm_nonneg c]
  set uPos : H := (a : ℂ) • ψ - ((b : ℂ) * star ω) • e₂
  set uNeg : H := ((b : ℂ) * ω) • ψ + (a : ℂ) • e₂
  have huPos_inner : ⟪uPos, uPos⟫_ℂ = 1 := by
    simp only [uPos, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      hψψ, he₂e₂, hψe₂, he₂ψ, map_mul, star_star, ← Complex.star_def, Complex.conj_ofReal]
    calc
      _ = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) + ((b : ℂ) ^ 2) * (ω * star ω - 1) := by
            push_cast
            ring
      _ = 1 := by
            rw [hab_sum, hωω']
            simp
  have huPos_norm : ‖uPos‖ = 1 := by
    have hsqC : ((‖uPos‖ ^ 2 : ℝ) : ℂ) = ⟪uPos, uPos⟫_ℂ := by
      simp [sq]
    have hsqR : ‖uPos‖ ^ 2 = 1 := by exact_mod_cast hsqC.trans huPos_inner
    nlinarith [norm_nonneg uPos]
  have huNeg_inner : ⟪uNeg, uNeg⟫_ℂ = 1 := by
    simp only [uNeg, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hψψ, he₂e₂, hψe₂, he₂ψ, map_mul, ← Complex.star_def, Complex.conj_ofReal]
    calc
      _ = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) + ((b : ℂ) ^ 2) * (star ω * ω - 1) := by
            push_cast
            ring
      _ = 1 := by
            rw [hab_sum, hωω]
            simp
  have huNeg_norm : ‖uNeg‖ = 1 := by
    have hsqC : ((‖uNeg‖ ^ 2 : ℝ) : ℂ) = ⟪uNeg, uNeg⟫_ℂ := by
      simp [sq]
    have hsqR : ‖uNeg‖ ^ 2 = 1 := by exact_mod_cast hsqC.trans huNeg_inner
    nlinarith [norm_nonneg uNeg]
  have huPosuNeg : ⟪uPos, uNeg⟫_ℂ = 0 := by
    simp only [uPos, uNeg, inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right,
      hψψ, he₂e₂, hψe₂, he₂ψ, map_mul, star_star, ← Complex.star_def, Complex.conj_ofReal]
    ring
  have huNeguPos : ⟪uNeg, uPos⟫_ℂ = 0 := by
    rw [← inner_conj_symm, huPosuNeg, map_zero]
  have hψuPos : ⟪ψ, uPos⟫_ℂ = (a : ℂ) := by
    simp only [uPos, inner_sub_right, inner_smul_right, hψψ, hψe₂, mul_one, mul_zero, sub_zero]
  have hφuPos : ⟪φ, uPos⟫_ℂ = (b : ℂ) * star ω := by
    rw [hφ_decomp]
    simp only [uPos, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
      hψψ, he₂e₂, hψe₂, he₂ψ, ← Complex.star_def, Complex.conj_ofReal]
    have hsc : star c = star ω * (‖c‖ : ℂ) := by
      calc
        star c = star (ω * (‖c‖ : ℂ)) := by rw [hω_mul]
        _ = star ω * (‖c‖ : ℂ) := by simp [mul_comm]
    have halg : (‖c‖ : ℂ) * (a : ℂ) - (s : ℂ) * (b : ℂ) = (b : ℂ) := by
      have : ‖c‖ * a - s * b = b := by
        calc
          ‖c‖ * a - s * b = (2 * a * b) * a - (a ^ 2 - b ^ 2) * b := by
              rw [hab_prod, hab_diff]
          _ = b * (a ^ 2 + b ^ 2) := by ring
          _ = b := by rw [hab_sum, mul_one]
      exact_mod_cast this
    calc
      _ = star ω * ((‖c‖ : ℂ) * (a : ℂ) - (s : ℂ) * (b : ℂ)) := by
            rw [hsc]
            ring
      _ = (b : ℂ) * star ω := by
            rw [halg]
            ring
  have hψuNeg : ⟪ψ, uNeg⟫_ℂ = (b : ℂ) * ω := by
    simp only [uNeg, inner_add_right, inner_smul_right, hψψ, hψe₂, mul_one, mul_zero, add_zero]
  have hφuNeg : ⟪φ, uNeg⟫_ℂ = (a : ℂ) := by
    rw [hφ_decomp]
    simp only [uNeg, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hψψ, he₂e₂, hψe₂, he₂ψ, ← Complex.star_def, Complex.conj_ofReal]
    have hscω : star c * ω = (‖c‖ : ℂ) := by
      calc
        star c * ω = star (ω * (‖c‖ : ℂ)) * ω := by rw [hω_mul]
        _ = (‖c‖ : ℂ) * (star ω * ω) := by simp; ring
        _ = (‖c‖ : ℂ) := by rw [hωω, mul_one]
    have halg : (‖c‖ : ℂ) * (b : ℂ) + (s : ℂ) * (a : ℂ) = (a : ℂ) := by
      have : ‖c‖ * b + s * a = a := by
        calc
          ‖c‖ * b + s * a = (2 * a * b) * b + (a ^ 2 - b ^ 2) * a := by
              rw [hab_prod, hab_diff]
          _ = a * (a ^ 2 + b ^ 2) := by ring
          _ = a := by rw [hab_sum, mul_one]
      exact_mod_cast this
    calc
      _ = (star c * ω) * (b : ℂ) + (s : ℂ) * (a : ℂ) := by ring
      _ = (a : ℂ) := by rw [hscω, halg]
  let Δ : H →ₗ[ℂ] H :=
    (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) -
      (InnerProductSpace.rankOne ℂ φ φ : H →ₗ[ℂ] H)
  have hΔuPos : Δ uPos = (s : ℂ) • uPos := by
    simp only [Δ, LinearMap.sub_apply, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply, hψuPos, hφuPos]
    rw [hφ_decomp]
    simp only [uPos, smul_add, smul_sub, smul_smul]
    have hsc' : star ω * c = (‖c‖ : ℂ) := by
      calc
        star ω * c = star ω * (ω * (‖c‖ : ℂ)) := by rw [hω_mul]
        _ = (star ω * ω) * (‖c‖ : ℂ) := by ring
        _ = (‖c‖ : ℂ) := by rw [hωω, one_mul]
    have halg : (a : ℂ) - (b : ℂ) * (‖c‖ : ℂ) = (s : ℂ) * (a : ℂ) := by
      have : a - b * ‖c‖ = s * a := by
        calc
          a - b * ‖c‖ = a * (a ^ 2 + b ^ 2) - b * (2 * a * b) := by rw [hab_sum, mul_one, hab_prod]
          _ = (a ^ 2 - b ^ 2) * a := by ring
          _ = s * a := by rw [hab_diff]
      exact_mod_cast this
    have hcoeff1 : (a : ℂ) - (b : ℂ) * star ω * c = (s : ℂ) * (a : ℂ) := by
      calc
        (a : ℂ) - (b : ℂ) * star ω * c = (a : ℂ) - (b : ℂ) * (star ω * c) := by ring
        _ = (a : ℂ) - (b : ℂ) * (‖c‖ : ℂ) := by rw [hsc']
        _ = (s : ℂ) * (a : ℂ) := halg
    have hcoeff2 : -((b : ℂ) * star ω * (s : ℂ)) = -((s : ℂ) * ((b : ℂ) * star ω)) := by ring
    calc
      (a : ℂ) • ψ - (((b : ℂ) * star ω * c) • ψ + ((b : ℂ) * star ω * (s : ℂ)) • e₂)
        = ((a : ℂ) - (b : ℂ) * star ω * c) • ψ + (-((b : ℂ) * star ω * (s : ℂ))) • e₂ := by
            module
      _ = ((s : ℂ) * (a : ℂ)) • ψ - ((s : ℂ) * ((b : ℂ) * star ω)) • e₂ := by
            rw [hcoeff1, hcoeff2]
            module
  have hΔuNeg : Δ uNeg = (-s : ℂ) • uNeg := by
    simp only [Δ, LinearMap.sub_apply, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply, hψuNeg, hφuNeg]
    rw [hφ_decomp]
    simp only [uNeg, smul_add, smul_smul]
    have halg : (b : ℂ) - (a : ℂ) * (‖c‖ : ℂ) = -(s : ℂ) * (b : ℂ) := by
      have : b - a * ‖c‖ = -s * b := by
        calc
          b - a * ‖c‖ = b * (a ^ 2 + b ^ 2) - a * (2 * a * b) := by rw [hab_sum, mul_one, hab_prod]
          _ = -((a ^ 2 - b ^ 2) * b) := by ring
          _ = -(s * b) := by rw [hab_diff]
          _ = -s * b := by ring
      exact_mod_cast this
    have hcoeff1 : (b : ℂ) * ω - (a : ℂ) * c = (-s : ℂ) * ((b : ℂ) * ω) := by
      calc
        (b : ℂ) * ω - (a : ℂ) * c = (b : ℂ) * ω - (a : ℂ) * (ω * (‖c‖ : ℂ)) := by rw [hω_mul]
        _ = ((b : ℂ) - (a : ℂ) * (‖c‖ : ℂ)) * ω := by ring
        _ = (-(s : ℂ) * (b : ℂ)) * ω := by rw [halg]
        _ = (-s : ℂ) * ((b : ℂ) * ω) := by ring
    have hcoeff2 : -((a : ℂ) * (s : ℂ)) = (-s : ℂ) * (a : ℂ) := by ring
    calc
      ((b : ℂ) * ω) • ψ - (((a : ℂ) * c) • ψ + ((a : ℂ) * (s : ℂ)) • e₂)
        = ((b : ℂ) * ω - (a : ℂ) * c) • ψ + (-((a : ℂ) * (s : ℂ))) • e₂ := by module
      _ = ((-s : ℂ) * ((b : ℂ) * ω)) • ψ + ((-s : ℂ) * (a : ℂ)) • e₂ := by
            rw [hcoeff1, hcoeff2]
  refine ⟨uPos, uNeg, huPos_norm, huNeg_norm, huPosuNeg, hΔuPos, hΔuNeg, ?_⟩
  ext x
  let y : H := x - ⟪ψ, x⟫_ℂ • ψ - ⟪e₂, x⟫_ℂ • e₂
  have hx_decomp : x = ⟪ψ, x⟫_ℂ • ψ + ⟪e₂, x⟫_ℂ • e₂ + y := by
    simp only [y]
    abel
  have hψy : ⟪ψ, y⟫_ℂ = 0 := by
    simp only [y, inner_sub_right, inner_smul_right, hψψ, hψe₂, mul_one, mul_zero, sub_self]
  have he₂y : ⟪e₂, y⟫_ℂ = 0 := by
    simp only [y, inner_sub_right, inner_smul_right, he₂ψ, he₂e₂, mul_zero, sub_zero, mul_one,
      sub_self]
  have hφy : ⟪φ, y⟫_ℂ = 0 := by
    rw [hφ_decomp]
    simp only [inner_add_left, inner_smul_left, hψy, he₂y, mul_zero, add_zero]
  have huPosy : ⟪uPos, y⟫_ℂ = 0 := by
    simp only [uPos, inner_sub_left, inner_smul_left, hψy, he₂y, mul_zero, sub_zero]
  have huNegy : ⟪uNeg, y⟫_ℂ = 0 := by
    simp only [uNeg, inner_add_left, inner_smul_left, hψy, he₂y, mul_zero, add_zero]
  have hΔy : Δ y = 0 := by
    simp [Δ, InnerProductSpace.rankOne_apply, hψy, hφy]
  have hψ_span : ψ = (a : ℂ) • uPos + ((b : ℂ) * star ω) • uNeg := by
    have h1 : (a : ℂ) * (a : ℂ) + (b : ℂ) * star ω * ((b : ℂ) * ω) = 1 := by
      calc
        (a : ℂ) * (a : ℂ) + (b : ℂ) * star ω * ((b : ℂ) * ω)
          = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) + ((b : ℂ) ^ 2) * (star ω * ω - 1) := by
              push_cast
              ring
        _ = 1 := by rw [hab_sum, hωω]; simp
    have h2 : -((a : ℂ) * ((b : ℂ) * star ω)) + (b : ℂ) * star ω * (a : ℂ) = 0 := by ring
    calc
      ψ = (1 : ℂ) • ψ + (0 : ℂ) • e₂ := by simp
      _ = ((a : ℂ) * (a : ℂ) + (b : ℂ) * star ω * ((b : ℂ) * ω)) • ψ +
            (-((a : ℂ) * ((b : ℂ) * star ω)) + (b : ℂ) * star ω * (a : ℂ)) • e₂ := by
            rw [h1, h2]
      _ = (a : ℂ) • ((a : ℂ) • ψ - ((b : ℂ) * star ω) • e₂) +
            ((b : ℂ) * star ω) • (((b : ℂ) * ω) • ψ + (a : ℂ) • e₂) := by
            module
      _ = (a : ℂ) • uPos + ((b : ℂ) * star ω) • uNeg := rfl
  have he₂_span : e₂ = (-((b : ℂ) * ω)) • uPos + (a : ℂ) • uNeg := by
    have h1 : -((b : ℂ) * ω) * (a : ℂ) + (a : ℂ) * ((b : ℂ) * ω) = 0 := by ring
    have h2 : -(-((b : ℂ) * ω) * ((b : ℂ) * star ω)) + (a : ℂ) * (a : ℂ) = 1 := by
      calc
        -(-((b : ℂ) * ω) * ((b : ℂ) * star ω)) + (a : ℂ) * (a : ℂ)
          = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) + ((b : ℂ) ^ 2) * (ω * star ω - 1) := by
              push_cast
              ring
        _ = 1 := by rw [hab_sum, hωω']; simp
    calc
      e₂ = (0 : ℂ) • ψ + (1 : ℂ) • e₂ := by simp
      _ = (-((b : ℂ) * ω) * (a : ℂ) + (a : ℂ) * ((b : ℂ) * ω)) • ψ +
            (-(-((b : ℂ) * ω) * ((b : ℂ) * star ω)) + (a : ℂ) * (a : ℂ)) • e₂ := by
            rw [h1, h2]
      _ = (-((b : ℂ) * ω)) • ((a : ℂ) • ψ - ((b : ℂ) * star ω) • e₂) +
            (a : ℂ) • (((b : ℂ) * ω) • ψ + (a : ℂ) • e₂) := by
            module
      _ = (-((b : ℂ) * ω)) • uPos + (a : ℂ) • uNeg := rfl
  let R : H →ₗ[ℂ] H :=
    (s : ℂ) • (InnerProductSpace.rankOne ℂ uPos uPos : H →ₗ[ℂ] H) -
      (s : ℂ) • (InnerProductSpace.rankOne ℂ uNeg uNeg : H →ₗ[ℂ] H)
  have hRuPos : R uPos = (s : ℂ) • uPos := by
    simp [R, InnerProductSpace.rankOne_apply, huPos_norm, huNeguPos]
  have hRuNeg : R uNeg = (-s : ℂ) • uNeg := by
    simp [R, InnerProductSpace.rankOne_apply, huPosuNeg, huNeg_norm, neg_smul]
  have hRy : R y = 0 := by
    simp [R, InnerProductSpace.rankOne_apply, huPosy, huNegy]
  have hψ_agree : Δ ψ = R ψ := by
    calc
      Δ ψ = Δ ((a : ℂ) • uPos + ((b : ℂ) * star ω) • uNeg) := congr_arg Δ hψ_span
      _ = (a : ℂ) • Δ uPos + ((b : ℂ) * star ω) • Δ uNeg := by simp only [map_add, map_smul]
      _ = (a : ℂ) • R uPos + ((b : ℂ) * star ω) • R uNeg := by rw [hΔuPos, hRuPos, hΔuNeg, hRuNeg]
      _ = R ((a : ℂ) • uPos + ((b : ℂ) * star ω) • uNeg) := by simp only [map_add, map_smul]
      _ = R ψ := (congr_arg R hψ_span).symm
  have he₂_agree : Δ e₂ = R e₂ := by
    calc
      Δ e₂ = Δ ((-((b : ℂ) * ω)) • uPos + (a : ℂ) • uNeg) := congr_arg Δ he₂_span
      _ = (-((b : ℂ) * ω)) • Δ uPos + (a : ℂ) • Δ uNeg := by simp only [map_add, map_smul]
      _ = (-((b : ℂ) * ω)) • R uPos + (a : ℂ) • R uNeg := by rw [hΔuPos, hRuPos, hΔuNeg, hRuNeg]
      _ = R ((-((b : ℂ) * ω)) • uPos + (a : ℂ) • uNeg) := by simp only [map_add, map_smul]
      _ = R e₂ := (congr_arg R he₂_span).symm
  calc
    Δ x = Δ (⟪ψ, x⟫_ℂ • ψ + ⟪e₂, x⟫_ℂ • e₂ + y) := by rw [← hx_decomp]
    _ = ⟪ψ, x⟫_ℂ • Δ ψ + ⟪e₂, x⟫_ℂ • Δ e₂ + Δ y := by
        simp only [map_add, map_smul]
    _ = ⟪ψ, x⟫_ℂ • R ψ + ⟪e₂, x⟫_ℂ • R e₂ + R y := by
        rw [hψ_agree, he₂_agree, hΔy, hRy]
    _ = R (⟪ψ, x⟫_ℂ • ψ + ⟪e₂, x⟫_ℂ • e₂ + y) := by
        simp only [map_add, map_smul]
    _ = R x := by rw [← hx_decomp]

end NoFinDim

section FinDim

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The nuclear seminorm of a rank-one operator $|u\rangle\langle v|$ is $\|u\|\,\|v\|$. -/
private lemma nuclear_rankOne_eq_mul_norm (u v : H) :
    TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ H H
      (InnerProductSpace.rankOne ℂ u v : H →ₗ[ℂ] H) = ‖u‖ * ‖v‖ := by
  let T : H →ₗ[ℂ] H := (InnerProductSpace.rankOne ℂ u v : H →ₗ[ℂ] H)
  have hrange : LinearMap.range T ≤ Submodule.span ℂ ({u} : Set H) := by
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_span_singleton]
    exact ⟨⟪v, x⟫_ℂ, rfl⟩
  have hrank : Module.finrank ℂ (LinearMap.range T) ≤ 1 := by
    classical
    have hrange' : LinearMap.range T ≤ Submodule.span ℂ (Set.range (fun _ : Fin 1 ↦ u)) := by
      simpa using hrange
    calc
      Module.finrank ℂ (LinearMap.range T)
        ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (fun _ : Fin 1 ↦ u))) :=
            Submodule.finrank_mono hrange'
      _ ≤ (Set.range (fun _ : Fin 1 ↦ u)).toFinset.card :=
            finrank_span_le_card (Set.range (fun _ : Fin 1 ↦ u))
      _ ≤ (Finset.univ : Finset (Fin 1)).card := by
            rw [Set.toFinset_range]
            exact Finset.card_image_le
      _ = 1 := Fintype.card_fin 1
  rw [(T.kyFanSum_eq_nuclear hrank).symm]
  refine le_antisymm ?_ ?_
  · refine (T.kyFanSum_le_iff).mpr fun m hm e f he hf ↦ ?_
    interval_cases m
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, norm_zero]
      positivity
    · rw [Fin.sum_univ_one]
      simp only [T, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_right]
      calc
        ‖⟪v, f 0⟫_ℂ * ⟪e 0, u⟫_ℂ‖ = ‖⟪v, f 0⟫_ℂ‖ * ‖⟪e 0, u⟫_ℂ‖ := norm_mul _ _
        _ ≤ (‖v‖ * ‖f 0‖) * (‖e 0‖ * ‖u‖) :=
            mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _) (norm_nonneg _)
              (by positivity)
        _ = ‖u‖ * ‖v‖ := by
            rw [he.1 0, hf.1 0]
            ring
  · rcases eq_or_ne u 0 with rfl | hu
    · simp [T]
    · rcases eq_or_ne v 0 with rfl | hv
      · simp [T]
      · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let e : Fin 1 → H := fun _ ↦ (‖u‖⁻¹ : ℂ) • u
        let f : Fin 1 → H := fun _ ↦ (‖v‖⁻¹ : ℂ) • v
        have he : Orthonormal ℂ e :=
          ⟨fun _ ↦ by simp [e, norm_smul, inv_mul_cancel₀ hu_pos.ne'],
            fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))⟩
        have hf : Orthonormal ℂ f :=
          ⟨fun _ ↦ by simp [f, norm_smul, inv_mul_cancel₀ hv_pos.ne'],
            fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))⟩
        have hbound := T.norm_sum_inner_le_kyFanSum he hf
        rw [Fintype.card_fin, Fin.sum_univ_one] at hbound
        have hval : ⟪e 0, T (f 0)⟫_ℂ = ((‖u‖ * ‖v‖ : ℝ) : ℂ) := by
          have hv_inv : ((‖v‖ : ℂ)⁻¹) * ((‖v‖ : ℂ) * (‖v‖ : ℂ)) = (‖v‖ : ℂ) :=
            inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hv_pos.ne') _
          have hu_inv : ((‖u‖ : ℂ)⁻¹) * ((‖u‖ : ℂ) * (‖u‖ : ℂ)) = (‖u‖ : ℂ) :=
            inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hu_pos.ne') _
          simp only [T, e, f, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
            inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), sq,
            Complex.conj_ofReal, map_inv₀]
          change ((‖v‖ : ℂ)⁻¹) * ((‖v‖ : ℂ) * (‖v‖ : ℂ)) *
            (((‖u‖ : ℂ)⁻¹) * ((‖u‖ : ℂ) * (‖u‖ : ℂ))) = ((‖u‖ * ‖v‖ : ℝ) : ℂ)
          rw [hv_inv, hu_inv, Complex.ofReal_mul, mul_comm]
        rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hbound
        exact hbound

end FinDim

end PrivateHelpers

section TraceDistance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The **trace distance** $D(\rho, \sigma) = \frac{1}{2}\|\rho - \sigma\|_1$ between two
$\mathbb{C}$-linear operators $\rho, \sigma : H \to_{\mathbb{C}} H$ on a finite-dimensional
complex inner product space $H$, defined as half the nuclear (trace) norm of $\rho - \sigma$. -/
noncomputable def traceDistance (ρ σ : H →ₗ[ℂ] H) : ℝ :=
  (1 / 2 : ℝ) * TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ H H (ρ - σ)

/-- Unfolding identity for `traceDistance` as half the nuclear seminorm of $\rho - \sigma$. -/
lemma traceDistance_def (ρ σ : H →ₗ[ℂ] H) :
    traceDistance ρ σ = (1 / 2 : ℝ) * TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ H H (ρ - σ) := by
  rfl

/-- The trace distance between any two operators is nonnegative: $0 \le D(\rho, \sigma)$. -/
lemma traceDistance_nonneg (ρ σ : H →ₗ[ℂ] H) : 0 ≤ traceDistance ρ σ :=
  mul_nonneg (by norm_num) (apply_nonneg _ _)

/-- The trace distance from any operator to itself is zero: $D(\rho, \rho) = 0$. -/
@[simp]
lemma traceDistance_self (ρ : H →ₗ[ℂ] H) : traceDistance ρ ρ = 0 := by
  simp [traceDistance_def]

/-- Symmetry of the trace distance: $D(\rho, \sigma) = D(\sigma, \rho)$. -/
lemma traceDistance_symm (ρ σ : H →ₗ[ℂ] H) : traceDistance ρ σ = traceDistance σ ρ := by
  rw [traceDistance_def, traceDistance_def, ← neg_sub, map_neg_eq_map]

/-- Triangle inequality for the trace distance:
$D(\rho, \tau) \le D(\rho, \sigma) + D(\sigma, \tau)$. -/
theorem traceDistance_triangle (ρ σ τ : H →ₗ[ℂ] H) :
    traceDistance ρ τ ≤ traceDistance ρ σ + traceDistance σ τ := by
  rw [traceDistance_def, traceDistance_def, traceDistance_def]
  have hsub : ρ - τ = (ρ - σ) + (σ - τ) := by abel
  have hle := map_add_le_add (TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ H H) (ρ - σ) (σ - τ)
  rw [← hsub] at hle
  linarith

/-- Indiscernibility of identicals for the trace distance: $D(\rho, \sigma) = 0$ if and only
if $\rho = \sigma$. -/
@[simp]
lemma traceDistance_eq_zero_iff (ρ σ : H →ₗ[ℂ] H) : traceDistance ρ σ = 0 ↔ ρ = σ := by
  rw [traceDistance_def, mul_eq_zero]
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  simp only [hhalf, false_or, ← TauCeti.UnitarilyInvariantSeminorm.schatten_one,
    TauCeti.UnitarilyInvariantSeminorm.schatten_apply_eq_zero_iff, sub_eq_zero]

/-- Unitary invariance of the trace distance: conjugating both operators by a unitary
$U : H \simeq_{\mathbb{C}} H$ (`LinearIsometryEquiv`) preserves $D(\rho, \sigma)$. -/
theorem traceDistance_linearIsometryEquiv_conj (U : H ≃ₗᵢ[ℂ] H) (ρ σ : H →ₗ[ℂ] H) :
    traceDistance ((U : H →ₗ[ℂ] H) ∘ₗ ρ ∘ₗ (U.symm : H →ₗ[ℂ] H))
      ((U : H →ₗ[ℂ] H) ∘ₗ σ ∘ₗ (U.symm : H →ₗ[ℂ] H)) = traceDistance ρ σ := by
  rw [traceDistance_def, traceDistance_def]
  have hconj :
      (U : H →ₗ[ℂ] H) ∘ₗ ρ ∘ₗ (U.symm : H →ₗ[ℂ] H) -
        (U : H →ₗ[ℂ] H) ∘ₗ σ ∘ₗ (U.symm : H →ₗ[ℂ] H) =
        (U : H →ₗ[ℂ] H) ∘ₗ (ρ - σ) ∘ₗ (U.symm : H →ₗ[ℂ] H) := by
    ext x
    simp [map_sub]
  rw [hconj, (TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ H H).map_linearIsometryEquiv_comp_comp]

/-- Subadditivity / joint convexity bound for the trace distance under nonnegative real
combinations: $D(\sum_{i \in s} p_i \rho_i, \sum_{i \in s} p_i \sigma_i) \le
\sum_{i \in s} p_i D(\rho_i, \sigma_i)$ whenever $p_i \ge 0$ for all $i \in s$. -/
theorem traceDistance_sum_le {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (ρ σ : ι → H →ₗ[ℂ] H) (hp : ∀ i ∈ s, 0 ≤ p i) :
    traceDistance (∑ i ∈ s, (p i : ℂ) • ρ i) (∑ i ∈ s, (p i : ℂ) • σ i) ≤
      ∑ i ∈ s, p i * traceDistance (ρ i) (σ i) := by
  let N := TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ H H
  rw [traceDistance_def, ← Finset.sum_sub_distrib]
  have hdiff : ∑ i ∈ s, ((p i : ℂ) • ρ i - (p i : ℂ) • σ i) =
      ∑ i ∈ s, (p i : ℂ) • (ρ i - σ i) :=
    Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
  rw [hdiff]
  have hsub : N (∑ i ∈ s, (p i : ℂ) • (ρ i - σ i)) ≤
      ∑ i ∈ s, N ((p i : ℂ) • (ρ i - σ i)) :=
    Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) s _
  have hterm : ∑ i ∈ s, N ((p i : ℂ) • (ρ i - σ i)) =
      ∑ i ∈ s, p i * N (ρ i - σ i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (hp i hi)]
  calc
    (1 / 2 : ℝ) * N (∑ i ∈ s, (p i : ℂ) • (ρ i - σ i))
      ≤ (1 / 2 : ℝ) * ∑ i ∈ s, p i * N (ρ i - σ i) := by
          gcongr
          exact hsub.trans hterm.le
    _ = ∑ i ∈ s, p i * traceDistance (ρ i) (σ i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [traceDistance_def]
          ring

/-- Exact trace distance between two pure quantum states: for unit vectors $\psi, \varphi \in H$,
$D(|\psi\rangle\langle\psi|, |\varphi\rangle\langle\varphi|) =
\sqrt{1 - |\langle \psi, \varphi \rangle_{\mathbb{C}}|^2}$. -/
theorem traceDistance_rankOne_eq_sqrt {ψ φ : H}
    (hψ : IsNormalizedState ψ) (hφ : IsNormalizedState φ) :
    traceDistance (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H)
      (InnerProductSpace.rankOne ℂ φ φ : H →ₗ[ℂ] H) =
      Real.sqrt (1 - ‖⟪ψ, φ⟫_ℂ‖ ^ 2) := by
  have hψ1 : ‖ψ‖ = 1 := (isNormalizedState_iff ψ).mp hψ
  have hφ1 : ‖φ‖ = 1 := (isNormalizedState_iff φ).mp hφ
  have hcs : ‖⟪ψ, φ⟫_ℂ‖ ≤ 1 := by
    simpa [hψ1, hφ1] using norm_inner_le_norm ψ φ
  rcases hcs.eq_or_lt with h1 | hlt
  · have hψ_ne : ψ ≠ 0 := by
      rintro rfl
      simp at hψ1
    have hφ_ne : φ ≠ 0 := by
      rintro rfl
      simp at hφ1
    obtain ⟨r, _, hr_eq⟩ :=
      (norm_inner_eq_norm_iff (𝕜 := ℂ) hψ_ne hφ_ne).mp (by simp [h1, hψ1, hφ1])
    have hr1 : ‖r‖ = 1 := by
      simpa [hr_eq, norm_smul, hψ1] using hφ1
    rw [hr_eq, rankOne_smul_self_of_norm_eq_one hr1 ψ, traceDistance_self, ← hr_eq, h1]
    simp
  · obtain ⟨uPos, uNeg, huPos1, huNeg1, huPosuNeg, hΔuPos, hΔuNeg, hΔ_eq⟩ :=
      exists_orthonormal_eigenvectors_rankOne_sub hψ1 hφ1 hlt
    set s : ℝ := Real.sqrt (1 - ‖⟪ψ, φ⟫_ℂ‖ ^ 2)
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    let Δ : H →ₗ[ℂ] H :=
      (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) -
        (InnerProductSpace.rankOne ℂ φ φ : H →ₗ[ℂ] H)
    let N := TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ H H
    have hupper : N Δ ≤ 2 * s := by
      dsimp only [Δ]
      rw [hΔ_eq, sub_eq_add_neg]
      have htri := map_add_le_add N
        ((s : ℂ) • (InnerProductSpace.rankOne ℂ uPos uPos : H →ₗ[ℂ] H))
        (-((s : ℂ) • (InnerProductSpace.rankOne ℂ uNeg uNeg : H →ₗ[ℂ] H)))
      rw [map_neg_eq_map, map_smul_eq_mul, map_smul_eq_mul, Complex.norm_real,
        Real.norm_of_nonneg hs_nonneg, nuclear_rankOne_eq_mul_norm, nuclear_rankOne_eq_mul_norm,
        huPos1, huNeg1] at htri
      linarith
    let v : Fin 2 → H := ![uPos, uNeg]
    let w : Fin 2 → H := ![uPos, -uNeg]
    have hv : Orthonormal ℂ v := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · fin_cases i <;> simp [v, huPos1, huNeg1]
      · fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · simp [v, huPosuNeg]
        · have huNeguPos : ⟪uNeg, uPos⟫_ℂ = 0 := by rw [← inner_conj_symm, huPosuNeg, map_zero]
          simp [v, huNeguPos]
        · exact False.elim (hij rfl)
    have hw : Orthonormal ℂ w := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · fin_cases i <;> simp [w, huPos1, huNeg1]
      · fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · simp [w, huPosuNeg]
        · have huNeguPos : ⟪uNeg, uPos⟫_ℂ = 0 := by rw [← inner_conj_symm, huPosuNeg, map_zero]
          simp [w, huNeguPos]
        · exact False.elim (hij rfl)
    have hsum_inner : ∑ i : Fin 2, ⟪w i, Δ (v i)⟫_ℂ = ((2 * s : ℝ) : ℂ) := by
      rw [Fin.sum_univ_two]
      simp only [v, w, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hΔuPos' : Δ uPos = (s : ℂ) • uPos := hΔuPos
      have hΔuNeg' : Δ uNeg = (-s : ℂ) • uNeg := hΔuNeg
      rw [hΔuPos', hΔuNeg', inner_smul_right, inner_neg_left, inner_smul_right,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, huPos1, huNeg1]
      push_cast
      ring
    have hky2 : 2 * s ≤ Δ.kyFanSum 2 := by
      have hbound := Δ.norm_sum_inner_le_kyFanSum hw hv
      rw [Fintype.card_fin, hsum_inner, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)] at hbound
      exact hbound
    have hrank2 : Module.finrank ℂ (LinearMap.range Δ) ≤ 2 := by
      classical
      have hle_span :
          LinearMap.range Δ ≤ Submodule.span ℂ (Set.range (![ψ, φ] : Fin 2 → H)) := by
        rintro _ ⟨x, rfl⟩
        simp only [Δ, LinearMap.sub_apply, ContinuousLinearMap.coe_coe,
          InnerProductSpace.rankOne_apply]
        exact Submodule.sub_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      calc
        Module.finrank ℂ (LinearMap.range Δ)
          ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (![ψ, φ] : Fin 2 → H))) :=
              Submodule.finrank_mono hle_span
        _ ≤ (Set.range (![ψ, φ] : Fin 2 → H)).toFinset.card :=
              finrank_span_le_card (Set.range (![ψ, φ] : Fin 2 → H))
        _ ≤ (Finset.univ : Finset (Fin 2)).card := by
              rw [Set.toFinset_range]
              exact Finset.card_image_le
        _ = 2 := Fintype.card_fin 2
    have hky_eq : Δ.kyFanSum 2 = N Δ := Δ.kyFanSum_eq_nuclear hrank2
    have hlower : 2 * s ≤ N Δ := by rwa [← hky_eq]
    have hN_eq : N Δ = 2 * s := le_antisymm hupper hlower
    rw [traceDistance_def]
    change (1 / 2 : ℝ) * N Δ = s
    rw [hN_eq]
    ring

/-- Orthogonal pure states have trace distance equal to $1$. -/
theorem traceDistance_rankOne_of_inner_eq_zero {ψ φ : H}
    (hψ : IsNormalizedState ψ) (hφ : IsNormalizedState φ) (horth : ⟪ψ, φ⟫_ℂ = 0) :
    traceDistance (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H)
      (InnerProductSpace.rankOne ℂ φ φ : H →ₗ[ℂ] H) = 1 := by
  rw [traceDistance_rankOne_eq_sqrt hψ hφ, horth]
  simp

/-- Spectral decomposition of a density operator into pure states: every density operator $\rho$
on a finite-dimensional complex inner product space $H$ decomposes as a finite convex
combination $\rho = \sum_{i=0}^{n-1} p_i |\psi_i\rangle\langle\psi_i|$ of rank-one projections
onto an orthonormal family $\{\psi_i\}$ with $p_i \ge 0$ and $\sum_i p_i = 1$. -/
theorem IsDensityOperator.exists_spectral_rankOne_sum {ρ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) :
    ∃ (n : ℕ) (p : Fin n → ℝ) (ψ : Fin n → H),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ Orthonormal ℂ ψ ∧
      ρ = ∑ i, (p i : ℂ) • (InnerProductSpace.rankOne ℂ (ψ i) (ψ i) : H →ₗ[ℂ] H) := by
  let n : ℕ := Module.finrank ℂ H
  have hn : Module.finrank ℂ H = n := rfl
  have hsymm : ρ.IsSymmetric := hρ.isPositive.isSymmetric
  set b := hsymm.eigenvectorBasis hn
  set p : Fin n → ℝ := hsymm.eigenvalues hn
  have hb_apply (i : Fin n) : ρ (b i) = (p i : ℂ) • b i :=
    hsymm.apply_eigenvectorBasis hn i
  refine ⟨n, p, fun i ↦ b i, fun i ↦ ?_, ?_, b.orthonormal, ?_⟩
  · have hpos_inner : 0 ≤ ⟪b i, ρ (b i)⟫_ℂ := hρ.isPositive.inner_nonneg_right (b i)
    rw [hb_apply i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i,
      Complex.nonneg_iff] at hpos_inner
    simpa using hpos_inner.1
  · have hdecomp :
        ρ = ∑ i : Fin n, (p i : ℂ) • (InnerProductSpace.rankOne ℂ (b i) (b i) : H →ₗ[ℂ] H) := by
      ext x
      conv_lhs => rw [← b.sum_repr x]
      simp only [map_sum, map_smul, hb_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
        OrthonormalBasis.repr_apply_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, mul_comm, ← smul_smul]
    have htr := congr_arg (LinearMap.trace ℂ H) hdecomp
    rw [hρ.trace_eq_one, map_sum] at htr
    simp only [map_smul, trace_rankOne_self_eq_norm_sq, b.orthonormal.1, Complex.ofReal_one,
      one_pow, smul_eq_mul, mul_one] at htr
    have htrRe := congr_arg Complex.re htr
    simpa [map_sum] using htrRe.symm
  · ext x
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, hb_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      OrthonormalBasis.repr_apply_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, mul_comm, ← smul_smul]

/-- Universal upper bound on the trace distance between density operators: for any two density
operators $\rho, \sigma$ on a finite-dimensional complex inner product space $H$,
$D(\rho, \sigma) \le 1$. -/
theorem IsDensityOperator.traceDistance_le_one {ρ σ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    traceDistance ρ σ ≤ 1 := by
  obtain ⟨m, p, ψ, hp, hpsum, hψorth, hρ_eq⟩ := hρ.exists_spectral_rankOne_sum
  obtain ⟨n, q, φ, hq, hqsum, hφorth, hσ_eq⟩ := hσ.exists_spectral_rankOne_sum
  have hρ_prod :
      ρ = ∑ ij ∈ (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n)),
        ((p ij.1 * q ij.2 : ℝ) : ℂ) •
          (InnerProductSpace.rankOne ℂ (ψ ij.1) (ψ ij.1) : H →ₗ[ℂ] H) := by
    rw [hρ_eq, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hqC : (∑ j : Fin n, (q j : ℂ)) = 1 := by exact_mod_cast hqsum
    calc
      (p i : ℂ) • (InnerProductSpace.rankOne ℂ (ψ i) (ψ i) : H →ₗ[ℂ] H)
        = (p i : ℂ) • ((∑ j : Fin n, (q j : ℂ)) •
            (InnerProductSpace.rankOne ℂ (ψ i) (ψ i) : H →ₗ[ℂ] H)) := by rw [hqC, one_smul]
      _ = ∑ j : Fin n, ((p i * q j : ℝ) : ℂ) •
            (InnerProductSpace.rankOne ℂ (ψ i) (ψ i) : H →ₗ[ℂ] H) := by
            rw [Finset.sum_smul, Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Complex.ofReal_mul, mul_smul]
  have hσ_prod :
      σ = ∑ ij ∈ (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n)),
        ((p ij.1 * q ij.2 : ℝ) : ℂ) •
          (InnerProductSpace.rankOne ℂ (φ ij.2) (φ ij.2) : H →ₗ[ℂ] H) := by
    rw [hσ_eq, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpC : (∑ i : Fin m, (p i : ℂ)) = 1 := by exact_mod_cast hpsum
    calc
      (q j : ℂ) • (InnerProductSpace.rankOne ℂ (φ j) (φ j) : H →ₗ[ℂ] H)
        = ((∑ i : Fin m, (p i : ℂ)) * (q j : ℂ)) •
            (InnerProductSpace.rankOne ℂ (φ j) (φ j) : H →ₗ[ℂ] H) := by rw [hpC, one_mul]
      _ = ∑ i : Fin m, ((p i * q j : ℝ) : ℂ) •
            (InnerProductSpace.rankOne ℂ (φ j) (φ j) : H →ₗ[ℂ] H) := by
            rw [Finset.sum_mul, Finset.sum_smul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Complex.ofReal_mul]
  rw [hρ_prod, hσ_prod]
  calc
    traceDistance
        (∑ ij ∈ Finset.univ ×ˢ Finset.univ,
          ((p ij.1 * q ij.2 : ℝ) : ℂ) •
            (InnerProductSpace.rankOne ℂ (ψ ij.1) (ψ ij.1) : H →ₗ[ℂ] H))
        (∑ ij ∈ Finset.univ ×ˢ Finset.univ,
          ((p ij.1 * q ij.2 : ℝ) : ℂ) •
            (InnerProductSpace.rankOne ℂ (φ ij.2) (φ ij.2) : H →ₗ[ℂ] H))
      ≤ ∑ ij ∈ Finset.univ ×ˢ Finset.univ,
          (p ij.1 * q ij.2) *
            traceDistance (InnerProductSpace.rankOne ℂ (ψ ij.1) (ψ ij.1) : H →ₗ[ℂ] H)
              (InnerProductSpace.rankOne ℂ (φ ij.2) (φ ij.2) : H →ₗ[ℂ] H) :=
        traceDistance_sum_le _ _ _ _ fun ij _ ↦ mul_nonneg (hp ij.1) (hq ij.2)
    _ ≤ ∑ ij ∈ Finset.univ ×ˢ Finset.univ, (p ij.1 * q ij.2) * 1 := by
        refine Finset.sum_le_sum fun ij _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp ij.1) (hq ij.2))
        have hψi : IsNormalizedState (ψ ij.1) := (isNormalizedState_iff _).mpr (hψorth.1 ij.1)
        have hφj : IsNormalizedState (φ ij.2) := (isNormalizedState_iff _).mpr (hφorth.1 ij.2)
        rw [traceDistance_rankOne_eq_sqrt hψi hφj]
        refine Real.sqrt_le_one.mpr ?_
        linarith [sq_nonneg ‖⟪ψ ij.1, φ ij.2⟫_ℂ‖]
    _ = 1 := by
        simp only [mul_one, Finset.sum_product, ← Finset.mul_sum, hqsum, hpsum]

end TraceDistance

end QuantumInformation

end
