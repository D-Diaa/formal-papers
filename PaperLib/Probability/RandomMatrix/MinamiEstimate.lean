module

public import PaperLib.Analysis.Matrix.AscendingWeyl
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Minami's Two-Eigenvalue Repulsion Estimate

This module establishes Minami's two-eigenvalue repulsion estimate for random diagonal
perturbations of deterministic real symmetric matrices, following N. Minami (*Local fluctuation of
the spectrum of a multidimensional Anderson tight binding model*, Comm. Math. Phys. 177 (1996),
709–725) and M. Aizenman, R. Peled, J. Schenker, M. Shamis, and S. Sodin (*Matrix regularizing
effects of Gaussian perturbations*, Commun. Contemp. Math. 19 (2017), 1750028).

For a real symmetric matrix `B₀ : Matrix (Fin n) (Fin n) ℝ`, a scaling parameter `ε > 0`, and
independent real random variables `d : Fin n → Ω → ℝ` whose common distribution has Lebesgue
density `ρ` bounded above by `M`, the probability that the perturbed matrix
`B₀ + ε • Matrix.diagonal (fun i ↦ d i ω)` has at least two eigenvalues in `[a, b]` satisfies
`(P {ω | 2 ≤ #{k | λ_k(B₀ + ε D(ω)) ∈ [a, b]}}).toReal ≤ (π ^ 2 / 2) * (ε⁻¹ * M * (b - a) * n) ^ 2`.

The proof proceeds in four self-contained steps:

1. Exact evaluation of the one-dimensional reciprocal positive-definite quadratic integral
   `∫ u, (α u ^ 2 + 2 β u + γ)⁻¹ = π / √(α γ - β ^ 2)`.
2. For any `2 × 2` complex symmetric matrix `K` with strictly positive-definite imaginary part,
   the determinant identity `det (Im (diag(x, y) - K)⁻¹) = det (Im K) / |det (diag(x, y) - K)| ^ 2`
   and the double Lebesgue integral bound
   `∫⁻ x, ∫⁻ y, ENNReal.ofReal (det (Im (diag(x, y) - K)⁻¹)) ≤ ENNReal.ofReal (π ^ 2)`.
3. Spectral decomposition of `Im (H - z • 1)⁻¹` for real symmetric `H` and `Im z > 0`, yielding
   the elementary symmetric identity relating pairwise products of Lorentzian weights to `2 × 2`
   principal minors of `Im (H - z • 1)⁻¹`, combined with a `2 × 2` Schur complement reduction.
4. Product-measure coordinate splitting, Tonelli's theorem, density comparison, scaling from `ε = 1`
   to arbitrary `ε > 0`, and interval-shrinking for degenerate intervals `a = b`.

## Main declarations

- `Matrix.det_im_inv_diagonal_sub`: determinant identity for the imaginary part of
  `(diagonal (ofReal ∘ x) - K)⁻¹`.
- `Matrix.lintegral_det_im_inv_diagonal_sub_le`: the `2 × 2` complex symmetric resolvent double
  integral bound `≤ ENNReal.ofReal (Real.pi ^ 2)`.
- `Matrix.IsHermitian.minami_estimate_ae`: Minami's two-eigenvalue repulsion bound on `Set.Icc a b`
  under `AEMeasurable` and almost-everywhere density boundedness.
- `Matrix.IsHermitian.minami_estimate`: Minami's two-eigenvalue repulsion bound on `Set.Icc a b`
  under measurability and pointwise density boundedness.
- `Matrix.IsHermitian.minami_estimate_subset_Icc`: Minami bound for any subset `I ⊆ Set.Icc a b`.
- `Matrix.IsHermitian.minami_estimate_ordConnected`: Minami bound for any bounded order-connected
  interval `I ⊆ ℝ` in terms of `volume.real I`.
- `Matrix.IsHermitian.minami_estimate_eLpNorm`: Minami bound on `Set.Icc a b` with the essential
  supremum norm `(eLpNorm ρ ⊤ volume).toReal` under `MemLp ρ ⊤ volume`.
- `Matrix.IsHermitian.minami_estimate_ordConnected_eLpNorm`: Minami bound for any bounded
  order-connected interval `I ⊆ ℝ` under `MemLp ρ ⊤ volume`.
- `Matrix.IsHermitian.minami_estimate_exists_const`: universal-constant formulation of Minami's
  estimate.
- `Matrix.IsHermitian.minami_estimate_fin_one`, `Matrix.IsHermitian.minami_estimate_singleton`,
  `Matrix.IsHermitian.minami_estimate_nonvacuous_fin_two`: boundary and non-vacuity witnesses.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate ENNReal Matrix

namespace Matrix

/-! ### 1. One-Dimensional Positive-Definite Quadratic Integrals -/

private lemma quadratic_pos_of_disc_pos {α β γ : ℝ} (hα : 0 < α) (hΔ : 0 < α * γ - β ^ 2)
    (u : ℝ) : 0 < α * u ^ 2 + 2 * β * u + γ := by
  have hsq : α * (α * u ^ 2 + 2 * β * u + γ) = (α * u + β) ^ 2 + (α * γ - β ^ 2) := by ring
  exact pos_of_mul_pos_right (by rw [hsq]; positivity) hα.le

private lemma lintegral_inv_quadratic_eq {α β γ : ℝ} (hα : 0 < α) (hΔ : 0 < α * γ - β ^ 2) :
    ∫⁻ u : ℝ, ENNReal.ofReal ((α * u ^ 2 + 2 * β * u + γ)⁻¹) =
      ENNReal.ofReal (Real.pi / Real.sqrt (α * γ - β ^ 2)) := by
  set Δ : ℝ := α * γ - β ^ 2
  set s : ℝ := Real.sqrt Δ
  have hs : 0 < s := Real.sqrt_pos.mpr hΔ
  have hs2 : s ^ 2 = Δ := Real.sq_sqrt hΔ.le
  have hrew : ∀ u : ℝ,
      (α * u ^ 2 + 2 * β * u + γ)⁻¹ = (α / Δ) * (1 + ((α / s) * u + β / s) ^ 2)⁻¹ := fun u ↦ by
    have hq : α * u ^ 2 + 2 * β * u + γ = (Δ / α) * (1 + ((α / s) * u + β / s) ^ 2) := by
      field_simp [hα.ne', hs.ne']; rw [hs2]; dsimp only [Δ]; ring
    rw [hq, mul_inv, inv_div]
  have hint : Integrable (fun u : ℝ ↦ (α * u ^ 2 + 2 * β * u + γ)⁻¹) := by
    have h1 : Integrable (fun u : ℝ ↦ (1 + ((α / s) * u + β / s) ^ 2)⁻¹) :=
      (integrable_inv_one_add_sq.comp_add_right (β / s)).comp_mul_left'
        (div_ne_zero hα.ne' hs.ne')
    simpa only [hrew] using h1.const_mul (α / Δ)
  have hnn : 0 ≤ᵐ[volume] fun u : ℝ ↦ (α * u ^ 2 + 2 * β * u + γ)⁻¹ :=
    Filter.Eventually.of_forall fun u ↦ (inv_pos.mpr (quadratic_pos_of_disc_pos hα hΔ u)).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  simp_rw [hrew]
  rw [integral_const_mul,
    Measure.integral_comp_mul_left (fun x : ℝ ↦ (1 + (x + β / s) ^ 2)⁻¹) (α / s),
    smul_eq_mul, integral_add_right_eq_self (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (β / s),
    integral_univ_inv_one_add_sq, inv_div, abs_of_pos (div_pos hs hα)]
  field_simp [hα.ne', hΔ.ne', hs.ne']
  exact hs2

private lemma lintegral_inv_normSq_sub_eq {w : ℂ} (hw : 0 < w.im) :
    ∫⁻ v : ℝ, ENNReal.ofReal ((Complex.normSq ((v : ℂ) - w))⁻¹) =
      ENNReal.ofReal (Real.pi / w.im) := by
  have hns : ∀ v : ℝ,
      Complex.normSq ((v : ℂ) - w) =
        1 * v ^ 2 + 2 * (-w.re) * v + (w.re ^ 2 + w.im ^ 2) := fun v ↦ by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
    ring
  have hΔ_eq : 1 * (w.re ^ 2 + w.im ^ 2) - (-w.re) ^ 2 = w.im ^ 2 := by ring
  have hΔ : 0 < 1 * (w.re ^ 2 + w.im ^ 2) - (-w.re) ^ 2 := by rw [hΔ_eq]; positivity
  simp_rw [hns]
  rw [lintegral_inv_quadratic_eq one_pos hΔ, hΔ_eq, Real.sqrt_sq hw.le]

/-! ### 2. Complex Resolvent Determinant Identity and 2×2 Double Integral Bound -/

/-- For a real diagonal shift `D = diagonal (ofReal ∘ x)` and an arbitrary complex matrix `K`
such that `A := D - K` has nonzero determinant, the entrywise imaginary part of `A⁻¹` satisfies
`det (Im (A⁻¹)) = det (Im K) / |det A| ^ 2`. -/
theorem det_im_inv_diagonal_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (K : Matrix ι ι ℂ)
    (hdet : (Matrix.diagonal (fun i ↦ (x i : ℂ)) - K).det ≠ 0) :
    (((Matrix.diagonal (fun i ↦ (x i : ℂ)) - K)⁻¹).map Complex.im).det =
      (K.map Complex.im).det / Complex.normSq (Matrix.diagonal (fun i ↦ (x i : ℂ)) - K).det := by
  set A : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (x i : ℂ)) - K
  set G : Matrix ι ι ℂ := A⁻¹
  set Abar : Matrix ι ι ℂ := A.map (starRingEnd ℂ)
  set Gbar : Matrix ι ι ℂ := G.map (starRingEnd ℂ)
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hAG : A * G = 1 := Matrix.mul_nonsing_inv A hunit
  have hGA : G * A = 1 := Matrix.nonsing_inv_mul A hunit
  have hAGbar : Abar * Gbar = 1 := by
    have hmul : (A * G).map (starRingEnd ℂ) = Abar * Gbar := by
      ext i j; simp [Abar, Gbar, Matrix.mul_apply]
    rw [← hmul, hAG]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hsub_G : G - Gbar = (2 * Complex.I) • (G.map Complex.im).map Complex.ofReal := by
    ext i j
    simp only [Matrix.sub_apply, Gbar, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Complex.sub_conj]; push_cast; ring
  have hsub_A : Abar - A = (2 * Complex.I) • (K.map Complex.im).map Complex.ofReal := by
    ext i j
    simp only [Matrix.sub_apply, Abar, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, A,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, map_sub, Complex.conj_ofReal]
      have h := Complex.sub_conj (K i i); push_cast at h; linear_combination h
    · simp only [hij, ↓reduceIte, zero_sub, map_neg]
      have h := Complex.sub_conj (K i j); push_cast at h; linear_combination h
  have hmat_scaled : (2 * Complex.I) • (G.map Complex.im).map Complex.ofReal =
      (2 * Complex.I) • (G * (K.map Complex.im).map Complex.ofReal * Gbar) := by
    calc (2 * Complex.I) • (G.map Complex.im).map Complex.ofReal
        = G - Gbar := hsub_G.symm
      _ = G * (Abar * Gbar) - (G * A) * Gbar := by rw [hAGbar, hGA, mul_one, one_mul]
      _ = G * (Abar - A) * Gbar := by
        rw [← Matrix.mul_assoc G Abar Gbar, ← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = (2 * Complex.I) • (G * (K.map Complex.im).map Complex.ofReal * Gbar) := by
        rw [hsub_A, Matrix.mul_smul, Matrix.smul_mul]
  have hmat : (G.map Complex.im).map Complex.ofReal =
      G * (K.map Complex.im).map Complex.ofReal * Gbar :=
    smul_right_injective _ (mul_ne_zero two_ne_zero Complex.I_ne_zero) hmat_scaled
  have hdet_ofReal : ∀ M : Matrix ι ι ℝ, (M.map Complex.ofReal).det = (M.det : ℂ) := fun M ↦ by
    change (M.map ⇑Complex.ofRealHom).det = Complex.ofRealHom M.det
    exact (Complex.ofRealHom.map_det M).symm
  have hdet_eq : (((G.map Complex.im).det : ℝ) : ℂ) =
      G.det * (((K.map Complex.im).det : ℝ) : ℂ) * Gbar.det := by
    have h1 := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_mul, hdet_ofReal, hdet_ofReal] at h1
    exact h1
  have hGdet : G.det = (A.det)⁻¹ := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hGbardet : Gbar.det = starRingEnd ℂ (A.det)⁻¹ := by
    have h1 : Gbar.det = starRingEnd ℂ G.det := by
      simpa [Gbar, RingHom.mapMatrix_apply] using ((starRingEnd ℂ).map_det G).symm
    rw [h1, hGdet]
  have hprod : G.det * Gbar.det = ((Complex.normSq A.det : ℝ) : ℂ)⁻¹ := by
    rw [hGdet, hGbardet, map_inv₀, ← mul_inv, Complex.mul_conj]
  exact Complex.ofReal_injective <| by
    rw [hdet_eq, mul_right_comm, hprod, div_eq_mul_inv]; push_cast; ring

private lemma det_factor_fin_two (K : Matrix (Fin 2) (Fin 2) ℂ)
    (hK_symm : K 0 1 = K 1 0) (ha₂ : 0 < (K 0 0).im) (hdK : 0 < (K.map Complex.im).det)
    (x : ℝ) :
    let a₁ := (K 0 0).re; let a₂ := (K 0 0).im
    let b₁ := (K 0 1).re; let b₂ := (K 0 1).im
    let c₁ := (K 1 1).re; let c₂ := (K 1 1).im
    let dK := a₂ * c₂ - b₂ ^ 2
    let u := x - a₁
    let z₁ : ℂ := (u : ℂ) - (a₂ : ℂ) * Complex.I
    let w : ℂ := (c₂ : ℂ) * Complex.I + (K 0 1) ^ 2 / z₁
    let Q := c₂ * u ^ 2 + 2 * (b₁ * b₂) * u + a₂ * (dK + b₁ ^ 2)
    0 < Q ∧ w.im = Q / (u ^ 2 + a₂ ^ 2) ∧ 0 < w.im ∧
      ∀ y : ℝ,
        (Matrix.diagonal ![(x : ℂ), (y : ℂ)] - K).det = z₁ * (((y - c₁ : ℝ) : ℂ) - w) ∧
        (Matrix.diagonal ![(x : ℂ), (y : ℂ)] - K).det ≠ 0 := by
  intro a₁ a₂ b₁ b₂ c₁ c₂ dK u z₁ w Q
  have hdK_eq : (K.map Complex.im).det = dK := by
    rw [Matrix.det_fin_two]; simp only [Matrix.map_apply, hK_symm, a₂, b₂, c₂, dK]; ring
  have hdK_pos : 0 < dK := hdK_eq ▸ hdK
  have hc₂ : 0 < c₂ := pos_of_mul_pos_right (by nlinarith [sq_nonneg b₂] : 0 < a₂ * c₂) ha₂.le
  have hz₁_ne : z₁ ≠ 0 := fun h ↦ by
    have h0 : z₁.im = 0 := by rw [h, Complex.zero_im]
    have hz : z₁.im = -a₂ := by simp [z₁]
    linarith
  have hns_z₁ : Complex.normSq z₁ = u ^ 2 + a₂ ^ 2 := by
    rw [Complex.normSq_apply]; simp [z₁]; ring
  have hw_im : w.im = Q / (u ^ 2 + a₂ ^ 2) := by
    have hdiv : ((K 0 1) ^ 2 / z₁).im =
        (((K 0 1) ^ 2).im * z₁.re - ((K 0 1) ^ 2).re * z₁.im) / Complex.normSq z₁ := by
      rw [Complex.div_im, Complex.normSq_apply]; ring
    have hsq_re : ((K 0 1) ^ 2).re = b₁ ^ 2 - b₂ ^ 2 := by
      rw [sq, Complex.mul_re]; simp only [b₁, b₂]; ring
    have hsq_im : ((K 0 1) ^ 2).im = 2 * b₁ * b₂ := by
      rw [sq, Complex.mul_im]; simp only [b₁, b₂]; ring
    rw [show w.im = c₂ + ((K 0 1) ^ 2 / z₁).im by simp [w], hdiv, hsq_re, hsq_im,
      show z₁.re = u by simp [z₁], show z₁.im = -a₂ by simp [z₁], hns_z₁]
    have hden : u ^ 2 + a₂ ^ 2 ≠ 0 := by positivity
    field_simp [hden]; dsimp only [Q, dK]; ring
  have hQ_disc : 0 < c₂ * (a₂ * (dK + b₁ ^ 2)) - (b₁ * b₂) ^ 2 := by
    have : c₂ * (a₂ * (dK + b₁ ^ 2)) - (b₁ * b₂) ^ 2 = dK * (a₂ * c₂ + b₁ ^ 2) := by
      dsimp only [dK]; ring
    rw [this]; positivity
  have hQ_pos : 0 < Q := quadratic_pos_of_disc_pos hc₂ hQ_disc u
  have hw_im_pos : 0 < w.im := hw_im ▸ div_pos hQ_pos (by positivity)
  refine ⟨hQ_pos, hw_im, hw_im_pos, fun y ↦ ?_⟩
  have hfac : (Matrix.diagonal ![(x : ℂ), (y : ℂ)] - K).det = z₁ * (((y - c₁ : ℝ) : ℂ) - w) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, zero_sub, neg_mul, mul_neg, neg_neg,
      ← hK_symm]
    have hx : (x : ℂ) - K 0 0 = z₁ := Complex.ext (by simp [z₁, u, a₁]) (by simp [z₁, a₂])
    have hy : (y : ℂ) - K 1 1 = ((y - c₁ : ℝ) : ℂ) - (c₂ : ℂ) * Complex.I :=
      Complex.ext (by simp [c₁]) (by simp [c₂])
    rw [hx, hy]
    dsimp only [w]
    have h1 : z₁ * (((y - c₁ : ℝ) : ℂ) - ((c₂ : ℂ) * Complex.I + K 0 1 ^ 2 / z₁)) =
        z₁ * (((y - c₁ : ℝ) : ℂ) - (c₂ : ℂ) * Complex.I) - z₁ * (K 0 1 ^ 2 / z₁) := by ring
    rw [h1, mul_div_cancel₀ _ hz₁_ne, sq]
  refine ⟨hfac, ?_⟩
  rw [hfac]
  refine mul_ne_zero hz₁_ne fun h ↦ ?_
  have := congrArg Complex.im h; simp [hw_im_pos.ne'] at this

/-- **Two-by-two complex symmetric resolvent integral bound**: for any complex symmetric
`2 × 2` matrix `K` whose imaginary part is strictly positive definite (`0 < (K 0 0).im` and
`0 < (K.map Complex.im).det`), the double Lebesgue integral of
`det (Im (diagonal ![x, y] - K)⁻¹)` over `(x, y) ∈ ℝ²` is at most `π ^ 2`. -/
theorem lintegral_det_im_inv_diagonal_sub_le (K : Matrix (Fin 2) (Fin 2) ℂ)
    (hK_symm : K 0 1 = K 1 0) (ha₂ : 0 < (K 0 0).im) (hdK : 0 < (K.map Complex.im).det) :
    ∫⁻ x : ℝ, ∫⁻ y : ℝ,
        ENNReal.ofReal (((Matrix.diagonal ![(x : ℂ), (y : ℂ)] - K)⁻¹).map Complex.im).det ≤
      ENNReal.ofReal (Real.pi ^ 2) := by
  set a₁ := (K 0 0).re; set a₂ := (K 0 0).im
  set b₁ := (K 0 1).re; set b₂ := (K 0 1).im
  set c₁ := (K 1 1).re; set c₂ := (K 1 1).im
  set dK := a₂ * c₂ - b₂ ^ 2
  have hdK_eq : (K.map Complex.im).det = dK := by
    rw [Matrix.det_fin_two]; simp only [Matrix.map_apply, hK_symm, a₂, b₂, c₂, dK]; ring
  have hdK_pos : 0 < dK := hdK_eq ▸ hdK
  have hc₂ : 0 < c₂ := pos_of_mul_pos_right (by nlinarith [sq_nonneg b₂] : 0 < a₂ * c₂) ha₂.le
  set Q : ℝ → ℝ := fun u ↦ c₂ * u ^ 2 + 2 * (b₁ * b₂) * u + a₂ * (dK + b₁ ^ 2)
  have hdisc_eq : c₂ * (a₂ * (dK + b₁ ^ 2)) - (b₁ * b₂) ^ 2 = dK * (a₂ * c₂ + b₁ ^ 2) := by
    dsimp only [dK]; ring
  have hQ_disc : 0 < c₂ * (a₂ * (dK + b₁ ^ 2)) - (b₁ * b₂) ^ 2 := by rw [hdisc_eq]; positivity
  have hinner : ∀ x : ℝ,
      ∫⁻ y : ℝ,
          ENNReal.ofReal (((Matrix.diagonal ![(x : ℂ), (y : ℂ)] - K)⁻¹).map Complex.im).det =
        ENNReal.ofReal (Real.pi * dK * (Q (x - a₁))⁻¹) := fun x ↦ by
    obtain ⟨hQ_pos, hw_im, hw_im_pos, hfac⟩ := det_factor_fin_two K hK_symm ha₂ hdK x
    set u := x - a₁
    set z₁ : ℂ := (u : ℂ) - (a₂ : ℂ) * Complex.I
    set w : ℂ := (c₂ : ℂ) * Complex.I + (K 0 1) ^ 2 / z₁
    have hns_z₁ : Complex.normSq z₁ = u ^ 2 + a₂ ^ 2 := by
      rw [Complex.normSq_apply]; simp [z₁]; ring
    have hpt : ∀ y : ℝ,
        ENNReal.ofReal (((Matrix.diagonal ![(x : ℂ), (y : ℂ)] - K)⁻¹).map Complex.im).det =
          ENNReal.ofReal (dK / (u ^ 2 + a₂ ^ 2)) *
            ENNReal.ofReal ((Complex.normSq (((y - c₁ : ℝ) : ℂ) - w))⁻¹) := fun y ↦ by
      obtain ⟨hdet_fac, hne⟩ := hfac y
      have hdiag : (fun i : Fin 2 ↦ ((![x, y] i : ℝ) : ℂ)) = ![(x : ℂ), (y : ℂ)] := by
        ext i; fin_cases i <;> rfl
      have hdet_im := det_im_inv_diagonal_sub ![x, y] K (by rwa [hdiag])
      rw [hdiag, hdK_eq, hdet_fac, map_mul, hns_z₁] at hdet_im
      rw [hdet_im, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      change dK / ((u ^ 2 + a₂ ^ 2) * Complex.normSq (((y - c₁ : ℝ) : ℂ) - w)) = _
      rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hshift :
        ∫⁻ y : ℝ, ENNReal.ofReal ((Complex.normSq (((y - c₁ : ℝ) : ℂ) - w))⁻¹) =
          ∫⁻ v : ℝ, ENNReal.ofReal ((Complex.normSq ((v : ℂ) - w))⁻¹) := by
      simpa [sub_eq_add_neg] using lintegral_add_right_eq_self
        (fun v : ℝ ↦ ENNReal.ofReal ((Complex.normSq ((v : ℂ) - w))⁻¹)) (-c₁)
    rw [hshift, lintegral_inv_normSq_sub_eq hw_im_pos, ← ENNReal.ofReal_mul (by positivity), hw_im]
    congr 1
    change dK / (u ^ 2 + a₂ ^ 2) * (Real.pi / (Q u / (u ^ 2 + a₂ ^ 2))) = _
    have hden : u ^ 2 + a₂ ^ 2 ≠ 0 := by positivity
    have hQne : Q u ≠ 0 := hQ_pos.ne'
    field_simp [hden, hQne]
  simp_rw [hinner]
  have hshift_x :
      ∫⁻ x : ℝ, ENNReal.ofReal (Real.pi * dK * (Q (x - a₁))⁻¹) =
        ∫⁻ u : ℝ, ENNReal.ofReal (Real.pi * dK * (Q u)⁻¹) := by
    simpa [sub_eq_add_neg] using
      lintegral_add_right_eq_self (fun u : ℝ ↦ ENNReal.ofReal (Real.pi * dK * (Q u)⁻¹)) (-a₁)
  rw [hshift_x]
  simp_rw [show ∀ u : ℝ, ENNReal.ofReal (Real.pi * dK * (Q u)⁻¹) =
      ENNReal.ofReal (Real.pi * dK) * ENNReal.ofReal ((Q u)⁻¹) from
    fun _ ↦ ENNReal.ofReal_mul (by positivity)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hQ_int : ∫⁻ u : ℝ, ENNReal.ofReal ((Q u)⁻¹) =
      ENNReal.ofReal (Real.pi / Real.sqrt (c₂ * (a₂ * (dK + b₁ ^ 2)) - (b₁ * b₂) ^ 2)) :=
    lintegral_inv_quadratic_eq hc₂ hQ_disc
  rw [hQ_int, ← ENNReal.ofReal_mul (by positivity), hdisc_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle_rad : dK ≤ Real.sqrt (dK * (a₂ * c₂ + b₁ ^ 2)) := by
    have h1 : dK ^ 2 ≤ dK * (a₂ * c₂ + b₁ ^ 2) := by
      have : dK ≤ a₂ * c₂ + b₁ ^ 2 := by dsimp only [dK]; nlinarith [sq_nonneg b₁, sq_nonneg b₂]
      nlinarith
    exact (Real.sqrt_sq hdK_pos.le).symm.trans_le (Real.sqrt_le_sqrt h1)
  have hsqrt_pos : 0 < Real.sqrt (dK * (a₂ * c₂ + b₁ ^ 2)) := Real.sqrt_pos.mpr (by positivity)
  rw [show Real.pi * dK * (Real.pi / Real.sqrt (dK * (a₂ * c₂ + b₁ ^ 2))) =
      Real.pi ^ 2 * (dK / Real.sqrt (dK * (a₂ * c₂ + b₁ ^ 2))) by ring]
  exact mul_le_of_le_one_right (sq_nonneg Real.pi) ((div_le_one hsqrt_pos).mpr hle_rad)

/-! ### 3. Spectral Representation of Im-Resolvent and 2×2 Schur Complement -/

private lemma real_map_mul {ι κ ν : Type*} [Fintype κ]
    (A : Matrix ι κ ℝ) (B : Matrix κ ν ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma im_map_real_mul_complex_mul_real {ι κ ν : Type*} [Fintype κ] [Fintype ν]
    (A : Matrix ι κ ℝ) (C : Matrix κ ν ℂ) (B : Matrix ν ι ℝ) :
    (A.map Complex.ofReal * C * B.map Complex.ofReal).map Complex.im =
      A * C.map Complex.im * B := by
  ext i j
  simp [Matrix.map_apply, Matrix.mul_apply, Complex.im_sum, Finset.sum_mul]

private lemma resolvent_real_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (E₀ : ℝ) {η : ℝ} (hη : 0 < η) :
    let z : ℂ := (E₀ : ℂ) + (η : ℂ) * Complex.I
    let G : Matrix ι ι ℂ := (H.map Complex.ofReal - z • 1)⁻¹
    let M : Matrix ι ι ℝ := G.map Complex.im
    let μ : ι → ℝ := fun r ↦ η / ((hH.eigenvalues r - E₀) ^ 2 + η ^ 2)
    (H.map Complex.ofReal - z • 1) * G = 1 ∧
      G * (H.map Complex.ofReal - z • 1) = 1 ∧
      Gᵀ = G ∧ Mᵀ = M ∧
      M.trace = ∑ r : ι, μ r ∧
      (M * M).trace = ∑ r : ι, (μ r) ^ 2 ∧
      ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  intro z G M μ
  set U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  set Uℂ : Matrix ι ι ℂ := U.map Complex.ofReal
  set Utℂ : Matrix ι ι ℂ := Uᵀ.map Complex.ofReal
  have hU_Ut : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUt_U : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_Utℂ : Uℂ * Utℂ = 1 := by
    rw [← real_map_mul, hU_Ut]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hUt_Uℂ : Utℂ * Uℂ = 1 := by
    rw [← real_map_mul, hUt_U]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hH_sub : H.map Complex.ofReal - z • 1 =
      Uℂ * Matrix.diagonal (fun r ↦ (hH.eigenvalues r : ℂ) - z) * Utℂ := by
    have hH_spec : H = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] using
        hH.spectral_theorem
    have hHℂ : H.map Complex.ofReal =
        Uℂ * Matrix.diagonal (fun r ↦ (hH.eigenvalues r : ℂ)) * Utℂ := by
      conv_lhs => rw [hH_spec]
      rw [real_map_mul, real_map_mul]; congr 2
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hz1 : z • (1 : Matrix ι ι ℂ) = Uℂ * Matrix.diagonal (fun _ ↦ z) * Utℂ := by
      have hd : Matrix.diagonal (fun _ : ι ↦ z) = z • (1 : Matrix ι ι ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_Utℂ]
    rw [hHℂ, hz1, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  have hne : ∀ r : ι, (hH.eigenvalues r : ℂ) - z ≠ 0 := fun r h ↦ by
    have := congrArg Complex.im h; simp [z, hη.ne'] at this
  set G' : Matrix ι ι ℂ := Uℂ * Matrix.diagonal (fun r ↦ ((hH.eigenvalues r : ℂ) - z)⁻¹) * Utℂ
  have hmul_right : (H.map Complex.ofReal - z • 1) * G' = 1 := by
    rw [hH_sub]
    calc Uℂ * Matrix.diagonal (fun r ↦ (hH.eigenvalues r : ℂ) - z) * Utℂ *
          (Uℂ * Matrix.diagonal (fun r ↦ ((hH.eigenvalues r : ℂ) - z)⁻¹) * Utℂ)
        = Uℂ * Matrix.diagonal (fun r ↦ (hH.eigenvalues r : ℂ) - z) * (Utℂ * Uℂ) *
            Matrix.diagonal (fun r ↦ ((hH.eigenvalues r : ℂ) - z)⁻¹) * Utℂ := by
          simp only [mul_assoc]
      _ = Uℂ * (Matrix.diagonal (fun r ↦ (hH.eigenvalues r : ℂ) - z) *
            Matrix.diagonal (fun r ↦ ((hH.eigenvalues r : ℂ) - z)⁻¹)) * Utℂ := by
          rw [hUt_Uℂ, mul_one]; simp only [mul_assoc]
      _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          have h1 : Matrix.diagonal (fun r ↦ ((hH.eigenvalues r : ℂ) - z) *
              ((hH.eigenvalues r : ℂ) - z)⁻¹) = 1 := by
            convert Matrix.diagonal_one using 2; ext r; exact mul_inv_cancel₀ (hne r)
          rw [h1, mul_one, hU_Utℂ]
  have hdet_ne : (H.map Complex.ofReal - z • 1).det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Matrix.det hmul_right
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hG_eq : G = G' := Matrix.inv_eq_right_inv hmul_right
  have him_entry : ∀ r : ι, (((hH.eigenvalues r : ℂ) - z)⁻¹).im = μ r := fun r ↦ by
    rw [Complex.inv_im, Complex.normSq_apply]
    simp only [z, Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.sub_im,
      Complex.add_im, Complex.mul_im, zero_add, zero_sub, neg_neg, μ]
    ring
  have hM_eq : M = U * Matrix.diagonal μ * Uᵀ := by
    change G.map Complex.im = _
    rw [hG_eq]; dsimp only [G', Uℂ, Utℂ]; rw [im_map_real_mul_complex_mul_real]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp [him_entry]
    · simp [hij]
  refine ⟨hG_eq ▸ hmul_right, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hG_eq]; dsimp only [G', Uℂ, Utℂ]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      show (Uᵀ.map Complex.ofReal)ᵀ = U.map Complex.ofReal by ext i j; simp,
      show (U.map Complex.ofReal)ᵀ = Uᵀ.map Complex.ofReal by ext i j; simp, mul_assoc]
  · rw [hM_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, mul_assoc]
  · rw [hM_eq, Matrix.trace_mul_cycle, hUt_U, one_mul, Matrix.trace_diagonal]
  · have hM2 : M * M = U * Matrix.diagonal (fun r ↦ (μ r) ^ 2) * Uᵀ := by
      rw [hM_eq]
      calc U * Matrix.diagonal μ * Uᵀ * (U * Matrix.diagonal μ * Uᵀ)
          = U * Matrix.diagonal μ * (Uᵀ * U) * Matrix.diagonal μ * Uᵀ := by simp only [mul_assoc]
        _ = U * (Matrix.diagonal μ * Matrix.diagonal μ) * Uᵀ := by
            rw [hUt_U, mul_one]; simp only [mul_assoc]
        _ = U * Matrix.diagonal (fun r ↦ (μ r) ^ 2) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]; simp only [sq]
    rw [hM2, Matrix.trace_mul_cycle, hUt_U, one_mul, Matrix.trace_diagonal]
  · intro v
    rw [hM_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    have hq : (Uᵀ *ᵥ v) ⬝ᵥ (Matrix.diagonal μ *ᵥ (Uᵀ *ᵥ v)) =
        ∑ r : ι, μ r * ((Uᵀ *ᵥ v) r) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hq]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (div_nonneg hη.le (by positivity)) (sq_nonneg _)

private lemma sum_fin_eq_pair_add_compl {n : ℕ} {α : Type*} [AddCommMonoid α]
    {j k : Fin n} (hjk : j ≠ k) (f : Fin n → α) :
    ∑ i : Fin n, f i = f j + f k + ∑ t : {i : Fin n // ¬(i = j ∨ i = k)}, f t.1 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i = j ∨ i = k) f]
  congr 1
  · have hpair : Finset.univ.filter (fun i : Fin n ↦ i = j ∨ i = k) = {j, k} := by ext i; simp
    rw [hpair, Finset.sum_pair hjk]
  · exact Finset.sum_subtype (Finset.univ.filter fun i : Fin n ↦ ¬(i = j ∨ i = k))
      (fun i ↦ by simp) f

private lemma one_le_sum_det_im_resolvent_of_two_le_card {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) {a b : ℝ} (hab : a < b)
    (hcard : 2 ≤ (Finset.univ.filter fun k ↦ hH.eigenvaluesInc k ∈ Set.Icc a b).card) :
    let E₀ : ℝ := (a + b) / 2
    let η : ℝ := (b - a) / 2
    let z : ℂ := (E₀ : ℂ) + (η : ℂ) * Complex.I
    let M : Matrix (Fin n) (Fin n) ℝ := ((H.map Complex.ofReal - z • 1)⁻¹).map Complex.im
    1 ≤ 2 * η ^ 2 *
      ∑ j : Fin n, ∑ k : Fin n, if j = k then 0 else M j j * M k k - M j k ^ 2 := by
  intro E₀ η z M
  have hη : 0 < η := by dsimp only [η]; linarith
  obtain ⟨_, _, _, hM_symm, hM_tr, hM2_tr, _⟩ := resolvent_real_hermitian hH E₀ hη
  set μ : Fin n → ℝ := fun r ↦ η / ((hH.eigenvalues r - E₀) ^ 2 + η ^ 2)
  have hμ_nonneg : ∀ r : Fin n, 0 ≤ μ r := fun r ↦ div_nonneg hη.le (by positivity)
  have hM_id : (M.trace) ^ 2 - (M * M).trace =
      ∑ j : Fin n, ∑ k : Fin n, if j = k then 0 else M j j * M k k - M j k ^ 2 := by
    have htr2 : (M.trace) ^ 2 = ∑ j : Fin n, ∑ k : Fin n, M j j * M k k := by
      rw [sq, Matrix.trace]; simp only [Matrix.diag_apply, Finset.sum_mul_sum]
    have hM2 : (M * M).trace = ∑ j : Fin n, ∑ k : Fin n, M j k ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hkj : M k j = M j k := congrFun (congrFun hM_symm j) k
      rw [hkj, sq]
    rw [htr2, hM2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hjk
    · subst hjk; ring
    · rfl
  have hμ_id : (M.trace) ^ 2 - (M * M).trace =
      ∑ r : Fin n, ∑ s : Fin n, if r = s then 0 else μ r * μ s := by
    rw [hM_tr, hM2_tr, sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show (μ r) ^ 2 = ∑ s : Fin n, if r = s then μ r * μ s else 0 by simp [sq],
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> ring
  set e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans Fin.revPerm
  set S : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ hH.eigenvalues r ∈ Set.Icc a b
  have hScard : 2 ≤ S.card := by
    have hbij : S.card =
        (Finset.univ.filter fun k ↦ hH.eigenvaluesInc k ∈ Set.Icc a b).card := by
      refine Finset.card_bij (fun r _ ↦ e r) (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
        (fun k hk ↦ ⟨e.symm k, ?_, e.apply_symm_apply k⟩)
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        simpa [e, IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues] using hr
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        simpa [e, IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues] using hk
    omega
  obtain ⟨r₁, hr₁, r₂, hr₂, hr₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hμ_low : ∀ r ∈ S, (2 * η)⁻¹ ≤ μ r := fun r hr ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc] at hr
    have hden : (hH.eigenvalues r - E₀) ^ 2 + η ^ 2 ≤ 2 * η ^ 2 := by
      have h1 : -η ≤ hH.eigenvalues r - E₀ := by dsimp only [E₀, η]; linarith
      have h2 : hH.eigenvalues r - E₀ ≤ η := by dsimp only [E₀, η]; linarith
      nlinarith
    calc (2 * η)⁻¹ = η / (2 * η ^ 2) := by field_simp [hη.ne']
      _ ≤ η / ((hH.eigenvalues r - E₀) ^ 2 + η ^ 2) :=
        div_le_div_of_nonneg_left hη.le (by positivity) hden
  have hpair_ge : (2 * η ^ 2)⁻¹ ≤ ∑ r : Fin n, ∑ s : Fin n, if r = s then 0 else μ r * μ s := by
    have hsingle : ∀ r s : Fin n, r ≠ s →
        μ r * μ s ≤ ∑ s' : Fin n, if r = s' then 0 else μ r * μ s' := fun r s hrs ↦ by
      simpa [hrs] using Finset.single_le_sum
        (f := fun s' : Fin n ↦ if r = s' then 0 else μ r * μ s')
        (fun s' _ ↦ by split_ifs <;> [exact le_rfl; exact mul_nonneg (hμ_nonneg r) (hμ_nonneg s')])
        (Finset.mem_univ s)
    have htwo :
        (∑ s : Fin n, if r₁ = s then 0 else μ r₁ * μ s) +
          (∑ s : Fin n, if r₂ = s then 0 else μ r₂ * μ s) ≤
          ∑ r : Fin n, ∑ s : Fin n, if r = s then 0 else μ r * μ s := by
      rw [← Finset.sum_pair (f := fun r ↦ ∑ s : Fin n, if r = s then 0 else μ r * μ s) hr₁₂]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ ↦
        Finset.sum_nonneg fun s _ ↦ by
          split_ifs <;> [exact le_rfl; exact mul_nonneg (hμ_nonneg r) (hμ_nonneg s)]
    have hprod : (4 * η ^ 2)⁻¹ ≤ μ r₁ * μ r₂ := by
      calc (4 * η ^ 2)⁻¹ = (2 * η)⁻¹ * (2 * η)⁻¹ := by field_simp [hη.ne']; ring
        _ ≤ μ r₁ * μ r₂ :=
          mul_le_mul (hμ_low r₁ hr₁) (hμ_low r₂ hr₂) (by positivity) (hμ_nonneg r₁)
    have hsum2 : (2 * η ^ 2)⁻¹ ≤ μ r₁ * μ r₂ + μ r₂ * μ r₁ := by
      have : (2 * η ^ 2)⁻¹ = (4 * η ^ 2)⁻¹ + (4 * η ^ 2)⁻¹ := by field_simp [hη.ne']; ring
      linarith [mul_comm (μ r₁) (μ r₂)]
    exact hsum2.trans ((add_le_add (hsingle r₁ r₂ hr₁₂) (hsingle r₂ r₁ hr₁₂.symm)).trans htwo)
  rw [← hM_id, hμ_id]
  have hmul := mul_le_mul_of_nonneg_left hpair_ge (by positivity : (0 : ℝ) ≤ 2 * η ^ 2)
  rwa [mul_inv_cancel₀ (by positivity)] at hmul

private def schurMatrix {n : ℕ} (B₀ : Matrix (Fin n) (Fin n) ℝ) (z : ℂ)
    {j k : Fin n} (xc : {i : Fin n // ¬(i = j ∨ i = k)} → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let idx : Fin 2 → Fin n := ![j, k]
  let T := {i : Fin n // ¬(i = j ∨ i = k)}
  let Hcc : Matrix T T ℝ := Matrix.of fun s t ↦ B₀ s.1 t.1 + if s = t then xc s else 0
  let R : Matrix T T ℂ := (Hcc.map Complex.ofReal - z • 1)⁻¹
  let Bsc : Matrix (Fin 2) T ℝ := Matrix.of fun a t ↦ B₀ (idx a) t.1
  let Bss : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ B₀ (idx a) (idx b)
  z • 1 - Bss.map Complex.ofReal + Bsc.map Complex.ofReal * R * Bscᵀ.map Complex.ofReal

private lemma schurMatrix_symm_im_pos {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.IsHermitian) (E₀ : ℝ) {η : ℝ} (hη : 0 < η) {j k : Fin n}
    (xc : {i : Fin n // ¬(i = j ∨ i = k)} → ℝ) :
    let z : ℂ := (E₀ : ℂ) + (η : ℂ) * Complex.I
    let K : Matrix (Fin 2) (Fin 2) ℂ := schurMatrix B₀ z xc
    K 0 1 = K 1 0 ∧ 0 < (K 0 0).im ∧ 0 < (K.map Complex.im).det := by
  intro z K
  set idx : Fin 2 → Fin n := ![j, k]
  let T := {i : Fin n // ¬(i = j ∨ i = k)}
  set Hcc : Matrix T T ℝ := Matrix.of fun s t ↦ B₀ s.1 t.1 + if s = t then xc s else 0
  set R : Matrix T T ℂ := (Hcc.map Complex.ofReal - z • 1)⁻¹
  set Bsc : Matrix (Fin 2) T ℝ := Matrix.of fun a t ↦ B₀ (idx a) t.1
  set Bss : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ B₀ (idx a) (idx b)
  have hB₀_symm : ∀ a b : Fin n, B₀ b a = B₀ a b := fun a b ↦ by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      congrFun (congrFun hB₀.eq a) b
  have hHcc_herm : Hcc.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext s t; by_cases hst : s = t
    · subst hst; simp [Hcc]
    · simp [Hcc, hB₀_symm, hst, Ne.symm hst]
  obtain ⟨_, _, hR_symm, _, _, _, hR_psd⟩ := resolvent_real_hermitian hHcc_herm E₀ hη
  have hK_def : K = z • 1 - Bss.map Complex.ofReal +
      Bsc.map Complex.ofReal * R * Bscᵀ.map Complex.ofReal := rfl
  have hK_symm : Kᵀ = K := by
    rw [hK_def, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul, hR_symm,
      show (Bss.map Complex.ofReal)ᵀ = Bss.map Complex.ofReal by ext a b; simp [Bss, hB₀_symm],
      show (Bscᵀ.map Complex.ofReal)ᵀ = Bsc.map Complex.ofReal by ext a b; simp,
      show (Bsc.map Complex.ofReal)ᵀ = Bscᵀ.map Complex.ofReal by ext a b; simp, Matrix.mul_assoc]
  have hK01 : K 0 1 = K 1 0 := by
    have h := congrFun (congrFun hK_symm 0) 1
    simpa [Matrix.transpose_apply] using h.symm
  have hKim : K.map Complex.im =
      η • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Bsc * R.map Complex.im * Bscᵀ := by
    have him_prod := im_map_real_mul_complex_mul_real Bsc R Bscᵀ
    ext a b
    have hent := congrFun (congrFun him_prod a) b
    rw [hK_def]
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero, Matrix.one_apply, z] at hent ⊢
    rw [hent]; by_cases hab : a = b <;> simp [hab]
  have hKim_quad : ∀ v : Fin 2 → ℝ, η * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K.map Complex.im *ᵥ v) := fun v ↦ by
    rw [hKim, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    have hnonneg : 0 ≤ v ⬝ᵥ ((Bsc * R.map Complex.im * Bscᵀ) *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
      exact hR_psd (Bscᵀ *ᵥ v)
    linarith
  set P : Matrix (Fin 2) (Fin 2) ℝ := K.map Complex.im
  have hP01 : P 0 1 = P 1 0 := by simp [P, hK01]
  have hP00 : 0 < P 0 0 := by
    have h := hKim_quad ![1, 0]
    simp only [P, dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_mul] at h
    linarith
  have hPdet : 0 < P.det := by
    have h := hKim_quad ![-P 0 1, P 0 0]
    have hdot : ![-P 0 1, P 0 0] ⬝ᵥ ![-P 0 1, P 0 0] = P 0 1 ^ 2 + P 0 0 ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hquad : ![-P 0 1, P 0 0] ⬝ᵥ (P *ᵥ ![-P 0 1, P 0 0]) = P 0 0 * P.det := by
      rw [Matrix.det_fin_two]
      simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, hP01]
      ring
    rw [hdot, hquad] at h
    have hpos_lhs : 0 < η * (P 0 1 ^ 2 + P 0 0 ^ 2) := mul_pos hη (by positivity)
    exact pos_of_mul_pos_right (hpos_lhs.trans_le h) hP00.le
  exact ⟨hK01, hP00, hPdet⟩

private lemma schurMatrix_minor_eq {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.IsHermitian) (E₀ : ℝ) {η : ℝ} (hη : 0 < η) {j k : Fin n} (hjk : j ≠ k)
    (xc : {i : Fin n // ¬(i = j ∨ i = k)} → ℝ)
    (x : Fin n → ℝ) (hx : ∀ t : {i : Fin n // ¬(i = j ∨ i = k)}, x t.1 = xc t) :
    let z : ℂ := (E₀ : ℂ) + (η : ℂ) * Complex.I
    let M : Matrix (Fin n) (Fin n) ℝ :=
      (((B₀ + Matrix.diagonal x).map Complex.ofReal - z • 1)⁻¹).map Complex.im
    M j j * M k k - M j k ^ 2 =
      (((Matrix.diagonal ![(x j : ℂ), (x k : ℂ)] - schurMatrix B₀ z xc)⁻¹).map Complex.im).det := by
  intro z M
  set idx : Fin 2 → Fin n := ![j, k]
  let T := {i : Fin n // ¬(i = j ∨ i = k)}
  set Hcc : Matrix T T ℝ := Matrix.of fun s t ↦ B₀ s.1 t.1 + if s = t then xc s else 0
  set R : Matrix T T ℂ := (Hcc.map Complex.ofReal - z • 1)⁻¹
  set Bsc : Matrix (Fin 2) T ℝ := Matrix.of fun a t ↦ B₀ (idx a) t.1
  set Bss : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ B₀ (idx a) (idx b)
  set K : Matrix (Fin 2) (Fin 2) ℂ := schurMatrix B₀ z xc
  have hB₀_symm : ∀ a b : Fin n, B₀ b a = B₀ a b := fun a b ↦ by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      congrFun (congrFun hB₀.eq a) b
  have hHcc_herm : Hcc.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext s t; by_cases hst : s = t
    · subst hst; simp [Hcc]
    · simp [Hcc, hB₀_symm, hst, Ne.symm hst]
  obtain ⟨_, hR_left, _, _, _, _, _⟩ := resolvent_real_hermitian hHcc_herm E₀ hη
  set H : Matrix (Fin n) (Fin n) ℝ := B₀ + Matrix.diagonal x
  set G : Matrix (Fin n) (Fin n) ℂ := (H.map Complex.ofReal - z • 1)⁻¹
  obtain ⟨hG_right, _, _, hM_symm, _, _, _⟩ :=
    resolvent_real_hermitian (hB₀.add (isHermitian_diagonal x)) E₀ hη
  set Gss : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b ↦ G (idx a) (idx b)
  set Gcs : Matrix T (Fin 2) ℂ := Matrix.of fun t b ↦ G t.1 (idx b)
  have hidx_ne : ∀ (t : T) (b : Fin 2), t.1 ≠ idx b := fun t b ↦ by
    fin_cases b
    · exact fun h ↦ t.2 (Or.inl h)
    · exact fun h ↦ t.2 (Or.inr h)
  have hrow_c : (Hcc.map Complex.ofReal - z • 1) * Gcs + Bscᵀ.map Complex.ofReal * Gss = 0 := by
    ext t b
    have h1 := congrFun (congrFun hG_right t.1) (idx b)
    simp only [Matrix.mul_apply, Matrix.one_apply, hidx_ne t b, ↓reduceIte] at h1
    rw [sum_fin_eq_pair_add_compl hjk] at h1
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]
    rw [← h1, add_comm]
    congr 1
    · have htj : t.1 ≠ j := fun h ↦ t.2 (Or.inl h)
      have htk : t.1 ≠ k := fun h ↦ t.2 (Or.inr h)
      simp [Bsc, Gss, idx, G, H, z, htj, htk, hB₀_symm, Function.swap]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases h : t = s
      · subst h; simp [Hcc, Gcs, G, H, z, hx t]
      · have hne : t.1 ≠ s.1 := fun heq ↦ h (Subtype.ext heq)
        simp [Hcc, Gcs, G, H, z, h, hne]
  have hGcs_eq : Gcs = -(R * (Bscᵀ.map Complex.ofReal * Gss)) := by
    have h1 : (Hcc.map Complex.ofReal - z • 1) * Gcs = -(Bscᵀ.map Complex.ofReal * Gss) :=
      eq_neg_of_add_eq_zero_left hrow_c
    calc Gcs = (1 : Matrix T T ℂ) * Gcs := (Matrix.one_mul Gcs).symm
      _ = R * ((Hcc.map Complex.ofReal - z • 1) * Gcs) := by rw [← Matrix.mul_assoc, hR_left]
      _ = -(R * (Bscᵀ.map Complex.ofReal * Gss)) := by rw [h1, Matrix.mul_neg]
  have hrow_s :
      (Matrix.diagonal ![(x j : ℂ), (x k : ℂ)] + Bss.map Complex.ofReal - z • 1) * Gss +
        Bsc.map Complex.ofReal * Gcs = 1 := by
    ext a b
    have h1 := congrFun (congrFun hG_right (idx a)) (idx b)
    have hidx_inj : (idx a = idx b) ↔ (a = b) := by
      fin_cases a <;> fin_cases b <;> simp [idx, hjk, hjk.symm]
    simp only [Matrix.mul_apply, Matrix.one_apply, hidx_inj] at h1
    rw [sum_fin_eq_pair_add_compl hjk] at h1
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
    rw [← h1]
    congr 1
    · fin_cases a <;> simp [idx, Bss, Gss, G, H, z, hjk, hjk.symm, add_comm]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hne : idx a ≠ t.1 := (hidx_ne t a).symm
      simp [Bsc, Gcs, G, H, z, hne]
  have hschur_mul : (Matrix.diagonal ![(x j : ℂ), (x k : ℂ)] - K) * Gss = 1 := by
    have hrew : Matrix.diagonal ![(x j : ℂ), (x k : ℂ)] - K =
        (Matrix.diagonal ![(x j : ℂ), (x k : ℂ)] + Bss.map Complex.ofReal - z • 1) -
          Bsc.map Complex.ofReal * R * Bscᵀ.map Complex.ofReal := by
      dsimp only [K, schurMatrix]; abel
    rw [hrew, Matrix.sub_mul, sub_eq_add_neg]
    simpa [hGcs_eq, Matrix.mul_neg, Matrix.mul_assoc] using hrow_s
  have hinv : (Matrix.diagonal ![(x j : ℂ), (x k : ℂ)] - schurMatrix B₀ z xc)⁻¹ = Gss :=
    Matrix.inv_eq_right_inv hschur_mul
  rw [hinv, Matrix.det_fin_two]
  have hGkj : (G k j).im = (G j k).im := congrFun (congrFun hM_symm j) k
  simp only [Gss, Matrix.map_apply, Matrix.of_apply, idx, Matrix.cons_val_zero,
    Matrix.cons_val_one, hGkj]
  change (G j j).im * (G k k).im - (G j k).im ^ 2 =
    (G j j).im * (G k k).im - (G j k).im * (G j k).im
  ring

/-! ### 4. Measure-Splitting Tonelli Argument, Scaling, and Minami's Estimate -/

private lemma measurable_det_im_resolvent_minor {n : ℕ} (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (hB₀ : B₀.IsHermitian) (E₀ : ℝ) {η : ℝ} (hη : 0 < η) (j k : Fin n) :
    Measurable fun x : Fin n → ℝ ↦
      let z : ℂ := (E₀ : ℂ) + (η : ℂ) * Complex.I
      let M : Matrix (Fin n) (Fin n) ℝ :=
        (((B₀ + Matrix.diagonal x).map Complex.ofReal - z • 1)⁻¹).map Complex.im
      ENNReal.ofReal (M j j * M k k - M j k ^ 2) := by
  set z : ℂ := (E₀ : ℂ) + (η : ℂ) * Complex.I
  set A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℂ :=
    fun x ↦ (B₀ + Matrix.diagonal x).map Complex.ofReal - z • 1
  have hA_cont : Continuous A :=
    ((continuous_const.add continuous_id.matrix_diagonal).matrix_map Complex.continuous_ofReal).sub
      continuous_const
  have hdet_ne : ∀ x : Fin n → ℝ, (A x).det ≠ 0 := fun x h0 ↦ by
    obtain ⟨hR, _, _, _, _, _, _⟩ :=
      resolvent_real_hermitian (hB₀.add (isHermitian_diagonal x)) E₀ hη
    have h1 := congrArg Matrix.det hR
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hG_cont : Continuous fun x : Fin n → ℝ ↦ (A x)⁻¹ := by
    have hrew : (fun x : Fin n → ℝ ↦ (A x)⁻¹) = fun x ↦ ((A x).det)⁻¹ • (A x).adjugate := by
      ext x i r; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hrew]
    exact (hA_cont.matrix_det.inv₀ hdet_ne).smul hA_cont.matrix_adjugate
  have hM_cont : ∀ p q : Fin n, Continuous fun x : Fin n → ℝ ↦ ((A x)⁻¹).map Complex.im p q :=
    fun p q ↦ Complex.continuous_im.comp (hG_cont.matrix_elem p q)
  exact (ENNReal.continuous_ofReal.comp
    (((hM_cont j j).mul (hM_cont k k)).sub ((hM_cont j k).pow 2))).measurable

private lemma lintegral_minor_pi_le {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.IsHermitian)
    (E₀ : ℝ) {η : ℝ} (hη : 0 < η) {j k : Fin n} (hjk : j ≠ k)
    {ρ : ℝ → ℝ} {M : ℝ} (hρ_meas : AEMeasurable ρ volume) (hρ_le : ∀ᵐ x ∂volume, ρ x ≤ M)
    (hprob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x))) :
    let z : ℂ := (E₀ : ℂ) + (η : ℂ) * Complex.I
    let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
    ∫⁻ x : Fin n → ℝ,
        ENNReal.ofReal (
          let R := (((B₀ + Matrix.diagonal x).map Complex.ofReal - z • 1)⁻¹).map Complex.im
          R j j * R k k - R j k ^ 2) ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
      ENNReal.ofReal (M ^ 2 * Real.pi ^ 2) := by
  intro z μ
  have : IsProbabilityMeasure μ := hprob
  set f : (Fin n → ℝ) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (
      let R := (((B₀ + Matrix.diagonal x).map Complex.ofReal - z • 1)⁻¹).map Complex.im
      R j j * R k k - R j k ^ 2)
  have hf_meas : Measurable f := measurable_det_im_resolvent_minor B₀ hB₀ E₀ hη j k
  set p : Fin n → Prop := fun i ↦ i = j ∨ i = k
  set T := {i : Fin n // ¬p i}
  set e_pair : Fin 2 ≃ {i : Fin n // p i} :=
    { toFun := fun a ↦ if a = 0 then ⟨j, Or.inl rfl⟩ else ⟨k, Or.inr rfl⟩
      invFun := fun i ↦ if i.1 = j then 0 else 1
      left_inv := fun a ↦ by fin_cases a <;> simp [hjk.symm]
      right_inv := fun ⟨i, hi⟩ ↦ by rcases hi with rfl | rfl <;> simp [hjk.symm] }
  set e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) p
  set e₂ : ({i : Fin n // p i} → ℝ) ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : {i : Fin n // p i} ↦ ℝ) e_pair).symm.trans
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ))
  set e : (Fin n → ℝ) ≃ᵐ (ℝ × ℝ) × (T → ℝ) := e₁.trans (e₂.prodCongr (MeasurableEquiv.refl _))
  have he : MeasurePreserving e (Measure.pi fun _ : Fin n ↦ μ)
      ((μ.prod μ).prod (Measure.pi fun _ : T ↦ μ)) :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ μ) p).trans
      ((((measurePreserving_piCongrLeft (fun _ : {i : Fin n // p i} ↦ μ) e_pair).symm _).trans
        (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ μ))).prod (MeasurePreserving.id _))
  rw [← (he.symm e).lintegral_comp_emb e.symm.measurableEmbedding f]
  have hcomp_meas : Measurable fun w : (ℝ × ℝ) × (T → ℝ) ↦ f (e.symm w) :=
    hf_meas.comp e.symm.measurable
  rw [lintegral_prod_symm _ hcomp_meas.aemeasurable]
  have hinner_le : ∀ xc : T → ℝ,
      ∫⁻ xy : ℝ × ℝ, f (e.symm (xy, xc)) ∂(μ.prod μ) ≤ ENNReal.ofReal (M ^ 2 * Real.pi ^ 2) := by
    intro xc
    have hmeas_xc : Measurable fun xy : ℝ × ℝ ↦ f (e.symm (xy, xc)) :=
      hcomp_meas.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_prod (fun xy : ℝ × ℝ ↦ f (e.symm (xy, xc))) hmeas_xc.aemeasurable]
    obtain ⟨hK_symm, hK00, hKdet⟩ := schurMatrix_symm_im_pos hB₀ E₀ hη (j := j) (k := k) xc
    set K : Matrix (Fin 2) (Fin 2) ℂ := schurMatrix B₀ z xc
    have hpt : ∀ xj xk : ℝ,
        f (e.symm ((xj, xk), xc)) =
          ENNReal.ofReal
            (((Matrix.diagonal ![(xj : ℂ), (xk : ℂ)] - K)⁻¹).map Complex.im).det := fun xj xk ↦ by
      set x := e.symm ((xj, xk), xc)
      have hex : ((x j, x k), fun t : T ↦ x t.1) = ((xj, xk), xc) :=
        e.apply_symm_apply ((xj, xk), xc)
      have hj_ev : x j = xj := congrArg (fun u ↦ u.1.1) hex
      have hk_ev : x k = xk := congrArg (fun u ↦ u.1.2) hex
      have hc_ev : ∀ t : T, x t.1 = xc t := fun t ↦ congrFun (congrArg Prod.snd hex) t
      have hS := schurMatrix_minor_eq hB₀ E₀ hη hjk xc x hc_ev
      rw [hj_ev, hk_ev] at hS
      dsimp only [f]
      rw [hS]
    simp_rw [hpt]
    have hρ_aem : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (ρ x)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable hρ_meas
    have hρ_fin : ∀ᵐ x ∂volume, ENNReal.ofReal (ρ x) < ∞ :=
      Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    have hρ_bd : ∀ᵐ x ∂volume, ENNReal.ofReal (ρ x) ≤ ENNReal.ofReal M :=
      hρ_le.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx
    have hstep1 : ∀ xj : ℝ,
        ∫⁻ xk : ℝ,
            ENNReal.ofReal
              (((Matrix.diagonal ![(xj : ℂ), (xk : ℂ)] - K)⁻¹).map Complex.im).det ∂μ ≤
          ENNReal.ofReal M *
            ∫⁻ xk : ℝ,
              ENNReal.ofReal
                (((Matrix.diagonal ![(xj : ℂ), (xk : ℂ)] - K)⁻¹).map Complex.im).det := fun xj ↦ by
      rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ volume hρ_aem hρ_fin,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono_ae (hρ_bd.mono fun xk hxk ↦ by dsimp only [Pi.mul_apply]; gcongr)
    calc ∫⁻ xj : ℝ, ∫⁻ xk : ℝ,
            ENNReal.ofReal
              (((Matrix.diagonal ![(xj : ℂ), (xk : ℂ)] - K)⁻¹).map Complex.im).det ∂μ ∂μ
        ≤ ∫⁻ xj : ℝ, (ENNReal.ofReal M *
            ∫⁻ xk : ℝ, ENNReal.ofReal
              (((Matrix.diagonal ![(xj : ℂ), (xk : ℂ)] - K)⁻¹).map Complex.im).det) ∂μ :=
          lintegral_mono hstep1
      _ = ∫⁻ xj : ℝ, ENNReal.ofReal (ρ xj) * (ENNReal.ofReal M *
            ∫⁻ xk : ℝ, ENNReal.ofReal
              (((Matrix.diagonal ![(xj : ℂ), (xk : ℂ)] - K)⁻¹).map Complex.im).det) :=
          lintegral_withDensity_eq_lintegral_mul_non_measurable₀ volume hρ_aem hρ_fin _
      _ ≤ ∫⁻ xj : ℝ, ENNReal.ofReal M * (ENNReal.ofReal M *
            ∫⁻ xk : ℝ, ENNReal.ofReal
              (((Matrix.diagonal ![(xj : ℂ), (xk : ℂ)] - K)⁻¹).map Complex.im).det) :=
          lintegral_mono_ae (hρ_bd.mono fun xj hxj ↦ by gcongr)
      _ = ENNReal.ofReal M * (ENNReal.ofReal M *
            ∫⁻ xj : ℝ, ∫⁻ xk : ℝ, ENNReal.ofReal
              (((Matrix.diagonal ![(xj : ℂ), (xk : ℂ)] - K)⁻¹).map Complex.im).det) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal M * (ENNReal.ofReal M * ENNReal.ofReal (Real.pi ^ 2)) := by
          have := lintegral_det_im_inv_diagonal_sub_le K hK_symm hK00 hKdet; gcongr
      _ ≤ ENNReal.ofReal (M ^ 2 * Real.pi ^ 2) := by
          rw [← mul_assoc]
          have hM2 : ENNReal.ofReal M * ENNReal.ofReal M ≤ ENNReal.ofReal (M ^ 2) := by
            rcases le_or_gt 0 M with hM | hM
            · rw [← ENNReal.ofReal_mul hM, sq]
            · simp [ENNReal.ofReal_eq_zero.mpr hM.le]
          calc ENNReal.ofReal M * ENNReal.ofReal M * ENNReal.ofReal (Real.pi ^ 2)
              ≤ ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (Real.pi ^ 2) := by gcongr
            _ = ENNReal.ofReal (M ^ 2 * Real.pi ^ 2) := (ENNReal.ofReal_mul (sq_nonneg M)).symm
  calc ∫⁻ xc : T → ℝ, ∫⁻ xy : ℝ × ℝ, f (e.symm (xy, xc)) ∂(μ.prod μ) ∂(Measure.pi fun _ : T ↦ μ)
      ≤ ∫⁻ _ : T → ℝ, ENNReal.ofReal (M ^ 2 * Real.pi ^ 2) ∂(Measure.pi fun _ : T ↦ μ) :=
        lintegral_mono hinner_le
    _ = ENNReal.ofReal (M ^ 2 * Real.pi ^ 2) := by simp

private lemma minami_estimate_unit_strict {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B₀ : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.IsHermitian)
    {d : Fin n → Ω → ℝ} (hd_meas : ∀ i, AEMeasurable (d i) P)
    (hd_indep : iIndepFun d P)
    {ρ : ℝ → ℝ} {M : ℝ} (hρ_meas : AEMeasurable ρ volume) (hρ_le : ∀ᵐ x ∂volume, ρ x ≤ M)
    (hd_law : ∀ i, P.map (d i) = volume.withDensity fun x ↦ ENNReal.ofReal (ρ x))
    {a b : ℝ} (hab : a < b) :
    (P {ω | 2 ≤ (Finset.univ.filter fun k ↦
        (hB₀.add (isHermitian_diagonal fun i ↦ d i ω)).eigenvaluesInc k ∈
          Set.Icc a b).card}).toReal ≤
      Real.pi ^ 2 / 2 * (M * (b - a) * n) ^ 2 := by
  by_cases hn : 2 ≤ n
  · set μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
    have hprob_μ : IsProbabilityMeasure μ := by
      have hi₀ : Fin n := ⟨0, by omega⟩
      refine ⟨?_⟩
      rw [← hd_law hi₀, Measure.map_apply_of_aemeasurable (hd_meas hi₀) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    set X : Ω → (Fin n → ℝ) := fun ω i ↦ d i ω
    have hX_meas : AEMeasurable X P := AEMeasurable.of_eval hd_meas
    have hX_law : P.map X = Measure.pi fun _ : Fin n ↦ μ := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map hd_meas).mp hd_indep]
      congr 1; funext i; exact hd_law i
    set E : Set (Fin n → ℝ) := {x | 2 ≤ (Finset.univ.filter fun k ↦
      (hB₀.add (isHermitian_diagonal x)).eigenvaluesInc k ∈ Set.Icc a b).card}
    have hE_meas : MeasurableSet E := by
      have heig_meas : ∀ k : Fin (Fintype.card (Fin n)),
          Measurable fun x : Fin n → ℝ ↦ (hB₀.add (isHermitian_diagonal x)).eigenvaluesInc k := by
        intro k
        have hsub : Continuous fun x : Fin n → ℝ ↦
            (⟨B₀ + Matrix.diagonal x, hB₀.add (isHermitian_diagonal x)⟩ :
              {A : Matrix (Fin n) (Fin n) ℝ // A.IsHermitian}) :=
          (continuous_const.add continuous_id.matrix_diagonal).subtype_mk _
        exact ((continuous_apply k.rev).comp (Matrix.continuous_eigenvalues₀.comp hsub)).measurable
      have hcard_meas : Measurable fun x : Fin n → ℝ ↦
          (Finset.univ.filter fun k ↦
            (hB₀.add (isHermitian_diagonal x)).eigenvaluesInc k ∈ Set.Icc a b).card := by
        have hrew : (fun x : Fin n → ℝ ↦
            (Finset.univ.filter fun k ↦
              (hB₀.add (isHermitian_diagonal x)).eigenvaluesInc k ∈ Set.Icc a b).card) =
            fun x ↦ ∑ k : Fin (Fintype.card (Fin n)),
              if (hB₀.add (isHermitian_diagonal x)).eigenvaluesInc k ∈ Set.Icc a b then
                1 else 0 := by
          ext x; rw [Finset.card_filter]
        rw [hrew]
        exact Finset.measurable_sum _ fun k _ ↦
          measurable_const.ite (measurableSet_Icc.preimage (heig_meas k)) measurable_const
      exact measurableSet_Ici.preimage hcard_meas
    set E₀ : ℝ := (a + b) / 2
    set η : ℝ := (b - a) / 2
    have hη : 0 < η := by dsimp only [η]; linarith
    set z : ℂ := (E₀ : ℂ) + (η : ℂ) * Complex.I
    set g : Fin n → Fin n → (Fin n → ℝ) → ℝ≥0∞ := fun j k x ↦
      if j = k then 0 else
        ENNReal.ofReal (
          let R := (((B₀ + Matrix.diagonal x).map Complex.ofReal - z • 1)⁻¹).map Complex.im
          R j j * R k k - R j k ^ 2)
    have hpt : ∀ x : Fin n → ℝ,
        E.indicator (1 : (Fin n → ℝ) → ℝ≥0∞) x ≤
          ENNReal.ofReal (2 * η ^ 2) * ∑ j : Fin n, ∑ k : Fin n, g j k x := fun x ↦ by
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        have hbound := one_le_sum_det_im_resolvent_of_two_le_card
          (hB₀.add (isHermitian_diagonal x)) hab hx
        have hnonneg : ∀ j k : Fin n, 0 ≤
            (if j = k then (0 : ℝ) else
              let R := (((B₀ + Matrix.diagonal x).map Complex.ofReal - z • 1)⁻¹).map Complex.im
              R j j * R k k - R j k ^ 2) := fun j k ↦ by
          split_ifs with hjk
          · exact le_rfl
          · obtain ⟨hK_symm, hK00, hKdet⟩ :=
              schurMatrix_symm_im_pos hB₀ E₀ hη (j := j) (k := k) (fun t ↦ x t.1)
            rw [schurMatrix_minor_eq hB₀ E₀ hη hjk (fun t ↦ x t.1) x (fun _ ↦ rfl)]
            set K := schurMatrix B₀ z (fun t ↦ x t.1)
            obtain ⟨_, _, _, hfac⟩ := det_factor_fin_two K hK_symm hK00 hKdet (x j)
            have hdiag : (fun i : Fin 2 ↦ ((![x j, x k] i : ℝ) : ℂ)) =
                ![(x j : ℂ), (x k : ℂ)] := by ext i; fin_cases i <;> rfl
            have hdet := det_im_inv_diagonal_sub ![x j, x k] K
              (by rw [hdiag]; exact (hfac (x k)).2)
            rw [hdiag] at hdet; rw [hdet]
            exact div_nonneg hKdet.le (Complex.normSq_nonneg _)
        have hsum_ofReal :
            ENNReal.ofReal (2 * η ^ 2 *
                ∑ j : Fin n, ∑ k : Fin n, if j = k then (0 : ℝ) else
                  let R := (((B₀ + Matrix.diagonal x).map Complex.ofReal - z • 1)⁻¹).map Complex.im
                  R j j * R k k - R j k ^ 2) =
              ENNReal.ofReal (2 * η ^ 2) * ∑ j : Fin n, ∑ k : Fin n, g j k x := by
          rw [ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hnonneg j k)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hnonneg j k)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [g]; split_ifs <;> simp
        rw [← hsum_ofReal]
        exact ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_le_ofReal hbound)
      · rw [Set.indicator_of_notMem hx]; exact bot_le
    have hg_meas : ∀ j k : Fin n, Measurable (g j k) := fun j k ↦ by
      dsimp only [g]; split_ifs
      · exact measurable_const
      · exact measurable_det_im_resolvent_minor B₀ hB₀ E₀ hη j k
    have hP_le : P (X ⁻¹' E) ≤ ENNReal.ofReal (Real.pi ^ 2 / 2 * (M * (b - a) * n) ^ 2) := by
      rw [← Measure.map_apply_of_aemeasurable hX_meas hE_meas, hX_law,
        ← lintegral_indicator_one hE_meas]
      calc ∫⁻ x : Fin n → ℝ, E.indicator 1 x ∂(Measure.pi fun _ : Fin n ↦ μ)
          ≤ ∫⁻ x : Fin n → ℝ,
              ENNReal.ofReal (2 * η ^ 2) * ∑ j : Fin n, ∑ k : Fin n, g j k x
                ∂(Measure.pi fun _ : Fin n ↦ μ) := lintegral_mono hpt
        _ = ENNReal.ofReal (2 * η ^ 2) *
              ∑ j : Fin n, ∑ k : Fin n, ∫⁻ x : Fin n → ℝ, g j k x
                ∂(Measure.pi fun _ : Fin n ↦ μ) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1
            rw [lintegral_finsetSum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ hg_meas j k]
            exact Finset.sum_congr rfl fun j _ ↦ lintegral_finsetSum _ fun k _ ↦ hg_meas j k
        _ ≤ ENNReal.ofReal (2 * η ^ 2) *
              ∑ j : Fin n, ∑ k : Fin n, ENNReal.ofReal (M ^ 2 * Real.pi ^ 2) := by
            gcongr with j _ k _
            dsimp only [g]; split_ifs with hjk
            · simp
            · exact lintegral_minor_pi_le hB₀ E₀ hη hjk hρ_meas hρ_le hprob_μ
        _ = ENNReal.ofReal (Real.pi ^ 2 / 2 * (M * (b - a) * n) ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
              ← ENNReal.ofReal_mul (Nat.cast_nonneg n), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp only [η]; ring
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  · have hempty : {ω | 2 ≤ (Finset.univ.filter fun k ↦
        (hB₀.add (isHermitian_diagonal fun i ↦ d i ω)).eigenvaluesInc k ∈ Set.Icc a b).card} =
        ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hle := Finset.card_filter_le (Finset.univ : Finset (Fin (Fintype.card (Fin n))))
        (fun k ↦ (hB₀.add (isHermitian_diagonal fun i ↦ d i ω)).eigenvaluesInc k ∈ Set.Icc a b)
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    rw [hempty, measure_empty, ENNReal.toReal_zero]; positivity

/-- **Minami's two-eigenvalue repulsion estimate (almost-everywhere density form)**: for a real
symmetric matrix `B₀ : Matrix (Fin n) (Fin n) ℝ`, scaling `ε > 0`, and independent real random
variables `d : Fin n → Ω → ℝ` whose common law has Lebesgue density `ρ` bounded above
almost everywhere by `M`, the probability that `B₀ + ε • diagonal (fun i ↦ d i ω)` has at least
two ascending eigenvalues in `[a, b]` is at most `(π ^ 2 / 2) * (ε⁻¹ * M * (b - a) * n) ^ 2`. -/
theorem IsHermitian.minami_estimate_ae {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B₀ : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.IsHermitian)
    {ε : ℝ} (hε : 0 < ε)
    {d : Fin n → Ω → ℝ} (hd_meas : ∀ i, AEMeasurable (d i) P)
    (hd_indep : iIndepFun d P)
    {ρ : ℝ → ℝ} {M : ℝ} (hρ_meas : AEMeasurable ρ volume) (hρ_le : ∀ᵐ x ∂volume, ρ x ≤ M)
    (hd_law : ∀ i, P.map (d i) = volume.withDensity fun x ↦ ENNReal.ofReal (ρ x))
    (a b : ℝ) :
    (P {ω | 2 ≤ (Finset.univ.filter fun k ↦
        (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
          Set.Icc a b).card}).toReal ≤
      Real.pi ^ 2 / 2 * (ε⁻¹ * M * (b - a) * n) ^ 2 := by
  have hstrict : ∀ {a' b' : ℝ}, a' < b' →
      (P {ω | 2 ≤ (Finset.univ.filter fun k ↦
          (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
            Set.Icc a' b').card}).toReal ≤
        Real.pi ^ 2 / 2 * (ε⁻¹ * M * (b' - a') * n) ^ 2 := by
    intro a' b' hab'
    set B₁ : Matrix (Fin n) (Fin n) ℝ := ε⁻¹ • B₀
    have hB₁ : B₁.IsHermitian := hB₀.smul_real ε⁻¹
    have hset :
        {ω | 2 ≤ (Finset.univ.filter fun k ↦
            (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
              Set.Icc a' b').card} =
        {ω | 2 ≤ (Finset.univ.filter fun k ↦
            (hB₁.add (isHermitian_diagonal fun i ↦ d i ω)).eigenvaluesInc k ∈
              Set.Icc (ε⁻¹ * a') (ε⁻¹ * b')).card} := by
      ext ω
      have hcard_eq :
          (Finset.univ.filter fun k ↦
              (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
                Set.Icc a' b').card =
          (Finset.univ.filter fun k ↦
              (hB₁.add (isHermitian_diagonal fun i ↦ d i ω)).eigenvaluesInc k ∈
                Set.Icc (ε⁻¹ * a') (ε⁻¹ * b')).card := by
        refine congrArg Finset.card (Finset.filter_congr fun k _ ↦ ?_)
        have hmat : B₀ + ε • Matrix.diagonal (fun i ↦ d i ω) =
            ε • (B₁ + Matrix.diagonal (fun i ↦ d i ω)) := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
        have hS := (hB₁.add (isHermitian_diagonal fun i ↦ d i ω)).smul_real ε
        have heig :
            (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k =
              ε * (hB₁.add (isHermitian_diagonal fun i ↦ d i ω)).eigenvaluesInc k := by
          rw [IsHermitian.eigenvaluesInc_congr hmat _ hS,
            (hB₁.add (isHermitian_diagonal fun i ↦ d i ω)).eigenvaluesInc_smul_real_of_nonneg
              hε.le hS k]
        rw [heig]
        simp only [Set.mem_Icc, inv_mul_le_iff₀ hε, le_inv_mul_iff₀ hε]
      simp only [Set.mem_ofPred_eq, hcard_eq]
    rw [hset]
    refine (minami_estimate_unit_strict hB₁ hd_meas hd_indep hρ_meas hρ_le hd_law
      (mul_lt_mul_of_pos_left hab' (inv_pos.mpr hε))).trans_eq ?_
    ring
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hstrict hab
  · have hbound : ∀ m : ℕ,
        (P {ω | 2 ≤ (Finset.univ.filter fun k ↦
            (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
              Set.Icc a a).card}).toReal ≤
          Real.pi ^ 2 / 2 * (ε⁻¹ * M * (2 / ((m : ℝ) + 1)) * n) ^ 2 := fun m ↦ by
      set δ : ℝ := 1 / ((m : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      have hsub :
          {ω | 2 ≤ (Finset.univ.filter fun k ↦
              (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
                Set.Icc a a).card} ⊆
          {ω | 2 ≤ (Finset.univ.filter fun k ↦
              (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
                Set.Icc (a - δ) (a + δ)).card} := fun ω hω ↦
        hω.trans (Finset.card_le_card fun k hk ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hk).1,
            Set.Icc_subset_Icc (by linarith) (by linarith) (Finset.mem_filter.mp hk).2⟩)
      refine (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)).trans ?_
      refine (hstrict (by linarith : a - δ < a + δ)).trans_eq ?_
      dsimp only [δ]; ring
    have htend : Filter.Tendsto
        (fun m : ℕ ↦ Real.pi ^ 2 / 2 * (ε⁻¹ * M * (2 / ((m : ℝ) + 1)) * n) ^ 2)
        Filter.atTop (nhds 0) := by
      have h2 : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv, mul_assoc] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
      simpa using
        ((((h2.const_mul (ε⁻¹ * M)).mul_const (n : ℝ)).pow 2).const_mul (Real.pi ^ 2 / 2))
    simpa using ge_of_tendsto' htend hbound
  · have hempty : {ω | 2 ≤ (Finset.univ.filter fun k ↦
        (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
          Set.Icc a b).card} = ∅ := by
      ext ω; simp [Set.Icc_eq_empty_of_lt hba]
    rw [hempty, measure_empty, ENNReal.toReal_zero]; positivity

/-- **Minami's two-eigenvalue repulsion estimate**: for a real symmetric matrix
`B₀ : Matrix (Fin n) (Fin n) ℝ`, scaling `ε > 0`, and independent real random variables
`d : Fin n → Ω → ℝ` with common measurable Lebesgue density `ρ` bounded pointwise by `M`,
the probability that `B₀ + ε • diagonal (fun i ↦ d i ω)` has at least two ascending eigenvalues
in `[a, b]` is at most `(π ^ 2 / 2) * (ε⁻¹ * M * (b - a) * n) ^ 2`. -/
theorem IsHermitian.minami_estimate {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B₀ : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.IsHermitian)
    {ε : ℝ} (hε : 0 < ε)
    {d : Fin n → Ω → ℝ} (hd_meas : ∀ i, Measurable (d i))
    (hd_indep : iIndepFun d P)
    {ρ : ℝ → ℝ} {M : ℝ} (hρ_meas : Measurable ρ) (hρ_le : ∀ x, ρ x ≤ M)
    (hd_law : ∀ i, P.map (d i) = volume.withDensity fun x ↦ ENNReal.ofReal (ρ x))
    (a b : ℝ) :
    (P {ω | 2 ≤ (Finset.univ.filter fun k ↦
        (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
          Set.Icc a b).card}).toReal ≤
      Real.pi ^ 2 / 2 * (ε⁻¹ * M * (b - a) * n) ^ 2 :=
  hB₀.minami_estimate_ae hε (fun i ↦ (hd_meas i).aemeasurable) hd_indep
    hρ_meas.aemeasurable (Filter.Eventually.of_forall hρ_le) hd_law a b

/-! ### 5. Interval Corollaries, Essential-Supremum Bound, and Witnesses -/

/-- Minami's two-eigenvalue repulsion estimate for any subset `I ⊆ Set.Icc a b`, stated via
`Set.ncard` without requiring a decidability instance on `I`. -/
theorem IsHermitian.minami_estimate_subset_Icc {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B₀ : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.IsHermitian)
    {ε : ℝ} (hε : 0 < ε)
    {d : Fin n → Ω → ℝ} (hd_meas : ∀ i, AEMeasurable (d i) P)
    (hd_indep : iIndepFun d P)
    {ρ : ℝ → ℝ} {M : ℝ} (hρ_meas : AEMeasurable ρ volume) (hρ_le : ∀ᵐ x ∂volume, ρ x ≤ M)
    (hd_law : ∀ i, P.map (d i) = volume.withDensity fun x ↦ ENNReal.ofReal (ρ x))
    {I : Set ℝ} {a b : ℝ} (hI : I ⊆ Set.Icc a b) :
    (P {ω | 2 ≤ Set.ncard {k |
        (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
          I}}).toReal ≤
      Real.pi ^ 2 / 2 * (ε⁻¹ * M * (b - a) * n) ^ 2 := by
  have hsub :
      {ω | 2 ≤ Set.ncard {k |
          (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈ I}} ⊆
      {ω | 2 ≤ (Finset.univ.filter fun k ↦
          (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
            Set.Icc a b).card} := fun ω hω ↦ by
    have hcard_eq :
        (Finset.univ.filter fun k ↦
            (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
              Set.Icc a b).card =
          Set.ncard {k |
            (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
              Set.Icc a b} := by
      have hcoe : (↑(Finset.univ.filter fun k ↦
          (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
            Set.Icc a b) : Set (Fin (Fintype.card (Fin n)))) =
          {k | (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
            Set.Icc a b} := by ext k; simp
      rw [← hcoe, Set.ncard_coe_finset]
    rw [Set.mem_ofPred_eq, hcard_eq]
    exact hω.trans (Set.ncard_le_ncard (fun k hk ↦ hI hk) (Set.toFinite _))
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)).trans
    (hB₀.minami_estimate_ae hε hd_meas hd_indep hρ_meas hρ_le hd_law a b)

/-- Minami's two-eigenvalue repulsion estimate for any bounded order-connected interval `I ⊆ ℝ`
(closed, open, half-open, singleton, or empty), expressed directly in terms of its Lebesgue
length `volume.real I`. -/
theorem IsHermitian.minami_estimate_ordConnected {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B₀ : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.IsHermitian)
    {ε : ℝ} (hε : 0 < ε)
    {d : Fin n → Ω → ℝ} (hd_meas : ∀ i, AEMeasurable (d i) P)
    (hd_indep : iIndepFun d P)
    {ρ : ℝ → ℝ} {M : ℝ} (hρ_meas : AEMeasurable ρ volume) (hρ_le : ∀ᵐ x ∂volume, ρ x ≤ M)
    (hd_law : ∀ i, P.map (d i) = volume.withDensity fun x ↦ ENNReal.ofReal (ρ x))
    {I : Set ℝ} (hI_conn : I.OrdConnected) (hI_bdd : Bornology.IsBounded I) :
    (P {ω | 2 ≤ Set.ncard {k |
        (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
          I}}).toReal ≤
      Real.pi ^ 2 / 2 * (ε⁻¹ * M * volume.real I * n) ^ 2 := by
  rcases I.eq_empty_or_nonempty with rfl | hI_ne
  · have hempty : {ω | 2 ≤ Set.ncard {k |
        (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
          (∅ : Set ℝ)}} = ∅ := by ext ω; simp
    rw [hempty, measure_empty, ENNReal.toReal_zero]; positivity
  · set a : ℝ := sInf I
    set b : ℝ := sSup I
    have hI_sub : I ⊆ Set.Icc a b :=
      fun x hx ↦ ⟨csInf_le hI_bdd.bddBelow hx, le_csSup hI_bdd.bddAbove hx⟩
    have hIoo_sub : Set.Ioo a b ⊆ I := fun y hy ↦ by
      obtain ⟨x₁, hx₁, hx₁y⟩ := exists_lt_of_csInf_lt hI_ne hy.1
      obtain ⟨x₂, hx₂, hyx₂⟩ := exists_lt_of_lt_csSup hI_ne hy.2
      exact hI_conn.out hx₁ hx₂ ⟨hx₁y.le, hyx₂.le⟩
    have hab : a ≤ b := by
      obtain ⟨x, hx⟩ := hI_ne
      exact (csInf_le hI_bdd.bddBelow hx).trans (le_csSup hI_bdd.bddAbove hx)
    have hvol : volume I = ENNReal.ofReal (b - a) :=
      le_antisymm ((measure_mono hI_sub).trans_eq Real.volume_Icc)
        (Real.volume_Ioo.symm.trans_le (measure_mono hIoo_sub))
    rw [Measure.real_def, hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    exact hB₀.minami_estimate_subset_Icc hε hd_meas hd_indep hρ_meas hρ_le hd_law hI_sub

private lemma ae_le_eLpNorm_top_toReal {ρ : ℝ → ℝ} (hρ : MemLp ρ ⊤ volume) :
    ∀ᵐ x ∂volume, ρ x ≤ (eLpNorm ρ ⊤ volume).toReal := by
  have htop : eLpNorm ρ ⊤ volume ≠ ⊤ := hρ.eLpNorm_lt_top.ne
  have hae : ∀ᵐ x ∂volume, ‖ρ x‖ₑ ≤ eLpNorm ρ ⊤ volume := by
    rw [eLpNorm_exponent_top hρ.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  refine hae.mono fun x hx ↦ ?_
  have h2 : ENNReal.ofReal |ρ x| ≤ ENNReal.ofReal (eLpNorm ρ ⊤ volume).toReal := by
    rwa [← Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_toReal htop]
  exact (le_abs_self (ρ x)).trans ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h2)

/-- Minami's two-eigenvalue repulsion estimate on `Set.Icc a b` with the density upper bound
expressed via the essential supremum `(eLpNorm ρ ⊤ volume).toReal` under `MemLp ρ ⊤ volume`. -/
theorem IsHermitian.minami_estimate_eLpNorm {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B₀ : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.IsHermitian)
    {ε : ℝ} (hε : 0 < ε)
    {d : Fin n → Ω → ℝ} (hd_meas : ∀ i, AEMeasurable (d i) P)
    (hd_indep : iIndepFun d P)
    {ρ : ℝ → ℝ} (hρ_mem : MemLp ρ ⊤ volume)
    (hd_law : ∀ i, P.map (d i) = volume.withDensity fun x ↦ ENNReal.ofReal (ρ x))
    (a b : ℝ) :
    (P {ω | 2 ≤ (Finset.univ.filter fun k ↦
        (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
          Set.Icc a b).card}).toReal ≤
      Real.pi ^ 2 / 2 * (ε⁻¹ * (eLpNorm ρ ⊤ volume).toReal * (b - a) * n) ^ 2 :=
  hB₀.minami_estimate_ae hε hd_meas hd_indep hρ_mem.aestronglyMeasurable.aemeasurable
    (ae_le_eLpNorm_top_toReal hρ_mem) hd_law a b

/-- Minami's two-eigenvalue repulsion estimate for any bounded order-connected interval `I ⊆ ℝ`
under `MemLp ρ ⊤ volume`, with essential supremum `(eLpNorm ρ ⊤ volume).toReal`. -/
theorem IsHermitian.minami_estimate_ordConnected_eLpNorm {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B₀ : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.IsHermitian)
    {ε : ℝ} (hε : 0 < ε)
    {d : Fin n → Ω → ℝ} (hd_meas : ∀ i, AEMeasurable (d i) P)
    (hd_indep : iIndepFun d P)
    {ρ : ℝ → ℝ} (hρ_mem : MemLp ρ ⊤ volume)
    (hd_law : ∀ i, P.map (d i) = volume.withDensity fun x ↦ ENNReal.ofReal (ρ x))
    {I : Set ℝ} (hI_conn : I.OrdConnected) (hI_bdd : Bornology.IsBounded I) :
    (P {ω | 2 ≤ Set.ncard {k |
        (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
          I}}).toReal ≤
      Real.pi ^ 2 / 2 * (ε⁻¹ * (eLpNorm ρ ⊤ volume).toReal * volume.real I * n) ^ 2 :=
  hB₀.minami_estimate_ordConnected hε hd_meas hd_indep hρ_mem.aestronglyMeasurable.aemeasurable
    (ae_le_eLpNorm_top_toReal hρ_mem) hd_law hI_conn hI_bdd

universe u

/-- Universal-constant formulation of Minami's two-eigenvalue repulsion estimate: there exists a
strictly positive absolute constant `C₀` (witnessed by `π ^ 2 / 2`) bounding the two-eigenvalue
probability for every matrix dimension `n`, real symmetric matrix `B₀`, scale `ε > 0`, bounded
density `ρ`, and interval `[a, b]`. -/
theorem IsHermitian.minami_estimate_exists_const :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {n : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {B₀ : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.IsHermitian) {ε : ℝ}, 0 < ε →
        ∀ {d : Fin n → Ω → ℝ}, (∀ i, Measurable (d i)) → iIndepFun d P →
        ∀ {ρ : ℝ → ℝ} {M : ℝ}, Measurable ρ → (∀ x, ρ x ≤ M) →
        (∀ i, P.map (d i) = volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) →
        ∀ a b : ℝ,
        (P {ω | 2 ≤ (Finset.univ.filter fun k ↦
            (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
              Set.Icc a b).card}).toReal ≤
          C₀ * (ε⁻¹ * M * (b - a) * n) ^ 2 :=
  ⟨Real.pi ^ 2 / 2, by positivity,
    fun {_ _ _ _ _ _} hB₀ {_} hε {_} hd_meas hd_indep {_ _} hρ_meas hρ_le hd_law a b ↦
      hB₀.minami_estimate hε hd_meas hd_indep hρ_meas hρ_le hd_law a b⟩

/-- Boundary check (`n = 1`): a `1 × 1` real symmetric matrix has at most one eigenvalue, so the
two-eigenvalue event has probability zero. -/
theorem IsHermitian.minami_estimate_fin_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B₀ : Matrix (Fin 1) (Fin 1) ℝ} (hB₀ : B₀.IsHermitian)
    (ε : ℝ) (d : Fin 1 → Ω → ℝ) (a b : ℝ) :
    (P {ω | 2 ≤ (Finset.univ.filter fun k ↦
        (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
          Set.Icc a b).card}).toReal = 0 := by
  have hempty : {ω | 2 ≤ (Finset.univ.filter fun k ↦
      (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
        Set.Icc a b).card} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hle := Finset.card_filter_le (Finset.univ : Finset (Fin (Fintype.card (Fin 1))))
      (fun k ↦ (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
        Set.Icc a b)
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  rw [hempty, measure_empty, ENNReal.toReal_zero]

/-- Degenerate-interval check (`a = b`): under the hypotheses of Minami's estimate, for any fixed
point `a ∈ ℝ`, the probability that at least two ascending eigenvalues equal `a` is zero. -/
theorem IsHermitian.minami_estimate_singleton {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B₀ : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.IsHermitian)
    {ε : ℝ} (hε : 0 < ε)
    {d : Fin n → Ω → ℝ} (hd_meas : ∀ i, Measurable (d i))
    (hd_indep : iIndepFun d P)
    {ρ : ℝ → ℝ} {M : ℝ} (hρ_meas : Measurable ρ) (hρ_le : ∀ x, ρ x ≤ M)
    (hd_law : ∀ i, P.map (d i) = volume.withDensity fun x ↦ ENNReal.ofReal (ρ x))
    (a : ℝ) :
    (P {ω | 2 ≤ (Finset.univ.filter fun k ↦
        (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k =
          a).card}).toReal = 0 := by
  have hle := hB₀.minami_estimate hε hd_meas hd_indep hρ_meas hρ_le hd_law a a
  have hset :
      {ω | 2 ≤ (Finset.univ.filter fun k ↦
          (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k =
            a).card} =
      {ω | 2 ≤ (Finset.univ.filter fun k ↦
          (hB₀.add ((isHermitian_diagonal fun i ↦ d i ω).smul_real ε)).eigenvaluesInc k ∈
            Set.Icc a a).card} := by ext ω; simp [Set.Icc_self]
  rw [hset]
  exact le_antisymm (by simpa using hle) ENNReal.toReal_nonneg

/-- Non-vacuity witness (`n = 2`): on `Fin 2 → ℝ` equipped with the product of uniform `[0, 1]`
laws and a non-diagonal real symmetric matrix `B₀`, all hypotheses of `minami_estimate` hold
simultaneously and produce a strictly nontrivial (`< 1`) upper bound on a positive-probability
two-eigenvalue event. -/
theorem IsHermitian.minami_estimate_nonvacuous_fin_two :
    ∃ (P : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure P)
      (B₀ : Matrix (Fin 2) (Fin 2) ℝ) (hB₀ : B₀.IsHermitian)
      (ρ : ℝ → ℝ),
      B₀ 0 1 ≠ 0 ∧ Measurable ρ ∧ (∀ x, ρ x ≤ 1) ∧
      iIndepFun (fun i (ω : Fin 2 → ℝ) ↦ ω i) P ∧
      (∀ i : Fin 2, P.map (fun ω ↦ ω i) = volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) ∧
      0 < (P {ω | 2 ≤ (Finset.univ.filter fun k ↦
          (hB₀.add ((isHermitian_diagonal fun i ↦ ω i).smul_real 1)).eigenvaluesInc k ∈
            Set.Icc (0 : ℝ) (1 / 10)).card}).toReal ∧
      (P {ω | 2 ≤ (Finset.univ.filter fun k ↦
          (hB₀.add ((isHermitian_diagonal fun i ↦ ω i).smul_real 1)).eigenvaluesInc k ∈
            Set.Icc (0 : ℝ) (1 / 10)).card}).toReal < 1 := by
  let ρ : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) 1
  have hρ_meas : Measurable ρ := measurable_const.indicator measurableSet_Icc
  have hρ_le : ∀ x : ℝ, ρ x ≤ 1 := fun x ↦ by
    dsimp only [ρ]; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx]
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
  have hprob_μ : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hrew : (fun x : ℝ ↦ ENNReal.ofReal (ρ x)) = (Set.Icc (0 : ℝ) 1).indicator 1 := by
      ext x; dsimp only [ρ]; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx]
    rw [hrew, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]; norm_num⟩
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ μ
  have hprob_P : IsProbabilityMeasure P := inferInstance
  have hmeas_d : ∀ i : Fin 2, Measurable (fun ω : Fin 2 → ℝ ↦ ω i) := fun i ↦ measurable_pi_apply i
  have hlaw : ∀ i : Fin 2, P.map (fun ω : Fin 2 → ℝ ↦ ω i) = μ := fun i ↦ by
    simpa [P] using (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ μ) i).map_eq
  have hindep : iIndepFun (fun i (ω : Fin 2 → ℝ) ↦ ω i) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hmeas_d i).aemeasurable)]
    have hmap : P.map (fun (ω : Fin 2 → ℝ) (i : Fin 2) ↦ ω i) = P := Measure.map_id
    rw [hmap]; dsimp only [P]; congr 1; funext i; exact (hlaw i).symm
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else (1 / 100 : ℝ)
  have hB₀ : B₀.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp [B₀, eq_comm]
  have hupper :
      (P {ω | 2 ≤ (Finset.univ.filter fun k ↦
          (hB₀.add ((isHermitian_diagonal fun i ↦ ω i).smul_real 1)).eigenvaluesInc k ∈
            Set.Icc (0 : ℝ) (1 / 10)).card}).toReal < 1 := by
    have hmin := hB₀.minami_estimate one_pos hmeas_d hindep hρ_meas hρ_le hlaw 0 (1 / 10)
    have hpi : Real.pi < 4 := Real.pi_lt_four
    exact hmin.trans_lt (by norm_num; nlinarith [Real.pi_pos])
  have hlower :
      0 < (P {ω | 2 ≤ (Finset.univ.filter fun k ↦
          (hB₀.add ((isHermitian_diagonal fun i ↦ ω i).smul_real 1)).eigenvaluesInc k ∈
            Set.Icc (0 : ℝ) (1 / 10)).card}).toReal := by
    set box : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (1 / 40 : ℝ) (3 / 40)
    have hbox_sub : box ⊆ {ω | 2 ≤ (Finset.univ.filter fun k ↦
        (hB₀.add ((isHermitian_diagonal fun i ↦ ω i).smul_real 1)).eigenvaluesInc k ∈
          Set.Icc (0 : ℝ) (1 / 10)).card} := fun ω hω ↦ by
      have hω0 : ω 0 ∈ Set.Icc (1 / 40 : ℝ) (3 / 40) := hω 0 (Set.mem_univ _)
      have hω1 : ω 1 ∈ Set.Icc (1 / 40 : ℝ) (3 / 40) := hω 1 (Set.mem_univ _)
      have hall : ∀ k : Fin (Fintype.card (Fin 2)),
          (hB₀.add ((isHermitian_diagonal fun i ↦ ω i).smul_real 1)).eigenvaluesInc k ∈
            Set.Icc (0 : ℝ) (1 / 10) := fun k ↦ by
        set H := B₀ + (1 : ℝ) • Matrix.diagonal ω
        have hH : H.IsHermitian := hB₀.add ((isHermitian_diagonal ω).smul_real 1)
        set e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) :=
          (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans Fin.revPerm
        set r : Fin 2 := e.symm k
        have hr : hH.eigenvalues r = hH.eigenvaluesInc k := by
          simp only [r, e, Equiv.symm_trans_apply, Equiv.symm_symm, Fin.revPerm_symm,
            Fin.revPerm_apply, IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues,
            Equiv.symm_apply_apply]
        rw [← hr]
        set v : Fin 2 → ℝ := ⇑(hH.eigenvectorBasis r)
        have hv_norm : v ⬝ᵥ v = 1 := by
          have h1 : inner ℝ (hH.eigenvectorBasis r) (hH.eigenvectorBasis r) = 1 := by
            rw [real_inner_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.1 r, one_pow]
          rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
          simpa [v, dotProduct_comm] using h1
        have hray : hH.eigenvalues r = v ⬝ᵥ (H *ᵥ v) := by
          simpa [v, dotProduct_comm] using hH.eigenvalues_eq r
        have hquad : v ⬝ᵥ (H *ᵥ v) =
            ω 0 * v 0 ^ 2 + ω 1 * v 1 ^ 2 + (1 / 50 : ℝ) * (v 0 * v 1) := by
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, H, B₀, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul, one_mul, Matrix.diagonal_apply, Matrix.of_apply,
            ↓reduceIte, zero_ne_one, one_ne_zero]
          ring
        have hsq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
          simpa [dotProduct, Fin.sum_univ_two, sq] using hv_norm
        have hcross : |2 * (v 0 * v 1)| ≤ 1 := by
          rw [abs_le]
          exact ⟨by nlinarith [sq_nonneg (v 0 + v 1)], by nlinarith [sq_nonneg (v 0 - v 1)]⟩
        rw [hray, hquad]
        simp only [Set.mem_Icc] at hω0 hω1 ⊢
        exact ⟨by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), (abs_le.mp hcross).1],
          by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), (abs_le.mp hcross).2]⟩
      have hcard_eq : (Finset.univ.filter fun k ↦
          (hB₀.add ((isHermitian_diagonal fun i ↦ ω i).smul_real 1)).eigenvaluesInc k ∈
            Set.Icc (0 : ℝ) (1 / 10)).card = 2 := by
        rw [Finset.filter_true_of_mem (fun k _ ↦ hall k), Finset.card_univ]
        simp [Fintype.card_fin]
      exact hcard_eq.ge
    have hμ_sub : μ (Set.Icc (1 / 40 : ℝ) (3 / 40)) = ENNReal.ofReal (1 / 20) := by
      rw [withDensity_apply _ measurableSet_Icc]
      have h1 : Set.EqOn (fun x : ℝ ↦ ENNReal.ofReal (ρ x)) (fun _ ↦ 1)
          (Set.Icc (1 / 40 : ℝ) (3 / 40)) := fun x hx ↦ by
        have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        simp [ρ, hx01]
      rw [setLIntegral_congr_fun measurableSet_Icc h1, setLIntegral_one, Real.volume_Icc]
      norm_num
    have hP_box : P box = ENNReal.ofReal (1 / 400) := by
      rw [Measure.pi_pi]
      simp only [Fin.prod_univ_two, hμ_sub, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 20)]
      norm_num
    have hpos : (0 : ℝ) < (P box).toReal := by
      rw [hP_box, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    exact hpos.trans_le (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hbox_sub))
  exact ⟨P, hprob_P, B₀, hB₀, ρ, by norm_num [B₀], hρ_meas, hρ_le, hindep, hlaw, hlower, hupper⟩

end Matrix
