module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Basic
public import PaperLib.Analysis.Distribution.TorusDistribution.SobolevDuality
public import TauCeti.Analysis.Sobolev.Circle.Basic

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Periodic Sobolev Spectral Multipliers, Bessel Potentials, and Tikhonov Regularization

This module develops bounded Fourier multipliers `spectralMultiplier : H^s(𝕋^d) →L[ℂ] H^σ(𝕋^d)`
between real-order periodic Sobolev spaces, unitary Bessel potential isometries
`besselPotential : H^s(𝕋^d) ≃ₗᵢ[ℂ] H^{s - r}(𝕋^d)`, canonical continuous linear equivalences
bridging `PaperLib.UnitAddTorus.TorusRealSobolev` to `PeriodicBox.PeriodicBoxSobolev` (with period
`2π`) and `TauCeti.CircleSobolev` (in dimension `1`), the Tikhonov--Sobolev resolvent filter
`tikhonovFilter : H^r(𝕋^d) →L[ℂ] H^{2s - r}(𝕋^d)` with symbol
`tikhonovSymbol α (s - r) k = (1 + α ⟨k⟩^{2(s - r)})⁻¹`, its exact variational characterization as
the unique minimizer of `f ↦ ‖f - u‖_{H^r}^2 + α ‖f‖_{H^s}^2`, and vanishing-regularization
convergence `P_{α_n}^{s - r} u_n → u` in `H^s(𝕋^d)` when `δ_n / √α_n → 0`.

## Main declarations

* `PaperLib.UnitAddTorus.TorusRealSobolev.spectralMultiplier`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.fourierCoeff_spectralMultiplier`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.opNorm_spectralMultiplier_le`: bounded Fourier
  multipliers on real-order periodic Sobolev spaces.
* `PaperLib.UnitAddTorus.TorusRealSobolev.besselPotential`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.fourierCoeff_besselPotential`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.fourierCoeff_besselPotential_symm`,
  `TorusRealSobolev.besselPotential_toContinuousLinearMap_eq_spectralMultiplier`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.besselPotential_zero`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.besselPotential_besselPotential`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.besselPotential_inclusion`: unitary Bessel potential
  isometries $(1 + \Delta)^{r/2} : H^s(\mathbb{T}^d) \simeqₗᵢ[\mathbb{C}] H^{s - r}(\mathbb{T}^d)$
  and their multiplier, inverse, semigroup, and inclusion-commutation laws.
* `PaperLib.UnitAddTorus.TorusRealSobolev.toPeriodicBoxSobolevEquiv`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.coeff_toPeriodicBoxSobolevEquiv`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.fourierCoeff_toPeriodicBoxSobolevEquiv_symm`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.norm_toPeriodicBoxSobolevEquiv`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.toPeriodicBoxSobolevEquiv_besselPotential_two`: canonical
  `d`-dimensional continuous linear equivalence with `PeriodicBox.PeriodicBoxSobolev` of side
  length `2π`, scaling norms by `(2π)^{d / 2}` and intertwining `(1 + Δ)^1` with `I - Δ`.
* `PaperLib.UnitAddTorus.TorusRealSobolev.toCircleSobolevEquiv`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.coeff_toCircleSobolevEquiv`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.fourierCoeff_toCircleSobolevEquiv_symm`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.norm_toCircleSobolevEquiv_le`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.norm_toCircleSobolevEquiv_symm_le`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.coeff_toCircleSobolevEquiv_besselPotential`: canonical
  1-dimensional continuous linear equivalence with `TauCeti.CircleSobolev`, two-sided norm
  comparison bounds with constant `√2 ^ |s|`, and modewise Bessel potential transport.
* `PaperLib.UnitAddTorus.TorusRealSobolev.tikhonovSymbol`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.tikhonovFilter`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.fourierCoeff_tikhonovFilter`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.opNorm_tikhonovFilter_le`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.norm_inclusion_tikhonovFilter_le`: Tikhonov resolvent
  filter $P_\alpha^{s - r}$ and its smoothing norm bounds.
* `PaperLib.UnitAddTorus.TorusRealSobolev.tikhonov_variational_identity`,
  `PaperLib.UnitAddTorus.TorusRealSobolev.tikhonov_unique_minimizer`: variational optimality of
  $P_\alpha^{s - r} u$.
* `PaperLib.UnitAddTorus.TorusRealSobolev.tendsto_tikhonovFilter_of_tendsto`: $H^s$-convergence
  of Tikhonov-regularized approximations under vanishing parameter and noise-to-regularization
  ratio.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate Real

namespace PaperLib.UnitAddTorus

open _root_.UnitAddTorus

namespace TorusRealSobolev

section SpectralMultipliers

variable {d : Type*} [Fintype d]

private theorem norm_spectralMultiplier_aux {s σ : ℝ} (m : (d → ℤ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ k : d → ℤ, ‖m k‖ ≤ C * torusJapaneseBracket k ^ (s - σ))
    (u : TorusRealSobolev d s) :
    Summable (fun k : d → ℤ ↦
      torusJapaneseBracket k ^ (2 * σ) * ‖m k * u.val.fourierCoeff k‖ ^ 2) ∧
    ‖ofFourierCoeffs (s := σ) (fun k ↦ m k * u.val.fourierCoeff k) (by
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _) (sq_nonneg _))
        (fun k ↦ ?_) ((memTorusRealSobolev_iff.1 u.mem).mul_left (C ^ 2))
      rw [norm_mul, mul_pow]
      have hmk := pow_le_pow_left₀ (norm_nonneg _) (hm k) 2
      have hsq : ‖m k‖ ^ 2 ≤ C ^ 2 * torusJapaneseBracket k ^ (2 * (s - σ)) := by
        simpa only [mul_pow, ← Real.rpow_natCast (torusJapaneseBracket k ^ (s - σ)) 2,
          ← Real.rpow_mul (torusJapaneseBracket_nonneg k),
          show (s - σ) * (2 : ℕ) = 2 * (s - σ) by push_cast; ring] using hmk
      calc
        torusJapaneseBracket k ^ (2 * σ) * (‖m k‖ ^ 2 * ‖u.val.fourierCoeff k‖ ^ 2)
            ≤ torusJapaneseBracket k ^ (2 * σ) *
                ((C ^ 2 * torusJapaneseBracket k ^ (2 * (s - σ))) *
                  ‖u.val.fourierCoeff k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
            (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _)
        _ = C ^ 2 * ((torusJapaneseBracket k ^ (2 * σ) *
              torusJapaneseBracket k ^ (2 * (s - σ))) * ‖u.val.fourierCoeff k‖ ^ 2) := by ring
        _ = C ^ 2 * (torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2) := by
          rw [← Real.rpow_add (torusJapaneseBracket_pos k),
            show 2 * σ + 2 * (s - σ) = 2 * s by ring])‖ ≤ C * ‖u‖ := by
  have hsumm : Summable (fun k : d → ℤ ↦
      torusJapaneseBracket k ^ (2 * σ) * ‖m k * u.val.fourierCoeff k‖ ^ 2) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _) (sq_nonneg _))
      (fun k ↦ ?_) ((memTorusRealSobolev_iff.1 u.mem).mul_left (C ^ 2))
    rw [norm_mul, mul_pow]
    have hmk := pow_le_pow_left₀ (norm_nonneg _) (hm k) 2
    have hsq : ‖m k‖ ^ 2 ≤ C ^ 2 * torusJapaneseBracket k ^ (2 * (s - σ)) := by
      simpa only [mul_pow, ← Real.rpow_natCast (torusJapaneseBracket k ^ (s - σ)) 2,
        ← Real.rpow_mul (torusJapaneseBracket_nonneg k),
        show (s - σ) * (2 : ℕ) = 2 * (s - σ) by push_cast; ring] using hmk
    calc
      torusJapaneseBracket k ^ (2 * σ) * (‖m k‖ ^ 2 * ‖u.val.fourierCoeff k‖ ^ 2)
          ≤ torusJapaneseBracket k ^ (2 * σ) *
              ((C ^ 2 * torusJapaneseBracket k ^ (2 * (s - σ))) *
                ‖u.val.fourierCoeff k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
          (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _)
      _ = C ^ 2 * ((torusJapaneseBracket k ^ (2 * σ) *
            torusJapaneseBracket k ^ (2 * (s - σ))) * ‖u.val.fourierCoeff k‖ ^ 2) := by ring
      _ = C ^ 2 * (torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2) := by
        rw [← Real.rpow_add (torusJapaneseBracket_pos k),
          show 2 * σ + 2 * (s - σ) = 2 * s by ring]
  refine ⟨hsumm, ?_⟩
  have hsq : ‖ofFourierCoeffs (s := σ) (fun k ↦ m k * u.val.fourierCoeff k) hsumm‖ ^ 2 ≤
      (C * ‖u‖) ^ 2 := by
    rw [norm_sq_eq_tsum, mul_pow, norm_sq_eq_tsum u, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      (memTorusRealSobolev_iff.1 (ofFourierCoeffs (s := σ) _ hsumm).mem)
      ((memTorusRealSobolev_iff.1 u.mem).mul_left (C ^ 2))
    rw [fourierCoeff_ofFourierCoeffs, norm_mul, mul_pow]
    have hmk := pow_le_pow_left₀ (norm_nonneg _) (hm k) 2
    have hsq' : ‖m k‖ ^ 2 ≤ C ^ 2 * torusJapaneseBracket k ^ (2 * (s - σ)) := by
      simpa only [mul_pow, ← Real.rpow_natCast (torusJapaneseBracket k ^ (s - σ)) 2,
        ← Real.rpow_mul (torusJapaneseBracket_nonneg k),
        show (s - σ) * (2 : ℕ) = 2 * (s - σ) by push_cast; ring] using hmk
    calc
      torusJapaneseBracket k ^ (2 * σ) * (‖m k‖ ^ 2 * ‖u.val.fourierCoeff k‖ ^ 2)
          ≤ torusJapaneseBracket k ^ (2 * σ) *
              ((C ^ 2 * torusJapaneseBracket k ^ (2 * (s - σ))) *
                ‖u.val.fourierCoeff k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsq' (sq_nonneg _))
          (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _)
      _ = C ^ 2 * ((torusJapaneseBracket k ^ (2 * σ) *
            torusJapaneseBracket k ^ (2 * (s - σ))) * ‖u.val.fourierCoeff k‖ ^ 2) := by ring
      _ = C ^ 2 * (torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2) := by
        rw [← Real.rpow_add (torusJapaneseBracket_pos k),
          show 2 * σ + 2 * (s - σ) = 2 * s by ring]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg u))).1 hsq

/-- Bounded complex-linear **spectral Fourier multiplier**
`spectralMultiplier m C hC hm : H^s(𝕋^d) →L[ℂ] H^σ(𝕋^d)` acting modewise by
`u ↦ ∑_k m(k) \widehat{u}(k) e_k` whenever `‖m k‖ ≤ C * ⟨k⟩^{s - σ}`. -/
def spectralMultiplier {s σ : ℝ} (m : (d → ℤ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ k : d → ℤ, ‖m k‖ ≤ C * torusJapaneseBracket k ^ (s - σ)) :
    TorusRealSobolev d s →L[ℂ] TorusRealSobolev d σ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ofFourierCoeffs (s := σ) (fun k ↦ m k * u.val.fourierCoeff k)
          (norm_spectralMultiplier_aux m C hC hm u).1
      map_add' := fun u v ↦ by
        apply TorusRealSobolev.ext
        refine TorusDistribution.ext_fourierCoeff fun k ↦ ?_
        simp [fourierCoeff_ofFourierCoeffs, val_add, TorusDistribution.fourierCoeff_add, mul_add]
      map_smul' := fun c u ↦ by
        apply TorusRealSobolev.ext
        refine TorusDistribution.ext_fourierCoeff fun k ↦ ?_
        simp [fourierCoeff_ofFourierCoeffs, val_smul, TorusDistribution.fourierCoeff_smul,
          mul_left_comm] }
    C (fun u ↦ (norm_spectralMultiplier_aux m C hC hm u).2)

@[simp, grind =]
theorem fourierCoeff_spectralMultiplier {s σ : ℝ} (m : (d → ℤ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ k : d → ℤ, ‖m k‖ ≤ C * torusJapaneseBracket k ^ (s - σ))
    (u : TorusRealSobolev d s) (k : d → ℤ) :
    (spectralMultiplier m C hC hm u).val.fourierCoeff k = m k * u.val.fourierCoeff k := by
  dsimp [spectralMultiplier, LinearMap.mkContinuous]
  exact fourierCoeff_ofFourierCoeffs _ _ k

theorem opNorm_spectralMultiplier_le {s σ : ℝ} (m : (d → ℤ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ k : d → ℤ, ‖m k‖ ≤ C * torusJapaneseBracket k ^ (s - σ)) :
    ‖spectralMultiplier (d := d) (s := s) (σ := σ) m C hC hm‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

end SpectralMultipliers

/-- Unitary **Bessel potential** $(1 + \Delta)^{r/2} : H^s(\mathbb{T}^d) \simeqₗᵢ[\mathbb{C}]
H^{s - r}(\mathbb{T}^d)$ multiplying mode `k` by `⟨k⟩^r`. -/
def besselPotential (d : Type*) [Fintype d] (s r : ℝ) :
    TorusRealSobolev d s ≃ₗᵢ[ℂ] TorusRealSobolev d (s - r) :=
  (weightedFourierIso d s).trans (weightedFourierIso d (s - r)).symm

@[simp, grind =]
theorem fourierCoeff_besselPotential {d : Type*} [Fintype d] (s r : ℝ) (u : TorusRealSobolev d s)
    (k : d → ℤ) :
    (besselPotential d s r u).val.fourierCoeff k =
      ((torusJapaneseBracket k ^ r : ℝ) : ℂ) * u.val.fourierCoeff k := by
  rw [besselPotential, LinearIsometryEquiv.trans_apply, fourierCoeff_weightedFourierIso_symm,
    weightedFourierIso_apply, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add (torusJapaneseBracket_pos k), show -(s - r) + s = r by ring]

@[simp, grind =]
theorem fourierCoeff_besselPotential_symm {d : Type*} [Fintype d] (s r : ℝ)
    (v : TorusRealSobolev d (s - r)) (k : d → ℤ) :
    ((besselPotential d s r).symm v).val.fourierCoeff k =
      ((torusJapaneseBracket k ^ (-r) : ℝ) : ℂ) * v.val.fourierCoeff k := by
  have h := fourierCoeff_besselPotential s r ((besselPotential d s r).symm v) k
  rw [(besselPotential d s r).apply_symm_apply] at h
  calc
    ((besselPotential d s r).symm v).val.fourierCoeff k
        = (((torusJapaneseBracket k ^ (-r) * torusJapaneseBracket k ^ r : ℝ) : ℂ)) *
            ((besselPotential d s r).symm v).val.fourierCoeff k := by
          rw [← Real.rpow_add (torusJapaneseBracket_pos k), neg_add_cancel, Real.rpow_zero,
            Complex.ofReal_one, one_mul]
    _ = ((torusJapaneseBracket k ^ (-r) : ℝ) : ℂ) * v.val.fourierCoeff k := by
          rw [Complex.ofReal_mul, mul_assoc, ← h]

/-- Viewing `besselPotential d s r` as a continuous linear map coincides with `spectralMultiplier`
for the symbol `k ↦ ⟨k⟩^r` and norm bound `C = 1`. -/
theorem besselPotential_toContinuousLinearMap_eq_spectralMultiplier
    (d : Type*) [Fintype d] (s r : ℝ) :
    (besselPotential d s r).toLinearIsometry.toContinuousLinearMap =
      spectralMultiplier (fun k ↦ ((torusJapaneseBracket k ^ r : ℝ) : ℂ)) 1 zero_le_one
        (fun k ↦ by
          rw [Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _),
            one_mul, sub_sub_cancel]) := by
  refine ContinuousLinearMap.ext fun u ↦
    TorusRealSobolev.ext (TorusDistribution.ext_fourierCoeff fun k ↦ ?_)
  simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    fourierCoeff_besselPotential, fourierCoeff_spectralMultiplier]

/-- Zero-order Bessel potential `(1 + Δ)^0` acts as the identity (modulo regularity-index
casting `s - 0 = s` via `inclusion`). -/
@[simp]
theorem besselPotential_zero {d : Type*} [Fintype d] (s : ℝ) (u : TorusRealSobolev d s) :
    inclusion (by linarith : s ≤ s - 0) (besselPotential d s 0 u) = u := by
  apply TorusRealSobolev.ext
  refine TorusDistribution.ext_fourierCoeff fun k ↦ ?_
  simp [val_inclusion, fourierCoeff_besselPotential]

/-- Semigroup/composition law for Bessel potentials:
`(1 + Δ)^{r₂ / 2} ∘ (1 + Δ)^{r₁ / 2} = (1 + Δ)^{(r₁ + r₂) / 2}`. -/
theorem besselPotential_besselPotential {d : Type*} [Fintype d] (s r₁ r₂ : ℝ)
    (u : TorusRealSobolev d s) :
    inclusion (by linarith : s - (r₁ + r₂) ≤ s - r₁ - r₂)
      (besselPotential d (s - r₁) r₂ (besselPotential d s r₁ u)) =
      besselPotential d s (r₁ + r₂) u := by
  apply TorusRealSobolev.ext
  refine TorusDistribution.ext_fourierCoeff fun k ↦ ?_
  simp only [val_inclusion, fourierCoeff_besselPotential, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add (torusJapaneseBracket_pos k), add_comm r₂ r₁]

/-- Commutation of the Bessel potential `(1 + Δ)^{t / 2}` with Sobolev scale inclusions. -/
theorem besselPotential_inclusion {d : Type*} [Fintype d] {r s : ℝ} (hrs : r ≤ s) (t : ℝ)
    (u : TorusRealSobolev d s) :
    besselPotential d r t (inclusion hrs u) =
      inclusion (sub_le_sub_right hrs t) (besselPotential d s t u) := by
  apply TorusRealSobolev.ext
  refine TorusDistribution.ext_fourierCoeff fun k ↦ ?_
  simp only [fourierCoeff_besselPotential, val_inclusion]

section TikhonovFilter

variable {d : Type*} [Fintype d]

/-- **Tikhonov--Sobolev spectral symbol**
$m_\alpha^\delta(k) = (1 + \alpha \langle k \rangle^{2\delta})^{-1}$. -/
def tikhonovSymbol (α δ : ℝ) (k : d → ℤ) : ℝ :=
  (1 + α * torusJapaneseBracket k ^ (2 * δ))⁻¹

theorem tikhonovSymbol_pos {α δ : ℝ} (hα : 0 ≤ α) (k : d → ℤ) :
    0 < tikhonovSymbol α δ k := by
  unfold tikhonovSymbol
  have hpos : 0 < 1 + α * torusJapaneseBracket k ^ (2 * δ) := by
    have h1 := mul_nonneg hα (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) (2 * δ))
    linarith
  exact inv_pos.2 hpos

theorem tikhonovSymbol_le_one {α δ : ℝ} (hα : 0 ≤ α) (k : d → ℤ) :
    tikhonovSymbol α δ k ≤ 1 := by
  unfold tikhonovSymbol
  have hge : 1 ≤ 1 + α * torusJapaneseBracket k ^ (2 * δ) := by
    have h1 := mul_nonneg hα (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) (2 * δ))
    linarith
  exact inv_le_one_of_one_le₀ hge

theorem mul_tikhonovSymbol_le_inv {α δ : ℝ} (hα : 0 < α) (k : d → ℤ) :
    torusJapaneseBracket k ^ (2 * δ) * tikhonovSymbol α δ k ≤ α⁻¹ := by
  unfold tikhonovSymbol
  have hden_pos : 0 < 1 + α * torusJapaneseBracket k ^ (2 * δ) := by
    have h1 := mul_nonneg hα.le (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) (2 * δ))
    linarith
  rw [← div_eq_mul_inv, div_le_iff₀ hden_pos]
  calc
    torusJapaneseBracket k ^ (2 * δ)
        = α⁻¹ * (α * torusJapaneseBracket k ^ (2 * δ)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
    _ ≤ α⁻¹ * (1 + α * torusJapaneseBracket k ^ (2 * δ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hα.le)

theorem mul_tikhonovSymbol_le_half_inv_sqrt {α δ : ℝ} (hα : 0 < α) (k : d → ℤ) :
    torusJapaneseBracket k ^ δ * tikhonovSymbol α δ k ≤ (2 * Real.sqrt α)⁻¹ := by
  unfold tikhonovSymbol
  have hden_pos : 0 < 1 + α * torusJapaneseBracket k ^ (2 * δ) := by
    have h1 := mul_nonneg hα.le (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) (2 * δ))
    linarith
  have hsq_pos : 0 < 2 * Real.sqrt α := mul_pos two_pos (Real.sqrt_pos.2 hα)
  rw [← div_eq_mul_inv, div_le_iff₀ hden_pos]
  have hamgm : 2 * Real.sqrt α * torusJapaneseBracket k ^ δ ≤
      1 + α * torusJapaneseBracket k ^ (2 * δ) := by
    have hsq : 0 ≤ (1 - Real.sqrt α * torusJapaneseBracket k ^ δ) ^ 2 := sq_nonneg _
    have hpow : (Real.sqrt α * torusJapaneseBracket k ^ δ) ^ 2 =
        α * torusJapaneseBracket k ^ (2 * δ) := by
      rw [mul_pow, Real.sq_sqrt hα.le,
        ← Real.rpow_natCast (torusJapaneseBracket k ^ δ) 2,
        ← Real.rpow_mul (torusJapaneseBracket_nonneg k),
        show δ * (2 : ℕ) = 2 * δ by push_cast; ring]
    linarith
  calc
    torusJapaneseBracket k ^ δ
        = (2 * Real.sqrt α)⁻¹ * (2 * Real.sqrt α * torusJapaneseBracket k ^ δ) := by
      rw [← mul_assoc, inv_mul_cancel₀ hsq_pos.ne', one_mul]
    _ ≤ (2 * Real.sqrt α)⁻¹ * (1 + α * torusJapaneseBracket k ^ (2 * δ)) :=
      mul_le_mul_of_nonneg_left hamgm (inv_nonneg.2 hsq_pos.le)

/-- **Tikhonov--Sobolev resolvent filter**
$P_\alpha^{s - r} = (I + \alpha (1 + \Delta)^{s - r})^{-1} : H^r(\mathbb{T}^d) \toL[\mathbb{C}]
H^{2s - r}(\mathbb{T}^d)$ for $\alpha > 0$. -/
def tikhonovFilter {r s : ℝ} (α : ℝ) (hα : 0 < α) :
    TorusRealSobolev d r →L[ℂ] TorusRealSobolev d (2 * s - r) :=
  spectralMultiplier (fun k ↦ ((tikhonovSymbol α (s - r) k : ℝ) : ℂ)) α⁻¹ (inv_nonneg.2 hα.le)
    (fun k ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (tikhonovSymbol_pos hα.le k).le,
        show r - (2 * s - r) = -(2 * (s - r)) by ring,
        Real.rpow_neg (torusJapaneseBracket_nonneg k),
        le_mul_inv_iff₀ (Real.rpow_pos_of_pos (torusJapaneseBracket_pos k) _), mul_comm]
      exact mul_tikhonovSymbol_le_inv hα k)

@[simp, grind =]
theorem fourierCoeff_tikhonovFilter {r s : ℝ} {α : ℝ} (hα : 0 < α)
    (u : TorusRealSobolev d r) (k : d → ℤ) :
    (tikhonovFilter (s := s) α hα u).val.fourierCoeff k =
      ((tikhonovSymbol α (s - r) k : ℝ) : ℂ) * u.val.fourierCoeff k :=
  fourierCoeff_spectralMultiplier _ _ _ _ u k

theorem opNorm_tikhonovFilter_le {r s : ℝ} {α : ℝ} (hα : 0 < α) :
    ‖tikhonovFilter (d := d) (r := r) (s := s) α hα‖ ≤ α⁻¹ :=
  opNorm_spectralMultiplier_le _ _ _ _

theorem norm_inclusion_tikhonovFilter_le {r s : ℝ} (hrs : r ≤ s) {α : ℝ} (hα : 0 < α)
    (u : TorusRealSobolev d r) :
    ‖inclusion (by linarith : s ≤ 2 * s - r) (tikhonovFilter (s := s) α hα u)‖ ≤
      (2 * Real.sqrt α)⁻¹ * ‖u‖ := by
  have hsq_pos : 0 < 2 * Real.sqrt α := mul_pos two_pos (Real.sqrt_pos.2 hα)
  have hsq : ‖inclusion (by linarith : s ≤ 2 * s - r) (tikhonovFilter (s := s) α hα u)‖ ^ 2 ≤
      ((2 * Real.sqrt α)⁻¹ * ‖u‖) ^ 2 := by
    rw [norm_sq_eq_tsum, mul_pow, norm_sq_eq_tsum u, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      (memTorusRealSobolev_iff.1
        (inclusion (by linarith : s ≤ 2 * s - r) (tikhonovFilter (s := s) α hα u)).mem)
      ((memTorusRealSobolev_iff.1 u.mem).mul_left ((2 * Real.sqrt α)⁻¹ ^ 2))
    rw [val_inclusion, fourierCoeff_tikhonovFilter, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (tikhonovSymbol_pos hα.le k).le, mul_pow]
    have hmode := pow_le_pow_left₀
      (mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _)
        (tikhonovSymbol_pos (δ := s - r) hα.le k).le)
      (mul_tikhonovSymbol_le_half_inv_sqrt (δ := s - r) hα k) 2
    have hmode' : torusJapaneseBracket k ^ (2 * (s - r)) * tikhonovSymbol α (s - r) k ^ 2 ≤
        (2 * Real.sqrt α)⁻¹ ^ 2 := by
      simpa only [mul_pow, ← Real.rpow_natCast (torusJapaneseBracket k ^ (s - r)) 2,
        ← Real.rpow_mul (torusJapaneseBracket_nonneg k),
        show (s - r) * (2 : ℕ) = 2 * (s - r) by push_cast; ring] using hmode
    calc
      torusJapaneseBracket k ^ (2 * s) *
          (tikhonovSymbol α (s - r) k ^ 2 * ‖u.val.fourierCoeff k‖ ^ 2)
          = (torusJapaneseBracket k ^ (2 * (s - r)) * tikhonovSymbol α (s - r) k ^ 2) *
              (torusJapaneseBracket k ^ (2 * r) * ‖u.val.fourierCoeff k‖ ^ 2) := by
        have hpow : torusJapaneseBracket k ^ (2 * s) =
            torusJapaneseBracket k ^ (2 * (s - r)) * torusJapaneseBracket k ^ (2 * r) := by
          rw [← Real.rpow_add (torusJapaneseBracket_pos k),
            show 2 * (s - r) + 2 * r = 2 * s by ring]
        rw [hpow]; ring
      _ ≤ (2 * Real.sqrt α)⁻¹ ^ 2 *
            (torusJapaneseBracket k ^ (2 * r) * ‖u.val.fourierCoeff k‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hmode'
          (mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _) (sq_nonneg _))
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.2 hsq_pos.le) (norm_nonneg u))).1 hsq

private lemma hermitian_tikhonov_mode {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (z w : ℂ) :
    A * ‖z - w‖ ^ 2 + B * ‖z‖ ^ 2 =
      (A + B) * ‖z - ((A / (A + B) : ℝ) : ℂ) * w‖ ^ 2 + (A * B / (A + B)) * ‖w‖ ^ 2 := by
  have hAB : 0 < A + B := by linarith
  have h1 : ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * (z * conj w).re + ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.sq_norm, Complex.sq_norm]
    ring
  have h2 : ‖z - ((A / (A + B) : ℝ) : ℂ) * w‖ ^ 2 =
      ‖z‖ ^ 2 - 2 * (A / (A + B)) * (z * conj w).re + (A / (A + B)) ^ 2 * ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.sq_norm]
    have hmul : z * conj (((A / (A + B) : ℝ) : ℂ) * w) =
        ((A / (A + B) : ℝ) : ℂ) * (z * conj w) := by
      rw [map_mul, Complex.conj_ofReal]
      ring
    have hnsq : Complex.normSq (((A / (A + B) : ℝ) : ℂ) * w) =
        (A / (A + B)) ^ 2 * ‖w‖ ^ 2 := by
      rw [map_mul, Complex.normSq_ofReal, Complex.sq_norm]
      ring
    rw [hmul, Complex.re_ofReal_mul, hnsq]
    ring
  rw [h1, h2]
  field_simp [hAB.ne']
  ring

private lemma tikhonov_mode_identity {r s α : ℝ} (hrs : r ≤ s) (hα : 0 < α)
    (u : TorusRealSobolev d r) (f : TorusRealSobolev d s) (k : d → ℤ) :
    torusJapaneseBracket k ^ (2 * r) * ‖(inclusion hrs f - u).val.fourierCoeff k‖ ^ 2 +
      α * (torusJapaneseBracket k ^ (2 * s) * ‖f.val.fourierCoeff k‖ ^ 2) =
    torusJapaneseBracket k ^ (2 * r) * (1 + α * torusJapaneseBracket k ^ (2 * (s - r))) *
        ‖f.val.fourierCoeff k -
          (tikhonovFilter (s := s) α hα u).val.fourierCoeff k‖ ^ 2 +
      α * torusJapaneseBracket k ^ (2 * s) * tikhonovSymbol α (s - r) k *
        ‖u.val.fourierCoeff k‖ ^ 2 := by
  rw [val_sub, TorusDistribution.fourierCoeff_sub, val_inclusion, fourierCoeff_tikhonovFilter]
  set A : ℝ := torusJapaneseBracket k ^ (2 * r)
  set B : ℝ := α * torusJapaneseBracket k ^ (2 * s)
  have hA : 0 < A := Real.rpow_pos_of_pos (torusJapaneseBracket_pos k) _
  have hB : 0 ≤ B := mul_nonneg hα.le (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _)
  have hB_eq : B = A * (α * torusJapaneseBracket k ^ (2 * (s - r))) := by
    dsimp [A, B]
    rw [← mul_assoc, mul_comm (torusJapaneseBracket k ^ (2 * r)), mul_assoc,
      ← Real.rpow_add (torusJapaneseBracket_pos k),
      show 2 * r + 2 * (s - r) = 2 * s by ring]
  have hratio : A / (A + B) = tikhonovSymbol α (s - r) k := by
    rw [hB_eq, tikhonovSymbol, ← mul_one_add, div_mul_eq_div_div, div_self hA.ne', one_div]
  have hrem : A * B / (A + B) =
      α * torusJapaneseBracket k ^ (2 * s) * tikhonovSymbol α (s - r) k := by
    rw [div_eq_mul_inv, mul_comm A B, mul_assoc B A, ← div_eq_mul_inv, hratio]
  have hAB_eq : A + B =
      torusJapaneseBracket k ^ (2 * r) * (1 + α * torusJapaneseBracket k ^ (2 * (s - r))) := by
    rw [hB_eq, ← mul_one_add]
  calc
    A * ‖f.val.fourierCoeff k - u.val.fourierCoeff k‖ ^ 2 +
        α * (torusJapaneseBracket k ^ (2 * s) * ‖f.val.fourierCoeff k‖ ^ 2)
        = A * ‖f.val.fourierCoeff k - u.val.fourierCoeff k‖ ^ 2 +
            B * ‖f.val.fourierCoeff k‖ ^ 2 := by ring
    _ = (A + B) * ‖f.val.fourierCoeff k -
          ((A / (A + B) : ℝ) : ℂ) * u.val.fourierCoeff k‖ ^ 2 +
        (A * B / (A + B)) * ‖u.val.fourierCoeff k‖ ^ 2 :=
      hermitian_tikhonov_mode hA hB _ _
    _ = torusJapaneseBracket k ^ (2 * r) * (1 + α * torusJapaneseBracket k ^ (2 * (s - r))) *
          ‖f.val.fourierCoeff k -
            ((tikhonovSymbol α (s - r) k : ℝ) : ℂ) * u.val.fourierCoeff k‖ ^ 2 +
        α * torusJapaneseBracket k ^ (2 * s) * tikhonovSymbol α (s - r) k *
          ‖u.val.fourierCoeff k‖ ^ 2 := by
      rw [← hAB_eq, hratio, hrem]

private lemma summable_tikhonov_rhs2 {r s α : ℝ} (hα : 0 < α) (u : TorusRealSobolev d r) :
    Summable (fun k : d → ℤ ↦
      α * torusJapaneseBracket k ^ (2 * s) * tikhonovSymbol α (s - r) k *
        ‖u.val.fourierCoeff k‖ ^ 2) := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg
      (mul_nonneg (mul_nonneg hα.le (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _))
        (tikhonovSymbol_pos hα.le k).le)
      (sq_nonneg _))
    (fun k ↦ ?_) (memTorusRealSobolev_iff.1 u.mem)
  have hcoeff : α * torusJapaneseBracket k ^ (2 * s) * tikhonovSymbol α (s - r) k ≤
      torusJapaneseBracket k ^ (2 * r) := by
    have h1 : α * torusJapaneseBracket k ^ (2 * (s - r)) * tikhonovSymbol α (s - r) k ≤ 1 := by
      rw [mul_assoc]
      calc
        α * (torusJapaneseBracket k ^ (2 * (s - r)) * tikhonovSymbol α (s - r) k)
            ≤ α * α⁻¹ := mul_le_mul_of_nonneg_left (mul_tikhonovSymbol_le_inv hα k) hα.le
        _ = 1 := mul_inv_cancel₀ hα.ne'
    calc
      α * torusJapaneseBracket k ^ (2 * s) * tikhonovSymbol α (s - r) k
          = torusJapaneseBracket k ^ (2 * r) *
              (α * torusJapaneseBracket k ^ (2 * (s - r)) * tikhonovSymbol α (s - r) k) := by
        have hpow : torusJapaneseBracket k ^ (2 * s) =
            torusJapaneseBracket k ^ (2 * r) * torusJapaneseBracket k ^ (2 * (s - r)) := by
          rw [← Real.rpow_add (torusJapaneseBracket_pos k),
            show 2 * r + 2 * (s - r) = 2 * s by ring]
        rw [hpow]; ring
      _ ≤ torusJapaneseBracket k ^ (2 * r) * 1 :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _)
      _ = torusJapaneseBracket k ^ (2 * r) := mul_one _
  exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)

private lemma summable_tikhonov_residual {r s α : ℝ} (hrs : r ≤ s) (hα : 0 < α)
    (u : TorusRealSobolev d r) (f : TorusRealSobolev d s) :
    Summable (fun k : d → ℤ ↦
      torusJapaneseBracket k ^ (2 * r) * (1 + α * torusJapaneseBracket k ^ (2 * (s - r))) *
        ‖f.val.fourierCoeff k -
          (tikhonovFilter (s := s) α hα u).val.fourierCoeff k‖ ^ 2) := by
  have hsum1 : Summable (fun k : d → ℤ ↦
      torusJapaneseBracket k ^ (2 * r) *
        ‖(inclusion hrs f - u).val.fourierCoeff k‖ ^ 2) :=
    memTorusRealSobolev_iff.1 (inclusion hrs f - u).mem
  have hsum2 : Summable (fun k : d → ℤ ↦
      α * (torusJapaneseBracket k ^ (2 * s) * ‖f.val.fourierCoeff k‖ ^ 2)) :=
    (memTorusRealSobolev_iff.1 f.mem).mul_left α
  have hsub := (hsum1.add hsum2).sub (summable_tikhonov_rhs2 (s := s) hα u)
  refine hsub.congr fun k ↦ ?_
  linarith [tikhonov_mode_identity hrs hα u f k]

/-- **Exact variational identity for Tikhonov regularization** on $H^s(\mathbb{T}^d)$. -/
theorem tikhonov_variational_identity {r s : ℝ} (hrs : r ≤ s) {α : ℝ} (hα : 0 < α)
    (u : TorusRealSobolev d r) (f : TorusRealSobolev d s) :
    ‖inclusion hrs f - u‖ ^ 2 + α * ‖f‖ ^ 2 =
      (∑' k : d → ℤ,
        torusJapaneseBracket k ^ (2 * r) * (1 + α * torusJapaneseBracket k ^ (2 * (s - r))) *
          ‖f.val.fourierCoeff k -
            (tikhonovFilter (s := s) α hα u).val.fourierCoeff k‖ ^ 2) +
      ∑' k : d → ℤ,
        α * torusJapaneseBracket k ^ (2 * s) * tikhonovSymbol α (s - r) k *
          ‖u.val.fourierCoeff k‖ ^ 2 := by
  have hsum1 : Summable (fun k : d → ℤ ↦
      torusJapaneseBracket k ^ (2 * r) *
        ‖(inclusion hrs f - u).val.fourierCoeff k‖ ^ 2) :=
    memTorusRealSobolev_iff.1 (inclusion hrs f - u).mem
  have hsum2 : Summable (fun k : d → ℤ ↦
      α * (torusJapaneseBracket k ^ (2 * s) * ‖f.val.fourierCoeff k‖ ^ 2)) :=
    (memTorusRealSobolev_iff.1 f.mem).mul_left α
  rw [norm_sq_eq_tsum (inclusion hrs f - u), norm_sq_eq_tsum f, ← tsum_mul_left,
    ← hsum1.tsum_add hsum2,
    ← (summable_tikhonov_residual hrs hα u f).tsum_add (summable_tikhonov_rhs2 (s := s) hα u)]
  exact tsum_congr (tikhonov_mode_identity hrs hα u f)

/-- **Unique global minimizer of Tikhonov regularization:** for `r ≤ s` and `α > 0`,
`f^{\alpha, s} = P_\alpha^{s - r} u ∈ H^{2s - r}(𝕋^d) ⊆ H^s(𝕋^d)` uniquely minimizes
`f ↦ ‖f - u‖_{H^r}^2 + α ‖f‖_{H^s}^2` over `f ∈ H^s(𝕋^d)`. -/
theorem tikhonov_unique_minimizer {r s : ℝ} (hrs : r ≤ s) {α : ℝ} (hα : 0 < α)
    (u : TorusRealSobolev d r) (f : TorusRealSobolev d s) :
    ‖inclusion hrs
        (inclusion (by linarith : s ≤ 2 * s - r) (tikhonovFilter (s := s) α hα u)) - u‖ ^ 2 +
      α * ‖inclusion (by linarith : s ≤ 2 * s - r) (tikhonovFilter (s := s) α hα u)‖ ^ 2 ≤
    ‖inclusion hrs f - u‖ ^ 2 + α * ‖f‖ ^ 2 ∧
    (‖inclusion hrs
        (inclusion (by linarith : s ≤ 2 * s - r) (tikhonovFilter (s := s) α hα u)) - u‖ ^ 2 +
      α * ‖inclusion (by linarith : s ≤ 2 * s - r) (tikhonovFilter (s := s) α hα u)‖ ^ 2 =
    ‖inclusion hrs f - u‖ ^ 2 + α * ‖f‖ ^ 2 ↔
      f = inclusion (by linarith : s ≤ 2 * s - r) (tikhonovFilter (s := s) α hα u)) := by
  let fOpt : TorusRealSobolev d s :=
    inclusion (by linarith : s ≤ 2 * s - r) (tikhonovFilter (s := s) α hα u)
  have hid_opt := tikhonov_variational_identity hrs hα u fOpt
  have hid_f := tikhonov_variational_identity hrs hα u f
  have hzero_opt : (∑' k : d → ℤ,
      torusJapaneseBracket k ^ (2 * r) * (1 + α * torusJapaneseBracket k ^ (2 * (s - r))) *
        ‖fOpt.val.fourierCoeff k -
          (tikhonovFilter (s := s) α hα u).val.fourierCoeff k‖ ^ 2) = 0 := by
    simp [fOpt, val_inclusion]
  rw [hzero_opt, zero_add] at hid_opt
  have hnonneg_term (k : d → ℤ) :
      0 ≤ torusJapaneseBracket k ^ (2 * r) * (1 + α * torusJapaneseBracket k ^ (2 * (s - r))) *
        ‖f.val.fourierCoeff k -
          (tikhonovFilter (s := s) α hα u).val.fourierCoeff k‖ ^ 2 := by
    have h1 := Real.rpow_nonneg (torusJapaneseBracket_nonneg k) (2 * r)
    have h2 : 0 ≤ 1 + α * torusJapaneseBracket k ^ (2 * (s - r)) := by
      have := mul_nonneg hα.le (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) (2 * (s - r)))
      linarith
    exact mul_nonneg (mul_nonneg h1 h2) (sq_nonneg _)
  have hnonneg_sum : 0 ≤ ∑' k : d → ℤ,
      torusJapaneseBracket k ^ (2 * r) * (1 + α * torusJapaneseBracket k ^ (2 * (s - r))) *
        ‖f.val.fourierCoeff k -
          (tikhonovFilter (s := s) α hα u).val.fourierCoeff k‖ ^ 2 :=
    tsum_nonneg hnonneg_term
  refine ⟨?_, ?_⟩
  · change ‖inclusion hrs fOpt - u‖ ^ 2 + α * ‖fOpt‖ ^ 2 ≤ _
    linarith [hid_opt, hid_f, hnonneg_sum]
  · change ‖inclusion hrs fOpt - u‖ ^ 2 + α * ‖fOpt‖ ^ 2 = _ ↔ f = fOpt
    constructor
    · intro heq
      have htsum0 : (∑' k : d → ℤ,
          torusJapaneseBracket k ^ (2 * r) * (1 + α * torusJapaneseBracket k ^ (2 * (s - r))) *
            ‖f.val.fourierCoeff k -
              (tikhonovFilter (s := s) α hα u).val.fourierCoeff k‖ ^ 2) = 0 := by
        linarith [hid_opt, hid_f, heq]
      have hsumm := summable_tikhonov_residual hrs hα u f
      have hterm0 : ∀ k : d → ℤ,
          torusJapaneseBracket k ^ (2 * r) * (1 + α * torusJapaneseBracket k ^ (2 * (s - r))) *
            ‖f.val.fourierCoeff k -
              (tikhonovFilter (s := s) α hα u).val.fourierCoeff k‖ ^ 2 = 0 :=
        fun k ↦ le_antisymm
          (le_trans (hsumm.le_tsum k (fun j _ ↦ hnonneg_term j)) htsum0.le)
          (hnonneg_term k)
      apply TorusRealSobolev.ext
      refine TorusDistribution.ext_fourierCoeff fun k ↦ ?_
      have hk := hterm0 k
      have hpos1 : 0 < torusJapaneseBracket k ^ (2 * r) :=
        Real.rpow_pos_of_pos (torusJapaneseBracket_pos k) _
      have hpos2 : 0 < 1 + α * torusJapaneseBracket k ^ (2 * (s - r)) := by
        have := mul_nonneg hα.le (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) (2 * (s - r)))
        linarith
      have hnorm0 : ‖f.val.fourierCoeff k -
          (tikhonovFilter (s := s) α hα u).val.fourierCoeff k‖ ^ 2 = 0 := by
        rcases mul_eq_zero.1 hk with h12 | h3
        · exact absurd h12 (mul_pos hpos1 hpos2).ne'
        · exact h3
      have hdiff0 : f.val.fourierCoeff k -
          (tikhonovFilter (s := s) α hα u).val.fourierCoeff k = 0 :=
        norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0)
      simpa [fOpt, val_inclusion] using sub_eq_zero.1 hdiff0
    · rintro rfl; rfl

/-- **Vanishing-regularization $H^s$-convergence of Tikhonov approximations.** If `r ≤ s`,
`u : H^s(𝕋^d)`, `α_n > 0` with `α_n → 0`, and `u_n : H^r(𝕋^d)` satisfies
`‖u_n - inclusion hrs u‖_{H^r} ≤ δ_n` with `δ_n / √α_n → 0`, then
`P_{α_n}^{s - r} u_n → u` in `H^s(𝕋^d)`. -/
theorem tendsto_tikhonovFilter_of_tendsto {r s : ℝ} (hrs : r ≤ s) (u : TorusRealSobolev d s)
    {α_seq : ℕ → ℝ} (hα : ∀ n : ℕ, 0 < α_seq n) (hα0 : Tendsto α_seq atTop (𝓝 0))
    {u_seq : ℕ → TorusRealSobolev d r} {δ_seq : ℕ → ℝ}
    (hnoise : ∀ n : ℕ, ‖u_seq n - inclusion hrs u‖ ≤ δ_seq n)
    (hratio : Tendsto (fun n : ℕ ↦ δ_seq n / Real.sqrt (α_seq n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      inclusion (by linarith : s ≤ 2 * s - r)
        (tikhonovFilter (s := s) (α_seq n) (hα n) (u_seq n))) atTop (𝓝 u) := by
  let P (n : ℕ) (w : TorusRealSobolev d r) : TorusRealSobolev d s :=
    inclusion (by linarith : s ≤ 2 * s - r) (tikhonovFilter (s := s) (α_seq n) (hα n) w)
  have hexact : Tendsto (fun n : ℕ ↦ P n (inclusion hrs u)) atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun n : ℕ ↦ ‖P n (inclusion hrs u) - u‖ ^ 2) atTop (𝓝 0) := by
      have hf (n : ℕ) : ‖P n (inclusion hrs u) - u‖ ^ 2 =
          ∑' k : d → ℤ,
            (1 - tikhonovSymbol (α_seq n) (s - r) k) ^ 2 *
              (torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2) := by
        rw [norm_sq_eq_tsum]
        refine tsum_congr fun k ↦ ?_
        rw [val_sub, TorusDistribution.fourierCoeff_sub]
        dsimp [P]
        rw [val_inclusion, fourierCoeff_tikhonovFilter, val_inclusion]
        have hsub : ((tikhonovSymbol (α_seq n) (s - r) k : ℝ) : ℂ) * u.val.fourierCoeff k -
            u.val.fourierCoeff k =
            (((tikhonovSymbol (α_seq n) (s - r) k - 1 : ℝ) : ℂ)) * u.val.fourierCoeff k := by
          push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      simp_rw [hf]
      have hlim_k (k : d → ℤ) :
          Tendsto (fun n : ℕ ↦ (1 - tikhonovSymbol (α_seq n) (s - r) k) ^ 2 *
            (torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2)) atTop (𝓝 0) := by
        have hsym : Tendsto (fun n : ℕ ↦ tikhonovSymbol (α_seq n) (s - r) k) atTop (𝓝 1) := by
          unfold tikhonovSymbol
          have hden : Tendsto (fun n : ℕ ↦
              1 + α_seq n * torusJapaneseBracket k ^ (2 * (s - r))) atTop (𝓝 1) := by
            simpa using tendsto_const_nhds.add
              (hα0.mul_const (torusJapaneseBracket k ^ (2 * (s - r))))
          simpa using hden.inv₀ one_ne_zero
        have h1m : Tendsto (fun n : ℕ ↦ 1 - tikhonovSymbol (α_seq n) (s - r) k) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsym
        simpa using (h1m.pow 2).mul_const
          (torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2)
      have hdom : ∀ᶠ n : ℕ in atTop, ∀ k : d → ℤ,
          ‖(1 - tikhonovSymbol (α_seq n) (s - r) k) ^ 2 *
            (torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2)‖ ≤
            torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2 := by
        refine Eventually.of_forall fun n k ↦ ?_
        have h0le : 0 ≤ tikhonovSymbol (α_seq n) (s - r) k :=
          (tikhonovSymbol_pos (hα n).le k).le
        have hle1 : tikhonovSymbol (α_seq n) (s - r) k ≤ 1 :=
          tikhonovSymbol_le_one (hα n).le k
        have hsq1 : (1 - tikhonovSymbol (α_seq n) (s - r) k) ^ 2 ≤ 1 := by nlinarith
        have hnonneg : 0 ≤ (1 - tikhonovSymbol (α_seq n) (s - r) k) ^ 2 *
            (torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2) :=
          mul_nonneg (sq_nonneg _)
            (mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _) (sq_nonneg _))
        rw [Real.norm_of_nonneg hnonneg]
        calc
          (1 - tikhonovSymbol (α_seq n) (s - r) k) ^ 2 *
              (torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2)
              ≤ 1 * (torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hsq1
              (mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg k) _) (sq_nonneg _))
          _ = torusJapaneseBracket k ^ (2 * s) * ‖u.val.fourierCoeff k‖ ^ 2 := one_mul _
      simpa using tendsto_tsum_of_dominated_convergence (memTorusRealSobolev_iff.1 u.mem)
        hlim_k hdom
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq |>.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  rw [tendsto_iff_norm_sub_tendsto_zero] at hexact ⊢
  have hle (n : ℕ) : ‖P n (u_seq n) - u‖ ≤
      (1 / 2 : ℝ) * (δ_seq n / Real.sqrt (α_seq n)) + ‖P n (inclusion hrs u) - u‖ := by
    have htri : ‖P n (u_seq n) - u‖ ≤
        ‖P n (u_seq n) - P n (inclusion hrs u)‖ + ‖P n (inclusion hrs u) - u‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hlin : P n (u_seq n) - P n (inclusion hrs u) = P n (u_seq n - inclusion hrs u) := by
      dsimp [P]; rw [← map_sub, ← map_sub]
    have hstab : ‖P n (u_seq n - inclusion hrs u)‖ ≤
        (1 / 2 : ℝ) * (δ_seq n / Real.sqrt (α_seq n)) := by
      calc
        ‖P n (u_seq n - inclusion hrs u)‖
            ≤ (2 * Real.sqrt (α_seq n))⁻¹ * ‖u_seq n - inclusion hrs u‖ :=
          norm_inclusion_tikhonovFilter_le hrs (hα n) (u_seq n - inclusion hrs u)
        _ ≤ (2 * Real.sqrt (α_seq n))⁻¹ * δ_seq n :=
          mul_le_mul_of_nonneg_left (hnoise n) (inv_nonneg.2 (by positivity))
        _ = (1 / 2 : ℝ) * (δ_seq n / Real.sqrt (α_seq n)) := by ring
    rw [hlin] at htri
    linarith [htri, hstab]
  have hbound0 : Tendsto (fun n : ℕ ↦
      (1 / 2 : ℝ) * (δ_seq n / Real.sqrt (α_seq n)) + ‖P n (inclusion hrs u) - u‖)
      atTop (𝓝 0) := by
    simpa using (hratio.const_mul (1 / 2 : ℝ)).add hexact
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hbound0

end TikhonovFilter

section PeriodicBoxBridge

private theorem boxVol_two_pi (d : ℕ) :
    PeriodicBox.boxVol (fun _ : Fin d ↦ 2 * Real.pi) = (2 * Real.pi) ^ d := by
  rw [PeriodicBox.boxVol_eq_prod (fun _ ↦ Real.two_pi_pos)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem freq_two_pi (d : ℕ) (k : Fin d → ℤ) (j : Fin d) :
    PeriodicBox.freq (fun _ : Fin d ↦ 2 * Real.pi) k j = (k j : ℝ) := by
  rw [PeriodicBox.freq_of_pos Real.two_pi_pos, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

private theorem one_add_freqSq_two_pi (d : ℕ) (k : Fin d → ℤ) :
    1 + PeriodicBox.freqSq (fun _ : Fin d ↦ 2 * Real.pi) k = torusJapaneseBracket k ^ 2 := by
  rw [PeriodicBox.freqSq_def, torusJapaneseBracket_sq]
  simp_rw [freq_two_pi]

private theorem rpow_sq_eq_two_mul {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :
    (x ^ s) ^ 2 = x ^ (2 * s) := by
  rw [← Real.rpow_natCast (x ^ s) 2, ← Real.rpow_mul hx,
    show s * (2 : ℕ) = 2 * s by push_cast; ring]

private theorem rpow_two_rpow_eq_two_mul {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :
    (x ^ (2 : ℕ)) ^ s = x ^ (2 * s) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx,
    show ((2 : ℕ) : ℝ) * s = 2 * s by push_cast; ring]

private theorem normWeight_two_pi_sq (d : ℕ) (s : ℝ) (k : Fin d → ℤ) :
    PeriodicBox.normWeight (fun _ : Fin d ↦ 2 * Real.pi) s k ^ 2 =
      (2 * Real.pi) ^ d * torusJapaneseBracket k ^ (2 * s) := by
  rw [PeriodicBox.normWeight_sq, boxVol_two_pi, one_add_freqSq_two_pi,
    rpow_two_rpow_eq_two_mul (torusJapaneseBracket_nonneg k) s]

private theorem memℓp_periodicBox_two_pi_iff (d : ℕ) (s : ℝ) (c : (Fin d → ℤ) → ℂ) :
    Memℓp (fun k ↦ PeriodicBox.normWeight (fun _ : Fin d ↦ 2 * Real.pi) s k • c k) 2 ↔
      Summable (fun k : Fin d → ℤ ↦ torusJapaneseBracket k ^ (2 * s) * ‖c k‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num)]
  have hterm (k : Fin d → ℤ) :
      (PeriodicBox.normWeight (fun _ : Fin d ↦ 2 * Real.pi) s k * ‖c k‖) ^ 2 =
        (2 * Real.pi) ^ d * (torusJapaneseBracket k ^ (2 * s) * ‖c k‖ ^ 2) := by
    rw [mul_pow, normWeight_two_pi_sq]
    ring
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
    Real.norm_of_nonneg (PeriodicBox.normWeight_nonneg _ _ _), hterm]
  exact summable_mul_left_iff (pow_ne_zero d Real.two_pi_pos.ne')

private def toPeriodicBoxSobolevLinearEquiv (d : ℕ) (s : ℝ) :
    TorusRealSobolev (Fin d) s ≃ₗ[ℂ]
      PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ 2 * Real.pi) s where
  toFun u :=
    ⟨u.val.fourierCoeff,
      (memℓp_periodicBox_two_pi_iff d s u.val.fourierCoeff).2
        (memTorusRealSobolev_iff.1 u.mem)⟩
  map_add' u v := by
    ext k
    simp [val_add, TorusDistribution.fourierCoeff_add]
  map_smul' c u := by
    ext k
    simp [val_smul, TorusDistribution.fourierCoeff_smul]
  invFun v :=
    ofFourierCoeffs v.coeff ((memℓp_periodicBox_two_pi_iff d s v.coeff).1 v.memℓp)
  left_inv u := by
    apply TorusRealSobolev.ext
    refine TorusDistribution.ext_fourierCoeff fun k ↦ ?_
    exact fourierCoeff_ofFourierCoeffs _ _ k
  right_inv v := by
    ext k
    exact fourierCoeff_ofFourierCoeffs _ _ k

private theorem norm_toPeriodicBoxSobolevLinearEquiv (d : ℕ) (s : ℝ)
    (u : TorusRealSobolev (Fin d) s) :
    ‖toPeriodicBoxSobolevLinearEquiv d s u‖ = Real.sqrt ((2 * Real.pi) ^ d) * ‖u‖ := by
  have hsq : ‖toPeriodicBoxSobolevLinearEquiv d s u‖ ^ 2 =
      (Real.sqrt ((2 * Real.pi) ^ d) * ‖u‖) ^ 2 := by
    rw [PeriodicBox.norm_sq_eq_tsum, boxVol_two_pi, mul_pow (Real.sqrt ((2 * Real.pi) ^ d)) ‖u‖,
      Real.sq_sqrt (pow_nonneg Real.two_pi_pos.le d), norm_sq_eq_tsum u]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [one_add_freqSq_two_pi, rpow_two_rpow_eq_two_mul (torusJapaneseBracket_nonneg k) s]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))).1 hsq

/-- Canonical continuous linear equivalence between `TorusRealSobolev (Fin d) s` on the unit
torus `ℝ^d / ℤ^d` and `PeriodicBox.PeriodicBoxSobolev (fun _ ↦ 2 * π) s` on the `2π`-periodic
box `[0, 2π)^d`. -/
def toPeriodicBoxSobolevEquiv (d : ℕ) (s : ℝ) :
    TorusRealSobolev (Fin d) s ≃L[ℂ]
      PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ 2 * Real.pi) s where
  toLinearEquiv := toPeriodicBoxSobolevLinearEquiv d s
  continuous_toFun :=
    AddMonoidHomClass.continuous_of_bound (toPeriodicBoxSobolevLinearEquiv d s)
      (Real.sqrt ((2 * Real.pi) ^ d)) fun u ↦ (norm_toPeriodicBoxSobolevLinearEquiv d s u).le
  continuous_invFun :=
    AddMonoidHomClass.continuous_of_bound (toPeriodicBoxSobolevLinearEquiv d s).symm
      (Real.sqrt ((2 * Real.pi) ^ d))⁻¹ fun v ↦ by
        have hpos : 0 < Real.sqrt ((2 * Real.pi) ^ d) :=
          Real.sqrt_pos.2 (pow_pos Real.two_pi_pos d)
        have hv : Real.sqrt ((2 * Real.pi) ^ d) *
            ‖(toPeriodicBoxSobolevLinearEquiv d s).symm v‖ = ‖v‖ := by
          simpa only [LinearEquiv.apply_symm_apply] using
            (norm_toPeriodicBoxSobolevLinearEquiv d s
              ((toPeriodicBoxSobolevLinearEquiv d s).symm v)).symm
        rw [← hv, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

@[simp, grind =]
theorem coeff_toPeriodicBoxSobolevEquiv (d : ℕ) (s : ℝ)
    (u : TorusRealSobolev (Fin d) s) (k : Fin d → ℤ) :
    (toPeriodicBoxSobolevEquiv d s u).coeff k = u.val.fourierCoeff k := by
  simp [toPeriodicBoxSobolevEquiv, toPeriodicBoxSobolevLinearEquiv]

@[simp, grind =]
theorem fourierCoeff_toPeriodicBoxSobolevEquiv_symm (d : ℕ) (s : ℝ)
    (v : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ 2 * Real.pi) s) (k : Fin d → ℤ) :
    ((toPeriodicBoxSobolevEquiv d s).symm v).val.fourierCoeff k = v.coeff k := by
  dsimp [toPeriodicBoxSobolevEquiv, toPeriodicBoxSobolevLinearEquiv]
  exact fourierCoeff_ofFourierCoeffs _ _ k

theorem norm_toPeriodicBoxSobolevEquiv (d : ℕ) (s : ℝ) (u : TorusRealSobolev (Fin d) s) :
    ‖toPeriodicBoxSobolevEquiv d s u‖ = Real.sqrt ((2 * Real.pi) ^ d) * ‖u‖ :=
  norm_toPeriodicBoxSobolevLinearEquiv d s u

/-- Under the canonical `2π`-box identification, the second-order Bessel potential
`(1 + Δ)^1 : H^{s + 2}(𝕋^d) → H^s(𝕋^d)` intertwines with `I - Δ` on
`PeriodicBox.PeriodicBoxSobolev (fun _ ↦ 2 * π)`. -/
theorem toPeriodicBoxSobolevEquiv_besselPotential_two (d : ℕ) (s : ℝ)
    (u : TorusRealSobolev (Fin d) (s + 2)) :
    toPeriodicBoxSobolevEquiv d s
        (inclusion (by linarith : s ≤ s + 2 - 2) (besselPotential (Fin d) (s + 2) 2 u)) =
      PeriodicBox.inclusion (by linarith : s ≤ s + 2) (toPeriodicBoxSobolevEquiv d (s + 2) u) +
        PeriodicBox.negLaplacian (fun _ : Fin d ↦ 2 * Real.pi) s
          (toPeriodicBoxSobolevEquiv d (s + 2) u) := by
  ext k
  simp only [coeff_toPeriodicBoxSobolevEquiv, val_inclusion, fourierCoeff_besselPotential,
    PeriodicBox.add_coeff, PeriodicBox.inclusion_coeff, PeriodicBox.negLaplacian_coeff]
  have hjb : torusJapaneseBracket k ^ (2 : ℝ) =
      1 + PeriodicBox.freqSq (fun _ : Fin d ↦ 2 * Real.pi) k := by
    rw [one_add_freqSq_two_pi, ← Real.rpow_natCast]
    norm_num
  rw [hjb, Complex.ofReal_add, Complex.ofReal_one]
  ring

end PeriodicBoxBridge

section CircleSobolevBridge

private def finOneEquiv : (Fin 1 → ℤ) ≃ ℤ where
  toFun k := k 0
  invFun n := fun _ ↦ n
  left_inv k := funext fun i ↦ congrArg k (Fin.eq_zero i).symm
  right_inv _ := rfl

private theorem finOne_eq (k : Fin 1 → ℤ) : k = fun _ ↦ k 0 :=
  funext fun i ↦ congrArg k (Fin.eq_zero i)

private theorem summable_finOne_iff (f : (Fin 1 → ℤ) → ℝ) :
    Summable f ↔ Summable (fun n : ℤ ↦ f (fun _ ↦ n)) := by
  have hf : f = fun k : Fin 1 → ℤ ↦ f (fun _ ↦ k 0) :=
    funext fun k ↦ congrArg f (finOne_eq k)
  rw [hf]
  exact finOneEquiv.summable_iff (f := fun n : ℤ ↦ f (fun _ ↦ n))

private theorem tsum_finOne (f : (Fin 1 → ℤ) → ℝ) :
    (∑' k : Fin 1 → ℤ, f k) = ∑' n : ℤ, f (fun _ ↦ n) := by
  have hf : f = fun k : Fin 1 → ℤ ↦ f (fun _ ↦ k 0) :=
    funext fun k ↦ congrArg f (finOne_eq k)
  rw [hf]
  exact finOneEquiv.tsum_eq (fun n : ℤ ↦ f (fun _ ↦ n))

private theorem torusJapaneseBracket_finOne (n : ℤ) :
    torusJapaneseBracket (fun _ : Fin 1 ↦ n) = Real.sqrt (1 + (n : ℝ) ^ 2) := by
  rw [torusJapaneseBracket_def]
  simp

private theorem torusJapaneseBracket_finOne_le_one_add_abs (n : ℤ) :
    torusJapaneseBracket (fun _ : Fin 1 ↦ n) ≤ 1 + |(n : ℝ)| := by
  rw [torusJapaneseBracket_finOne]
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
  nlinarith [sq_abs (n : ℝ), abs_nonneg (n : ℝ)]

private theorem one_add_abs_le_sqrt_two_mul_torusJapaneseBracket_finOne (n : ℤ) :
    1 + |(n : ℝ)| ≤ Real.sqrt 2 * torusJapaneseBracket (fun _ : Fin 1 ↦ n) := by
  rw [torusJapaneseBracket_finOne]
  have hsq : (1 + |(n : ℝ)|) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (1 + (n : ℝ) ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_abs (n : ℝ), sq_nonneg (|(n : ℝ)| - 1)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

private theorem circleSobolev_weight_le (s : ℝ) (n : ℤ) :
    TauCeti.CircleSobolev.weight s n ≤
      Real.sqrt 2 ^ |s| * torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ s := by
  rw [TauCeti.CircleSobolev.weight_def]
  have h1 : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs,
      ← Real.mul_rpow (Real.sqrt_nonneg 2) (torusJapaneseBracket_nonneg _)]
    exact Real.rpow_le_rpow (by positivity)
      (one_add_abs_le_sqrt_two_mul_torusJapaneseBracket_finOne n) hs
  · have hle : (1 + |(n : ℝ)|) ^ s ≤ torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ s :=
      Real.rpow_le_rpow_of_nonpos (torusJapaneseBracket_pos _)
        (torusJapaneseBracket_finOne_le_one_add_abs n) hs.le
    have hpow : 1 ≤ Real.sqrt 2 ^ |s| := Real.one_le_rpow h1 (abs_nonneg s)
    calc
      (1 + |(n : ℝ)|) ^ s ≤ 1 * torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ s := by
        simpa only [one_mul] using hle
      _ ≤ Real.sqrt 2 ^ |s| * torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ s :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (torusJapaneseBracket_nonneg _) s)

private theorem torusJapaneseBracket_finOne_rpow_le (s : ℝ) (n : ℤ) :
    torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ s ≤
      Real.sqrt 2 ^ |s| * TauCeti.CircleSobolev.weight s n := by
  rw [TauCeti.CircleSobolev.weight_def]
  have h1 : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  rcases le_or_gt 0 s with hs | hs
  · have hle : torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ s ≤ (1 + |(n : ℝ)|) ^ s :=
      Real.rpow_le_rpow (torusJapaneseBracket_nonneg _)
        (torusJapaneseBracket_finOne_le_one_add_abs n) hs
    have hpow : 1 ≤ Real.sqrt 2 ^ |s| := Real.one_le_rpow h1 (abs_nonneg s)
    calc
      torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ s ≤ 1 * (1 + |(n : ℝ)|) ^ s := by
        simpa only [one_mul] using hle
      _ ≤ Real.sqrt 2 ^ |s| * (1 + |(n : ℝ)|) ^ s :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by positivity) s)
  · set t : ℝ := -s
    have ht : 0 < t := neg_pos.2 hs
    have hJBpos : 0 < torusJapaneseBracket (fun _ : Fin 1 ↦ n) := torusJapaneseBracket_pos _
    have hWpos : 0 < 1 + |(n : ℝ)| := add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)
    have hposJ : 0 < torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ t :=
      Real.rpow_pos_of_pos hJBpos t
    have hposW : 0 < (1 + |(n : ℝ)|) ^ t := Real.rpow_pos_of_pos hWpos t
    have hpow : (1 + |(n : ℝ)|) ^ t ≤
        Real.sqrt 2 ^ t * torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ t := by
      rw [← Real.mul_rpow (Real.sqrt_nonneg 2) hJBpos.le]
      exact Real.rpow_le_rpow hWpos.le
        (one_add_abs_le_sqrt_two_mul_torusJapaneseBracket_finOne n) ht.le
    rw [abs_of_neg hs, show s = -t from (neg_neg s).symm,
      Real.rpow_neg hJBpos.le t, Real.rpow_neg hWpos.le t, neg_neg]
    calc
      (torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ t)⁻¹
          = 1 * (torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ t)⁻¹ := (one_mul _).symm
      _ = ((1 + |(n : ℝ)|) ^ t)⁻¹ * (1 + |(n : ℝ)|) ^ t *
            (torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ t)⁻¹ := by
          rw [inv_mul_cancel₀ hposW.ne']
      _ ≤ ((1 + |(n : ℝ)|) ^ t)⁻¹ *
            (Real.sqrt 2 ^ t * torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ t) *
            (torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ t)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (inv_nonneg.2 hposW.le)) (inv_nonneg.2 hposJ.le)
      _ = Real.sqrt 2 ^ t * ((1 + |(n : ℝ)|) ^ t)⁻¹ *
            (torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ t *
              (torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ t)⁻¹) := by ring
      _ = Real.sqrt 2 ^ t * ((1 + |(n : ℝ)|) ^ t)⁻¹ := by
          rw [mul_inv_cancel₀ hposJ.ne', mul_one]

private theorem memℓp_circleSobolev_finOne (s : ℝ) (u : TorusRealSobolev (Fin 1) s) :
    Memℓp (fun n : ℤ ↦ TauCeti.CircleSobolev.weight s n • u.val.fourierCoeff (fun _ ↦ n)) 2 := by
  rw [TauCeti.CircleSobolev.memℓp_weight_smul_iff]
  have hu : Summable (fun n : ℤ ↦
      torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ (2 * s) *
        ‖u.val.fourierCoeff (fun _ ↦ n)‖ ^ 2) :=
    (summable_finOne_iff _).1 (memTorusRealSobolev_iff.1 u.mem)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    (hu.mul_left ((Real.sqrt 2 ^ |s|) ^ 2))
  have hle : TauCeti.CircleSobolev.weight s n * ‖u.val.fourierCoeff (fun _ ↦ n)‖ ≤
      Real.sqrt 2 ^ |s| *
        (torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ s * ‖u.val.fourierCoeff (fun _ ↦ n)‖) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (circleSobolev_weight_le s n) (norm_nonneg _)
  have hsq := pow_le_pow_left₀
    (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg s n) (norm_nonneg _)) hle 2
  refine hsq.trans_eq ?_
  rw [mul_pow, mul_pow, rpow_sq_eq_two_mul (torusJapaneseBracket_nonneg _) s]

private theorem summable_torusRealSobolev_finOne_of_circleSobolev (s : ℝ)
    (v : TauCeti.CircleSobolev s ℂ) :
    Summable (fun k : Fin 1 → ℤ ↦ torusJapaneseBracket k ^ (2 * s) * ‖v.coeff (k 0)‖ ^ 2) := by
  rw [summable_finOne_iff]
  have hv : Summable (fun n : ℤ ↦ (TauCeti.CircleSobolev.weight s n * ‖v.coeff n‖) ^ 2) :=
    (TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff v).summable
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg _) _) (sq_nonneg _))
    (fun n ↦ ?_) (hv.mul_left ((Real.sqrt 2 ^ |s|) ^ 2))
  have hle : torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ s * ‖v.coeff n‖ ≤
      Real.sqrt 2 ^ |s| * (TauCeti.CircleSobolev.weight s n * ‖v.coeff n‖) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (torusJapaneseBracket_finOne_rpow_le s n) (norm_nonneg _)
  have hsq := pow_le_pow_left₀
    (mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg _) _) (norm_nonneg _)) hle 2
  refine Eq.trans_le ?_ (hsq.trans_eq (mul_pow _ _ 2))
  rw [mul_pow, rpow_sq_eq_two_mul (torusJapaneseBracket_nonneg _) s]

private def toCircleSobolevLinearEquiv (s : ℝ) :
    TorusRealSobolev (Fin 1) s ≃ₗ[ℂ] TauCeti.CircleSobolev s ℂ where
  toFun u := ⟨fun n ↦ u.val.fourierCoeff (fun _ ↦ n), memℓp_circleSobolev_finOne s u⟩
  map_add' u v := by
    ext n
    simp [val_add, TorusDistribution.fourierCoeff_add]
  map_smul' c u := by
    ext n
    simp [val_smul, TorusDistribution.fourierCoeff_smul]
  invFun v :=
    ofFourierCoeffs (fun k : Fin 1 → ℤ ↦ v.coeff (k 0))
      (summable_torusRealSobolev_finOne_of_circleSobolev s v)
  left_inv u := by
    apply TorusRealSobolev.ext
    refine TorusDistribution.ext_fourierCoeff fun k ↦ ?_
    rw [fourierCoeff_ofFourierCoeffs]
    exact congrArg u.val.fourierCoeff (finOne_eq k).symm
  right_inv v := by
    ext n
    exact fourierCoeff_ofFourierCoeffs _ _ _

private theorem norm_toCircleSobolevLinearEquiv_le (s : ℝ) (u : TorusRealSobolev (Fin 1) s) :
    ‖toCircleSobolevLinearEquiv s u‖ ≤ Real.sqrt 2 ^ |s| * ‖u‖ := by
  have hC : 0 ≤ Real.sqrt 2 ^ |s| := Real.rpow_nonneg (Real.sqrt_nonneg 2) _
  have hsq : ‖toCircleSobolevLinearEquiv s u‖ ^ 2 ≤ (Real.sqrt 2 ^ |s| * ‖u‖) ^ 2 := by
    rw [TauCeti.CircleSobolev.norm_sq_eq_tsum, mul_pow, norm_sq_eq_tsum u, tsum_finOne,
      ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      (TauCeti.CircleSobolev.hasSum_norm_sq (toCircleSobolevLinearEquiv s u)).summable
      (((summable_finOne_iff _).1 (memTorusRealSobolev_iff.1 u.mem)).mul_left _)
    have hle : TauCeti.CircleSobolev.weight s n * ‖u.val.fourierCoeff (fun _ ↦ n)‖ ≤
        Real.sqrt 2 ^ |s| *
          (torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ s * ‖u.val.fourierCoeff (fun _ ↦ n)‖) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (circleSobolev_weight_le s n) (norm_nonneg _)
    have hpow := pow_le_pow_left₀
      (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg s n) (norm_nonneg _)) hle 2
    have hlhs : (TauCeti.CircleSobolev.weight s n * ‖u.val.fourierCoeff (fun _ ↦ n)‖) ^ 2 =
        TauCeti.CircleSobolev.weight (2 * s) n *
          ‖(toCircleSobolevLinearEquiv s u).coeff n‖ ^ 2 := by
      rw [two_mul, TauCeti.CircleSobolev.weight_add, ← sq, mul_pow]
      rfl
    have hrhs : (Real.sqrt 2 ^ |s| *
        (torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ s *
          ‖u.val.fourierCoeff (fun _ ↦ n)‖)) ^ 2 =
        (Real.sqrt 2 ^ |s|) ^ 2 *
          (torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ (2 * s) *
            ‖u.val.fourierCoeff (fun _ ↦ n)‖ ^ 2) := by
      rw [mul_pow, mul_pow, rpow_sq_eq_two_mul (torusJapaneseBracket_nonneg _) s]
    rw [← hlhs, ← hrhs]
    exact hpow
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg u))).1 hsq

private theorem norm_toCircleSobolevLinearEquiv_symm_le (s : ℝ)
    (v : TauCeti.CircleSobolev s ℂ) :
    ‖(toCircleSobolevLinearEquiv s).symm v‖ ≤ Real.sqrt 2 ^ |s| * ‖v‖ := by
  have hC : 0 ≤ Real.sqrt 2 ^ |s| := Real.rpow_nonneg (Real.sqrt_nonneg 2) _
  have hsq : ‖(toCircleSobolevLinearEquiv s).symm v‖ ^ 2 ≤ (Real.sqrt 2 ^ |s| * ‖v‖) ^ 2 := by
    rw [norm_sq_eq_tsum, tsum_finOne, mul_pow,
      TauCeti.CircleSobolev.norm_sq_eq_tsum v, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      ((summable_finOne_iff _).1
        (memTorusRealSobolev_iff.1 ((toCircleSobolevLinearEquiv s).symm v).mem))
      ((TauCeti.CircleSobolev.hasSum_norm_sq v).summable.mul_left _)
    have hcoeff : ((toCircleSobolevLinearEquiv s).symm v).val.fourierCoeff (fun _ ↦ n) =
        v.coeff n :=
      fourierCoeff_ofFourierCoeffs _ _ _
    have hle : torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ s * ‖v.coeff n‖ ≤
        Real.sqrt 2 ^ |s| * (TauCeti.CircleSobolev.weight s n * ‖v.coeff n‖) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (torusJapaneseBracket_finOne_rpow_le s n) (norm_nonneg _)
    have hpow := pow_le_pow_left₀
      (mul_nonneg (Real.rpow_nonneg (torusJapaneseBracket_nonneg _) _) (norm_nonneg _)) hle 2
    have hlhs : (torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ s * ‖v.coeff n‖) ^ 2 =
        torusJapaneseBracket (fun _ : Fin 1 ↦ n) ^ (2 * s) *
          ‖((toCircleSobolevLinearEquiv s).symm v).val.fourierCoeff (fun _ ↦ n)‖ ^ 2 := by
      rw [hcoeff, mul_pow, rpow_sq_eq_two_mul (torusJapaneseBracket_nonneg _) s]
    have hrhs : (Real.sqrt 2 ^ |s| * (TauCeti.CircleSobolev.weight s n * ‖v.coeff n‖)) ^ 2 =
        (Real.sqrt 2 ^ |s|) ^ 2 * (TauCeti.CircleSobolev.weight (2 * s) n * ‖v.coeff n‖ ^ 2) := by
      rw [two_mul, TauCeti.CircleSobolev.weight_add, ← sq, mul_pow, mul_pow]
    rw [← hlhs, ← hrhs]
    exact hpow
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg v))).1 hsq

/-- Canonical continuous linear equivalence between `TorusRealSobolev (Fin 1) s` on the 1D unit
torus `ℝ / ℤ` and `TauCeti.CircleSobolev s ℂ`. -/
def toCircleSobolevEquiv (s : ℝ) :
    TorusRealSobolev (Fin 1) s ≃L[ℂ] TauCeti.CircleSobolev s ℂ where
  toLinearEquiv := toCircleSobolevLinearEquiv s
  continuous_toFun :=
    AddMonoidHomClass.continuous_of_bound (toCircleSobolevLinearEquiv s)
      (Real.sqrt 2 ^ |s|) (norm_toCircleSobolevLinearEquiv_le s)
  continuous_invFun :=
    AddMonoidHomClass.continuous_of_bound (toCircleSobolevLinearEquiv s).symm
      (Real.sqrt 2 ^ |s|) (norm_toCircleSobolevLinearEquiv_symm_le s)

@[simp, grind =]
theorem coeff_toCircleSobolevEquiv (s : ℝ) (u : TorusRealSobolev (Fin 1) s) (n : ℤ) :
    (toCircleSobolevEquiv s u).coeff n = u.val.fourierCoeff (fun _ ↦ n) := by
  simp [toCircleSobolevEquiv, toCircleSobolevLinearEquiv]

@[simp, grind =]
theorem fourierCoeff_toCircleSobolevEquiv_symm (s : ℝ) (v : TauCeti.CircleSobolev s ℂ)
    (k : Fin 1 → ℤ) :
    ((toCircleSobolevEquiv s).symm v).val.fourierCoeff k = v.coeff (k 0) := by
  dsimp [toCircleSobolevEquiv, toCircleSobolevLinearEquiv]
  exact fourierCoeff_ofFourierCoeffs _ _ k

theorem norm_toCircleSobolevEquiv_le (s : ℝ) (u : TorusRealSobolev (Fin 1) s) :
    ‖toCircleSobolevEquiv s u‖ ≤ Real.sqrt 2 ^ |s| * ‖u‖ :=
  norm_toCircleSobolevLinearEquiv_le s u

theorem norm_toCircleSobolevEquiv_symm_le (s : ℝ) (v : TauCeti.CircleSobolev s ℂ) :
    ‖(toCircleSobolevEquiv s).symm v‖ ≤ Real.sqrt 2 ^ |s| * ‖v‖ :=
  norm_toCircleSobolevLinearEquiv_symm_le s v

/-- Modewise transport of `besselPotential` onto `TauCeti.CircleSobolev`: the `n`-th Fourier
coefficient of `besselPotential (Fin 1) s r u` scales by `(1 + n^2)^{r / 2}`. -/
theorem coeff_toCircleSobolevEquiv_besselPotential (s r : ℝ)
    (u : TorusRealSobolev (Fin 1) s) (n : ℤ) :
    (toCircleSobolevEquiv (s - r) (besselPotential (Fin 1) s r u)).coeff n =
      ((Real.sqrt (1 + (n : ℝ) ^ 2) ^ r : ℝ) : ℂ) * (toCircleSobolevEquiv s u).coeff n := by
  simp only [coeff_toCircleSobolevEquiv, fourierCoeff_besselPotential,
    torusJapaneseBracket_finOne]

end CircleSobolevBridge

end TorusRealSobolev

end PaperLib.UnitAddTorus
