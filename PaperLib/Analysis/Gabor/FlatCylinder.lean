module

public import PaperLib.Analysis.Gabor.QuasiPeriodic

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Short-Time Fourier Transform and Moyal Orthogonality on the Flat Cylinder

This module constructs the short-time Fourier transform $V_g^\nu$ acting on the $\nu$-quasi-periodic
Hilbert space `Gabor.QuasiPeriodicL2 ν` with values in $L^2([0, 1) \times \mathbb{R})$ over the
flat-cylinder fundamental strip:

1. **Flat-cylinder fundamental domain and measure**: the strip `Gabor.flatCylinderStrip`
   ($[0, 1) \times \mathbb{R}$), its partition of phase space $\mathbb{R}^2$ under horizontal
   integer shifts $(x, \xi) + (k, 0)$, and the product measure `Gabor.flatCylinderMeasure`
   identified with restricted planar Lebesgue measure.
2. **$L^2$ Fourier-series flat-cylinder STFT and Moyal's formula**: the orthogonal phase-space
   modes `Gabor.quasiPeriodicStftBasisElem`, the bounded linear operator
   `Gabor.quasiPeriodicStftCLM` defined for every window $g \in L^2(\mathbb{R})$, its unconditional
   Fourier-mode series expansion, Moyal's orthogonality identity `Gabor.inner_quasiPeriodicStftCLM`,
   and the linear isometry `Gabor.quasiPeriodicStftIsometry` for unit-norm windows.
3. **Pointwise integral STFT on $W(L^\infty, \ell^1)$**: the pointwise integral transform
   `Gabor.quasiPeriodicStftFun`, its $\Sigma_\nu$-periodization adjointness formula, horizontal
   phase quasi-periodicity, evaluation on Fourier modes, and almost-everywhere agreement with
   `Gabor.quasiPeriodicStftCLM` on $[0, 1) \times \mathbb{R}$.

## Main declarations

- Flat-cylinder domain and measure (`Gabor`): `flatCylinderStrip`, `mem_flatCylinderStrip`,
  `iUnion_flatCylinderStrip_add_int`, `pairwise_disjoint_flatCylinderStrip_add_int`,
  `flatCylinderMeasure`, `flatCylinderMeasure_eq_restrict`.
- $L^2$ flat-cylinder STFT and Moyal identity (`Gabor`): `conjLp`, `coeFn_conjLp`, `inner_conjLp`,
  `quasiPeriodicStftBasisElem`, `coeFn_quasiPeriodicStftBasisElem`,
  `inner_quasiPeriodicStftBasisElem`, `norm_quasiPeriodicStftBasisElem`, `quasiPeriodicStftCLM`,
  `quasiPeriodicStftCLM_mode`, `hasSum_quasiPeriodicStftCLM`, `inner_quasiPeriodicStftCLM`,
  `norm_quasiPeriodicStftCLM_apply`, `quasiPeriodicStftIsometry`.
- Pointwise integral STFT (`Gabor`): `quasiPeriodicStftFun`,
  `quasiPeriodicStftFun_eq_inner_quasiPeriodizeL2`, `quasiPeriodicStftFun_add_int_left`,
  `quasiPeriodicStftFun_mode`, `norm_quasiPeriodicStftFun_le`, `coeFn_quasiPeriodicStftCLM_toLp`.

## Source correspondence

- `\label{def:flat-cylinder-domain}`: `flatCylinderStrip`, `mem_flatCylinderStrip`,
  `iUnion_flatCylinderStrip_add_int`, `pairwise_disjoint_flatCylinderStrip_add_int`,
  `flatCylinderMeasure`, `flatCylinderMeasure_eq_restrict`.
- `\label{thm:qp-cylinder-stft-moyal}`: `conjLp`, `quasiPeriodicStftBasisElem`,
  `inner_quasiPeriodicStftBasisElem`, `quasiPeriodicStftCLM`, `hasSum_quasiPeriodicStftCLM`,
  `inner_quasiPeriodicStftCLM`, `norm_quasiPeriodicStftCLM_apply`, `quasiPeriodicStftIsometry`,
  `quasiPeriodicStftFun`, `quasiPeriodicStftFun_eq_inner_quasiPeriodizeL2`,
  `quasiPeriodicStftFun_add_int_left`, `quasiPeriodicStftFun_mode`,
  `coeFn_quasiPeriodicStftCLM_toLp`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Gabor

/-! ### Flat-cylinder fundamental strip and measure -/

/-- Fundamental strip `[0, 1) × ℝ ⊆ ℝ × ℝ` representing the flat cylinder `ℝ / ℤ × ℝ`. -/
def flatCylinderStrip : Set (ℝ × ℝ) :=
  Set.Ico (0 : ℝ) 1 ×ˢ Set.univ

theorem flatCylinderStrip_def :
    flatCylinderStrip = Set.Ico (0 : ℝ) 1 ×ˢ Set.univ := by rfl

@[simp, grind =]
theorem mem_flatCylinderStrip {p : ℝ × ℝ} :
    p ∈ flatCylinderStrip ↔ p.1 ∈ Set.Ico (0 : ℝ) 1 := by
  simp [flatCylinderStrip_def]

/-- Horizontal integer translates of `flatCylinderStrip` cover the entire phase plane `ℝ × ℝ`. -/
theorem iUnion_flatCylinderStrip_add_int :
    (⋃ k : ℤ, (fun p : ℝ × ℝ ↦ (p.1 + k, p.2)) '' flatCylinderStrip) = Set.univ := by
  ext q
  refine ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨⌊q.1⌋, (Int.fract q.1, q.2), ?_, ?_⟩⟩
  · exact mem_flatCylinderStrip.mpr ⟨Int.fract_nonneg q.1, Int.fract_lt_one q.1⟩
  · exact Prod.ext (Int.fract_add_floor q.1) rfl

/-- Horizontal integer translates of `flatCylinderStrip` are pairwise disjoint. -/
theorem pairwise_disjoint_flatCylinderStrip_add_int :
    Pairwise (Function.onFun Disjoint
      fun k : ℤ ↦ (fun p : ℝ × ℝ ↦ (p.1 + k, p.2)) '' flatCylinderStrip) := by
  intro j k hjk
  rw [Function.onFun, Set.disjoint_left]
  rintro q ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, hq⟩
  rw [mem_flatCylinderStrip] at hp₁ hp₂
  have hfst : p₂.1 + (k : ℝ) = p₁.1 + (j : ℝ) := congrArg Prod.fst hq
  have hj_fl : ⌊p₁.1 + (j : ℝ)⌋ = j :=
    Int.floor_eq_iff.mpr ⟨by linarith [hp₁.1], by linarith [hp₁.2]⟩
  have hk_fl : ⌊p₂.1 + (k : ℝ)⌋ = k :=
    Int.floor_eq_iff.mpr ⟨by linarith [hp₂.1], by linarith [hp₂.2]⟩
  rw [hfst, hj_fl] at hk_fl
  exact hjk hk_fl

/-- Product Lebesgue measure `μ_{[0, 1)} × λ` on the flat cylinder `[0, 1) × ℝ`. -/
def flatCylinderMeasure : Measure (ℝ × ℝ) :=
  unitIntervalMeasure.prod (volume : Measure ℝ)

theorem flatCylinderMeasure_def :
    flatCylinderMeasure = unitIntervalMeasure.prod (volume : Measure ℝ) := by rfl

/-- Sigma-finiteness of `flatCylinderMeasure`. -/
instance : SigmaFinite flatCylinderMeasure := by
  have := isFiniteMeasure_unitIntervalMeasure
  rw [flatCylinderMeasure_def]
  infer_instance

/-- Identification of `flatCylinderMeasure` with planar Lebesgue measure restricted to
`flatCylinderStrip`. -/
theorem flatCylinderMeasure_eq_restrict :
    flatCylinderMeasure = (volume : Measure (ℝ × ℝ)).restrict flatCylinderStrip := by
  have h := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (Set.Ico (0 : ℝ) 1) Set.univ
  rw [Measure.restrict_univ] at h
  rw [flatCylinderMeasure_def, unitIntervalMeasure_def, flatCylinderStrip_def,
    Measure.volume_eq_prod, h]

/-! ### Complex conjugation on `L²(ℝ)` and flat-cylinder STFT basis modes -/

private lemma memLp_star_coeFn (g : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun t : ℝ ↦ star ((g : ℝ → ℂ) t)) 2 (volume : Measure ℝ) :=
  (Lp.memLp g).norm.mono'
    (continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g))
    (.of_forall fun t ↦ by simp)

/-- Pointwise complex conjugation `g ↦ ḡ` on `L²(ℝ, ℂ)`. -/
def conjLp (g : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_star_coeFn g).toLp (fun t : ℝ ↦ star ((g : ℝ → ℂ) t))

/-- Almost-everywhere evaluation of `conjLp g`. -/
theorem coeFn_conjLp (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (conjLp g : ℝ → ℂ) =ᵐ[volume] fun t : ℝ ↦ star ((g : ℝ → ℂ) t) :=
  (memLp_star_coeFn g).coeFn_toLp

@[simp]
theorem conjLp_zero : conjLp 0 = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_conjLp 0, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t h1 h2
  rw [h1, h2, Pi.zero_apply, star_zero]

/-- Antiunitary inner-product Swap `⟪conjLp g₂, conjLp g₁⟫_ℂ = ⟪g₁, g₂⟫_ℂ` on `L²(ℝ, ℂ)`. -/
theorem inner_conjLp (g₁ g₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪conjLp g₂, conjLp g₁⟫_ℂ = ⟪g₁, g₂⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_conjLp g₁, coeFn_conjLp g₂] with t h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, starRingEnd_apply, starRingEnd_apply,
    star_star, mul_comm]

@[simp]
theorem norm_conjLp (g : Lp ℂ 2 (volume : Measure ℝ)) : ‖conjLp g‖ = ‖g‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h := congrArg RCLike.re (inner_conjLp g g)
  rwa [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h

private def fourierConjShift (g : Lp ℂ 2 (volume : Measure ℝ)) (ν : ℝ) (k : ℤ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  translateLp (ν + k) (Lp.fourierTransformₗᵢ ℝ ℂ (conjLp g))

private lemma inner_fourierConjShift (g₁ g₂ : Lp ℂ 2 (volume : Measure ℝ)) (ν : ℝ) (k : ℤ) :
    ⟪fourierConjShift g₂ ν k, fourierConjShift g₁ ν k⟫_ℂ = ⟪g₁, g₂⟫_ℂ := by
  rw [fourierConjShift, fourierConjShift, (translateLp (ν + k)).inner_map_map,
    (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map, inner_conjLp]

private def quasiPeriodicStftBasisRaw (g : Lp ℂ 2 (volume : Measure ℝ)) (ν : ℝ) (k : ℤ)
    (p : ℝ × ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ) * ((ν : ℂ) + (k : ℂ) - (p.2 : ℂ))) *
    (fourierConjShift g ν k : ℝ → ℂ) p.2

private lemma norm_exp_phase (x a : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (a : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (a : ℂ) =
    ((2 * Real.pi * x * a : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma memLp_quasiPeriodicStftBasisRaw (g : Lp ℂ 2 (volume : Measure ℝ)) (ν : ℝ) (k : ℤ) :
    MemLp (quasiPeriodicStftBasisRaw g ν k) 2 flatCylinderMeasure := by
  have := isFiniteMeasure_unitIntervalMeasure
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ) * ((ν : ℂ) + (k : ℂ) - (p.2 : ℂ)))) := by
    fun_prop
  have hsnd : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (fourierConjShift g ν k : ℝ → ℂ) p.2) flatCylinderMeasure := by
    rw [flatCylinderMeasure_def]
    exact (Lp.aestronglyMeasurable (fourierConjShift g ν k)).comp_snd
  have hmeas : AEStronglyMeasurable (quasiPeriodicStftBasisRaw g ν k) flatCylinderMeasure :=
    hcont.aestronglyMeasurable.mul hsnd
  rw [memLp_two_iff_integrable_sq_norm hmeas, flatCylinderMeasure_def]
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) unitIntervalMeasure := integrable_const 1
  have h2 : Integrable (fun ξ : ℝ ↦ ‖(fourierConjShift g ν k : ℝ → ℂ) ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
      (Lp.memLp (fourierConjShift g ν k))
  refine (h1.mul_prod h2).congr (.of_forall fun p ↦ ?_)
  dsimp only [quasiPeriodicStftBasisRaw]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (p.1 : ℂ) * ((ν : ℂ) + (k : ℂ) - (p.2 : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * (p.1 : ℂ) * ((ν + k - p.2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [norm_mul, hexp, norm_exp_phase, one_mul, one_mul]

/-- The `k`-th Fourier-mode phase-space atom
`ψ_{g,ν,k}(x, ξ) = exp(2π i x (ν + k - ξ)) * 𝓕(ḡ)(ξ - ν - k)` in `L²([0, 1) × ℝ)`. -/
def quasiPeriodicStftBasisElem (g : Lp ℂ 2 (volume : Measure ℝ)) (ν : ℝ) (k : ℤ) :
    Lp ℂ 2 flatCylinderMeasure :=
  (memLp_quasiPeriodicStftBasisRaw g ν k).toLp (quasiPeriodicStftBasisRaw g ν k)

/-- Almost-everywhere evaluation of `quasiPeriodicStftBasisElem g ν k` on `[0, 1) × ℝ`. -/
theorem coeFn_quasiPeriodicStftBasisElem (g : Lp ℂ 2 (volume : Measure ℝ)) (ν : ℝ) (k : ℤ) :
    (quasiPeriodicStftBasisElem g ν k : ℝ × ℝ → ℂ) =ᵐ[flatCylinderMeasure]
      fun p : ℝ × ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ) * ((ν : ℂ) + (k : ℂ) - (p.2 : ℂ))) *
          (Lp.fourierTransformₗᵢ ℝ ℂ (conjLp g) : ℝ → ℂ) (p.2 - ν - k) := by
  have := isFiniteMeasure_unitIntervalMeasure
  have htr : ∀ᵐ p : ℝ × ℝ ∂flatCylinderMeasure,
      (fourierConjShift g ν k : ℝ → ℂ) p.2 =
        (Lp.fourierTransformₗᵢ ℝ ℂ (conjLp g) : ℝ → ℂ) (p.2 - ν - k) := by
    rw [flatCylinderMeasure_def, fourierConjShift]
    have hae := coeFn_translateLp (ν + k) (Lp.fourierTransformₗᵢ ℝ ℂ (conjLp g))
    exact (Measure.quasiMeasurePreserving_snd.ae hae).mono fun p hp ↦ by
      rw [hp, translateFun_apply, sub_sub]
  rw [quasiPeriodicStftBasisElem]
  filter_upwards [(memLp_quasiPeriodicStftBasisRaw g ν k).coeFn_toLp, htr] with p hp1 hp2
  rw [hp1, quasiPeriodicStftBasisRaw, hp2]

@[simp]
theorem quasiPeriodicStftBasisElem_zero (ν : ℝ) (k : ℤ) :
    quasiPeriodicStftBasisElem 0 ν k = 0 := by
  have hfcs0 : fourierConjShift 0 ν k = 0 := by
    simp [fourierConjShift]
  apply Lp.ext
  have := isFiniteMeasure_unitIntervalMeasure
  have hsnd0 : ∀ᵐ p : ℝ × ℝ ∂flatCylinderMeasure,
      (fourierConjShift 0 ν k : ℝ → ℂ) p.2 = 0 := by
    rw [hfcs0, flatCylinderMeasure_def]
    exact Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))
  rw [quasiPeriodicStftBasisElem]
  filter_upwards [(memLp_quasiPeriodicStftBasisRaw 0 ν k).coeFn_toLp, hsnd0,
    Lp.coeFn_zero ℂ 2 flatCylinderMeasure] with p hp1 hp2 hp3
  rw [hp1, quasiPeriodicStftBasisRaw, hp2, mul_zero, hp3, Pi.zero_apply]

/-- Cross-window orthogonality of `quasiPeriodicStftBasisElem`:
`⟪ψ_{g₂,ν,m}, ψ_{g₁,ν,k}⟫ = δ_{k,m} ⟪g₁, g₂⟫_{L²(ℝ)}`. -/
theorem inner_quasiPeriodicStftBasisElem (g₁ g₂ : Lp ℂ 2 (volume : Measure ℝ)) (ν : ℝ)
    (k m : ℤ) :
    ⟪quasiPeriodicStftBasisElem g₂ ν m, quasiPeriodicStftBasisElem g₁ ν k⟫_ℂ =
      if k = m then ⟪g₁, g₂⟫_ℂ else 0 := by
  have := isFiniteMeasure_unitIntervalMeasure
  rw [L2.inner_def]
  have hcongr : (∫ p : ℝ × ℝ, ⟪(quasiPeriodicStftBasisElem g₂ ν m : ℝ × ℝ → ℂ) p,
      (quasiPeriodicStftBasisElem g₁ ν k : ℝ × ℝ → ℂ) p⟫_ℂ ∂flatCylinderMeasure) =
      ∫ p : ℝ × ℝ,
        Complex.exp (2 * Real.pi * Complex.I * ((k - m : ℤ) : ℂ) * (p.1 : ℂ)) *
          (star ((fourierConjShift g₂ ν m : ℝ → ℂ) p.2) *
            (fourierConjShift g₁ ν k : ℝ → ℂ) p.2) ∂flatCylinderMeasure := by
    rw [quasiPeriodicStftBasisElem, quasiPeriodicStftBasisElem]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_quasiPeriodicStftBasisRaw g₂ ν m).coeFn_toLp,
      (memLp_quasiPeriodicStftBasisRaw g₁ ν k).coeFn_toLp] with p hp₂ hp₁
    rw [hp₂, hp₁, quasiPeriodicStftBasisRaw, quasiPeriodicStftBasisRaw, RCLike.inner_apply,
      starRingEnd_apply, star_mul']
    have hexp_star : star (Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ) *
        ((ν : ℂ) + (m : ℂ) - (p.2 : ℂ)))) =
        Complex.exp (-2 * Real.pi * Complex.I * (p.1 : ℂ) *
          ((ν : ℂ) + (m : ℂ) - (p.2 : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_sub, map_add, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        map_intCast]
      ring
    have hexp_prod :
        Complex.exp (-2 * Real.pi * Complex.I * (p.1 : ℂ) * ((ν : ℂ) + (m : ℂ) - (p.2 : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ) * ((ν : ℂ) + (k : ℂ) - (p.2 : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * ((k - m : ℤ) : ℂ) * (p.1 : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp_star]
    linear_combination
      (star ((fourierConjShift g₂ ν m : ℝ → ℂ) p.2) *
        (fourierConjShift g₁ ν k : ℝ → ℂ) p.2) * hexp_prod
  rw [hcongr, flatCylinderMeasure_def,
    integral_prod_mul (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((k - m : ℤ) : ℂ) * x))
      (fun ξ : ℝ ↦ star ((fourierConjShift g₂ ν m : ℝ → ℂ) ξ) *
        (fourierConjShift g₁ ν k : ℝ → ℂ) ξ),
    unitIntervalMeasure_def, integral_Ico_exp_int (k - m)]
  by_cases hkm : k = m
  · subst hkm
    simp only [sub_self, ↓reduceIte, one_mul]
    rw [← inner_fourierConjShift g₁ g₂ ν k, L2.inner_def]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, starRingEnd_apply, mul_comm]
  · have hsub : k - m ≠ 0 := sub_ne_zero.mpr hkm
    simp [hkm, hsub]

/-- Exact `L²([0, 1) × ℝ)` norm `‖ψ_{g,ν,k}‖ = ‖g‖_{L²(ℝ)}`. -/
@[simp]
theorem norm_quasiPeriodicStftBasisElem (g : Lp ℂ 2 (volume : Measure ℝ)) (ν : ℝ) (k : ℤ) :
    ‖quasiPeriodicStftBasisElem g ν k‖ = ‖g‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h := congrArg RCLike.re (inner_quasiPeriodicStftBasisElem g g ν k k)
  simpa only [↓reduceIte, inner_self_eq_norm_sq] using h

/-! ### Bounded linear flat-cylinder STFT `V_g^ν` and Moyal's identity -/

private lemma orthonormal_inv_norm_smul_basisElem {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : g ≠ 0)
    (ν : ℝ) :
    Orthonormal ℂ (fun k : ℤ ↦ ((‖g‖ : ℂ)⁻¹) • quasiPeriodicStftBasisElem g ν k) := by
  have hnorm_ne : (‖g‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hg)
  rw [orthonormal_iff_ite]
  intro m k
  rw [inner_smul_left, inner_smul_right, inner_quasiPeriodicStftBasisElem]
  by_cases hmk : m = k
  · subst hmk
    simp only [↓reduceIte, Complex.conj_inv, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    calc (‖g‖ : ℂ)⁻¹ * ((‖g‖ : ℂ)⁻¹ * (‖g‖ : ℂ) ^ 2)
        = ((‖g‖ : ℂ) * (‖g‖ : ℂ)⁻¹) * ((‖g‖ : ℂ) * (‖g‖ : ℂ)⁻¹) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hnorm_ne, mul_one]
  · have hkm : k ≠ m := Ne.symm hmk
    simp [hmk, hkm]

/-- The bounded linear short-time Fourier transform
`V_g^ν : QuasiPeriodicL2 ν →L[ℂ] Lp ℂ 2 flatCylinderMeasure` defined for every window
`g ∈ L²(ℝ)` by expanding `f` in the Fourier Hilbert basis `(e_{k,ν})_{k ∈ ℤ}`. -/
def quasiPeriodicStftCLM (ν : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    QuasiPeriodicL2 ν →L[ℂ] Lp ℂ 2 flatCylinderMeasure := by
  classical
  exact if hg : g = 0 then 0
  else
    ((‖g‖ : ℂ) • ((orthonormal_inv_norm_smul_basisElem hg ν).orthogonalFamily.linearIsometry
      |>.toContinuousLinearMap)).comp
      (quasiPeriodicBasis ν).repr.toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem quasiPeriodicStftCLM_zero_left (ν : ℝ) :
    quasiPeriodicStftCLM ν 0 = 0 := by
  simp [quasiPeriodicStftCLM]

/-- Action of `quasiPeriodicStftCLM ν g` on the `k`-th Fourier basis mode `e_{k,ν}`. -/
@[simp]
theorem quasiPeriodicStftCLM_mode (ν : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) (k : ℤ) :
    quasiPeriodicStftCLM ν g (quasiPeriodicMode ν k) = quasiPeriodicStftBasisElem g ν k := by
  classical
  rw [quasiPeriodicStftCLM]
  split_ifs with hg
  · subst hg; simp
  · have hnorm_ne : (‖g‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hg)
    have hmode : quasiPeriodicMode ν k = quasiPeriodicBasis ν k :=
      (congrFun (coe_quasiPeriodicBasis ν) k).symm
    change ((‖g‖ : ℂ) •
      ((orthonormal_inv_norm_smul_basisElem hg ν).orthogonalFamily.linearIsometry
        |>.toContinuousLinearMap))
      ((quasiPeriodicBasis ν).repr (quasiPeriodicMode ν k)) = _
    rw [hmode, (quasiPeriodicBasis ν).repr_self k, smul_apply,
      LinearIsometry.coe_toContinuousLinearMap,
      (orthonormal_inv_norm_smul_basisElem hg ν).orthogonalFamily.linearIsometry_apply_single]
    change (‖g‖ : ℂ) • ((1 : ℂ) • (((‖g‖ : ℂ)⁻¹) • quasiPeriodicStftBasisElem g ν k)) = _
    rw [one_smul, smul_smul, mul_inv_cancel₀ hnorm_ne, one_smul]

/-- Unconditional Fourier-series expansion of `V_g^ν f` in `L²([0, 1) × ℝ)`:
`V_g^ν f = ∑_{k ∈ ℤ} ⟪e_{k,ν}, f⟫ • ψ_{g,ν,k}`. -/
theorem hasSum_quasiPeriodicStftCLM (ν : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ))
    (f : QuasiPeriodicL2 ν) :
    HasSum (fun k : ℤ ↦ ⟪quasiPeriodicMode ν k, f⟫_ℂ • quasiPeriodicStftBasisElem g ν k)
      (quasiPeriodicStftCLM ν g f) := by
  have hbasis : HasSum (fun k : ℤ ↦ ⟪quasiPeriodicBasis ν k, f⟫_ℂ • quasiPeriodicBasis ν k) f := by
    simpa only [HilbertBasis.repr_apply_apply] using (quasiPeriodicBasis ν).hasSum_repr f
  have hmap := (quasiPeriodicStftCLM ν g).hasSum hbasis
  refine hmap.congr_fun fun k ↦ ?_
  have hmode : quasiPeriodicBasis ν k = quasiPeriodicMode ν k :=
    congrFun (coe_quasiPeriodicBasis ν) k
  rw [map_smul, hmode, quasiPeriodicStftCLM_mode]

/-- **Moyal's orthogonality identity on the flat cylinder**:
`⟪V_{g₂}^ν f₂, V_{g₁}^ν f₁⟫_{L²([0, 1) × ℝ)} = ⟪f₂, f₁⟫_{L²_ν(0, 1)} * ⟪g₁, g₂⟫_{L²(ℝ)}`. -/
theorem inner_quasiPeriodicStftCLM (ν : ℝ) (g₁ g₂ : Lp ℂ 2 (volume : Measure ℝ))
    (f₁ f₂ : QuasiPeriodicL2 ν) :
    ⟪quasiPeriodicStftCLM ν g₂ f₂, quasiPeriodicStftCLM ν g₁ f₁⟫_ℂ =
      ⟪f₂, f₁⟫_ℂ * ⟪g₁, g₂⟫_ℂ := by
  classical
  have hs1 := hasSum_quasiPeriodicStftCLM ν g₁ f₁
  have hs2 := hasSum_quasiPeriodicStftCLM ν g₂ f₂
  exact tendsto_nhds_unique (Filter.Tendsto.inner hs2 hs1) <| by
    have hdiag : ∀ s : Finset ℤ,
        ⟪∑ m ∈ s, ⟪quasiPeriodicMode ν m, f₂⟫_ℂ • quasiPeriodicStftBasisElem g₂ ν m,
          ∑ k ∈ s, ⟪quasiPeriodicMode ν k, f₁⟫_ℂ • quasiPeriodicStftBasisElem g₁ ν k⟫_ℂ =
          (∑ k ∈ s, ⟪f₂, quasiPeriodicBasis ν k⟫_ℂ * ⟪quasiPeriodicBasis ν k, f₁⟫_ℂ) *
            ⟪g₁, g₂⟫_ℂ := fun s ↦ by
      rw [sum_inner, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [inner_sum]
      have hsingle : ∑ k ∈ s,
          ⟪⟪quasiPeriodicMode ν m, f₂⟫_ℂ • quasiPeriodicStftBasisElem g₂ ν m,
            ⟪quasiPeriodicMode ν k, f₁⟫_ℂ • quasiPeriodicStftBasisElem g₁ ν k⟫_ℂ =
          ⟪⟪quasiPeriodicMode ν m, f₂⟫_ℂ • quasiPeriodicStftBasisElem g₂ ν m,
            ⟪quasiPeriodicMode ν m, f₁⟫_ℂ • quasiPeriodicStftBasisElem g₁ ν m⟫_ℂ := by
        refine Finset.sum_eq_single m (fun k _ hkm ↦ ?_) (fun hnm ↦ (hnm hm).elim)
        rw [inner_smul_left, inner_smul_right, inner_quasiPeriodicStftBasisElem]
        simp [hkm]
      rw [hsingle, inner_smul_left, inner_smul_right, inner_quasiPeriodicStftBasisElem]
      simp only [↓reduceIte]
      have hmode : quasiPeriodicBasis ν m = quasiPeriodicMode ν m :=
        congrFun (coe_quasiPeriodicBasis ν) m
      rw [hmode, inner_conj_symm]
      ring
    simp_rw [hdiag]
    exact ((quasiPeriodicBasis ν).hasSum_inner_mul_inner f₂ f₁).mul_const ⟪g₁, g₂⟫_ℂ

/-- Norm scaling formula `‖V_g^ν f‖ = ‖g‖ * ‖f‖` on `QuasiPeriodicL2 ν`. -/
@[simp]
theorem norm_quasiPeriodicStftCLM_apply (ν : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ))
    (f : QuasiPeriodicL2 ν) :
    ‖quasiPeriodicStftCLM ν g f‖ = ‖g‖ * ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  have h := inner_quasiPeriodicStftCLM ν g g f f
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hre : ‖quasiPeriodicStftCLM ν g f‖ ^ 2 = ‖f‖ ^ 2 * ‖g‖ ^ 2 :=
    RCLike.ofReal_injective (K := ℂ) (by simpa only [map_pow, map_mul] using h)
  linarith

/-- For a unit-norm window `‖g‖ = 1`, `V_g^ν` is a `ℂ`-linear isometry from `QuasiPeriodicL2 ν`
into `L²([0, 1) × ℝ)`. -/
def quasiPeriodicStftIsometry (ν : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) (hg : ‖g‖ = 1) :
    QuasiPeriodicL2 ν →ₗᵢ[ℂ] Lp ℂ 2 flatCylinderMeasure where
  toLinearMap := (quasiPeriodicStftCLM ν g).toLinearMap
  norm_map' f := by simp [norm_quasiPeriodicStftCLM_apply, hg]

theorem quasiPeriodicStftIsometry_def (ν : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) (hg : ‖g‖ = 1) :
    (quasiPeriodicStftIsometry ν g hg).toLinearMap =
      (quasiPeriodicStftCLM ν g).toLinearMap := by rfl

@[simp, grind =]
theorem quasiPeriodicStftIsometry_apply (ν : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) (hg : ‖g‖ = 1)
    (f : QuasiPeriodicL2 ν) :
    quasiPeriodicStftIsometry ν g hg f = quasiPeriodicStftCLM ν g f := by rfl

/-! ### Pointwise integral STFT for `g ∈ W(L∞, ℓ¹)` and a.e. identification -/

/-- Pointwise short-time Fourier transform
`V_g f(x, ξ) = ∫ t : ℝ, f.evalFun t * star (g (t - x)) * exp (-2π i t ξ)` of a `ν`-quasi-periodic
signal `f : QuasiPeriodicL2 ν` with window `g : ℝ → ℂ`. -/
def quasiPeriodicStftFun {ν : ℝ} (g : ℝ → ℂ) (f : QuasiPeriodicL2 ν) (x ξ : ℝ) : ℂ :=
  ∫ t : ℝ, f.evalFun t * star (g (t - x)) *
    Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ))

theorem quasiPeriodicStftFun_def {ν : ℝ} (g : ℝ → ℂ) (f : QuasiPeriodicL2 ν) (x ξ : ℝ) :
    quasiPeriodicStftFun g f x ξ = ∫ t : ℝ, f.evalFun t * star (g (t - x)) *
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)) := by rfl

@[simp, grind =]
theorem quasiPeriodicStftFun_apply {ν : ℝ} (g : ℝ → ℂ) (f : QuasiPeriodicL2 ν) (x ξ : ℝ) :
    quasiPeriodicStftFun g f x ξ = ∫ t : ℝ, f.evalFun t * star (g (t - x)) *
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)) := by rfl

/-- Exact periodization adjointness `V_g f(x, ξ) = ⟪Σ_ν(M_ξ T_x g), f⟫_{L²_ν(0, 1)}` for every
window `g ∈ W(L∞, ℓ¹)`. -/
theorem quasiPeriodicStftFun_eq_inner_quasiPeriodizeL2 {ν : ℝ} {g : ℝ → ℂ}
    (hg : MemWienerShiftSpace g) (f : QuasiPeriodicL2 ν) (x ξ : ℝ) :
    quasiPeriodicStftFun g f x ξ =
      ⟪quasiPeriodizeL2 ν (hg.timeFreqShiftFun x ξ), f⟫_ℂ := by
  rw [quasiPeriodicStftFun_def, inner_quasiPeriodizeL2_left (hg.timeFreqShiftFun x ξ) f]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [timeFreqShiftFun_apply, star_mul']
  have hexp : star (Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ))) =
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hexp]
  ring

/-- Horizontal phase quasi-periodicity `V_g f(x + k, ξ) = exp(2π i k (ν - ξ)) * V_g f(x, ξ)` for
all `k ∈ ℤ`. -/
theorem quasiPeriodicStftFun_add_int_left {ν : ℝ} (g : ℝ → ℂ)
    (f : QuasiPeriodicL2 ν) (k : ℤ) (x ξ : ℝ) :
    quasiPeriodicStftFun g f (x + k) ξ =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((ν : ℂ) - (ξ : ℂ))) *
        quasiPeriodicStftFun g f x ξ := by
  rw [quasiPeriodicStftFun_def, quasiPeriodicStftFun_def]
  have hcov := (measurePreserving_add_right (volume : Measure ℝ) (k : ℝ)).integral_comp
    (measurableEmbedding_addRight (k : ℝ))
    (fun t : ℝ ↦ f.evalFun t * star (g (t - (x + k))) *
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)))
  rw [← hcov, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [(isQuasiPeriodic_iff.mp f.isQuasiPeriodic_evalFun) k u,
    show u + (k : ℝ) - (x + (k : ℝ)) = u - x by ring, quasiPeriodicChar_def]
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * ((u + (k : ℝ) : ℝ) : ℂ) * (ξ : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((ν : ℂ) - (ξ : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  calc (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ)) * f.evalFun u) *
        star (g (u - x)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((u + (k : ℝ) : ℝ) : ℂ) * (ξ : ℂ))
      = (f.evalFun u * star (g (u - x))) *
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((u + (k : ℝ) : ℝ) : ℂ) * (ξ : ℂ))) := by ring
    _ = _ := by rw [hexp]; ring

/-- Uniform Cauchy--Schwarz bound on `quasiPeriodicStftFun g f x ξ` for `g ∈ W(L∞, ℓ¹)`. -/
theorem norm_quasiPeriodicStftFun_le {ν : ℝ} {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : QuasiPeriodicL2 ν) (x ξ : ℝ),
      ‖quasiPeriodicStftFun g f x ξ‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ := hg.summable_shift_scaled zero_lt_one
  refine ⟨C, hC0, fun f x ξ ↦ ?_⟩
  rw [quasiPeriodicStftFun_eq_inner_quasiPeriodizeL2 hg f x ξ]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
  have hsq : ‖quasiPeriodizeL2 ν (hg.timeFreqShiftFun x ξ)‖ ^ 2 ≤ C ^ 2 := by
    rw [QuasiPeriodicL2.norm_sq_eq_integral]
    have := isFiniteMeasure_unitIntervalMeasure
    have hae : ∀ᵐ t ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        (quasiPeriodizeL2 ν (hg.timeFreqShiftFun x ξ)).evalFun t =
          quasiPeriodize ν (timeFreqShiftFun x ξ g) t :=
      ae_restrict_of_ae (evalFun_quasiPeriodizeL2_ae_eq ν (hg.timeFreqShiftFun x ξ))
    have hpt : ∀ t : ℝ, ‖quasiPeriodize ν (timeFreqShiftFun x ξ g) t‖ ≤ C := fun t ↦ by
      have hterm : ∀ k : ℤ,
          ‖quasiPeriodicChar ν k * timeFreqShiftFun x ξ g (t - k)‖ =
            ‖g ((t - x) + 1 * ((-k : ℤ) : ℝ))‖ := fun k ↦ by
        rw [norm_mul, norm_quasiPeriodicChar, one_mul, timeFreqShiftFun_apply, norm_mul,
          norm_exp_phase ξ (t - k), one_mul]
        congr 2; push_cast; ring
      have hsum : Summable
          (fun k : ℤ ↦ ‖quasiPeriodicChar ν k * timeFreqShiftFun x ξ g (t - k)‖) := by
        simp_rw [hterm]
        exact (Equiv.neg ℤ).summable_iff.mpr (hC (t - x)).1
      rw [quasiPeriodize_def]
      refine (norm_tsum_le_tsum_norm hsum).trans ?_
      simp_rw [hterm]
      rw [show (∑' k : ℤ, ‖g ((t - x) + 1 * ↑(-k))‖) = ∑' m : ℤ, ‖g ((t - x) + 1 * m)‖ from
        (Equiv.neg ℤ).tsum_eq (fun m : ℤ ↦ ‖g ((t - x) + 1 * m)‖)]
      exact (hC (t - x)).2
    have hle_int : (∫ t in Set.Ico (0 : ℝ) 1,
        ‖(quasiPeriodizeL2 ν (hg.timeFreqShiftFun x ξ)).evalFun t‖ ^ 2) ≤
        ∫ _ in Set.Ico (0 : ℝ) 1, C ^ 2 := by
      refine integral_mono_ae ?_ (integrable_const (C ^ 2)) (hae.mono fun t ht ↦ ?_)
      · have hm : MemLp (quasiPeriodizeL2 ν (hg.timeFreqShiftFun x ξ)).evalFun 2
            unitIntervalMeasure :=
          (Lp.memLp _).ae_eq (QuasiPeriodicL2.evalFun_ae_eq_toUnitLp _).symm
        rw [← unitIntervalMeasure_def]
        exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
      · dsimp only
        rw [ht]
        exact pow_le_pow_left₀ (norm_nonneg _) (hpt t) 2
    simpa [Real.volume_Ico] using hle_int
  rw [sq, sq] at hsq
  exact nonneg_le_nonneg_of_sq_le_sq hC0 hsq

/-- Exact evaluation of `quasiPeriodicStftFun g` on the `k`-th Fourier mode `e_{k,ν}`. -/
theorem quasiPeriodicStftFun_mode (ν : ℝ) (g : ℝ → ℂ) (k : ℤ)
    (x ξ : ℝ) :
    quasiPeriodicStftFun g (quasiPeriodicMode ν k) x ξ =
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * ((ν : ℂ) + (k : ℂ) - (ξ : ℂ))) *
        𝓕 (fun t : ℝ ↦ star (g t)) (ξ - ν - k) := by
  rw [quasiPeriodicStftFun_def]
  have hae : (∫ t : ℝ, (quasiPeriodicMode ν k).evalFun t * star (g (t - x)) *
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ))) =
      ∫ t : ℝ, quasiPeriodicModeFun ν k t * star (g (t - x)) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)) :=
    integral_congr_ae ((evalFun_quasiPeriodicMode_ae_eq ν k).mono fun t ht ↦ by
      dsimp only; rw [ht])
  have hcov := (measurePreserving_add_right (volume : Measure ℝ) x).integral_comp
    (measurableEmbedding_addRight x)
    (fun t : ℝ ↦ quasiPeriodicModeFun ν k t * star (g (t - x)) *
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)))
  rw [hae, ← hcov, Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [add_sub_cancel_right, quasiPeriodicModeFun_def]
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((u + x : ℝ) : ℂ) * ((ν : ℂ) + (k : ℂ))) *
      Complex.exp (-2 * Real.pi * Complex.I * ((u + x : ℝ) : ℂ) * (ξ : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * ((ν : ℂ) + (k : ℂ) - (ξ : ℂ))) *
        Complex.exp ((↑(-2 * Real.pi * ((ξ - ν - k) * u)) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  calc Complex.exp (2 * Real.pi * Complex.I * ((u + x : ℝ) : ℂ) * ((ν : ℂ) + (k : ℂ))) *
        star (g u) * Complex.exp (-2 * Real.pi * Complex.I * ((u + x : ℝ) : ℂ) * (ξ : ℂ))
      = star (g u) *
          (Complex.exp (2 * Real.pi * Complex.I * ((u + x : ℝ) : ℂ) * ((ν : ℂ) + (k : ℂ))) *
            Complex.exp (-2 * Real.pi * Complex.I * ((u + x : ℝ) : ℂ) * (ξ : ℂ))) := by ring
    _ = _ := by rw [hexp]; ring

/-- For every window `g ∈ W(L∞, ℓ¹)` and signal `f : QuasiPeriodicL2 ν`, the `L²` operator
`quasiPeriodicStftCLM ν (hg.memLp_two.toLp g) f` agrees almost everywhere on
`[0, 1) × ℝ` with the pointwise integral `quasiPeriodicStftFun g f`. -/
theorem coeFn_quasiPeriodicStftCLM_toLp {ν : ℝ} {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    (f : QuasiPeriodicL2 ν) :
    (quasiPeriodicStftCLM ν (hg.memLp_two.toLp g) f : ℝ × ℝ → ℂ) =ᵐ[flatCylinderMeasure]
      fun p : ℝ × ℝ ↦ quasiPeriodicStftFun g f p.1 p.2 := by
  have := isFiniteMeasure_unitIntervalMeasure
  let gLp : Lp ℂ 2 (volume : Measure ℝ) := hg.memLp_two.toLp g
  have hstar_int : Integrable (fun t : ℝ ↦ star (g t)) (volume : Measure ℝ) :=
    hg.integrable.norm.mono'
      (continuous_star.comp_aestronglyMeasurable hg.aestronglyMeasurable)
      (.of_forall fun t ↦ by simp)
  have hstar_mem : MemLp (fun t : ℝ ↦ star (g t)) 2 (volume : Measure ℝ) :=
    hg.memLp_two.norm.mono'
      (continuous_star.comp_aestronglyMeasurable hg.aestronglyMeasurable)
      (.of_forall fun t ↦ by simp)
  have hconj_eq : conjLp gLp = hstar_mem.toLp (fun t : ℝ ↦ star (g t)) := by
    apply Lp.ext
    filter_upwards [coeFn_conjLp gLp, hg.memLp_two.coeFn_toLp, hstar_mem.coeFn_toLp] with
      t h1 h2 h3
    rw [h1, h2, h3]
  have hft_ae : (Lp.fourierTransformₗᵢ ℝ ℂ (conjLp gLp) : ℝ → ℂ) =ᵐ[volume]
      𝓕 (fun t : ℝ ↦ star (g t)) := by
    rw [hconj_eq]
    exact hstar_int.coeFn_fourier_toLp hstar_mem
  have hmode_ae : ∀ k : ℤ,
      (quasiPeriodicStftCLM ν gLp (quasiPeriodicMode ν k) : ℝ × ℝ → ℂ) =ᵐ[flatCylinderMeasure]
        fun p : ℝ × ℝ ↦ quasiPeriodicStftFun g (quasiPeriodicMode ν k) p.1 p.2 := fun k ↦ by
    rw [quasiPeriodicStftCLM_mode]
    have hsnd : ∀ᵐ p : ℝ × ℝ ∂flatCylinderMeasure,
        (Lp.fourierTransformₗᵢ ℝ ℂ (conjLp gLp) : ℝ → ℂ) (p.2 - ν - k) =
          𝓕 (fun t : ℝ ↦ star (g t)) (p.2 - ν - k) := by
      rw [flatCylinderMeasure_def]
      have hshift : ∀ᵐ ξ : ℝ ∂volume,
          (Lp.fourierTransformₗᵢ ℝ ℂ (conjLp gLp) : ℝ → ℂ) (ξ - ν - k) =
            𝓕 (fun t : ℝ ↦ star (g t)) (ξ - ν - k) := by
        simpa only [sub_sub] using
          (measurePreserving_sub_right volume (ν + k)).quasiMeasurePreserving.ae hft_ae
      exact Measure.quasiMeasurePreserving_snd.ae hshift
    filter_upwards [coeFn_quasiPeriodicStftBasisElem gLp ν k, hsnd] with p hp1 hp2
    rw [hp1, hp2, quasiPeriodicStftFun_mode ν g k p.1 p.2]
  let eℤ : ℕ ≃ ℤ := (Denumerable.eqv ℤ).symm
  let c : ℤ → ℂ := fun k ↦ ⟪quasiPeriodicMode ν k, f⟫_ℂ
  let S : ℕ → QuasiPeriodicL2 ν := fun N ↦
    ∑ j ∈ Finset.range N, c (eℤ j) • quasiPeriodicMode ν (eℤ j)
  have hS_lim : Tendsto S atTop (𝓝 f) := by
    have hbasis : HasSum (fun k : ℤ ↦ c k • quasiPeriodicMode ν k) f := by
      have hb := (quasiPeriodicBasis ν).hasSum_repr f
      refine hb.congr_fun fun k ↦ ?_
      have hm : quasiPeriodicBasis ν k = quasiPeriodicMode ν k :=
        congrFun (coe_quasiPeriodicBasis ν) k
      rw [HilbertBasis.repr_apply_apply, hm]
    exact (eℤ.hasSum_iff.mpr hbasis).tendsto_sum_nat
  have hL2_lim : Tendsto (fun N : ℕ ↦ quasiPeriodicStftCLM ν gLp (S N)) atTop
      (𝓝 (quasiPeriodicStftCLM ν gLp f)) :=
    (quasiPeriodicStftCLM ν gLp).continuous.tendsto f |>.comp hS_lim
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hL2_lim).exists_seq_tendsto_ae'
  have hSN_ae : ∀ N : ℕ,
      (quasiPeriodicStftCLM ν gLp (S N) : ℝ × ℝ → ℂ) =ᵐ[flatCylinderMeasure]
        fun p : ℝ × ℝ ↦ quasiPeriodicStftFun g (S N) p.1 p.2 := by
    intro N
    induction N with
    | zero =>
      simp only [S, Finset.range_zero, Finset.sum_empty, map_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 flatCylinderMeasure] with p hp
      rw [hp, Pi.zero_apply, quasiPeriodicStftFun_eq_inner_quasiPeriodizeL2 hg 0 p.1 p.2,
        inner_zero_right]
    | succ N ih =>
      simp only [S, Finset.sum_range_succ, map_add, map_smul]
      filter_upwards [ih, Lp.coeFn_add (quasiPeriodicStftCLM ν gLp (S N))
        (c (eℤ N) • quasiPeriodicStftCLM ν gLp (quasiPeriodicMode ν (eℤ N))),
        Lp.coeFn_smul (c (eℤ N)) (quasiPeriodicStftCLM ν gLp (quasiPeriodicMode ν (eℤ N))),
        hmode_ae (eℤ N)] with p hip hadd hsmul hm
      rw [hadd, Pi.add_apply, hip, hsmul, Pi.smul_apply, smul_eq_mul, hm,
        quasiPeriodicStftFun_eq_inner_quasiPeriodizeL2 hg
          (∑ x ∈ Finset.range N, c (eℤ x) • quasiPeriodicMode ν (eℤ x) +
            c (eℤ N) • quasiPeriodicMode ν (eℤ N)) p.1 p.2,
        quasiPeriodicStftFun_eq_inner_quasiPeriodizeL2 hg (S N) p.1 p.2,
        quasiPeriodicStftFun_eq_inner_quasiPeriodizeL2 hg (quasiPeriodicMode ν (eℤ N)) p.1 p.2,
        inner_add_right, inner_smul_right]
  have hall_ae : ∀ᵐ p : ℝ × ℝ ∂flatCylinderMeasure, ∀ n : ℕ,
      (quasiPeriodicStftCLM ν gLp (S (ns n)) : ℝ × ℝ → ℂ) p =
        quasiPeriodicStftFun g (S (ns n)) p.1 p.2 :=
    ae_all_iff.mpr fun n ↦ hSN_ae (ns n)
  filter_upwards [hns_ae, hall_ae] with p hp_lim hp_eq
  have hpt_lim : Tendsto (fun n : ℕ ↦ quasiPeriodicStftFun g (S (ns n)) p.1 p.2) atTop
      (𝓝 (quasiPeriodicStftFun g f p.1 p.2)) := by
    simp_rw [quasiPeriodicStftFun_eq_inner_quasiPeriodizeL2 hg _ p.1 p.2]
    exact tendsto_const_nhds.inner (hS_lim.comp hns_mono)
  exact tendsto_nhds_unique (hp_lim.congr hp_eq) hpt_lim

end Gabor
