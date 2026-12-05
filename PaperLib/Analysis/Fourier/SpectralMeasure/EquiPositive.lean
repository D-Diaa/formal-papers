module

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
public import PaperLib.Analysis.Fourier.SpectralMeasure.Lattice
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Equi-Positive Families, Perturbation Stability, and Phase-Averaging Bounds

Harmonic-analytic foundations for spectrality of infinite convolutions on
`EuclideanSpace ℝ (Fin d)`:

1. **Equi-positive families**: `IsEpsEquiPositiveFamily` and `IsEquiPositiveFamily` on
   `centeredCube d`, equivalence with `unitCubeIco d`, shift-function characterization,
   monotonicity, explicit cube Fourier transform formulas, and positive/negative witnesses.
2. **Total-variation perturbation inclusion and stability**: `IsEpsPerturbationSubset` directly via
   `MeasureTheory.tvDist μ ν` (`|μ - ν|(univ) ∈ [0, 2]`, no factor of 2), pointwise modulus
   stability, indexed common-shift preservation ($k_{x,\nu_1} = k_{x,\nu_2}$), and perturbation
   stability, with positive and sharp negative (`ε ≤ 2`) witnesses.
3. **Phase-averaging and cosine infinite-product bounds**: uniform cosine bounds for finite
   averages of unit complex exponentials, `phaseAvgLowerBound` (strictly in `(0, 1)` including
   `θ = 0`), small-angle logarithmic cosine limit, geometric cosine-log summability, infinite
   product identities, and sequential prefix-and-tail modulus bounds.

## Main declarations

* `IsEpsEquiPositiveFamily`, `isEpsEquiPositiveFamily_def`, `isEpsEquiPositiveFamily_iff`,
  `IsEquiPositiveFamily`, `isEquiPositiveFamily_def`, `isEquiPositiveFamily_iff`,
  `isEpsEquiPositiveFamily_iff_unitCubeIco`, `isEquiPositiveFamily_iff_unitCubeIco`,
  `isEpsEquiPositiveFamily_iff_exists_shiftFun`, `IsEpsEquiPositiveFamily.mono_eps`,
  `IsEpsEquiPositiveFamily.mono_subset`, `IsEpsEquiPositiveFamily.isEquiPositiveFamily`,
  `IsEquiPositiveFamily.mono_subset`, `fourierMeasure_volume_restrict_centeredCube`,
  `norm_fourierMeasure_volume_restrict_unitCube`, `isEpsEquiPositiveFamily_singleton_dirac`,
  `isEquiPositiveFamily_singleton_dirac_zero`,
  `isEquiPositiveFamily_singleton_restrict_centeredCube`,
  `isEquiPositiveFamily_singleton_restrict_unitCube`,
  `not_isEquiPositiveFamily_singleton_uniformOn_pair`, `exists_not_isEquiPositiveFamily`.
* `IsEpsPerturbationSubset`, `isEpsPerturbationSubset_def`, `isEpsPerturbationSubset_iff`,
  `IsEpsPerturbationSubset.mono_eps`, `IsEpsPerturbationSubset.mono_left`,
  `IsEpsPerturbationSubset.mono_right`, `IsEpsPerturbationSubset.trans`,
  `isEpsPerturbationSubset_of_subset`, `le_norm_fourierMeasure_of_tvDist_le`,
  `exists_common_shift_of_tvDist_le`, `isEpsEquiPositiveFamily_sub_of_forall_tvDist_le`,
  `isEpsEquiPositiveFamily_sub_of_isEpsPerturbationSubset`, `exists_ne_isEpsPerturbationSubset`,
  `not_isEpsPerturbationSubset_dirac_zero_single`.
* `cos_half_le_norm_finset_avg_exp_neg_I_of_mem_Icc`, `cos_half_le_norm_avg_exp_neg_I`,
  `phaseAvgLowerBound`, `phaseAvgLowerBound_def`, `phaseAvgLowerBound_zero`,
  `phaseAvgLowerBound_of_ne_zero`, `phaseAvgLowerBound_mem_Ioo`,
  `phaseAvgLowerBound_le_norm_avg_exp_neg_I`, `exists_pos_lt_one_le_norm_avg_exp_neg_I`,
  `cos_le_norm_finset_avg_exp_neg_I_of_abs_le`, `tendsto_neg_log_cos_div_sq`, `cos_mul_pow_pos`,
  `cos_pow_pos`, `summable_log_cos_mul_pow`, `summable_log_cos_pow`, `hasProd_cos_mul_pow`,
  `hasProd_cos_pow`, `tprod_cos_mul_pow_eq_exp_tsum`, `tprod_cos_pow_eq_exp_tsum`,
  `tprod_cos_pow_pos`, `prod_range_mul_exp_tsum_log_cos_le_norm_of_tendsto_prod`,
  `hasProd_norm_nat_add_of_cos_pow_le`, `tprod_cos_pow_le_tprod_norm_nat_add`,
  `exp_tsum_log_cos_le_tprod_norm_nat_add`,
  `norm_eq_prod_range_mul_tprod_norm_nat_add_of_tendsto_prod`,
  `exp_tsum_log_cos_le_tprod_norm_finset_avg_exp_neg_I`,
  `norm_eq_prod_range_mul_tprod_norm_finset_avg_exp_neg_I_of_tendsto_prod`.
-/

public section
noncomputable section

open Filter Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace Pointwise

namespace MeasureTheory

/-! ### 1. Equi-Positive Families -/

section EquiPositiveFamilies
variable {d : ℕ}

/-- A family `Φ` of Borel measures on `EuclideanSpace ℝ (Fin d)` is `ε₀`-equi-positive if every
`μ ∈ Φ` is a probability measure, `0 < ε₀`, and there exists `δ₀ > 0` such that for every
`x ∈ centeredCube d` and `μ ∈ Φ`, some `k : Fin d → ℤ` (with `x = 0 → k = 0`) satisfies
`ε₀ ≤ ‖fourierMeasure μ (x + y + zLatticeVec k)‖` for all `‖y‖ < δ₀`. -/
@[expose] def IsEpsEquiPositiveFamily (ε₀ : ℝ)
    (Φ : Set (Measure (EuclideanSpace ℝ (Fin d)))) : Prop :=
  (∀ μ ∈ Φ, IsProbabilityMeasure μ) ∧ 0 < ε₀ ∧
    ∃ δ₀ > 0, ∀ x ∈ centeredCube d, ∀ μ ∈ Φ, ∃ k : Fin d → ℤ, (x = 0 → k = 0) ∧
      ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ < δ₀ →
        ε₀ ≤ ‖fourierMeasure μ (x + y + zLatticeVec k)‖

lemma isEpsEquiPositiveFamily_def (ε₀ : ℝ) (Φ : Set (Measure (EuclideanSpace ℝ (Fin d)))) :
    IsEpsEquiPositiveFamily ε₀ Φ =
      ((∀ μ ∈ Φ, IsProbabilityMeasure μ) ∧ 0 < ε₀ ∧
        ∃ δ₀ > 0, ∀ x ∈ centeredCube d, ∀ μ ∈ Φ, ∃ k : Fin d → ℤ, (x = 0 → k = 0) ∧
          ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ < δ₀ →
            ε₀ ≤ ‖fourierMeasure μ (x + y + zLatticeVec k)‖) := rfl

@[simp, grind =] lemma isEpsEquiPositiveFamily_iff {ε₀ : ℝ}
    {Φ : Set (Measure (EuclideanSpace ℝ (Fin d)))} :
    IsEpsEquiPositiveFamily ε₀ Φ ↔
      (∀ μ ∈ Φ, IsProbabilityMeasure μ) ∧ 0 < ε₀ ∧
        ∃ δ₀ > 0, ∀ x ∈ centeredCube d, ∀ μ ∈ Φ, ∃ k : Fin d → ℤ, (x = 0 → k = 0) ∧
          ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ < δ₀ →
            ε₀ ≤ ‖fourierMeasure μ (x + y + zLatticeVec k)‖ := Iff.rfl

/-- A family `Φ` of Borel measures on `EuclideanSpace ℝ (Fin d)` is equi-positive if it is
`ε₀`-equi-positive for some `ε₀ : ℝ`. -/
@[expose] def IsEquiPositiveFamily (Φ : Set (Measure (EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∃ ε₀ : ℝ, IsEpsEquiPositiveFamily ε₀ Φ

lemma isEquiPositiveFamily_def (Φ : Set (Measure (EuclideanSpace ℝ (Fin d)))) :
    IsEquiPositiveFamily Φ = (∃ ε₀ : ℝ, IsEpsEquiPositiveFamily ε₀ Φ) := rfl

@[simp, grind =] lemma isEquiPositiveFamily_iff {Φ : Set (Measure (EuclideanSpace ℝ (Fin d)))} :
    IsEquiPositiveFamily Φ ↔ ∃ ε₀ : ℝ, IsEpsEquiPositiveFamily ε₀ Φ := Iff.rfl

lemma IsEpsEquiPositiveFamily.isProbabilityMeasure_of_mem {ε₀ : ℝ}
    {Φ : Set (Measure (EuclideanSpace ℝ (Fin d)))} (h : IsEpsEquiPositiveFamily ε₀ Φ)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ ∈ Φ) : IsProbabilityMeasure μ := h.1 μ hμ

lemma IsEpsEquiPositiveFamily.eps_pos {ε₀ : ℝ}
    {Φ : Set (Measure (EuclideanSpace ℝ (Fin d)))} (h : IsEpsEquiPositiveFamily ε₀ Φ) :
    0 < ε₀ := h.2.1

lemma IsEpsEquiPositiveFamily.isEquiPositiveFamily {ε₀ : ℝ}
    {Φ : Set (Measure (EuclideanSpace ℝ (Fin d)))} (h : IsEpsEquiPositiveFamily ε₀ Φ) :
    IsEquiPositiveFamily Φ := ⟨ε₀, h⟩

lemma IsEquiPositiveFamily.isProbabilityMeasure_of_mem
    {Φ : Set (Measure (EuclideanSpace ℝ (Fin d)))} (h : IsEquiPositiveFamily Φ)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ ∈ Φ) : IsProbabilityMeasure μ :=
  let ⟨_, hε⟩ := h; hε.isProbabilityMeasure_of_mem hμ

/-- Monotonicity of `IsEpsEquiPositiveFamily` in the lower-bound parameter `ε₀`. -/
theorem IsEpsEquiPositiveFamily.mono_eps {ε₀ ε₁ : ℝ}
    {Φ : Set (Measure (EuclideanSpace ℝ (Fin d)))} (h : IsEpsEquiPositiveFamily ε₀ Φ)
    (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₀) : IsEpsEquiPositiveFamily ε₁ Φ :=
  ⟨h.1, hε₁, let ⟨δ₀, hδ₀, hb⟩ := h.2.2
    ⟨δ₀, hδ₀, fun x hx μ hμ ↦
      let ⟨k, hk0, hk⟩ := hb x hx μ hμ; ⟨k, hk0, fun y hy ↦ hle.trans (hk y hy)⟩⟩⟩

/-- Subset monotonicity of `IsEpsEquiPositiveFamily`. -/
theorem IsEpsEquiPositiveFamily.mono_subset {ε₀ : ℝ}
    {Φ₁ Φ₂ : Set (Measure (EuclideanSpace ℝ (Fin d)))} (h : IsEpsEquiPositiveFamily ε₀ Φ₂)
    (hsub : Φ₁ ⊆ Φ₂) : IsEpsEquiPositiveFamily ε₀ Φ₁ :=
  ⟨fun μ hμ ↦ h.1 μ (hsub hμ), h.2.1,
    let ⟨δ₀, hδ₀, hb⟩ := h.2.2; ⟨δ₀, hδ₀, fun x hx μ hμ ↦ hb x hx μ (hsub hμ)⟩⟩

/-- Subset monotonicity of `IsEquiPositiveFamily`. -/
theorem IsEquiPositiveFamily.mono_subset
    {Φ₁ Φ₂ : Set (Measure (EuclideanSpace ℝ (Fin d)))} (h : IsEquiPositiveFamily Φ₂)
    (hsub : Φ₁ ⊆ Φ₂) : IsEquiPositiveFamily Φ₁ :=
  let ⟨ε₀, hε₀⟩ := h; ⟨ε₀, hε₀.mono_subset hsub⟩

/-- Equivalence of `IsEpsEquiPositiveFamily` between `centeredCube d` and `unitCubeIco d`. -/
theorem isEpsEquiPositiveFamily_iff_unitCubeIco {ε₀ : ℝ}
    {Φ : Set (Measure (EuclideanSpace ℝ (Fin d)))} :
    IsEpsEquiPositiveFamily ε₀ Φ ↔
      (∀ μ ∈ Φ, IsProbabilityMeasure μ) ∧ 0 < ε₀ ∧
        ∃ δ₀ > 0, ∀ x ∈ unitCubeIco d, ∀ μ ∈ Φ, ∃ k : Fin d → ℤ, (x = 0 → k = 0) ∧
          ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ < δ₀ →
            ε₀ ≤ ‖fourierMeasure μ (x + y + zLatticeVec k)‖ := by
  rw [isEpsEquiPositiveFamily_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun δ₀ ↦
    and_congr_right fun _ ↦ ⟨fun h x _ μ hμ ↦ ?_, fun h x _ μ hμ ↦ ?_⟩
  · let q : Fin d → ℤ := centeredCubeQuotient x
    obtain ⟨k', hk'0, hk'⟩ := h (centeredCubeFract x) (centeredCubeFract_mem_centeredCube x) μ hμ
    refine ⟨k' - q, fun hx0 ↦ by
        subst hx0; simp only [centeredCubeFract_zero, true_implies] at hk'0; simp [q, hk'0],
      fun y hy ↦ by
        rw [show x + y + zLatticeVec (k' - q) = centeredCubeFract x + y + zLatticeVec k' by
          calc x + y + zLatticeVec (k' - q)
              = (centeredCubeFract x + zLatticeVec q) + y + (zLatticeVec k' - zLatticeVec q) := by
                rw [centeredCubeFract_add_zLatticeVec_quotient, zLatticeVec_sub]
            _ = centeredCubeFract x + y + zLatticeVec k' := by abel]
        exact hk' y hy⟩
  · let q : Fin d → ℤ := fun i ↦ ⌊x i⌋
    let x' : EuclideanSpace ℝ (Fin d) := x - zLatticeVec q
    obtain ⟨k', hk'0, hk'⟩ := h x' (fun i ↦ by
      simp only [x', q, PiLp.sub_apply, zLatticeVec_apply, Set.mem_Ico]
      exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩) μ hμ
    refine ⟨k' - q, fun hx0 ↦ by
        subst hx0; have hq0 : q = 0 := funext fun i ↦ by simp [q]
        simp [hq0, hk'0 (by simp [x', hq0])],
      fun y hy ↦ by
        rw [show x + y + zLatticeVec (k' - q) = x' + y + zLatticeVec k' by
          rw [zLatticeVec_sub]; dsimp only [x']; abel]
        exact hk' y hy⟩

/-- Equivalence of `IsEquiPositiveFamily` between `centeredCube d` and `unitCubeIco d`. -/
theorem isEquiPositiveFamily_iff_unitCubeIco {Φ : Set (Measure (EuclideanSpace ℝ (Fin d)))} :
    IsEquiPositiveFamily Φ ↔
      ∃ ε₀ : ℝ, (∀ μ ∈ Φ, IsProbabilityMeasure μ) ∧ 0 < ε₀ ∧
        ∃ δ₀ > 0, ∀ x ∈ unitCubeIco d, ∀ μ ∈ Φ, ∃ k : Fin d → ℤ, (x = 0 → k = 0) ∧
          ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ < δ₀ →
            ε₀ ≤ ‖fourierMeasure μ (x + y + zLatticeVec k)‖ :=
  exists_congr fun _ ↦ isEpsEquiPositiveFamily_iff_unitCubeIco

/-- Characterization of `IsEpsEquiPositiveFamily` via an explicit shift map `(x, μ) ↦ k x μ`. -/
theorem isEpsEquiPositiveFamily_iff_exists_shiftFun {ε₀ : ℝ}
    {Φ : Set (Measure (EuclideanSpace ℝ (Fin d)))} :
    IsEpsEquiPositiveFamily ε₀ Φ ↔
      (∀ μ ∈ Φ, IsProbabilityMeasure μ) ∧ 0 < ε₀ ∧ ∃ δ₀ > 0,
        ∃ k : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)) → (Fin d → ℤ),
          (∀ μ ∈ Φ, k 0 μ = 0) ∧ ∀ x ∈ centeredCube d, ∀ μ ∈ Φ,
            ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ < δ₀ →
              ε₀ ≤ ‖fourierMeasure μ (x + y + zLatticeVec (k x μ))‖ := by
  classical
  rw [isEpsEquiPositiveFamily_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun δ₀ ↦
    and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨k, hk0, hb⟩ x hx μ hμ ↦
      ⟨k x μ, fun hx0 ↦ hx0 ▸ hk0 μ hμ, hb x hx μ hμ⟩⟩
  let k : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)) → (Fin d → ℤ) :=
    fun x μ ↦ if hx : x ∈ centeredCube d then
      if hμ : μ ∈ Φ then Classical.choose (h x hx μ hμ) else 0 else 0
  exact ⟨k, fun μ hμ ↦ by
      have h0 := zero_mem_centeredCube d
      dsimp only [k]; rw [dite_eq_left h0, dite_eq_left hμ]
      exact (Classical.choose_spec (h 0 h0 μ hμ)).1 rfl,
    fun x hx μ hμ y hy ↦ by
      dsimp only [k]; rw [dite_eq_left hx, dite_eq_left hμ]
      exact (Classical.choose_spec (h x hx μ hμ)).2 y hy⟩

/-! #### Positive and negative witnesses -/

/-- Every singleton Dirac family `{Measure.dirac x}` is `1`-equi-positive. -/
theorem isEpsEquiPositiveFamily_singleton_dirac (x : EuclideanSpace ℝ (Fin d)) :
    IsEpsEquiPositiveFamily 1 ({Measure.dirac x} : Set (Measure (EuclideanSpace ℝ (Fin d)))) :=
  ⟨fun _ hμ ↦ by rw [mem_singleton_iff.mp hμ]; infer_instance, zero_lt_one, 1, zero_lt_one,
    fun _ _ _ hμ ↦ ⟨0, fun _ ↦ rfl, fun _ _ ↦ by
      rw [mem_singleton_iff.mp hμ, fourierMeasure_dirac, norm_expChar]⟩⟩

/-- Positive witness: `{Measure.dirac 0}` is an equi-positive family in every dimension `d`. -/
theorem isEquiPositiveFamily_singleton_dirac_zero (d : ℕ) :
    IsEquiPositiveFamily ({Measure.dirac (0 : EuclideanSpace ℝ (Fin d))} :
      Set (Measure (EuclideanSpace ℝ (Fin d)))) :=
  (isEpsEquiPositiveFamily_singleton_dirac (0 : EuclideanSpace ℝ (Fin d))).isEquiPositiveFamily

private lemma intervalIntegral_exp_neg_two_pi_I_centered (s : ℝ) :
    ∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        Complex.exp (-(2 * Real.pi * Complex.I) * (s * t : ℝ)) = (Real.sinc (Real.pi * s) : ℂ) := by
  by_cases hs : s = 0
  · subst hs; norm_num [Real.sinc_zero]
  · let c : ℂ := -(2 * Real.pi * s : ℝ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hs))) Complex.I_ne_zero
    rw [show (fun t : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (s * t : ℝ))) =
          fun t : ℝ ↦ Complex.exp (c * t) from
        funext fun t ↦ by congr 1; simp only [c]; push_cast; ring,
      integral_exp_mul_complex hc, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hs),
      show c * ((1 / 2 : ℝ) : ℂ) = -((Real.pi * s : ℝ) : ℂ) * Complex.I by
        simp only [c]; push_cast; ring,
      show c * ((-(1 / 2 : ℝ) : ℝ) : ℂ) = ((Real.pi * s : ℝ) : ℂ) * Complex.I by
        simp only [c]; push_cast; ring,
      ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_mul]
    have hnum : (Real.cos (Real.pi * s) + -(Real.sin (Real.pi * s) : ℂ) * Complex.I) -
        (Real.cos (Real.pi * s) + (Real.sin (Real.pi * s) : ℂ) * Complex.I) =
        -(2 * (Real.sin (Real.pi * s) : ℂ) * Complex.I) := by ring
    have hpi_s : ((Real.pi * s : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hs)
    simp only [c, hnum]; push_cast; field_simp [hpi_s, Complex.I_ne_zero]

/-- Explicit Fourier transform of Lebesgue measure restricted to `centeredCube d`. -/
theorem fourierMeasure_volume_restrict_centeredCube (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (centeredCube d)) ξ =
      ∏ i : Fin d, (Real.sinc (Real.pi * ξ i) : ℂ) := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  let I : Set ℝ := Set.Ico (-(1 / 2 : ℝ)) (1 / 2 : ℝ)
  have hpre : e ⁻¹' (Set.univ.pi fun _ : Fin d ↦ I) = centeredCube d := by
    ext x; simp [e, I, centeredCube_def]
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  rw [fourierMeasure_def, ← hpre, show ∫ x in e ⁻¹' (Set.univ.pi fun _ : Fin d ↦ I), expChar ξ x =
        ∫ y in Set.univ.pi fun _ : Fin d ↦ I, expChar ξ (e.symm y) by
      simpa only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] using
        hmp.setIntegral_preimage_emb e.measurableEmbedding (fun y ↦ expChar ξ (e.symm y))
          (Set.univ.pi fun _ : Fin d ↦ I),
    show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ : Fin d ↦ volume) from rfl,
    Measure.restrict_pi_pi]
  simp_rw [show ∀ y : Fin d → ℝ, expChar ξ (e.symm y) =
      ∏ i : Fin d, Complex.exp (-(2 * Real.pi * Complex.I) * (ξ i * y i : ℝ)) from fun y ↦ by
    rw [expChar_def, PiLp.inner_apply, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [e, MeasurableEquiv.symm_symm, MeasurableEquiv.toLp_apply, RCLike.inner_apply,
      conj_trivial]; congr 1; push_cast; ring]
  rw [integral_fintype_prod_eq_prod
    (f := fun (i : Fin d) (t : ℝ) ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (ξ i * t : ℝ)))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-(1 / 2 : ℝ)) ≤ 1 / 2)]
  exact intervalIntegral_exp_neg_two_pi_I_centered (ξ i)

/-- Norm of the Fourier transform of Lebesgue measure restricted to the unit cube `[0, 1]^d`. -/
theorem norm_fourierMeasure_volume_restrict_unitCube (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖fourierMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCubeIcc d)) ξ‖ =
      ∏ i : Fin d, |Real.sinc (Real.pi * ξ i)| := by
  let a : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ -(1 / 2 : ℝ))
  have himg : (· + a) '' unitCubeIco d = centeredCube d := by
    ext x; rw [centeredCube_eq_vadd_unitCubeIco]
    simp only [Set.mem_image, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by convert hy using 1; ext i; simp [a],
      fun hx ↦ ⟨x - a, by convert hx using 1; ext i; simp [a]; ring, sub_add_cancel x a⟩⟩
  have hmap : ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCubeIcc d)).map (· + a) =
      volume.restrict (centeredCube d) := by
    rw [← volume_restrict_unitCubeIco_eq, ← himg]
    exact ((measurePreserving_add_right volume a).restrict_image_emb
      (measurableEmbedding_addRight a) (unitCubeIco d)).map_eq
  rw [show ‖fourierMeasure (volume.restrict (unitCubeIcc d)) ξ‖ =
      ‖fourierMeasure (volume.restrict (centeredCube d)) ξ‖ by
        rw [← hmap, fourierMeasure_map_add_const, norm_mul, norm_expChar, one_mul],
    fourierMeasure_volume_restrict_centeredCube, norm_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [Complex.norm_real, Real.norm_eq_abs]

private lemma isEquiPositiveFamily_singleton_of_norm_eq_prod_sinc
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hnorm : ∀ ξ, ‖fourierMeasure μ ξ‖ = ∏ i : Fin d, |Real.sinc (Real.pi * ξ i)|) :
    IsEquiPositiveFamily ({μ} : Set (Measure (EuclideanSpace ℝ (Fin d)))) := by
  have hcont : Continuous (fun t : ℝ ↦ |Real.sinc (Real.pi * t)|) :=
    continuous_abs.comp (Real.continuous_sinc.comp (continuous_const.mul continuous_id))
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := -(3 / 4 : ℝ)) (b := 3 / 4)).exists_isMinOn
    ⟨0, by norm_num, by norm_num⟩ hcont.continuousOn
  have hpos : 0 < |Real.sinc (Real.pi * t₀)| := by
    refine abs_pos.mpr (ne_of_gt ?_)
    have hs : |t₀| ≤ 3 / 4 := abs_le.mpr ht₀
    rw [show Real.sinc (Real.pi * t₀) = Real.sinc (Real.pi * |t₀|) by
      rcases abs_cases t₀ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, Real.sinc_neg]]
    by_cases h0 : t₀ = 0
    · simp [h0, Real.sinc_zero]
    · rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (abs_ne_zero.mpr h0))]
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (abs_pos.mpr h0))
        (by nlinarith [Real.pi_pos])) (mul_pos Real.pi_pos (abs_pos.mpr h0))
  refine ⟨|Real.sinc (Real.pi * t₀)| ^ d,
    fun _ hν ↦ by rw [mem_singleton_iff.mp hν]; infer_instance, pow_pos hpos d,
    1 / 4, by norm_num, fun x hx _ hν ↦ ?_⟩
  rw [mem_singleton_iff.mp hν]
  refine ⟨0, fun _ ↦ rfl, fun y hy ↦ ?_⟩
  rw [zLatticeVec_zero, add_zero, hnorm]
  calc |Real.sinc (Real.pi * t₀)| ^ d
      = ∏ _i : Fin d, |Real.sinc (Real.pi * t₀)| := by simp
    _ ≤ ∏ i : Fin d, |Real.sinc (Real.pi * (x + y) i)| :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hpos.le) fun i _ ↦ hmin (by
          have hxi := mem_centeredCube_iff.mp hx i
          have hyi := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y i).trans hy.le)
          simp only [PiLp.add_apply, Set.mem_Icc]
          exact ⟨by linarith [hxi.1, hyi.1], by linarith [hxi.2, hyi.2]⟩)

/-- Positive continuous witness: Lebesgue measure restricted to `centeredCube d`. -/
theorem isEquiPositiveFamily_singleton_restrict_centeredCube (d : ℕ) :
    IsEquiPositiveFamily
      ({(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (centeredCube d)} :
        Set (Measure (EuclideanSpace ℝ (Fin d)))) :=
  isEquiPositiveFamily_singleton_of_norm_eq_prod_sinc fun ξ ↦ by
    rw [fourierMeasure_volume_restrict_centeredCube, norm_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [Complex.norm_real, Real.norm_eq_abs]

/-- Positive continuous witness: Lebesgue measure restricted to `unitCubeIcc d`. -/
theorem isEquiPositiveFamily_singleton_restrict_unitCube (d : ℕ) :
    IsEquiPositiveFamily ({(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCubeIcc d)} :
      Set (Measure (EuclideanSpace ℝ (Fin d)))) :=
  isEquiPositiveFamily_singleton_of_norm_eq_prod_sinc norm_fourierMeasure_volume_restrict_unitCube

private lemma single_zero_ne_zero [NeZero d] :
    (EuclideanSpace.single (0 : Fin d) (1 : ℝ)) ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v 0) h; simp at h0

/-- Negative witness: in positive dimension `d ≥ 1`, `{uniformOn {0, e₀}}` is not equi-positive
since its Fourier transform vanishes at `(-1/2) • e₀ + zLatticeVec k` for every `k ∈ ℤ^d`. -/
theorem not_isEquiPositiveFamily_singleton_uniformOn_pair (d : ℕ) [NeZero d] :
    ¬ IsEquiPositiveFamily (Set.singleton (ProbabilityTheory.uniformOn
      ({0, EuclideanSpace.single (0 : Fin d) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin d))))) := by
  classical
  rintro ⟨ε₀, _, hε₀, δ₀, hδ₀, hbound⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  let x₀ : EuclideanSpace ℝ (Fin d) := (-(1 / 2 : ℝ)) • e₀
  obtain ⟨k, _, hk⟩ := hbound x₀ (fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simp [x₀, e₀, Set.mem_Ico]
    · simp [x₀, e₀, hi, Set.mem_Ico]) _ rfl
  have hy := hk 0 (by simpa using hδ₀); rw [add_zero] at hy
  let A : Finset (EuclideanSpace ℝ (Fin d)) := {0, e₀}
  have hne : (0 : EuclideanSpace ℝ (Fin d)) ≠ e₀ := (single_zero_ne_zero (d := d)).symm
  have hF : fourierMeasure (ProbabilityTheory.uniformOn ({0, e₀} : Set _))
      (x₀ + zLatticeVec k) = 0 := by
    rw [show ({0, e₀} : Set _) = (A : Set _) by simp [A],
      fourierMeasure_uniformOn_finset A ⟨0, by simp [A]⟩,
      Finset.card_pair hne, Finset.sum_pair hne, expChar_zero_right, expChar_def,
      show ⟪x₀ + zLatticeVec k, e₀⟫_ℝ = -(1 / 2 : ℝ) + (k 0 : ℝ) by
        rw [inner_add_left, inner_smul_left, EuclideanSpace.inner_single_right,
          EuclideanSpace.inner_single_right]; simp [e₀],
      show -(2 * (Real.pi : ℂ) * Complex.I) * ((-(1 / 2 : ℝ) + (k 0 : ℝ) : ℝ) : ℂ) =
        Real.pi * Complex.I + ((-k 0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]; simp
  rw [hF, norm_zero] at hy; linarith

/-- Non-vacuity witness: in dimension `d ≥ 1`, there exists a non-equi-positive probability measure.
-/
theorem exists_not_isEquiPositiveFamily (d : ℕ) [NeZero d] :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure μ ∧ ¬ IsEquiPositiveFamily {μ} :=
  ⟨ProbabilityTheory.uniformOn ({0, EuclideanSpace.single (0 : Fin d) (1 : ℝ)} : Set _),
    ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨0, by simp⟩,
    not_isEquiPositiveFamily_singleton_uniformOn_pair d⟩

end EquiPositiveFamilies

/-! ### 2. Total-Variation Perturbation Inclusion and Stability -/

section EpsPerturbation
variable {d : ℕ}

/-- `Φ₁` is contained in `Φ₂` under `ε`-perturbation (`Φ₁ ⊆_ε Φ₂`) if every measure in `Φ₁` and
`Φ₂` is a probability measure and for every `ν₁ ∈ Φ₁` there exists `ν₂ ∈ Φ₂` with `tvDist ν₁ ν₂ < ε`
(where `tvDist ν₁ ν₂ = |ν₁ - ν₂|(univ) ∈ [0, 2]`). -/
@[expose] def IsEpsPerturbationSubset (ε : ℝ)
    (Φ₁ Φ₂ : Set (Measure (EuclideanSpace ℝ (Fin d)))) : Prop :=
  (∀ μ ∈ Φ₁, IsProbabilityMeasure μ) ∧ (∀ μ ∈ Φ₂, IsProbabilityMeasure μ) ∧
    ∀ ν₁ ∈ Φ₁, ∃ ν₂ ∈ Φ₂, tvDist ν₁ ν₂ < ε

lemma isEpsPerturbationSubset_def (ε : ℝ) (Φ₁ Φ₂ : Set (Measure (EuclideanSpace ℝ (Fin d)))) :
    IsEpsPerturbationSubset ε Φ₁ Φ₂ =
      ((∀ μ ∈ Φ₁, IsProbabilityMeasure μ) ∧ (∀ μ ∈ Φ₂, IsProbabilityMeasure μ) ∧
        ∀ ν₁ ∈ Φ₁, ∃ ν₂ ∈ Φ₂, tvDist ν₁ ν₂ < ε) := rfl

@[simp, grind =] lemma isEpsPerturbationSubset_iff {ε : ℝ}
    {Φ₁ Φ₂ : Set (Measure (EuclideanSpace ℝ (Fin d)))} :
    IsEpsPerturbationSubset ε Φ₁ Φ₂ ↔
      (∀ μ ∈ Φ₁, IsProbabilityMeasure μ) ∧ (∀ μ ∈ Φ₂, IsProbabilityMeasure μ) ∧
        ∀ ν₁ ∈ Φ₁, ∃ ν₂ ∈ Φ₂, tvDist ν₁ ν₂ < ε := Iff.rfl

/-- Monotonicity of `IsEpsPerturbationSubset` in the tolerance `ε`. -/
theorem IsEpsPerturbationSubset.mono_eps {ε₁ ε₂ : ℝ}
    {Φ₁ Φ₂ : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    (h : IsEpsPerturbationSubset ε₁ Φ₁ Φ₂) (hle : ε₁ ≤ ε₂) : IsEpsPerturbationSubset ε₂ Φ₁ Φ₂ :=
  ⟨h.1, h.2.1, fun ν₁ hν₁ ↦ let ⟨ν₂, hν₂, hlt⟩ := h.2.2 ν₁ hν₁; ⟨ν₂, hν₂, hlt.trans_le hle⟩⟩

/-- Contravariant monotonicity of `IsEpsPerturbationSubset` in the left family. -/
theorem IsEpsPerturbationSubset.mono_left {ε : ℝ}
    {Φ₁' Φ₁ Φ₂ : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    (h : IsEpsPerturbationSubset ε Φ₁ Φ₂) (hsub : Φ₁' ⊆ Φ₁) : IsEpsPerturbationSubset ε Φ₁' Φ₂ :=
  ⟨fun μ hμ ↦ h.1 μ (hsub hμ), h.2.1, fun ν₁ hν₁ ↦ h.2.2 ν₁ (hsub hν₁)⟩

/-- Covariant monotonicity of `IsEpsPerturbationSubset` in the right family. -/
theorem IsEpsPerturbationSubset.mono_right {ε : ℝ}
    {Φ₁ Φ₂ Φ₂' : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    (h : IsEpsPerturbationSubset ε Φ₁ Φ₂) (hprob : ∀ μ ∈ Φ₂', IsProbabilityMeasure μ)
    (hsub : Φ₂ ⊆ Φ₂') : IsEpsPerturbationSubset ε Φ₁ Φ₂' :=
  ⟨h.1, hprob, fun ν₁ hν₁ ↦ let ⟨ν₂, hν₂, hlt⟩ := h.2.2 ν₁ hν₁; ⟨ν₂, hsub hν₂, hlt⟩⟩

/-- Triangle-inequality transitivity for `IsEpsPerturbationSubset`. -/
theorem IsEpsPerturbationSubset.trans {ε₁ ε₂ : ℝ}
    {Φ₁ Φ₂ Φ₃ : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    (h₁₂ : IsEpsPerturbationSubset ε₁ Φ₁ Φ₂) (h₂₃ : IsEpsPerturbationSubset ε₂ Φ₂ Φ₃) :
    IsEpsPerturbationSubset (ε₁ + ε₂) Φ₁ Φ₃ :=
  ⟨h₁₂.1, h₂₃.2.1, fun ν₁ hν₁ ↦ by
    obtain ⟨ν₂, hν₂, hlt₁⟩ := h₁₂.2.2 ν₁ hν₁; obtain ⟨ν₃, hν₃, hlt₂⟩ := h₂₃.2.2 ν₂ hν₂
    have : IsProbabilityMeasure ν₂ := h₁₂.2.1 ν₂ hν₂
    exact ⟨ν₃, hν₃, (tvDist_triangle ν₁ ν₂ ν₃).trans_lt (add_lt_add hlt₁ hlt₂)⟩⟩

/-- Every set inclusion `Φ₁ ⊆ Φ₂` of probability-measure families satisfies `Φ₁ ⊆_ε Φ₂` (`ε > 0`).
-/
theorem isEpsPerturbationSubset_of_subset {ε : ℝ} (hε : 0 < ε)
    {Φ₁ Φ₂ : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    (hprob₂ : ∀ μ ∈ Φ₂, IsProbabilityMeasure μ) (hsub : Φ₁ ⊆ Φ₂) :
    IsEpsPerturbationSubset ε Φ₁ Φ₂ :=
  ⟨fun μ hμ ↦ hprob₂ μ (hsub hμ), hprob₂,
    fun ν₁ hν₁ ↦ ⟨ν₁, hsub hν₁, by simpa [tvDist_self] using hε⟩⟩

/-- Pointwise Fourier modulus perturbation lower bound for finite Borel measures. -/
theorem le_norm_fourierMeasure_of_tvDist_le
    {ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {ε₀ ε : ℝ} (ξ : EuclideanSpace ℝ (Fin d))
    (htv : tvDist ν₁ ν₂ ≤ ε) (hν₂ : ε₀ ≤ ‖fourierMeasure ν₂ ξ‖) :
    ε₀ - ε ≤ ‖fourierMeasure ν₁ ξ‖ := by
  have hdiff : ‖fourierMeasure ν₂ ξ - fourierMeasure ν₁ ξ‖ ≤ ε := by
    rw [norm_sub_rev]; exact (norm_fourierMeasure_sub_le_tvDist ξ).trans htv
  linarith [norm_sub_norm_le (fourierMeasure ν₂ ξ) (fourierMeasure ν₁ ξ)]

/-- Indexed common-shift perturbation theorem: preserves `k x i` verbatim across `ν₁ i` and `ν₂ i`
when `tvDist (ν₁ i) (ν₂ i) ≤ ε` against an `ε₀`-equi-positive family `ν₂ '' I`. -/
theorem exists_common_shift_of_tvDist_le {ι : Type*} {I : Set ι}
    {ν₁ ν₂ : ι → Measure (EuclideanSpace ℝ (Fin d))} {ε₀ ε : ℝ}
    (hprob₁ : ∀ i ∈ I, IsProbabilityMeasure (ν₁ i))
    (htv : ∀ i ∈ I, tvDist (ν₁ i) (ν₂ i) ≤ ε)
    (hΦ₂ : IsEpsEquiPositiveFamily ε₀ (ν₂ '' I)) :
    ∃ δ₀ > 0, ∃ k : EuclideanSpace ℝ (Fin d) → ι → (Fin d → ℤ), (∀ i ∈ I, k 0 i = 0) ∧
      ∀ i ∈ I, ∀ x ∈ centeredCube d, ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ < δ₀ →
        ε₀ ≤ ‖fourierMeasure (ν₂ i) (x + y + zLatticeVec (k x i))‖ ∧
        ε₀ - ε ≤ ‖fourierMeasure (ν₁ i) (x + y + zLatticeVec (k x i))‖ := by
  rw [isEpsEquiPositiveFamily_iff_exists_shiftFun] at hΦ₂
  obtain ⟨hprob₂, _, δ₀, hδ₀, k₂, hk₂0, hb₂⟩ := hΦ₂
  refine ⟨δ₀, hδ₀, fun x i ↦ k₂ x (ν₂ i), fun i hi ↦ hk₂0 (ν₂ i) ⟨i, hi, rfl⟩,
    fun i hi x hx y hy ↦ ?_⟩
  have := hprob₁ i hi; have := hprob₂ (ν₂ i) ⟨i, hi, rfl⟩
  have h₂ := hb₂ x hx (ν₂ i) ⟨i, hi, rfl⟩ y hy
  exact ⟨h₂, le_norm_fourierMeasure_of_tvDist_le _ (htv i hi) h₂⟩

/-- Set-level perturbation stability under non-strict bounds `tvDist ν₁ ν₂ ≤ ε < ε₀`. -/
theorem isEpsEquiPositiveFamily_sub_of_forall_tvDist_le {ε₀ ε : ℝ}
    {Φ₁ Φ₂ : Set (Measure (EuclideanSpace ℝ (Fin d)))} (hεlt : ε < ε₀)
    (hprob₁ : ∀ ν₁ ∈ Φ₁, IsProbabilityMeasure ν₁)
    (hpert : ∀ ν₁ ∈ Φ₁, ∃ ν₂ ∈ Φ₂, tvDist ν₁ ν₂ ≤ ε)
    (hΦ₂ : IsEpsEquiPositiveFamily ε₀ Φ₂) : IsEpsEquiPositiveFamily (ε₀ - ε) Φ₁ := by
  obtain ⟨hprob₂, _, δ₀, hδ₀, hb₂⟩ := hΦ₂
  refine ⟨hprob₁, sub_pos.mpr hεlt, δ₀, hδ₀, fun x hx ν₁ hν₁ ↦ ?_⟩
  obtain ⟨ν₂, hν₂, htv⟩ := hpert ν₁ hν₁; obtain ⟨k, hk0, hk⟩ := hb₂ x hx ν₂ hν₂
  have := hprob₁ ν₁ hν₁; have := hprob₂ ν₂ hν₂
  exact ⟨k, hk0, fun y hy ↦ le_norm_fourierMeasure_of_tvDist_le _ htv (hk y hy)⟩

/-- Perturbation stability of equi-positivity: if `ε < ε₀`, `Φ₁ ⊆_ε Φ₂`, and `Φ₂` is an
`ε₀`-equi-positive family, then `Φ₁` is an `(ε₀ - ε)`-equi-positive family. -/
theorem isEpsEquiPositiveFamily_sub_of_isEpsPerturbationSubset {ε₀ ε : ℝ}
    {Φ₁ Φ₂ : Set (Measure (EuclideanSpace ℝ (Fin d)))} (hεlt : ε < ε₀)
    (hpert : IsEpsPerturbationSubset ε Φ₁ Φ₂) (hΦ₂ : IsEpsEquiPositiveFamily ε₀ Φ₂) :
    IsEpsEquiPositiveFamily (ε₀ - ε) Φ₁ :=
  isEpsEquiPositiveFamily_sub_of_forall_tvDist_le hεlt hpert.1
    (fun ν₁ hν₁ ↦ let ⟨ν₂, hν₂, hlt⟩ := hpert.2.2 ν₁ hν₁; ⟨ν₂, hν₂, hlt.le⟩) hΦ₂

private lemma restrict_dirac_of_mem {α : Type*} [MeasurableSpace α] {a : α} {s : Set α}
    (hs : MeasurableSet s) (ha : a ∈ s) : (Measure.dirac a).restrict s = Measure.dirac a := by
  ext t ht; rw [Measure.restrict_apply ht, Measure.dirac_apply' _ (ht.inter hs),
    Measure.dirac_apply' _ ht]; by_cases hat : a ∈ t <;> simp [hat, ha]

private lemma restrict_dirac_of_notMem {α : Type*} [MeasurableSpace α] {a : α} {s : Set α}
    (hs : MeasurableSet s) (ha : a ∉ s) : (Measure.dirac a).restrict s = 0 := by
  ext t ht; rw [Measure.restrict_apply ht, Measure.dirac_apply' _ (ht.inter hs)]; simp [ha]

/-- Positive witness: in positive dimension `d ≥ 1` and for every `ε > 0`, there exist distinct
probability measures `ν₁ ≠ ν₂` with `0 < tvDist ν₁ ν₂` and `IsEpsPerturbationSubset ε {ν₁} {ν₂}`.
-/
theorem exists_ne_isEpsPerturbationSubset (d : ℕ) [NeZero d] {ε : ℝ} (hε : 0 < ε) :
    ∃ ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d)),
      ν₁ ≠ ν₂ ∧ ({ν₁} : Set (Measure (EuclideanSpace ℝ (Fin d)))) ≠ {ν₂} ∧
        0 < tvDist ν₁ ν₂ ∧ IsEpsPerturbationSubset ε {ν₁} {ν₂} := by
  let δ : ℝ := min (ε / 4) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have h1δ : 0 ≤ 1 - δ := by linarith [min_le_right (ε / 4) (1 / 2)]
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  let ν₁ : Measure (EuclideanSpace ℝ (Fin d)) :=
    ENNReal.ofReal (1 - δ) • Measure.dirac 0 + ENNReal.ofReal δ • Measure.dirac e₀
  let ν₂ : Measure (EuclideanSpace ℝ (Fin d)) := Measure.dirac 0
  have hν₁ : IsProbabilityMeasure ν₁ := ⟨by
    simp only [ν₁, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h1δ hδ.le, sub_add_cancel, ENNReal.ofReal_one]⟩
  have hs : MeasurableSet ({(0 : EuclideanSpace ℝ (Fin d))} : Set _) := measurableSet_singleton 0
  have he_not : e₀ ∉ ({0} : Set (EuclideanSpace ℝ (Fin d))) := by simp [e₀]
  have h0_not : (0 : EuclideanSpace ℝ (Fin d)) ∉ ({0} : Set _)ᶜ := by simp
  have hle : ENNReal.ofReal (1 - δ) • Measure.dirac (0 : EuclideanSpace ℝ (Fin d)) ≤
      Measure.dirac 0 := fun t ↦ by
    have hof : ENNReal.ofReal (1 - δ) ≤ 1 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    simpa using mul_le_mul_left hof (Measure.dirac 0 t)
  have htv : tvDist ν₁ ν₂ = 2 * δ := by
    rw [← tvDist_restrict_add_compl hs,
      show ν₁.restrict {0} = ENNReal.ofReal (1 - δ) • Measure.dirac 0 by
        simp only [ν₁, Measure.restrict_add, Measure.restrict_smul,
          restrict_dirac_of_mem hs (mem_singleton 0), restrict_dirac_of_notMem hs he_not,
          smul_zero, add_zero],
      show ν₁.restrict {0}ᶜ = ENNReal.ofReal δ • Measure.dirac e₀ by
        simp only [ν₁, Measure.restrict_add, Measure.restrict_smul,
          restrict_dirac_of_notMem hs.compl h0_not,
          restrict_dirac_of_mem hs.compl (mem_compl he_not), smul_zero, zero_add],
      restrict_dirac_of_mem hs (mem_singleton 0), restrict_dirac_of_notMem hs.compl h0_not,
      tvDist_of_le hle, tvDist_zero_right]
    simp only [measureReal_def, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ENNReal.toReal_one, ENNReal.toReal_ofReal h1δ, ENNReal.toReal_ofReal hδ.le]; ring
  have hne : ν₁ ≠ ν₂ := fun heq ↦ by rw [heq, tvDist_self] at htv; linarith
  exact ⟨ν₁, ν₂, hne, fun hs' ↦ hne (Set.singleton_eq_singleton_iff.mp hs'), by linarith,
    fun _ hμ ↦ mem_singleton_iff.mp hμ ▸ hν₁,
    fun _ hμ ↦ by rw [mem_singleton_iff.mp hμ]; infer_instance,
    fun _ hμ ↦ ⟨ν₂, rfl, by
      rw [mem_singleton_iff.mp hμ, htv]; linarith [min_le_left (ε / 4) (1 / 2)]⟩⟩

/-- Sharp negative witness: in dimension `d ≥ 1`, `{dirac 0} ⊈_ε {dirac e₀}` for `ε ≤ 2`. -/
theorem not_isEpsPerturbationSubset_dirac_zero_single (d : ℕ) [NeZero d] {ε : ℝ} (hε : ε ≤ 2) :
    ¬ IsEpsPerturbationSubset ε
      ({Measure.dirac (0 : EuclideanSpace ℝ (Fin d))} : Set (Measure (EuclideanSpace ℝ (Fin d))))
      ({Measure.dirac (EuclideanSpace.single (0 : Fin d) (1 : ℝ))} :
        Set (Measure (EuclideanSpace ℝ (Fin d)))) := by
  rintro ⟨_, _, h⟩; obtain ⟨ν₂, hν₂, hlt⟩ := h (Measure.dirac 0) rfl
  rw [mem_singleton_iff.mp hν₂, tvDist_of_mutuallySingular
    ⟨{(0 : EuclideanSpace ℝ (Fin d))}ᶜ, (measurableSet_singleton 0).compl, by simp,
      by simp [single_zero_ne_zero (d := d)]⟩] at hlt
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hlt; linarith

end EpsPerturbation

/-! ### 3. Phase-Averaging Lower Bounds -/

section PhaseAveraging

/-- Uniform cosine lower bound for the modulus of a nonempty `Finset` average of unit complex
exponentials whose phases lie in `[a, a + θ]` (`θ ∈ [0, π]`). -/
theorem cos_half_le_norm_finset_avg_exp_neg_I_of_mem_Icc {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi)
    (a : ℝ) (x : ι → ℝ) (hx : ∀ i ∈ s, x i ∈ Set.Icc a (a + θ)) :
    Real.cos (θ / 2) ≤ ‖(s.card : ℂ)⁻¹ * ∑ i ∈ s, Complex.exp (-(x i : ℂ) * Complex.I)‖ := by
  let c : ℝ := a + θ / 2
  rw [show ‖(s.card : ℂ)⁻¹ * ∑ i ∈ s, Complex.exp (-(x i : ℂ) * Complex.I)‖ =
      ‖(s.card : ℂ)⁻¹ * ∑ i ∈ s, Complex.exp (-((x i - c : ℝ) : ℂ) * Complex.I)‖ by
    calc ‖(s.card : ℂ)⁻¹ * ∑ i ∈ s, Complex.exp (-(x i : ℂ) * Complex.I)‖
        = ‖Complex.exp ((c : ℂ) * Complex.I)‖ *
            ‖(s.card : ℂ)⁻¹ * ∑ i ∈ s, Complex.exp (-(x i : ℂ) * Complex.I)‖ := by
          rw [Complex.norm_exp_ofReal_mul_I, one_mul]
      _ = ‖Complex.exp ((c : ℂ) * Complex.I) *
            ((s.card : ℂ)⁻¹ * ∑ i ∈ s, Complex.exp (-(x i : ℂ) * Complex.I))‖ :=
          (norm_mul _ _).symm
      _ = _ := by
          congr 1; rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Complex.exp_add]; congr 1; push_cast; ring]
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [show ((s.card : ℂ)⁻¹ * ∑ i ∈ s, Complex.exp (-((x i - c : ℝ) : ℂ) * Complex.I)).re =
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, Real.cos (x i - c) by
    rw [show ((s.card : ℂ)⁻¹) = (((s.card : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]]
  have hcos_term : ∀ i ∈ s, Real.cos (θ / 2) ≤ Real.cos (x i - c) := fun i hi ↦ by
    obtain ⟨hlo, hhi⟩ := Set.mem_Icc.mp (hx i hi); obtain ⟨hθ0, hθpi⟩ := Set.mem_Icc.mp hθ
    rw [← Real.cos_abs (x i - c)]
    have habs : |x i - c| ≤ θ / 2 := abs_le.mpr ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, habs.trans (by linarith)⟩ ⟨by positivity, by linarith⟩ habs
  have hsum : (s.card : ℝ) * Real.cos (θ / 2) ≤ ∑ i ∈ s, Real.cos (x i - c) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum hcos_term
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  calc Real.cos (θ / 2) = (s.card : ℝ)⁻¹ * ((s.card : ℝ) * Real.cos (θ / 2)) :=
        (inv_mul_cancel_left₀ hcard.ne' _).symm
    _ ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, Real.cos (x i - c) := by gcongr

/-- `Fin m` specialization (`m > 0`) of the phase-averaging lower bound on `[0, θ]`. -/
theorem cos_half_le_norm_avg_exp_neg_I {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi)
    {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (hx : ∀ j : Fin m, x j ∈ Set.Icc 0 θ) :
    Real.cos (θ / 2) ≤ ‖(m : ℂ)⁻¹ * ∑ j : Fin m, Complex.exp (-(x j : ℂ) * Complex.I)‖ := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  simpa using cos_half_le_norm_finset_avg_exp_neg_I_of_mem_Icc Finset.univ_nonempty hθ 0 x
    (fun j _ ↦ by simpa using hx j)

/-- Explicit uniform lower-bound constant in `(0, 1)` for finite exponential averages on `[0, θ]`
(`θ ∈ [0, π)`): `1 / 2` at `θ = 0` and `cos (θ / 2)` for `θ ≠ 0`. -/
@[expose] def phaseAvgLowerBound (θ : ℝ) : ℝ := if θ = 0 then 1 / 2 else Real.cos (θ / 2)

lemma phaseAvgLowerBound_def (θ : ℝ) :
    phaseAvgLowerBound θ = if θ = 0 then 1 / 2 else Real.cos (θ / 2) := rfl

@[simp, grind =] lemma phaseAvgLowerBound_zero : phaseAvgLowerBound 0 = 1 / 2 := by
  simp [phaseAvgLowerBound_def]

lemma phaseAvgLowerBound_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) :
    phaseAvgLowerBound θ = Real.cos (θ / 2) := by simp [phaseAvgLowerBound_def, hθ]

/-- For every `θ ∈ [0, π)`, `phaseAvgLowerBound θ` lies strictly in `(0, 1)`. -/
theorem phaseAvgLowerBound_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) Real.pi) :
    phaseAvgLowerBound θ ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨hθ0, hθpi⟩ := Set.mem_Ico.mp hθ
  by_cases h0 : θ = 0
  · subst h0; simp only [phaseAvgLowerBound_zero, Set.mem_Ioo]; norm_num
  · rw [phaseAvgLowerBound_of_ne_zero h0]
    have hpos : 0 < θ / 2 := half_pos (lt_of_le_of_ne hθ0 (Ne.symm h0))
    refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩, ?_⟩
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, by linarith⟩ hpos

/-- Uniform lower bound by `phaseAvgLowerBound θ` for finite exponential averages on `[0, θ]`. -/
theorem phaseAvgLowerBound_le_norm_avg_exp_neg_I {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) Real.pi)
    {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (hx : ∀ j : Fin m, x j ∈ Set.Icc 0 θ) :
    phaseAvgLowerBound θ ≤
      ‖(m : ℂ)⁻¹ * ∑ j : Fin m, Complex.exp (-(x j : ℂ) * Complex.I)‖ := by
  have hcos := cos_half_le_norm_avg_exp_neg_I (Set.Ico_subset_Icc_self hθ) hm x hx
  by_cases h0 : θ = 0
  · subst h0; simp only [zero_div, Real.cos_zero] at hcos; rw [phaseAvgLowerBound_zero]; linarith
  · rwa [phaseAvgLowerBound_of_ne_zero h0]

/-- Existential phase-averaging lower bound for `θ ∈ [0, π)` with `c ∈ (0, 1)`. -/
theorem exists_pos_lt_one_le_norm_avg_exp_neg_I {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) Real.pi) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ (m : ℕ), 0 < m → ∀ x : Fin m → ℝ,
      (∀ j : Fin m, x j ∈ Set.Icc 0 θ) →
        c ≤ ‖(m : ℂ)⁻¹ * ∑ j : Fin m, Complex.exp (-(x j : ℂ) * Complex.I)‖ :=
  ⟨phaseAvgLowerBound θ, phaseAvgLowerBound_mem_Ioo hθ,
    fun _ hm x hx ↦ phaseAvgLowerBound_le_norm_avg_exp_neg_I hθ hm x hx⟩

/-- Symmetric cosine lower bound: for nonempty `s`, `α ∈ [0, π/2]`, and `|x i| ≤ α` on `s`. -/
theorem cos_le_norm_finset_avg_exp_neg_I_of_abs_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) {x : ι → ℝ} (hx : ∀ i ∈ s, |x i| ≤ α) :
    Real.cos α ≤ ‖(s.card : ℂ)⁻¹ * ∑ i ∈ s, Complex.exp (-(x i : ℂ) * Complex.I)‖ := by
  simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
    cos_half_le_norm_finset_avg_exp_neg_I_of_mem_Icc (θ := 2 * α) hs
      ⟨by linarith [hα.1], by linarith [hα.2]⟩ (-α) x
      fun i hi ↦ ⟨(abs_le.mp (hx i hi)).1, by linarith [(abs_le.mp (hx i hi)).2]⟩

end PhaseAveraging

/-! ### 4. Cosine Logarithmic Limits and Infinite-Product Lower Bounds -/

section CosineProducts

private lemma one_mem_Ico_pi_div_two : (1 : ℝ) ∈ Set.Ico (0 : ℝ) (Real.pi / 2) :=
  ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩

private lemma one_sub_cos_eq_two_mul_sin_half_sq (x : ℝ) :
    1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have h := Real.sin_sq_eq_half_sub (x / 2); rw [show 2 * (x / 2) = x by ring] at h; linarith

private lemma one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  rw [one_sub_cos_eq_two_mul_sin_half_sq]; linarith [Real.sin_sq_le_sq (x := x / 2)]

/-- Small-angle logarithmic cosine limit: `-Real.log (Real.cos x) / x ^ 2 → 1 / 2` as `x → 0`. -/
theorem tendsto_neg_log_cos_div_sq :
    Tendsto (fun x : ℝ ↦ -Real.log (Real.cos x) / x ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hcos_div : Tendsto (fun x : ℝ ↦ (1 - Real.cos x) / x ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    have hsinc : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.sinc (x / 2) ^ 2) (𝓝 0) (𝓝 (1 / 2)) := by
      have hc : Continuous (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.sinc (x / 2) ^ 2) :=
        continuous_const.mul ((Real.continuous_sinc.comp (continuous_id.div_const 2)).pow 2)
      simpa [Real.sinc_zero] using hc.tendsto 0
    refine (hsinc.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [one_sub_cos_eq_two_mul_sin_half_sq, Real.sinc_of_ne_zero (div_ne_zero hx two_ne_zero)]
    field_simp [hx]
  have hlog_slope : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (1 + t)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Real.log_one, smul_eq_mul, inv_one] using
      (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero
  let g : ℝ → ℝ := fun x ↦ Real.cos x - 1
  have hg_cont : Tendsto g (𝓝 0) (𝓝 0) := by
    have hc : Continuous g := Real.continuous_cos.sub continuous_const
    simpa [g] using hc.tendsto 0
  have hg_nhds : Tendsto g (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hg_cont.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) two_pos)] with x hx_ne hx_ball
    simp only [mem_compl_iff, mem_singleton_iff, g]
    have hlt : |x| < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx_ball
    have hcos_lt : Real.cos x < 1 := by
      rw [← Real.cos_abs, ← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨abs_nonneg x, by linarith [Real.pi_gt_three]⟩ (abs_pos.mpr hx_ne)
    exact sub_ne_zero.mpr hcos_lt.ne
  have hprod := (hlog_slope.comp hg_nhds).mul hcos_div; rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hg_nhds.eventually self_mem_nhdsWithin] with x hgx
  have hgx' : g x ≠ 0 := hgx; dsimp only [Function.comp_apply]
  rw [show 1 + g x = Real.cos x by simp [g], show 1 - Real.cos x = -g x by simp [g]]
  field_simp [hgx']

/-- Positivity of `cos (c * ε ^ j)` for `c ∈ [0, π/2)`, `ε ∈ (0, 1)`, and `j : ℕ`. -/
theorem cos_mul_pow_pos {c ε : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) (Real.pi / 2))
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) : 0 < Real.cos (c * ε ^ j) :=
  Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, mul_nonneg hc.1 (pow_nonneg hε.1.le j)],
      (mul_le_of_le_one_right hc.1 (pow_le_one₀ hε.1.le hε.2.le)).trans_lt hc.2⟩

/-- For every `ε ∈ (0, 1)` and `j : ℕ`, `0 < cos (ε ^ j)`. -/
theorem cos_pow_pos {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) : 0 < Real.cos (ε ^ j) := by
  simpa using cos_mul_pow_pos one_mem_Ico_pi_div_two hε j

/-- Summability of `∑ j, log (cos (c * ε ^ j))` for `c ∈ [0, π/2)` and `ε ∈ (0, 1)`. -/
theorem summable_log_cos_mul_pow {c ε : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) (Real.pi / 2))
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) : Summable (fun j : ℕ ↦ Real.log (Real.cos (c * ε ^ j))) := by
  have hcos_c : 0 < Real.cos c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hc.1], hc.2⟩
  have hneg : Summable (fun j : ℕ ↦ -Real.log (Real.cos (c * ε ^ j))) := by
    refine Summable.of_nonneg_of_le (fun j ↦
        neg_nonneg.mpr (Real.log_nonpos (cos_mul_pow_pos hc hε j).le (Real.cos_le_one _)))
      (fun j ↦ ?_) ((summable_geometric_of_lt_one (sq_nonneg ε)
        (by nlinarith [hε.1, hε.2])).mul_left (c ^ 2 / (2 * Real.cos c)))
    have hy : 0 < Real.cos (c * ε ^ j) := cos_mul_pow_pos hc hε j
    have harg_le : c * ε ^ j ≤ c := mul_le_of_le_one_right hc.1 (pow_le_one₀ hε.1.le hε.2.le)
    have hcos_ge : Real.cos c ≤ Real.cos (c * ε ^ j) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨mul_nonneg hc.1 (pow_nonneg hε.1.le j), harg_le.trans (by linarith [hc.2, Real.pi_pos])⟩
        ⟨hc.1, by linarith [hc.2, Real.pi_pos]⟩ harg_le
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hy); rw [Real.log_inv] at h1
    calc -Real.log (Real.cos (c * ε ^ j))
        ≤ (1 - Real.cos (c * ε ^ j)) / Real.cos (c * ε ^ j) :=
          h1.trans_eq (by field_simp [hy.ne'])
      _ ≤ (1 - Real.cos (c * ε ^ j)) / Real.cos c :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr (Real.cos_le_one _)) hcos_c hcos_ge
      _ ≤ ((c * ε ^ j) ^ 2 / 2) / Real.cos c :=
          div_le_div_of_nonneg_right (one_sub_cos_le_half_sq _) hcos_c.le
      _ = (c ^ 2 / (2 * Real.cos c)) * (ε ^ 2) ^ j := by ring
  simpa only [neg_neg] using hneg.neg

/-- Summability of `∑ j, log (cos (ε ^ j))` for `ε ∈ (0, 1)`. -/
theorem summable_log_cos_pow {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun j : ℕ ↦ Real.log (Real.cos (ε ^ j))) := by
  simpa using summable_log_cos_mul_pow one_mem_Ico_pi_div_two hε

/-- `HasProd` evaluation `∏' j, cos (c * ε ^ j) = exp (∑' j, log (cos (c * ε ^ j)))`. -/
theorem hasProd_cos_mul_pow {c ε : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) (Real.pi / 2))
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    HasProd (fun j : ℕ ↦ Real.cos (c * ε ^ j))
      (Real.exp (∑' j : ℕ, Real.log (Real.cos (c * ε ^ j)))) :=
  Real.hasProd_of_hasSum_log (cos_mul_pow_pos hc hε) (summable_log_cos_mul_pow hc hε).hasSum

/-- `HasProd` evaluation `∏' j, cos (ε ^ j) = exp (∑' j, log (cos (ε ^ j)))`. -/
theorem hasProd_cos_pow {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    HasProd (fun j : ℕ ↦ Real.cos (ε ^ j))
      (Real.exp (∑' j : ℕ, Real.log (Real.cos (ε ^ j)))) :=
  Real.hasProd_of_hasSum_log (cos_pow_pos hε) (summable_log_cos_pow hε).hasSum

/-- Infinite-product identity `∏' j, cos (c * ε ^ j) = exp (∑' j, log (cos (c * ε ^ j)))`. -/
theorem tprod_cos_mul_pow_eq_exp_tsum {c ε : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) (Real.pi / 2))
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (∏' j : ℕ, Real.cos (c * ε ^ j)) = Real.exp (∑' j : ℕ, Real.log (Real.cos (c * ε ^ j))) :=
  (hasProd_cos_mul_pow hc hε).tprod_eq

/-- Infinite-product identity `∏' j, cos (ε ^ j) = exp (∑' j, log (cos (ε ^ j)))`. -/
theorem tprod_cos_pow_eq_exp_tsum {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (∏' j : ℕ, Real.cos (ε ^ j)) = Real.exp (∑' j : ℕ, Real.log (Real.cos (ε ^ j))) :=
  (hasProd_cos_pow hε).tprod_eq

/-- Strict positivity of `∏' j, cos (ε ^ j)` for `ε ∈ (0, 1)`. -/
theorem tprod_cos_pow_pos {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ∏' j : ℕ, Real.cos (ε ^ j) := by rw [tprod_cos_pow_eq_exp_tsum hε]; exact Real.exp_pos _

private lemma norm_finset_avg_exp_neg_I_le_one {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    ‖(s.card : ℂ)⁻¹ * ∑ i ∈ s, Complex.exp (-(x i : ℂ) * Complex.I)‖ ≤ 1 := by
  by_cases hs : s.Nonempty
  · rw [norm_mul, norm_inv, Complex.norm_natCast,
      inv_mul_le_iff₀ (Nat.cast_pos.mpr hs.card_pos), mul_one]
    exact (norm_sum_le s _).trans ((Finset.sum_le_sum fun i _ ↦ by
      rw [show -(x i : ℂ) * Complex.I = ((-x i : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]).trans_eq (by simp))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp

private lemma multipliable_of_nonneg_of_le_one {ι : Type*} {f : ι → ℝ}
    (hf₀ : ∀ i, 0 ≤ f i) (hf₁ : ∀ i, f i ≤ 1) : Multipliable f := by
  have hanti : Antitone (fun u : Finset ι ↦ ∏ i ∈ u, f i) := fun s t hst ↦ by
    classical
    dsimp only
    rw [← Finset.union_sdiff_of_subset hst, Finset.prod_union Finset.sdiff_disjoint.symm]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ ↦ hf₀ i)
      ((Finset.prod_le_prod₀ (fun i _ ↦ hf₀ i) fun i _ ↦ hf₁ i).trans_eq Finset.prod_const_one)
  exact ⟨⨅ u : Finset ι, ∏ i ∈ u, f i,
    tendsto_atTop_ciInf hanti ⟨0, fun _ ⟨u, hu⟩ ↦ hu ▸ Finset.prod_nonneg fun i _ ↦ hf₀ i⟩⟩

private lemma summable_log_norm_nat_add_of_cos_pow_le {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {z : ℕ → ℂ} {J : ℕ} (hle : ∀ j ≥ J, Real.cos (ε ^ (j - J)) ≤ ‖z j‖)
    (hle_one : ∀ j ≥ J, ‖z j‖ ≤ 1) : Summable (fun m : ℕ ↦ Real.log ‖z (J + m)‖) := by
  simpa only [neg_neg] using (Summable.of_nonneg_of_le
    (fun m ↦ neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _)
      (hle_one (J + m) (Nat.le_add_right J m))))
    (fun m ↦ neg_le_neg (Real.log_le_log (cos_pow_pos hε m)
      (by simpa only [Nat.add_sub_cancel_left] using hle (J + m) (Nat.le_add_right J m))))
    (summable_log_cos_pow hε).neg).neg

/-- Combined prefix-and-tail modulus lower bound for sequentially convergent complex products. -/
theorem prod_range_mul_exp_tsum_log_cos_le_norm_of_tendsto_prod {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {z : ℕ → ℂ} {p : ℂ} {J : ℕ}
    (ht : Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range N, z j) atTop (𝓝 p))
    (hle : ∀ j ≥ J, Real.cos (ε ^ (j - J)) ≤ ‖z j‖) :
    (∏ j ∈ Finset.range J, ‖z j‖) * Real.exp (∑' m : ℕ, Real.log (Real.cos (ε ^ m))) ≤ ‖p‖ := by
  have ht_shift : Tendsto (fun M : ℕ ↦ ‖∏ j ∈ Finset.range (J + M), z j‖) atTop (𝓝 ‖p‖) :=
    (ht.norm.comp (tendsto_add_atTop_nat J)).congr fun M ↦ by simp [Nat.add_comm]
  refine le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul (hasProd_cos_pow hε).tendsto_prod_nat)
    ht_shift fun M ↦ ?_
  rw [Finset.prod_range_add, norm_mul, norm_prod, norm_prod]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun m _ ↦ (cos_pow_pos hε m).le)
    fun m _ ↦ by simpa only [Nat.add_sub_cancel_left] using hle (J + m) (Nat.le_add_right J m))
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- `HasProd` evaluation `∏' m, ‖z (J + m)‖ = exp (∑' m, log ‖z (J + m)‖)`. -/
theorem hasProd_norm_nat_add_of_cos_pow_le {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {z : ℕ → ℂ} {J : ℕ} (hle : ∀ j ≥ J, Real.cos (ε ^ (j - J)) ≤ ‖z j‖)
    (hle_one : ∀ j ≥ J, ‖z j‖ ≤ 1) :
    HasProd (fun m : ℕ ↦ ‖z (J + m)‖) (Real.exp (∑' m : ℕ, Real.log ‖z (J + m)‖)) :=
  Real.hasProd_of_hasSum_log
    (fun m ↦ (cos_pow_pos hε m).trans_le
      (by simpa only [Nat.add_sub_cancel_left] using hle (J + m) (Nat.le_add_right J m)))
    (summable_log_norm_nat_add_of_cos_pow_le hε hle hle_one).hasSum

/-- Infinite-product lower bound `∏' m, cos (ε ^ m) ≤ ∏' m, ‖z (J + m)‖`. -/
theorem tprod_cos_pow_le_tprod_norm_nat_add {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {z : ℕ → ℂ} {J : ℕ} (hle : ∀ j ≥ J, Real.cos (ε ^ (j - J)) ≤ ‖z j‖)
    (hle_one : ∀ j ≥ J, ‖z j‖ ≤ 1) :
    (∏' m : ℕ, Real.cos (ε ^ m)) ≤ ∏' m : ℕ, ‖z (J + m)‖ := by
  rw [tprod_cos_pow_eq_exp_tsum hε, (hasProd_norm_nat_add_of_cos_pow_le hε hle hle_one).tprod_eq,
    Real.exp_le_exp]
  exact (summable_log_cos_pow hε).tsum_le_tsum (fun m ↦ Real.log_le_log (cos_pow_pos hε m)
    (by simpa only [Nat.add_sub_cancel_left] using hle (J + m) (Nat.le_add_right J m)))
    (summable_log_norm_nat_add_of_cos_pow_le hε hle hle_one)

/-- Exponential cosine-log lower bound `exp (∑' m, log (cos (ε ^ m))) ≤ ∏' m, ‖z (J + m)‖`. -/
theorem exp_tsum_log_cos_le_tprod_norm_nat_add {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {z : ℕ → ℂ} {J : ℕ} (hle : ∀ j ≥ J, Real.cos (ε ^ (j - J)) ≤ ‖z j‖)
    (hle_one : ∀ j ≥ J, ‖z j‖ ≤ 1) :
    Real.exp (∑' m : ℕ, Real.log (Real.cos (ε ^ m))) ≤ ∏' m : ℕ, ‖z (J + m)‖ :=
  tprod_cos_pow_eq_exp_tsum hε ▸ tprod_cos_pow_le_tprod_norm_nat_add hε hle hle_one

/-- Sequential norm factorization into finite prefix and infinite modulus tail. -/
theorem norm_eq_prod_range_mul_tprod_norm_nat_add_of_tendsto_prod
    {z : ℕ → ℂ} {p : ℂ} {J : ℕ}
    (ht : Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range N, z j) atTop (𝓝 p))
    (hle_one : ∀ j ≥ J, ‖z j‖ ≤ 1) :
    ‖p‖ = (∏ j ∈ Finset.range J, ‖z j‖) * ∏' m : ℕ, ‖z (J + m)‖ := by
  have hm : Multipliable (fun m : ℕ ↦ ‖z (J + m)‖) :=
    multipliable_of_nonneg_of_le_one (fun _ ↦ norm_nonneg _)
      fun m ↦ hle_one (J + m) (Nat.le_add_right J m)
  have ht_shift : Tendsto (fun M : ℕ ↦ ‖∏ j ∈ Finset.range (J + M), z j‖) atTop (𝓝 ‖p‖) :=
    (ht.norm.comp (tendsto_add_atTop_nat J)).congr fun M ↦ by simp [Nat.add_comm]
  have hprod_lim : Tendsto
      (fun M : ℕ ↦ (∏ j ∈ Finset.range J, ‖z j‖) * ∏ m ∈ Finset.range M, ‖z (J + m)‖)
      atTop (𝓝 ((∏ j ∈ Finset.range J, ‖z j‖) * ∏' m : ℕ, ‖z (J + m)‖)) :=
    tendsto_const_nhds.mul hm.tendsto_prod_tprod_nat
  exact tendsto_nhds_unique ht_shift (hprod_lim.congr fun M ↦ by
    rw [Finset.prod_range_add, norm_mul, norm_prod, norm_prod])

/-- Direct exponential cosine-log lower bound for the tail infinite product of finite exponential
averages with phases `|x j i| ≤ ε ^ (j - J)` (`j ≥ J`, `ε ∈ (0, 1)`). -/
theorem exp_tsum_log_cos_le_tprod_norm_finset_avg_exp_neg_I {ι : Type*}
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {s : ℕ → Finset ι} {x : ℕ → ι → ℝ} {J : ℕ}
    (hs : ∀ j ≥ J, (s j).Nonempty) (hx : ∀ j ≥ J, ∀ i ∈ s j, |x j i| ≤ ε ^ (j - J)) :
    Real.exp (∑' m : ℕ, Real.log (Real.cos (ε ^ m))) ≤
      ∏' m : ℕ, ‖((s (J + m)).card : ℂ)⁻¹ *
        ∑ i ∈ s (J + m), Complex.exp (-(x (J + m) i : ℂ) * Complex.I)‖ :=
  exp_tsum_log_cos_le_tprod_norm_nat_add hε
    (z := fun j ↦ ((s j).card : ℂ)⁻¹ * ∑ i ∈ s j, Complex.exp (-(x j i : ℂ) * Complex.I))
    (fun j hj ↦ cos_le_norm_finset_avg_exp_neg_I_of_abs_le (hs j hj)
      ⟨pow_nonneg hε.1.le _, (pow_le_one₀ hε.1.le hε.2.le).trans (by linarith [Real.two_le_pi])⟩
      (hx j hj))
    (fun j _ ↦ norm_finset_avg_exp_neg_I_le_one (s j) (x j))

/-- Sequential norm factorization into finite prefix and infinite modulus tail for finite
exponential averages. -/
theorem norm_eq_prod_range_mul_tprod_norm_finset_avg_exp_neg_I_of_tendsto_prod {ι : Type*}
    {s : ℕ → Finset ι} {x : ℕ → ι → ℝ} {p : ℂ} {J : ℕ}
    (ht : Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range N,
      (((s j).card : ℂ)⁻¹ * ∑ i ∈ s j, Complex.exp (-(x j i : ℂ) * Complex.I))) atTop (𝓝 p)) :
    ‖p‖ = (∏ j ∈ Finset.range J,
        ‖((s j).card : ℂ)⁻¹ * ∑ i ∈ s j, Complex.exp (-(x j i : ℂ) * Complex.I)‖) *
      ∏' m : ℕ, ‖((s (J + m)).card : ℂ)⁻¹ *
        ∑ i ∈ s (J + m), Complex.exp (-(x (J + m) i : ℂ) * Complex.I)‖ :=
  norm_eq_prod_range_mul_tprod_norm_nat_add_of_tendsto_prod ht
    fun j _ ↦ norm_finset_avg_exp_neg_I_le_one (s j) (x j)

end CosineProducts

end MeasureTheory
