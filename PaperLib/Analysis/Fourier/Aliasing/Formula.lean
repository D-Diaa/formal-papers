module

public import PaperLib.Analysis.Fourier.Aliasing.Basic
public import PaperLib.Analysis.Fourier.Aliasing.MultiDeriv
public import PaperLib.Analysis.Fourier.Aliasing.Summability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Algebra.Module.ZLattice.Dual
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Scaling
import TauCeti.Analysis.Fourier.Decay
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Multivariate $C^\varrho_c$ and Distributional $W^{\varrho,1}$ Aliasing Formulas

This module establishes the general multivariate continuous–discrete Fourier aliasing formula
`semiDiscreteFourier b u h ξ = ∑' j, continuousFourierPhys u (ξ + latticePoint b (2π / h) j)`
across the regularity hierarchy above the Schwartz class:

1. **Dual-lattice inverse power summability**
   (`MeasureTheory.summable_inv_one_add_norm_pow_latticePoint`):
   for `Fintype.card ι < ϱ` and `0 < h`, `j ↦ ((1 + ‖ξ + latticePoint b (2π / h) j‖) ^ ϱ)⁻¹`
   is summable via `ZLattice.summable_one_add_norm_pow_inv` and Peetre's inequality.
2. **$C^\varrho_c$ aliasing formula**
   (`semiDiscreteFourier_eq_tsum_continuousFourierPhys_of_contDiff_hasCompactSupport`):
   for `ContDiff ℝ ϱ u`, `HasCompactSupport u`, `Fintype.card ι < ϱ`, and `0 < h`, proved via
   `ContDiffBump` mollification and dominated convergence on the Schwartz aliasing formula.
3. **Full distributional $W^{\varrho,1}$ aliasing formula**
   (`semiDiscreteFourier_eq_tsum_continuousFourierPhys_of_distributional` and
   `MeasureTheory.euclidean_semiDiscreteFourier_eq_tsum_continuousFourierPhys`):
   for continuous `u : E → ℂ` with `Integrable u`, `Fintype.card ι < ϱ`, and integrable
   distributional multi-index derivatives up to order `ϱ`, proved via `ContDiffBump` mollification,
   smooth cutoff, and dominated convergence.

## Main declarations

* `MeasureTheory.summable_inv_one_add_norm_pow_latticePoint`: summability of shifted dual-lattice
  inverse polynomial weights `(1 + ‖ξ + latticePoint b (2π / h) j‖)^{-ϱ}` for `card ι < ϱ`.
* `MeasureTheory.semiDiscreteFourier_eq_tsum_continuousFourierPhys_of_contDiff_hasCompactSupport`:
  `C^ϱ_c` multivariate aliasing formula.
* `MeasureTheory.summable_continuousFourierPhys_latticePoint_of_distributional`: dual-lattice
  summability of `continuousFourierPhys u` under distributional `W^{ϱ,1}` regularity.
* `MeasureTheory.semiDiscreteFourier_eq_tsum_continuousFourierPhys_of_distributional`: full
  distributional `W^{ϱ,1}` aliasing formula.
* `MeasureTheory.euclidean_semiDiscreteFourier_eq_tsum_continuousFourierPhys`: specialization to
  `EuclideanSpace ℝ (Fin d)` and `EuclideanSpace.basisFun (Fin d) ℝ`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module Set
open scoped ContDiff Convolution FourierTransform InnerProductSpace Pointwise SchwartzMap Topology

namespace MeasureTheory

section DecaySummability

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Summability of `((1 + ‖ξ + latticePoint b (2π / h) j‖) ^ ϱ)⁻¹` when `Fintype.card ι < ϱ`
and `0 < h`. -/
theorem summable_inv_one_add_norm_pow_latticePoint (b : OrthonormalBasis ι ℝ E) {ϱ : ℕ}
    (hϱ : Fintype.card ι < ϱ) {h : ℝ} (hh : 0 < h) (ξ : E) :
    Summable fun j : ι → ℤ ↦
      ((1 + ‖ξ + latticePoint b (2 * Real.pi / h) j‖) ^ ϱ)⁻¹ := by
  have h2pi : 0 < 2 * Real.pi / h := by positivity
  let : NeZero (2 * Real.pi / h) := ⟨h2pi.ne'⟩
  let L₀ : Submodule ℤ E := Submodule.span ℤ (Set.range b)
  let L : Submodule ℤ E := (2 * Real.pi / h) • L₀
  have hrank : Module.finrank ℤ L < ϱ := by
    have hcard : Module.finrank ℝ E = Fintype.card ι := by
      rw [Module.finrank_eq_card_basis b.toBasis]
    rwa [ZLattice.rank ℝ L, hcard]
  have hlat := ZLattice.summable_one_add_norm_pow_inv L hrank
  let e : (ι → ℤ) ≃ L :=
    ((ZLattice.basisSmul (ZLattice.basisSpanOrthonormalBasis b) h2pi.ne').equivFun.symm :
      (ι → ℤ) ≃ₗ[ℤ] L).toEquiv
  have he (j : ι → ℤ) : (e j : E) = latticePoint b (2 * Real.pi / h) j := by
    rw [latticePoint_eq_smul_sum]
    simp only [e, LinearEquiv.coe_toEquiv, Basis.equivFun_symm_apply, Finset.smul_sum]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, ZLattice.coe_basisSmul_apply,
      ZLattice.coe_basisSpanOrthonormalBasis_apply, ← Int.cast_smul_eq_zsmul ℝ, smul_comm]
  have hbase : Summable fun j : ι → ℤ ↦
      ((1 + ‖latticePoint b (2 * Real.pi / h) j‖) ^ ϱ)⁻¹ := by
    refine (hlat.comp_injective e.injective).congr fun j ↦ ?_
    simp only [Function.comp_apply, he j]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
    (hbase.mul_left ((1 + ‖ξ‖) ^ ϱ))
  have hpeetre : 1 + ‖latticePoint b (2 * Real.pi / h) j‖ ≤
      (1 + ‖ξ‖) * (1 + ‖ξ + latticePoint b (2 * Real.pi / h) j‖) := by
    have htri : ‖latticePoint b (2 * Real.pi / h) j‖ ≤
        ‖ξ‖ + ‖ξ + latticePoint b (2 * Real.pi / h) j‖ := by
      have hsub := norm_sub_le (ξ + latticePoint b (2 * Real.pi / h) j) ξ
      simp only [add_sub_cancel_left] at hsub
      linarith
    nlinarith [norm_nonneg ξ, norm_nonneg (ξ + latticePoint b (2 * Real.pi / h) j)]
  have hpow : (1 + ‖latticePoint b (2 * Real.pi / h) j‖) ^ ϱ ≤
      (1 + ‖ξ‖) ^ ϱ * (1 + ‖ξ + latticePoint b (2 * Real.pi / h) j‖) ^ ϱ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hpeetre ϱ
  have hinv := (inv_le_inv₀ (by positivity) (by positivity)).mpr hpow
  rw [mul_inv] at hinv
  have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ (1 + ‖ξ‖) ^ ϱ)
  rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul

omit [FiniteDimensional ℝ E] in
private lemma norm_le_inv_one_add_norm_pow_of_bounds (b : OrthonormalBasis ι ℝ E)
    {ϱ : ℕ} (_hϱ : 0 < ϱ) {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    {F : E → ℂ} (h0 : ∀ η, ‖F η‖ ≤ C₀)
    (h1 : ∀ i : ι, ∀ η, |⟪b i, η⟫_ℝ| ^ ϱ * ‖F η‖ ≤ C₁) (η : E) :
    ‖F η‖ ≤ 2 ^ ϱ * (C₀ + (Real.sqrt (Fintype.card ι) ^ ϱ * (Fintype.card ι * C₁))) *
      ((1 + ‖η‖) ^ ϱ)⁻¹ := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · have hη0 : η = 0 := by
      apply b.repr.injective
      ext i
      exact IsEmpty.elim hE i
    rw [hη0, norm_zero, add_zero, one_pow, inv_one, mul_one]
    refine (h0 0).trans ?_
    have hpow : (1 : ℝ) ≤ 2 ^ ϱ := one_le_pow₀ (by norm_num)
    nlinarith [mul_nonneg (by positivity : 0 ≤ Real.sqrt (Fintype.card ι) ^ ϱ)
      (mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) hC₁)]
  · have hcoord_max : ∃ i₀ : ι, ‖η‖ ≤ Real.sqrt (Fintype.card ι) * |⟪b i₀, η⟫_ℝ| := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_max_image (fun i : ι ↦ |⟪b i, η⟫_ℝ|)
        Finset.univ_nonempty
      refine ⟨i₀, ?_⟩
      have hsq : ‖η‖ ^ 2 ≤ (Fintype.card ι : ℝ) * |⟪b i₀, η⟫_ℝ| ^ 2 := by
        have hsum : ‖η‖ ^ 2 = ∑ i : ι, |⟪b i, η⟫_ℝ| ^ 2 := by
          simpa [sq_abs, real_inner_comm] using b.sum_sq_inner_right η |>.symm
        calc ‖η‖ ^ 2 = ∑ i : ι, |⟪b i, η⟫_ℝ| ^ 2 := hsum
          _ ≤ ∑ _i : ι, |⟪b i₀, η⟫_ℝ| ^ 2 := Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (abs_nonneg _) (hi₀ i (Finset.mem_univ i)) 2
          _ = (Fintype.card ι : ℝ) * |⟪b i₀, η⟫_ℝ| ^ 2 := by simp
      have hsqrt : ‖η‖ ≤ Real.sqrt ((Fintype.card ι : ℝ) * |⟪b i₀, η⟫_ℝ| ^ 2) := by
        simpa [Real.sqrt_sq (norm_nonneg η)] using Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (abs_nonneg _)] at hsqrt
    obtain ⟨i₀, hi₀⟩ := hcoord_max
    have hpow_max : ‖η‖ ^ ϱ * ‖F η‖ ≤
        Real.sqrt (Fintype.card ι) ^ ϱ * (Fintype.card ι * C₁) := by
      have hle1 : ‖η‖ ^ ϱ ≤ Real.sqrt (Fintype.card ι) ^ ϱ * |⟪b i₀, η⟫_ℝ| ^ ϱ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg η) hi₀ ϱ
      have hle2 : |⟪b i₀, η⟫_ℝ| ^ ϱ * ‖F η‖ ≤ Fintype.card ι * C₁ := by
        refine (h1 i₀ η).trans ?_
        have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
        nlinarith
      calc ‖η‖ ^ ϱ * ‖F η‖
          ≤ (Real.sqrt (Fintype.card ι) ^ ϱ * |⟪b i₀, η⟫_ℝ| ^ ϱ) * ‖F η‖ :=
            mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
        _ = Real.sqrt (Fintype.card ι) ^ ϱ * (|⟪b i₀, η⟫_ℝ| ^ ϱ * ‖F η‖) := by ring
        _ ≤ Real.sqrt (Fintype.card ι) ^ ϱ * (Fintype.card ι * C₁) :=
            mul_le_mul_of_nonneg_left hle2 (by positivity)
    have h1η : (1 + ‖η‖) ^ ϱ ≤ 2 ^ ϱ * (1 + ‖η‖ ^ ϱ) := by
      have hle : 1 + ‖η‖ ≤ 2 * max 1 ‖η‖ := by
        nlinarith [le_max_left (1 : ℝ) ‖η‖, le_max_right (1 : ℝ) ‖η‖]
      calc (1 + ‖η‖) ^ ϱ ≤ (2 * max 1 ‖η‖) ^ ϱ := pow_le_pow_left₀ (by positivity) hle ϱ
        _ = 2 ^ ϱ * (max 1 ‖η‖) ^ ϱ := mul_pow _ _ _
        _ ≤ 2 ^ ϱ * (1 + ‖η‖ ^ ϱ) := by
            gcongr
            rcases le_total 1 ‖η‖ with hle1 | hle1
            · rw [max_eq_right hle1]; linarith
            · rw [max_eq_left hle1, one_pow]; linarith [pow_nonneg (norm_nonneg η) ϱ]
    rw [le_mul_inv_iff₀ (by positivity)]
    calc ‖F η‖ * (1 + ‖η‖) ^ ϱ
        ≤ ‖F η‖ * (2 ^ ϱ * (1 + ‖η‖ ^ ϱ)) := by gcongr
      _ = 2 ^ ϱ * (‖F η‖ + ‖η‖ ^ ϱ * ‖F η‖) := by ring
      _ ≤ 2 ^ ϱ * (C₀ + Real.sqrt (Fintype.card ι) ^ ϱ * (Fintype.card ι * C₁)) := by
          gcongr
          exact h0 η

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma norm_le_inv_one_add_norm_pow_of_norm_iteratedFDeriv {ϱ : ℕ} (_hϱ : 0 < ϱ)
    {C₀ C₁ : ℝ} (_hC₀ : 0 ≤ C₀) (_hC₁ : 0 ≤ C₁) {F : E → ℂ}
    (h0 : ∀ η, ‖F η‖ ≤ C₀) (h1 : ∀ η, ‖η‖ ^ ϱ * ‖F η‖ ≤ C₁) (η : E) :
    ‖F η‖ ≤ 2 ^ ϱ * (C₀ + C₁) * ((1 + ‖η‖) ^ ϱ)⁻¹ := by
  have h1η : (1 + ‖η‖) ^ ϱ ≤ 2 ^ ϱ * (1 + ‖η‖ ^ ϱ) := by
    have hle : 1 + ‖η‖ ≤ 2 * max 1 ‖η‖ := by
      nlinarith [le_max_left (1 : ℝ) ‖η‖, le_max_right (1 : ℝ) ‖η‖]
    calc (1 + ‖η‖) ^ ϱ ≤ (2 * max 1 ‖η‖) ^ ϱ := pow_le_pow_left₀ (by positivity) hle ϱ
      _ = 2 ^ ϱ * (max 1 ‖η‖) ^ ϱ := mul_pow _ _ _
      _ ≤ 2 ^ ϱ * (1 + ‖η‖ ^ ϱ) := by
          gcongr
          rcases le_total 1 ‖η‖ with hle1 | hle1
          · rw [max_eq_right hle1]; linarith
          · rw [max_eq_left hle1, one_pow]; linarith [pow_nonneg (norm_nonneg η) ϱ]
  rw [le_mul_inv_iff₀ (by positivity)]
  calc ‖F η‖ * (1 + ‖η‖) ^ ϱ
      ≤ ‖F η‖ * (2 ^ ϱ * (1 + ‖η‖ ^ ϱ)) := by gcongr
    _ = 2 ^ ϱ * (‖F η‖ + ‖η‖ ^ ϱ * ‖F η‖) := by ring
    _ ≤ 2 ^ ϱ * (C₀ + C₁) := by
        gcongr
        · exact h0 η
        · exact h1 η

end DecaySummability

section ContDiffCompactAliasing

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Continuous $C^\varrho_c$ aliasing formula**: for `ContDiff ℝ ϱ u` with `HasCompactSupport u`,
`Fintype.card ι < ϱ`, and `0 < h`, the aliasing identity holds for all `ξ : E`, proved via
`ContDiffBump` mollification and dominated convergence on the Schwartz aliasing formula. -/
theorem semiDiscreteFourier_eq_tsum_continuousFourierPhys_of_contDiff_hasCompactSupport
    (b : OrthonormalBasis ι ℝ E) {u : E → ℂ} {ϱ : ℕ} (hu : ContDiff ℝ ϱ u)
    (hsupp : HasCompactSupport u) (hϱ : Fintype.card ι < ϱ) {h : ℝ} (hh : 0 < h) (ξ : E) :
    semiDiscreteFourier b u h ξ =
      ∑' j : ι → ℤ, continuousFourierPhys u (ξ + latticePoint b (2 * Real.pi / h) j) := by
  classical
  let ρn : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos
  let v : ℕ → E → ℂ := fun n ↦ (ρn n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  let K : Set E := Metric.closedBall (0 : E) 1 + tsupport u
  have hK : IsCompact K := (isCompact_closedBall 0 1).add hsupp.isCompact
  have hv_cd (n : ℕ) : ContDiff ℝ ∞ (v n) :=
    (ρn n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρn n).contDiff_normed hu.continuous.locallyIntegrable
  have hv_tsupp (n : ℕ) : tsupport (v n) ⊆ K := by
    refine (ContDiffBump.tsupport_normed_convolution_subset (ρn n)).trans ?_
    refine Set.add_subset_add (fun z hz ↦ ?_) Subset.rfl
    rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
    refine hz.trans ?_
    rw [ContDiffBump.rOut_shrinking]
    exact div_le_self zero_le_one (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hv_cpt (n : ℕ) : HasCompactSupport (v n) :=
    HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport _).trans (hv_tsupp n))
  let S (n : ℕ) : 𝓢(E, ℂ) := (hv_cpt n).toSchwartzMap (hv_cd n)
  have hS_eq (n : ℕ) (x : E) : S n x = v n x := rfl
  have halias (n : ℕ) :
      semiDiscreteFourier b (S n) h ξ =
        ∑' j : ι → ℤ, continuousFourierPhys (S n) (ξ + latticePoint b (2 * Real.pi / h) j) :=
    schwartz_semiDiscreteFourier_eq_tsum_continuousFourierPhys b (S n) hh ξ
  -- LHS converges as a finite sum on `K ∩ h ℤ^ι`.
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  let M : ℤ := Int.ceil (max R 0 / h)
  let finIdx : Finset (ι → ℤ) := Fintype.piFinset fun _ : ι ↦ Finset.Icc (-M) M
  have hmem_finIdx {m : ι → ℤ} (hm : latticePoint b h m ∈ K) : m ∈ finIdx := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hnorm : ‖latticePoint b h m‖ ≤ max R 0 :=
      (mem_closedBall_zero_iff.mp (hR hm)).trans (le_max_left R 0)
    have hcoord : |b.repr (latticePoint b h m) i| ≤ max R 0 := by
      have h1 : |b.repr (latticePoint b h m) i| ≤ ‖b.repr (latticePoint b h m)‖ := by
        simpa using PiLp.norm_apply_le (b.repr (latticePoint b h m)) i
      exact (h1.trans_eq (b.repr.norm_map _)).trans hnorm
    rw [latticePoint_apply, abs_mul, abs_of_pos hh] at hcoord
    have hle_div : |(m i : ℝ)| ≤ max R 0 / h := (le_div_iff₀ hh).mpr (by linarith)
    have hceil : |(m i : ℝ)| ≤ M := hle_div.trans (Int.le_ceil _)
    rw [abs_le] at hceil
    exact ⟨by exact_mod_cast hceil.1, by exact_mod_cast hceil.2⟩
  have hsupp_K : tsupport u ⊆ K := by
    intro x hx
    exact ⟨0, by simp, x, hx, zero_add x⟩
  have hv_zero_of_notMem {n : ℕ} {m : ι → ℤ} (hm : m ∉ finIdx) :
      v n (latticePoint b h m) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hm (hmem_finIdx (hv_tsupp n hmem))
  have hu_zero_of_notMem {m : ι → ℤ} (hm : m ∉ finIdx) : u (latticePoint b h m) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hm (hmem_finIdx (hsupp_K hmem))
  have hv_unif : TendstoUniformly v u atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution
      (ContDiffBump.tendsto_rOut_shrinking one_pos)
      (hsupp.uniformContinuous_of_continuous hu.continuous)
  have hLHS : Tendsto (fun n : ℕ ↦ semiDiscreteFourier b (S n) h ξ) atTop
      (𝓝 (semiDiscreteFourier b u h ξ)) := by
    have hsum_v (n : ℕ) : semiDiscreteFourier b (S n) h ξ =
        ((h ^ Fintype.card ι : ℝ) : ℂ) * ∑ m ∈ finIdx, v n (latticePoint b h m) *
          Complex.exp (-((⟪latticePoint b h m, ξ⟫_ℝ : ℂ) * Complex.I)) := by
      rw [semiDiscreteFourier_def]
      congr 1
      refine tsum_eq_sum fun m hm ↦ ?_
      simp [hS_eq, hv_zero_of_notMem hm]
    have hsum_u : semiDiscreteFourier b u h ξ =
        ((h ^ Fintype.card ι : ℝ) : ℂ) * ∑ m ∈ finIdx, u (latticePoint b h m) *
          Complex.exp (-((⟪latticePoint b h m, ξ⟫_ℝ : ℂ) * Complex.I)) := by
      rw [semiDiscreteFourier_def]
      congr 1
      refine tsum_eq_sum fun m hm ↦ ?_
      simp [hu_zero_of_notMem hm]
    simp_rw [hsum_v]
    rw [hsum_u]
    refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun m _ ↦ ?_)
    exact ((hv_unif.tendsto_at (latticePoint b h m)).mul_const _)
  -- RHS converges via uniform C^ϱ derivative bounds on compact K.
  have hderiv_unif : ∀ k ≤ ϱ,
      TendstoUniformly (fun n ↦ iteratedFDeriv ℝ k (v n)) (iteratedFDeriv ℝ k u) atTop := by
    intro k hk
    exact hsupp.tendstoUniformly_iteratedFDeriv_normed_convolution
      (hu.of_le (by exact_mod_cast hk : (k : ℕ∞ω) ≤ ϱ))
      (ContDiffBump.tendsto_rOut_shrinking one_pos) le_rfl
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (Metric.tendstoUniformly_iff.mp (hderiv_unif 0 (Nat.zero_le ϱ)) 1 zero_lt_one)
  obtain ⟨Nϱ, hNϱ⟩ := eventually_atTop.mp
    (Metric.tendstoUniformly_iff.mp (hderiv_unif ϱ le_rfl) 1 zero_lt_one)
  obtain ⟨A₀, hA₀⟩ := hK.exists_bound_of_continuousOn
    ((hu.of_le (by simp : (0 : ℕ∞ω) ≤ ϱ)).continuous_iteratedFDeriv le_rfl).continuousOn
  obtain ⟨Aϱ, hAϱ⟩ := hK.exists_bound_of_continuousOn
    (hu.continuous_iteratedFDeriv le_rfl).continuousOn
  let C₀ : ℝ := (|A₀| + 1) * volume.real K
  let C₁ : ℝ := (|Aϱ| + 1) * volume.real K
  have hC₀ : 0 ≤ C₀ := by positivity
  have hC₁ : 0 ≤ C₁ := by positivity
  have hS_int_bound : ∀ n ≥ max N₀ Nϱ, ∀ η : E,
      ‖continuousFourierPhys (S n) η‖ ≤ C₀ ∧ ‖η‖ ^ ϱ * ‖continuousFourierPhys (S n) η‖ ≤ C₁ := by
    intro n hn η
    have hv_int (k : ℕ) : Integrable (iteratedFDeriv ℝ k (S n)) volume :=
      ((hv_cd n).continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport
        ((hv_cpt n).iteratedFDeriv k)
    have hS_fn : (S n : E → ℂ) = v n := rfl
    have h0_pt (x : E) : ‖iteratedFDeriv ℝ 0 (S n) x‖ ≤
        K.indicator (fun _ ↦ |A₀| + 1) x := by
      rw [hS_fn]
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]
        have h1 : dist (iteratedFDeriv ℝ 0 u x) (iteratedFDeriv ℝ 0 (v n) x) < 1 :=
          hN₀ n ((le_max_left N₀ Nϱ).trans hn) x
        have h2 : ‖iteratedFDeriv ℝ 0 (v n) x‖ ≤ ‖iteratedFDeriv ℝ 0 u x‖ + 1 := by
          rw [dist_comm, dist_eq_norm] at h1
          have htri := norm_add_le (iteratedFDeriv ℝ 0 u x)
            (iteratedFDeriv ℝ 0 (v n) x - iteratedFDeriv ℝ 0 u x)
          rw [add_sub_cancel] at htri
          linarith
        have h3 : ‖iteratedFDeriv ℝ 0 u x‖ ≤ |A₀| := (hA₀ x hx).trans (le_abs_self A₀)
        exact h2.trans (by linarith)
      · have hnot : x ∉ tsupport (v n) := fun hmem ↦ hx (hv_tsupp n hmem)
        have hz : iteratedFDeriv ℝ 0 (v n) x = 0 := by
          rw [((notMem_tsupport_iff_eventuallyEq.mp hnot).iteratedFDeriv ℝ 0).eq_of_nhds]
          simp
        rw [Set.indicator_of_notMem hx, hz, norm_zero]
    have hϱ_pt (x : E) : ‖iteratedFDeriv ℝ ϱ (S n) x‖ ≤
        K.indicator (fun _ ↦ |Aϱ| + 1) x := by
      rw [hS_fn]
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]
        have h1 : dist (iteratedFDeriv ℝ ϱ u x) (iteratedFDeriv ℝ ϱ (v n) x) < 1 :=
          hNϱ n ((le_max_right N₀ Nϱ).trans hn) x
        have h2 : ‖iteratedFDeriv ℝ ϱ (v n) x‖ ≤ ‖iteratedFDeriv ℝ ϱ u x‖ + 1 := by
          rw [dist_comm, dist_eq_norm] at h1
          have htri := norm_add_le (iteratedFDeriv ℝ ϱ u x)
            (iteratedFDeriv ℝ ϱ (v n) x - iteratedFDeriv ℝ ϱ u x)
          rw [add_sub_cancel] at htri
          linarith
        have h3 : ‖iteratedFDeriv ℝ ϱ u x‖ ≤ |Aϱ| := (hAϱ x hx).trans (le_abs_self Aϱ)
        exact h2.trans (by linarith)
      · have hnot : x ∉ tsupport (v n) := fun hmem ↦ hx (hv_tsupp n hmem)
        have hz : iteratedFDeriv ℝ ϱ (v n) x = 0 := by
          rw [((notMem_tsupport_iff_eventuallyEq.mp hnot).iteratedFDeriv ℝ ϱ).eq_of_nhds]
          simp
        rw [Set.indicator_of_notMem hx, hz, norm_zero]
    have hintK : Integrable (K.indicator fun _ : E ↦ |A₀| + 1) volume :=
      (integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator hK.measurableSet
    have hintKϱ : Integrable (K.indicator fun _ : E ↦ |Aϱ| + 1) volume :=
      (integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator hK.measurableSet
    refine ⟨?_, ?_⟩
    · have hb0 := norm_continuousFourierPhys_le_integral_norm (S n) η
      refine hb0.trans ?_
      have hnorm0 : ∀ x, ‖S n x‖ = ‖iteratedFDeriv ℝ 0 (S n) x‖ := fun x ↦ by
        rw [norm_iteratedFDeriv_zero]
      simp_rw [hnorm0]
      exact (integral_mono (hv_int 0).norm hintK h0_pt).trans_eq (by
        rw [integral_indicator hK.measurableSet, setIntegral_const, smul_eq_mul, mul_comm])
    · have hbϱ := pow_mul_norm_continuousFourierPhys_le (N := ϱ)
        ((hv_cd n).of_le (by simp)) (fun k _ ↦ hv_int k) η
      exact hbϱ.trans ((integral_mono (hv_int ϱ).norm hintKϱ hϱ_pt).trans_eq (by
        rw [integral_indicator hK.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]))
  have hRHS_pt (η : E) :
      Tendsto (fun n : ℕ ↦ continuousFourierPhys (S n) η) atTop
        (𝓝 (continuousFourierPhys u η)) := by
    have hL1 : Tendsto (fun n : ℕ ↦ ∫ x : E, ‖v n x - u x‖) atTop (𝓝 0) := by
      have hconv := TauCeti.tendsto_lintegral_enorm_normed_convolution_sub
        (ContDiffBump.tendsto_rOut_shrinking one_pos)
        (hu.continuous.integrable_of_hasCompactSupport (μ := volume) hsupp)
      have hreal : Tendsto (fun n : ℕ ↦
          (∫⁻ x : E, ‖v n x - u x‖ₑ).toReal) atTop (𝓝 0) := by
        change Tendsto (ENNReal.toReal ∘ fun n : ℕ ↦ ∫⁻ x : E, ‖v n x - u x‖ₑ) atTop (𝓝 0)
        simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
      refine hreal.congr fun n ↦ ?_
      have hint : Integrable (fun x ↦ v n x - u x) volume :=
        ((hv_cd n).continuous.integrable_of_hasCompactSupport (hv_cpt n)).sub
          (hu.continuous.integrable_of_hasCompactSupport hsupp)
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
        hint.norm.aestronglyMeasurable]
      simp [ofReal_norm]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    have hint_vn : Integrable (v n) volume :=
      (hv_cd n).continuous.integrable_of_hasCompactSupport (hv_cpt n)
    have hint_u : Integrable u volume := hu.continuous.integrable_of_hasCompactSupport hsupp
    change ‖continuousFourierPhys (v n) η - continuousFourierPhys u η‖ ≤ _
    rw [← continuousFourierPhys_sub hint_vn hint_u η]
    exact norm_continuousFourierPhys_le_integral_norm (v n - u) η
  have hRHS : Tendsto (fun n : ℕ ↦
      ∑' j : ι → ℤ, continuousFourierPhys (S n) (ξ + latticePoint b (2 * Real.pi / h) j))
      atTop
      (𝓝 (∑' j : ι → ℤ, continuousFourierPhys u (ξ + latticePoint b (2 * Real.pi / h) j))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_inv_one_add_norm_pow_latticePoint b hϱ hh ξ).mul_left
        (2 ^ ϱ * (C₀ + C₁)))
      (fun j ↦ hRHS_pt _) ?_
    filter_upwards [eventually_ge_atTop (max N₀ Nϱ)] with n hn j
    exact norm_le_inv_one_add_norm_pow_of_norm_iteratedFDeriv (Nat.zero_lt_of_lt hϱ)
      hC₀ hC₁ (fun η ↦ (hS_int_bound n hn η).1) (fun η ↦ (hS_int_bound n hn η).2) _
  exact tendsto_nhds_unique (hLHS.congr fun n ↦ halias n) hRHS

end ContDiffCompactAliasing

section DistributionalAliasing

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Dual-lattice summability under distributional $W^{\varrho,1}$ regularity**:
if `u : E → ℂ` is integrable, `Fintype.card ι < ϱ`, and `u` admits integrable distributional
derivatives up to order `ϱ`, then `j ↦ ‖continuousFourierPhys u (ξ + latticePoint b (2π/h) j)‖`
is summable. -/
theorem summable_continuousFourierPhys_latticePoint_of_distributional
    (b : OrthonormalBasis ι ℝ E) {u : E → ℂ} {g : (ι → ℕ) → E → ℂ} {ϱ : ℕ}
    (hu : Integrable u volume)
    (hg : ∀ k : ι → ℕ, 1 ≤ (∑ i : ι, k i) → (∑ i : ι, k i) ≤ ϱ →
      HasDistributionalMultiDeriv b u k (g k) ∧ Integrable (g k) volume)
    (hϱ : Fintype.card ι < ϱ) {h : ℝ} (hh : 0 < h) (ξ : E) :
    Summable fun j : ι → ℤ ↦
      ‖continuousFourierPhys u (ξ + latticePoint b (2 * Real.pi / h) j)‖ := by
  classical
  rcases isEmpty_or_nonempty ι with hE | hNE
  · exact (hasSum_single (0 : ι → ℤ) fun j hj ↦ absurd (Subsingleton.elim j 0) hj).summable
  have hϱpos : 0 < ϱ := Nat.zero_lt_of_lt hϱ
  let C₀ : ℝ := ∫ x : E, ‖u x‖
  let C₁ : ℝ := ∑ i : ι, ∫ x : E, ‖g (Pi.single i ϱ) x‖
  have hC₀ : 0 ≤ C₀ := integral_nonneg fun _ ↦ norm_nonneg _
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have h0 (η : E) : ‖continuousFourierPhys u η‖ ≤ C₀ :=
    norm_continuousFourierPhys_le_integral_norm u η
  have h1 (i : ι) (η : E) : |⟪b i, η⟫_ℝ| ^ ϱ * ‖continuousFourierPhys u η‖ ≤ C₁ := by
    have hsum_s : ∑ j : ι, Pi.single i ϱ j = ϱ := by simp [Finset.sum_pi_single']
    have hdg := hg (Pi.single i ϱ) (by rwa [hsum_s]) (by rw [hsum_s])
    have hdec := abs_inner_pow_mul_norm_continuousFourierPhys_le_of_distributional
      hdg.1 hu hdg.2 η
    exact hdec.trans (Finset.single_le_sum (f := fun j : ι ↦ ∫ x : E, ‖g (Pi.single j ϱ) x‖)
      (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (Finset.mem_univ i))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦
    norm_le_inv_one_add_norm_pow_of_bounds b hϱpos hC₀ hC₁ h0 h1 _) ?_
  exact (summable_inv_one_add_norm_pow_latticePoint b hϱ hh ξ).mul_left _

private lemma contDiff_integrable_aliasing (b : OrthonormalBasis ι ℝ E) {v : E → ℂ} {ϱ : ℕ}
    (hv : ContDiff ℝ ∞ v) (hv_int : ∀ k ≤ ϱ, Integrable (iteratedFDeriv ℝ k v) volume)
    (hϱ : Fintype.card ι < ϱ) {h : ℝ} (hh : 0 < h) (ξ : E) :
    semiDiscreteFourier b v h ξ =
      ∑' j : ι → ℤ, continuousFourierPhys v (ξ + latticePoint b (2 * Real.pi / h) j) := by
  let χ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let vR : ℝ → E → ℂ := fun R x ↦ (χ (R⁻¹ • x) : ℂ) * v x
  have hvR_cd (R : ℝ) : ContDiff ℝ ∞ (vR R) :=
    (Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp (contDiff_const_smul R⁻¹))).mul hv
  have hvR_cpt (R : ℝ) (hR : 1 ≤ R) : HasCompactSupport (vR R) :=
    ((χ.hasCompactSupport.comp_smul
      (inv_ne_zero (zero_lt_one.trans_le hR).ne')).comp_left Complex.ofReal_zero).mul_right
  let S (R : ℝ) (hR : 1 ≤ R) : 𝓢(E, ℂ) := (hvR_cpt R hR).toSchwartzMap (hvR_cd R)
  have halias (R : ℝ) (hR : 1 ≤ R) :
      semiDiscreteFourier b (S R hR) h ξ =
        ∑' j : ι → ℤ,
          continuousFourierPhys (S R hR) (ξ + latticePoint b (2 * Real.pi / h) j) :=
    schwartz_semiDiscreteFourier_eq_tsum_continuousFourierPhys b (S R hR) hh ξ
  have hv0 : Integrable v volume :=
    (hv_int 0 (Nat.zero_le _)).norm.mono' hv.continuous.aestronglyMeasurable (.of_forall fun x ↦
      le_of_eq (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := v) (x := x)).symm)
  have hv_card_int : ∀ n ≤ Fintype.card ι, Integrable (iteratedFDeriv ℝ n v) volume :=
    fun n hn ↦ hv_int n (hn.trans hϱ.le)
  have hsum_v : Summable fun m : ι → ℤ ↦ ‖v (latticePoint b h m)‖ :=
    summable_latticePoint_of_contDiff_integrable_iteratedFDeriv b hh (hv.of_le (by simp))
      hv_card_int
  have hLHS : Tendsto (fun R : ℝ ↦ semiDiscreteFourier b (vR R) h ξ) atTop
      (𝓝 (semiDiscreteFourier b v h ξ)) := by
    rw [semiDiscreteFourier_def]
    simp_rw [semiDiscreteFourier_def]
    refine tendsto_const_nhds.mul ?_
    refine tendsto_tsum_of_dominated_convergence hsum_v (fun m ↦ ?_) ?_
    · have h1 : ∀ᶠ R : ℝ in atTop, χ (R⁻¹ • latticePoint b h m) = 1 := by
        filter_upwards [eventually_gt_atTop ‖latticePoint b h m‖] with R hR
        apply χ.one_of_mem_closedBall
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv]
        rcases eq_or_ne ‖latticePoint b h m‖ 0 with hx0 | hx0
        · simp [χ, hx0]
        · have hR0 : 0 < R := (norm_nonneg _).trans_lt hR
          rw [Real.norm_of_nonneg hR0.le, inv_mul_le_iff₀ hR0, show χ.rIn = 1 from rfl, mul_one]
          exact hR.le
      refine Tendsto.congr' (h1.mono fun R hR ↦ by simp [vR, hR]) tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with R _ m
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg χ.nonneg,
        show ‖Complex.exp (-((⟪latticePoint b h m, ξ⟫_ℝ : ℂ) * Complex.I))‖ = 1 by
          simp [Complex.norm_exp], mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
  obtain ⟨B, _, hB⟩ := χ.hasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff
    (χ.contDiff (n := ϱ))
  have hB' : ∀ j ≤ ϱ, ∀ y : E, ‖iteratedFDeriv ℝ j χ y‖ ≤ B := hB
  let C₀ : ℝ := ∫ x : E, ‖v x‖
  let C₁ : ℝ := ∑ j ∈ Finset.range (ϱ + 1), (ϱ.choose j : ℝ) * B *
    ∫ x : E, ‖iteratedFDeriv ℝ (ϱ - j) v x‖
  have hC₀ : 0 ≤ C₀ := integral_nonneg fun _ ↦ norm_nonneg _
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun j _ ↦ by
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB' 0 (Nat.zero_le _) 0)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hvR_bound (R : ℝ) (hR : 1 ≤ R) (η : E) :
      ‖continuousFourierPhys (vR R) η‖ ≤ C₀ ∧
        ‖η‖ ^ ϱ * ‖continuousFourierPhys (vR R) η‖ ≤ C₁ := by
    have hcd := (hvR_cd R).of_le (by simp : (ϱ : ℕ∞ω) ≤ ∞)
    have hint_vR (k : ℕ) (hk : k ≤ ϱ) : Integrable (iteratedFDeriv ℝ k (vR R)) volume :=
      ((hvR_cd R).continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport
        ((hvR_cpt R hR).iteratedFDeriv k)
    refine ⟨?_, ?_⟩
    · refine (norm_continuousFourierPhys_le_integral_norm (vR R) η).trans ?_
      refine integral_mono ((hint_vR 0 (Nat.zero_le _)).norm.congr (.of_forall fun x ↦ by
        simp [norm_iteratedFDeriv_zero])) hv0.norm fun x ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    · refine (pow_mul_norm_continuousFourierPhys_le hcd hint_vR η).trans ?_
      have hpt (x : E) : ‖iteratedFDeriv ℝ ϱ (vR R) x‖ ≤
          ∑ j ∈ Finset.range (ϱ + 1), (ϱ.choose j : ℝ) * B *
            ‖iteratedFDeriv ℝ (ϱ - j) v x‖ := by
        have hsmul : vR R = fun y ↦ χ (R⁻¹ • y) • v y := by
          ext y; simp [vR, Complex.real_smul]
        rw [hsmul]
        refine (norm_iteratedFDeriv_smul_le (χ.contDiff.comp (contDiff_const_smul R⁻¹)) hv x
          (mod_cast le_top)).trans ?_
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj' : j ≤ ϱ := Finset.mem_range_succ_iff.mp hj
        have hχ_bd : ‖iteratedFDeriv ℝ j (fun y ↦ χ (R⁻¹ • y)) x‖ ≤ B := by
          simpa using TauCeti.norm_iteratedFDeriv_comp_inv_smul_sub_const_le_add_norm
            (hB' j hj') hR 0 x
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hχ_bd (Nat.cast_nonneg _))
          (norm_nonneg _)
      have hsum_int : Integrable (fun x : E ↦ ∑ j ∈ Finset.range (ϱ + 1),
          (ϱ.choose j : ℝ) * B * ‖iteratedFDeriv ℝ (ϱ - j) v x‖) volume :=
        integrable_finsetSum _ fun j hj ↦
          ((hv_int (ϱ - j) (Nat.sub_le _ _)).norm).const_mul _
      refine (integral_mono (hint_vR ϱ le_rfl).norm hsum_int hpt).trans_eq ?_
      rw [integral_finsetSum _ fun j hj ↦
        ((hv_int (ϱ - j) (Nat.sub_le _ _)).norm).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hRHS_pt (η : E) :
      Tendsto (fun R : ℝ ↦ continuousFourierPhys (vR R) η) atTop
        (𝓝 (continuousFourierPhys v η)) := by
    have hL1 : Tendsto (fun R : ℝ ↦ ∫ x : E, ‖vR R x - v x‖) atTop (𝓝 0) := by
      rw [← integral_zero (G := ℝ) (α := E) (μ := volume)]
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖v x‖)
        (.of_forall fun R ↦ ((hvR_cd R).continuous.sub hv.continuous).norm.aestronglyMeasurable)
        (eventually_ge_atTop 1 |>.mono fun R _ ↦ .of_forall fun x ↦ ?_) hv0.norm ?_
      · rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hsub : vR R x - v x = ((χ (R⁻¹ • x) - 1 : ℝ) : ℂ) * v x := by
          simp [vR]; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have : |χ (R⁻¹ • x) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [χ.nonneg (x := R⁻¹ • x)],
          by linarith [χ.le_one (x := R⁻¹ • x)]⟩
        exact mul_le_of_le_one_left (norm_nonneg _) this
      · refine .of_forall fun x ↦ ?_
        have h1 : ∀ᶠ R : ℝ in atTop, χ (R⁻¹ • x) = 1 := by
          filter_upwards [eventually_gt_atTop ‖x‖] with R hR
          apply χ.one_of_mem_closedBall
          rw [mem_closedBall_zero_iff, norm_smul, norm_inv]
          rcases eq_or_ne ‖x‖ 0 with hx0 | hx0
          · simp [χ, hx0]
          · have hR0 : 0 < R := (norm_nonneg x).trans_lt hR
            rw [Real.norm_of_nonneg hR0.le, inv_mul_le_iff₀ hR0, show χ.rIn = 1 from rfl, mul_one]
            exact hR.le
        exact tendsto_const_nhds.congr' (h1.mono fun R hR ↦ by simp [vR, hR])
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1
      (fun _ ↦ norm_nonneg _) (fun R ↦ ?_)
    have hvR_int : Integrable (vR R) volume := by
      refine hv0.norm.mono' (hvR_cd R).continuous.aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    rw [← continuousFourierPhys_sub hvR_int hv0 η]
    exact norm_continuousFourierPhys_le_integral_norm (vR R - v) η
  have hRHS : Tendsto (fun R : ℝ ↦
      ∑' j : ι → ℤ, continuousFourierPhys (vR R) (ξ + latticePoint b (2 * Real.pi / h) j))
      atTop
      (𝓝 (∑' j : ι → ℤ, continuousFourierPhys v (ξ + latticePoint b (2 * Real.pi / h) j))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_inv_one_add_norm_pow_latticePoint b hϱ hh ξ).mul_left (2 ^ ϱ * (C₀ + C₁)))
      (fun j ↦ hRHS_pt _) ?_
    filter_upwards [eventually_ge_atTop 1] with R hR j
    exact norm_le_inv_one_add_norm_pow_of_norm_iteratedFDeriv (Nat.zero_lt_of_lt hϱ) hC₀ hC₁
      (fun η ↦ (hvR_bound R hR η).1) (fun η ↦ (hvR_bound R hR η).2) _
  have heq : ∀ᶠ R : ℝ in atTop, semiDiscreteFourier b (vR R) h ξ =
      ∑' j : ι → ℤ, continuousFourierPhys (vR R) (ξ + latticePoint b (2 * Real.pi / h) j) := by
    filter_upwards [eventually_ge_atTop 1] with R hR
    exact halias R hR
  exact tendsto_nhds_unique (hLHS.congr' heq) hRHS

/-- **Full distributional $W^{\varrho,1}$ aliasing formula**: for continuous `u : E → ℂ` with
`Integrable u`, `Fintype.card ι < ϱ`, and integrable distributional multi-index derivatives up
to order `ϱ` (`HasDistributionalMultiDeriv b u k (g k)`), for every `0 < h` and `ξ : E`:
`semiDiscreteFourier b u h ξ = ∑' j, continuousFourierPhys u (ξ + latticePoint b (2π / h) j)`. -/
theorem semiDiscreteFourier_eq_tsum_continuousFourierPhys_of_distributional
    (b : OrthonormalBasis ι ℝ E) {u : E → ℂ} {g : (ι → ℕ) → E → ℂ} {ϱ : ℕ}
    (huc : Continuous u) (hu : Integrable u volume)
    (hg : ∀ k : ι → ℕ, 1 ≤ (∑ i : ι, k i) → (∑ i : ι, k i) ≤ ϱ →
      HasDistributionalMultiDeriv b u k (g k) ∧ Integrable (g k) volume)
    (hϱ : Fintype.card ι < ϱ) {h : ℝ} (hh : 0 < h) (ξ : E) :
    semiDiscreteFourier b u h ξ =
      ∑' j : ι → ℤ, continuousFourierPhys u (ξ + latticePoint b (2 * Real.pi / h) j) := by
  classical
  let ρn : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking (half_pos hh)
  let v : ℕ → E → ℂ := fun n ↦ (ρn n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  have hv_cd (n : ℕ) : ContDiff ℝ ∞ (v n) :=
    (ρn n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρn n).contDiff_normed hu.locallyIntegrable
  have hv_int (n : ℕ) (k : ℕ) : Integrable (iteratedFDeriv ℝ k (v n)) volume := by
    have hflip : v n = u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρn n).normed volume :=
      (MeasureTheory.convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ)
        (μ := volume)).symm
    rw [hflip, (ρn n).hasCompactSupport_normed.iteratedFDeriv_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ).flip hu.locallyIntegrable (ρn n).contDiff_normed
      (n := k) le_top]
    refine hu.integrable_convolution _ ?_
    exact ((ρn n).contDiff_normed.continuous_iteratedFDeriv le_rfl).integrable_of_hasCompactSupport
      ((ρn n).hasCompactSupport_normed.iteratedFDeriv k)
  have halias (n : ℕ) : semiDiscreteFourier b (v n) h ξ =
      ∑' j : ι → ℤ, continuousFourierPhys (v n) (ξ + latticePoint b (2 * Real.pi / h) j) :=
    contDiff_integrable_aliasing b (hv_cd n) (fun k _ ↦ hv_int n k) hϱ hh ξ
  have hg_cell : ∀ k : ι → ℕ, 1 ≤ (∑ i : ι, k i) → (∀ i : ι, k i ≤ 1) →
      HasDistributionalMultiDeriv b u k (g k) ∧ Integrable (g k) volume := by
    intro k hk1 hk2
    refine hg k hk1 ?_
    calc ∑ i : ι, k i ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ ↦ hk2 i
      _ = Fintype.card ι := by simp
      _ ≤ ϱ := hϱ.le
  have hLHS : Tendsto (fun n : ℕ ↦ semiDiscreteFourier b (v n) h ξ) atTop
      (𝓝 (semiDiscreteFourier b u h ξ)) := by
    rw [semiDiscreteFourier_def]
    simp_rw [semiDiscreteFourier_def]
    refine tendsto_const_nhds.mul ?_
    refine tendsto_tsum_of_dominated_convergence
      (summable_latticeMajorant b hh hu fun k hk1 hk2 ↦ (hg_cell k hk1 hk2).2)
      (fun m ↦ ?_) ?_
    · refine Tendsto.mul_const _ ?_
      exact ContDiffBump.convolution_tendsto_right_of_continuous
        (ContDiffBump.tendsto_rOut_shrinking (half_pos hh)) huc (latticePoint b h m)
    · refine .of_forall fun n m ↦ ?_
      rw [norm_mul, show ‖Complex.exp (-((⟪latticePoint b h m, ξ⟫_ℝ : ℂ) * Complex.I))‖ = 1 by
        simp [Complex.norm_exp], mul_one]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by simp
      exact norm_normed_convolution_latticePoint_le b hh hu hg_cell (by
        rw [ContDiffBump.rOut_shrinking]
        exact div_le_self (half_pos hh).le hn1) m
  have hϱpos : 0 < ϱ := Nat.zero_lt_of_lt hϱ
  let C₀ : ℝ := ∫ x : E, ‖u x‖
  let C₁ : ℝ := ∑ i : ι, ∫ x : E, ‖g (Pi.single i ϱ) x‖
  have hC₀ : 0 ≤ C₀ := integral_nonneg fun _ ↦ norm_nonneg _
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hv_n_int (n : ℕ) : Integrable (v n) volume :=
    (hv_int n 0).norm.mono' (hv_cd n).continuous.aestronglyMeasurable (.of_forall fun x ↦
      le_of_eq (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := v n) (x := x)).symm)
  have hv_decay (n : ℕ) : ∀ η : E, ‖continuousFourierPhys (v n) η‖ ≤
      2 ^ ϱ * (C₀ + (Real.sqrt (Fintype.card ι) ^ ϱ * (Fintype.card ι * C₁))) *
        ((1 + ‖η‖) ^ ϱ)⁻¹ := by
    intro η
    have h0 (ζ : E) : ‖continuousFourierPhys (v n) ζ‖ ≤ C₀ := by
      refine (norm_continuousFourierPhys_le_integral_norm (v n) ζ).trans ?_
      have h1 : (eLpNorm (v n) 1 volume).toReal ≤ (eLpNorm u 1 volume).toReal := by
        gcongr
        · exact (memLp_one_iff_integrable.mpr hu).eLpNorm_ne_top
        · exact TauCeti.eLpNorm_normed_convolution_le ENNReal.one_ne_top (ρn n)
            (memLp_one_iff_integrable.mpr hu)
      rw [eLpNorm_one_eq_lintegral_eNorm (hv_n_int n).aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable] at h1
      simp_rw [← ofReal_norm] at h1
      rwa [← integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
          (hv_n_int n).norm.aestronglyMeasurable,
        ← integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
          hu.norm.aestronglyMeasurable] at h1
    have h1 (i : ι) (ζ : E) : |⟪b i, ζ⟫_ℝ| ^ ϱ * ‖continuousFourierPhys (v n) ζ‖ ≤ C₁ := by
      have hsum_s : ∑ j : ι, Pi.single (M := fun _ ↦ ℕ) i ϱ j = ϱ := by
        simp [Finset.sum_pi_single']
      have hdg := hg (Pi.single i ϱ) (by rwa [hsum_s]) (by rw [hsum_s])
      have hv_cd' : ContDiff ℝ (∑ j : ι, Pi.single (M := fun _ ↦ ℕ) i ϱ j : ℕ) (v n) :=
        (hv_cd n).of_le (by simp)
      have hv_deriv := hasDistributionalMultiDeriv_of_contDiff b hv_cd'
      have hv_int_k : Integrable (basisMultiDeriv b (Pi.single i ϱ) (v n)) volume := by
        refine (hv_int n ϱ).norm.mono'
          (continuous_basisMultiDeriv b _ hv_cd').aestronglyMeasurable
          (.of_forall fun x ↦ ?_)
        have hbd := norm_basisMultiDeriv_le b (Pi.single i ϱ) (v n) x
        rwa [hsum_s] at hbd
      have hdec := abs_inner_pow_mul_norm_continuousFourierPhys_le_of_distributional
        hv_deriv (hv_n_int n) hv_int_k ζ
      have hconv_id : basisMultiDeriv b (Pi.single i ϱ) (v n) =
          (ρn n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g (Pi.single i ϱ) :=
        funext fun x ↦ hdg.1.basisMultiDeriv_convolution (ρn n).contDiff_normed
          (ρn n).hasCompactSupport_normed x
      have hle_g : ∫ x : E, ‖basisMultiDeriv b (Pi.single i ϱ) (v n) x‖ ≤
          ∫ x : E, ‖g (Pi.single i ϱ) x‖ := by
        rw [hconv_id]
        have h1' : (eLpNorm ((ρn n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            g (Pi.single i ϱ)) 1 volume).toReal ≤
            (eLpNorm (g (Pi.single i ϱ)) 1 volume).toReal := by
          gcongr
          · exact (memLp_one_iff_integrable.mpr hdg.2).eLpNorm_ne_top
          · exact TauCeti.eLpNorm_normed_convolution_le ENNReal.one_ne_top (ρn n)
              (memLp_one_iff_integrable.mpr hdg.2)
        have hgi : Integrable ((ρn n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            g (Pi.single i ϱ)) volume :=
          (ρn n).integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hdg.2
        rw [eLpNorm_one_eq_lintegral_eNorm hgi.aestronglyMeasurable,
          eLpNorm_one_eq_lintegral_eNorm hdg.2.aestronglyMeasurable] at h1'
        simp_rw [← ofReal_norm] at h1'
        rwa [← integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
            hgi.norm.aestronglyMeasurable,
          ← integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
            hdg.2.norm.aestronglyMeasurable] at h1'
      exact hdec.trans (hle_g.trans (Finset.single_le_sum
        (f := fun j : ι ↦ ∫ x : E, ‖g (Pi.single j ϱ) x‖)
        (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (Finset.mem_univ i)))
    exact norm_le_inv_one_add_norm_pow_of_bounds b hϱpos hC₀ hC₁ h0 h1 η
  have hRHS_pt (η : E) :
      Tendsto (fun n : ℕ ↦ continuousFourierPhys (v n) η) atTop
        (𝓝 (continuousFourierPhys u η)) := by
    have hconv := TauCeti.tendsto_lintegral_enorm_normed_convolution_sub
      (ContDiffBump.tendsto_rOut_shrinking (half_pos hh)) hu
    have hL1 : Tendsto (fun n : ℕ ↦ ∫ x : E, ‖v n x - u x‖) atTop (𝓝 0) := by
      have hreal : Tendsto (fun n : ℕ ↦ (∫⁻ x : E, ‖v n x - u x‖ₑ).toReal) atTop (𝓝 0) := by
        change Tendsto (ENNReal.toReal ∘ fun n : ℕ ↦ ∫⁻ x : E, ‖v n x - u x‖ₑ) atTop (𝓝 0)
        simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
      refine hreal.congr fun n ↦ ?_
      have hint : Integrable (fun x ↦ v n x - u x) volume := (hv_n_int n).sub hu
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
        hint.norm.aestronglyMeasurable]
      simp [ofReal_norm]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    rw [← continuousFourierPhys_sub (hv_n_int n) hu η]
    exact norm_continuousFourierPhys_le_integral_norm (v n - u) η
  have hRHS : Tendsto (fun n : ℕ ↦
      ∑' j : ι → ℤ, continuousFourierPhys (v n) (ξ + latticePoint b (2 * Real.pi / h) j))
      atTop
      (𝓝 (∑' j : ι → ℤ, continuousFourierPhys u (ξ + latticePoint b (2 * Real.pi / h) j))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_inv_one_add_norm_pow_latticePoint b hϱ hh ξ).mul_left
        (2 ^ ϱ * (C₀ + (Real.sqrt (Fintype.card ι) ^ ϱ * (Fintype.card ι * C₁)))))
      (fun j ↦ hRHS_pt _) (.of_forall fun n j ↦ hv_decay n _)
  exact tendsto_nhds_unique (hLHS.congr fun n ↦ halias n) hRHS

/-- **Euclidean distributional $W^{\varrho,1}$ aliasing formula**: specialization of
`MeasureTheory.semiDiscreteFourier_eq_tsum_continuousFourierPhys_of_distributional` to
`EuclideanSpace ℝ (Fin d)` with the standard orthonormal basis `EuclideanSpace.basisFun`. -/
theorem euclidean_semiDiscreteFourier_eq_tsum_continuousFourierPhys {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℂ} {g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {ϱ : ℕ} (huc : Continuous u) (hu : Integrable u volume)
    (hg : ∀ k : Fin d → ℕ, 1 ≤ (∑ i : Fin d, k i) → (∑ i : Fin d, k i) ≤ ϱ →
      HasDistributionalMultiDeriv (EuclideanSpace.basisFun (Fin d) ℝ) u k (g k) ∧
        Integrable (g k) volume)
    (hϱ : d < ϱ) {h : ℝ} (hh : 0 < h) (ξ : EuclideanSpace ℝ (Fin d)) :
    ((h ^ d : ℝ) : ℂ) *
        ∑' m : Fin d → ℤ, u (WithLp.toLp 2 (fun i ↦ h * (m i : ℝ))) *
          Complex.exp (-(((∑ i : Fin d, (h * (m i : ℝ)) * ξ i : ℝ) : ℂ) * Complex.I)) =
      ∑' j : Fin d → ℤ, continuousFourierPhys u
        (ξ + WithLp.toLp 2 (fun i ↦ (2 * Real.pi / h) * (j i : ℝ))) := by
  have hmain := semiDiscreteFourier_eq_tsum_continuousFourierPhys_of_distributional
    (EuclideanSpace.basisFun (Fin d) ℝ) huc hu hg (by simpa using hϱ) hh ξ
  rw [semiDiscreteFourier_basisFun_apply] at hmain
  refine hmain.trans (tsum_congr fun j ↦ ?_)
  rw [latticePoint_basisFun_eq]

end DistributionalAliasing

end MeasureTheory
