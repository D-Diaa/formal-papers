module

public import PaperLib.Analysis.HarmonicAnalysis.BandLimitedWavelet

import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# The Shannon Mother Wavelet and Dyadic Wavelet Orthonormal Basis

This module constructs the Shannon mother frequency band
$A_0 = (-2\pi, -\pi] \cup (\pi, 2\pi] \subseteq \mathbb{R}$, the unit-norm real-valued Shannon
mother wavelet $\psi \in L^2(\mathbb{R}; \mathbb{C})$ via the inverse angular Bochner–Plancherel
transform, and the associated dyadic wavelet family $(\psi_{j, k})_{(j, k) \in \mathbb{Z}^2}$. We
prove that $(\psi_{j, k})_{(j, k) \in \mathbb{Z}^2}$ forms a genuine Hilbert orthonormal basis (and
hence a Parseval frame, $1$-Bessel family, minimal family, and $(1, 1)$-Riesz basis) of
$L^2(\mathbb{R}; \mathbb{C})$, establish almost-everywhere real-valuedness of $\psi$, and specialize
the weighted Sobolev–Bessel inequality on $H^{p, 2}(\mathbb{R}; \mathbb{C})$ to the Shannon basis.
All results are proved under standard Lean axioms.

## Main declarations

* `MeasureTheory.shannonMotherBand`, `MeasureTheory.mem_shannonMotherBand`,
  `MeasureTheory.measurableSet_shannonMotherBand`, `MeasureTheory.volume_shannonMotherBand`:
  half-open Shannon frequency band $A_0 = (-2\pi, -\pi] \cup (\pi, 2\pi]$ of Lebesgue measure
  $2\pi$.
* `MeasureTheory.Lp.shannonMotherWavelet`,
  `MeasureTheory.Lp.coeFn_bochnerPlancherelEquiv_shannonMotherWavelet`,
  `MeasureTheory.Lp.norm_shannonMotherWavelet`,
  `MeasureTheory.Lp.bochnerPlancherelEquiv_shannonMotherWavelet_eq_zero_ae`,
  `MeasureTheory.Lp.shannonMotherWavelet_im_ae_eq_zero`: unit-norm real-valued Shannon mother
  wavelet $\psi = \mathcal{F}_{\mathrm{B}}^{-1}((2\pi)^{-1/2} \mathbf{1}_{A_0})$.
* `MeasureTheory.Lp.shannonWaveletFamily`,
  `MeasureTheory.Lp.bochnerPlancherelEquiv_shannonWaveletFamily_eq_zero_ae`,
  `MeasureTheory.Lp.orthonormal_shannonWaveletFamily`, `MeasureTheory.Lp.shannonWaveletBasis`,
  `MeasureTheory.Lp.isParsevalFrame_shannonWaveletFamily`,
  `MeasureTheory.Lp.isRieszBasis_shannonWaveletFamily`: Shannon dyadic wavelet orthonormal basis of
  $L^2(\mathbb{R}; \mathbb{C})$ and frame/Riesz-basis consequences.
* `MeasureTheory.Lp.summable_one_add_zpow_max_rpow_mul_inner_shannonWaveletFamily_sq`,
  `MeasureTheory.Lp.tsum_one_add_zpow_max_rpow_mul_inner_shannonWaveletFamily_sq_le`: weighted
  Sobolev–Bessel bound on $H^{p, 2}(\mathbb{R}; \mathbb{C})$ for the Shannon wavelet family.
-/

public section
noncomputable section

open MeasureTheory Filter Set ContinuousLinearMap Function
open scoped ENNReal NNReal FourierTransform ComplexInnerProductSpace InnerProductSpace
open scoped SchwartzMap BesselPotentialSpace Topology

namespace MeasureTheory

/-! ### The Shannon mother frequency band and dyadic frequency partition -/

/-- The half-open fundamental Shannon mother frequency band
`A₀ = (-2π, -π] ∪ (π, 2π] ⊆ ℝ` of Lebesgue measure `2π`. -/
def shannonMotherBand : Set ℝ :=
  Set.Ioc (-2 * Real.pi) (-Real.pi) ∪ Set.Ioc Real.pi (2 * Real.pi)

/-- Definitional unfolding of `shannonMotherBand`. -/
theorem shannonMotherBand_def :
    shannonMotherBand = Set.Ioc (-2 * Real.pi) (-Real.pi) ∪ Set.Ioc Real.pi (2 * Real.pi) := by
  rfl

/-- Membership characterization for `shannonMotherBand`. -/
@[simp, grind =]
theorem mem_shannonMotherBand {ω : ℝ} :
    ω ∈ shannonMotherBand ↔
      (-2 * Real.pi < ω ∧ ω ≤ -Real.pi) ∨ (Real.pi < ω ∧ ω ≤ 2 * Real.pi) := by
  rfl

/-- `shannonMotherBand` is Borel measurable. -/
theorem measurableSet_shannonMotherBand : MeasurableSet shannonMotherBand :=
  measurableSet_Ioc.union measurableSet_Ioc

/-- The Lebesgue measure of `shannonMotherBand` equals `2π`. -/
@[simp, grind =]
theorem volume_shannonMotherBand :
    volume shannonMotherBand = ENNReal.ofReal (2 * Real.pi) := by
  have hdisj : Disjoint (Ioc (-2 * Real.pi) (-Real.pi)) (Ioc Real.pi (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by linarith [h₁.2, h₂.1, Real.pi_pos]
  rw [shannonMotherBand_def, measure_union hdisj measurableSet_Ioc, Real.volume_Ioc,
    Real.volume_Ioc, show -Real.pi - -2 * Real.pi = Real.pi by ring,
    show 2 * Real.pi - Real.pi = Real.pi by ring,
    ← ENNReal.ofReal_add Real.pi_nonneg Real.pi_nonneg, ← two_mul]

private lemma shannonMotherBand_subset_dyadicAnnulus_zero :
    shannonMotherBand ⊆ dyadicAnnulus Real.pi (2 * Real.pi) 0 := by
  intro ω hω
  rw [mem_dyadicAnnulus, zpow_zero, one_mul, one_mul]
  rcases mem_shannonMotherBand.mp hω with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [abs_of_neg (by linarith [Real.pi_pos])]
    exact ⟨by linarith, by linarith⟩
  · rw [abs_of_pos (by linarith [Real.pi_pos])]
    exact ⟨by linarith, h₂⟩

private lemma disjoint_shannonDyadicBand_of_lt {j₁ j₂ : ℤ} (hj : j₁ < j₂) :
    Disjoint {ω : ℝ | (2 : ℝ) ^ (-j₁) * ω ∈ shannonMotherBand}
      {ω : ℝ | (2 : ℝ) ^ (-j₂) * ω ∈ shannonMotherBand} := by
  refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ ?_
  have hpow : (2 : ℝ) ^ (j₁ + 1) ≤ (2 : ℝ) ^ j₂ :=
    zpow_le_zpow_right₀ one_le_two (by omega)
  have hj₁_pos : (0 : ℝ) < (2 : ℝ) ^ j₁ := by positivity
  have hj₂_pos : (0 : ℝ) < (2 : ℝ) ^ j₂ := by positivity
  have hstep : (2 : ℝ) ^ (j₁ + 1) = 2 * (2 : ℝ) ^ j₁ := by
    rw [zpow_add_one₀ two_ne_zero]
    ring
  have hcancel : ∀ j : ℤ, (2 : ℝ) ^ j * ((2 : ℝ) ^ (-j) * ω) = ω := fun j ↦ by
    rw [← mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, one_mul]
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases mem_shannonMotherBand.mp h₁ with ⟨h₁a, h₁b⟩ | ⟨h₁a, h₁b⟩
  · have hω_gt : -((2 : ℝ) ^ (j₁ + 1) * Real.pi) < ω := by
      have h := mul_lt_mul_of_pos_left h₁a hj₁_pos
      rw [hcancel j₁] at h
      nlinarith [hstep]
    have hω_neg : ω < 0 := by
      have h := mul_le_mul_of_nonneg_left h₁b hj₁_pos.le
      rw [hcancel j₁] at h
      nlinarith
    rcases mem_shannonMotherBand.mp h₂ with ⟨_, h₂b⟩ | ⟨h₂a, _⟩
    · have h := mul_le_mul_of_nonneg_left h₂b hj₂_pos.le
      rw [hcancel j₂] at h
      nlinarith
    · have h := mul_lt_mul_of_pos_left h₂a hj₂_pos
      rw [hcancel j₂] at h
      nlinarith
  · have hω_pos : 0 < ω := by
      have h := mul_lt_mul_of_pos_left h₁a hj₁_pos
      rw [hcancel j₁] at h
      nlinarith
    have hω_le : ω ≤ (2 : ℝ) ^ (j₁ + 1) * Real.pi := by
      have h := mul_le_mul_of_nonneg_left h₁b hj₁_pos.le
      rw [hcancel j₁] at h
      nlinarith [hstep]
    rcases mem_shannonMotherBand.mp h₂ with ⟨_, h₂b⟩ | ⟨h₂a, _⟩
    · have h := mul_le_mul_of_nonneg_left h₂b hj₂_pos.le
      rw [hcancel j₂] at h
      nlinarith
    · have h := mul_lt_mul_of_pos_left h₂a hj₂_pos
      rw [hcancel j₂] at h
      nlinarith

private lemma pairwise_disjoint_shannonDyadicBand :
    Pairwise (Disjoint on fun j : ℤ ↦ {ω : ℝ | (2 : ℝ) ^ (-j) * ω ∈ shannonMotherBand}) := by
  intro j₁ j₂ hne
  rcases lt_or_gt_of_ne hne with hj | hj
  · exact disjoint_shannonDyadicBand_of_lt hj
  · exact (disjoint_shannonDyadicBand_of_lt hj).symm

private lemma exists_mem_shannonDyadicBand_of_ne_zero {ω : ℝ} (hω : ω ≠ 0) :
    ∃ j : ℤ, (2 : ℝ) ^ (-j) * ω ∈ shannonMotherBand := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases lt_or_gt_of_ne hω with hneg | hpos
  · let t : ℝ := Real.log ((-ω) / Real.pi) / Real.log 2
    let j : ℤ := ⌊t⌋
    refine ⟨j, mem_shannonMotherBand.mpr (Or.inl ?_)⟩
    have hneg_pos : 0 < (-ω) / Real.pi := div_pos (neg_pos.mpr hneg) hpi
    have hj_pos : (0 : ℝ) < (2 : ℝ) ^ (-j) := by positivity
    have h₁ : (j : ℝ) * Real.log 2 ≤ Real.log ((-ω) / Real.pi) :=
      (le_div_iff₀ hlog2).mp (Int.floor_le t)
    have h₂ : Real.log ((-ω) / Real.pi) < ((j : ℝ) + 1) * Real.log 2 :=
      (div_lt_iff₀ hlog2).mp (Int.lt_floor_add_one t)
    have hexp₁ : (2 : ℝ) ^ j ≤ (-ω) / Real.pi := by
      have h := Real.exp_le_exp.mpr h₁
      rwa [Real.exp_log hneg_pos, mul_comm, ← Real.rpow_def_of_pos zero_lt_two,
        Real.rpow_intCast] at h
    have hexp₂ : (-ω) / Real.pi < 2 * (2 : ℝ) ^ j := by
      have h := Real.exp_lt_exp.mpr h₂
      rwa [Real.exp_log hneg_pos, add_mul, one_mul, Real.exp_add, Real.exp_log zero_lt_two,
        mul_comm (j : ℝ), ← Real.rpow_def_of_pos zero_lt_two, Real.rpow_intCast, mul_comm] at h
    have hmul₁ : (2 : ℝ) ^ j * Real.pi ≤ -ω := (le_div_iff₀ hpi).mp hexp₁
    have hmul₂ : -ω < 2 * ((2 : ℝ) ^ j * Real.pi) := by
      have h := (div_lt_iff₀ hpi).mp hexp₂
      linarith
    have hcancel : (2 : ℝ) ^ (-j) * ((2 : ℝ) ^ j * Real.pi) = Real.pi := by
      rw [← mul_assoc, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, one_mul]
    constructor
    · have h := mul_lt_mul_of_pos_left hmul₂ hj_pos
      linarith [hcancel]
    · have h := mul_le_mul_of_nonneg_left hmul₁ hj_pos.le
      linarith [hcancel]
  · let t : ℝ := Real.log (ω / Real.pi) / Real.log 2
    let j : ℤ := ⌈t⌉ - 1
    refine ⟨j, mem_shannonMotherBand.mpr (Or.inr ?_)⟩
    have hdiv_pos : 0 < ω / Real.pi := div_pos hpos hpi
    have hj_pos : (0 : ℝ) < (2 : ℝ) ^ (-j) := by positivity
    have h₁ : (j : ℝ) * Real.log 2 < Real.log (ω / Real.pi) := by
      refine (lt_div_iff₀ hlog2).mp ?_
      have hlt : ((⌈t⌉ : ℝ) - 1) < t := by linarith [Int.ceil_lt_add_one t]
      simpa [j, Int.cast_sub, Int.cast_one] using hlt
    have h₂ : Real.log (ω / Real.pi) ≤ ((j : ℝ) + 1) * Real.log 2 := by
      refine (div_le_iff₀ hlog2).mp ?_
      simpa [j, Int.cast_sub, Int.cast_one] using Int.le_ceil t
    have hexp₁ : (2 : ℝ) ^ j < ω / Real.pi := by
      have h := Real.exp_lt_exp.mpr h₁
      rwa [Real.exp_log hdiv_pos, mul_comm, ← Real.rpow_def_of_pos zero_lt_two,
        Real.rpow_intCast] at h
    have hexp₂ : ω / Real.pi ≤ 2 * (2 : ℝ) ^ j := by
      have h := Real.exp_le_exp.mpr h₂
      rwa [Real.exp_log hdiv_pos, add_mul, one_mul, Real.exp_add, Real.exp_log zero_lt_two,
        mul_comm (j : ℝ), ← Real.rpow_def_of_pos zero_lt_two, Real.rpow_intCast, mul_comm] at h
    have hmul₁ : (2 : ℝ) ^ j * Real.pi < ω := (lt_div_iff₀ hpi).mp hexp₁
    have hmul₂ : ω ≤ 2 * ((2 : ℝ) ^ j * Real.pi) := by
      have h := (div_le_iff₀ hpi).mp hexp₂
      linarith
    have hcancel : (2 : ℝ) ^ (-j) * ((2 : ℝ) ^ j * Real.pi) = Real.pi := by
      rw [← mul_assoc, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, one_mul]
    constructor
    · have h := mul_lt_mul_of_pos_left hmul₁ hj_pos
      linarith [hcancel]
    · have h := mul_le_mul_of_nonneg_left hmul₂ hj_pos.le
      linarith [hcancel]

namespace Lp

/-! ### The Shannon mother wavelet and genuine orthonormal basis of `L²(ℝ; ℂ)` -/

/-- The **Shannon mother wavelet** `ψ ∈ L²(ℝ; ℂ)`, defined as the inverse angular
Bochner–Plancherel transform of `(2π) ^ (-1 / 2) • 1_{shannonMotherBand}`. -/
def shannonMotherWavelet : Lp (α := ℝ) ℂ 2 volume :=
  (bochnerPlancherelEquiv ℝ ℂ).symm
    (indicatorConstLp 2 measurableSet_shannonMotherBand
      (by rw [volume_shannonMotherBand]; exact ENNReal.ofReal_ne_top)
      (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ))

/-- Definitional unfolding of `shannonMotherWavelet`. -/
theorem shannonMotherWavelet_def :
    shannonMotherWavelet =
      (bochnerPlancherelEquiv ℝ ℂ).symm
        (indicatorConstLp 2 measurableSet_shannonMotherBand
          (by rw [volume_shannonMotherBand]; exact ENNReal.ofReal_ne_top)
          (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)) := by
  rfl

/-- Almost-everywhere angular Fourier formula for `shannonMotherWavelet`:
`(bochnerPlancherelEquiv ℝ ℂ shannonMotherWavelet) ω = (2π) ^ (-1 / 2) • 1_{shannonMotherBand} ω`.
-/
theorem coeFn_bochnerPlancherelEquiv_shannonMotherWavelet :
    (⇑(bochnerPlancherelEquiv ℝ ℂ shannonMotherWavelet) : ℝ → ℂ) =ᵐ[volume]
      shannonMotherBand.indicator (fun _ ↦ (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)) := by
  rw [shannonMotherWavelet_def, LinearIsometryEquiv.apply_symm_apply]
  exact indicatorConstLp_coeFn

/-- `shannonMotherWavelet` has unit `L²(ℝ; ℂ)` norm. -/
@[simp, grind =]
theorem norm_shannonMotherWavelet : ‖shannonMotherWavelet‖ = 1 := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [shannonMotherWavelet_def, LinearIsometryEquiv.norm_map,
    norm_indicatorConstLp (by norm_num) (by norm_num), Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Measure.real_def, volume_shannonMotherBand,
    ENNReal.toReal_ofReal h2pi.le, ENNReal.toReal_ofNat, ← Real.rpow_add h2pi,
    show -(1 : ℝ) / 2 + 1 / 2 = 0 by norm_num, Real.rpow_zero]

/-- Angular Fourier band localization of `shannonMotherWavelet` inside
`dyadicAnnulus π (2π) 0`. -/
theorem bochnerPlancherelEquiv_shannonMotherWavelet_eq_zero_ae :
    ∀ᵐ ω ∂volume,
      ω ∉ dyadicAnnulus Real.pi (2 * Real.pi) 0 →
        (bochnerPlancherelEquiv ℝ ℂ shannonMotherWavelet) ω = 0 := by
  filter_upwards [coeFn_bochnerPlancherelEquiv_shannonMotherWavelet] with ω hω hnot
  rw [hω]
  exact indicator_of_notMem (fun hm ↦ hnot (shannonMotherBand_subset_dyadicAnnulus_zero hm)) _

/-- The **Shannon wavelet family** `(ψ_{j, k})_{(j, k) ∈ ℤ × ℤ}` in `L²(ℝ; ℂ)`. -/
def shannonWaveletFamily (jk : ℤ × ℤ) : Lp (α := ℝ) ℂ 2 volume :=
  dyadicWaveletAtom shannonMotherWavelet jk.1 jk.2

/-- Definitional unfolding of `shannonWaveletFamily`. -/
theorem shannonWaveletFamily_def :
    shannonWaveletFamily = fun jk : ℤ × ℤ ↦ dyadicWaveletAtom shannonMotherWavelet jk.1 jk.2 := by
  rfl

/-- Pointwise evaluation formula for `shannonWaveletFamily`. -/
@[simp, grind =]
theorem shannonWaveletFamily_apply (jk : ℤ × ℤ) :
    shannonWaveletFamily jk = dyadicWaveletAtom shannonMotherWavelet jk.1 jk.2 := by
  rfl

/-- Every atom of `shannonWaveletFamily` has unit `L²(ℝ; ℂ)` norm. -/
@[grind =]
theorem norm_shannonWaveletFamily (jk : ℤ × ℤ) : ‖shannonWaveletFamily jk‖ = 1 := by
  simp

/-- Angular Fourier band localization of `shannonWaveletFamily`: for all `(j, k) ∈ ℤ × ℤ`,
`bochnerPlancherelEquiv ℝ ℂ (shannonWaveletFamily (j, k))` vanishes a.e. outside
`dyadicAnnulus π (2π) j`. -/
theorem bochnerPlancherelEquiv_shannonWaveletFamily_eq_zero_ae (jk : ℤ × ℤ) :
    ∀ᵐ ω ∂volume,
      ω ∉ dyadicAnnulus Real.pi (2 * Real.pi) jk.1 →
        (bochnerPlancherelEquiv ℝ ℂ (shannonWaveletFamily jk)) ω = 0 := by
  rw [shannonWaveletFamily_apply]
  exact bochnerPlancherelEquiv_dyadicWaveletAtom_eq_zero_ae
    bochnerPlancherelEquiv_shannonMotherWavelet_eq_zero_ae jk.1 jk.2

private lemma integral_shannonMotherBand_exp_mul {g : ℝ → ℂ}
    (hg : IntegrableOn g shannonMotherBand volume) (k : ℤ) :
    (∫ ω in shannonMotherBand, Complex.exp ((k : ℂ) * ω * Complex.I) * g ω) =
      ∫ ω in (0 : ℝ)..(2 * Real.pi),
        Complex.exp ((k : ℂ) * ω * Complex.I) *
          ((Ioc 0 Real.pi).indicator (fun t ↦ g (t - 2 * Real.pi)) ω +
            (Ioc Real.pi (2 * Real.pi)).indicator g ω) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdisj_band : Disjoint (Ioc (-2 * Real.pi) (-Real.pi)) (Ioc Real.pi (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by linarith [h₁.2, h₂.1]
  have hdisj_wrap : Disjoint (Ioc (0 : ℝ) Real.pi) (Ioc Real.pi (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by linarith [h₁.2, h₂.1]
  have hexp_int : ∀ {f : ℝ → ℂ} {s : Set ℝ}, IntegrableOn f s volume →
      IntegrableOn (fun ω : ℝ ↦ Complex.exp ((k : ℂ) * ω * Complex.I) * f ω) s volume := by
    intro f s hs
    refine hs.norm.mono'
      (((by fun_prop : Continuous fun ω : ℝ ↦
        Complex.exp ((k : ℂ) * ω * Complex.I)).aestronglyMeasurable).mul hs.aestronglyMeasurable)
      (.of_forall fun ω ↦ ?_)
    have hexp_norm : ‖Complex.exp ((k : ℂ) * ω * Complex.I)‖ = 1 := by
      have h : ((k : ℂ) * ω * Complex.I : ℂ) = ↑((k : ℝ) * ω) * Complex.I := by
        push_cast
        ring
      rw [h, Complex.norm_exp_ofReal_mul_I]
    simp [hexp_norm]
  have hg_left : IntegrableOn g (Ioc (-2 * Real.pi) (-Real.pi)) volume :=
    hg.mono_set subset_union_left
  have hg_right : IntegrableOn g (Ioc Real.pi (2 * Real.pi)) volume :=
    hg.mono_set subset_union_right
  rw [shannonMotherBand_def, setIntegral_union hdisj_band measurableSet_Ioc
    (hexp_int hg_left) (hexp_int hg_right),
    ← intervalIntegral.integral_of_le (by linarith : -2 * Real.pi ≤ -Real.pi),
    ← intervalIntegral.integral_of_le (by linarith : Real.pi ≤ 2 * Real.pi)]
  have hshift :
      (∫ ω in (-2 * Real.pi)..(-Real.pi), Complex.exp ((k : ℂ) * ω * Complex.I) * g ω) =
        ∫ ω in (0 : ℝ)..Real.pi,
          Complex.exp ((k : ℂ) * ω * Complex.I) * g (ω - 2 * Real.pi) := by
    rw [show (-2 * Real.pi : ℝ) = 0 - 2 * Real.pi by ring,
      show (-Real.pi : ℝ) = Real.pi - 2 * Real.pi by ring,
      ← intervalIntegral.integral_comp_sub_right
        (fun ω : ℝ ↦ Complex.exp ((k : ℂ) * ω * Complex.I) * g ω) (2 * Real.pi)]
    refine intervalIntegral.integral_congr fun ω _ ↦ ?_
    congr 1
    have hper : ((k : ℂ) * ↑(ω - 2 * Real.pi) * Complex.I : ℂ) =
        (k : ℂ) * ω * Complex.I + ↑(-k : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hper, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-k), mul_one]
  rw [hshift, intervalIntegral.integral_of_le hpi.le,
    intervalIntegral.integral_of_le (by linarith : Real.pi ≤ 2 * Real.pi),
    intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * Real.pi)]
  have hunion : Ioc (0 : ℝ) (2 * Real.pi) = Ioc 0 Real.pi ∪ Ioc Real.pi (2 * Real.pi) :=
    (Ioc_union_Ioc_eq_Ioc hpi.le (by linarith)).symm
  have hind₁ :
      (∫ ω in Ioc (0 : ℝ) Real.pi,
          Complex.exp ((k : ℂ) * ω * Complex.I) * g (ω - 2 * Real.pi)) =
        ∫ ω in Ioc (0 : ℝ) Real.pi,
          Complex.exp ((k : ℂ) * ω * Complex.I) *
            ((Ioc 0 Real.pi).indicator (fun t ↦ g (t - 2 * Real.pi)) ω +
              (Ioc Real.pi (2 * Real.pi)).indicator g ω) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun ω hω ↦ ?_
    have hnot : ω ∉ Ioc Real.pi (2 * Real.pi) := Disjoint.notMem_of_mem_left hdisj_wrap hω
    simp [hω, hnot]
  have hind₂ :
      (∫ ω in Ioc Real.pi (2 * Real.pi), Complex.exp ((k : ℂ) * ω * Complex.I) * g ω) =
        ∫ ω in Ioc Real.pi (2 * Real.pi),
          Complex.exp ((k : ℂ) * ω * Complex.I) *
            ((Ioc 0 Real.pi).indicator (fun t ↦ g (t - 2 * Real.pi)) ω +
              (Ioc Real.pi (2 * Real.pi)).indicator g ω) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun ω hω ↦ ?_
    have hnot : ω ∉ Ioc (0 : ℝ) Real.pi := Disjoint.notMem_of_mem_right hdisj_wrap hω
    simp [hω, hnot]
  have hg_shift :
      IntegrableOn (fun t : ℝ ↦ g (t - 2 * Real.pi)) (Ioc (0 : ℝ) Real.pi) volume := by
    have hind : Integrable
        (fun t : ℝ ↦ (Ioc (-2 * Real.pi) (-Real.pi)).indicator g (t - 2 * Real.pi)) volume :=
      ((integrable_indicator_iff measurableSet_Ioc).mpr hg_left).comp_sub_right (2 * Real.pi)
    refine hind.integrableOn.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    have hmem : t - 2 * Real.pi ∈ Ioc (-2 * Real.pi) (-Real.pi) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact indicator_of_mem hmem g
  have hint_wrap₁ :
      IntegrableOn
        (fun ω : ℝ ↦
          Complex.exp ((k : ℂ) * ω * Complex.I) *
            ((Ioc 0 Real.pi).indicator (fun t ↦ g (t - 2 * Real.pi)) ω +
              (Ioc Real.pi (2 * Real.pi)).indicator g ω))
        (Ioc 0 Real.pi) volume := by
    refine (hexp_int hg_shift).congr_fun (fun ω hω ↦ ?_) measurableSet_Ioc
    have hnot : ω ∉ Ioc Real.pi (2 * Real.pi) := Disjoint.notMem_of_mem_left hdisj_wrap hω
    simp [hω, hnot]
  have hint_wrap₂ :
      IntegrableOn
        (fun ω : ℝ ↦
          Complex.exp ((k : ℂ) * ω * Complex.I) *
            ((Ioc 0 Real.pi).indicator (fun t ↦ g (t - 2 * Real.pi)) ω +
              (Ioc Real.pi (2 * Real.pi)).indicator g ω))
        (Ioc Real.pi (2 * Real.pi)) volume := by
    refine (hexp_int hg_right).congr_fun (fun ω hω ↦ ?_) measurableSet_Ioc
    have hnot : ω ∉ Ioc (0 : ℝ) Real.pi := Disjoint.notMem_of_mem_right hdisj_wrap hω
    simp [hω, hnot]
  rw [hind₁, hind₂, hunion,
    setIntegral_union hdisj_wrap measurableSet_Ioc hint_wrap₁ hint_wrap₂]

private lemma intervalIntegral_zero_two_pi_exp_int (m : ℤ) :
    (∫ ω in (0 : ℝ)..(2 * Real.pi), Complex.exp ((m : ℂ) * ω * Complex.I)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have : Fact (0 < 2 * Real.pi) := ⟨h2pi⟩
  have horth : ⟪fourierBasis (T := 2 * Real.pi) (-m), fourierBasis (T := 2 * Real.pi) 0⟫_ℂ =
      if -m = 0 then 1 else 0 :=
    orthonormal_iff_ite.mp (fourierBasis (T := 2 * Real.pi)).orthonormal (-m) 0
  have hrepr : ⟪fourierBasis (T := 2 * Real.pi) (-m), fourierBasis (T := 2 * Real.pi) 0⟫_ℂ =
      fourierCoeff (fourierBasis (T := 2 * Real.pi) 0) (-m) := by
    rw [← HilbertBasis.repr_apply_apply, fourierBasis_repr]
  have hcoeff : fourierCoeff (fourierBasis (T := 2 * Real.pi) 0) (-m) =
      fourierCoeff (fun _ : AddCircle (2 * Real.pi) ↦ (1 : ℂ)) (-m) := by
    refine congrFun (fourierCoeff_congr_ae ?_) (-m)
    filter_upwards [coe_fourierBasis (T := 2 * Real.pi) ▸
      coeFn_fourierLp (T := 2 * Real.pi) 2 0] with t ht
    rw [ht, fourier_zero]
  have hint : fourierCoeff (fun _ : AddCircle (2 * Real.pi) ↦ (1 : ℂ)) (-m) =
      (1 / (2 * Real.pi)) •
        ∫ ω in (0 : ℝ)..(2 * Real.pi), Complex.exp ((m : ℂ) * ω * Complex.I) := by
    rw [fourierCoeff_eq_intervalIntegral _ (-m) 0, zero_add]
    congr 1
    refine intervalIntegral.integral_congr fun ω _ ↦ ?_
    rw [neg_neg, fourier_coe_apply, smul_eq_mul, mul_one]
    congr 1
    have h2pi_c : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast h2pi.ne'
    push_cast
    field_simp [h2pi_c]
  have heq : (1 / (2 * Real.pi)) •
      (∫ ω in (0 : ℝ)..(2 * Real.pi), Complex.exp ((m : ℂ) * ω * Complex.I)) =
      if -m = 0 then (1 : ℂ) else 0 := by
    rw [← hint, ← hcoeff, ← hrepr, horth]
  have hmul := congrArg (fun z : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) * z) heq
  simp only [Complex.real_smul, ← mul_assoc] at hmul
  have hcancel : (((2 * Real.pi : ℝ) : ℂ) * ↑(1 / (2 * Real.pi))) = 1 := by
    exact_mod_cast mul_one_div_cancel h2pi.ne'
  rw [hcancel, one_mul] at hmul
  rw [hmul]
  by_cases hm : m = 0 <;> simp [hm]

private lemma inner_bochnerPlancherel_shannonWaveletFamily_zero (k : ℤ)
    (g : Lp (α := ℝ) ℂ 2 volume) :
    ⟪bochnerPlancherelEquiv ℝ ℂ (shannonWaveletFamily (0, k)), g⟫_ℂ =
      (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        ∫ ω in shannonMotherBand, Complex.exp ((k : ℂ) * ω * Complex.I) * g ω := by
  rw [shannonWaveletFamily_apply, L2.inner_def,
    ← integral_const_mul (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ),
    ← integral_indicator measurableSet_shannonMotherBand]
  refine integral_congr_ae ?_
  filter_upwards [bochnerPlancherelEquiv_dyadicWaveletAtom shannonMotherWavelet 0 k,
    coeFn_bochnerPlancherelEquiv_shannonMotherWavelet] with ω h₁ h₂
  rw [h₁]
  simp only [Int.cast_zero, neg_zero, zero_div, Real.rpow_zero, one_smul, zpow_zero, one_mul,
    mul_one]
  rw [h₂]
  by_cases hω : ω ∈ shannonMotherBand
  · simp only [indicator_of_mem hω, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    have hconj : starRingEnd ℂ (Complex.exp (-(k : ℂ) * ω * Complex.I)) =
        Complex.exp ((k : ℂ) * ω * Complex.I) := by
      have hreal : (-(k : ℂ) * ω * Complex.I : ℂ) = ↑(-(k : ℝ) * ω) * Complex.I := by
        push_cast
        ring
      rw [hreal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1
      push_cast
      ring
    rw [hconj]
    ring
  · simp [indicator_of_notMem hω]

/-- **Orthonormality of the Shannon wavelet family**: `(shannonWaveletFamily jk)_{jk ∈ ℤ × ℤ}`
is an orthonormal family in `L²(ℝ; ℂ)`. -/
theorem orthonormal_shannonWaveletFamily : Orthonormal ℂ shannonWaveletFamily := by
  rw [orthonormal_iff_ite]
  rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩
  by_cases hj : j₁ = j₂
  · subst hj
    have hdil :
        ⟪shannonWaveletFamily (j₁, k₁), shannonWaveletFamily (j₁, k₂)⟫_ℂ =
          ⟪shannonWaveletFamily (0, k₁), shannonWaveletFamily (0, k₂)⟫_ℂ := by
      simp only [shannonWaveletFamily_apply, dyadicWaveletAtom_def, zpow_zero]
      rw [LinearIsometryEquiv.inner_map_map, dilateLinearIsometryEquiv_one,
        LinearIsometryEquiv.coe_refl, id_eq, id_eq]
    rw [hdil, ← inner_bochnerPlancherelEquiv,
      inner_bochnerPlancherel_shannonWaveletFamily_zero]
    have hband_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℂ)) shannonMotherBand volume :=
      integrableOn_const (by rw [volume_shannonMotherBand]; exact ENNReal.ofReal_ne_top)
    have hint_eq :
        (∫ ω in shannonMotherBand,
            Complex.exp ((k₁ : ℂ) * ω * Complex.I) *
              (bochnerPlancherelEquiv ℝ ℂ (shannonWaveletFamily (0, k₂))) ω) =
          (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
            ∫ ω in shannonMotherBand,
              Complex.exp (((k₁ - k₂ : ℤ) : ℂ) * ω * Complex.I) * (1 : ℂ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_ae measurableSet_shannonMotherBand ?_
      filter_upwards [bochnerPlancherelEquiv_dyadicWaveletAtom shannonMotherWavelet 0 k₂,
        coeFn_bochnerPlancherelEquiv_shannonMotherWavelet] with ω h₁ h₂ hω
      rw [shannonWaveletFamily_apply, h₁]
      simp only [Int.cast_zero, neg_zero, zero_div, Real.rpow_zero, one_smul, zpow_zero, one_mul,
        mul_one]
      rw [h₂, indicator_of_mem hω]
      have hexp : Complex.exp ((k₁ : ℂ) * ω * Complex.I) *
          Complex.exp (-(k₂ : ℂ) * ω * Complex.I) =
          Complex.exp (((k₁ - k₂ : ℤ) : ℂ) * ω * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        Complex.exp ((k₁ : ℂ) * ω * Complex.I) *
            (Complex.exp (-(k₂ : ℂ) * ω * Complex.I) *
              (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ))
          = (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
              (Complex.exp ((k₁ : ℂ) * ω * Complex.I) *
                Complex.exp (-(k₂ : ℂ) * ω * Complex.I)) := by ring
        _ = (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (((k₁ - k₂ : ℤ) : ℂ) * ω * Complex.I) := by
            rw [hexp]
    rw [hint_eq, integral_shannonMotherBand_exp_mul hband_int (k₁ - k₂)]
    have hwrap_one :
        (∫ ω in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (((k₁ - k₂ : ℤ) : ℂ) * ω * Complex.I) *
              ((Ioc 0 Real.pi).indicator (fun _ ↦ (1 : ℂ)) ω +
                (Ioc Real.pi (2 * Real.pi)).indicator (fun _ ↦ (1 : ℂ)) ω)) =
          ∫ ω in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (((k₁ - k₂ : ℤ) : ℂ) * ω * Complex.I) := by
      have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      rw [intervalIntegral.integral_of_le h2pi, intervalIntegral.integral_of_le h2pi]
      refine setIntegral_congr_fun measurableSet_Ioc fun ω hω ↦ ?_
      by_cases hle : ω ≤ Real.pi
      · have h₁ : ω ∈ Ioc (0 : ℝ) Real.pi := ⟨hω.1, hle⟩
        have h₂ : ω ∉ Ioc Real.pi (2 * Real.pi) := fun h ↦ by linarith [h.1]
        simp [h₁, h₂]
      · push Not at hle
        have h₁ : ω ∉ Ioc (0 : ℝ) Real.pi := fun h ↦ by linarith [h.2]
        have h₂ : ω ∈ Ioc Real.pi (2 * Real.pi) := ⟨hle, hω.2⟩
        simp [h₁, h₂]
    rw [hwrap_one, intervalIntegral_zero_two_pi_exp_int (k₁ - k₂)]
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hprod : ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
        ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * (2 * Real.pi) = 1 := by
      have hsq : ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) =
          (2 * Real.pi)⁻¹ := by
        rw [← Real.rpow_add h2pi_pos, show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 by norm_num,
          Real.rpow_neg_one]
      rw [hsq, inv_mul_cancel₀ h2pi_pos.ne']
    by_cases hk : k₁ = k₂
    · subst hk
      simp only [sub_self, ↓reduceIte]
      have hprod_c : ((((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * (2 * Real.pi : ℂ)) = 1 := by
        exact_mod_cast hprod
      linear_combination hprod_c
    · have hsub : k₁ - k₂ ≠ 0 := sub_ne_zero.mpr hk
      simp [hk, hsub]
  · rw [← inner_bochnerPlancherelEquiv, L2.inner_def]
    have hzero :
        (fun ω : ℝ ↦ ⟪(bochnerPlancherelEquiv ℝ ℂ (shannonWaveletFamily (j₁, k₁))) ω,
          (bochnerPlancherelEquiv ℝ ℂ (shannonWaveletFamily (j₂, k₂))) ω⟫_ℂ) =ᵐ[volume]
          fun _ ↦ (0 : ℂ) := by
      have hqmp₁ := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
        (zpow_ne_zero (-j₁) two_ne_zero)
      have hqmp₂ := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
        (zpow_ne_zero (-j₂) two_ne_zero)
      filter_upwards [bochnerPlancherelEquiv_dyadicWaveletAtom shannonMotherWavelet j₁ k₁,
        bochnerPlancherelEquiv_dyadicWaveletAtom shannonMotherWavelet j₂ k₂,
        hqmp₁.ae_eq_comp coeFn_bochnerPlancherelEquiv_shannonMotherWavelet,
        hqmp₂.ae_eq_comp coeFn_bochnerPlancherelEquiv_shannonMotherWavelet] with ω h₁ h₂ hm₁ hm₂
      simp only [Function.comp_apply, smul_eq_mul] at hm₁ hm₂
      rw [shannonWaveletFamily_apply, shannonWaveletFamily_apply, h₁, h₂, hm₁, hm₂]
      by_cases hmem₁ : (2 : ℝ) ^ (-j₁) * ω ∈ shannonMotherBand
      · have hnot₂ : (2 : ℝ) ^ (-j₂) * ω ∉ shannonMotherBand :=
          Disjoint.notMem_of_mem_left (pairwise_disjoint_shannonDyadicBand hj) hmem₁
        rw [indicator_of_notMem hnot₂]
        simp
      · rw [indicator_of_notMem hmem₁]
        simp
    rw [integral_congr_ae hzero, integral_zero]
    simp [hj]

private lemma eq_zero_ae_on_shannonMotherBand_of_forall_inner_zero
    {g₀ : Lp (α := ℝ) ℂ 2 volume}
    (hg₀ : ∀ k : ℤ, ⟪bochnerPlancherelEquiv ℝ ℂ (shannonWaveletFamily (0, k)), g₀⟫_ℂ = 0) :
    ∀ᵐ ω ∂volume, ω ∈ shannonMotherBand → g₀ ω = 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let h : ℝ → ℂ := fun ω ↦
    (Ioc 0 Real.pi).indicator (fun t ↦ g₀ (t - 2 * Real.pi)) ω +
      (Ioc Real.pi (2 * Real.pi)).indicator (g₀ : ℝ → ℂ) ω
  have hg₀_mem : MemLp (g₀ : ℝ → ℂ) 2 volume := Lp.memLp g₀
  have hg₀_shift_mem : MemLp (fun t : ℝ ↦ g₀ (t - 2 * Real.pi)) 2 volume :=
    hg₀_mem.comp_measurePreserving (measurePreserving_sub_right volume (2 * Real.pi))
  have hh_mem_all : MemLp h 2 volume :=
    (hg₀_shift_mem.indicator measurableSet_Ioc.nullMeasurableSet).add
      (hg₀_mem.indicator measurableSet_Ioc.nullMeasurableSet)
  have hh_mem : MemLp h 2 (volume.restrict (Ioc 0 (2 * Real.pi))) := hh_mem_all.restrict _
  have : Fact (volume shannonMotherBand < ∞) :=
    ⟨by rw [volume_shannonMotherBand]; exact ENNReal.ofReal_lt_top⟩
  have hg₀_band_int : IntegrableOn (g₀ : ℝ → ℂ) shannonMotherBand volume :=
    (hg₀_mem.restrict shannonMotherBand).integrable one_le_two
  have hcoeff_zero : ∀ n : ℤ, fourierCoeffOn h2pi h n = 0 := fun n ↦ by
    rw [fourierCoeffOn_eq_integral, sub_zero]
    have h_int_eq :
        (∫ x in (0 : ℝ)..(2 * Real.pi),
            fourier (-n) (x : AddCircle (2 * Real.pi)) • h x) =
          ∫ ω in shannonMotherBand, Complex.exp (((-n : ℤ) : ℂ) * ω * Complex.I) * g₀ ω := by
      rw [integral_shannonMotherBand_exp_mul hg₀_band_int (-n)]
      refine intervalIntegral.integral_congr fun ω _ ↦ ?_
      rw [fourier_coe_apply, smul_eq_mul]
      congr 1
      have h2pi_c : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast h2pi.ne'
      push_cast
      field_simp [h2pi_c]
    have hinner := hg₀ (-n)
    rw [inner_bochnerPlancherel_shannonWaveletFamily_zero (-n) g₀] at hinner
    have hc_ne : ((((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos h2pi _).ne'
    have hint_zero :
        (∫ ω in shannonMotherBand, Complex.exp (((-n : ℤ) : ℂ) * ω * Complex.I) * g₀ ω) = 0 :=
      (mul_eq_zero.mp hinner).resolve_left hc_ne
    rw [h_int_eq, hint_zero, smul_zero]
  have htsum := tsum_sq_fourierCoeffOn h2pi hh_mem
  rw [intervalIntegral.integral_of_le h2pi.le] at htsum
  have htsum_zero : ∫ ω in Ioc (0 : ℝ) (2 * Real.pi), ‖h ω‖ ^ 2 = 0 := by
    simpa [hcoeff_zero, h2pi.ne'] using htsum.symm
  have hh_sq_int : Integrable (fun ω : ℝ ↦ ‖h ω‖ ^ 2) (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    (memLp_two_iff_integrable_sq_norm hh_mem.aestronglyMeasurable).mp hh_mem
  have hh_ae_zero : (fun ω : ℝ ↦ ‖h ω‖ ^ 2) =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hh_sq_int).mp htsum_zero
  have hh_zero : ∀ᵐ ω ∂volume, ω ∈ Ioc (0 : ℝ) (2 * Real.pi) → h ω = 0 := by
    filter_upwards [ae_restrict_iff' measurableSet_Ioc |>.mp hh_ae_zero] with ω hω hmem
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hω hmem))
  have hright_zero : ∀ᵐ ω ∂volume, ω ∈ Ioc Real.pi (2 * Real.pi) → g₀ ω = 0 := by
    filter_upwards [hh_zero] with ω hω hmem
    have h_in : ω ∈ Ioc (0 : ℝ) (2 * Real.pi) := ⟨by linarith [hmem.1], hmem.2⟩
    have h_not : ω ∉ Ioc (0 : ℝ) Real.pi := fun h₁ ↦ by linarith [h₁.2, hmem.1]
    have hz := hω h_in
    simpa [h, h_not, hmem] using hz
  have hshift_zero : ∀ᵐ ω ∂volume, ω ∈ Ioc (0 : ℝ) Real.pi → g₀ (ω - 2 * Real.pi) = 0 := by
    filter_upwards [hh_zero] with ω hω hmem
    have h_in : ω ∈ Ioc (0 : ℝ) (2 * Real.pi) := ⟨hmem.1, by linarith [hmem.2]⟩
    have h_not : ω ∉ Ioc Real.pi (2 * Real.pi) := fun h₂ ↦ by linarith [hmem.2, h₂.1]
    have hz := hω h_in
    simpa [h, hmem, h_not] using hz
  have hleft_zero : ∀ᵐ u ∂volume, u ∈ Ioc (-2 * Real.pi) (-Real.pi) → g₀ u = 0 := by
    have hmp := measurePreserving_add_right (volume : Measure ℝ) (2 * Real.pi)
    filter_upwards [hmp.quasiMeasurePreserving.ae hshift_zero] with u hu hmem
    have h_in : u + 2 * Real.pi ∈ Ioc (0 : ℝ) Real.pi :=
      ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hz := hu h_in
    rwa [add_sub_cancel_right] at hz
  filter_upwards [hleft_zero, hright_zero] with ω h₁ h₂ hmem
  rcases mem_shannonMotherBand.mp hmem with hm | hm
  · exact h₁ hm
  · exact h₂ hm

private lemma orthogonal_span_shannonWaveletFamily_eq_bot :
    (Submodule.span ℂ (Set.range shannonWaveletFamily))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hinner_zero : ∀ j k : ℤ, ⟪shannonWaveletFamily (j, k), f⟫_ℂ = 0 := fun j k ↦
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ f).mp hf (shannonWaveletFamily (j, k))
      (Submodule.subset_span ⟨(j, k), rfl⟩))
  let g : Lp (α := ℝ) ℂ 2 volume := bochnerPlancherelEquiv ℝ ℂ f
  have hg_band : ∀ j : ℤ,
      ∀ᵐ ω ∂volume, (2 : ℝ) ^ (-j) * ω ∈ shannonMotherBand → g ω = 0 := fun j ↦ by
    have hc : ((2 : ℝ) ^ j) ≠ 0 := zpow_ne_zero j two_ne_zero
    let g_j : Lp (α := ℝ) ℂ 2 volume := dilateLinearIsometryEquiv ℝ ℂ ((2 : ℝ) ^ j) hc g
    have horth_j : ∀ k : ℤ,
        ⟪bochnerPlancherelEquiv ℝ ℂ (shannonWaveletFamily (0, k)), g_j⟫_ℂ = 0 := fun k ↦ by
      have hdil_symm :
          (dilateLinearIsometryEquiv ℝ ℂ ((2 : ℝ) ^ j)⁻¹ (inv_ne_zero hc))
            (bochnerPlancherelEquiv ℝ ℂ (shannonWaveletFamily (0, k))) =
            bochnerPlancherelEquiv ℝ ℂ (shannonWaveletFamily (j, k)) := by
        rw [shannonWaveletFamily_apply, shannonWaveletFamily_apply, dyadicWaveletAtom_def,
          dyadicWaveletAtom_def, ← bochnerPlancherelEquiv_dilateLinearIsometryEquiv hc]
        simp
      calc
        ⟪bochnerPlancherelEquiv ℝ ℂ (shannonWaveletFamily (0, k)), g_j⟫_ℂ
          = ⟪(dilateLinearIsometryEquiv ℝ ℂ ((2 : ℝ) ^ j) hc).symm
              (bochnerPlancherelEquiv ℝ ℂ (shannonWaveletFamily (0, k))), g⟫_ℂ := by
            rw [← LinearIsometryEquiv.inner_map_map
              (dilateLinearIsometryEquiv ℝ ℂ ((2 : ℝ) ^ j) hc).symm,
              LinearIsometryEquiv.symm_apply_apply]
        _ = ⟪bochnerPlancherelEquiv ℝ ℂ (shannonWaveletFamily (j, k)), g⟫_ℂ := by
            rw [dilateLinearIsometryEquiv_symm, hdil_symm]
        _ = ⟪shannonWaveletFamily (j, k), f⟫_ℂ := inner_bochnerPlancherelEquiv _ _
        _ = 0 := hinner_zero j k
    have hg_j_zero := eq_zero_ae_on_shannonMotherBand_of_forall_inner_zero horth_j
    have hcoe := coeFn_dilateLinearIsometryEquiv ((2 : ℝ) ^ j) hc g
    have hg_scaled : ∀ᵐ u ∂volume, u ∈ shannonMotherBand → g ((2 : ℝ) ^ j * u) = 0 := by
      filter_upwards [hg_j_zero, hcoe] with u hu₁ hu₂ hmem
      have hz : g_j u = 0 := hu₁ hmem
      rw [hz] at hu₂
      simp only [smul_eq_mul, Complex.real_smul, zero_eq_mul] at hu₂
      have hscale_ne : (((|(2 : ℝ) ^ j| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) : ℂ)) ≠ 0 := by
        have hp : 0 < |(2 : ℝ) ^ j| := abs_pos.mpr hc
        exact_mod_cast (Real.rpow_pos_of_pos hp _).ne'
      exact hu₂.resolve_left hscale_ne
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
      (zpow_ne_zero (-j) two_ne_zero)
    filter_upwards [hqmp.ae hg_scaled] with ω hω hmem
    have hz := hω hmem
    rwa [smul_eq_mul, ← mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero,
      one_mul] at hz
  have hall : ∀ᵐ ω ∂volume,
      ∀ j : ℤ, (2 : ℝ) ^ (-j) * ω ∈ shannonMotherBand → g ω = 0 :=
    ae_all_iff.mpr hg_band
  have hne_zero : ∀ᵐ ω ∂(volume : Measure ℝ), ω ≠ 0 := by
    rw [ae_iff]
    simp
  have hg_eq_zero : g = 0 := by
    apply Lp.ext
    filter_upwards [hall, hne_zero, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ω h₁ h₂ h₀
    obtain ⟨j, hj⟩ := exists_mem_shannonDyadicBand_of_ne_zero h₂
    rw [h₀, Pi.zero_apply]
    exact h₁ j hj
  exact (bochnerPlancherelEquiv ℝ ℂ).injective (by simpa [g] using hg_eq_zero)

/-- **The Shannon wavelet orthonormal basis** of `L²(ℝ; ℂ)`. -/
def shannonWaveletBasis : HilbertBasis (ℤ × ℤ) ℂ (Lp (α := ℝ) ℂ 2 volume) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_shannonWaveletFamily
    orthogonal_span_shannonWaveletFamily_eq_bot

/-- Coercion of `shannonWaveletBasis` agrees with `shannonWaveletFamily`. -/
@[simp, grind =]
theorem coe_shannonWaveletBasis :
    (⇑shannonWaveletBasis : ℤ × ℤ → Lp (α := ℝ) ℂ 2 volume) = shannonWaveletFamily :=
  HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_shannonWaveletFamily
    orthogonal_span_shannonWaveletFamily_eq_bot

/-- `shannonWaveletFamily` forms a Parseval `(1, 1)`-frame in `L²(ℝ; ℂ)`. -/
theorem isParsevalFrame_shannonWaveletFamily :
    InnerProductSpace.IsParsevalFrame ℂ shannonWaveletFamily :=
  coe_shannonWaveletBasis ▸ shannonWaveletBasis.isParsevalFrame

/-- `shannonWaveletFamily` is a `1`-Bessel family in `L²(ℝ; ℂ)`. -/
theorem isBesselFamily_shannonWaveletFamily :
    InnerProductSpace.IsBesselFamily ℂ shannonWaveletFamily 1 :=
  orthonormal_shannonWaveletFamily.isBesselFamily

/-- `shannonWaveletFamily` is minimal in `L²(ℝ; ℂ)`. -/
theorem isMinimalFamily_shannonWaveletFamily :
    InnerProductSpace.IsMinimalFamily ℂ shannonWaveletFamily :=
  orthonormal_shannonWaveletFamily.isMinimalFamily

/-- `shannonWaveletFamily` is a `(1, 1)`-Riesz basis of `L²(ℝ; ℂ)`. -/
theorem isRieszBasis_shannonWaveletFamily :
    InnerProductSpace.IsRieszBasis ℂ shannonWaveletFamily 1 1 :=
  coe_shannonWaveletBasis ▸ shannonWaveletBasis.isRieszBasis

/-- **Real-valuedness of the Shannon mother wavelet**: `shannonMotherWavelet` has zero imaginary
part almost everywhere on `ℝ`. -/
theorem shannonMotherWavelet_im_ae_eq_zero :
    ∀ᵐ x ∂volume, (shannonMotherWavelet x).im = 0 := by
  let c₀ : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2)
  let φ : ℝ → ℂ := shannonMotherBand.indicator (fun _ ↦ (c₀ : ℂ))
  have hfin : volume shannonMotherBand < ∞ := by
    rw [volume_shannonMotherBand]
    exact ENNReal.ofReal_lt_top
  have hφ₁ : Integrable φ volume :=
    (integrableOn_const hfin.ne).integrable_indicator measurableSet_shannonMotherBand
  have hφ₂ : MemLp φ 2 volume :=
    memLp_indicator_const 2 measurableSet_shannonMotherBand.nullMeasurableSet (c₀ : ℂ)
      (Or.inr hfin.ne)
  have hlp_eq :
      indicatorConstLp 2 measurableSet_shannonMotherBand hfin.ne (c₀ : ℂ) = hφ₂.toLp φ := by
    apply Lp.ext
    exact indicatorConstLp_coeFn.trans hφ₂.coeFn_toLp.symm
  have hae : (⇑shannonMotherWavelet : ℝ → ℂ) =ᵐ[volume] bochnerFourierInv φ := by
    rw [shannonMotherWavelet_def, hlp_eq]
    exact hφ₁.coeFn_bochnerPlancherelEquiv_symm_toLp hφ₂
  filter_upwards [hae] with x hx
  rw [hx, bochnerFourierInv_apply]
  simp only [Module.finrank_self, Nat.cast_one, RCLike.inner_apply, conj_trivial, smul_eq_mul,
    Complex.real_smul]
  have hind_eq :
      (fun ω : ℝ ↦ Complex.exp ((x * ω : ℝ) * Complex.I) * φ ω) =
        shannonMotherBand.indicator
          (fun ω : ℝ ↦ (c₀ : ℂ) * Complex.exp ((x * ω : ℝ) * Complex.I)) := by
    ext ω
    by_cases hω : ω ∈ shannonMotherBand <;> simp [φ, hω, mul_comm]
  have hdisj : Disjoint (Ioc (-2 * Real.pi) (-Real.pi)) (Ioc Real.pi (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by linarith [h₁.2, h₂.1, Real.pi_pos]
  have hexp_cont : Continuous (fun ω : ℝ ↦
      (c₀ : ℂ) * Complex.exp ((x * ω : ℝ) * Complex.I)) := by fun_prop
  rw [hind_eq, integral_indicator measurableSet_shannonMotherBand, shannonMotherBand_def,
    setIntegral_union hdisj measurableSet_Ioc hexp_cont.integrableOn_Ioc
      hexp_cont.integrableOn_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -2 * Real.pi ≤ -Real.pi),
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : Real.pi ≤ 2 * Real.pi)]
  have hneg_int :
      (∫ ω in (-2 * Real.pi)..(-Real.pi),
          (c₀ : ℂ) * Complex.exp ((x * ω : ℝ) * Complex.I)) =
        ∫ ω in Real.pi..(2 * Real.pi),
          (c₀ : ℂ) * Complex.exp ((x * (-ω) : ℝ) * Complex.I) := by
    have h := intervalIntegral.integral_comp_neg
      (fun ω : ℝ ↦ (c₀ : ℂ) * Complex.exp ((x * ω : ℝ) * Complex.I)) (a := Real.pi)
      (b := 2 * Real.pi)
    rw [show -(2 * Real.pi) = (-2 * Real.pi : ℝ) by ring] at h
    exact h.symm
  rw [hneg_int, ← intervalIntegral.integral_add
    ((by fun_prop : Continuous fun ω : ℝ ↦
      (c₀ : ℂ) * Complex.exp ((x * (-ω) : ℝ) * Complex.I)).intervalIntegrable _ _)
    (hexp_cont.intervalIntegrable _ _)]
  have hcos :
      (∫ ω in Real.pi..(2 * Real.pi),
          ((c₀ : ℂ) * Complex.exp ((x * (-ω) : ℝ) * Complex.I) +
            (c₀ : ℂ) * Complex.exp ((x * ω : ℝ) * Complex.I))) =
        ((∫ ω in Real.pi..(2 * Real.pi), 2 * c₀ * Real.cos (x * ω) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun ω _ ↦ ?_
    have hexp_cos : Complex.exp (↑(x * ω) * Complex.I) =
        ↑(Real.cos (x * ω)) + ↑(Real.sin (x * ω)) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hexp_neg : Complex.exp (↑(x * (-ω)) * Complex.I) =
        ↑(Real.cos (x * ω)) - ↑(Real.sin (x * ω)) * Complex.I := by
      rw [mul_neg, Complex.ofReal_neg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    rw [hexp_neg, hexp_cos]
    push_cast
    ring
  rw [hcos, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- Summability of the Sobolev-weighted squared coefficients against `shannonWaveletFamily` for
`f ∈ L²(ℝ; ℂ) ∩ H^{p, 2}(ℝ; ℂ)` with `p ≥ 0`. -/
theorem summable_one_add_zpow_max_rpow_mul_inner_shannonWaveletFamily_sq
    {p : ℝ} (hp : 0 ≤ p) {f : Lp (α := ℝ) ℂ 2 volume}
    (hf : TemperedDistribution.MemSobolev p 2 (f : 𝓢'(ℝ, ℂ))) :
    Summable (fun jk : ℤ × ℤ ↦
      (1 + (2 : ℝ) ^ (2 * max jk.1 0) * Real.pi ^ 2) ^ p *
        ‖⟪shannonWaveletFamily jk, f⟫_ℂ‖ ^ 2) :=
  summable_one_add_zpow_max_rpow_mul_inner_sq isBesselFamily_shannonWaveletFamily Real.pi_pos
    (by linarith [Real.pi_pos])
    (fun j k ↦ bochnerPlancherelEquiv_shannonWaveletFamily_eq_zero_ae (j, k)) hp hf

/-- Specialization of the Sobolev–Bessel inequality to `shannonWaveletFamily` (`Bu = 1`,
`au = π`, `bu = 2π`, overlap multiplicity `N₀ = 2`). -/
theorem tsum_one_add_zpow_max_rpow_mul_inner_shannonWaveletFamily_sq_le
    {p : ℝ} (hp : 0 ≤ p) {f : Lp (α := ℝ) ℂ 2 volume}
    (hf : TemperedDistribution.MemSobolev p 2 (f : 𝓢'(ℝ, ℂ))) :
    (∑' jk : ℤ × ℤ,
        (1 + (2 : ℝ) ^ (2 * max jk.1 0) * Real.pi ^ 2) ^ p *
          ‖⟪shannonWaveletFamily jk, f⟫_ℂ‖ ^ 2) ≤
      2 * (1 + Real.pi ^ 2) ^ p * (2 * Real.pi) ^ (2 * p) *
        ‖hf.toBesselPotentialSpace‖ ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h := tsum_one_add_zpow_max_rpow_mul_inner_sq_le
    isBesselFamily_shannonWaveletFamily hpi (by linarith)
    (fun j k ↦ bochnerPlancherelEquiv_shannonWaveletFamily_eq_zero_ae (j, k)) hp hf
  have hoverlap :
      ((⌊Real.log (2 * Real.pi / Real.pi) / Real.log 2⌋₊ + 1 : ℕ) : ℝ) = 2 := by
    rw [mul_div_cancel_right₀ 2 hpi.ne', div_self hlog2, Nat.floor_one]
    norm_num
  rw [hoverlap, one_mul] at h
  exact h

end Lp

end MeasureTheory
