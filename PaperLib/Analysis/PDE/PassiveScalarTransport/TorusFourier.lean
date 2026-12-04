module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import PaperLib.Analysis.PassiveScalarTransport.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Torus.Smooth

/-!
# Real Fourier Analysis and Periodic Heat Semigroup on the Unit Flat Torus

Real-valued Fourier coefficients, Parseval's identity, Sobolev high-frequency tail bounds, and the
explicit spectral periodic heat flow on `UnitAddTorus (Fin d)`.

## Main definitions

- `PaperLib.PassiveScalarTransport.realFourierCoeff`: complex Fourier coefficients of a real-valued
  function on `UnitAddTorus (Fin d)`.
- `PaperLib.PassiveScalarTransport.modeFreqSq`: squared Euclidean frequency `∑ i, (k i : ℝ) ^ 2`.
- `PaperLib.PassiveScalarTransport.periodicHeatFlow`: spectral heat flow
  `θ(t, x) = Re ∑_k exp(-4 π² κ |k|² t) c_k e^{2 π i k · x}`.

## Main results

- `PaperLib.PassiveScalarTransport.norm_mFourier_apply`: unit modulus `‖mFourier k x‖ = 1`.
- `PaperLib.PassiveScalarTransport.hasSum_sq_realFourierCoeff`: Parseval's identity for real `L²`
  functions on `UnitAddTorus (Fin d)`.
- `PaperLib.PassiveScalarTransport.exists_ne_zero_realFourierCoeff_of_not_ae_const`: every
  almost-everywhere non-constant `L²` function has a nonzero Fourier coefficient at a nonzero mode.
- `PaperLib.PassiveScalarTransport.realFourierCoeff_coordPartialDeriv` and
  `PaperLib.PassiveScalarTransport.tsum_sq_realFourierCoeff_high_le_dirichletEnergy`: Fourier
  differentiation symbol and Dirichlet-energy control of high-frequency tails.
- `PaperLib.PassiveScalarTransport.isSmoothTorus_periodicHeatFlow`,
  `PaperLib.PassiveScalarTransport.realFourierCoeff_periodicHeatFlow`,
  `PaperLib.PassiveScalarTransport.periodicHeatFlow_hasDerivAt_time`,
  `PaperLib.PassiveScalarTransport.periodicHeatFlow_energy_identity`,
  `PaperLib.PassiveScalarTransport.periodicHeatFlow_memLp_grad_spacetime`:
  smoothness, spectral multiplier formula, classical heat PDE, energy identity, and spacetime
  gradient regularity of `periodicHeatFlow`.
- `PaperLib.PassiveScalarTransport.l2NormSq_periodicHeatFlow_sub_le`,
  `PaperLib.PassiveScalarTransport.l2NormSq_sub_periodicHeatFlow_ge_high`, and
  `PaperLib.PassiveScalarTransport.l2NormSq_sub_periodicHeatFlow_ge_nonconst`: pure-heat
  displacement and dissipation lower bounds proved under standard Lean axioms.

## References

- L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics **249**,
  Springer, 2014, Chapter 3, ISBN 978-1-4939-1193-6, DOI `10.1007/978-1-4939-1194-3`.
- L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics **19**,
  AMS, 2010, Chapter 2 and Chapter 7, ISBN 978-0-8218-4974-3, DOI `10.1090/gsm/019`.
-/

public section

open MeasureTheory Filter UnitAddTorus
open scoped ContDiff NNReal ENNReal Topology

namespace PaperLib.PassiveScalarTransport

variable {d : ℕ}

/-! ### Real-valued Fourier coefficients and Parseval's identity -/

/-- Complex `k`-th Fourier coefficient of a real-valued function `f : UnitAddTorus (Fin d) → ℝ`. -/
noncomputable def realFourierCoeff (f : UnitAddTorus (Fin d) → ℝ) (k : Fin d → ℤ) : ℂ :=
  mFourierCoeff (fun x ↦ (f x : ℂ)) k

lemma norm_mFourier_apply (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) : ‖mFourier k x‖ = 1 := by
  simp [mFourier, fourier_apply, Circle.norm_coe]

lemma realFourierCoeff_def (f : UnitAddTorus (Fin d) → ℝ) (k : Fin d → ℤ) :
    realFourierCoeff f k = ∫ x : UnitAddTorus (Fin d), mFourier (-k) x * (f x : ℂ) := by
  rw [realFourierCoeff, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp [smul_eq_mul]

@[simp] lemma realFourierCoeff_zero (f : UnitAddTorus (Fin d) → ℝ) :
    realFourierCoeff f 0 = Complex.ofReal (∫ x : UnitAddTorus (Fin d), f x) := by
  rw [realFourierCoeff_def]
  simp only [neg_zero, mFourier_zero, ContinuousMap.one_apply, one_mul]
  exact integral_ofReal

lemma realFourierCoeff_neg (f : UnitAddTorus (Fin d) → ℝ) (k : Fin d → ℤ) :
    realFourierCoeff f (-k) = starRingEnd ℂ (realFourierCoeff f k) := by
  rw [realFourierCoeff_def, realFourierCoeff_def, ← integral_conj]
  congr 1 with x
  rw [map_mul, Complex.conj_ofReal, neg_neg, ← mFourier_neg]
  simp [mFourier]

lemma realFourierCoeff_congr_ae {f g : UnitAddTorus (Fin d) → ℝ} (h : f =ᵐ[volume] g)
    (k : Fin d → ℤ) : realFourierCoeff f k = realFourierCoeff g k := by
  rw [realFourierCoeff_def, realFourierCoeff_def]
  exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

lemma realFourierCoeff_add {f g : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) (k : Fin d → ℤ) :
    realFourierCoeff (fun x ↦ f x + g x) k = realFourierCoeff f k + realFourierCoeff g k := by
  have h1 : Integrable (fun x : UnitAddTorus (Fin d) ↦ mFourier (-k) x * (f x : ℂ)) volume :=
    hf.ofReal.bdd_mul (c := 1) (mFourier (-k)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [norm_mFourier_apply])
  have h2 : Integrable (fun x : UnitAddTorus (Fin d) ↦ mFourier (-k) x * (g x : ℂ)) volume :=
    hg.ofReal.bdd_mul (c := 1) (mFourier (-k)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [norm_mFourier_apply])
  simp only [realFourierCoeff_def, Complex.ofReal_add, mul_add]
  exact integral_add h1 h2

lemma realFourierCoeff_sub {f g : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) (k : Fin d → ℤ) :
    realFourierCoeff (fun x ↦ f x - g x) k = realFourierCoeff f k - realFourierCoeff g k := by
  have h1 : Integrable (fun x : UnitAddTorus (Fin d) ↦ mFourier (-k) x * (f x : ℂ)) volume :=
    hf.ofReal.bdd_mul (c := 1) (mFourier (-k)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [norm_mFourier_apply])
  have h2 : Integrable (fun x : UnitAddTorus (Fin d) ↦ mFourier (-k) x * (g x : ℂ)) volume :=
    hg.ofReal.bdd_mul (c := 1) (mFourier (-k)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [norm_mFourier_apply])
  simp only [realFourierCoeff_def, Complex.ofReal_sub, mul_sub]
  exact integral_sub h1 h2

lemma realFourierCoeff_const_mul (c : ℝ) (f : UnitAddTorus (Fin d) → ℝ) (k : Fin d → ℤ) :
    realFourierCoeff (fun x ↦ c * f x) k = (c : ℂ) * realFourierCoeff f k := by
  simp only [realFourierCoeff_def, Complex.ofReal_mul, ← integral_const_mul]
  congr 1 with x; ring

lemma norm_realFourierCoeff_le_integral_abs (f : UnitAddTorus (Fin d) → ℝ) (k : Fin d → ℤ) :
    ‖realFourierCoeff f k‖ ≤ ∫ x : UnitAddTorus (Fin d), |f x| := by
  rw [realFourierCoeff_def]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1 with x
  rw [norm_mul, norm_mFourier_apply, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma volume_eq_haarTorus :
    (volume : Measure (UnitAddTorus (Fin d))) =
      @volume (UnitAddTorus (Fin d))
        (@MeasureSpace.pi (Fin d) _ _ fun _ ↦ instMeasureSpaceUnitAddCircle) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  rfl

lemma realFourierCoeff_const_of_ne_zero (b : ℝ) {k : Fin d → ℤ} (hk : k ≠ 0) :
    realFourierCoeff (fun _ : UnitAddTorus (Fin d) ↦ b) k = 0 := by
  have h1 : realFourierCoeff (fun _ : UnitAddTorus (Fin d) ↦ (1 : ℝ)) k = 0 := by
    have h0 := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin d))) 0 (-k)
    have hne : (0 : Fin d → ℤ) ≠ -k := fun h ↦ hk (neg_eq_zero.mp h.symm)
    simp only [hne, ite_false] at h0
    rw [ContinuousMap.inner_toLp] at h0
    rw [realFourierCoeff_def, volume_eq_haarTorus]
    simpa [mFourier_zero] using h0
  have heq : (fun _ : UnitAddTorus (Fin d) ↦ b) = fun _ ↦ b * (1 : ℝ) := by ext; simp
  rw [heq, realFourierCoeff_const_mul, h1, mul_zero]

/-- Parseval's identity for real-valued `L²` functions on `UnitAddTorus (Fin d)`. -/
theorem hasSum_sq_realFourierCoeff {f : UnitAddTorus (Fin d) → ℝ} (hf : MemLp f 2 volume) :
    HasSum (fun k : Fin d → ℤ ↦ ‖realFourierCoeff f k‖ ^ 2) (l2NormSq f) := by
  let μ₀ : Measure (UnitAddTorus (Fin d)) :=
    @volume (UnitAddTorus (Fin d))
      (@MeasureSpace.pi (Fin d) _ _ fun _ ↦ instMeasureSpaceUnitAddCircle)
  let fc : UnitAddTorus (Fin d) → ℂ := fun x ↦ (f x : ℂ)
  have hfc_vol : MemLp fc 2 volume := Complex.ofRealCLM.comp_memLp' hf
  have hfc : MemLp fc 2 μ₀ := by dsimp only [μ₀]; rwa [← volume_eq_haarTorus]
  let fLp : Lp ℂ 2 μ₀ := hfc.toLp fc
  have hae : (fLp : UnitAddTorus (Fin d) → ℂ) =ᵐ[μ₀] fc := hfc.coeFn_toLp
  have hcoeff : ∀ k : Fin d → ℤ, mFourierCoeff fLp k = realFourierCoeff f k := fun k ↦ by
    change ∫ t, mFourier (-k) t • fLp t ∂μ₀ = ∫ t, mFourier (-k) t • fc t ∂μ₀
    exact integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hint : (∫ x : UnitAddTorus (Fin d), ‖fLp x‖ ^ 2 ∂μ₀) = l2NormSq f := by
    rw [l2NormSq_def, volume_eq_haarTorus]
    exact integral_congr_ae (hae.mono fun x hx ↦ by
      dsimp only; rw [hx]; simp [fc, Complex.norm_real, Real.norm_eq_abs, sq_abs])
  have hsum : HasSum (fun k : Fin d → ℤ ↦ ‖mFourierCoeff fLp k‖ ^ 2)
      (∫ x : UnitAddTorus (Fin d), ‖fLp x‖ ^ 2 ∂μ₀) := hasSum_sq_mFourierCoeff fLp
  simpa only [hcoeff, hint] using hsum

lemma l2NormSq_eq_tsum_realFourierCoeff {f : UnitAddTorus (Fin d) → ℝ} (hf : MemLp f 2 volume) :
    l2NormSq f = ∑' k : Fin d → ℤ, ‖realFourierCoeff f k‖ ^ 2 :=
  (hasSum_sq_realFourierCoeff hf).tsum_eq.symm

lemma summable_sq_realFourierCoeff {f : UnitAddTorus (Fin d) → ℝ} (hf : MemLp f 2 volume) :
    Summable (fun k : Fin d → ℤ ↦ ‖realFourierCoeff f k‖ ^ 2) :=
  (hasSum_sq_realFourierCoeff hf).summable

/-- Every `L²` function on `UnitAddTorus (Fin d)` that is not almost everywhere constant has a
nonzero Fourier coefficient at some nonzero frequency `k ≠ 0`. -/
theorem exists_ne_zero_realFourierCoeff_of_not_ae_const {f : UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f 2 volume) (hnonconst : ∀ b : ℝ, ¬ (f =ᵐ[volume] fun _ ↦ b)) :
    ∃ k : Fin d → ℤ, k ≠ 0 ∧ realFourierCoeff f k ≠ 0 := by
  by_contra hall
  push Not at hall
  let b : ℝ := ∫ x : UnitAddTorus (Fin d), f x
  let g : UnitAddTorus (Fin d) → ℝ := fun x ↦ f x - b
  have hg_lp : MemLp g 2 volume := hf.sub (memLp_const b)
  have hf_int : Integrable f volume := hf.integrable one_le_two
  have hg_zero : ∀ k : Fin d → ℤ, realFourierCoeff g k = 0 := fun k ↦ by
    rw [realFourierCoeff_sub hf_int (integrable_const b) k]
    by_cases hk : k = 0
    · subst hk
      rw [realFourierCoeff_zero, realFourierCoeff_zero, integral_const]
      simp [b]
    · rw [hall k hk, realFourierCoeff_const_of_ne_zero b hk, sub_zero]
  have hl2 : l2NormSq g = 0 := by
    rw [l2NormSq_eq_tsum_realFourierCoeff hg_lp]
    simp [hg_zero]
  have hg_sq_int : Integrable (fun x : UnitAddTorus (Fin d) ↦ (g x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hg_lp.aestronglyMeasurable).mp hg_lp
  have hae0 : (fun x : UnitAddTorus (Fin d) ↦ (g x) ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hg_sq_int).mp hl2
  exact hnonconst b (hae0.mono fun x hx ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hx))

/-! ### Fourier differentiation symbol and high-frequency Dirichlet energy control -/

/-- Fourier differentiation formula for smooth real functions on `UnitAddTorus (Fin d)`. -/
theorem realFourierCoeff_coordPartialDeriv {f : UnitAddTorus (Fin d) → ℝ}
    (hf : IsSmoothTorus (⊤ : ℕ∞) f) (i : Fin d) (k : Fin d → ℤ) :
    realFourierCoeff (coordPartialDeriv i f) k =
      ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) * Complex.I * realFourierCoeff f k := by
  have h_all : ∀ x : UnitAddTorus (Fin d),
      HasDerivAt (fun s : ℝ ↦ (f (x + (fun j ↦ ((s * Pi.single (M := fun _ ↦ ℝ) i 1 j : ℝ) :
        UnitAddCircle))) : ℂ))
        ((coordPartialDeriv i f x : ℝ) : ℂ) 0 := fun x ↦ by
    have heq : ∀ s : ℝ, x + (fun j : Fin d ↦ ((s * Pi.single (M := fun _ ↦ ℝ) i 1 j : ℝ) :
        UnitAddCircle)) = coordTranslate x i s := fun s ↦ by
      ext j
      rcases eq_or_ne j i with rfl | hne
      · simp [coordTranslate_def]
      · simp [coordTranslate_def, Pi.single_eq_of_ne hne]
    rw [coordPartialDeriv_def]
    simp_rw [heq]
    exact (hf.differentiableCoord i x).hasDerivAt.ofReal_comp
  have hcont_f : Continuous (fun x : UnitAddTorus (Fin d) ↦ (f x : ℂ)) :=
    Complex.continuous_ofReal.comp hf.continuous
  have hcont_df : Continuous (fun x : UnitAddTorus (Fin d) ↦ (coordPartialDeriv i f x : ℂ)) :=
    Complex.continuous_ofReal.comp (hf.coordPartialDeriv i).continuous
  have h_tau := TauCeti.UnitAddTorus.mFourierCoeff_eq_smul_of_hasDerivAt
    (w := Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ)) hcont_f hcont_df (fun x ↦ by
      simpa only [Function.comp_def] using h_all x) k
  simp only [realFourierCoeff, smul_eq_mul] at h_tau ⊢
  rw [h_tau]
  have hsum : (∑ j : Fin d,
      (k j : ℂ) * ((Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ) j : ℝ) : ℂ)) = (k i : ℂ) := by
    rw [Finset.sum_eq_single i (fun j _ hne ↦ by simp [Pi.single_eq_of_ne hne])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp
  rw [hsum]; push_cast; ring

/-- Squared Euclidean frequency `∑ i, (k i : ℝ) ^ 2` of `k : Fin d → ℤ`. -/
def modeFreqSq (k : Fin d → ℤ) : ℝ := ∑ i : Fin d, (k i : ℝ) ^ 2

lemma modeFreqSq_nonneg (k : Fin d → ℤ) : 0 ≤ modeFreqSq k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma modeFreqSq_ge_sq_coord (k : Fin d → ℤ) (i : Fin d) : (k i : ℝ) ^ 2 ≤ modeFreqSq k :=
  Finset.single_le_sum (fun j _ ↦ sq_nonneg (k j : ℝ)) (Finset.mem_univ i)

lemma one_le_modeFreqSq_of_ne_zero {k : Fin d → ℤ} (hk : k ≠ 0) : 1 ≤ modeFreqSq k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have hi1 : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hsq : (1 : ℝ) ≤ (k i : ℝ) ^ 2 := by nlinarith [sq_abs (k i : ℝ)]
  exact hsq.trans (modeFreqSq_ge_sq_coord k i)

/-- Dirichlet energy of a smooth function equals `4 π² ∑_k |k|² |c_k|²`. -/
theorem dirichletEnergy_eq_tsum_realFourierCoeff {f : UnitAddTorus (Fin d) → ℝ}
    (hf : IsSmoothTorus (⊤ : ℕ∞) f) :
    dirichletEnergy f =
      ∑' k : Fin d → ℤ, (4 * Real.pi ^ 2 * modeFreqSq k) * ‖realFourierCoeff f k‖ ^ 2 := by
  have hsum_i : ∀ i : Fin d,
      HasSum (fun k : Fin d → ℤ ↦ (4 * Real.pi ^ 2 * (k i : ℝ) ^ 2) * ‖realFourierCoeff f k‖ ^ 2)
        (l2NormSq (coordPartialDeriv i f)) := fun i ↦ by
    have hs := hasSum_sq_realFourierCoeff ((hf.coordPartialDeriv i).memLp 2)
    refine hs.congr_fun fun k ↦ ?_
    rw [realFourierCoeff_coordPartialDeriv hf i k, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have htot := hasSum_sum (s := (Finset.univ : Finset (Fin d))) fun i _ ↦ hsum_i i
  have hdir : dirichletEnergy f = ∑ i : Fin d, l2NormSq (coordPartialDeriv i f) := by
    simp only [dirichletEnergy_def, gradNormSq_def, l2NormSq_def]
    exact integral_finsetSum Finset.univ fun i _ ↦
      (((hf.coordPartialDeriv i).continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  rw [hdir, ← htot.tsum_eq]
  congr 1 with k
  simp only [modeFreqSq, Finset.mul_sum, Finset.sum_mul]

/-- Dirichlet energy controls the high-frequency `L²` tail along any coordinate `i`. -/
theorem tsum_sq_realFourierCoeff_high_le_dirichletEnergy {f : UnitAddTorus (Fin d) → ℝ}
    (hf : IsSmoothTorus (⊤ : ℕ∞) f) (i : Fin d) {K : ℝ} (hK : 0 < K) :
    (2 * Real.pi * K) ^ 2 *
        (∑' k : {k : Fin d → ℤ // K ≤ |(k i : ℝ)|}, ‖realFourierCoeff f k.1‖ ^ 2) ≤
      dirichletEnergy f := by
  have hsumm_sub : Summable (fun k : {k : Fin d → ℤ // K ≤ |(k i : ℝ)|} ↦
      (2 * Real.pi * K) ^ 2 * ‖realFourierCoeff f k.1‖ ^ 2) :=
    ((summable_sq_realFourierCoeff (hf.memLp 2)).subtype _).mul_left _
  have hsumm_all : Summable (fun k : Fin d → ℤ ↦
      (4 * Real.pi ^ 2 * modeFreqSq k) * ‖realFourierCoeff f k‖ ^ 2) := by
    have h := (hasSum_sum (s := (Finset.univ : Finset (Fin d))) fun j _ ↦ by
      have hs := hasSum_sq_realFourierCoeff ((hf.coordPartialDeriv j).memLp 2)
      exact hs.congr_fun fun k ↦ by
        rw [realFourierCoeff_coordPartialDeriv hf j k, norm_mul, norm_mul, Complex.norm_real,
          Complex.norm_I, mul_one, Real.norm_eq_abs, mul_pow, sq_abs]).summable
    exact h.congr fun k ↦ by
      simp only [modeFreqSq, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← tsum_mul_left, dirichletEnergy_eq_tsum_realFourierCoeff hf]
  refine hsumm_sub.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
    (fun k _ ↦ by have := modeFreqSq_nonneg k; positivity) (fun k ↦ ?_) hsumm_all
  have hKsq : K ^ 2 ≤ (k.1 i : ℝ) ^ 2 := by
    rw [← sq_abs (k.1 i : ℝ)]; exact pow_le_pow_left₀ hK.le k.2 2
  have hmf : (k.1 i : ℝ) ^ 2 ≤ modeFreqSq k.1 := modeFreqSq_ge_sq_coord k.1 i
  have hfac : (2 * Real.pi * K) ^ 2 ≤ 4 * Real.pi ^ 2 * modeFreqSq k.1 := by
    nlinarith [sq_nonneg Real.pi]
  exact mul_le_mul_of_nonneg_right hfac (sq_nonneg _)

/-! ### Spectral periodic heat semigroup on `UnitAddTorus (Fin d)` -/

/-- Spectral heat multiplier `exp(-4 π² κ |k|² t)`. -/
noncomputable def heatMultiplier (κ t : ℝ) (k : Fin d → ℤ) : ℝ :=
  Real.exp (-(4 * Real.pi ^ 2 * κ * modeFreqSq k) * t)

lemma heatMultiplier_pos (κ t : ℝ) (k : Fin d → ℤ) : 0 < heatMultiplier κ t k :=
  Real.exp_pos _

lemma heatMultiplier_le_one {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t) (k : Fin d → ℤ) :
    heatMultiplier κ t k ≤ 1 := by
  rw [heatMultiplier, Real.exp_le_one_iff]
  have h1 : 0 ≤ 4 * Real.pi ^ 2 * κ * modeFreqSq k := by
    have := modeFreqSq_nonneg k; positivity
  nlinarith

private lemma norm_le_sqrt_modeFreqSq (k : Fin d → ℤ) : ‖k‖ ^ 2 ≤ modeFreqSq k := by
  rw [Pi.norm_def]
  by_cases hne : (Finset.univ : Finset (Fin d)).Nonempty
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j : Fin d ↦ ‖k j‖₊)
    rw [hi]
    have h1 : ((‖k i‖₊ : ℝ)) ^ 2 = (k i : ℝ) ^ 2 := by
      rw [coe_nnNorm, Int.norm_eq_abs, sq_abs]
    rw [h1]; exact modeFreqSq_ge_sq_coord k i
  · have hemp : (Finset.univ : Finset (Fin d)) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hemp, modeFreqSq]

private lemma exists_pow_mul_exp_neg_le {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x ^ m * Real.exp (-(a * x ^ 2)) ≤ C := by
  have h1 : ∀ y : ℝ, 0 ≤ y → y ^ m * Real.exp (-y) ≤ (m.factorial : ℝ) := fun y hy ↦ by
    have hpow := Real.pow_div_factorial_le_exp y hy m
    have hpos : 0 < Real.exp y := Real.exp_pos y
    have hfac : (0 : ℝ) < m.factorial := by positivity
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
    have := (div_le_iff₀ hfac).mp hpow
    linarith
  refine ⟨(m.factorial : ℝ) / a ^ m + 1, by positivity, fun x hx ↦ ?_⟩
  by_cases hx1 : x ≤ 1
  · have hpow : x ^ m ≤ 1 := pow_le_one₀ hx hx1
    have hexp : Real.exp (-(a * x ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    nlinarith [Real.exp_pos (-(a * x ^ 2)), div_nonneg (Nat.cast_nonneg m.factorial)
      (pow_nonneg ha.le m)]
  · push Not at hx1
    have hxsq : x ≤ x ^ 2 := by nlinarith
    have hxm : x ^ m ≤ (x ^ 2) ^ m := pow_le_pow_left₀ hx hxsq m
    have hax : (a * x ^ 2) ^ m * Real.exp (-(a * x ^ 2)) ≤ m.factorial :=
      h1 (a * x ^ 2) (by positivity)
    rw [mul_pow] at hax
    have hdiv : (x ^ 2) ^ m * Real.exp (-(a * x ^ 2)) ≤ (m.factorial : ℝ) / a ^ m := by
      rw [le_div_iff₀ (pow_pos ha m)]
      linarith
    have hle1 : x ^ m * Real.exp (-(a * x ^ 2)) ≤ (x ^ 2) ^ m * Real.exp (-(a * x ^ 2)) :=
      mul_le_mul_of_nonneg_right hxm (Real.exp_pos _).le
    linarith

/-- Spectral periodic heat flow on `UnitAddTorus (Fin d)`:
`θ(t, x) = Re ∑_k exp(-4 π² κ |k|² t) c_k e^{2 π i k · x}`. -/
noncomputable def periodicHeatFlow (κ : ℝ) (θ₀ : UnitAddTorus (Fin d) → ℝ) (t : ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  (∑' k : Fin d → ℤ,
    ((heatMultiplier κ t k : ℂ) * realFourierCoeff θ₀ k) • mFourier k x).re

lemma heatMultiplier_complex_summable {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    (θ₀ : UnitAddTorus (Fin d) → ℝ) (m : ℕ) :
    Summable (fun k : Fin d → ℤ ↦
      ‖k‖ ^ m * ‖(heatMultiplier κ t k : ℂ) * realFourierCoeff θ₀ k‖) := by
  let a : ℝ := 4 * Real.pi ^ 2 * κ * t
  have ha : 0 < a := by positivity
  let M : ℝ := ∫ x : UnitAddTorus (Fin d), |θ₀ x|
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  obtain ⟨C, hC, hbound⟩ := exists_pow_mul_exp_neg_le ha (m + d + 1)
  have hbase : Summable (fun k : Fin d → ℤ ↦ ((1 + ‖k‖) ^ (d + 1))⁻¹) := by
    simpa [Fintype.card_fin] using
      TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin d)
  refine (hbase.mul_left ((2 ^ (d + 1) * C + 2 ^ (d + 1)) * M)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun k ↦ ?_
  have hcoeff : ‖realFourierCoeff θ₀ k‖ ≤ M := norm_realFourierCoeff_le_integral_abs θ₀ k
  have hmult : ‖(heatMultiplier κ t k : ℂ) * realFourierCoeff θ₀ k‖ =
      heatMultiplier κ t k * ‖realFourierCoeff θ₀ k‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heatMultiplier_pos κ t k).le]
  rw [hmult]
  have hexp_le : heatMultiplier κ t k ≤ Real.exp (-(a * ‖k‖ ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have hns := norm_le_sqrt_modeFreqSq k
    have hfac : 0 ≤ 4 * Real.pi ^ 2 * κ * t := by positivity
    nlinarith
  have h1 : (1 + ‖k‖) ^ (d + 1) * (‖k‖ ^ m * heatMultiplier κ t k) ≤
      2 ^ (d + 1) * C + 2 ^ (d + 1) := by
    by_cases hk : ‖k‖ ≤ 1
    · have h1k : (1 + ‖k‖) ^ (d + 1) ≤ 2 ^ (d + 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      have hkm : ‖k‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg k) hk
      have hhm : heatMultiplier κ t k ≤ 1 := heatMultiplier_le_one hκ.le ht.le k
      have hprod : ‖k‖ ^ m * heatMultiplier κ t k ≤ 1 := by
        nlinarith [pow_nonneg (norm_nonneg k) m, heatMultiplier_pos κ t k]
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖k‖) (d + 1),
        mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (d + 1)) hC]
    · push Not at hk
      have h1k : 1 + ‖k‖ ≤ 2 * ‖k‖ := by linarith
      have h1kp : (1 + ‖k‖) ^ (d + 1) ≤ (2 * ‖k‖) ^ (d + 1) :=
        pow_le_pow_left₀ (by positivity) h1k _
      rw [mul_pow] at h1kp
      have hpow_eq : ‖k‖ ^ (d + 1) * ‖k‖ ^ m = ‖k‖ ^ (m + d + 1) := by
        rw [← pow_add]; congr 1; omega
      have hbd := hbound ‖k‖ (norm_nonneg k)
      have hnn1 : 0 ≤ ‖k‖ ^ m * heatMultiplier κ t k :=
        mul_nonneg (pow_nonneg (norm_nonneg k) m) (heatMultiplier_pos κ t k).le
      calc (1 + ‖k‖) ^ (d + 1) * (‖k‖ ^ m * heatMultiplier κ t k)
          ≤ (2 ^ (d + 1) * ‖k‖ ^ (d + 1)) * (‖k‖ ^ m * Real.exp (-(a * ‖k‖ ^ 2))) :=
            mul_le_mul h1kp (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (norm_nonneg k) m))
              hnn1 (by positivity)
        _ = 2 ^ (d + 1) * (‖k‖ ^ (m + d + 1) * Real.exp (-(a * ‖k‖ ^ 2))) := by
            rw [← hpow_eq]; ring
        _ ≤ 2 ^ (d + 1) * C := by gcongr
        _ ≤ 2 ^ (d + 1) * C + 2 ^ (d + 1) := by
            linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (d + 1)]
  have hpos : (0 : ℝ) < (1 + ‖k‖) ^ (d + 1) := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖k‖ ^ m * (heatMultiplier κ t k * ‖realFourierCoeff θ₀ k‖) * (1 + ‖k‖) ^ (d + 1)
      = ((1 + ‖k‖) ^ (d + 1) * (‖k‖ ^ m * heatMultiplier κ t k)) *
          ‖realFourierCoeff θ₀ k‖ := by ring
    _ ≤ (2 ^ (d + 1) * C + 2 ^ (d + 1)) * M :=
        mul_le_mul h1 hcoeff (norm_nonneg _) (by positivity)

private lemma periodicHeatFlow_complex_eq_ofReal {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    (θ₀ : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    (∑' k : Fin d → ℤ,
        ((heatMultiplier κ t k : ℂ) * realFourierCoeff θ₀ k) • mFourier k x) =
      (periodicHeatFlow κ θ₀ t x : ℂ) := by
  let S : ℂ := ∑' k : Fin d → ℤ,
    ((heatMultiplier κ t k : ℂ) * realFourierCoeff θ₀ k) • mFourier k x
  have hconj : starRingEnd ℂ S = S := by
    have hsum : Summable (fun k : Fin d → ℤ ↦
        ((heatMultiplier κ t k : ℂ) * realFourierCoeff θ₀ k) • mFourier k x) := by
      refine Summable.of_norm ?_
      simpa [norm_smul, norm_mFourier_apply] using heatMultiplier_complex_summable hκ ht θ₀ 0
    have h1 := (Complex.conjCLE.toContinuousLinearMap.hasSum hsum.hasSum).tsum_eq
    change (Complex.conjCLE.toContinuousLinearMap) (∑' k : Fin d → ℤ,
      ((heatMultiplier κ t k : ℂ) * realFourierCoeff θ₀ k) • mFourier k x) = S
    rw [← h1]
    have hneg : (∑' k : Fin d → ℤ,
        Complex.conjCLE.toContinuousLinearMap
          (((heatMultiplier κ t k : ℂ) * realFourierCoeff θ₀ k) • mFourier k x)) =
      ∑' k : Fin d → ℤ,
        ((heatMultiplier κ t (-k) : ℂ) * realFourierCoeff θ₀ (-k)) • mFourier (-k) x := by
      congr 1 with k
      change starRingEnd ℂ (((heatMultiplier κ t k : ℂ) * realFourierCoeff θ₀ k) * mFourier k x) =
        ((heatMultiplier κ t (-k) : ℂ) * realFourierCoeff θ₀ (-k)) * mFourier (-k) x
      rw [map_mul, map_mul, Complex.conj_ofReal, ← realFourierCoeff_neg]
      have hmf : heatMultiplier κ t (-k) = heatMultiplier κ t k := by
        simp [heatMultiplier, modeFreqSq]
      have hmfc : starRingEnd ℂ (mFourier k x) = mFourier (-k) x := by
        simp [mFourier]
      rw [hmf, hmfc]
    rw [hneg]
    exact Equiv.tsum_eq (Equiv.neg (Fin d → ℤ))
      (fun k : Fin d → ℤ ↦ ((heatMultiplier κ t k : ℂ) * realFourierCoeff θ₀ k) • mFourier k x)
  exact (Complex.conj_eq_iff_re.mp hconj).symm

/-- For every `κ > 0` and `t > 0`, `periodicHeatFlow κ θ₀ t` is smooth on `UnitAddTorus (Fin d)`. -/
theorem isSmoothTorus_periodicHeatFlow {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    (θ₀ : UnitAddTorus (Fin d) → ℝ) :
    IsSmoothTorus (⊤ : ℕ∞) (periodicHeatFlow κ θ₀ t) := by
  have hmem : (fun z : UnitAddTorus (Fin d) ↦ ∑' k : Fin d → ℤ,
      ((heatMultiplier κ t k : ℂ) * realFourierCoeff θ₀ k) • mFourier k z) ∈
      TauCeti.UnitAddTorus.smoothFunctions (Fin d) := by
    refine TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions fun m ↦ ?_
    simpa [mul_comm] using heatMultiplier_complex_summable hκ ht θ₀ m
  have hcd := TauCeti.UnitAddTorus.mem_smoothFunctions.mp hmem
  have hre : periodicHeatFlow κ θ₀ t ∘ mk =
      Complex.reCLM ∘ (fun y : Fin d → ℝ ↦ ∑' k : Fin d → ℤ,
        ((heatMultiplier κ t k : ℂ) * realFourierCoeff θ₀ k) • mFourier k (mk y)) := by
    ext y; rfl
  rw [isSmoothTorus_iff, hre]
  exact Complex.reCLM.contDiff.comp hcd

/-- Exact Fourier coefficients of `periodicHeatFlow κ θ₀ t` for `κ > 0`, `t > 0`. -/
theorem realFourierCoeff_periodicHeatFlow {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    (θ₀ : UnitAddTorus (Fin d) → ℝ) (k : Fin d → ℤ) :
    realFourierCoeff (periodicHeatFlow κ θ₀ t) k =
      (heatMultiplier κ t k : ℂ) * realFourierCoeff θ₀ k := by
  have heq : (fun x : UnitAddTorus (Fin d) ↦ (periodicHeatFlow κ θ₀ t x : ℂ)) =
      fun x ↦ ∑' n : Fin d → ℤ,
        ((heatMultiplier κ t n : ℂ) * realFourierCoeff θ₀ n) • mFourier n x :=
    funext fun x ↦ (periodicHeatFlow_complex_eq_ofReal hκ ht θ₀ x).symm
  rw [realFourierCoeff, heq]
  exact TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier
    (by simpa using heatMultiplier_complex_summable hκ ht θ₀ 0) k

/-- Semigroup property of `periodicHeatFlow` for `κ > 0` and `t₁ > 0`. -/
theorem periodicHeatFlow_add {κ t₁ : ℝ} (hκ : 0 < κ) (ht₁ : 0 < t₁) (t₂ : ℝ)
    (θ₀ : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    periodicHeatFlow κ (periodicHeatFlow κ θ₀ t₁) t₂ x =
      periodicHeatFlow κ θ₀ (t₁ + t₂) x := by
  simp only [periodicHeatFlow]
  congr 1
  congr 1 with k
  rw [realFourierCoeff_periodicHeatFlow hκ ht₁ θ₀ k, ← mul_assoc]
  congr 2
  rw [← Complex.ofReal_mul]
  congr 1
  simp only [heatMultiplier, ← Real.exp_add]
  congr 1; ring

/-- Exact classical time derivative of `periodicHeatFlow κ θ₀` for `κ > 0`, `t > 0`. -/
theorem periodicHeatFlow_hasDerivAt_time {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    (θ₀ : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    HasDerivAt (fun s : ℝ ↦ periodicHeatFlow κ θ₀ s x)
      (κ * laplacian (periodicHeatFlow κ θ₀ t) x) t := by
  let t₀ : ℝ := t / 2
  have ht₀ : 0 < t₀ := by positivity
  let c : (Fin d → ℤ) → ℝ → ℂ := fun k s ↦
    ((heatMultiplier κ s k : ℂ) * realFourierCoeff θ₀ k) • mFourier k x
  let c' : (Fin d → ℤ) → ℝ → ℂ := fun k s ↦
    (((-(4 * Real.pi ^ 2 * κ * modeFreqSq k) * heatMultiplier κ s k : ℝ) : ℂ) *
      realFourierCoeff θ₀ k) • mFourier k x
  have hderiv_k : ∀ k : Fin d → ℤ, ∀ s ∈ Set.Ioi t₀, HasDerivAt (c k) (c' k s) s := fun k s _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ -(4 * Real.pi ^ 2 * κ * modeFreqSq k) * r)
        (-(4 * Real.pi ^ 2 * κ * modeFreqSq k)) s := by
      simpa using (hasDerivAt_id s).const_mul (-(4 * Real.pi ^ 2 * κ * modeFreqSq k))
    have h2 : HasDerivAt (fun r : ℝ ↦ heatMultiplier κ r k)
        (-(4 * Real.pi ^ 2 * κ * modeFreqSq k) * heatMultiplier κ s k) s := by
      simpa [heatMultiplier, mul_comm] using h1.exp
    have h3 : HasDerivAt (fun r : ℝ ↦ (heatMultiplier κ r k : ℂ))
        (((-(4 * Real.pi ^ 2 * κ * modeFreqSq k) * heatMultiplier κ s k : ℝ) : ℂ)) s :=
      h2.ofReal_comp
    simpa [c, c', smul_eq_mul, mul_assoc] using
      (h3.mul_const (realFourierCoeff θ₀ k)).mul_const (mFourier k x)
  let u : (Fin d → ℤ) → ℝ := fun k ↦
    (4 * Real.pi ^ 2 * κ * (d : ℝ)) *
      (‖k‖ ^ 2 * ‖(heatMultiplier κ t₀ k : ℂ) * realFourierCoeff θ₀ k‖)
  have hu_sum : Summable u :=
    (heatMultiplier_complex_summable hκ ht₀ θ₀ 2).mul_left _
  have hu_bd : ∀ k : Fin d → ℤ, ∀ s ∈ Set.Ioi t₀, ‖c' k s‖ ≤ u k := fun k s hs ↦ by
    have hmf_le : modeFreqSq k ≤ (d : ℝ) * ‖k‖ ^ 2 := by
      have hcard : (Finset.univ : Finset (Fin d)).card = d := Fintype.card_fin d
      calc modeFreqSq k = ∑ i : Fin d, (k i : ℝ) ^ 2 := rfl
        _ ≤ ∑ _i : Fin d, ‖k‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hi : |(k i : ℝ)| ≤ ‖k‖ := by
              simpa [Int.norm_eq_abs] using norm_le_pi_norm k i
            rw [← sq_abs (k i : ℝ)]
            exact pow_le_pow_left₀ (abs_nonneg _) hi 2
        _ = (d : ℝ) * ‖k‖ ^ 2 := by simp [hcard]
    have hexp_le : heatMultiplier κ s k ≤ heatMultiplier κ t₀ k := by
      apply Real.exp_le_exp.mpr
      have hmf_nn := modeFreqSq_nonneg k
      have hs' : t₀ ≤ s := le_of_lt hs
      have hfac : 0 ≤ 4 * Real.pi ^ 2 * κ * modeFreqSq k := by positivity
      nlinarith
    simp only [c', u, norm_smul, norm_mul, norm_mFourier_apply, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg (heatMultiplier_pos κ s k).le,
      abs_of_nonneg (heatMultiplier_pos κ t₀ k).le,
      abs_of_nonneg (by have := modeFreqSq_nonneg k; positivity :
        0 ≤ 4 * Real.pi ^ 2 * κ * modeFreqSq k)]
    have h1 : 4 * Real.pi ^ 2 * κ * modeFreqSq k * heatMultiplier κ s k ≤
        4 * Real.pi ^ 2 * κ * ((d : ℝ) * ‖k‖ ^ 2) * heatMultiplier κ t₀ k := by
      have hpos : 0 ≤ 4 * Real.pi ^ 2 * κ := by positivity
      have hm1 : 4 * Real.pi ^ 2 * κ * modeFreqSq k ≤ 4 * Real.pi ^ 2 * κ * ((d : ℝ) * ‖k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hmf_le hpos
      exact mul_le_mul hm1 hexp_le (heatMultiplier_pos κ s k).le (by positivity)
    calc 4 * Real.pi ^ 2 * κ * modeFreqSq k * heatMultiplier κ s k * ‖realFourierCoeff θ₀ k‖
        ≤ 4 * Real.pi ^ 2 * κ * ((d : ℝ) * ‖k‖ ^ 2) * heatMultiplier κ t₀ k *
            ‖realFourierCoeff θ₀ k‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = 4 * Real.pi ^ 2 * κ * (d : ℝ) *
            (‖k‖ ^ 2 * (heatMultiplier κ t₀ k * ‖realFourierCoeff θ₀ k‖)) := by ring
  have hsum_t : Summable (fun k : Fin d → ℤ ↦ c k t) := by
    refine Summable.of_norm ?_
    simpa [c, norm_smul, norm_mFourier_apply] using heatMultiplier_complex_summable hκ ht θ₀ 0
  have ht_mem : t ∈ Set.Ioi t₀ := by change t / 2 < t; linarith
  have hdC := hasDerivAt_tsum_of_isPreconnected (g := c) (g' := c')
    hu_sum isOpen_Ioi isPreconnected_Ioi (fun k s hs ↦ hderiv_k k s hs)
    (fun k s hs ↦ hu_bd k s hs) ht_mem hsum_t ht_mem
  have hdR := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdC)
  have hval : (∑' k : Fin d → ℤ, c' k t).re = κ * laplacian (periodicHeatFlow κ θ₀ t) x := by
    have hsm := isSmoothTorus_periodicHeatFlow hκ ht θ₀
    have hlap_sm : IsSmoothTorus (⊤ : ℕ∞) (laplacian (periodicHeatFlow κ θ₀ t)) := by
      have heq : laplacian (periodicHeatFlow κ θ₀ t) ∘ mk =
          fun y : Fin d → ℝ ↦ ∑ i : Fin d,
            (coordPartialDeriv i (coordPartialDeriv i (periodicHeatFlow κ θ₀ t)) ∘ mk) y := by
        ext y; simp [laplacian_def]
      rw [isSmoothTorus_iff, heq]
      exact ContDiff.sum fun i _ ↦
        isSmoothTorus_iff.mp ((hsm.coordPartialDeriv i).coordPartialDeriv i)
    have hcoeff_lap : ∀ k : Fin d → ℤ,
        realFourierCoeff (laplacian (periodicHeatFlow κ θ₀ t)) k =
          (-(4 * Real.pi ^ 2 * modeFreqSq k : ℝ) : ℂ) *
            ((heatMultiplier κ t k : ℂ) * realFourierCoeff θ₀ k) := fun k ↦ by
      have hsum_f : realFourierCoeff (laplacian (periodicHeatFlow κ θ₀ t)) k =
          ∑ i : Fin d,
            realFourierCoeff
              (coordPartialDeriv i (coordPartialDeriv i (periodicHeatFlow κ θ₀ t))) k := by
        simp only [realFourierCoeff_def, laplacian_def, Complex.ofReal_sum, Finset.mul_sum]
        refine integral_finsetSum Finset.univ fun i _ ↦ ?_
        have hcont : Continuous (fun x : UnitAddTorus (Fin d) ↦ mFourier (-k) x *
            ((coordPartialDeriv i (coordPartialDeriv i (periodicHeatFlow κ θ₀ t)) x : ℝ) : ℂ)) :=
          (mFourier (-k)).continuous.mul (Complex.continuous_ofReal.comp
            ((hsm.coordPartialDeriv i).coordPartialDeriv i).continuous)
        exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [hsum_f]
      have hterm : ∀ i : Fin d,
          realFourierCoeff (coordPartialDeriv i (coordPartialDeriv i (periodicHeatFlow κ θ₀ t))) k =
            (-(4 * Real.pi ^ 2 * (k i : ℝ) ^ 2 : ℝ) : ℂ) *
              ((heatMultiplier κ t k : ℂ) * realFourierCoeff θ₀ k) := fun i ↦ by
        rw [realFourierCoeff_coordPartialDeriv (hsm.coordPartialDeriv i) i k,
          realFourierCoeff_coordPartialDeriv hsm i k,
          realFourierCoeff_periodicHeatFlow hκ ht θ₀ k]
        push_cast
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (4 * (Real.pi : ℂ) ^ 2 * (k i : ℂ) ^ 2 *
          (heatMultiplier κ t k : ℂ) * realFourierCoeff θ₀ k) * hI
      simp_rw [hterm, ← Finset.sum_mul, modeFreqSq, Finset.mul_sum]
      push_cast; simp only [Finset.sum_neg_distrib]
    let lapC : C(UnitAddTorus (Fin d), ℂ) :=
      ⟨fun z ↦ (laplacian (periodicHeatFlow κ θ₀ t) z : ℂ),
        Complex.continuous_ofReal.comp hlap_sm.continuous⟩
    have hlap_cd : ContDiff ℝ (d + 1 : ℕ)
        (fun y : Fin d → ℝ ↦ lapC fun i ↦ (y i : UnitAddCircle)) :=
      (Complex.ofRealCLM.contDiff.comp (isSmoothTorus_iff.mp hlap_sm)).of_le (by simp)
    have hlap_ser := TauCeti.UnitAddTorus.hasSum_mFourier_series_of_contDiff (f := lapC)
      (k := d + 1) (by simp) hlap_cd
    have hpt := (ContinuousMap.evalCLM ℂ x).hasSum hlap_ser
    have hlap_eq : (laplacian (periodicHeatFlow κ θ₀ t) x : ℂ) =
        ∑' k : Fin d → ℤ,
          ((-(4 * Real.pi ^ 2 * modeFreqSq k : ℝ) : ℂ) *
            ((heatMultiplier κ t k : ℂ) * realFourierCoeff θ₀ k)) • mFourier k x := by
      have h1 : lapC x = ∑' k : Fin d → ℤ, mFourierCoeff (⇑lapC) k • mFourier k x := by
        simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.coe_smul, Pi.smul_apply] using
          hpt.tsum_eq.symm
      change lapC x = _
      rw [h1]
      congr 1 with k
      exact congrArg (· • mFourier k x) (hcoeff_lap k)
    have hmul : ((κ * laplacian (periodicHeatFlow κ θ₀ t) x : ℝ) : ℂ) =
        ∑' k : Fin d → ℤ, c' k t := by
      rw [Complex.ofReal_mul, hlap_eq, ← tsum_mul_left]
      congr 1 with k
      simp only [c', smul_eq_mul]; push_cast; ring
    simpa only [Complex.ofReal_re] using (congrArg Complex.re hmul).symm
  simpa only [Function.comp_def, Complex.reCLM_apply, periodicHeatFlow, hval] using hdR

/-- Pure-heat `L²` displacement bound: for `κ > 0`, `δ > 0`, and `g ∈ L²(𝕋^d)`,
`‖e^{κ δ Δ} g - g‖_{L²}² ≤ ‖g‖_{L²}² - ‖e^{κ δ Δ} g‖_{L²}²`. -/
theorem l2NormSq_periodicHeatFlow_sub_le {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    {g : UnitAddTorus (Fin d) → ℝ} (hg : MemLp g 2 volume) :
    l2NormSq (fun x ↦ periodicHeatFlow κ g δ x - g x) ≤
      l2NormSq g - l2NormSq (periodicHeatFlow κ g δ) := by
  have hg_int : Integrable g volume := hg.integrable one_le_two
  have hh_sm := isSmoothTorus_periodicHeatFlow hκ hδ (θ₀ := g)
  have hh_lp : MemLp (periodicHeatFlow κ g δ) 2 volume := hh_sm.memLp 2
  have hh_int : Integrable (periodicHeatFlow κ g δ) volume := hh_lp.integrable one_le_two
  have hsub_lp : MemLp (fun x ↦ periodicHeatFlow κ g δ x - g x) 2 volume := hh_lp.sub hg
  rw [l2NormSq_eq_tsum_realFourierCoeff hsub_lp, l2NormSq_eq_tsum_realFourierCoeff hg,
    l2NormSq_eq_tsum_realFourierCoeff hh_lp]
  have hsumm_g := summable_sq_realFourierCoeff hg
  have hsumm_h := summable_sq_realFourierCoeff hh_lp
  rw [← hsumm_g.tsum_sub hsumm_h]
  refine (summable_sq_realFourierCoeff hsub_lp).tsum_le_tsum (fun k ↦ ?_) (hsumm_g.sub hsumm_h)
  rw [realFourierCoeff_sub hh_int hg_int k, realFourierCoeff_periodicHeatFlow hκ hδ g k]
  have h1 : (heatMultiplier κ δ k : ℂ) * realFourierCoeff g k - realFourierCoeff g k =
      ((heatMultiplier κ δ k - 1 : ℝ) : ℂ) * realFourierCoeff g k := by push_cast; ring
  rw [h1, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg (heatMultiplier_pos κ δ k).le, mul_pow, mul_pow, sq_abs]
  have hle1 : heatMultiplier κ δ k ≤ 1 := heatMultiplier_le_one hκ.le hδ.le k
  have hpos : 0 < heatMultiplier κ δ k := heatMultiplier_pos κ δ k
  have halg : (heatMultiplier κ δ k - 1) ^ 2 ≤ 1 - heatMultiplier κ δ k ^ 2 := by nlinarith
  have hnn : 0 ≤ ‖realFourierCoeff g k‖ ^ 2 := sq_nonneg _
  nlinarith

/-- High-frequency pure-heat dissipation lower bound on a pause of duration `δ > 0`. -/
theorem l2NormSq_sub_periodicHeatFlow_ge_high {κ δ K : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hK : 0 < K) (hcrit : 1 ≤ κ * δ * K ^ 2) (i : Fin d)
    {g : UnitAddTorus (Fin d) → ℝ} (hg : MemLp g 2 volume) :
    (1 - Real.exp (-(8 * Real.pi ^ 2))) *
        (∑' k : {k : Fin d → ℤ // K ≤ |(k i : ℝ)|}, ‖realFourierCoeff g k.1‖ ^ 2) ≤
      l2NormSq g - l2NormSq (periodicHeatFlow κ g δ) := by
  have hh_lp : MemLp (periodicHeatFlow κ g δ) 2 volume :=
    (isSmoothTorus_periodicHeatFlow hκ hδ (θ₀ := g)).memLp 2
  rw [l2NormSq_eq_tsum_realFourierCoeff hg, l2NormSq_eq_tsum_realFourierCoeff hh_lp]
  have hsumm_g := summable_sq_realFourierCoeff hg
  have hsumm_h := summable_sq_realFourierCoeff hh_lp
  rw [← hsumm_g.tsum_sub hsumm_h, ← tsum_mul_left]
  have hdiff_summ : Summable (fun k : Fin d → ℤ ↦
      ‖realFourierCoeff g k‖ ^ 2 - ‖realFourierCoeff (periodicHeatFlow κ g δ) k‖ ^ 2) :=
    hsumm_g.sub hsumm_h
  have hdiff_nn : ∀ k : Fin d → ℤ,
      0 ≤ ‖realFourierCoeff g k‖ ^ 2 - ‖realFourierCoeff (periodicHeatFlow κ g δ) k‖ ^ 2 := by
    intro k
    rw [realFourierCoeff_periodicHeatFlow hκ hδ g k, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (heatMultiplier_pos κ δ k).le, mul_pow]
    have hsq : heatMultiplier κ δ k ^ 2 ≤ 1 := by
      have hle1 := heatMultiplier_le_one hκ.le hδ.le k
      have hpos := (heatMultiplier_pos κ δ k).le
      nlinarith
    nlinarith [sq_nonneg ‖realFourierCoeff g k‖]
  have hsub_summ : Summable (fun k : {k : Fin d → ℤ // K ≤ |(k i : ℝ)|} ↦
      (1 - Real.exp (-(8 * Real.pi ^ 2))) * ‖realFourierCoeff g k.1‖ ^ 2) :=
    (hsumm_g.subtype _).mul_left _
  refine hsub_summ.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
    (fun k _ ↦ hdiff_nn k) (fun k ↦ ?_) hdiff_summ
  rw [realFourierCoeff_periodicHeatFlow hκ hδ g k.1, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (heatMultiplier_pos κ δ k.1).le, mul_pow]
  have hsq_eq : heatMultiplier κ δ k.1 ^ 2 =
      Real.exp (-(8 * Real.pi ^ 2 * κ * modeFreqSq k.1) * δ) := by
    rw [heatMultiplier, sq, ← Real.exp_add]; congr 1; ring
  rw [hsq_eq]
  have hKsq : K ^ 2 ≤ modeFreqSq k.1 := by
    have h1 : K ^ 2 ≤ (k.1 i : ℝ) ^ 2 := by
      rw [← sq_abs (k.1 i : ℝ)]; exact pow_le_pow_left₀ hK.le k.2 2
    exact h1.trans (modeFreqSq_ge_sq_coord k.1 i)
  have hexp_le : Real.exp (-(8 * Real.pi ^ 2 * κ * modeFreqSq k.1) * δ) ≤
      Real.exp (-(8 * Real.pi ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have h1 : 1 ≤ κ * δ * modeFreqSq k.1 :=
      hcrit.trans (mul_le_mul_of_nonneg_left hKsq (by positivity))
    nlinarith [sq_nonneg Real.pi]
  nlinarith [sq_nonneg ‖realFourierCoeff g k.1‖]

/-- Large-viscosity pure-heat dissipation lower bound on `[0, δ]` for `κ ≥ κ₀ > 0`. -/
theorem l2NormSq_sub_periodicHeatFlow_ge_nonconst {κ₀ κ δ : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ)
    (hδ : 0 < δ) {g : UnitAddTorus (Fin d) → ℝ} (hg : MemLp g 2 volume) :
    (1 - Real.exp (-(8 * Real.pi ^ 2 * κ₀ * δ))) *
        (∑' k : {k : Fin d → ℤ // k ≠ 0}, ‖realFourierCoeff g k.1‖ ^ 2) ≤
      l2NormSq g - l2NormSq (periodicHeatFlow κ g δ) := by
  have hκ_pos : 0 < κ := hκ₀.trans_le hκ
  have hh_lp : MemLp (periodicHeatFlow κ g δ) 2 volume :=
    (isSmoothTorus_periodicHeatFlow hκ_pos hδ (θ₀ := g)).memLp 2
  rw [l2NormSq_eq_tsum_realFourierCoeff hg, l2NormSq_eq_tsum_realFourierCoeff hh_lp]
  have hsumm_g := summable_sq_realFourierCoeff hg
  have hsumm_h := summable_sq_realFourierCoeff hh_lp
  rw [← hsumm_g.tsum_sub hsumm_h, ← tsum_mul_left]
  have hdiff_summ := hsumm_g.sub hsumm_h
  have hdiff_nn : ∀ k : Fin d → ℤ,
      0 ≤ ‖realFourierCoeff g k‖ ^ 2 - ‖realFourierCoeff (periodicHeatFlow κ g δ) k‖ ^ 2 := by
    intro k
    rw [realFourierCoeff_periodicHeatFlow hκ_pos hδ g k, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (heatMultiplier_pos κ δ k).le, mul_pow]
    have hsq : heatMultiplier κ δ k ^ 2 ≤ 1 := by
      have hle1 := heatMultiplier_le_one hκ_pos.le hδ.le k
      have hpos := (heatMultiplier_pos κ δ k).le
      nlinarith
    nlinarith [sq_nonneg ‖realFourierCoeff g k‖]
  have hsub_summ : Summable (fun k : {k : Fin d → ℤ // k ≠ 0} ↦
      (1 - Real.exp (-(8 * Real.pi ^ 2 * κ₀ * δ))) * ‖realFourierCoeff g k.1‖ ^ 2) :=
    (hsumm_g.subtype _).mul_left _
  refine hsub_summ.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
    (fun k _ ↦ hdiff_nn k) (fun k ↦ ?_) hdiff_summ
  rw [realFourierCoeff_periodicHeatFlow hκ_pos hδ g k.1, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (heatMultiplier_pos κ δ k.1).le, mul_pow]
  have hsq_eq : heatMultiplier κ δ k.1 ^ 2 =
      Real.exp (-(8 * Real.pi ^ 2 * κ * modeFreqSq k.1) * δ) := by
    rw [heatMultiplier, sq, ← Real.exp_add]; congr 1; ring
  rw [hsq_eq]
  have h1 : 1 ≤ modeFreqSq k.1 := one_le_modeFreqSq_of_ne_zero k.2
  have hexp_le : Real.exp (-(8 * Real.pi ^ 2 * κ * modeFreqSq k.1) * δ) ≤
      Real.exp (-(8 * Real.pi ^ 2 * κ₀ * δ)) := by
    apply Real.exp_le_exp.mpr
    have h2 : κ₀ ≤ κ * modeFreqSq k.1 := by nlinarith
    have h3 : κ₀ * δ ≤ κ * modeFreqSq k.1 * δ := mul_le_mul_of_nonneg_right h2 hδ.le
    nlinarith [sq_nonneg Real.pi]
  nlinarith [sq_nonneg ‖realFourierCoeff g k.1‖]

/-- `L²` contraction of the periodic heat flow. -/
theorem l2NormSq_periodicHeatFlow_le {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    {g : UnitAddTorus (Fin d) → ℝ} (hg : MemLp g 2 volume) :
    l2NormSq (periodicHeatFlow κ g t) ≤ l2NormSq g := by
  have hsub := l2NormSq_periodicHeatFlow_sub_le hκ ht hg
  have hnn : 0 ≤ l2NormSq (fun x ↦ periodicHeatFlow κ g t x - g x) := l2NormSq_nonneg _
  linarith

/-- Strong `L²` continuity at `t = 0⁺` for the periodic heat flow. -/
theorem tendsto_l2NormSq_periodicHeatFlow_sub_zero {κ : ℝ} (hκ : 0 < κ)
    {g : UnitAddTorus (Fin d) → ℝ} (hg : MemLp g 2 volume) :
    Tendsto (fun t : ℝ ↦ l2NormSq (fun x ↦ periodicHeatFlow κ g t x - g x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hg_int : Integrable g volume := hg.integrable one_le_two
  have hsumm := summable_sq_realFourierCoeff hg
  let f : ℝ → (Fin d → ℤ) → ℝ := fun t k ↦
    (heatMultiplier κ t k - 1) ^ 2 * ‖realFourierCoeff g k‖ ^ 2
  have heq : ∀ t > 0, l2NormSq (fun x ↦ periodicHeatFlow κ g t x - g x) = ∑' k, f t k := by
    intro t ht
    have hh_lp : MemLp (periodicHeatFlow κ g t) 2 volume :=
      (isSmoothTorus_periodicHeatFlow hκ ht g).memLp 2
    have hh_int : Integrable (periodicHeatFlow κ g t) volume := hh_lp.integrable one_le_two
    change l2NormSq (periodicHeatFlow κ g t - g) = ∑' k, f t k
    rw [l2NormSq_eq_tsum_realFourierCoeff (hh_lp.sub hg)]
    congr 1 with k
    change ‖realFourierCoeff (fun x ↦ periodicHeatFlow κ g t x - g x) k‖ ^ 2 = f t k
    rw [realFourierCoeff_sub hh_int hg_int k, realFourierCoeff_periodicHeatFlow hκ ht g k]
    have h1 : (heatMultiplier κ t k : ℂ) * realFourierCoeff g k - realFourierCoeff g k =
        ((heatMultiplier κ t k - 1 : ℝ) : ℂ) * realFourierCoeff g k := by push_cast; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have htend : Tendsto (fun t : ℝ ↦ ∑' k, f t k) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑' _ : Fin d → ℤ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hsumm (fun k ↦ ?_) ?_
    · have hmul : Tendsto (fun t : ℝ ↦ heatMultiplier κ t k) (nhdsWithin 0 (Set.Ioi 0))
          (nhds 1) := by
        have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-(4 * Real.pi ^ 2 * κ * modeFreqSq k) * t))
            (nhds 0) (nhds (Real.exp (-(4 * Real.pi ^ 2 * κ * modeFreqSq k) * 0))) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
        simpa [heatMultiplier] using h0.mono_left nhdsWithin_le_nhds
      have hsq : Tendsto (fun t : ℝ ↦ (heatMultiplier κ t k - 1) ^ 2 * ‖realFourierCoeff g k‖ ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - 1) ^ 2 * ‖realFourierCoeff g k‖ ^ 2)) :=
        ((hmul.sub tendsto_const_nhds).pow 2).mul_const _
      simpa [f] using hsq
    · filter_upwards [self_mem_nhdsWithin] with t ht k
      have hle1 : heatMultiplier κ t k ≤ 1 := heatMultiplier_le_one hκ.le ht.le k
      have hpos : 0 < heatMultiplier κ t k := heatMultiplier_pos κ t k
      have hsq_le : (heatMultiplier κ t k - 1) ^ 2 ≤ 1 := by nlinarith
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) hsq_le
  rw [tsum_zero] at htend
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using (heq t ht).symm

/-- Joint continuity of `periodicHeatFlow κ θ₀` on `(0, ∞) × 𝕋^d`. -/
theorem continuousOn_periodicHeatFlow {κ : ℝ} (hκ : 0 < κ) (θ₀ : UnitAddTorus (Fin d) → ℝ) :
    ContinuousOn (Function.uncurry (periodicHeatFlow κ θ₀))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  have ht₀' : 0 < t₀ := ht₀
  let δ : ℝ := t₀ / 2
  have hδ : 0 < δ := half_pos ht₀'
  let S : Set (ℝ × UnitAddTorus (Fin d)) := Set.Ici δ ×ˢ Set.univ
  have hS_nhds : S ∈ nhdsWithin (t₀, x₀) (Set.Ioi 0 ×ˢ Set.univ) := by
    have hmem : Set.Ioi δ ×ˢ (Set.univ : Set (UnitAddTorus (Fin d))) ∈ nhds (t₀, x₀) :=
      (isOpen_Ioi.prod isOpen_univ).mem_nhds
        ⟨Set.mem_Ioi.mpr (by dsimp [δ]; linarith), Set.mem_univ _⟩
    exact nhdsWithin_le_nhds (Filter.mem_of_superset hmem fun p hp ↦ ⟨hp.1.le, hp.2⟩)
  have hcontS : ContinuousOn (Function.uncurry (periodicHeatFlow κ θ₀)) S := by
    let term : (Fin d → ℤ) → ℝ × UnitAddTorus (Fin d) → ℂ := fun k p ↦
      ((heatMultiplier κ p.1 k : ℂ) * realFourierCoeff θ₀ k) • mFourier k p.2
    have hsumC : ContinuousOn (fun p : ℝ × UnitAddTorus (Fin d) ↦ ∑' k, term k p) S := by
      have hbound : Summable (fun k : Fin d → ℤ ↦
          heatMultiplier κ δ k * ‖realFourierCoeff θ₀ k‖) := by
        simpa [pow_zero, one_mul, abs_of_pos (heatMultiplier_pos κ δ _)] using
          heatMultiplier_complex_summable hκ hδ θ₀ 0
      refine continuousOn_tsum (fun k ↦ ?_) hbound fun k p hp ↦ ?_
      · have h1 : Continuous (fun p : ℝ × UnitAddTorus (Fin d) ↦
            (heatMultiplier κ p.1 k : ℂ)) :=
          Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp (continuous_const.mul continuous_fst))
        exact ((h1.mul continuous_const).smul
          ((mFourier k).continuous.comp continuous_snd)).continuousOn
      · simp only [term, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (heatMultiplier_pos κ p.1 k).le, norm_mFourier_apply, mul_one]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        apply Real.exp_le_exp.mpr
        have hfreq : 0 ≤ 4 * Real.pi ^ 2 * κ * modeFreqSq k :=
          mul_nonneg (by positivity) (modeFreqSq_nonneg k)
        have hp1 : δ ≤ p.1 := hp.1
        nlinarith
    exact Complex.continuous_re.comp_continuousOn hsumC
  exact (hcontS (t₀, x₀) ⟨Set.mem_Ici.mpr (by dsimp [δ]; linarith), Set.mem_univ _⟩).mono_left
    (nhdsWithin_le_iff.mpr hS_nhds)

/-- Joint continuity of `coordPartialDeriv i (periodicHeatFlow κ θ₀ t) x` on `(0, ∞) × 𝕋^d`. -/
theorem continuousOn_coordPartialDeriv_periodicHeatFlow {κ : ℝ} (hκ : 0 < κ)
    (θ₀ : UnitAddTorus (Fin d) → ℝ) (i : Fin d) :
    ContinuousOn (Function.uncurry fun t x ↦ coordPartialDeriv i (periodicHeatFlow κ θ₀ t) x)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  have ht₀' : 0 < t₀ := ht₀
  let δ : ℝ := t₀ / 2
  have hδ : 0 < δ := half_pos ht₀'
  let S : Set (ℝ × UnitAddTorus (Fin d)) := Set.Ici δ ×ˢ Set.univ
  have hS_nhds : S ∈ nhdsWithin (t₀, x₀) (Set.Ioi 0 ×ˢ Set.univ) := by
    have hmem : Set.Ioi δ ×ˢ (Set.univ : Set (UnitAddTorus (Fin d))) ∈ nhds (t₀, x₀) :=
      (isOpen_Ioi.prod isOpen_univ).mem_nhds
        ⟨Set.mem_Ioi.mpr (by dsimp [δ]; linarith), Set.mem_univ _⟩
    exact nhdsWithin_le_nhds (Filter.mem_of_superset hmem fun p hp ↦ ⟨hp.1.le, hp.2⟩)
  let term : (Fin d → ℤ) → ℝ × UnitAddTorus (Fin d) → ℂ := fun k p ↦
    ((2 * Real.pi * (k i : ℝ) : ℝ) * Complex.I *
      ((heatMultiplier κ p.1 k : ℂ) * realFourierCoeff θ₀ k)) • mFourier k p.2
  have hsumC : ContinuousOn (fun p : ℝ × UnitAddTorus (Fin d) ↦ ∑' k, term k p) S := by
    have hbound : Summable (fun k : Fin d → ℤ ↦
        (2 * Real.pi) * (‖k‖ * (heatMultiplier κ δ k * ‖realFourierCoeff θ₀ k‖))) := by
      have hs1 := (heatMultiplier_complex_summable hκ hδ θ₀ 1).mul_left (2 * Real.pi)
      refine hs1.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity)
        (mul_nonneg (norm_nonneg _)
          (mul_nonneg (heatMultiplier_pos κ δ k).le (norm_nonneg _)))) fun k ↦ ?_
      simp only [pow_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (heatMultiplier_pos κ δ k).le, le_refl]
    refine continuousOn_tsum (fun k ↦ ?_) hbound fun k p hp ↦ ?_
    · have h1 : Continuous (fun p : ℝ × UnitAddTorus (Fin d) ↦
          (heatMultiplier κ p.1 k : ℂ)) :=
        Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_fst))
      exact ((continuous_const.mul (h1.mul continuous_const)).smul
        ((mFourier k).continuous.comp continuous_snd)).continuousOn
    · simp only [term, smul_eq_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (heatMultiplier_pos κ p.1 k).le, norm_mFourier_apply]
      have hki : |(k i : ℝ)| ≤ ‖k‖ := by
        have hle : ‖k i‖ ≤ ‖k‖ := norm_le_pi_norm k i
        have hki_norm : ‖k i‖ = |(k i : ℝ)| := by simp [Int.norm_eq_abs]
        linarith
      have hexp : heatMultiplier κ p.1 k ≤ heatMultiplier κ δ k := by
        apply Real.exp_le_exp.mpr
        have hfreq : 0 ≤ 4 * Real.pi ^ 2 * κ * modeFreqSq k :=
          mul_nonneg (by positivity) (modeFreqSq_nonneg k)
        have hp1 : δ ≤ p.1 := hp.1
        nlinarith
      have hnorm2 : ‖(2 : ℝ)‖ = 2 := Real.norm_of_nonneg (by positivity)
      have hnormpi : ‖Real.pi‖ = Real.pi := Real.norm_of_nonneg Real.pi_pos.le
      have hnormk : ‖(k i : ℝ)‖ = |(k i : ℝ)| := Real.norm_eq_abs _
      have hnn : 0 ≤ heatMultiplier κ p.1 k * ‖realFourierCoeff θ₀ k‖ :=
        mul_nonneg (heatMultiplier_pos κ p.1 k).le (norm_nonneg _)
      rw [hnorm2, hnormpi, hnormk]
      calc 2 * Real.pi * |(k i : ℝ)| * (heatMultiplier κ p.1 k * ‖realFourierCoeff θ₀ k‖)
          ≤ 2 * Real.pi * ‖k‖ * (heatMultiplier κ δ k * ‖realFourierCoeff θ₀ k‖) := by gcongr
        _ = 2 * Real.pi * (‖k‖ * (heatMultiplier κ δ k * ‖realFourierCoeff θ₀ k‖)) := by ring
  have hval : ∀ p ∈ S,
      coordPartialDeriv i (periodicHeatFlow κ θ₀ p.1) p.2 = (∑' k, term k p).re := by
    intro ⟨t, x⟩ ⟨htδ, _⟩
    have ht : 0 < t := hδ.trans_le htδ
    have hsm := isSmoothTorus_periodicHeatFlow hκ ht θ₀
    have hdsm := hsm.coordPartialDeriv i
    let fC : C(UnitAddTorus (Fin d), ℂ) :=
      ⟨fun z ↦ (coordPartialDeriv i (periodicHeatFlow κ θ₀ t) z : ℂ),
        Complex.continuous_ofReal.comp hdsm.continuous⟩
    have hcdC : ContDiff ℝ (d + 1 : ℕ)
        (fun y : Fin d → ℝ ↦ fC fun j ↦ (y j : UnitAddCircle)) :=
      (Complex.ofRealCLM.contDiff.comp (isSmoothTorus_iff.mp hdsm)).of_le (by simp)
    have hseries := TauCeti.UnitAddTorus.hasSum_mFourier_series_of_contDiff (f := fC)
      (k := d + 1) (by simp) hcdC
    have hpt := (ContinuousMap.evalCLM ℂ x).hasSum hseries
    have h1 : fC x = ∑' k : Fin d → ℤ, mFourierCoeff (⇑fC) k • mFourier k x := by
      simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.coe_smul, Pi.smul_apply] using
        hpt.tsum_eq.symm
    have h2 : fC x = ∑' k : Fin d → ℤ, term k (t, x) := by
      rw [h1]
      congr 1 with k
      have hc : mFourierCoeff (⇑fC) k =
          realFourierCoeff (coordPartialDeriv i (periodicHeatFlow κ θ₀ t)) k := rfl
      rw [hc, realFourierCoeff_coordPartialDeriv hsm i k,
        realFourierCoeff_periodicHeatFlow hκ ht θ₀ k]
    simpa [fC] using (congrArg Complex.re h2)
  have hcontS : ContinuousOn
      (Function.uncurry fun t x ↦ coordPartialDeriv i (periodicHeatFlow κ θ₀ t) x) S :=
    (Complex.continuous_re.comp_continuousOn hsumC).congr hval
  exact (hcontS (t₀, x₀) ⟨Set.mem_Ici.mpr (by dsimp [δ]; linarith), Set.mem_univ _⟩).mono_left
    (nhdsWithin_le_iff.mpr hS_nhds)

/-- Spectral Dirichlet energy formula for the periodic heat flow. -/
theorem dirichletEnergy_periodicHeatFlow_eq {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    (θ₀ : UnitAddTorus (Fin d) → ℝ) :
    dirichletEnergy (periodicHeatFlow κ θ₀ t) =
      ∑' k : Fin d → ℤ,
        (4 * Real.pi ^ 2 * modeFreqSq k) * (heatMultiplier κ t k) ^ 2 *
          ‖realFourierCoeff θ₀ k‖ ^ 2 := by
  rw [dirichletEnergy_eq_tsum_realFourierCoeff (isSmoothTorus_periodicHeatFlow hκ ht θ₀)]
  congr 1 with k
  rw [realFourierCoeff_periodicHeatFlow hκ ht θ₀ k, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (heatMultiplier_pos κ t k).le, mul_pow]
  ring

/-- Exact `L²` energy balance and `L²(0, T₀; H¹)` integrability for `periodicHeatFlow`. -/
theorem periodicHeatFlow_energy_identity {κ T₀ : ℝ} (hκ : 0 < κ) (hT₀ : 0 < T₀)
    {θ₀ : UnitAddTorus (Fin d) → ℝ} (hθ₀ : MemLp θ₀ 2 volume) :
    IntegrableOn (fun s : ℝ ↦ dirichletEnergy (periodicHeatFlow κ θ₀ s)) (Set.Ioc 0 T₀) volume ∧
      l2NormSq (periodicHeatFlow κ θ₀ T₀) +
        2 * κ * (∫ s in (0 : ℝ)..T₀, dirichletEnergy (periodicHeatFlow κ θ₀ s)) =
      l2NormSq θ₀ := by
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 T₀)
  let g : (Fin d → ℤ) → ℝ → ℝ := fun k s ↦
    (4 * Real.pi ^ 2 * modeFreqSq k) * (heatMultiplier κ s k) ^ 2 * ‖realFourierCoeff θ₀ k‖ ^ 2
  have hg_nn : ∀ k s, 0 ≤ g k s := fun k s ↦
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (modeFreqSq_nonneg k)) (sq_nonneg _))
      (sq_nonneg _)
  have hg_meas : ∀ k, Measurable (fun s ↦ ENNReal.ofReal (g k s)) := fun k ↦
    ENNReal.measurable_ofReal.comp <|
      ((continuous_const.mul ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).pow 2)).mul continuous_const).measurable
  have hterm_int : ∀ k : Fin d → ℤ,
      ∫⁻ s, ENNReal.ofReal (g k s) ∂μI =
        ENNReal.ofReal (((1 - (heatMultiplier κ T₀ k) ^ 2) / (2 * κ)) *
          ‖realFourierCoeff θ₀ k‖ ^ 2) := by
    intro k
    have hg_cont : Continuous (g k) :=
      (continuous_const.mul ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).pow 2)).mul continuous_const
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (Eventually.of_forall fun s ↦ hg_nn k s)]
    congr 1
    rw [← intervalIntegral.integral_of_le hT₀.le]
    by_cases hk : k = 0
    · subst hk
      simp [g, modeFreqSq, heatMultiplier]
    · have hfreq : 0 < modeFreqSq k := by linarith [one_le_modeFreqSq_of_ne_zero hk]
      let a : ℝ := 8 * Real.pi ^ 2 * κ * modeFreqSq k
      have ha : 0 < a := by positivity
      let F : ℝ → ℝ := fun s ↦
        (-(1 / (2 * κ)) * Real.exp (-a * s)) * ‖realFourierCoeff θ₀ k‖ ^ 2
      have hF : ∀ s ∈ Set.uIcc 0 T₀, HasDerivAt F (g k s) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun t ↦ Real.exp (-a * t)) (Real.exp (-a * s) * (-a)) s := by
          simpa using ((hasDerivAt_id s).const_mul (-a)).exp
        have h2 : HasDerivAt F
            ((-(1 / (2 * κ)) * (Real.exp (-a * s) * (-a))) * ‖realFourierCoeff θ₀ k‖ ^ 2) s :=
          (h1.const_mul (-(1 / (2 * κ)))).mul_const _
        convert h2 using 1
        have hsq : (heatMultiplier κ s k) ^ 2 = Real.exp (-a * s) := by
          rw [heatMultiplier, sq, ← Real.exp_add]; congr 1; simp only [a]; ring
        simp only [g]
        rw [hsq]
        simp only [a]
        field_simp [hκ.ne']
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (hg_cont.intervalIntegrable 0 T₀)]
      have hsqT : (heatMultiplier κ T₀ k) ^ 2 = Real.exp (-a * T₀) := by
        rw [heatMultiplier, sq, ← Real.exp_add]; congr 1; simp only [a]; ring
      rw [hsqT]
      simp only [F, mul_zero, Real.exp_zero]
      ring
  have hhh_lp : MemLp (periodicHeatFlow κ θ₀ T₀) 2 volume :=
    (isSmoothTorus_periodicHeatFlow hκ hT₀ θ₀).memLp 2
  have hdiff_nn : ∀ k : Fin d → ℤ,
      0 ≤ ((1 - (heatMultiplier κ T₀ k) ^ 2) / (2 * κ)) * ‖realFourierCoeff θ₀ k‖ ^ 2 := by
    intro k
    have hle1 := heatMultiplier_le_one hκ.le hT₀.le k
    have hpos := (heatMultiplier_pos κ T₀ k).le
    have h1 : 0 ≤ 1 - (heatMultiplier κ T₀ k) ^ 2 := by nlinarith
    exact mul_nonneg (div_nonneg h1 (by positivity)) (sq_nonneg _)
  have hdiff_summ : Summable (fun k : Fin d → ℤ ↦
      ((1 - (heatMultiplier κ T₀ k) ^ 2) / (2 * κ)) * ‖realFourierCoeff θ₀ k‖ ^ 2) := by
    refine ((summable_sq_realFourierCoeff hθ₀).mul_left (1 / (2 * κ))).of_nonneg_of_le
      hdiff_nn fun k ↦ ?_
    have hsq_nn : 0 ≤ (heatMultiplier κ T₀ k) ^ 2 := sq_nonneg _
    have h1 : (1 - (heatMultiplier κ T₀ k) ^ 2) / (2 * κ) ≤ 1 / (2 * κ) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hdiff_tsum : (∑' k : Fin d → ℤ,
      ((1 - (heatMultiplier κ T₀ k) ^ 2) / (2 * κ)) * ‖realFourierCoeff θ₀ k‖ ^ 2) =
      (l2NormSq θ₀ - l2NormSq (periodicHeatFlow κ θ₀ T₀)) / (2 * κ) := by
    rw [l2NormSq_eq_tsum_realFourierCoeff hθ₀, l2NormSq_eq_tsum_realFourierCoeff hhh_lp,
      ← (summable_sq_realFourierCoeff hθ₀).tsum_sub (summable_sq_realFourierCoeff hhh_lp),
      ← tsum_div_const]
    congr 1 with k
    rw [realFourierCoeff_periodicHeatFlow hκ hT₀ θ₀ k, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (heatMultiplier_pos κ T₀ k).le, mul_pow]
    ring
  have hlint : ∫⁻ s, ENNReal.ofReal (dirichletEnergy (periodicHeatFlow κ θ₀ s)) ∂μI =
      ENNReal.ofReal ((l2NormSq θ₀ - l2NormSq (periodicHeatFlow κ θ₀ T₀)) / (2 * κ)) := by
    have hae_eq : ∀ᵐ s ∂μI,
        ENNReal.ofReal (dirichletEnergy (periodicHeatFlow κ θ₀ s)) =
          ∑' k : Fin d → ℤ, ENNReal.ofReal (g k s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [dirichletEnergy_periodicHeatFlow_eq hκ hs.1 θ₀]
      have hsumm_s : Summable (fun k ↦ g k s) := by
        have h2 := (heatMultiplier_complex_summable hκ hs.1 θ₀ 2).mul_left
          (4 * Real.pi ^ 2 * (d : ℝ) * (∫ x, |θ₀ x|))
        refine h2.of_nonneg_of_le (fun k ↦ hg_nn k s) fun k ↦ ?_
        have hle1 : heatMultiplier κ s k ≤ 1 := heatMultiplier_le_one hκ.le hs.1.le k
        have hpos : 0 < heatMultiplier κ s k := heatMultiplier_pos κ s k
        have hfreq_le : modeFreqSq k ≤ (d : ℝ) * ‖k‖ ^ 2 := by
          rw [modeFreqSq]
          calc ∑ i : Fin d, (k i : ℝ) ^ 2
              ≤ ∑ _i : Fin d, ‖k‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                have hle : |(k i : ℝ)| ≤ ‖k‖ := by
                  have h1 : ‖k i‖ ≤ ‖k‖ := norm_le_pi_norm k i
                  have h2 : ‖k i‖ = |(k i : ℝ)| := by simp [Int.norm_eq_abs]
                  linarith
                rw [← sq_abs (k i : ℝ)]
                exact pow_le_pow_left₀ (abs_nonneg _) hle 2
            _ = (d : ℝ) * ‖k‖ ^ 2 := by simp
        have hc_le : ‖realFourierCoeff θ₀ k‖ ≤ ∫ x : UnitAddTorus (Fin d), |θ₀ x| :=
          norm_realFourierCoeff_le_integral_abs θ₀ k
        have hint_nn : 0 ≤ ∫ x : UnitAddTorus (Fin d), |θ₀ x| :=
          integral_nonneg fun _ ↦ abs_nonneg _
        have hsq_le : (heatMultiplier κ s k) ^ 2 ≤ heatMultiplier κ s k := by nlinarith
        have hnorm_c : ‖(heatMultiplier κ s k : ℂ) * realFourierCoeff θ₀ k‖ =
            heatMultiplier κ s k * ‖realFourierCoeff θ₀ k‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        rw [hnorm_c]
        calc g k s
            = (4 * Real.pi ^ 2 * modeFreqSq k) * (heatMultiplier κ s k) ^ 2 *
                (‖realFourierCoeff θ₀ k‖ * ‖realFourierCoeff θ₀ k‖) := by simp only [g, sq]
          _ ≤ (4 * Real.pi ^ 2 * ((d : ℝ) * ‖k‖ ^ 2)) * heatMultiplier κ s k *
                ((∫ x, |θ₀ x|) * ‖realFourierCoeff θ₀ k‖) := by gcongr
          _ = 4 * Real.pi ^ 2 * (d : ℝ) * (∫ x, |θ₀ x|) *
                (‖k‖ ^ 2 * (heatMultiplier κ s k * ‖realFourierCoeff θ₀ k‖)) := by ring
      exact ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hg_nn k s) hsumm_s
    rw [lintegral_congr_ae hae_eq, lintegral_tsum (fun k ↦ (hg_meas k).aemeasurable)]
    simp_rw [hterm_int]
    rw [← ENNReal.ofReal_tsum_of_nonneg hdiff_nn hdiff_summ, hdiff_tsum]
  have hmeas_E : AEStronglyMeasurable
      (fun s : ℝ ↦ dirichletEnergy (periodicHeatFlow κ θ₀ s)) μI := by
    have htsum_meas : Measurable (fun s : ℝ ↦ ∑' k : Fin d → ℤ, g k s) :=
      Measurable.tsum fun k ↦
        ((continuous_const.mul ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).pow 2)).mul continuous_const).measurable
    refine htsum_meas.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (dirichletEnergy_periodicHeatFlow_eq hκ hs.1 θ₀).symm
  have hint_E : IntegrableOn (fun s : ℝ ↦ dirichletEnergy (periodicHeatFlow κ θ₀ s))
      (Set.Ioc 0 T₀) volume := by
    refine ⟨hmeas_E, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ s, ‖dirichletEnergy (periodicHeatFlow κ θ₀ s)‖ₑ ∂μI) =
        ∫⁻ s, ENNReal.ofReal (dirichletEnergy (periodicHeatFlow κ θ₀ s)) ∂μI := by
      refine lintegral_congr fun s ↦ ?_
      rw [Real.eNorm_eq_ofReal (dirichletEnergy_nonneg _)]
    change (∫⁻ s, ‖dirichletEnergy (periodicHeatFlow κ θ₀ s)‖ₑ ∂μI) < ⊤
    rw [heq, hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_E, ?_⟩
  have heq_int : (∫ s in (0 : ℝ)..T₀, dirichletEnergy (periodicHeatFlow κ θ₀ s)) =
      (l2NormSq θ₀ - l2NormSq (periodicHeatFlow κ θ₀ T₀)) / (2 * κ) := by
    rw [intervalIntegral.integral_of_le hT₀.le]
    have hof := ofReal_integral_eq_lintegral_ofReal hint_E
      (Eventually.of_forall fun s ↦ dirichletEnergy_nonneg _)
    change ENNReal.ofReal (∫ s in Set.Ioc 0 T₀, dirichletEnergy (periodicHeatFlow κ θ₀ s)) =
      ∫⁻ s, ENNReal.ofReal (dirichletEnergy (periodicHeatFlow κ θ₀ s)) ∂μI at hof
    rw [hlint] at hof
    have hnn_rhs : 0 ≤ (l2NormSq θ₀ - l2NormSq (periodicHeatFlow κ θ₀ T₀)) / (2 * κ) :=
      div_nonneg (sub_nonneg.mpr (l2NormSq_periodicHeatFlow_le hκ hT₀ hθ₀)) (by positivity)
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ dirichletEnergy_nonneg _)
      hnn_rhs).mp hof
  rw [heq_int]
  field_simp [hκ.ne']
  ring

/-- Each spatial partial derivative of `periodicHeatFlow κ θ₀` belongs to `L²((0, T₀] × 𝕋^d)`. -/
theorem periodicHeatFlow_memLp_grad_spacetime {κ T₀ : ℝ} (hκ : 0 < κ) (hT₀ : 0 < T₀)
    {θ₀ : UnitAddTorus (Fin d) → ℝ} (hθ₀ : MemLp θ₀ 2 volume) (i : Fin d) :
    MemLp (Function.uncurry fun t x ↦ coordPartialDeriv i (periodicHeatFlow κ θ₀ t) x) 2
      ((volume.restrict (Set.Ioc 0 T₀)).prod volume) := by
  have hcont : ContinuousOn
      (Function.uncurry fun t x ↦ coordPartialDeriv i (periodicHeatFlow κ θ₀ t) x)
      (Set.Ioc 0 T₀ ×ˢ Set.univ) :=
    (continuousOn_coordPartialDeriv_periodicHeatFlow hκ θ₀ i).mono
      (Set.prod_mono Set.Ioc_subset_Ioi_self subset_rfl)
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun t x ↦ coordPartialDeriv i (periodicHeatFlow κ θ₀ t) x)
      ((volume.restrict (Set.Ioc 0 T₀)).prod volume) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure (UnitAddTorus (Fin d)))),
      Measure.prod_restrict]
    exact hcont.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
  rw [memLp_two_iff_integrable_sq hmeas]
  have hsq_meas : AEStronglyMeasurable
      (Function.uncurry fun t x ↦ (coordPartialDeriv i (periodicHeatFlow κ θ₀ t) x) ^ 2)
      ((volume.restrict (Set.Ioc 0 T₀)).prod volume) := hmeas.pow 2
  change Integrable
    (Function.uncurry fun t x ↦ (coordPartialDeriv i (periodicHeatFlow κ θ₀ t) x) ^ 2) _
  rw [integrable_prod_iff hsq_meas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (((isSmoothTorus_periodicHeatFlow hκ ht.1 θ₀).coordPartialDeriv i).continuous.pow 2)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · refine (periodicHeatFlow_energy_identity hκ hT₀ hθ₀).1.mono'
      hsq_meas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hsm := isSmoothTorus_periodicHeatFlow hκ ht.1 θ₀
    have hnn : ∀ x, 0 ≤ (coordPartialDeriv i (periodicHeatFlow κ θ₀ t) x) ^ 2 := fun _ ↦ sq_nonneg _
    have hnorm_eq : (∫ x : UnitAddTorus (Fin d),
        ‖(coordPartialDeriv i (periodicHeatFlow κ θ₀ t) x) ^ 2‖) =
        ∫ x : UnitAddTorus (Fin d), (coordPartialDeriv i (periodicHeatFlow κ θ₀ t) x) ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun x ↦ Real.norm_of_nonneg (hnn x))
    change ‖∫ x : UnitAddTorus (Fin d),
      ‖(coordPartialDeriv i (periodicHeatFlow κ θ₀ t) x) ^ 2‖‖ ≤
      dirichletEnergy (periodicHeatFlow κ θ₀ t)
    rw [hnorm_eq, Real.norm_of_nonneg (integral_nonneg hnn), dirichletEnergy_def]
    have hint_grad : Integrable (gradNormSq (periodicHeatFlow κ θ₀ t)) volume := by
      rw [show gradNormSq (periodicHeatFlow κ θ₀ t) =
          fun x ↦ ∑ j : Fin d, (coordPartialDeriv j (periodicHeatFlow κ θ₀ t) x) ^ 2 from
        funext fun _ ↦ gradNormSq_def _ _]
      exact integrable_finsetSum Finset.univ fun j _ ↦
        (((hsm.coordPartialDeriv j).continuous.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
    refine integral_mono
      ((((hsm.coordPartialDeriv i).continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)))
      hint_grad fun x ↦ ?_
    rw [gradNormSq_def]
    exact Finset.single_le_sum (f := fun j ↦ (coordPartialDeriv j (periodicHeatFlow κ θ₀ t) x) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)

end PaperLib.PassiveScalarTransport
