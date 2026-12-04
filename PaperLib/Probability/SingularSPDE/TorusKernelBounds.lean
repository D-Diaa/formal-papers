module

public import PaperLib.Probability.SingularSPDE.TorusBonyAlgebra

import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Periodic Littlewood–Paley Kernel Bounds, Bernstein–Hölder Estimates, and Spectral Support

Under standard Lean axioms, harmonic-analysis foundation for periodic Bony paraproducts and the
Gubinelli–Imkeller–Perkowski commutator on $\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$:

* Periodic quotient lift `torusQuot` from `EuclideanSpace ℝ (Fin d)` to `UnitAddTorus (Fin d)` and
  uniqueness of continuous periodic functions from their Fourier coefficients.
* Exact convolution representation of Littlewood–Paley blocks $\Delta_q$ on trigonometric
  polynomials via Schwartz Fourier inversion, yielding uniform $L^1$ multiplier bounds and
  weighted moment bounds $\int_{\mathbb{R}^d} \|y\|^\alpha |K_j(y)|\,\mathrm{d}y \lesssim
  2^{-j\alpha}$.
* Bernstein gradient difference bounds and uniform $\alpha$-Hölder estimates for partial sums
  $\sum_{k \in S} \Delta_k f$ ($0 < \alpha < 1$).
* Exact spectral-support vanishing lemmas for `lpSymbol` and products of band-limited periodic
  functions.

## Main declarations

* `ProbabilityTheory.torusQuot`, `ProbabilityTheory.eq_of_continuous_of_mFourierCoeff_eq`
* `ProbabilityTheory.HasFiniteFourierSupport`, `ProbabilityTheory.lpSchwartz`,
  `ProbabilityTheory.lpKernelL1Bound`, `ProbabilityTheory.lpKernelMomentBound`
* `ProbabilityTheory.torusLPBlock_ofFun_eq_integral`,
  `ProbabilityTheory.norm_torusLPBlock_ofFun_le`,
  `ProbabilityTheory.integral_rpow_mul_norm_fourierInv_lpSchwartz_le`
* `ProbabilityTheory.exists_holder_bound_sum_torusLPBlock`
* `ProbabilityTheory.lpSymbol_mul_eq_zero_of_two_le_abs_sub`,
  `ProbabilityTheory.sum_lpSymbol_eq_one_of_ne_zero`,
  `ProbabilityTheory.exists_add_eq_of_mFourierCoeff_mul_ne_zero`
-/

@[expose] public section

open Filter MeasureTheory Topology UnitAddTorus
open scoped ContDiff FourierTransform Real RealInnerProductSpace SchwartzMap

namespace ProbabilityTheory

section PeriodicLiftAndUniqueness

variable {d : ℕ}

/-- Canonical quotient map $\mathbb{R}^d \to \mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ on
`EuclideanSpace ℝ (Fin d)`. -/
def torusQuot (x : EuclideanSpace ℝ (Fin d)) : UnitAddTorus (Fin d) :=
  fun i ↦ (x.ofLp i : UnitAddCircle)

@[simp, grind =]
theorem torusQuot_apply (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    torusQuot x i = (x.ofLp i : UnitAddCircle) := rfl

theorem continuous_torusQuot : Continuous (torusQuot (d := d)) :=
  continuous_pi fun i ↦
    QuotientAddGroup.continuous_mk.comp ((EuclideanSpace.proj i).continuous)

theorem surjective_torusQuot : Function.Surjective (torusQuot (d := d)) := fun z ↦
  ⟨WithLp.toLp 2 (fun i ↦ (z i).out), funext fun i ↦ by simp [torusQuot]⟩

@[simp]
theorem torusQuot_add (x y : EuclideanSpace ℝ (Fin d)) :
    torusQuot (x + y) = torusQuot x + torusQuot y := by
  ext i; simp [torusQuot]

@[simp]
theorem torusQuot_sub (x y : EuclideanSpace ℝ (Fin d)) :
    torusQuot (x - y) = torusQuot x - torusQuot y := by
  ext i; simp [torusQuot]

@[simp]
theorem torusQuot_neg (x : EuclideanSpace ℝ (Fin d)) :
    torusQuot (-x) = -torusQuot x := by
  ext i; simp [torusQuot]

theorem mFourier_torusQuot (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    mFourier k (torusQuot x) = (𝐞 ⟪x, torusFreqVec k⟫ : ℂ) := by
  have hinner : ⟪x, torusFreqVec k⟫ = ∑ i : Fin d, x.ofLp i * (k i : ℝ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, torusFreqVec_apply, mul_comm]
  rw [hinner]
  change mFourier k (fun i ↦ (x.ofLp i : UnitAddCircle)) = _
  rw [TauCeti.UnitAddTorus.mFourier_coe_apply, Real.fourierChar_apply]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem mFourier_torusQuot_sub (k : Fin d → ℤ) (x y : EuclideanSpace ℝ (Fin d)) :
    mFourier k (torusQuot (x - y)) =
      mFourier k (torusQuot x) * (𝐞 (-⟪y, torusFreqVec k⟫) : ℂ) := by
  rw [mFourier_torusQuot, mFourier_torusQuot, inner_sub_left, sub_eq_add_neg,
    AddChar.map_add_eq_mul, Circle.coe_mul]

/-- Two continuous functions on $\mathbb{T}^d$ with identical Fourier coefficients coincide. -/
theorem eq_of_continuous_of_mFourierCoeff_eq {f g : UnitAddTorus (Fin d) → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ k : Fin d → ℤ, mFourierCoeff f k = mFourierCoeff g k) : f = g := by
  have hdiff : Continuous (f - g) := hf.sub hg
  have hcoeff0 : ∀ k : Fin d → ℤ, mFourierCoeff (f - g) k = 0 := fun k ↦ by
    have hfi : Integrable f volume := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hgi : Integrable g volume := hg.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hsub := congr_arg (fun w : TorusDistribution d ↦ w.val k)
      (TorusDistribution.ofFun_add hfi hgi.neg)
    have hneg : mFourierCoeff (-g) k = -mFourierCoeff g k := by
      have := congr_arg (fun w : TorusDistribution d ↦ w.val k)
        (TorusDistribution.ofFun_smul (-1 : ℂ) g)
      simpa using this
    rw [sub_eq_add_neg]
    simp only [TorusDistribution.ofFun_val, Submodule.coe_add, Pi.add_apply] at hsub
    rw [hsub, hneg, hfg k, add_neg_cancel]
  let μ : Measure (UnitAddTorus (Fin d)) := Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle
  have hμ : (volume : Measure (UnitAddTorus (Fin d))) = μ :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
  let hC : C(UnitAddTorus (Fin d), ℂ) := ⟨f - g, hdiff⟩
  let hL2 : Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ hC
  have hhas := UnitAddTorus.hasSum_sq_mFourierCoeff hL2
  have h0 : ∀ k : Fin d → ℤ, ‖mFourierCoeff hL2 k‖ ^ 2 = 0 := fun k ↦ by
    have h1 : mFourierCoeff hL2 k = mFourierCoeff hC k :=
      UnitAddTorus.mFourierCoeff_toLp (f := hC) k
    rw [h1]
    change ‖mFourierCoeff (f - g) k‖ ^ 2 = 0
    rw [hcoeff0 k, norm_zero, zero_pow two_ne_zero]
  simp_rw [h0] at hhas
  have hint0 : ∫ t : UnitAddTorus (Fin d), ‖hL2 t‖ ^ 2 ∂μ = 0 := hhas.unique hasSum_zero
  have hae_eq : (hL2 : UnitAddTorus (Fin d) → ℂ) =ᵐ[μ] (hC : UnitAddTorus (Fin d) → ℂ) :=
    ContinuousMap.coeFn_toLp μ hC
  have hint_sq0 : ∫ t : UnitAddTorus (Fin d), ‖(f - g) t‖ ^ 2 = 0 := by
    rw [hμ, ← hint0]
    refine integral_congr_ae (hae_eq.mono fun t ht ↦ ?_)
    change ‖hC t‖ ^ 2 = ‖hL2 t‖ ^ 2
    rw [← ht]
  have hint_sq : Integrable (fun t : UnitAddTorus (Fin d) ↦ ‖(f - g) t‖ ^ 2) volume :=
    (hdiff.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hae_sq0 : (fun t : UnitAddTorus (Fin d) ↦ ‖(f - g) t‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hint_sq0
  have hae0 : (f - g) =ᵐ[volume] (0 : UnitAddTorus (Fin d) → ℂ) :=
    hae_sq0.mono fun t ht ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp ht)
  have heq0 : f - g = 0 :=
    (Continuous.ae_eq_iff_eq (μ := (volume : Measure (UnitAddTorus (Fin d)))) hdiff
      continuous_const).mp hae0
  exact sub_eq_zero.mp heq0

end PeriodicLiftAndUniqueness

section FiniteFourierSupport

variable {d : ℕ}

/-- A continuous periodic function on $\mathbb{T}^d$ with finitely supported Fourier series
(i.e. a trigonometric polynomial). -/
def HasFiniteFourierSupport (F : UnitAddTorus (Fin d) → ℂ) : Prop :=
  Continuous F ∧ ∃ S : Finset (Fin d → ℤ), ∀ k ∉ S, mFourierCoeff F k = 0

@[simp, grind =]
theorem hasFiniteFourierSupport_iff (F : UnitAddTorus (Fin d) → ℂ) :
    HasFiniteFourierSupport F ↔
      Continuous F ∧ ∃ S : Finset (Fin d → ℤ), ∀ k ∉ S, mFourierCoeff F k = 0 := Iff.rfl

theorem HasFiniteFourierSupport.continuous {F : UnitAddTorus (Fin d) → ℂ}
    (hF : HasFiniteFourierSupport F) : Continuous F := hF.1

theorem HasFiniteFourierSupport.eq_sum {F : UnitAddTorus (Fin d) → ℂ}
    (hF : HasFiniteFourierSupport F) {S : Finset (Fin d → ℤ)}
    (hS : ∀ k ∉ S, mFourierCoeff F k = 0) (z : UnitAddTorus (Fin d)) :
    F z = ∑ k ∈ S, mFourierCoeff F k * mFourier k z := by
  have hsum : Summable (mFourierCoeff F) := summable_of_ne_finset_zero hS
  let FC : C(UnitAddTorus (Fin d), ℂ) := ⟨F, hF.1⟩
  have hs := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := FC) hsum z
  change FC z = _
  rw [← hs.tsum_eq, tsum_eq_sum (s := S) fun k hk ↦ by
    change mFourierCoeff F k • mFourier k z = 0
    simp [hS k hk]]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [FC, smul_eq_mul]

theorem HasFiniteFourierSupport.zero :
    HasFiniteFourierSupport (0 : UnitAddTorus (Fin d) → ℂ) :=
  ⟨continuous_const, ∅, fun k _ ↦ by
    simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]⟩

theorem HasFiniteFourierSupport.add {F G : UnitAddTorus (Fin d) → ℂ}
    (hF : HasFiniteFourierSupport F) (hG : HasFiniteFourierSupport G) :
    HasFiniteFourierSupport (F + G) := by
  classical
  rcases hF with ⟨hFc, S₁, hS₁⟩; rcases hG with ⟨hGc, S₂, hS₂⟩
  refine ⟨hFc.add hGc, S₁ ∪ S₂, fun k hk ↦ ?_⟩
  rw [Finset.mem_union, not_or] at hk
  have hadd := congr_arg (fun w : TorusDistribution d ↦ w.val k)
    (TorusDistribution.ofFun_add (hFc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hGc.integrable_of_hasCompactSupport (.of_compactSpace _)))
  simp only [TorusDistribution.ofFun_val, Submodule.coe_add, Pi.add_apply] at hadd
  rw [hadd, hS₁ k hk.1, hS₂ k hk.2, add_zero]

theorem HasFiniteFourierSupport.neg {F : UnitAddTorus (Fin d) → ℂ}
    (hF : HasFiniteFourierSupport F) : HasFiniteFourierSupport (-F) := by
  rcases hF with ⟨hFc, S, hS⟩
  refine ⟨hFc.neg, S, fun k hk ↦ ?_⟩
  have hsm := congr_arg (fun w : TorusDistribution d ↦ w.val k)
    (TorusDistribution.ofFun_smul (-1 : ℂ) F)
  simp only [neg_smul, one_smul, TorusDistribution.ofFun_val, Submodule.coe_neg,
    Pi.neg_apply] at hsm
  rw [hsm, hS k hk, neg_zero]

theorem HasFiniteFourierSupport.sub {F G : UnitAddTorus (Fin d) → ℂ}
    (hF : HasFiniteFourierSupport F) (hG : HasFiniteFourierSupport G) :
    HasFiniteFourierSupport (F - G) := by
  rw [sub_eq_add_neg]; exact hF.add hG.neg

theorem HasFiniteFourierSupport.finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → UnitAddTorus (Fin d) → ℂ} (hF : ∀ i ∈ s, HasFiniteFourierSupport (F i)) :
    HasFiniteFourierSupport (fun z ↦ ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using HasFiniteFourierSupport.zero (d := d)
  | insert a t ha ih =>
    have hstep : (fun z ↦ ∑ i ∈ insert a t, F i z) = F a + (fun z ↦ ∑ i ∈ t, F i z) := by
      ext z; simp [Finset.sum_insert ha]
    rw [hstep]
    exact (hF a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

theorem mFourierCoeff_mul_eq_sum {F G : UnitAddTorus (Fin d) → ℂ}
    (hF : HasFiniteFourierSupport F) (hG : HasFiniteFourierSupport G)
    {S₁ S₂ : Finset (Fin d → ℤ)}
    (hS₁ : ∀ k ∉ S₁, mFourierCoeff F k = 0) (hS₂ : ∀ k ∉ S₂, mFourierCoeff G k = 0)
    (k : Fin d → ℤ) :
    mFourierCoeff (F * G) k =
      ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, if k = k₁ + k₂ then mFourierCoeff F k₁ * mFourierCoeff G k₂ else 0 := by
  classical
  have hadd : ∀ (k₁ k₂ : Fin d → ℤ) (z : UnitAddTorus (Fin d)),
      mFourier (k₁ + k₂) z = mFourier k₁ z * mFourier k₂ z := fun k₁ k₂ z ↦ by
    simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun m _ ↦ by rw [fourier_add]
  have hFG : ∀ z : UnitAddTorus (Fin d),
      (F * G) z = ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂,
        (mFourierCoeff F k₁ * mFourierCoeff G k₂) * mFourier (k₁ + k₂) z := fun z ↦ by
    rw [Pi.mul_apply, hF.eq_sum hS₁ z, hG.eq_sum hS₂ z, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k₂ _ ↦ by rw [hadd]; ring
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hexp : (fun z : UnitAddTorus (Fin d) ↦ mFourier (-k) z • (F * G) z) =
      fun z ↦ ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂,
        (mFourierCoeff F k₁ * mFourierCoeff G k₂) * (mFourier (-k) z * mFourier (k₁ + k₂) z) :=
    funext fun z ↦ by
      rw [hFG z, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k₂ _ ↦ by ring
  have hint : ∀ k₁ k₂ : Fin d → ℤ,
      Integrable (fun z : UnitAddTorus (Fin d) ↦
        (mFourierCoeff F k₁ * mFourierCoeff G k₂) * (mFourier (-k) z * mFourier (k₁ + k₂) z))
        volume := fun k₁ k₂ ↦
    (((mFourier (-k)).continuous.mul (mFourier (k₁ + k₂)).continuous).const_mul _
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [hexp, integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hint k₁ k₂]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [integral_finsetSum _ fun k₂ _ ↦ hint k₁ k₂]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [integral_const_mul]
  have h1 : (∫ z : UnitAddTorus (Fin d), mFourier (-k) z * mFourier (k₁ + k₂) z) =
      if k = k₁ + k₂ then 1 else 0 := by
    have hm := TauCeti.UnitAddTorus.mFourierCoeff_mFourier (k₁ + k₂) k
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume] at hm
    simpa [smul_eq_mul, Pi.single_apply, eq_comm] using hm
  rw [h1]; split_ifs <;> simp

theorem HasFiniteFourierSupport.mul {F G : UnitAddTorus (Fin d) → ℂ}
    (hF : HasFiniteFourierSupport F) (hG : HasFiniteFourierSupport G) :
    HasFiniteFourierSupport (F * G) := by
  classical
  rcases hF with ⟨hFc, S₁, hS₁⟩; rcases hG with ⟨hGc, S₂, hS₂⟩
  refine ⟨hFc.mul hGc, (S₁ ×ˢ S₂).image (fun p ↦ p.1 + p.2), fun k hk ↦ ?_⟩
  rw [mFourierCoeff_mul_eq_sum ⟨hFc, S₁, hS₁⟩ ⟨hGc, S₂, hS₂⟩ hS₁ hS₂ k]
  refine Finset.sum_eq_zero fun k₁ hk₁ ↦ Finset.sum_eq_zero fun k₂ hk₂ ↦ ?_
  split_ifs with heq
  · exfalso; exact hk (Finset.mem_image.mpr ⟨(k₁, k₂), Finset.mem_product.mpr ⟨hk₁, hk₂⟩, heq.symm⟩)
  · rfl

/-- Convolution support law: any nonzero Fourier mode of `F * G` is the sum of nonzero Fourier
modes of `F` and `G`. -/
theorem exists_add_eq_of_mFourierCoeff_mul_ne_zero {F G : UnitAddTorus (Fin d) → ℂ}
    (hF : HasFiniteFourierSupport F) (hG : HasFiniteFourierSupport G) {k : Fin d → ℤ}
    (hk : mFourierCoeff (F * G) k ≠ 0) :
    ∃ k₁ k₂ : Fin d → ℤ, k = k₁ + k₂ ∧ mFourierCoeff F k₁ ≠ 0 ∧ mFourierCoeff G k₂ ≠ 0 := by
  rcases hF with ⟨hFc, S₁, hS₁⟩; rcases hG with ⟨hGc, S₂, hS₂⟩
  rw [mFourierCoeff_mul_eq_sum ⟨hFc, S₁, hS₁⟩ ⟨hGc, S₂, hS₂⟩ hS₁ hS₂ k] at hk
  obtain ⟨k₁, _, hk₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  obtain ⟨k₂, _, hk₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk₁
  by_cases heq : k = k₁ + k₂
  · simp only [heq, ↓reduceIte] at hk₂
    exact ⟨k₁, k₂, heq, left_ne_zero_of_mul hk₂, right_ne_zero_of_mul hk₂⟩
  · simp [heq] at hk₂

theorem hasFiniteFourierSupport_torusLPBlock {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (j : ℤ) (u : TorusDistribution d) :
    HasFiniteFourierSupport (torusLPBlock χ ϱ j u) :=
  ⟨continuous_torusLPBlock χ ϱ j u, torusFreqCube d j, fun k hk ↦ by
    rw [mFourierCoeff_torusLPBlock hLP j u k,
      lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP j hk, Complex.ofReal_zero,
      zero_mul]⟩

end FiniteFourierSupport

section SchwartzKernelsAndMultipliers

variable {d : ℕ}

/-- Complex Schwartz function from a real smooth compactly supported symbol on $\mathbb{R}^d$. -/
noncomputable def schwartzOfRealSmoothCompact {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (hcs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)

@[simp]
theorem schwartzOfRealSmoothCompact_apply {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) (ξ : EuclideanSpace ℝ (Fin d)) :
    schwartzOfRealSmoothCompact hf hcs ξ = (f ξ : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

theorem hasCompactSupport_of_tsupport_subset_ball {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {R : ℝ} (hsub : tsupport f ⊆ {ξ : EuclideanSpace ℝ (Fin d) | ‖ξ‖ ≤ R}) :
    HasCompactSupport f :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).of_isClosed_subset (isClosed_tsupport f)
    fun ξ hξ ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hξ

theorem hasCompactSupport_lpChi {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) : HasCompactSupport χ :=
  hasCompactSupport_of_tsupport_subset_ball hLP.2.2.1

theorem hasCompactSupport_lpRho {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) : HasCompactSupport ϱ :=
  hasCompactSupport_of_tsupport_subset_ball fun _ hξ ↦ (hLP.2.2.2.1 hξ).2

theorem hasCompactSupport_lpRho_scaled {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (j : ℤ) :
    HasCompactSupport (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ϱ (((2 : ℝ) ^ (-j)) • ξ)) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-j) := by positivity
  refine hasCompactSupport_of_tsupport_subset_ball (R := (8 / 3 : ℝ) * (2 : ℝ) ^ j)
    (closure_minimal (fun ξ hξ ↦ ?_) (isClosed_le continuous_norm continuous_const))
  have hmem := (hLP.2.2.2.1 (subset_tsupport ϱ hξ)).2
  rw [norm_smul, Real.norm_of_nonneg hpos.le, zpow_neg, inv_mul_le_iff₀ (by positivity)] at hmem
  simpa [mul_comm] using hmem

theorem contDiff_comp_const_smul {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g)
    (c : ℝ) : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ g (c • ξ)) :=
  hg.comp ((c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).contDiff)

/-- Dyadic Littlewood–Paley symbol $\phi_j$ packaged as a complex Schwartz function. -/
noncomputable def lpSchwartz {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (j : ℤ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  if j < -1 then 0
  else if j = -1 then schwartzOfRealSmoothCompact hLP.1 (hasCompactSupport_lpChi hLP)
  else schwartzOfRealSmoothCompact
    (contDiff_comp_const_smul hLP.2.1 ((2 : ℝ) ^ (-j)))
    (hasCompactSupport_lpRho_scaled hLP j)

@[simp]
theorem lpSchwartz_apply {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (j : ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    lpSchwartz hLP j ξ = (lpSymbol χ ϱ j ξ : ℂ) := by
  unfold lpSchwartz
  rcases lt_trichotomy j (-1) with hlt | rfl | hgt
  · simp [hlt, lpSymbol_of_lt_neg_one χ ϱ hlt]
  · simp [lpSymbol_neg_one]
  · have hj0 : 0 ≤ j := by omega
    have hnotlt : ¬ j < -1 := by omega
    have hne : j ≠ -1 := by omega
    simp [hnotlt, hne, lpSymbol_of_nonneg χ ϱ hj0]

/-- Single-mode convolution identity via Schwartz Fourier inversion. -/
private lemma integral_fourierInv_mul_mFourier (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y : EuclideanSpace ℝ (Fin d),
        (𝓕⁻ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) y * mFourier k (torusQuot (x - y)) =
      ψ (torusFreqVec k) * mFourier k (torusQuot x) := by
  let K : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := 𝓕⁻ ψ
  have hrew : (fun y : EuclideanSpace ℝ (Fin d) ↦
      K y * mFourier k (torusQuot (x - y))) =
      fun y ↦ mFourier k (torusQuot x) * (𝐞 (-⟪y, torusFreqVec k⟫) • K y) := funext fun y ↦ by
    rw [mFourier_torusQuot_sub, Circle.smul_def, smul_eq_mul]; ring
  change (∫ y : EuclideanSpace ℝ (Fin d), K y * mFourier k (torusQuot (x - y))) = _
  rw [hrew, integral_const_mul, ← Real.fourier_eq]
  have hF : 𝓕 (K : EuclideanSpace ℝ (Fin d) → ℂ) (torusFreqVec k) = ψ (torusFreqVec k) := by
    rw [← SchwartzMap.fourier_coe]
    exact congr_arg (fun f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ↦ f (torusFreqVec k))
      (FourierTransform.fourier_fourierInv_eq ψ)
  rw [hF, mul_comm]

/-- Exact convolution identity for any Schwartz Fourier multiplier on trigonometric polynomials. -/
theorem sum_schwartz_mul_mFourier_eq_integral (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ k ∈ S, ψ (torusFreqVec k) * c k * mFourier k (torusQuot x) =
      ∫ y : EuclideanSpace ℝ (Fin d), (𝓕⁻ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) y *
        (∑ k ∈ S, c k * mFourier k (torusQuot (x - y))) := by
  let K : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := 𝓕⁻ ψ
  have hint : ∀ k ∈ S, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      K y * (c k * mFourier k (torusQuot (x - y)))) volume :=
    fun k _ ↦ by
      have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
          K y * (c k * mFourier k (torusQuot (x - y))) :=
        K.continuous.mul (continuous_const.mul ((mFourier k).continuous.comp
          (continuous_torusQuot.comp (continuous_const.sub continuous_id))))
      refine (K.integrable.norm.const_mul ‖c k‖).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul, norm_mul, mFourier_torusQuot, Circle.norm_coe, mul_one, mul_comm]
  have hmul : (fun y : EuclideanSpace ℝ (Fin d) ↦
      K y * (∑ k ∈ S, c k * mFourier k (torusQuot (x - y)))) =
      fun y ↦ ∑ k ∈ S, K y * (c k * mFourier k (torusQuot (x - y))) :=
    funext fun y ↦ Finset.mul_sum _ _ _
  change _ = ∫ y : EuclideanSpace ℝ (Fin d),
    K y * (∑ k ∈ S, c k * mFourier k (torusQuot (x - y)))
  rw [hmul, integral_finsetSum S hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfac : (fun y : EuclideanSpace ℝ (Fin d) ↦
      K y * (c k * mFourier k (torusQuot (x - y)))) =
      fun y ↦ c k * (K y * mFourier k (torusQuot (x - y))) := funext fun y ↦ by ring
  rw [hfac, integral_const_mul, integral_fourierInv_mul_mFourier]; ring

/-- Convolution representation of $\Delta_q F$ for any trigonometric polynomial $F$ on
$\mathbb{T}^d$. -/
theorem torusLPBlock_ofFun_eq_integral {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (q : ℤ) {F : UnitAddTorus (Fin d) → ℂ}
    (hF : HasFiniteFourierSupport F) (x : EuclideanSpace ℝ (Fin d)) :
    torusLPBlock χ ϱ q (TorusDistribution.ofFun F) (torusQuot x) =
      ∫ y : EuclideanSpace ℝ (Fin d),
        (𝓕⁻ (lpSchwartz hLP q) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) y * F (torusQuot (x - y)) := by
  classical
  rcases hF with ⟨hFc, S, hS⟩
  let U : Finset (Fin d → ℤ) := torusFreqCube d q ∪ S
  have hS_U : ∀ k ∉ U, mFourierCoeff F k = 0 := fun k hk ↦
    hS k fun h ↦ hk (Finset.mem_union_right _ h)
  have hblk : torusLPBlock χ ϱ q (TorusDistribution.ofFun F) (torusQuot x) =
      ∑ k ∈ U, lpSchwartz hLP q (torusFreqVec k) * mFourierCoeff F k *
        mFourier k (torusQuot x) := by
    rw [torusLPBlock_def]
    refine (Finset.sum_subset Finset.subset_union_left fun k _ hk ↦ ?_).trans
      (Finset.sum_congr rfl fun k _ ↦ by simp [TorusDistribution.ofFun_val])
    rw [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP q hk]; simp
  rw [hblk, sum_schwartz_mul_mFourier_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [HasFiniteFourierSupport.eq_sum ⟨hFc, S, hS⟩ hS_U]

/-- Uniform $L^1$ bound constant for the Littlewood–Paley convolution kernels. -/
noncomputable def lpKernelL1Bound {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) : ℝ :=
  max (1 : ℝ) (max
    (∫ y : EuclideanSpace ℝ (Fin d),
      ‖(𝓕⁻ (lpSchwartz hLP (-1)) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) y‖)
    (∫ y : EuclideanSpace ℝ (Fin d),
      ‖(𝓕⁻ (lpSchwartz hLP 0) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) y‖))

theorem lpKernelL1Bound_pos {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) : 0 < lpKernelL1Bound hLP := by
  unfold lpKernelL1Bound
  exact lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) _)

theorem integral_norm_fourierInv_lpSchwartz_le {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {q : ℤ} (hq : -1 ≤ q) :
    ∫ y : EuclideanSpace ℝ (Fin d),
        ‖(𝓕⁻ (lpSchwartz hLP q) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) y‖ ≤
      lpKernelL1Bound hLP := by
  rcases eq_or_lt_of_le hq with rfl | hq0
  · exact (le_max_left _ _).trans (le_max_right (1 : ℝ) _)
  · have hq' : 0 ≤ q := by omega
    have hfun : (lpSchwartz hLP q : EuclideanSpace ℝ (Fin d) → ℂ) =
        fun ξ ↦ (lpSchwartz hLP 0 : EuclideanSpace ℝ (Fin d) → ℂ) (((2 : ℝ) ^ (-q)) • ξ) := by
      ext ξ; simp [lpSymbol_of_nonneg χ ϱ hq', lpSymbol_of_nonneg χ ϱ le_rfl]
    have hnorm : (∫ y : EuclideanSpace ℝ (Fin d),
          ‖(𝓕⁻ (lpSchwartz hLP q) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) y‖) =
        ∫ y : EuclideanSpace ℝ (Fin d),
          ‖(𝓕⁻ (lpSchwartz hLP 0) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) y‖ := by
      have h1 : ∀ y, (𝓕⁻ (lpSchwartz hLP q) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) y =
          𝓕⁻ (lpSchwartz hLP q : EuclideanSpace ℝ (Fin d) → ℂ) y := fun y ↦
        congr_fun (SchwartzMap.fourierInv_coe (lpSchwartz hLP q)) y
      have h2 : ∀ y, (𝓕⁻ (lpSchwartz hLP 0) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) y =
          𝓕⁻ (lpSchwartz hLP 0 : EuclideanSpace ℝ (Fin d) → ℂ) y := fun y ↦
        congr_fun (SchwartzMap.fourierInv_coe (lpSchwartz hLP 0)) y
      simp_rw [h1, h2, hfun]
      exact TauCeti.integral_norm_fourierInv_comp_smul _ (by positivity)
    rw [hnorm]
    exact (le_max_right _ _).trans (le_max_right (1 : ℝ) _)

/-- Uniform $L^\infty$ multiplier bound $\|\Delta_q F\|_\infty \le C_{\mathrm{LP}} \|F\|_\infty$
for trigonometric polynomials $F$ on $\mathbb{T}^d$. -/
theorem norm_torusLPBlock_ofFun_le {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {q : ℤ} (hq : -1 ≤ q) {F : UnitAddTorus (Fin d) → ℂ}
    (hF : HasFiniteFourierSupport F) {M : ℝ} (hM : 0 ≤ M) (hFM : ∀ z, ‖F z‖ ≤ M)
    (z : UnitAddTorus (Fin d)) :
    ‖torusLPBlock χ ϱ q (TorusDistribution.ofFun F) z‖ ≤ lpKernelL1Bound hLP * M := by
  obtain ⟨x, rfl⟩ := surjective_torusQuot z
  rw [torusLPBlock_ofFun_eq_integral hLP q hF x]
  let K : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := 𝓕⁻ (lpSchwartz hLP q)
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖K y‖ * M) volume :=
    K.integrable.norm.mul_const M
  change ‖∫ y : EuclideanSpace ℝ (Fin d), K y * F (torusQuot (x - y))‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint
    (Filter.Eventually.of_forall fun y ↦ ?_)).trans ?_
  · dsimp only; rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hFM _) (norm_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (integral_norm_fourierInv_lpSchwartz_le hLP hq) hM

/-- Integrability of $\|y\|^\alpha \|K(y)\|$ for a Schwartz kernel $K$ and $0 \le \alpha \le 1$. -/
theorem integrable_rpow_mul_norm_schwartz (K : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ α * ‖K y‖) volume := by
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖K y‖ + ‖y‖ * ‖K y‖) volume :=
    K.integrable.norm.add (by simpa [pow_one] using K.integrable_pow_mul volume 1)
  refine hdom.mono' (((continuous_norm.rpow_const fun _ ↦ Or.inr hα0).mul
      K.continuous.norm).aestronglyMeasurable) (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hr : ‖y‖ ^ α ≤ 1 + ‖y‖ := by
    rcases le_total ‖y‖ 1 with hy | hy
    · exact (Real.rpow_le_one (norm_nonneg y) hy hα0).trans (le_add_of_nonneg_right (norm_nonneg y))
    · exact ((Real.rpow_le_rpow_of_exponent_le hy hα1).trans_eq (Real.rpow_one ‖y‖)).trans
        (le_add_of_nonneg_left zero_le_one)
  nlinarith [norm_nonneg (K y)]

/-- Weighted moment constant $\max(1, \int \|y\|^\alpha |K_{-1}|, \int \|y\|^\alpha |K_0|)$. -/
noncomputable def lpKernelMomentBound {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (α : ℝ) : ℝ :=
  max (1 : ℝ) (max
    (∫ y : EuclideanSpace ℝ (Fin d),
      ‖y‖ ^ α * ‖(𝓕⁻ (lpSchwartz hLP (-1)) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) y‖)
    (∫ y : EuclideanSpace ℝ (Fin d),
      ‖y‖ ^ α * ‖(𝓕⁻ (lpSchwartz hLP 0) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) y‖))

theorem lpKernelMomentBound_pos {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (α : ℝ) : 0 < lpKernelMomentBound hLP α := by
  unfold lpKernelMomentBound
  exact lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) _)

/-- Weighted-moment scaling bound $\int_{\mathbb{R}^d} \|y\|^\alpha |K_j(y)|\,\mathrm{d}y \le
C_\alpha 2^{-j\alpha}$ for all $j \ge -1$ and $0 \le \alpha \le 1$. -/
theorem integral_rpow_mul_norm_fourierInv_lpSchwartz_le {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {α : ℝ} (hα0 : 0 ≤ α) {j : ℤ} (hj : -1 ≤ j) :
    ∫ y : EuclideanSpace ℝ (Fin d),
        ‖y‖ ^ α * ‖(𝓕⁻ (lpSchwartz hLP j) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) y‖ ≤
      lpKernelMomentBound hLP α * (2 : ℝ) ^ (-(j : ℝ) * α) := by
  rcases eq_or_lt_of_le hj with rfl | hj0
  · have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * α) := by
      rw [Int.cast_neg, Int.cast_one, neg_neg, one_mul]
      exact Real.one_le_rpow one_le_two hα0
    calc (∫ y : EuclideanSpace ℝ (Fin d),
            ‖y‖ ^ α * ‖(𝓕⁻ (lpSchwartz hLP (-1)) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) y‖)
        ≤ lpKernelMomentBound hLP α := (le_max_left _ _).trans (le_max_right (1 : ℝ) _)
      _ = lpKernelMomentBound hLP α * 1 := (mul_one _).symm
      _ ≤ lpKernelMomentBound hLP α * (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * α) :=
          mul_le_mul_of_nonneg_left hge1 (lpKernelMomentBound_pos hLP α).le
  · have hj' : 0 ≤ j := by omega
    set c : ℝ := (2 : ℝ) ^ j
    have hc : 0 < c := by positivity
    let Kj : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := 𝓕⁻ (lpSchwartz hLP j)
    let K0 : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := 𝓕⁻ (lpSchwartz hLP 0)
    have hfun : (lpSchwartz hLP j : EuclideanSpace ℝ (Fin d) → ℂ) =
        fun ξ ↦ (lpSchwartz hLP 0 : EuclideanSpace ℝ (Fin d) → ℂ) (c⁻¹ • ξ) := by
      ext ξ; simp [c, zpow_neg, lpSymbol_of_nonneg χ ϱ hj', lpSymbol_of_nonneg χ ϱ le_rfl]
    have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
        ‖y‖ ^ α * ‖Kj y‖ = (c ^ (-α) * c ^ d) * (‖c • y‖ ^ α * ‖K0 (c • y)‖) := by
      intro y
      have hKj : Kj y = (c ^ d : ℝ) • K0 (c • y) := by
        dsimp only [Kj, K0]
        rw [congr_fun (SchwartzMap.fourierInv_coe (lpSchwartz hLP j)) y, hfun,
          TauCeti.fourierInv_comp_smul, finrank_euclideanSpace_fin, inv_inv,
          abs_of_pos (by positivity), inv_pow, inv_inv,
          ← congr_fun (SchwartzMap.fourierInv_coe (lpSchwartz hLP 0)) (c • y)]
      rw [hKj, norm_smul, Real.norm_of_nonneg (by positivity), norm_smul,
        Real.norm_of_nonneg hc.le, Real.mul_rpow hc.le (norm_nonneg y)]
      have hcc : c ^ (-α) * c ^ α = 1 := by
        rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
      calc ‖y‖ ^ α * (c ^ d * ‖K0 (c • y)‖)
          = (c ^ (-α) * c ^ α) * ‖y‖ ^ α * (c ^ d * ‖K0 (c • y)‖) := by rw [hcc, one_mul]
        _ = (c ^ (-α) * c ^ d) * (c ^ α * ‖y‖ ^ α * ‖K0 (c • y)‖) := by ring
    change (∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ α * ‖Kj y‖) ≤ _
    simp_rw [hpt]
    rw [integral_const_mul,
      Measure.integral_comp_smul volume
        (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ α * ‖K0 w‖) c,
      finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (by positivity : 0 < (c ^ d)⁻¹),
      ← mul_assoc, mul_assoc (c ^ (-α)), mul_inv_cancel₀ (by positivity), mul_one]
    have hc_rpow : c ^ (-α) = (2 : ℝ) ^ (-(j : ℝ) * α) := by
      dsimp [c]; rw [← Real.rpow_intCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
    rw [hc_rpow, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right (1 : ℝ) _)) (by positivity)

end SchwartzKernelsAndMultipliers

section BernsteinAndHolder

variable {d : ℕ}

theorem hasCompactSupport_bernsteinCutoff (d : ℕ) :
    HasCompactSupport (fun ξ : EuclideanSpace ℝ (Fin d) ↦ canonicalLPChi d ((1 / 4 : ℝ) • ξ)) := by
  refine hasCompactSupport_of_tsupport_subset_ball (R := 5)
    (closure_minimal (fun ξ hξ ↦ ?_) (isClosed_le continuous_norm continuous_const))
  by_contra hgt
  change ¬ ‖ξ‖ ≤ 5 at hgt
  push Not at hgt
  exact hξ (canonicalLPChi_eq_zero_of_le_norm (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith))

/-- Smooth compactly supported cutoff equal to $1$ on the ball $\{\|\xi\| \le 8/3\}$. -/
noncomputable def bernsteinSchwartz (d : ℕ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  schwartzOfRealSmoothCompact
    (contDiff_comp_const_smul (isDyadicLPPartition_canonical d).1 (1 / 4 : ℝ))
    (hasCompactSupport_bernsteinCutoff d)

theorem bernsteinSchwartz_eq_one {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ ≤ 8 / 3) :
    bernsteinSchwartz d ξ = 1 := by
  simp only [bernsteinSchwartz, schwartzOfRealSmoothCompact_apply]
  rw [canonicalLPChi_eq_one_of_norm_le (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith), Complex.ofReal_one]

theorem hasCompactSupport_bernsteinCutoffScaled (d n : ℕ) :
    HasCompactSupport (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      canonicalLPChi d (((1 / 4 : ℝ) * ((2 : ℝ) ^ n)⁻¹) • ξ)) := by
  refine hasCompactSupport_of_tsupport_subset_ball (R := 5 * (2 : ℝ) ^ n)
    (closure_minimal (fun ξ hξ ↦ ?_) (isClosed_le continuous_norm continuous_const))
  by_contra hgt
  change ¬ ‖ξ‖ ≤ 5 * (2 : ℝ) ^ n at hgt
  push Not at hgt
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hnorm : (5 / 4 : ℝ) ≤ ‖((1 / 4 : ℝ) * ((2 : ℝ) ^ n)⁻¹) • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hmul : (1 / 4 : ℝ) * ((2 : ℝ) ^ n)⁻¹ * (5 * (2 : ℝ) ^ n) = 5 / 4 := by
      field_simp
    have hlt : 5 / 4 < (1 / 4 : ℝ) * ((2 : ℝ) ^ n)⁻¹ * ‖ξ‖ := by
      calc (5 / 4 : ℝ) = (1 / 4 : ℝ) * ((2 : ℝ) ^ n)⁻¹ * (5 * (2 : ℝ) ^ n) := hmul.symm
        _ < (1 / 4 : ℝ) * ((2 : ℝ) ^ n)⁻¹ * ‖ξ‖ :=
            mul_lt_mul_of_pos_left hgt (by positivity)
    linarith
  exact hξ (canonicalLPChi_eq_zero_of_le_norm hnorm)

/-- Dyadically rescaled Bernstein smooth compactly supported cutoff
$\xi \mapsto \tilde{\chi}(2^{-n}\xi)$ as a Schwartz function. -/
noncomputable def bernsteinSchwartzScaled (d n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  schwartzOfRealSmoothCompact
    (contDiff_comp_const_smul (isDyadicLPPartition_canonical d).1 ((1 / 4 : ℝ) * ((2 : ℝ) ^ n)⁻¹))
    (hasCompactSupport_bernsteinCutoffScaled d n)

theorem bernsteinSchwartzScaled_apply (d n : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    bernsteinSchwartzScaled d n ξ = bernsteinSchwartz d ((((2 : ℝ) ^ n)⁻¹ : ℝ) • ξ) := by
  simp only [bernsteinSchwartzScaled, bernsteinSchwartz, schwartzOfRealSmoothCompact_apply,
    smul_smul]

private lemma bernsteinSchwartzScaled_eq_one {d n : ℕ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ‖ξ‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ n) :
    bernsteinSchwartzScaled d n ξ = 1 := by
  rw [bernsteinSchwartzScaled_apply]
  refine bernsteinSchwartz_eq_one ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  linarith

/-- Translation difference $L^1$ bound for Schwartz functions via FTC and Fubini. -/
private lemma integral_norm_sub_schwartz_le (K : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ w : EuclideanSpace ℝ (Fin d), ‖K (w + v) - K w‖ ≤
      ‖v‖ * ∫ w : EuclideanSpace ℝ (Fin d),
        ‖fderiv ℝ (K : EuclideanSpace ℝ (Fin d) → ℂ) w‖ := by
  let dK : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) :=
    SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin d)) ℂ K
  have hdK_eq : ∀ w : EuclideanSpace ℝ (Fin d),
      dK w = fderiv ℝ (K : EuclideanSpace ℝ (Fin d) → ℂ) w := fun _ ↦ rfl
  have hdK_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖dK w‖) volume :=
    dK.integrable.norm
  have hpt : ∀ w : EuclideanSpace ℝ (Fin d),
      ‖K (w + v) - K w‖ ≤ ‖v‖ * ∫ t in Set.Ioc (0 : ℝ) 1, ‖dK (w + t • v)‖ := by
    intro w
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ K (w + s • v)) (dK (w + t • v) v) t := fun t _ ↦ by
      have hf : HasFDerivAt (K : EuclideanSpace ℝ (Fin d) → ℂ) (dK (w + t • v)) (w + t • v) :=
        (K.smooth 1).differentiable (by decide) _ |>.hasFDerivAt
      have hg : HasDerivAt (fun s : ℝ ↦ w + s • v) v t := by
        simpa using (hasDerivAt_id t).smul_const v |>.const_add w
      exact hf.comp_hasDerivAt t hg
    have hcont : Continuous fun t : ℝ ↦ dK (w + t • v) v :=
      (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp
        (dK.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 1)
    simp only [one_smul, zero_smul, add_zero] at hftc
    rw [← hftc]
    have hbound : ‖∫ t in (0 : ℝ)..1, dK (w + t • v) v‖ ≤
        ∫ t in (0 : ℝ)..1, ‖dK (w + t • v)‖ * ‖v‖ := by
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
      refine intervalIntegral.integral_mono_on zero_le_one (hcont.norm.intervalIntegrable 0 1)
        (((dK.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
          ).norm.mul continuous_const).intervalIntegrable 0 1) fun t _ ↦ ?_
      exact ContinuousLinearMap.le_opNorm _ _
    refine hbound.trans_eq ?_
    rw [intervalIntegral.integral_of_le zero_le_one, integral_mul_const, mul_comm]
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hprod_meas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖dK (p.1 + p.2 • v)‖) (volume.prod ν) :=
    (dK.continuous.comp (continuous_fst.add (continuous_snd.smul continuous_const))
      ).norm.aestronglyMeasurable
  have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖dK (p.1 + p.2 • v)‖)
      (volume.prod ν) := by
    rw [integrable_prod_iff' hprod_meas]
    refine ⟨Filter.Eventually.of_forall fun t ↦ hdK_int.comp_add_right (t • v), ?_⟩
    have hconst : (fun t : ℝ ↦ ∫ w : EuclideanSpace ℝ (Fin d), ‖‖dK (w + t • v)‖‖) =
        fun _ ↦ ∫ w : EuclideanSpace ℝ (Fin d), ‖dK w‖ := funext fun t ↦ by
      simp_rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact integral_add_right_eq_self (fun w ↦ ‖dK w‖) (t • v)
    rw [hconst]
    exact integrable_const _
  have hswap : (∫ w : EuclideanSpace ℝ (Fin d), ∫ t in Set.Ioc (0 : ℝ) 1, ‖dK (w + t • v)‖) =
      ∫ w : EuclideanSpace ℝ (Fin d), ‖dK w‖ := by
    change (∫ w, ∫ t, ‖dK (w + t • v)‖ ∂ν) = _
    rw [integral_integral_swap hprod_int]
    have hinner : ∀ t : ℝ, (∫ w : EuclideanSpace ℝ (Fin d), ‖dK (w + t • v)‖) =
        ∫ w : EuclideanSpace ℝ (Fin d), ‖dK w‖ := fun t ↦
      integral_add_right_eq_self (fun w ↦ ‖dK w‖) (t • v)
    simp_rw [hinner]
    rw [MeasureTheory.integral_const]
    simp [ν]
  have hrhs_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖v‖ * ∫ t in Set.Ioc (0 : ℝ) 1, ‖dK (w + t • v)‖) volume :=
    hprod_int.integral_prod_left.const_mul ‖v‖
  calc (∫ w : EuclideanSpace ℝ (Fin d), ‖K (w + v) - K w‖)
      ≤ ∫ w : EuclideanSpace ℝ (Fin d), ‖v‖ * ∫ t in Set.Ioc (0 : ℝ) 1, ‖dK (w + t • v)‖ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hrhs_int
          (Filter.Eventually.of_forall hpt)
    _ = ‖v‖ * ∫ w : EuclideanSpace ℝ (Fin d), ∫ t in Set.Ioc (0 : ℝ) 1, ‖dK (w + t • v)‖ :=
        integral_const_mul _ _
    _ = ‖v‖ * ∫ w : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (K : EuclideanSpace ℝ (Fin d) → ℂ) w‖ := by
        rw [hswap]; simp_rw [hdK_eq]

/-- Dimension-dependent Bernstein constant for finite-difference bounds on dyadic blocks. -/
noncomputable def bernsteinConst (d : ℕ) : ℝ :=
  2 * max (1 : ℝ) (∫ w : EuclideanSpace ℝ (Fin d),
    ‖fderiv ℝ
      (((𝓕⁻ (bernsteinSchwartz d) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ)) w‖)

theorem bernsteinConst_pos (d : ℕ) : 0 < bernsteinConst d := by
  unfold bernsteinConst
  exact mul_pos two_pos (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) _))

/-- Bernstein finite-difference bound for a single Littlewood–Paley block:
$\|\Delta_k u(x + h) - \Delta_k u(x)\| \le C_B 2^k \|h\| \|\Delta_k u\|_\infty$ for $k \ge -1$. -/
theorem norm_torusLPBlock_sub_le {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {k : ℤ} (hk : -1 ≤ k) (u : TorusDistribution d)
    (x h : EuclideanSpace ℝ (Fin d)) :
    ‖torusLPBlock χ ϱ k u (torusQuot (x + h)) - torusLPBlock χ ϱ k u (torusQuot x)‖ ≤
      bernsteinConst d * (2 : ℝ) ^ k * ‖h‖ * torusLPBlockSupNorm χ ϱ k u := by
  set n : ℕ := k.toNat
  set σ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := bernsteinSchwartzScaled d n
  set Kσ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := 𝓕⁻ σ
  set K₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := 𝓕⁻ (bernsteinSchwartz d)
  set c : ℝ := (2 : ℝ) ^ n
  have hc : 0 < c := by positivity
  have hrepro : ∀ y₀ : EuclideanSpace ℝ (Fin d),
      torusLPBlock χ ϱ k u (torusQuot y₀) =
        ∫ y : EuclideanSpace ℝ (Fin d),
          Kσ y * torusLPBlock χ ϱ k u (torusQuot (y₀ - y)) := by
    intro y₀
    have hcoeff : ∀ m ∈ torusFreqCube d k,
        σ (torusFreqVec m) * ((lpSymbol χ ϱ k (torusFreqVec m) : ℂ) * u.val m) =
          (lpSymbol χ ϱ k (torusFreqVec m) : ℂ) * u.val m := fun m _ ↦ by
      by_cases h0 : lpSymbol χ ϱ k (torusFreqVec m) = 0
      · simp [h0]
      · have hnorm : ‖torusFreqVec m‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ n := by
          rcases eq_or_lt_of_le hk with rfl | hk0
          · rw [lpSymbol_neg_one] at h0
            have hmem : ‖torusFreqVec m‖ ≤ 4 / 3 := hLP.2.2.1 (subset_tsupport χ h0)
            have hn0 : n = 0 := rfl
            rw [hn0, pow_zero, mul_one]; linarith
          · have hk' : 0 ≤ k := by omega
            rw [lpSymbol_of_nonneg χ ϱ hk'] at h0
            have hmem := (hLP.2.2.2.1 (subset_tsupport ϱ h0)).2
            rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg,
              inv_mul_le_iff₀ (by positivity)] at hmem
            have h2eq : (2 : ℝ) ^ k = (2 : ℝ) ^ n := by
              rw [← zpow_natCast, show (n : ℤ) = k by omega]
            linarith
        rw [bernsteinSchwartzScaled_eq_one hnorm, one_mul]
    have hblk : torusLPBlock χ ϱ k u (torusQuot y₀) =
        ∑ m ∈ torusFreqCube d k,
          σ (torusFreqVec m) * ((lpSymbol χ ϱ k (torusFreqVec m) : ℂ) * u.val m) *
            mFourier m (torusQuot y₀) := by
      rw [torusLPBlock_def]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hcoeff m hm]
    rw [hblk, sum_schwartz_mul_mFourier_eq_integral]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [torusLPBlock_def]
  have hshift : torusLPBlock χ ϱ k u (torusQuot (x + h)) =
      ∫ y : EuclideanSpace ℝ (Fin d),
        Kσ (y + h) * torusLPBlock χ ϱ k u (torusQuot (x - y)) := by
    rw [hrepro (x + h), ← integral_add_right_eq_self
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        Kσ y * torusLPBlock χ ϱ k u (torusQuot (x + h - y))) h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hsub : x + h - (y + h) = x - y := by abel
    rw [hsub]
  have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Kσ (y + h) * torusLPBlock χ ϱ k u (torusQuot (x - y))) volume := by
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
        Kσ (y + h) * torusLPBlock χ ϱ k u (torusQuot (x - y)) :=
      (Kσ.continuous.comp (continuous_id.add continuous_const)).mul
        ((continuous_torusLPBlock χ ϱ k u).comp
          (continuous_torusQuot.comp (continuous_const.sub continuous_id)))
    refine ((Kσ.integrable.norm.comp_add_right h).mul_const
        (torusLPBlockSupNorm χ ϱ k u)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_torusLPBlock_le_supNorm χ ϱ k u _) (norm_nonneg _)
  have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Kσ y * torusLPBlock χ ϱ k u (torusQuot (x - y))) volume := by
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
        Kσ y * torusLPBlock χ ϱ k u (torusQuot (x - y)) :=
      Kσ.continuous.mul ((continuous_torusLPBlock χ ϱ k u).comp
        (continuous_torusQuot.comp (continuous_const.sub continuous_id)))
    refine (Kσ.integrable.norm.mul_const (torusLPBlockSupNorm χ ϱ k u)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_torusLPBlock_le_supNorm χ ϱ k u _) (norm_nonneg _)
  have hdiff : torusLPBlock χ ϱ k u (torusQuot (x + h)) - torusLPBlock χ ϱ k u (torusQuot x) =
      ∫ y : EuclideanSpace ℝ (Fin d),
        (Kσ (y + h) - Kσ y) * torusLPBlock χ ϱ k u (torusQuot (x - y)) := by
    rw [hshift, hrepro x, ← integral_sub hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only; ring
  have hker_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖Kσ (y + h) - Kσ y‖) volume := by
    simpa only [Pi.sub_apply] using ((Kσ.integrable.comp_add_right h).sub Kσ.integrable).norm
  have hstep1 : ‖torusLPBlock χ ϱ k u (torusQuot (x + h)) -
      torusLPBlock χ ϱ k u (torusQuot x)‖ ≤
      (∫ y : EuclideanSpace ℝ (Fin d), ‖Kσ (y + h) - Kσ y‖) *
        torusLPBlockSupNorm χ ϱ k u := by
    rw [hdiff]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hker_int.mul_const _) (Filter.Eventually.of_forall fun y ↦ ?_)).trans_eq
      (integral_mul_const _ _)
    dsimp only
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_torusLPBlock_le_supNorm χ ϱ k u _) (norm_nonneg _)
  have hscale_pt : ∀ y : EuclideanSpace ℝ (Fin d),
      Kσ y = (c ^ d : ℝ) • K₀ (c • y) := fun y ↦ by
    have hfun : (σ : EuclideanSpace ℝ (Fin d) → ℂ) =
        fun ξ ↦ (bernsteinSchwartz d : EuclideanSpace ℝ (Fin d) → ℂ) (c⁻¹ • ξ) := funext fun ξ ↦
      bernsteinSchwartzScaled_apply d n ξ
    dsimp only [Kσ, K₀]
    rw [congr_fun (SchwartzMap.fourierInv_coe σ) y, hfun, TauCeti.fourierInv_comp_smul,
      finrank_euclideanSpace_fin, inv_inv, abs_of_pos (by positivity), inv_pow, inv_inv,
      ← congr_fun (SchwartzMap.fourierInv_coe (bernsteinSchwartz d)) (c • y)]
  have hker_eq : (∫ y : EuclideanSpace ℝ (Fin d), ‖Kσ (y + h) - Kσ y‖) =
      ∫ w : EuclideanSpace ℝ (Fin d), ‖K₀ (w + c • h) - K₀ w‖ := by
    have hrew : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖Kσ (y + h) - Kσ y‖) =
        fun y ↦ c ^ d * ‖K₀ (c • y + c • h) - K₀ (c • y)‖ := funext fun y ↦ by
      rw [hscale_pt (y + h), hscale_pt y, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (by positivity), smul_add]
    rw [hrew, integral_const_mul,
      Measure.integral_comp_smul volume (fun w ↦ ‖K₀ (w + c • h) - K₀ w‖) c,
      finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (by positivity : 0 < (c ^ d)⁻¹),
      ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hc_le : c ≤ 2 * (2 : ℝ) ^ k := by
    rcases eq_or_lt_of_le hk with rfl | hk0
    · have hn0 : n = 0 := rfl
      simp [c, hn0]
    · have hk' : (n : ℤ) = k := by omega
      have hceq : c = (2 : ℝ) ^ k := by dsimp [c]; rw [← zpow_natCast, hk']
      linarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
  have hker_bound : (∫ y : EuclideanSpace ℝ (Fin d), ‖Kσ (y + h) - Kσ y‖) ≤
      bernsteinConst d * (2 : ℝ) ^ k * ‖h‖ := by
    rw [hker_eq]
    refine (integral_norm_sub_schwartz_le K₀ (c • h)).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    have hmax : (∫ w : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (K₀ : _ → ℂ) w‖) ≤
        max (1 : ℝ) (∫ w : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (K₀ : _ → ℂ) w‖) :=
      le_max_right _ _
    have hI0 : 0 ≤ max (1 : ℝ) (∫ w : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (K₀ : _ → ℂ) w‖) :=
      le_trans zero_le_one (le_max_left (1 : ℝ) _)
    calc c * ‖h‖ * (∫ w : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (K₀ : _ → ℂ) w‖)
        ≤ c * ‖h‖ * max (1 : ℝ) (∫ w : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (K₀ : _ → ℂ) w‖) :=
          mul_le_mul_of_nonneg_left hmax (by positivity)
      _ ≤ (2 * (2 : ℝ) ^ k) * ‖h‖ *
            max (1 : ℝ) (∫ w : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (K₀ : _ → ℂ) w‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le (norm_nonneg h)) hI0
      _ = bernsteinConst d * (2 : ℝ) ^ k * ‖h‖ := by unfold bernsteinConst; ring
  exact hstep1.trans (mul_le_mul_of_nonneg_right hker_bound (torusLPBlockSupNorm_nonneg _ _ _ _))

/-- Geometric finite-sum bound for any injective map into `ℕ`. -/
theorem sum_rpow_le_inv_one_sub {ι : Type*} (S : Finset ι) (idx : ι → ℕ)
    (hinj : Set.InjOn idx S) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑ a ∈ S, r ^ idx a ≤ (1 - r)⁻¹ := by
  classical
  have himg : ∑ a ∈ S, r ^ idx a = ∑ n ∈ S.image idx, r ^ n :=
    (Finset.sum_image (f := fun n : ℕ ↦ r ^ n) fun x hx y hy hxy ↦ hinj hx hy hxy).symm
  rw [himg]
  exact ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (S.image idx)
    (fun _ _ ↦ pow_nonneg hr0 _)).trans_eq (tsum_geometric_of_lt_one hr0 hr1)

/-- Uniform $\alpha$-Hölder bound for any finite sum of LP blocks ($0 < \alpha < 1$). -/
theorem exists_holder_bound_sum_torusLPBlock {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : TorusDistribution d), MemTorusBesovHolder χ ϱ α f →
      ∀ (S : Finset ℤ), (∀ k ∈ S, -1 ≤ k) → ∀ (x h : EuclideanSpace ℝ (Fin d)),
        ‖∑ k ∈ S, (torusLPBlock χ ϱ k f (torusQuot (x + h)) -
            torusLPBlock χ ϱ k f (torusQuot x))‖ ≤
          C * torusBesovNorm χ ϱ α f * ‖h‖ ^ α := by
  set r₁ : ℝ := (2 : ℝ) ^ (-(1 - α))
  set r₂ : ℝ := (2 : ℝ) ^ (-α)
  have hr₁0 : 0 ≤ r₁ := by positivity
  have hr₁1 : r₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hr₂0 : 0 ≤ r₂ := by positivity
  have hr₂1 : r₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hBpos : 0 < bernsteinConst d := bernsteinConst_pos d
  have hB0 : 0 ≤ bernsteinConst d := hBpos.le
  have hr₁inv : 0 < (1 - r₁)⁻¹ := inv_pos.mpr (sub_pos.mpr hr₁1)
  have hr₂inv : 0 < (1 - r₂)⁻¹ := inv_pos.mpr (sub_pos.mpr hr₂1)
  refine ⟨bernsteinConst d * (1 - r₁)⁻¹ + 2 * (1 - r₂)⁻¹, ?_, fun f hf S hS x h ↦ ?_⟩
  · positivity
  by_cases hh : h = 0
  · subst hh; simp [Real.zero_rpow hα0.ne']
  have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  set k₀ : ℤ := ⌊-Real.logb 2 ‖h‖⌋
  have hk₀_le : (k₀ : ℝ) ≤ -Real.logb 2 ‖h‖ := Int.floor_le _
  have hlt_k₀ : -Real.logb 2 ‖h‖ < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
  have h2_log : (2 : ℝ) ^ (-Real.logb 2 ‖h‖) = ‖h‖⁻¹ := by
    rw [Real.rpow_neg two_pos.le, Real.rpow_logb two_pos one_lt_two.ne' hhpos]
  have h2k₀_mul : (2 : ℝ) ^ (k₀ : ℝ) * ‖h‖ ≤ 1 := by
    have hle : (2 : ℝ) ^ (k₀ : ℝ) ≤ ‖h‖⁻¹ := by
      rw [← h2_log]; exact Real.rpow_le_rpow_of_exponent_le one_le_two hk₀_le
    exact (mul_le_mul_of_nonneg_right hle hhpos.le).trans_eq (inv_mul_cancel₀ hhpos.ne')
  have h2k₀_hi : (2 : ℝ) ^ (-((k₀ : ℝ) + 1)) ≤ ‖h‖ := by
    have hlt : ‖h‖⁻¹ < (2 : ℝ) ^ ((k₀ : ℝ) + 1) := by
      rw [← h2_log]; exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt_k₀
    rw [Real.rpow_neg two_pos.le]
    exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr
      ((inv_le_iff_one_le_mul₀ hhpos).mp hlt.le |>.trans_eq (mul_comm _ _))
  classical
  have hsplit : ∑ k ∈ S, (torusLPBlock χ ϱ k f (torusQuot (x + h)) -
      torusLPBlock χ ϱ k f (torusQuot x)) =
      (∑ k ∈ S.filter (fun k ↦ k ≤ k₀), (torusLPBlock χ ϱ k f (torusQuot (x + h)) -
        torusLPBlock χ ϱ k f (torusQuot x))) +
      (∑ k ∈ S.filter (fun k ↦ ¬ k ≤ k₀), (torusLPBlock χ ϱ k f (torusQuot (x + h)) -
        torusLPBlock χ ϱ k f (torusQuot x))) :=
    (Finset.sum_filter_add_sum_filter_not S (fun k ↦ k ≤ k₀) _).symm
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hf0 : 0 ≤ torusBesovNorm χ ϱ α f := torusBesovNorm_nonneg _ _ _ _
  -- Low-frequency sum: k ≤ k₀
  have hlo : ‖∑ k ∈ S.filter (fun k ↦ k ≤ k₀), (torusLPBlock χ ϱ k f (torusQuot (x + h)) -
      torusLPBlock χ ϱ k f (torusQuot x))‖ ≤
      (bernsteinConst d * (1 - r₁)⁻¹) * torusBesovNorm χ ϱ α f * ‖h‖ ^ α := by
    have hterm : ∀ k ∈ S.filter (fun k ↦ k ≤ k₀),
        ‖torusLPBlock χ ϱ k f (torusQuot (x + h)) - torusLPBlock χ ϱ k f (torusQuot x)‖ ≤
          (bernsteinConst d * torusBesovNorm χ ϱ α f * (2 : ℝ) ^ ((k₀ : ℝ) * (1 - α)) * ‖h‖) *
            r₁ ^ (k₀ - k).toNat := fun k hk ↦ by
      rw [Finset.mem_filter] at hk
      have hsup : torusLPBlockSupNorm χ ϱ k f ≤
          torusBesovNorm χ ϱ α f * (2 : ℝ) ^ (-(k : ℝ) * α) :=
        (torusLPBlockSupNorm_le_iff χ ϱ k f).mpr (hf.norm_torusLPBlock_le (hS k hk.1))
      have h1 := (norm_torusLPBlock_sub_le hLP (hS k hk.1) f x h).trans
        (mul_le_mul_of_nonneg_left hsup (by positivity))
      refine h1.trans_eq ?_
      have hkn : ((k₀ - k).toNat : ℝ) = (k₀ : ℝ) - (k : ℝ) := by
        have hsub : 0 ≤ k₀ - k := by omega
        exact_mod_cast Int.toNat_of_nonneg hsub
      have hpow : (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℝ) * α) =
          (2 : ℝ) ^ ((k₀ : ℝ) * (1 - α)) * r₁ ^ (k₀ - k).toNat := by
        dsimp [r₁]
        rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, hkn]
        congr 1; ring
      calc bernsteinConst d * (2 : ℝ) ^ k * ‖h‖ *
            (torusBesovNorm χ ϱ α f * (2 : ℝ) ^ (-(k : ℝ) * α))
          = bernsteinConst d * torusBesovNorm χ ϱ α f * ‖h‖ *
              ((2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℝ) * α)) := by ring
        _ = bernsteinConst d * torusBesovNorm χ ϱ α f * ‖h‖ *
              ((2 : ℝ) ^ ((k₀ : ℝ) * (1 - α)) * r₁ ^ (k₀ - k).toNat) := by rw [hpow]
        _ = (bernsteinConst d * torusBesovNorm χ ϱ α f * (2 : ℝ) ^ ((k₀ : ℝ) * (1 - α)) * ‖h‖) *
              r₁ ^ (k₀ - k).toNat := by ring
    have hinj : Set.InjOn (fun k : ℤ ↦ (k₀ - k).toNat) (S.filter (fun k ↦ k ≤ k₀)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
      dsimp only at hab
      omega
    have hsum1 : ‖∑ k ∈ S.filter (fun k ↦ k ≤ k₀), (torusLPBlock χ ϱ k f (torusQuot (x + h)) -
        torusLPBlock χ ϱ k f (torusQuot x))‖ ≤
        (bernsteinConst d * torusBesovNorm χ ϱ α f * (2 : ℝ) ^ ((k₀ : ℝ) * (1 - α)) * ‖h‖) *
          (1 - r₁)⁻¹ := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_rpow_le_inv_one_sub _ _ hinj hr₁0 hr₁1) (by positivity)
    have hfac : (2 : ℝ) ^ ((k₀ : ℝ) * (1 - α)) * ‖h‖ ≤ ‖h‖ ^ α := by
      have hrew : (2 : ℝ) ^ ((k₀ : ℝ) * (1 - α)) * ‖h‖ =
          ((2 : ℝ) ^ (k₀ : ℝ) * ‖h‖) ^ (1 - α) * ‖h‖ ^ α := by
        rw [Real.mul_rpow (by positivity) hhpos.le, ← Real.rpow_mul two_pos.le,
          mul_assoc, ← Real.rpow_add hhpos, sub_add_cancel, Real.rpow_one]
      rw [hrew]
      have hle1 : ((2 : ℝ) ^ (k₀ : ℝ) * ‖h‖) ^ (1 - α) ≤ 1 :=
        Real.rpow_le_one (by positivity) h2k₀_mul (by linarith)
      simpa using mul_le_mul_of_nonneg_right hle1 (by positivity : 0 ≤ ‖h‖ ^ α)
    calc ‖∑ k ∈ S.filter (fun k ↦ k ≤ k₀), (torusLPBlock χ ϱ k f (torusQuot (x + h)) -
          torusLPBlock χ ϱ k f (torusQuot x))‖
        ≤ bernsteinConst d * torusBesovNorm χ ϱ α f * (1 - r₁)⁻¹ *
            ((2 : ℝ) ^ ((k₀ : ℝ) * (1 - α)) * ‖h‖) := by linarith
      _ ≤ bernsteinConst d * torusBesovNorm χ ϱ α f * (1 - r₁)⁻¹ * ‖h‖ ^ α :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = (bernsteinConst d * (1 - r₁)⁻¹) * torusBesovNorm χ ϱ α f * ‖h‖ ^ α := by ring
  -- High-frequency sum: k > k₀
  have hhi : ‖∑ k ∈ S.filter (fun k ↦ ¬ k ≤ k₀), (torusLPBlock χ ϱ k f (torusQuot (x + h)) -
      torusLPBlock χ ϱ k f (torusQuot x))‖ ≤
      (2 * (1 - r₂)⁻¹) * torusBesovNorm χ ϱ α f * ‖h‖ ^ α := by
    have hterm : ∀ k ∈ S.filter (fun k ↦ ¬ k ≤ k₀),
        ‖torusLPBlock χ ϱ k f (torusQuot (x + h)) - torusLPBlock χ ϱ k f (torusQuot x)‖ ≤
          (2 * torusBesovNorm χ ϱ α f * (2 : ℝ) ^ (-((k₀ : ℝ) + 1) * α)) *
            r₂ ^ (k - (k₀ + 1)).toNat := fun k hk ↦ by
      rw [Finset.mem_filter] at hk
      have hsub1 : ‖torusLPBlock χ ϱ k f (torusQuot (x + h)) -
          torusLPBlock χ ϱ k f (torusQuot x)‖ ≤
          2 * torusBesovNorm χ ϱ α f * (2 : ℝ) ^ (-(k : ℝ) * α) := by
        have h1 := hf.norm_torusLPBlock_le (hS k hk.1) (torusQuot (x + h))
        have h2 := hf.norm_torusLPBlock_le (hS k hk.1) (torusQuot x)
        calc ‖torusLPBlock χ ϱ k f (torusQuot (x + h)) - torusLPBlock χ ϱ k f (torusQuot x)‖
            ≤ ‖torusLPBlock χ ϱ k f (torusQuot (x + h))‖ +
                ‖torusLPBlock χ ϱ k f (torusQuot x)‖ := norm_sub_le _ _
          _ ≤ torusBesovNorm χ ϱ α f * (2 : ℝ) ^ (-(k : ℝ) * α) +
                torusBesovNorm χ ϱ α f * (2 : ℝ) ^ (-(k : ℝ) * α) := add_le_add h1 h2
          _ = 2 * torusBesovNorm χ ϱ α f * (2 : ℝ) ^ (-(k : ℝ) * α) := by ring
      refine hsub1.trans_eq ?_
      have hkn : ((k - (k₀ + 1)).toNat : ℝ) = (k : ℝ) - ((k₀ : ℝ) + 1) := by
        have hsub : 0 ≤ k - (k₀ + 1) := by omega
        have := Int.toNat_of_nonneg hsub
        have hcast : ((k - (k₀ + 1)).toNat : ℝ) = ((k - (k₀ + 1) : ℤ) : ℝ) := by exact_mod_cast this
        rw [hcast]; push_cast; ring
      have hpow : (2 : ℝ) ^ (-(k : ℝ) * α) =
          (2 : ℝ) ^ (-((k₀ : ℝ) + 1) * α) * r₂ ^ (k - (k₀ + 1)).toNat := by
        dsimp [r₂]
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos, hkn]
        congr 1; ring
      rw [hpow]; ring
    have hinj : Set.InjOn (fun k : ℤ ↦ (k - (k₀ + 1)).toNat) (S.filter (fun k ↦ ¬ k ≤ k₀)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
      dsimp only at hab
      omega
    have hsum2 : ‖∑ k ∈ S.filter (fun k ↦ ¬ k ≤ k₀), (torusLPBlock χ ϱ k f (torusQuot (x + h)) -
        torusLPBlock χ ϱ k f (torusQuot x))‖ ≤
        (2 * torusBesovNorm χ ϱ α f * (2 : ℝ) ^ (-((k₀ : ℝ) + 1) * α)) * (1 - r₂)⁻¹ := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_rpow_le_inv_one_sub _ _ hinj hr₂0 hr₂1) (by positivity)
    have hfac : (2 : ℝ) ^ (-((k₀ : ℝ) + 1) * α) ≤ ‖h‖ ^ α := by
      rw [Real.rpow_mul two_pos.le]
      exact Real.rpow_le_rpow (by positivity) h2k₀_hi hα0.le
    calc ‖∑ k ∈ S.filter (fun k ↦ ¬ k ≤ k₀), (torusLPBlock χ ϱ k f (torusQuot (x + h)) -
          torusLPBlock χ ϱ k f (torusQuot x))‖
        ≤ 2 * torusBesovNorm χ ϱ α f * (1 - r₂)⁻¹ * (2 : ℝ) ^ (-((k₀ : ℝ) + 1) * α) := by linarith
      _ ≤ 2 * torusBesovNorm χ ϱ α f * (1 - r₂)⁻¹ * ‖h‖ ^ α :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = (2 * (1 - r₂)⁻¹) * torusBesovNorm χ ϱ α f * ‖h‖ ^ α := by ring
  linarith

end BernsteinAndHolder

section SpectralSupport

variable {d : ℕ}

theorem norm_le_of_lpSymbol_ne_zero {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {j : ℤ} (hj : -1 ≤ j) {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : lpSymbol χ ϱ j ξ ≠ 0) :
    ‖ξ‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
  rcases eq_or_lt_of_le hj with rfl | hj0
  · rw [lpSymbol_neg_one] at hξ
    have hmem : ‖ξ‖ ≤ 4 / 3 := hLP.2.2.1 (subset_tsupport χ hξ)
    have h2 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
    rw [h2]; linarith
  · have hj' : 0 ≤ j := by omega
    rw [lpSymbol_of_nonneg χ ϱ hj'] at hξ
    have hmem := (hLP.2.2.2.1 (subset_tsupport ϱ hξ)).2
    rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg,
      inv_mul_le_iff₀ (by positivity)] at hmem
    linarith

theorem le_norm_of_lpSymbol_ne_zero {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {j : ℤ} (hj : 0 ≤ j) {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : lpSymbol χ ϱ j ξ ≠ 0) :
    (3 / 4 : ℝ) * (2 : ℝ) ^ j ≤ ‖ξ‖ := by
  rw [lpSymbol_of_nonneg χ ϱ hj] at hξ
  have hmem := (hLP.2.2.2.1 (subset_tsupport ϱ hξ)).1
  rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg,
    le_inv_mul_iff₀ (by positivity)] at hmem
  linarith

/-- Non-adjacent Littlewood–Paley symbols have disjoint supports. -/
theorem lpSymbol_mul_eq_zero_of_two_le_abs_sub {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {j k : ℤ} (hj : -1 ≤ j) (hk : -1 ≤ k)
    (hsep : 2 ≤ |j - k|) (ξ : EuclideanSpace ℝ (Fin d)) :
    lpSymbol χ ϱ j ξ * lpSymbol χ ϱ k ξ = 0 := by
  by_contra hne
  have hj0 : lpSymbol χ ϱ j ξ ≠ 0 := left_ne_zero_of_mul hne
  have hk0 : lpSymbol χ ϱ k ξ ≠ 0 := right_ne_zero_of_mul hne
  have haux : ∀ {a b : ℤ}, -1 ≤ a → a + 2 ≤ b →
      lpSymbol χ ϱ a ξ ≠ 0 → lpSymbol χ ϱ b ξ ≠ 0 → False := fun {a b} ha hab ha0 hb0 ↦ by
    have hb : 0 ≤ b := by omega
    have h1 := norm_le_of_lpSymbol_ne_zero hLP ha ha0
    have h2 := le_norm_of_lpSymbol_ne_zero hLP hb hb0
    have hpow : (4 : ℝ) * (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := by
      have h4 : (4 : ℝ) * (2 : ℝ) ^ a = (2 : ℝ) ^ (a + 2) := by
        rw [zpow_add₀ two_ne_zero]; norm_num; ring
      rw [h4]
      exact zpow_le_zpow_right₀ one_le_two hab
    linarith [show (0 : ℝ) < (2 : ℝ) ^ a by positivity]
  rcases le_or_gt j k with hjk | hkj
  · exact haux hj (by rw [abs_of_nonpos (by omega)] at hsep; omega) hj0 hk0
  · exact haux hk (by rw [abs_of_pos (by omega)] at hsep; omega) hk0 hj0

/-- Partition of unity restricted to the three blocks adjacent to index $j$. -/
theorem sum_lpSymbol_eq_one_of_ne_zero {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {j : ℤ} (hj : -1 ≤ j) {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : lpSymbol χ ϱ j ξ ≠ 0) :
    ∑ k ∈ Finset.Icc (max (-1) (j - 1)) (j + 1), lpSymbol χ ϱ k ξ = 1 := by
  have hhas := hasSum_lpSymbol_shifted hLP ξ
  let S : Finset ℕ := Finset.Icc j.toNat (j + 2).toNat
  have htsum : ∑' n : ℕ, lpSymbol χ ϱ ((n : ℤ) - 1) ξ =
      ∑ n ∈ S, lpSymbol χ ϱ ((n : ℤ) - 1) ξ := by
    refine tsum_eq_sum fun n hn ↦ ?_
    simp only [S, Finset.mem_Icc, not_and_or, not_le] at hn
    have hsep : 2 ≤ |j - ((n : ℤ) - 1)| := by
      rcases hn with hlt | hgt
      · have h2 : (n : ℤ) < j := by omega
        rw [abs_of_pos (by omega)]; omega
      · have h2 : j + 2 < (n : ℤ) := by omega
        rw [abs_of_neg (by omega)]; omega
    have hmul := lpSymbol_mul_eq_zero_of_two_le_abs_sub hLP hj (by omega) hsep ξ
    exact (mul_eq_zero.mp hmul).resolve_left hξ
  symm
  rw [← hhas.tsum_eq, htsum]
  refine Finset.sum_bij (fun (n : ℕ) _ ↦ (n : ℤ) - 1) (fun n hn ↦ ?_) (fun a _ b _ hab ↦ by omega)
    (fun k hk ↦ ⟨(k + 1).toNat, ?_, by simp only [Finset.mem_Icc] at hk; omega⟩)
    (fun _ _ ↦ rfl)
  · simp only [S, Finset.mem_Icc] at hn ⊢; omega
  · simp only [S, Finset.mem_Icc] at hk ⊢; omega

/-- Reproducing identity $\Delta_i(\sum_{r=A}^B \Delta_r g) = \Delta_i g$ whenever
$[A, B] \supseteq [\max(-1, i-1), i+1]$. -/
theorem torusLPBlock_sum_eq_self {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {i A B : ℤ} (hi : -1 ≤ i)
    (hA : A ≤ max (-1) (i - 1)) (hB : i + 1 ≤ B) (g : TorusDistribution d) :
    torusLPBlock χ ϱ i (TorusDistribution.ofFun
        (fun z ↦ ∑ r ∈ Finset.Icc A B, torusLPBlock χ ϱ r g z)) =
      torusLPBlock χ ϱ i g := by
  ext z
  rw [torusLPBlock_def, torusLPBlock_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h0 : lpSymbol χ ϱ i (torusFreqVec k) = 0
  · simp [h0]
  · have hcoeff : (TorusDistribution.ofFun
        (fun z ↦ ∑ r ∈ Finset.Icc A B, torusLPBlock χ ϱ r g z)).val k = g.val k := by
      rw [TorusDistribution.ofFun_val, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      have hexp : (fun z : UnitAddTorus (Fin d) ↦
          mFourier (-k) z • ∑ r ∈ Finset.Icc A B, torusLPBlock χ ϱ r g z) =
          fun z ↦ ∑ r ∈ Finset.Icc A B, mFourier (-k) z • torusLPBlock χ ϱ r g z :=
        funext fun z ↦ Finset.smul_sum
      have hint : ∀ r ∈ Finset.Icc A B, Integrable (fun z : UnitAddTorus (Fin d) ↦
          mFourier (-k) z • torusLPBlock χ ϱ r g z) volume := fun r _ ↦
        ((mFourier (-k)).continuous.smul (continuous_torusLPBlock χ ϱ r g)
          ).integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [hexp, integral_finsetSum _ hint]
      have hterm : ∀ r ∈ Finset.Icc A B,
          (∫ z : UnitAddTorus (Fin d), mFourier (-k) z • torusLPBlock χ ϱ r g z) =
            (lpSymbol χ ϱ r (torusFreqVec k) : ℂ) * g.val k := fun r _ ↦ by
        rw [← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
          mFourierCoeff_torusLPBlock hLP r g k]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Complex.ofReal_sum]
      have hsub : Finset.Icc (max (-1) (i - 1)) (i + 1) ⊆ Finset.Icc A B :=
        Finset.Icc_subset_Icc hA hB
      have hsum_eq : ∑ r ∈ Finset.Icc A B, lpSymbol χ ϱ r (torusFreqVec k) =
          ∑ r ∈ Finset.Icc (max (-1) (i - 1)) (i + 1), lpSymbol χ ϱ r (torusFreqVec k) := by
        refine (Finset.sum_subset hsub fun r _ hr ↦ ?_).symm
        simp only [Finset.mem_Icc, max_le_iff, not_and_or, not_le] at hr
        by_cases hr1 : r < -1
        · exact lpSymbol_of_lt_neg_one χ ϱ hr1 _
        · have hsep : 2 ≤ |i - r| := by
            rw [le_abs]
            rcases hr with (h1 | h2) | h3
            · omega
            · left; omega
            · right; omega
          exact (mul_eq_zero.mp (lpSymbol_mul_eq_zero_of_two_le_abs_sub hLP hi (by omega)
            hsep _)).resolve_left h0
      rw [hsum_eq, sum_lpSymbol_eq_one_of_ne_zero hLP hi h0, Complex.ofReal_one, one_mul]
    rw [hcoeff]

/-- Upper frequency cutoff: if `lpSymbol q ξ ≠ 0` ($q \ge -1$) and $\|\xi\| < \frac{3}{4} 2^{j + K}$
with $j \ge 0$, then $q \le j + K - 1$. -/
theorem le_of_lpSymbol_ne_zero_of_norm_lt {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {q j : ℤ} {K : ℕ} (hq : -1 ≤ q) (hj : 0 ≤ j)
    {ξ : EuclideanSpace ℝ (Fin d)} (hsym : lpSymbol χ ϱ q ξ ≠ 0)
    (hnorm : ‖ξ‖ < (3 / 4 : ℝ) * (2 : ℝ) ^ (j + K)) :
    q ≤ j + (K : ℤ) - 1 := by
  by_contra hgt; push Not at hgt
  have hq0 : 0 ≤ q := by omega
  have hlo := le_norm_of_lpSymbol_ne_zero hLP hq0 hsym
  have hpow : (2 : ℝ) ^ (j + (K : ℤ)) ≤ (2 : ℝ) ^ q :=
    zpow_le_zpow_right₀ one_le_two (by omega)
  linarith

/-- Lower frequency cutoff: if `lpSymbol q ξ ≠ 0` ($q \ge -1$) and
$\frac{8}{3} 2^{j - K} \le \|\xi\|$, then $j - K \le q$. -/
theorem sub_le_of_lpSymbol_ne_zero_of_le_norm {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {q j : ℤ} {K : ℕ} (hq : -1 ≤ q)
    {ξ : EuclideanSpace ℝ (Fin d)} (hsym : lpSymbol χ ϱ q ξ ≠ 0)
    (hnorm : (8 / 3 : ℝ) * (2 : ℝ) ^ (j - (K : ℤ)) ≤ ‖ξ‖) :
    j - (K : ℤ) ≤ q := by
  by_contra hgt; push Not at hgt
  have hhi := norm_le_of_lpSymbol_ne_zero hLP hq hsym
  have hpow : (2 : ℝ) ^ q < (2 : ℝ) ^ (j - (K : ℤ)) :=
    zpow_lt_zpow_right₀ one_lt_two (by omega)
  linarith

/-- Strict lower frequency cutoff: if `lpSymbol q ξ ≠ 0` ($q \ge -1$) and
$\frac{8}{3} 2^{j - K} < \|\xi\|$, then $j - K + 1 \le q$. -/
theorem sub_add_one_le_of_lpSymbol_ne_zero_of_lt_norm {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {q j : ℤ} {K : ℕ} (hq : -1 ≤ q)
    {ξ : EuclideanSpace ℝ (Fin d)} (hsym : lpSymbol χ ϱ q ξ ≠ 0)
    (hnorm : (8 / 3 : ℝ) * (2 : ℝ) ^ (j - (K : ℤ)) < ‖ξ‖) :
    j - (K : ℤ) + 1 ≤ q := by
  by_contra hgt; push Not at hgt
  have hhi := norm_le_of_lpSymbol_ne_zero hLP hq hsym
  have hpow : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ (j - (K : ℤ)) :=
    zpow_le_zpow_right₀ one_le_two (by omega)
  linarith

/-- Frequency norm bounds for a nonzero Fourier mode of $(\Delta_i u)(\Delta_j v)$. -/
theorem norm_torusFreqVec_of_torusBlockMulHat_ne_zero {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {i j : ℤ} (hi : -1 ≤ i) (hj : -1 ≤ j)
    {u v : TorusDistribution d} {k : Fin d → ℤ}
    (hne : torusBlockMulHat χ ϱ i j u v k ≠ 0) :
    ‖torusFreqVec k‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ i + (8 / 3 : ℝ) * (2 : ℝ) ^ j ∧
      (0 ≤ j → (3 / 4 : ℝ) * (2 : ℝ) ^ j - (8 / 3 : ℝ) * (2 : ℝ) ^ i ≤ ‖torusFreqVec k‖) := by
  rw [torusBlockMulHat_def] at hne
  obtain ⟨k₁, _, hk₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hs1 : lpSymbol χ ϱ i (torusFreqVec k₁) ≠ 0 := by
    intro h0; apply hk₁; simp [h0]
  have hs2 : lpSymbol χ ϱ j (torusFreqVec (k - k₁)) ≠ 0 := by
    intro h0; apply hk₁; simp [h0]
  have h1 := norm_le_of_lpSymbol_ne_zero hLP hi hs1
  have h2 := norm_le_of_lpSymbol_ne_zero hLP hj hs2
  have hadd : torusFreqVec k = torusFreqVec k₁ + torusFreqVec (k - k₁) := by
    ext m; simp [torusFreqVec_apply]
  refine ⟨?_, fun hj0 ↦ ?_⟩
  · calc ‖torusFreqVec k‖ = ‖torusFreqVec k₁ + torusFreqVec (k - k₁)‖ := by rw [hadd]
      _ ≤ ‖torusFreqVec k₁‖ + ‖torusFreqVec (k - k₁)‖ := norm_add_le _ _
      _ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ i + (8 / 3 : ℝ) * (2 : ℝ) ^ j := add_le_add h1 h2
  · have h2lo := le_norm_of_lpSymbol_ne_zero hLP hj0 hs2
    have htri : ‖torusFreqVec (k - k₁)‖ ≤ ‖torusFreqVec k‖ + ‖torusFreqVec k₁‖ := by
      have hsub : torusFreqVec (k - k₁) = torusFreqVec k - torusFreqVec k₁ := by
        ext m; simp [torusFreqVec_apply]
      rw [hsub]; exact norm_sub_le _ _
    linarith

/-- Paraproduct annulus localization: if $\phi_q(k) \neq 0$ and
$\widehat{\Delta_i u \cdot \Delta_{j+1} v}(k) \neq 0$ with $i \in [-1, j - 1]$ and $q \ge -1$,
then $q - 3 \le j \le q + 4$. -/
theorem paraproduct_shell_range {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {q : ℤ} (hq : -1 ≤ q) {j : ℕ} {i : ℤ}
    (hi1 : -1 ≤ i) (hi2 : i ≤ (j : ℤ) - 1) {u v : TorusDistribution d} {k : Fin d → ℤ}
    (hsym : lpSymbol χ ϱ q (torusFreqVec k) ≠ 0)
    (hne : torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u v k ≠ 0) :
    q - 3 ≤ (j : ℤ) ∧ (j : ℤ) ≤ q + 4 := by
  have hnorm := norm_torusFreqVec_of_torusBlockMulHat_ne_zero hLP hi1 (by omega) hne
  have hi_pow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ ((j : ℤ) - 1) := zpow_le_zpow_right₀ one_le_two hi2
  have h2m1 : (2 : ℝ) ^ ((j : ℤ) - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (j : ℤ) := by
    rw [zpow_sub₀ two_ne_zero]; norm_num; ring
  have h2p1 : (2 : ℝ) ^ ((j : ℤ) + 1) = 2 * (2 : ℝ) ^ (j : ℤ) := by
    rw [zpow_add₀ two_ne_zero]; norm_num; ring
  have h2p4 : (2 : ℝ) ^ ((j : ℤ) + (4 : ℕ)) = 16 * (2 : ℝ) ^ (j : ℤ) := by
    rw [zpow_add₀ two_ne_zero]; norm_num; ring
  have h2m4 : (2 : ℝ) ^ ((j : ℤ) - (4 : ℕ)) = (1 / 16 : ℝ) * (2 : ℝ) ^ (j : ℤ) := by
    rw [zpow_sub₀ two_ne_zero]; norm_num; ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (j : ℤ) := by positivity
  constructor
  · have hlt : ‖torusFreqVec k‖ < (3 / 4 : ℝ) * (2 : ℝ) ^ ((j : ℤ) + (4 : ℕ)) := by
      have hhi := hnorm.1
      rw [h2p1] at hhi; rw [h2p4]; linarith
    have hle := le_of_lpSymbol_ne_zero_of_norm_lt hLP hq (by omega) hsym hlt
    omega
  · have hge : (8 / 3 : ℝ) * (2 : ℝ) ^ ((j : ℤ) - (4 : ℕ)) ≤ ‖torusFreqVec k‖ := by
      have hlo := hnorm.2 (by omega)
      rw [h2p1] at hlo; rw [h2m4]; linarith
    have hle := sub_le_of_lpSymbol_ne_zero_of_le_norm hLP hq hsym hge
    omega

/-- Resonant ball localization: if $\phi_q(k) \neq 0$ ($q \ge -1$) and
$\widehat{\Delta_i u \cdot \Delta_{j-1} v}(k) \neq 0$ with $i \in [\max(-1, j - 2), j]$,
then $q - 2 \le j$. -/
theorem resonant_shell_lower {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {q : ℤ} (hq : -1 ≤ q) {j : ℕ} {i : ℤ}
    (hi1 : -1 ≤ i) (hi2 : i ≤ (j : ℤ)) {u v : TorusDistribution d} {k : Fin d → ℤ}
    (hsym : lpSymbol χ ϱ q (torusFreqVec k) ≠ 0)
    (hne : torusBlockMulHat χ ϱ i ((j : ℤ) - 1) u v k ≠ 0) :
    q - 2 ≤ (j : ℤ) := by
  have hhi := (norm_torusFreqVec_of_torusBlockMulHat_ne_zero hLP hi1 (by omega) hne).1
  have hi_pow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (j : ℤ) := zpow_le_zpow_right₀ one_le_two hi2
  have h2m1 : (2 : ℝ) ^ ((j : ℤ) - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (j : ℤ) := by
    rw [zpow_sub₀ two_ne_zero]; norm_num; ring
  have h2p3 : (2 : ℝ) ^ ((j : ℤ) + (3 : ℕ)) = 8 * (2 : ℝ) ^ (j : ℤ) := by
    rw [zpow_add₀ two_ne_zero]; norm_num; ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (j : ℤ) := by positivity
  have hlt : ‖torusFreqVec k‖ < (3 / 4 : ℝ) * (2 : ℝ) ^ ((j : ℤ) + (3 : ℕ)) := by
    rw [h2m1] at hhi; rw [h2p3]; linarith
  have hle := le_of_lpSymbol_ne_zero_of_norm_lt hLP hq (by omega) hsym hlt
  omega

/-- Frequency vanishing criterion: if every Fourier mode of $F$ vanishes on the support of $\phi_q$,
then $\Delta_q F = 0$. -/
theorem torusLPBlock_ofFun_eq_zero_of_freq {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (q : ℤ) {F : UnitAddTorus (Fin d) → ℂ}
    (hzero : ∀ k : Fin d → ℤ, lpSymbol χ ϱ q (torusFreqVec k) ≠ 0 → mFourierCoeff F k = 0) :
    torusLPBlock χ ϱ q (TorusDistribution.ofFun F) = 0 := by
  ext z
  rw [torusLPBlock_def, Pi.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases h0 : lpSymbol χ ϱ q (torusFreqVec k) = 0
  · simp [h0]
  · simp [TorusDistribution.ofFun_val, hzero k h0]

end SpectralSupport

end ProbabilityTheory
