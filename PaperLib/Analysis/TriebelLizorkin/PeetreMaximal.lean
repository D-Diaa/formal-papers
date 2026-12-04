module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley
public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.MaximalFunction

/-!
# Peetre maximal function and full-range band-limited convolution bounds

Euclidean **Peetre maximal function** `M_{a, R} f(x) = sup_y ‖f(x - y)‖ / (1 + R ‖y‖)^a`,
commutation of tempered distributions with Schwartz convolutions, Peetre's `Lᵖ` maximal
inequality for `0 < p ≤ ∞` (`a > n / p`), and scale-invariant full-range `Lᵖ` convolution
bounds for band-limited functions and inhomogeneous Littlewood–Paley blocks.

## Main declarations

* `SchwartzMap.reflectTranslateCLM`,
  `ContDiffBump.inhomogeneousLittlewoodPaleySchwartzPeetreMaximal`.
* `TemperedDistribution.integral_smul_compSubConstCLM`,
  `TemperedDistribution.apply_reflectTranslateCLM_convolution`,
  `TemperedDistribution.fourierMultiplierCLM_apply_eq_integral_reflectTranslateCLM`,
  `TemperedDistribution.littlewoodPaleyBlock_apply_eq_integral`,
  `TemperedDistribution.apply_reflectTranslateCLM_convolution_lp`.
* `TemperedDistribution.peetreMax` with API (`peetreMax_def`, `peetreMax_eq_iSup_sub`,
  `peetreMax_zero`, `peetreMax_smul`, `peetreMax_translate`, `enorm_le_peetreMax`,
  `enorm_le_peetreMax_mul`, `peetreMax_sub_le`, `peetreMax_dilation`,
  `lowerSemicontinuous_peetreMax`, `measurable_peetreMax`, `eLpNorm_peetreMax_top_le`).
* `TemperedDistribution.enorm_integral_schwartz_mul_le_peetreMax`,
  `TemperedDistribution.lintegral_enorm_dilate_mul_weight`,
  `TemperedDistribution.lintegral_enorm_schwartz_mul_weight_ne_top`.
* `TemperedDistribution.exists_eLpNorm_peetreMax_le_of_reproducing`,
  `TemperedDistribution.exists_eLpNorm_convolution_le_of_reproducing`,
  `TemperedDistribution.exists_eLpNorm_lpBlock_convolution_le`.

## References

* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, Sections 1.4.1–1.5.1 and (2.3.2/4).
* J. Peetre, *On spaces of Triebel–Lizorkin type*, Ark. Mat. **13** (1975), 123–130.
-/

public section

noncomputable section

open MeasureTheory Metric Module Filter Topology Set
open scoped ENNReal NNReal FourierTransform SchwartzMap Convolution BoundedContinuousFunction

namespace SchwartzMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

variable (𝕜) in
/-- Reflecting and translating the argument of a Schwartz function: `K ↦ (y ↦ K (x - y))`. -/
def reflectTranslateCLM (x : E) : 𝓢(E, F) →L[𝕜] 𝓢(E, F) :=
  (compSubConstCLM 𝕜 x).comp
    (compCLMOfContinuousLinearEquiv 𝕜 (LinearIsometryEquiv.neg ℝ (E := E)))

@[simp]
theorem reflectTranslateCLM_apply (K : 𝓢(E, F)) (x y : E) :
    K.reflectTranslateCLM 𝕜 x y = K (x - y) := by
  simp [reflectTranslateCLM, neg_sub]

end SchwartzMap

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The `j`-th piece of the inhomogeneous Littlewood–Paley partition as a complex Schwartz map. -/
def inhomogeneousLittlewoodPaleySchwartzPeetreMaximal (φ : ContDiffBump (0 : E)) (j : ℕ) : 𝓢(E,
    ℂ) :=
  ((φ.hasCompactSupport_inhomogeneousLittlewoodPaley j).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff_inhomogeneousLittlewoodPaley j))

@[simp]
theorem inhomogeneousLittlewoodPaleySchwartz_apply_peetre_maximal (φ : ContDiffBump (0 : E)) (j : ℕ)
    (ξ : E) :
    φ.inhomogeneousLittlewoodPaleySchwartzPeetreMaximal j ξ =
      (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

end ContDiffBump

namespace TemperedDistribution

/-! ### Elementary weights and Schwartz domination helpers -/

private lemma one_add_norm_pow_le_mul_sub {E : Type*} [NormedAddCommGroup E] (x y : E) (k : ℕ) :
    (1 + ‖x‖) ^ k ≤ (1 + ‖y‖) ^ k * (1 + ‖x - y‖) ^ k := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  have h : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by simpa [add_sub_cancel] using norm_add_le y (x - y)
  nlinarith [norm_nonneg y, norm_nonneg (x - y)]

private def smulCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ} (hc : c ≠ 0) :
    E ≃L[ℝ] E where
  toFun x := c • x
  map_add' := smul_add c
  map_smul' r x := by rw [RingHom.id_apply, smul_comm]
  invFun x := c⁻¹ • x
  left_inv := inv_smul_smul₀ hc
  right_inv := smul_inv_smul₀ hc
  continuous_toFun := continuous_const_smul c
  continuous_invFun := continuous_const_smul c⁻¹

private lemma smulCLE_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    (hc : c ≠ 0) (x : E) : smulCLE hc x = c • x := rfl

private lemma norm_iteratedFDeriv_sub_le_of_dist_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (K : 𝓢(E, ℂ)) {N k m : ℕ} (hk : k ≤ N) (hm : m ≤ N) {u w : E}
    (huw : ‖w - u‖ ≤ 1) :
    ‖iteratedFDeriv ℝ m K w - iteratedFDeriv ℝ m K u‖ ≤
      (4 ^ N * (Finset.Iic (N, N + 1)).sup (fun p ↦ SchwartzMap.seminorm ℝ p.1 p.2) K /
        (1 + ‖u‖) ^ k) * ‖w - u‖ := by
  set S := (Finset.Iic (N, N + 1)).sup (fun p ↦ SchwartzMap.seminorm ℝ p.1 p.2) K
  have hbound : ∀ v ∈ closedBall u 1,
      ‖fderiv ℝ (iteratedFDeriv ℝ m K) v‖ ≤ 4 ^ N * S / (1 + ‖u‖) ^ k := fun v hv ↦ by
    rw [norm_fderiv_iteratedFDeriv, le_div_iff₀ (by positivity)]
    have h1 : 1 + ‖u‖ ≤ 2 * (1 + ‖v‖) := by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hv
      have : ‖u‖ ≤ ‖v‖ + ‖u - v‖ := by simpa [add_sub_cancel] using norm_add_le v (u - v)
      linarith [norm_nonneg v]
    have hpow : (1 + ‖u‖) ^ k ≤ 2 ^ k * (1 + ‖v‖) ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 k
    have hsemi := K.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, N + 1)) hk
      (Nat.succ_le_succ hm) v
    have hpow4 : (2 : ℝ) ^ k * 2 ^ N ≤ 4 ^ N :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk) (by positivity)).trans_eq
        (by rw [← mul_pow]; norm_num)
    calc ‖iteratedFDeriv ℝ (m + 1) K v‖ * (1 + ‖u‖) ^ k
        ≤ 2 ^ k * ((1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ (m + 1) K v‖) := by
          calc _ ≤ ‖iteratedFDeriv ℝ (m + 1) K v‖ * (2 ^ k * (1 + ‖v‖) ^ k) := by gcongr
            _ = _ := by ring
      _ ≤ 2 ^ k * (2 ^ N * S) := mul_le_mul_of_nonneg_left hsemi (by positivity)
      _ ≤ 4 ^ N * S := by rw [← mul_assoc]; gcongr
  exact (convex_closedBall u 1).norm_image_sub_le_of_norm_fderiv_le
    (fun v _ ↦ (K.smooth ⊤).differentiable_iteratedFDeriv (mod_cast WithTop.coe_lt_top _) v)
    hbound (mem_closedBall_self zero_le_one) (by rwa [mem_closedBall, dist_eq_norm])

section SchwartzIntegrable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_one_add_norm_pow_mul_iteratedFDeriv (K : 𝓢(E, ℂ)) (k m : ℕ) :
    Integrable (fun x : E ↦ (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ m K x‖) volume := by
  set p := (volume : Measure E).integrablePower
  set S := (Finset.Iic (k + p, m)).sup (fun q ↦ SchwartzMap.seminorm ℝ q.1 q.2) K
  refine ((Measure.integrable_pow_neg_integrablePower (volume : Measure E)).const_mul
    (2 ^ (k + p) * S)).mono'
    (((continuous_const.add continuous_norm).pow k).mul
      ((K.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)).norm).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast,
    le_mul_inv_iff₀ (by positivity)]
  simpa only [pow_add, mul_right_comm] using
    K.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k + p, m)) le_rfl le_rfl x

private lemma exists_dominated_iteratedFDeriv_sub_mul_pow (K : 𝓢(E, ℂ)) (m N : ℕ) (x₀ : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closedBall x₀ 1, ∀ z : E,
      ‖iteratedFDeriv ℝ m K (x - z)‖ * (1 + ‖z‖) ^ N ≤
        C * (1 + ‖x₀ - z‖) ^ (-((volume : Measure E).integrablePower : ℝ)) := by
  set p := (volume : Measure E).integrablePower
  set S := (Finset.Iic (N + p, m)).sup (fun q ↦ SchwartzMap.seminorm ℝ q.1 q.2) K
  refine ⟨(1 + ‖x₀‖) ^ N * (2 ^ (N + p) * (2 ^ (N + p) * S)), by positivity, fun x hx z ↦ ?_⟩
  have h1 : 1 + ‖x₀ - z‖ ≤ 2 * (1 + ‖x - z‖) := by
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hx
    have : ‖x₀ - z‖ ≤ ‖x - z‖ + ‖x₀ - x‖ := by
      simpa [sub_add_sub_cancel'] using norm_add_le (x - z) (x₀ - x)
    linarith [norm_nonneg (x - z)]
  have hsemi := K.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N + p, m)) le_rfl le_rfl (x - z)
  have hpeetre : (1 + ‖z‖) ^ N ≤ (1 + ‖x₀‖) ^ N * (1 + ‖x₀ - z‖) ^ N := by
    simpa [norm_sub_rev] using one_add_norm_pow_le_mul_sub z x₀ N
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, le_mul_inv_iff₀ (by positivity)]
  calc ‖iteratedFDeriv ℝ m K (x - z)‖ * (1 + ‖z‖) ^ N * (1 + ‖x₀ - z‖) ^ p
      ≤ (1 + ‖x₀‖) ^ N * (‖iteratedFDeriv ℝ m K (x - z)‖ * (2 * (1 + ‖x - z‖)) ^ (N + p)) := by
        calc _ ≤ ‖iteratedFDeriv ℝ m K (x - z)‖ * ((1 + ‖x₀‖) ^ N * (1 + ‖x₀ - z‖) ^ N) *
              (1 + ‖x₀ - z‖) ^ p := by gcongr
          _ = (1 + ‖x₀‖) ^ N * (‖iteratedFDeriv ℝ m K (x - z)‖ * (1 + ‖x₀ - z‖) ^ (N + p)) := by
              rw [pow_add]; ring
          _ ≤ _ := by gcongr
    _ = (1 + ‖x₀‖) ^ N * (2 ^ (N + p) *
          ((1 + ‖x - z‖) ^ (N + p) * ‖iteratedFDeriv ℝ m K (x - z)‖)) := by rw [mul_pow]; ring
    _ ≤ (1 + ‖x₀‖) ^ N * (2 ^ (N + p) * (2 ^ (N + p) * S)) := by gcongr

end SchwartzIntegrable

/-! ### Tempered distributions applied to Schwartz convolutions -/

section WeightedJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (E) in
private abbrev JetSpace (N : ℕ) :=
  Π p : Fin (N + 1) × Fin (N + 1), E [×(p.2 : ℕ)]→L[ℝ] ℂ

private def weightedJet (N : ℕ) : 𝓢(E, ℂ) →ₗ[ℂ] (E →ᵇ JetSpace E N) where
  toFun ψ :=
    let B : ℝ := 2 ^ N * (Finset.Iic (N, N)).sup (fun p ↦ SchwartzMap.seminorm ℝ p.1 p.2) ψ
    let f : C(E, JetSpace E N) :=
      ⟨fun x p ↦ ((1 + ‖x‖) ^ (p.1 : ℕ) : ℝ) • iteratedFDeriv ℝ p.2 ψ x,
        continuous_pi fun p ↦ ((continuous_const.add continuous_norm).pow _).smul
          ((ψ.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top))⟩
    have hf : ∀ x : E, ‖f x‖ ≤ B := fun x ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p ↦ by
      dsimp only [f, ContinuousMap.coe_mk]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hpow : (2 : ℝ) ^ (p.1 : ℕ) ≤ 2 ^ N :=
        pow_le_pow_right₀ one_le_two (Nat.le_of_lt_succ p.1.isLt)
      exact (ψ.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, N))
        (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.isLt) x).trans
        (by dsimp only [B]; gcongr)
    BoundedContinuousFunction.mkOfBound f (2 * B) fun x y ↦ by
      rw [dist_eq_norm, two_mul]; exact (norm_sub_le _ _).trans (add_le_add (hf x) (hf y))
  map_add' ψ₁ ψ₂ := by
    ext x p v
    change (((1 + ‖x‖) ^ (p.1 : ℕ) : ℝ) • iteratedFDeriv ℝ p.2 (⇑(ψ₁ + ψ₂)) x) v =
      (((1 + ‖x‖) ^ (p.1 : ℕ) : ℝ) • iteratedFDeriv ℝ p.2 (⇑ψ₁) x) v +
      (((1 + ‖x‖) ^ (p.1 : ℕ) : ℝ) • iteratedFDeriv ℝ p.2 (⇑ψ₂) x) v
    rw [show (⇑(ψ₁ + ψ₂) : E → ℂ) = ⇑ψ₁ + ⇑ψ₂ from rfl,
      iteratedFDeriv_add_apply ((ψ₁.smooth ⊤).of_le (mod_cast le_top)).contDiffAt
        ((ψ₂.smooth ⊤).of_le (mod_cast le_top)).contDiffAt]
    simp [smul_add]
  map_smul' c ψ := by
    ext x p v
    change (((1 + ‖x‖) ^ (p.1 : ℕ) : ℝ) • iteratedFDeriv ℝ p.2 (⇑(c • ψ)) x) v =
      c • ((((1 + ‖x‖) ^ (p.1 : ℕ) : ℝ) • iteratedFDeriv ℝ p.2 (⇑ψ) x) v)
    rw [show (⇑(c • ψ) : E → ℂ) = c • ⇑ψ from rfl,
      iteratedFDeriv_const_smul_apply ((ψ.smooth ⊤).of_le (mod_cast le_top)).contDiffAt]
    simp only [smul_apply]; exact smul_comm _ _ _

private lemma weightedJet_apply (N : ℕ) (ψ : 𝓢(E, ℂ)) (x : E) (p : Fin (N + 1) × Fin (N + 1)) :
    weightedJet N ψ x p = ((1 + ‖x‖) ^ (p.1 : ℕ) : ℝ) • iteratedFDeriv ℝ p.2 ψ x := rfl

private lemma weightedJet_injective (N : ℕ) : Function.Injective (weightedJet (E := E) N) := by
  intro ψ₁ ψ₂ h; ext x
  have hx := congrArg (fun A : E [×0]→L[ℝ] ℂ ↦ A Fin.elim0)
    (congrFun (congrFun (congrArg DFunLike.coe h) x) (⟨0, N.succ_pos⟩, ⟨0, N.succ_pos⟩))
  simpa only [weightedJet_apply, Fin.val_zero, pow_zero, one_smul, iteratedFDeriv_zero_apply]
    using hx

private lemma exists_norm_apply_le_mul_norm_weightedJet {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (u : 𝓢'(E, F)) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ψ : 𝓢(E, ℂ), ‖u ψ‖ ≤ C * ‖weightedJet N ψ‖ := by
  let q : Seminorm ℝ 𝓢(E, ℂ) := (normSeminorm ℝ F).comp (u.restrictScalars ℝ).toLinearMap
  obtain ⟨s, C₀, -, hC₀⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ E ℂ) q
    (by change Continuous fun ψ : 𝓢(E, ℂ) ↦ ‖u ψ‖; exact continuous_norm.comp u.continuous)
  set N : ℕ := s.sup fun p ↦ max p.1 p.2
  refine ⟨N, (C₀ : ℝ), C₀.coe_nonneg, fun ψ ↦ ?_⟩
  have hsemi (p : ℕ × ℕ) (hp : p ∈ s) : SchwartzMap.seminorm ℝ p.1 p.2 ψ ≤ ‖weightedJet N ψ‖ :=
    SchwartzMap.seminorm_le_bound ℝ p.1 p.2 ψ (norm_nonneg _) fun x ↦ by
      let idx : Fin (N + 1) × Fin (N + 1) :=
        (⟨p.1, Nat.lt_succ_of_le <| (le_max_left _ _).trans
            (Finset.le_sup (f := fun r : ℕ × ℕ ↦ max r.1 r.2) hp)⟩,
         ⟨p.2, Nat.lt_succ_of_le <| (le_max_right _ _).trans
            (Finset.le_sup (f := fun r : ℕ × ℕ ↦ max r.1 r.2) hp)⟩)
      have hidx : (1 + ‖x‖) ^ p.1 * ‖iteratedFDeriv ℝ p.2 ψ x‖ ≤ ‖weightedJet N ψ‖ := by
        have := (norm_le_pi_norm (weightedJet N ψ x) idx).trans
          ((weightedJet N ψ).norm_coe_le_norm x)
        rwa [weightedJet_apply, norm_smul, Real.norm_of_nonneg (by positivity)] at this
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg x) (by linarith) p.1) (norm_nonneg _)).trans hidx
  exact (show ‖u ψ‖ ≤ (C₀ : ℝ) * (s.sup (schwartzSeminormFamily ℝ E ℂ)) ψ from hC₀ ψ).trans
    (mul_le_mul_of_nonneg_left
      (Seminorm.finset_sup_apply_le (norm_nonneg (weightedJet N ψ)) hsemi) C₀.coe_nonneg)

private lemma exists_norm_weightedJet_compSubConstCLM_le (K : 𝓢(E, ℂ)) (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : E, ‖weightedJet N (K.compSubConstCLM ℂ y)‖ ≤ M * (1 + ‖y‖) ^ N := by
  set S := (Finset.Iic (N, N)).sup (fun p ↦ SchwartzMap.seminorm ℝ p.1 p.2) K
  refine ⟨2 ^ N * S, by positivity, fun y ↦ (BoundedContinuousFunction.norm_le (by positivity)).2
    fun x ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p ↦ ?_⟩
  rw [weightedJet_apply, show ⇑(K.compSubConstCLM ℂ y) = fun z ↦ K (z - y) from rfl,
    iteratedFDeriv_comp_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hpeetre := one_add_norm_pow_le_mul_sub x y p.1
  have hsemi := K.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, N))
    (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.isLt) (x - y)
  have hpow1 : (1 + ‖y‖) ^ (p.1 : ℕ) ≤ (1 + ‖y‖) ^ N :=
    pow_le_pow_right₀ (by linarith [norm_nonneg y]) (Nat.le_of_lt_succ p.1.isLt)
  have hpow2 : (2 : ℝ) ^ (p.1 : ℕ) ≤ 2 ^ N :=
    pow_le_pow_right₀ one_le_two (Nat.le_of_lt_succ p.1.isLt)
  calc (1 + ‖x‖) ^ (p.1 : ℕ) * ‖iteratedFDeriv ℝ p.2 K (x - y)‖
      ≤ (1 + ‖y‖) ^ (p.1 : ℕ) * ((1 + ‖x - y‖) ^ (p.1 : ℕ) * ‖iteratedFDeriv ℝ p.2 K (x - y)‖) :=
        by rw [← mul_assoc]; gcongr
    _ ≤ (1 + ‖y‖) ^ N * (2 ^ N * S) :=
        mul_le_mul hpow1 (hsemi.trans (by gcongr)) (by positivity) (by positivity)
    _ = 2 ^ N * S * (1 + ‖y‖) ^ N := by ring

private lemma continuous_weightedJet_compSubConstCLM (K : 𝓢(E, ℂ)) (N : ℕ) :
    Continuous fun y : E ↦ weightedJet N (K.compSubConstCLM ℂ y) := by
  set L : ℝ := 4 ^ N * (Finset.Iic (N, N + 1)).sup (fun p ↦ SchwartzMap.seminorm ℝ p.1 p.2) K
  refine continuous_iff_continuousAt.2 fun y ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ?_
  set M : ℝ := L * (1 + ‖y‖) ^ N + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / (2 * M)), lt_min one_pos (by positivity), fun y' hy' ↦ ?_⟩
  have hy'1 : ‖y' - y‖ ≤ 1 := by rw [dist_eq_norm] at hy'; exact (hy'.trans_le (min_le_left _ _)).le
  have hdist : dist (weightedJet N (K.compSubConstCLM ℂ y'))
      (weightedJet N (K.compSubConstCLM ℂ y)) ≤ L * (1 + ‖y‖) ^ N * ‖y' - y‖ := by
    rw [dist_eq_norm]
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p ↦ ?_
    have hsub : (weightedJet N (K.compSubConstCLM ℂ y') -
        weightedJet N (K.compSubConstCLM ℂ y)) x p =
        ((1 + ‖x‖) ^ (p.1 : ℕ) : ℝ) •
          (iteratedFDeriv ℝ p.2 K (x - y') - iteratedFDeriv ℝ p.2 K (x - y)) := by
      change weightedJet N (K.compSubConstCLM ℂ y') x p -
        weightedJet N (K.compSubConstCLM ℂ y) x p = _
      simp only [weightedJet_apply,
        show ⇑(K.compSubConstCLM ℂ y') = fun z ↦ K (z - y') from rfl,
        show ⇑(K.compSubConstCLM ℂ y) = fun z ↦ K (z - y) from rfl,
        iteratedFDeriv_comp_sub, smul_sub]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hmvt : ‖iteratedFDeriv ℝ p.2 K (x - y') - iteratedFDeriv ℝ p.2 K (x - y)‖ ≤
        (L / (1 + ‖x - y‖) ^ (p.1 : ℕ)) * ‖y' - y‖ := by
      simpa [L, sub_sub_sub_cancel_left, norm_sub_rev] using
        norm_iteratedFDeriv_sub_le_of_dist_le K
          (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.isLt)
          (u := x - y) (w := x - y') (by simpa [sub_sub_sub_cancel_left, norm_sub_rev] using hy'1)
    have hpowy : (1 + ‖y‖) ^ (p.1 : ℕ) ≤ (1 + ‖y‖) ^ N :=
      pow_le_pow_right₀ (by linarith [norm_nonneg y]) (Nat.le_of_lt_succ p.1.isLt)
    have hpos : (0 : ℝ) < (1 + ‖x - y‖) ^ (p.1 : ℕ) := by positivity
    calc (1 + ‖x‖) ^ (p.1 : ℕ) * ‖iteratedFDeriv ℝ p.2 K (x - y') - iteratedFDeriv ℝ p.2 K (x - y)‖
        ≤ (1 + ‖y‖) ^ (p.1 : ℕ) * (1 + ‖x - y‖) ^ (p.1 : ℕ) *
            ((L / (1 + ‖x - y‖) ^ (p.1 : ℕ)) * ‖y' - y‖) :=
          mul_le_mul (one_add_norm_pow_le_mul_sub x y p.1) hmvt (norm_nonneg _) (by positivity)
      _ = L * (1 + ‖y‖) ^ (p.1 : ℕ) * ‖y' - y‖ := by field_simp [hpos.ne']
      _ ≤ L * (1 + ‖y‖) ^ N * ‖y' - y‖ := by gcongr
  calc dist (weightedJet N (K.compSubConstCLM ℂ y')) (weightedJet N (K.compSubConstCLM ℂ y))
      ≤ M * (ε / (2 * M)) := hdist.trans <| by
        rw [dist_eq_norm] at hy'
        exact mul_le_mul (by linarith) (hy'.trans_le (min_le_right _ _)).le (norm_nonneg _) hM.le
    _ = ε / 2 := by field_simp [hM.ne']
    _ < ε := half_lt_self hε

private lemma exists_continuousLinearMap_comp_weightedJet_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (u : 𝓢'(E, F)) {N : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (hbound : ∀ ψ : 𝓢(E, ℂ), ‖u ψ‖ ≤ C * ‖weightedJet N ψ‖) (ℓ : F →L[ℝ] ℝ) :
    ∃ g : (E →ᵇ JetSpace E N) →L[ℝ] ℝ, ∀ ψ : 𝓢(E, ℂ), g (weightedJet N ψ) = ℓ (u ψ) := by
  let wjR : 𝓢(E, ℂ) →ₗ[ℝ] (E →ᵇ JetSpace E N) := (weightedJet (E := E) N).restrictScalars ℝ
  let e := LinearEquiv.ofInjective wjR (weightedJet_injective N)
  let g₁ : LinearMap.range wjR →ₗ[ℝ] ℝ :=
    (ℓ.comp (u.restrictScalars ℝ)).toLinearMap ∘ₗ e.symm.toLinearMap
  have hg₁ (ψ : 𝓢(E, ℂ)) : g₁ (e ψ) = ℓ (u ψ) :=
    congrArg (fun φ ↦ ℓ (u φ)) (e.symm_apply_apply ψ)
  have hc : 0 ≤ ‖ℓ‖ * C := by positivity
  obtain ⟨g, hg, -⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm _ g₁
    (p := (‖ℓ‖ * C).toNNReal • normSeminorm ℝ _) (continuous_norm.const_smul _) fun w ↦ by
      obtain ⟨ψ, rfl⟩ := e.surjective w
      rw [hg₁, smul_apply, coe_normSeminorm, NNReal.smul_def, Real.coe_toNNReal _ hc, smul_eq_mul]
      exact (ℓ.le_opNorm _).trans (by rw [mul_assoc]; gcongr; exact hbound ψ)
  exact ⟨g, fun ψ ↦ by have h2 : g (e ψ) = g₁ (e ψ) := hg (e ψ); rwa [hg₁] at h2⟩

/-- The function `y ↦ u (K (· - y))` is continuous for any `u : 𝓢'(E, F)` and `K : 𝓢(E, ℂ)`. -/
theorem continuous_apply_compSubConstCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (u : 𝓢'(E, F)) (K : 𝓢(E, ℂ)) : Continuous fun y : E ↦ u (K.compSubConstCLM ℂ y) := by
  obtain ⟨N, C, hC0, hbound⟩ := exists_norm_apply_le_mul_norm_weightedJet u
  refine continuous_iff_continuousAt.2 fun y ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1
    ((continuous_weightedJet_compSubConstCLM K N).continuousAt (x := y))
    (ε / (C + 1)) (by positivity)
  refine ⟨δ, hδ, fun y' hy' ↦ ?_⟩
  rw [dist_eq_norm, ← map_sub]
  calc ‖u (K.compSubConstCLM ℂ y' - K.compSubConstCLM ℂ y)‖
      ≤ C * (ε / (C + 1)) := (hbound _).trans <| by
        rw [map_sub, ← dist_eq_norm]; gcongr; exact (hδε hy').le
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

/-- The function `y ↦ u (K (· - y))` has polynomial growth for any `u : 𝓢'(E, F)` and `K`. -/
theorem exists_polyBound_apply_compSubConstCLM {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (u : 𝓢'(E, F)) (K : 𝓢(E, ℂ)) :
    ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ y : E, ‖u (K.compSubConstCLM ℂ y)‖ ≤ A * (1 + ‖y‖) ^ N := by
  obtain ⟨N, C, hC0, hbound⟩ := exists_norm_apply_le_mul_norm_weightedJet u
  obtain ⟨M, hM0, hM⟩ := exists_norm_weightedJet_compSubConstCLM_le K N
  exact ⟨N, C * M, by positivity, fun y ↦
    ((hbound _).trans (mul_le_mul_of_nonneg_left (hM y) hC0)).trans_eq (by ring)⟩

/-- The function `x ↦ u (y ↦ K (x - y))` is continuous for any `u : 𝓢'(E, F)` and `K`. -/
theorem continuous_apply_reflectTranslateCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (u : 𝓢'(E, F)) (K : 𝓢(E, ℂ)) : Continuous fun x : E ↦ u (K.reflectTranslateCLM ℂ x) := by
  simpa only [SchwartzMap.reflectTranslateCLM, ContinuousLinearMap.comp_apply] using
    continuous_apply_compSubConstCLM u
      (K.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := E)))

/-- The function `x ↦ u (y ↦ K (x - y))` has polynomial growth for any `u : 𝓢'(E, F)` and `K`. -/
theorem exists_polyBound_apply_reflectTranslateCLM {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (u : 𝓢'(E, F)) (K : 𝓢(E, ℂ)) :
    ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ x : E, ‖u (K.reflectTranslateCLM ℂ x)‖ ≤ A * (1 + ‖x‖) ^ N := by
  simpa only [SchwartzMap.reflectTranslateCLM, ContinuousLinearMap.comp_apply] using
    exists_polyBound_apply_compSubConstCLM u
      (K.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := E)))

end WeightedJet

section ConvolutionPairing

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **Commutation of a tempered distribution with Schwartz convolution.** For `u : 𝓢'(E, F)` and
`η, K : 𝓢(E, ℂ)`, `u (η ⋆ K) = ∫ t, η t • u (K (· - t))`. -/
theorem integral_smul_compSubConstCLM (u : 𝓢'(E, F)) (η K : 𝓢(E, ℂ)) :
    u (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) η K) =
      ∫ t : E, η t • u (K.compSubConstCLM ℂ t) := by
  classical
  have _ (m : ℕ) : FiniteDimensional ℝ (E [×m]→L[ℝ] ℂ) :=
    Module.Finite.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
      ContinuousMultilinearMap.toMultilinearMap_injective
  have _ (m : ℕ) : CompleteSpace (E [×m]→L[ℝ] ℂ) := FiniteDimensional.completeSpace ℝ _
  obtain ⟨N, C, hC0, hbound⟩ := exists_norm_apply_le_mul_norm_weightedJet u
  obtain ⟨M, hM0, hM⟩ := exists_norm_weightedJet_compSubConstCLM_le K N
  let Θ : E → E →ᵇ JetSpace E N := fun y ↦ weightedJet N (K.compSubConstCLM ℂ y)
  have hηN : Integrable (fun y : E ↦ (1 + ‖y‖) ^ N * ‖η y‖) volume := by
    simpa only [norm_iteratedFDeriv_zero] using
      integrable_one_add_norm_pow_mul_iteratedFDeriv η N 0
  have hηΘ : Integrable (fun y : E ↦ η y • Θ y) volume :=
    (hηN.const_mul M).mono'
      (η.continuous.smul (continuous_weightedJet_compSubConstCLM K N)).aestronglyMeasurable
      (.of_forall fun y ↦ by rw [norm_smul]; nlinarith [hM y, norm_nonneg (η y)])
  have hηu : Integrable (fun y : E ↦ η y • u (K.compSubConstCLM ℂ y)) volume :=
    (hηN.const_mul (C * M)).mono'
      (η.continuous.smul (continuous_apply_compSubConstCLM u K)).aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [norm_smul]
        have := (hbound _).trans (mul_le_mul_of_nonneg_left (hM y) hC0)
        nlinarith [norm_nonneg (η y)])
  have hint : ∫ y : E, η y • Θ y =
      weightedJet N (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) η K) := by
    ext x p : 2
    have hL := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun q : Fin (N + 1) × Fin (N + 1) ↦
        E [×(q.2 : ℕ)]→L[ℝ] ℂ) p).comp
      (BoundedContinuousFunction.evalCLM ℝ x)).integral_comp_comm hηΘ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      BoundedContinuousFunction.evalCLM_apply] at hL
    rw [← hL, weightedJet_apply]
    have hconv_eq : (⇑(SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) η K) : E → ℂ) =
        (⇑η) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] (⇑K) := by
      ext z; rw [SchwartzMap.convolution_apply, convolution_def, convolution_def]; rfl
    have hdom (m : ℕ) (_ : (m : ℕ∞) ≤ ⊤) : ∃ φ : E → ℝ, Integrable φ volume ∧
        ∀ z h : E, ‖h‖ ≤ 1 → ‖iteratedFDeriv ℝ m K (z + h)‖ ≤ φ z := by
      obtain ⟨D, -, hD⟩ := exists_dominated_iteratedFDeriv_sub_mul_pow K m 0 0
      exact ⟨fun z ↦ D * (1 + ‖z‖) ^ (-((volume : Measure E).integrablePower : ℝ)),
        (Measure.integrable_pow_neg_integrablePower (volume : Measure E)).const_mul D,
        fun z h hh ↦ by
          simpa [sub_neg_eq_add, add_comm] using
            hD h (by simpa [mem_closedBall, dist_eq_norm] using hh) (-z)⟩
    have hder := MeasureTheory.iteratedFDeriv_convolution_right_of_dominated
      (ContinuousLinearMap.mul ℝ ℂ) η.continuous.aestronglyMeasurable
      (.of_forall fun t ↦ η.norm_le_seminorm ℝ t) (K.smooth ⊤) hdom (n := p.2) (mod_cast le_top)
    rw [hconv_eq, hder, convolution_def, ← integral_smul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_); ext v
    change η y • (((1 + ‖x‖) ^ (p.1 : ℕ) : ℝ) •
        iteratedFDeriv ℝ p.2 (fun z ↦ K (z - y)) x) v =
      ((1 + ‖x‖) ^ (p.1 : ℕ) : ℝ) • (η y * iteratedFDeriv ℝ p.2 K (x - y) v)
    rw [iteratedFDeriv_comp_sub]; simp only [smul_apply, smul_eq_mul, Complex.real_smul]; ring
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ ↦ ?_
  rw [← ℓ.integral_comp_comm hηu]
  obtain ⟨g, hg⟩ := exists_continuousLinearMap_comp_weightedJet_eq u hC0 hbound ℓ
  calc ℓ (u (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) η K))
      = ∫ y : E, g (η y • Θ y) := by rw [← hg, ← hint, g.integral_comp_comm hηΘ]
    _ = ∫ y : E, ℓ (η y • u (K.compSubConstCLM ℂ y)) := integral_congr_ae (.of_forall fun y ↦ by
          dsimp only
          have h1 : η y • Θ y = weightedJet N (η y • K.compSubConstCLM ℂ y) := by simp [Θ]
          rw [h1, hg, map_smul])

/-- **Reflect-translate convolution identity.**
`u ((η ⋆ K) (x - ·)) = ∫ t, η (x - t) • u (K (t - ·))`. -/
theorem apply_reflectTranslateCLM_convolution (u : 𝓢'(E, F)) (η K : 𝓢(E, ℂ)) (x : E) :
    u ((SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) η K).reflectTranslateCLM ℂ x) =
      ∫ t : E, η (x - t) • u (K.reflectTranslateCLM ℂ t) := by
  let Kneg : 𝓢(E, ℂ) :=
    K.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := E))
  have hconv :
      (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) η K).reflectTranslateCLM ℂ x =
      SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) (η.reflectTranslateCLM ℂ x) Kneg := by
    ext y
    simp only [SchwartzMap.reflectTranslateCLM_apply, SchwartzMap.convolution_apply,
      convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← MeasureTheory.integral_sub_left_eq_self (fun s ↦ η s * K (x - y - s)) volume x]
    refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only
    have hKneg : Kneg (y - t) = K (t - y) := by change K (-(y - t)) = K (t - y); rw [neg_sub]
    rw [hKneg, show x - y - (x - t) = t - y by abel]
  rw [hconv, integral_smul_compSubConstCLM]
  exact integral_congr_ae (.of_forall fun t ↦ by simp [Kneg, SchwartzMap.reflectTranslateCLM])

/-- **Fourier multiplier pairing identity.** For `u : 𝓢'(E, F)` and `σ, ψ : 𝓢(E, ℂ)`,
`(T_σ u) ψ = ∫ x, ψ x • u (y ↦ 𝓕⁻ σ (x - y))`. -/
theorem fourierMultiplierCLM_apply_eq_integral_reflectTranslateCLM (u : 𝓢'(E, F))
    (σ ψ : 𝓢(E, ℂ)) :
    fourierMultiplierCLM F σ u ψ = ∫ x : E, ψ x • u ((𝓕⁻ σ).reflectTranslateCLM ℂ x) := by
  rw [fourierMultiplierCLM_apply_apply]
  have hconv : 𝓕 (SchwartzMap.smulLeftCLM ℂ (σ : E → ℂ) (𝓕⁻ ψ)) =
      SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) ψ (𝓕 σ) := by
    ext y
    rw [SchwartzMap.fourier_smulLeftCLM_apply (F := ℂ), FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.convolution_apply, convolution_def,
      ← MeasureTheory.integral_sub_left_eq_self (fun t ↦ 𝓕 σ t • ψ (y - t)) volume y]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [sub_sub_cancel, mul_comm])
  have hrefl (x : E) : (𝓕 σ).compSubConstCLM ℂ x = (𝓕⁻ σ).reflectTranslateCLM ℂ x := by
    ext y; simp [Real.fourierInv_eq_fourier_neg, SchwartzMap.fourier_coe,
      SchwartzMap.fourierInv_coe, neg_sub]
  rw [hconv, integral_smul_compSubConstCLM]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hrefl x])

/-- **Littlewood–Paley block pairing identity.** -/
theorem littlewoodPaleyBlock_apply_eq_integral (φ : ContDiffBump (0 : E)) (j : ℕ)
    (u : 𝓢'(E, F)) (ψ : 𝓢(E, ℂ)) :
    littlewoodPaleyBlock F φ j u ψ =
      ∫ x : E, ψ x •
        u ((𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartzPeetreMaximal j)).reflectTranslateCLM ℂ x)
          := by
  have hcoe : (⇑(φ.inhomogeneousLittlewoodPaleySchwartzPeetreMaximal j) : E → ℂ) =
      fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) :=
    funext (φ.inhomogeneousLittlewoodPaleySchwartz_apply_peetre_maximal j)
  rw [littlewoodPaleyBlock_apply, ← hcoe]
  exact fourierMultiplierCLM_apply_eq_integral_reflectTranslateCLM u _ ψ

/-- Evaluating `u` against the reflect-translated convolution of two Littlewood–Paley kernels
agrees with evaluating `Δₖ u` against the reflect-translated first kernel. -/
theorem apply_reflectTranslateCLM_convolution_lp (φ' φ : ContDiffBump (0 : E)) (j k : ℕ)
    (u : 𝓢'(E, F)) (x : E) :
    u ((SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ)
        (𝓕⁻ (φ'.inhomogeneousLittlewoodPaleySchwartzPeetreMaximal j))
        (𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartzPeetreMaximal k))).reflectTranslateCLM ℂ x) =
      (littlewoodPaleyBlock F φ k u)
        ((𝓕⁻ (φ'.inhomogeneousLittlewoodPaleySchwartzPeetreMaximal j)).reflectTranslateCLM ℂ x)
          := by
  rw [apply_reflectTranslateCLM_convolution, littlewoodPaleyBlock_apply_eq_integral]
  exact integral_congr_ae (.of_forall fun t ↦ by simp)

end ConvolutionPairing

/-! ### Euclidean Peetre maximal function -/

section PeetreMaxBasic

variable {E F : Type*} [NormedAddCommGroup E]

/-- The **Euclidean Peetre maximal function** of `f` with decay exponent `a` and scale `R`:
`M_{a, R} f(x) = sup_{y ∈ E} ‖f(x - y)‖ₑ / (1 + R ‖y‖)^a`. -/
def peetreMax [ENorm F] (a R : ℝ) (f : E → F) (x : E) : ℝ≥0∞ :=
  ⨆ y : E, ‖f (x - y)‖ₑ / ENNReal.ofReal ((1 + R * ‖y‖) ^ a)

theorem peetreMax_def [ENorm F] (a R : ℝ) (f : E → F) (x : E) :
    peetreMax a R f x = ⨆ y : E, ‖f (x - y)‖ₑ / ENNReal.ofReal ((1 + R * ‖y‖) ^ a) := (rfl)

/-- Equivalent form `M_{a, R} f(x) = sup_{z ∈ E} ‖f(z)‖ₑ / (1 + R ‖x - z‖)^a`. -/
theorem peetreMax_eq_iSup_sub [ENorm F] (a R : ℝ) (f : E → F) (x : E) :
    peetreMax a R f x = ⨆ z : E, ‖f z‖ₑ / ENNReal.ofReal ((1 + R * ‖x - z‖) ^ a) := by
  rw [peetreMax_def]; exact (Equiv.subLeft x).iSup_congr fun z ↦ by simp [sub_sub_cancel]

@[simp]
theorem peetreMax_zero [SeminormedAddCommGroup F] (a R : ℝ) (x : E) :
    peetreMax a R (0 : E → F) x = 0 := by
  simp [peetreMax_def]

/-- Positive homogeneity of the Peetre maximal function under scalar multiplication. -/
theorem peetreMax_smul {𝕜 : Type*} [NormedField 𝕜] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (a R : ℝ) (c : 𝕜) (f : E → F) (x : E) :
    peetreMax a R (fun z ↦ c • f z) x = ‖c‖ₑ * peetreMax a R f x := by
  simp only [peetreMax_def, eNorm_smul, div_eq_mul_inv, mul_assoc]; rw [ENNReal.mul_iSup]

/-- Translation equivariance of the Peetre maximal function. -/
theorem peetreMax_translate [ENorm F] (a R : ℝ) (f : E → F) (x x₀ : E) :
    peetreMax a R (fun z ↦ f (z + x₀)) x = peetreMax a R f (x + x₀) := by
  simp only [peetreMax_def]; congr 1; ext y; rw [sub_add_eq_add_sub]

/-- Pointwise dominance: `‖f x‖ₑ ≤ M_{a, R} f(x)`. -/
theorem enorm_le_peetreMax [ENorm F] (a R : ℝ) (f : E → F) (x : E) :
    ‖f x‖ₑ ≤ peetreMax a R f x := by
  rw [peetreMax_def]
  exact le_trans (by simp)
    (le_iSup (fun y : E ↦ ‖f (x - y)‖ₑ / ENNReal.ofReal ((1 + R * ‖y‖) ^ a)) 0)

/-- Weighted pointwise bound: `‖f (x - y)‖ₑ ≤ M_{a, R} f(x) * (1 + R ‖y‖)^a` for `0 ≤ R`. -/
theorem enorm_le_peetreMax_mul [ENorm F] {a R : ℝ} (hR : 0 ≤ R) (f : E → F) (x y : E) :
    ‖f (x - y)‖ₑ ≤ peetreMax a R f x * ENNReal.ofReal ((1 + R * ‖y‖) ^ a) := by
  refine (ENNReal.div_le_iff_le_mul (.inl (ENNReal.ofReal_pos.2 (by positivity)).ne')
    (.inl ENNReal.ofReal_ne_top)).1 ?_
  rw [peetreMax_def]
  exact le_iSup (fun z : E ↦ ‖f (x - z)‖ₑ / ENNReal.ofReal ((1 + R * ‖z‖) ^ a)) y

/-- Peetre's shift inequality: `M_{a, R} f(x - y) ≤ (1 + R ‖y‖)^a * M_{a, R} f(x)`. -/
theorem peetreMax_sub_le [ENorm F] {a R : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R) (f : E → F) (x y : E) :
    peetreMax a R f (x - y) ≤ ENNReal.ofReal ((1 + R * ‖y‖) ^ a) * peetreMax a R f x := by
  rw [peetreMax_def]; refine iSup_le fun w ↦ ?_
  refine (ENNReal.div_le_iff_le_mul (.inl (ENNReal.ofReal_pos.2 (by positivity)).ne')
    (.inl ENNReal.ofReal_ne_top)).2 ?_
  have htri : 1 + R * ‖y + w‖ ≤ (1 + R * ‖y‖) * (1 + R * ‖w‖) := by
    have := mul_le_mul_of_nonneg_left (norm_add_le y w) hR
    nlinarith [mul_nonneg hR (norm_nonneg y), mul_nonneg hR (norm_nonneg w)]
  have hpow : ENNReal.ofReal ((1 + R * ‖y + w‖) ^ a) ≤
      ENNReal.ofReal ((1 + R * ‖y‖) ^ a) * ENNReal.ofReal ((1 + R * ‖w‖) ^ a) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) htri ha)
  rw [sub_sub]
  calc ‖f (x - (y + w))‖ₑ ≤ peetreMax a R f x *
          (ENNReal.ofReal ((1 + R * ‖y‖) ^ a) * ENNReal.ofReal ((1 + R * ‖w‖) ^ a)) :=
        (enorm_le_peetreMax_mul hR f x (y + w)).trans (by gcongr)
    _ = ENNReal.ofReal ((1 + R * ‖y‖) ^ a) * peetreMax a R f x *
          ENNReal.ofReal ((1 + R * ‖w‖) ^ a) := by ring

/-- Dilation scaling: `M_{a, R} f(x) = M_{a, 1} (f (R⁻¹ • ·)) (R • x)` for `R > 0`. -/
theorem peetreMax_dilation [NormedSpace ℝ E] [ENorm F] (a : ℝ) {R : ℝ} (hR : 0 < R)
    (f : E → F) (x : E) :
    peetreMax a R f x = peetreMax a 1 (fun z ↦ f (R⁻¹ • z)) (R • x) := by
  simp only [peetreMax_def]
  refine (smulCLE hR.ne').toEquiv.iSup_congr fun y ↦ ?_
  change ‖f (R⁻¹ • (R • x - R • y))‖ₑ / ENNReal.ofReal ((1 + 1 * ‖R • y‖) ^ a) =
    ‖f (x - y)‖ₑ / ENNReal.ofReal ((1 + R * ‖y‖) ^ a)
  rw [← smul_sub, inv_smul_smul₀ hR.ne', one_mul, norm_smul, Real.norm_of_nonneg hR.le]

/-- For a continuous function `f`, `peetreMax a R f` is lower semicontinuous. -/
theorem lowerSemicontinuous_peetreMax [TopologicalSpace F] [ContinuousENorm F] (a R : ℝ)
    {f : E → F} (hf : Continuous f) : LowerSemicontinuous (peetreMax a R f) := by
  have hterm (y : E) :
      LowerSemicontinuous fun x : E ↦ ‖f (x - y)‖ₑ / ENNReal.ofReal ((1 + R * ‖y‖) ^ a) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]; intro t
    have hcont : Continuous fun x : E ↦ ‖f (x - y)‖ₑ :=
      continuous_eNorm.comp (hf.comp (continuous_id.sub continuous_const))
    set c : ℝ≥0∞ := ENNReal.ofReal ((1 + R * ‖y‖) ^ a)
    rcases eq_or_ne c 0 with hc | hc
    · have hpre : (fun x : E ↦ ‖f (x - y)‖ₑ / c) ⁻¹' Ioi t =
          if t < ⊤ then (fun x : E ↦ ‖f (x - y)‖ₑ) ⁻¹' Ioi 0 else ∅ := by
        ext x; simp only [mem_preimage, mem_Ioi, hc]
        split_ifs with ht
        · rcases eq_or_ne ‖f (x - y)‖ₑ 0 with h0 | h0
          · simp [h0]
          · simp [ENNReal.div_zero h0, ht, pos_iff_ne_zero.2 h0]
        · simp [top_le_iff.1 (not_lt.1 ht)]
      rw [hpre]; split_ifs
      · exact isOpen_Ioi.preimage hcont
      · exact isOpen_empty
    · have hpre : (fun x : E ↦ ‖f (x - y)‖ₑ / c) ⁻¹' Ioi t =
          (fun x : E ↦ ‖f (x - y)‖ₑ) ⁻¹' Ioi (t * c) := by
        ext x; exact ENNReal.lt_div_iff_mul_lt (.inl hc) (.inl ENNReal.ofReal_ne_top)
      rw [hpre]; exact isOpen_Ioi.preimage hcont
  rw [show peetreMax a R f = fun x ↦ ⨆ y : E, ‖f (x - y)‖ₑ / ENNReal.ofReal ((1 + R * ‖y‖) ^ a)
    from funext fun x ↦ peetreMax_def a R f x]
  exact lowerSemicontinuous_iSup hterm

/-- For a continuous function `f`, `peetreMax a R f` is Borel measurable. -/
theorem measurable_peetreMax [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F]
    [ContinuousENorm F] (a R : ℝ) {f : E → F} (hf : Continuous f) :
    Measurable (peetreMax a R f) :=
  (lowerSemicontinuous_peetreMax a R hf).measurable

/-- The `L^∞` endpoint bound: for `0 ≤ a`, `0 ≤ R`, and continuous `f`,
`‖M_{a, R} f‖_∞ ≤ ‖f‖_∞`. -/
theorem eLpNorm_peetreMax_top_le [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SeminormedAddCommGroup F] {a R : ℝ}
    (ha : 0 ≤ a) (hR : 0 ≤ R) {f : E → F} (hf : Continuous f) :
    eLpNorm (peetreMax a R f) ⊤ (volume : Measure E) ≤ eLpNorm f ⊤ volume := by
  have hpt : ∀ z : E, ‖f z‖ₑ ≤ eLpNormEssSup f (volume : Measure E) := fun z ↦ by
    by_contra hlt; push Not at hlt
    have hpos := (isOpen_Ioi.preimage (continuous_eNorm.comp hf)).measure_pos volume ⟨z, hlt⟩
    have hae : ∀ᵐ w ∂(volume : Measure E), ‖f w‖ₑ ≤ eLpNormEssSup f volume := ae_le_eLpNormEssSup
    rw [ae_iff] at hae; exact hpos.ne' (by convert hae using 2; ext w; simp [not_le])
  rw [eLpNorm_exponent_top (measurable_peetreMax a R hf).aestronglyMeasurable,
    eLpNorm_exponent_top hf.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ ?_)
  rw [eNorm_eq_self, peetreMax_def]; refine iSup_le fun y ↦ ?_
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + R * ‖y‖) ^ a) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (Real.one_le_rpow (by linarith [mul_nonneg hR (norm_nonneg y)]) ha)
  exact (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le h1)).trans (hpt (x - y))

end PeetreMaxBasic

/-! ### Pointwise Peetre control of convolution -/

section PeetreConvolution

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Pointwise Peetre control of convolution.** For `0 ≤ R`, `K : 𝓢(E, ℂ)`, and `f : E → F`,
`‖∫ y, K (x - y) • f y‖ₑ ≤ (∫⁻ y, ‖K y‖ₑ * (1 + R ‖y‖)^a) * M_{a, R} f(x)`. -/
theorem enorm_integral_schwartz_mul_le_peetreMax {a R : ℝ} (hR : 0 ≤ R) (K : 𝓢(E, ℂ))
    (f : E → F) (x : E) :
    ‖∫ y : E, K (x - y) • f y‖ₑ ≤
      (∫⁻ y : E, ‖K y‖ₑ * ENNReal.ofReal ((1 + R * ‖y‖) ^ a)) * peetreMax a R f x := by
  have heq : (∫ y : E, K (x - y) • f y) = ∫ y : E, K y • f (x - y) := by
    rw [← MeasureTheory.integral_sub_left_eq_self (fun y ↦ K y • f (x - y)) volume x]
    congr 1; ext y; rw [sub_sub_cancel]
  rw [heq]
  have hm : AEMeasurable (fun y : E ↦ ‖K y‖ₑ * ENNReal.ofReal ((1 + R * ‖y‖) ^ a)) volume :=
    (K.continuous.eNorm.measurable.mul (ENNReal.continuous_ofReal.measurable.comp
      (((continuous_const.add (continuous_const.mul continuous_norm)).rpow_const
        fun y ↦ Or.inl (by dsimp; linarith [mul_nonneg hR (norm_nonneg y)])).measurable))
    ).aemeasurable
  calc ‖∫ y : E, K y • f (x - y)‖ₑ
      ≤ ∫⁻ y : E, ‖K y • f (x - y)‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y : E, ‖K y‖ₑ * ENNReal.ofReal ((1 + R * ‖y‖) ^ a) * peetreMax a R f x :=
        lintegral_mono fun y ↦ by
          rw [eNorm_smul, mul_assoc, mul_comm (ENNReal.ofReal _)]
          gcongr; exact enorm_le_peetreMax_mul hR f x y
    _ = (∫⁻ y : E, ‖K y‖ₑ * ENNReal.ofReal ((1 + R * ‖y‖) ^ a)) * peetreMax a R f x :=
        lintegral_mul_const'' _ hm

/-- **Scale invariance of the weighted `L¹` integral of a dilated kernel.** -/
theorem lintegral_enorm_dilate_mul_weight {a R : ℝ} (hR : 0 < R) (K : E → ℂ) :
    ∫⁻ y : E, ‖(R ^ finrank ℝ E : ℝ) • K (R • y)‖ₑ * ENNReal.ofReal ((1 + R * ‖y‖) ^ a) =
      ∫⁻ z : E, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖) ^ a) := by
  have h1 : (fun y : E ↦ ‖(R ^ finrank ℝ E : ℝ) • K (R • y)‖ₑ *
      ENNReal.ofReal ((1 + R * ‖y‖) ^ a)) =
      fun y ↦ ENNReal.ofReal (R ^ finrank ℝ E) *
        (‖K (R • y)‖ₑ * ENNReal.ofReal ((1 + ‖R • y‖) ^ a)) :=
    funext fun y ↦ by
      rw [eNorm_smul, Real.eNorm_eq_ofReal (by positivity), norm_smul, Real.norm_of_nonneg hR.le,
        mul_assoc]
  rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Measure.lintegral_comp_smul volume (fun z ↦ ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖) ^ a)) hR.ne',
    ← mul_assoc, abs_of_pos (inv_pos.2 (pow_pos hR _)), ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), ENNReal.ofReal_one, one_mul]

/-- The weighted `L¹` integral `∫⁻ z, ‖K z‖ₑ * (1 + ‖z‖)^a` of a Schwartz function is finite. -/
theorem lintegral_enorm_schwartz_mul_weight_ne_top (K : 𝓢(E, ℂ)) (a : ℝ) :
    ∫⁻ z : E, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖) ^ a) ≠ ∞ := by
  set N : ℕ := ⌈max a 0⌉₊
  have haN : a ≤ (N : ℝ) := (le_max_left a 0).trans (Nat.le_ceil _)
  refine ((lintegral_mono fun z ↦ ?_).trans_lt
    (integrable_one_add_norm_pow_mul_iteratedFDeriv K N 0).hasFiniteIntegral).ne
  rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_mul (by positivity),
    norm_iteratedFDeriv_zero, mul_comm, ← ofReal_norm]
  gcongr; rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) haN

end PeetreConvolution

/-! ### Peetre's maximal inequality (`0 < p < ∞`, `a > n / p`) -/

section PeetreMaximalInequality

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma rpow_add_le_two_rpow_mul {r : ℝ} (hr : 0 < r) (A B : ℝ≥0∞) :
    (A + B) ^ r ≤ 2 ^ r * (A ^ r + B ^ r) := by
  have h1 : A + B ≤ 2 * max A B := by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc (A + B) ^ r ≤ 2 ^ r * (max A B) ^ r :=
        (ENNReal.rpow_le_rpow h1 hr.le).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hr.le)
    _ ≤ 2 ^ r * (A ^ r + B ^ r) := by
        gcongr; rcases le_total A B with h | h
        · rw [max_eq_right h]; exact le_add_left le_rfl
        · rw [max_eq_left h]; exact le_add_right le_rfl

private lemma continuous_integral_schwartz_smul (K : 𝓢(E, ℂ)) {f : E → F} (hf : Continuous f)
    {N : ℕ} {A : ℝ} (hpoly : ∀ z, ‖f z‖ ≤ A * (1 + ‖z‖) ^ N) :
    Continuous fun x : E ↦ ∫ y : E, K (x - y) • f y := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  obtain ⟨C, hC0, hC⟩ := exists_dominated_iteratedFDeriv_sub_mul_pow K 0 N x₀
  refine continuousAt_of_dominated
    (.of_forall fun x ↦ ((K.continuous.comp (continuous_const.sub continuous_id)).smul hf
      ).aestronglyMeasurable)
    ?_ (((Measure.integrable_pow_neg_integrablePower (volume : Measure E)).comp_sub_left x₀
      ).const_mul (max A 0 * C))
    (.of_forall fun y ↦
      ((K.continuous.comp (continuous_id.sub continuous_const)).smul continuous_const).continuousAt)
  filter_upwards [ball_mem_nhds x₀ one_pos] with x hx
  refine .of_forall fun y ↦ ?_
  rw [norm_smul]
  have h0 := hC x (ball_subset_closedBall hx) y; rw [norm_iteratedFDeriv_zero] at h0
  calc ‖K (x - y)‖ * ‖f y‖ ≤ max A 0 * (‖K (x - y)‖ * (1 + ‖y‖) ^ N) := by
        have := (hpoly y).trans (mul_le_mul_of_nonneg_right (le_max_left A 0) (by positivity))
        nlinarith [norm_nonneg (K (x - y))]
    _ ≤ max A 0 * C * (1 + ‖x₀ - y‖) ^ (-((volume : Measure E).integrablePower : ℝ)) := by
        rw [mul_assoc]; gcongr

private lemma exists_enorm_sub_le_peetreMax_of_reproducing (η : 𝓢(E, ℂ)) (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : E → F}, Continuous f →
      (∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ z, ‖f z‖ ≤ A * (1 + ‖z‖) ^ N) →
      (∀ x, f x = ∫ z : E, η (x - z) • f z) →
      ∀ u w : E, ‖w - u‖ ≤ 1 →
        ‖f u - f w‖ₑ ≤ ENNReal.ofReal (C * ‖w - u‖) * peetreMax a 1 f u := by
  set p := (volume : Measure E).integrablePower
  set K₀ : ℕ := ⌈a⌉₊ + p
  set M : ℝ := 4 ^ K₀ * (Finset.Iic (K₀, K₀ + 1)).sup (fun q ↦ SchwartzMap.seminorm ℝ q.1 q.2) η
  set Ip : ℝ≥0∞ := ∫⁻ t : E, ENNReal.ofReal ((1 + ‖t‖) ^ (-(p : ℝ)))
  have hIp_top : Ip ≠ ⊤ := by
    have hi := (Measure.integrable_pow_neg_integrablePower (volume : Measure E)).hasFiniteIntegral
    rw [HasFiniteIntegral] at hi
    have heq : Ip = ∫⁻ t : E, ‖(1 + ‖t‖) ^ (-(p : ℝ))‖ₑ :=
      lintegral_congr fun t ↦ (Real.eNorm_eq_ofReal (by positivity)).symm
    exact (heq ▸ hi).ne
  refine ⟨M * Ip.toReal, by positivity, fun {f} hf ⟨N, A, hA, hpoly⟩ hrep u w huw ↦ ?_⟩
  have hint (x : E) : Integrable (fun z : E ↦ η (x - z) • f z) volume := by
    obtain ⟨C₀, hC₀0, hC₀⟩ := exists_dominated_iteratedFDeriv_sub_mul_pow η 0 N x
    refine (((Measure.integrable_pow_neg_integrablePower (volume : Measure E)).comp_sub_left x
      ).const_mul (A * C₀)).mono'
      ((η.continuous.comp (continuous_const.sub continuous_id)).smul hf).aestronglyMeasurable
      (.of_forall fun z ↦ by
        rw [norm_smul]
        have h0 := hC₀ x (mem_closedBall_self zero_le_one) z; rw [norm_iteratedFDeriv_zero] at h0
        have := hpoly z
        calc ‖η (x - z)‖ * ‖f z‖ ≤ A * (‖η (x - z)‖ * (1 + ‖z‖) ^ N) := by
              nlinarith [norm_nonneg (η (x - z))]
          _ ≤ A * C₀ * (1 + ‖x - z‖) ^ (-(p : ℝ)) := by rw [mul_assoc]; gcongr)
  have hsub : f u - f w = ∫ z : E, (η (u - z) - η (w - z)) • f z := by
    rw [hrep u, hrep w, ← integral_sub (hint u) (hint w)]
    exact integral_congr_ae (.of_forall fun z ↦ (sub_smul _ _ _).symm)
  have hm : AEMeasurable (fun z : E ↦ ENNReal.ofReal ((1 + ‖u - z‖) ^ (-(p : ℝ)))) volume :=
    (ENNReal.continuous_ofReal.measurable.comp
      (((continuous_const.add (continuous_const.sub continuous_id).norm).rpow_const
        fun z ↦ Or.inl (by dsimp; positivity)).measurable)).aemeasurable
  rw [hsub]
  calc ‖∫ z : E, (η (u - z) - η (w - z)) • f z‖ₑ
      ≤ ∫⁻ z : E, ‖(η (u - z) - η (w - z)) • f z‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ z : E, ENNReal.ofReal (M * ‖w - u‖) * ENNReal.ofReal ((1 + ‖u - z‖) ^ (-(p : ℝ))) *
          peetreMax a 1 f u := lintegral_mono fun z ↦ by
        have hηdiff : ‖η (u - z) - η (w - z)‖ ≤ M * ‖w - u‖ / (1 + ‖u - z‖) ^ K₀ := by
          have hmvt := norm_iteratedFDeriv_sub_le_of_dist_le η (N := K₀) le_rfl (Nat.zero_le _)
            (u := u - z) (w := w - z) (by simpa [sub_sub_sub_cancel_right] using huw)
          rw [norm_sub_rev (η (u - z)),
            ← (continuousMultilinearCurryFin0 ℝ E ℂ).symm.norm_map (η (w - z) - η (u - z)),
            map_sub]
          simpa [M, iteratedFDeriv_zero_eq_comp, sub_sub_sub_cancel_right, div_mul_eq_mul_div]
            using hmvt
        have hfz : ‖f z‖ₑ ≤ peetreMax a 1 f u * ENNReal.ofReal ((1 + ‖u - z‖) ^ a) := by
          simpa [sub_sub_cancel, one_mul] using enorm_le_peetreMax_mul zero_le_one f u (u - z)
        have hpow : (1 + ‖u - z‖) ^ a / (1 + ‖u - z‖) ^ K₀ ≤ (1 + ‖u - z‖) ^ (-(p : ℝ)) := by
          have hpos : (0 : ℝ) < 1 + ‖u - z‖ := by positivity
          rw [← Real.rpow_natCast (1 + ‖u - z‖) K₀, div_le_iff₀ (Real.rpow_pos_of_pos hpos _),
            ← Real.rpow_add hpos]
          have hle : a ≤ -(p : ℝ) + (K₀ : ℝ) := by
            have := Nat.le_ceil a; dsimp only [K₀]; push_cast; linarith
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (u - z)]) hle
        rw [eNorm_smul]
        calc ‖η (u - z) - η (w - z)‖ₑ * ‖f z‖ₑ
            ≤ ENNReal.ofReal (M * ‖w - u‖ * ((1 + ‖u - z‖) ^ a / (1 + ‖u - z‖) ^ K₀)) *
                peetreMax a 1 f u := by
              rw [← ofReal_norm]
              refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hηdiff) hfz).trans_eq ?_
              rw [mul_comm (peetreMax a 1 f u), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 2; ring
          _ ≤ ENNReal.ofReal (M * ‖w - u‖) * ENNReal.ofReal ((1 + ‖u - z‖) ^ (-(p : ℝ))) *
                peetreMax a 1 f u := by
              rw [← ENNReal.ofReal_mul (by positivity)]; gcongr
    _ = ENNReal.ofReal (M * ‖w - u‖) * Ip * peetreMax a 1 f u := by
        rw [lintegral_mul_const'' _ (hm.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_sub_left_eq_self (fun t ↦ ENNReal.ofReal ((1 + ‖t‖) ^ (-(p : ℝ)))) u]
    _ = ENNReal.ofReal (M * Ip.toReal * ‖w - u‖) * peetreMax a 1 f u := by
        congr 1; symm
        rw [mul_right_comm M, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hIp_top]

private lemma exists_peetreMax_rpow_le_maximalFunction (η : 𝓢(E, ℂ)) {a r : ℝ} (ha : 0 ≤ a)
    (hr : 0 < r) (har : (finrank ℝ E : ℝ) ≤ a * r) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : E → F}, Continuous f →
      (∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ z, ‖f z‖ ≤ A * (1 + ‖z‖) ^ N) →
      (∀ x, f x = ∫ z : E, η (x - z) • f z) →
      ∀ x : E, peetreMax a 1 f x ≠ ⊤ →
        peetreMax a 1 f x ^ r ≤ C * TauCeti.maximalFunction volume (fun w ↦ ‖f w‖ₑ ^ r) x := by
  obtain ⟨cη, hcη0, hlip⟩ := exists_enorm_sub_le_peetreMax_of_reproducing (F := F) η a
  set δ : ℝ := min 1 ((2 ^ (1 / r) * (2 * cη + 1))⁻¹)
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδsmall : ENNReal.ofReal ((2 * δ * cη) ^ r) ≤ 1 / 2 := by
    have hle : 2 * δ * cη ≤ 2 ^ (-(1 / r)) := by
      rw [Real.rpow_neg zero_le_two]
      calc 2 * δ * cη = δ * (2 * cη) := by ring
        _ ≤ (2 ^ (1 / r) * (2 * cη + 1))⁻¹ * (2 * cη + 1) :=
            mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
        _ = (2 ^ (1 / r))⁻¹ := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    have hrpow : (2 * δ * cη) ^ r ≤ 1 / 2 :=
      (Real.rpow_le_rpow (by positivity) hle hr.le).trans_eq <| by
        rw [← Real.rpow_mul zero_le_two, neg_mul, one_div_mul_cancel hr.ne',
          Real.rpow_neg_one, one_div]
    exact (ENNReal.ofReal_le_ofReal hrpow).trans_eq <| by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  refine ⟨2 * (2 ^ r * ENNReal.ofReal ((δ ^ finrank ℝ E)⁻¹)), by finiteness,
    fun {f} hf hpoly hrep x hxfin ↦ ?_⟩
  have hkey : peetreMax a 1 f x ^ r ≤
      2 ^ r * ENNReal.ofReal ((δ ^ finrank ℝ E)⁻¹) *
        TauCeti.maximalFunction volume (fun w ↦ ‖f w‖ₑ ^ r) x +
      (1 / 2 : ℝ≥0∞) * peetreMax a 1 f x ^ r := by
    conv_lhs => rw [peetreMax_def, ENNReal.iSup_rpow_of_pos hr]
    refine iSup_le fun y ↦ ?_
    have hpt_r (w : E) (hw : w ∈ ball (x - y) δ) :
        ‖f (x - y)‖ₑ ^ r ≤ 2 ^ r * ‖f w‖ₑ ^ r +
          (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖y‖) ^ (a * r)) * peetreMax a 1 f x ^ r := by
      have hwu : ‖w - (x - y)‖ ≤ δ := by rw [mem_ball, dist_eq_norm] at hw; exact hw.le
      have hdiff : ‖f (x - y) - f w‖ₑ ≤
          ENNReal.ofReal (δ * cη) * ENNReal.ofReal ((1 + ‖y‖) ^ a) * peetreMax a 1 f x := by
        have hpm := peetreMax_sub_le ha zero_le_one f x y; rw [one_mul] at hpm
        calc ‖f (x - y) - f w‖ₑ ≤ ENNReal.ofReal (cη * ‖w - (x - y)‖) * peetreMax a 1 f (x - y) :=
              hlip hf hpoly hrep (x - y) w (hwu.trans hδ1)
          _ ≤ ENNReal.ofReal (cη * δ) * (ENNReal.ofReal ((1 + ‖y‖) ^ a) * peetreMax a 1 f x) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal (by gcongr)) hpm
          _ = ENNReal.ofReal (δ * cη) * ENNReal.ofReal ((1 + ‖y‖) ^ a) * peetreMax a 1 f x := by
              rw [mul_comm cη δ, mul_assoc]
      have htri : ‖f (x - y)‖ₑ ≤ ‖f w‖ₑ + ‖f (x - y) - f w‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _)
          (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by simpa [add_comm] using norm_le_insert' (f (x - y)) (f w))
      have h2 := (ENNReal.rpow_le_rpow (htri.trans (add_le_add_right hdiff _)) hr.le).trans
        (rpow_add_le_two_rpow_mul hr _ _)
      rw [mul_add] at h2; refine h2.trans (add_le_add_right ?_ _)
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
        ← mul_assoc, ← mul_assoc,
        show (2 : ℝ≥0∞) ^ r * ENNReal.ofReal (δ * cη) ^ r = ENNReal.ofReal ((2 * δ * cη) ^ r) by
          rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos two_pos,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le,
            ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow zero_le_two (by positivity),
            mul_assoc],
        ENNReal.ofReal_rpow_of_pos (by positivity : (0 : ℝ) < (1 + ‖y‖) ^ a),
        ← Real.rpow_mul (by positivity)]
      gcongr
    have hvolδ0 : (volume : Measure E) (ball (x - y) δ) ≠ 0 :=
      (measure_ball_pos volume (x - y) hδ0).ne'
    have hvolδtop : (volume : Measure E) (ball (x - y) δ) ≠ ⊤ := measure_ball_lt_top.ne
    have havg : ‖f (x - y)‖ₑ ^ r ≤
        2 ^ r * (⨍⁻ w in ball (x - y) δ, ‖f w‖ₑ ^ r ∂volume) +
          (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖y‖) ^ (a * r)) * peetreMax a 1 f x ^ r := by
      rw [(setLAverage_const hvolδ0 hvolδtop (‖f (x - y)‖ₑ ^ r)).symm, setLAverage_eq,
        ENNReal.div_le_iff_le_mul (.inl hvolδ0) (.inl hvolδtop)]
      exact (setLIntegral_mono' measurableSet_ball hpt_r).trans_eq <| by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by finiteness),
          setLIntegral_const, add_mul, mul_assoc (2 ^ r), setLAverage_eq,
          ENNReal.div_mul_cancel hvolδ0 hvolδtop]
    have hhl : ⨍⁻ w in ball (x - y) δ, ‖f w‖ₑ ^ r ∂volume ≤
        ENNReal.ofReal ((δ ^ finrank ℝ E)⁻¹) * ENNReal.ofReal ((1 + ‖y‖) ^ finrank ℝ E) *
          TauCeti.maximalFunction volume (fun w ↦ ‖f w‖ₑ ^ r) x := by
      have hsub_ball : ball (x - y) δ ⊆ ball x (1 + ‖y‖) := fun w hw ↦ by
        rw [mem_ball] at hw ⊢; have : dist (x - y) x = ‖y‖ := by simp
        linarith [dist_triangle w (x - y) x]
      have hvol_ratio : (volume : Measure E) (ball x (1 + ‖y‖)) / volume (ball (x - y) δ) =
          ENNReal.ofReal ((δ ^ finrank ℝ E)⁻¹) * ENNReal.ofReal ((1 + ‖y‖) ^ finrank ℝ E) := by
        rw [Measure.addHaar_ball_of_pos volume x (by positivity),
          Measure.addHaar_ball_of_pos volume (x - y) hδ0,
          ENNReal.mul_div_mul_right _ _ (measure_ball_pos volume 0 one_pos).ne'
            measure_ball_lt_top.ne,
          ← ENNReal.ofReal_div_of_pos (pow_pos hδ0 _), div_eq_inv_mul,
          ENNReal.ofReal_mul (by positivity)]
      have hle := TauCeti.setLAverage_le_maximalFunction volume (fun w ↦ ‖f w‖ₑ ^ r) x
        (by positivity : (0 : ℝ) < 1 + ‖y‖)
      simp only [eNorm_eq_self] at hle
      calc ⨍⁻ w in ball (x - y) δ, ‖f w‖ₑ ^ r ∂volume
          ≤ (∫⁻ w in ball x (1 + ‖y‖), ‖f w‖ₑ ^ r) / volume (ball (x - y) δ) := by
            rw [setLAverage_eq]; gcongr
        _ = (volume (ball x (1 + ‖y‖)) / volume (ball (x - y) δ)) *
              (⨍⁻ w in ball x (1 + ‖y‖), ‖f w‖ₑ ^ r ∂volume) := by
            rw [← measure_mul_setLAverage _ measure_ball_lt_top.ne, ENNReal.mul_div_right_comm]
        _ ≤ ENNReal.ofReal ((δ ^ finrank ℝ E)⁻¹) * ENNReal.ofReal ((1 + ‖y‖) ^ finrank ℝ E) *
              TauCeti.maximalFunction volume (fun w ↦ ‖f w‖ₑ ^ r) x := by rw [hvol_ratio]; gcongr
    have hden_eq : (ENNReal.ofReal ((1 + 1 * ‖y‖) ^ a)) ^ r =
        ENNReal.ofReal ((1 + ‖y‖) ^ (a * r)) := by
      rw [one_mul, ENNReal.ofReal_rpow_of_pos (by positivity : (0 : ℝ) < (1 + ‖y‖) ^ a),
        ← Real.rpow_mul (by positivity)]
    have hpow_le : ENNReal.ofReal ((1 + ‖y‖) ^ finrank ℝ E) ≤
        ENNReal.ofReal ((1 + ‖y‖) ^ (a * r)) := by
      rw [← Real.rpow_natCast]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg y]) har)
    rw [ENNReal.div_rpow_of_nonneg _ _ hr.le, hden_eq,
      ENNReal.div_le_iff_le_mul (.inl (ENNReal.ofReal_pos.2 (by positivity)).ne')
        (.inl ENNReal.ofReal_ne_top)]
    calc ‖f (x - y)‖ₑ ^ r
        ≤ 2 ^ r * (ENNReal.ofReal ((δ ^ finrank ℝ E)⁻¹) * ENNReal.ofReal ((1 + ‖y‖) ^ (a * r)) *
              TauCeti.maximalFunction volume (fun w ↦ ‖f w‖ₑ ^ r) x) +
            (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖y‖) ^ (a * r)) * peetreMax a 1 f x ^ r :=
          havg.trans (by gcongr; exact hhl.trans (by gcongr))
      _ = (2 ^ r * ENNReal.ofReal ((δ ^ finrank ℝ E)⁻¹) *
              TauCeti.maximalFunction volume (fun w ↦ ‖f w‖ₑ ^ r) x +
            (1 / 2 : ℝ≥0∞) * peetreMax a 1 f x ^ r) * ENNReal.ofReal ((1 + ‖y‖) ^ (a * r)) := by
          ring
  have hfin_r : peetreMax a 1 f x ^ r ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr.le hxfin
  have hhalf : peetreMax a 1 f x ^ r =
      (1 / 2 : ℝ≥0∞) * peetreMax a 1 f x ^ r + (1 / 2 : ℝ≥0∞) * peetreMax a 1 f x ^ r := by
    rw [← add_mul, ENNReal.add_halves, one_mul]
  have hsub := (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top (by finiteness) hfin_r)).1
    (hhalf.symm.trans_le hkey)
  calc peetreMax a 1 f x ^ r = 2 * ((1 / 2 : ℝ≥0∞) * peetreMax a 1 f x ^ r) := by
        rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel two_ne_zero (by finiteness), one_mul]
    _ ≤ 2 * (2 ^ r * ENNReal.ofReal ((δ ^ finrank ℝ E)⁻¹)) *
          TauCeti.maximalFunction volume (fun w ↦ ‖f w‖ₑ ^ r) x := by rw [mul_assoc 2]; gcongr

private lemma exists_eLpNorm_peetreMax_one_le_of_ne_top (η : 𝓢(E, ℂ)) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) {a : ℝ} (ha : (finrank ℝ E : ℝ) / p.toReal < a) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : E → F}, Continuous f →
      (∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ z, ‖f z‖ ≤ A * (1 + ‖z‖) ^ N) →
      (∀ x, f x = ∫ z : E, η (x - z) • f z) →
      (∀ x, peetreMax a 1 f x ≠ ⊤) →
      eLpNorm (peetreMax a 1 f) p volume ≤ C * eLpNorm f p volume := by
  have hpR : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have ha0 : 0 < a := lt_of_le_of_lt (by positivity) ha
  set r : ℝ := ((finrank ℝ E : ℝ) / a + p.toReal) / 2
  have hna : (finrank ℝ E : ℝ) / a < p.toReal := by
    rw [div_lt_iff₀ ha0]; rwa [div_lt_iff₀ hpR, mul_comm] at ha
  have hr0 : 0 < r := by positivity
  have har : (finrank ℝ E : ℝ) ≤ a * r := by
    have : (finrank ℝ E : ℝ) / a ≤ r := by dsimp only [r]; linarith
    rwa [div_le_iff₀ ha0, mul_comm] at this
  have hq : 1 < p.toReal / r := by rw [one_lt_div hr0]; dsimp only [r]; linarith
  obtain ⟨C₁, hC₁_top, hpt⟩ := exists_peetreMax_rpow_le_maximalFunction (F := F) η ha0.le hr0 har
  set q : ℝ := p.toReal / r
  set C_HL : ℝ≥0∞ := ENNReal.ofReal (2 * q * 2 ^ (q - 1) / (q - 1)) * 4 ^ finrank ℝ E
  refine ⟨max 1 ((C₁ ^ q * C_HL) ^ (1 / p.toReal)), by finiteness,
    fun {f} hf hpoly hrep hfin ↦ ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
      (measurable_peetreMax a 1 hf).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable]
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hrq : r * q = p.toReal := by dsimp only [q]; field_simp [hr0.ne']
  have hlint : ∫⁻ x : E, ‖peetreMax a 1 f x‖ₑ ^ p.toReal ≤
      (C₁ ^ q * C_HL) * ∫⁻ x : E, ‖f x‖ₑ ^ p.toReal := by
    have hhl := TauCeti.lintegral_rpow_maximalFunction_le volume (f := fun w ↦ ‖f w‖ₑ ^ r)
      ((hf.eNorm.measurable.pow_const r).eNorm.aemeasurable) hq
    rw [TauCeti.maximalFunctionConst_def] at hhl
    have hlhs : ∫⁻ x : E, ‖peetreMax a 1 f x‖ₑ ^ p.toReal ≤
        C₁ ^ q * ∫⁻ x : E, TauCeti.maximalFunction volume (fun w ↦ ‖f w‖ₑ ^ r) x ^ q := by
      rw [← lintegral_const_mul'' _
        ((TauCeti.measurable_maximalFunction volume _).pow_const q).aemeasurable]
      refine lintegral_mono fun x ↦ ?_
      rw [eNorm_eq_self, ← hrq, ENNReal.rpow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
      exact ENNReal.rpow_le_rpow (hpt hf hpoly hrep x (hfin x)) hq0.le
    have hfr_eq : ∫⁻ x : E, ‖‖f x‖ₑ ^ r‖ₑ ^ q = ∫⁻ x : E, ‖f x‖ₑ ^ p.toReal :=
      lintegral_congr fun x ↦ by rw [eNorm_eq_self, ← ENNReal.rpow_mul, hrq]
    calc ∫⁻ x : E, ‖peetreMax a 1 f x‖ₑ ^ p.toReal
        ≤ C₁ ^ q * (C_HL * ∫⁻ x : E, ‖‖f x‖ₑ ^ r‖ₑ ^ q) := hlhs.trans (by gcongr)
      _ = (C₁ ^ q * C_HL) * ∫⁻ x : E, ‖f x‖ₑ ^ p.toReal := by rw [← mul_assoc, hfr_eq]
  calc (∫⁻ x : E, ‖peetreMax a 1 f x‖ₑ ^ p.toReal) ^ (1 / p.toReal)
      ≤ (C₁ ^ q * C_HL) ^ (1 / p.toReal) * (∫⁻ x : E, ‖f x‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
        (ENNReal.rpow_le_rpow hlint (by positivity)).trans_eq
          (ENNReal.mul_rpow_of_nonneg _ _ (by positivity))
    _ ≤ max 1 ((C₁ ^ q * C_HL) ^ (1 / p.toReal)) *
          (∫⁻ x : E, ‖f x‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by gcongr; exact le_max_right _ _

/-- **Peetre's maximal inequality (`0 < p < ∞`, `a > n / p`)**. For any Schwartz reproducing kernel
`η : 𝓢(E, ℂ)`, `0 < p < ∞`, and `a > n / p`, there exists a finite constant `C` (independent of
`R > 0` and `f`) such that every continuous polynomial-growth function `f : E → F` reproduced by
`η_R(y) = R^n η(R y)` satisfies `‖M_{a, R} f‖_p ≤ C ‖f‖_p`. -/
theorem exists_eLpNorm_peetreMax_le_of_reproducing (η : 𝓢(E, ℂ)) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) {a : ℝ} (ha : (finrank ℝ E : ℝ) / p.toReal < a) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {R : ℝ}, 0 < R → ∀ {f : E → F}, Continuous f →
      (∃ (N : ℕ) (A : ℝ), ∀ x, ‖f x‖ ≤ A * (1 + ‖x‖) ^ N) →
      (∀ x, f x = ∫ y : E, ((R ^ finrank ℝ E : ℝ) • η (R • (x - y))) • f y) →
      eLpNorm (peetreMax a R f) p volume ≤ C * eLpNorm f p volume := by
  have hpR : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have ha0 : 0 ≤ a := (lt_of_le_of_lt (by positivity) ha).le
  obtain ⟨C, hC_top, hC1⟩ := exists_eLpNorm_peetreMax_one_le_of_ne_top (F := F) η hp0 hp_top ha
  refine ⟨max 1 C, by finiteness, fun {R} hR {f} hf ⟨N, A, hpoly⟩ hrep ↦ ?_⟩
  let g : E → F := fun z ↦ f (R⁻¹ • z)
  have hg_cont : Continuous g := hf.comp (continuous_const_smul R⁻¹)
  have hA' : 0 ≤ max A 0 * (max 1 R⁻¹) ^ N := by positivity
  have hg_poly : ∀ z : E, ‖g z‖ ≤ max A 0 * (max 1 R⁻¹) ^ N * (1 + ‖z‖) ^ N := fun z ↦ by
    have h1 : 1 + ‖R⁻¹ • z‖ ≤ max 1 R⁻¹ * (1 + ‖z‖) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
      nlinarith [le_max_left (1 : ℝ) R⁻¹, le_max_right (1 : ℝ) R⁻¹, norm_nonneg z]
    calc ‖f (R⁻¹ • z)‖ ≤ max A 0 * (max 1 R⁻¹ * (1 + ‖z‖)) ^ N :=
          (hpoly _).trans (mul_le_mul (le_max_left A 0)
            (pow_le_pow_left₀ (by positivity) h1 N) (by positivity) (le_max_right A 0))
      _ = max A 0 * (max 1 R⁻¹) ^ N * (1 + ‖z‖) ^ N := by rw [mul_pow]; ring
  have hg_rep : ∀ z : E, g z = ∫ w : E, η (z - w) • g w := fun z ↦ by
    have hcov := Measure.integral_comp_smul (volume : Measure E) (fun w ↦ η (z - w) • g w) R
    rw [abs_inv, abs_of_pos (pow_pos hR _), eq_inv_smul_iff₀ (pow_ne_zero _ hR.ne')] at hcov
    rw [← hcov, ← integral_smul]
    exact (hrep (R⁻¹ • z)).trans (integral_congr_ae (.of_forall fun y ↦ by
      simp only [g, smul_sub, smul_inv_smul₀ hR.ne', inv_smul_smul₀ hR.ne', smul_assoc]))
  have hg_bound : eLpNorm (peetreMax a 1 g) p volume ≤ max 1 C * eLpNorm g p volume := by
    rcases eq_or_ne (eLpNorm g p volume) ⊤ with hgtop | hgfin
    · rw [hgtop, ENNReal.mul_top (lt_of_lt_of_le zero_lt_one (le_max_left 1 C)).ne']; exact le_top
    set a₀ : ℝ := max a (N : ℝ)
    have hfin_a₀ : ∀ z : E, peetreMax a₀ 1 g z ≠ ⊤ := fun z ↦
      ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := max A 0 * (max 1 R⁻¹) ^ N * (1 + ‖z‖) ^ N))
        <| by
          rw [peetreMax_def]; refine iSup_le fun y ↦ ?_
          refine (ENNReal.div_le_iff_le_mul (.inl (ENNReal.ofReal_pos.2 (by positivity)).ne')
            (.inl ENNReal.ofReal_ne_top)).2 ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpeetre : (1 + ‖z - y‖) ^ N ≤ (1 + ‖z‖) ^ N * (1 + ‖y‖) ^ N := by
            rw [mul_comm]
            simpa [sub_neg_eq_add, norm_neg] using one_add_norm_pow_le_mul_sub (z - y) (-y) N
          have hpow : (1 + ‖y‖) ^ N ≤ (1 + 1 * ‖y‖) ^ a₀ := by
            rw [one_mul, ← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg y]) (le_max_right _ _)
          calc ‖g (z - y)‖ ≤ max A 0 * (max 1 R⁻¹) ^ N * (1 + ‖z‖) ^ N * (1 + ‖y‖) ^ N := by
                rw [mul_assoc (max A 0 * _)]; exact (hg_poly _).trans (by gcongr)
            _ ≤ max A 0 * (max 1 R⁻¹) ^ N * (1 + ‖z‖) ^ N * (1 + 1 * ‖y‖) ^ a₀ := by gcongr
    obtain ⟨C₀, hC₀_top, hC₀⟩ := exists_eLpNorm_peetreMax_one_le_of_ne_top (F := F) η hp0 hp_top
      (ha.trans_le (le_max_left _ _))
    have hI_lt : ∫⁻ z : E, peetreMax a₀ 1 g z ^ p.toReal < ⊤ := by
      simpa only [eNorm_eq_self] using
        (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp_top
          (measurable_peetreMax a₀ 1 hg_cont).aestronglyMeasurable).1
          ((hC₀ hg_cont ⟨N, _, hA', hg_poly⟩ hg_rep hfin_a₀).trans_lt
            (ENNReal.mul_lt_top hC₀_top.lt_top hgfin.lt_top))
    set B : ℝ≥0∞ := (ENNReal.ofReal (2 ^ (a₀ * p.toReal)) *
      ∫⁻ z : E, peetreMax a₀ 1 g z ^ p.toReal) / volume (ball (0 : E) 1)
    have hB_top : B ≠ ⊤ := ENNReal.div_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_lt.ne) (measure_ball_pos volume 0 one_pos).ne'
    have hg_bdd : ∀ x : E, ‖g x‖ₑ ≤ B ^ (1 / p.toReal) := fun x ↦ by
      have hpow : ‖g x‖ₑ ^ p.toReal ≤ B := by
        have hvol_eq : (volume : Measure E) (ball x 1) = volume (ball (0 : E) 1) := by
          rw [Measure.addHaar_ball_of_pos volume x one_pos, one_pow, ENNReal.ofReal_one, one_mul]
        rw [ENNReal.le_div_iff_mul_le (.inl (measure_ball_pos volume 0 one_pos).ne')
          (.inl measure_ball_lt_top.ne), ← hvol_eq, ← setLIntegral_const]
        calc ∫⁻ z in ball x 1, ‖g x‖ₑ ^ p.toReal
            ≤ ∫⁻ z in ball x 1, ENNReal.ofReal (2 ^ (a₀ * p.toReal)) *
                peetreMax a₀ 1 g z ^ p.toReal :=
              setLIntegral_mono' measurableSet_ball fun z hz ↦ by
                have hzx : 1 + 1 * ‖z - x‖ ≤ 2 := by rw [mem_ball, dist_eq_norm] at hz; linarith
                have hgx : ‖g x‖ₑ ≤ ENNReal.ofReal (2 ^ a₀) * peetreMax a₀ 1 g z := by
                  have h1 := enorm_le_peetreMax_mul (a := a₀) zero_le_one g z (z - x)
                  rw [sub_sub_cancel, mul_comm] at h1; exact h1.trans (by gcongr)
                exact (ENNReal.rpow_le_rpow hgx hpR.le).trans_eq <| by
                  rw [ENNReal.mul_rpow_of_nonneg _ _ hpR.le,
                    ENNReal.ofReal_rpow_of_pos (by positivity : (0 : ℝ) < 2 ^ a₀),
                    ← Real.rpow_mul zero_le_two]
          _ = ENNReal.ofReal (2 ^ (a₀ * p.toReal)) *
                ∫⁻ z in ball x 1, peetreMax a₀ 1 g z ^ p.toReal :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (2 ^ (a₀ * p.toReal)) * ∫⁻ z : E, peetreMax a₀ 1 g z ^ p.toReal := by
              gcongr; exact Measure.restrict_le_self
      calc ‖g x‖ₑ = (‖g x‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hpR.ne', ENNReal.rpow_one]
        _ ≤ B ^ (1 / p.toReal) := ENNReal.rpow_le_rpow hpow (by positivity)
    have hfin_a : ∀ z : E, peetreMax a 1 g z ≠ ⊤ := fun z ↦
      ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (y := 1 / p.toReal) (by positivity) hB_top)
        <| by
          rw [peetreMax_def]; refine iSup_le fun y ↦ ?_
          have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + 1 * ‖y‖) ^ a) := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by linarith [norm_nonneg y]) ha0)
          exact (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le h1)).trans (hg_bdd _)
    exact (hC1 hg_cont ⟨N, _, hA', hg_poly⟩ hg_rep hfin_a).trans (by gcongr; exact le_max_right 1 C)
  have hpm_eq : peetreMax a R f = fun x ↦ peetreMax a 1 g ((R⁻¹)⁻¹ • x) :=
    funext fun x ↦ by rw [inv_inv]; exact peetreMax_dilation a hR f x
  rw [hpm_eq, Measure.eLpNorm_comp_inv_smul volume (peetreMax a 1 g) (inv_ne_zero hR.ne')]
  have hg_lp : eLpNorm g p volume =
      ENNReal.ofReal (R ^ ((finrank ℝ E : ℝ) / p.toReal)) * eLpNorm f p volume := by
    simpa [g, abs_of_pos hR] using Measure.eLpNorm_comp_inv_smul volume f hR.ne' p
  calc ENNReal.ofReal (|R⁻¹| ^ ((finrank ℝ E : ℝ) / p.toReal)) * eLpNorm (peetreMax a 1 g) p volume
      ≤ ENNReal.ofReal (|R⁻¹| ^ ((finrank ℝ E : ℝ) / p.toReal)) *
          (max 1 C * (ENNReal.ofReal (R ^ ((finrank ℝ E : ℝ) / p.toReal)) *
            eLpNorm f p volume)) := by rw [← hg_lp]; gcongr
    _ = max 1 C * eLpNorm f p volume := by
        rw [abs_of_pos (inv_pos.2 hR), mul_left_comm, ← mul_assoc (ENNReal.ofReal (R⁻¹ ^ _)),
          ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) hR.le,
          inv_mul_cancel₀ hR.ne', Real.one_rpow, ENNReal.ofReal_one, one_mul]

end PeetreMaximalInequality

/-! ### Full-range (`0 < p ≤ ∞`) band-limited convolution and Littlewood–Paley bounds -/

section FullRangeConvolution

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- **Full-range (`0 < p ≤ ∞`) band-limited convolution estimate.** For any Schwartz kernel `K`,
Schwartz reproducing kernel `η`, and `0 < p ≤ ∞`, there exists a finite constant `C` (independent
of `R > 0` and `f`) such that every continuous polynomial-growth function `f : E → F` reproduced by
`η_R(y) = R^n η(R y)` satisfies `‖K_R ⋆ f‖_p ≤ C ‖f‖_p`. -/
theorem exists_eLpNorm_convolution_le_of_reproducing (K η : 𝓢(E, ℂ)) {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {R : ℝ}, 0 < R → ∀ {f : E → F}, Continuous f →
      (∃ (N : ℕ) (A : ℝ), ∀ x, ‖f x‖ ≤ A * (1 + ‖x‖) ^ N) →
      (∀ x, f x = ∫ y : E, ((R ^ finrank ℝ E : ℝ) • η (R • (x - y))) • f y) →
      eLpNorm (fun x ↦ ∫ y : E, ((R ^ finrank ℝ E : ℝ) • K (R • (x - y))) • f y) p volume ≤
        C * eLpNorm f p volume := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · refine ⟨eLpNorm (K : E → ℂ) 1 volume, (K.eLpNorm_lt_top 1 volume).ne,
      fun {R} hR {f} hf _ _ ↦ ?_⟩
    let KR : E → ℂ := fun y ↦ (R ^ finrank ℝ E : ℝ) • K (R • y)
    have hconv : (fun x : E ↦ ∫ y : E, ((R ^ finrank ℝ E : ℝ) • K (R • (x - y))) • f y) =
        KR ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] f :=
      funext fun x ↦ by rw [MeasureTheory.convolution_eq_swap]; rfl
    have hKR_meas : AEStronglyMeasurable KR volume :=
      ((continuous_const (y := (R ^ finrank ℝ E : ℝ))).smul
        (K.continuous.comp (continuous_const_smul R))).aestronglyMeasurable
    have hKR_L1 : eLpNorm KR 1 volume = eLpNorm (K : E → ℂ) 1 volume := by
      rw [eLpNorm_one_eq_lintegral_eNorm hKR_meas,
        eLpNorm_one_eq_lintegral_eNorm K.continuous.aestronglyMeasurable]
      simpa only [Real.rpow_zero, ENNReal.ofReal_one, mul_one] using
        lintegral_enorm_dilate_mul_weight (a := 0) hR (K : E → ℂ)
    rw [hconv]
    calc eLpNorm (KR ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] f) ⊤ volume
        ≤ ‖ContinuousLinearMap.lsmul ℂ ℂ (E := F)‖ₑ * eLpNorm KR 1 volume * eLpNorm f ⊤ volume :=
          eLpNorm_convolution_le _ hKR_meas hf.aestronglyMeasurable le_top
      _ ≤ 1 * eLpNorm (K : E → ℂ) 1 volume * eLpNorm f ⊤ volume := by
          rw [hKR_L1]; gcongr; rw [← ofReal_norm]
          exact ENNReal.ofReal_le_one.2 ContinuousLinearMap.opNorm_lsmul_le
      _ = eLpNorm (K : E → ℂ) 1 volume * eLpNorm f ⊤ volume := by rw [one_mul]
  · set a : ℝ := (finrank ℝ E : ℝ) / p.toReal + 1
    obtain ⟨C_P, hC_P_top, hP⟩ :=
      exists_eLpNorm_peetreMax_le_of_reproducing (F := F) η hp0 hp_top (lt_add_one _)
    set W : ℝ≥0∞ := ∫⁻ z : E, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖) ^ a)
    refine ⟨W * C_P, ENNReal.mul_ne_top (lintegral_enorm_schwartz_mul_weight_ne_top K a) hC_P_top,
      fun {R} hR {f} hf ⟨N, A, hpoly⟩ hrep ↦ ?_⟩
    let KR : 𝓢(E, ℂ) := (R ^ finrank ℝ E : ℝ) •
      (K.compCLMOfContinuousLinearEquiv ℂ (smulCLE hR.ne'))
    have hKR_apply (y : E) : KR y = (R ^ finrank ℝ E : ℝ) • K (R • y) := by
      simp [KR, smulCLE_apply]
    have hconv_cont : Continuous fun x : E ↦
        ∫ y : E, ((R ^ finrank ℝ E : ℝ) • K (R • (x - y))) • f y := by
      simpa only [hKR_apply] using continuous_integral_schwartz_smul KR hf hpoly
    have hpt (x : E) :
        ‖∫ y : E, ((R ^ finrank ℝ E : ℝ) • K (R • (x - y))) • f y‖ₑ ≤ W * ‖peetreMax a R f x‖ₑ := by
      rw [eNorm_eq_self]
      have h1 := enorm_integral_schwartz_mul_le_peetreMax (a := a) hR.le KR f x
      simp only [hKR_apply] at h1
      rwa [lintegral_enorm_dilate_mul_weight hR (K : E → ℂ)] at h1
    calc eLpNorm (fun x ↦ ∫ y : E, ((R ^ finrank ℝ E : ℝ) • K (R • (x - y))) • f y) p volume
        ≤ W * eLpNorm (peetreMax a R f) p volume :=
          eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p hconv_cont.aestronglyMeasurable (.of_forall hpt)
      _ ≤ W * C_P * eLpNorm f p volume := by
          rw [mul_assoc]; gcongr; exact hP hR hf ⟨N, A, hpoly⟩ hrep

private def reproducingCutoff (r : ℝ) (hr : 0 < r) (R : ℝ) (hR : 0 < R) : 𝓢(E, ℂ) :=
  let b : ContDiffBump (0 : E) := ⟨r, 2 * r, hr, by linarith⟩
  ((b.hasCompactSupport.comp_smul (inv_ne_zero hR.ne')).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (contDiff_const_smul R⁻¹)))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma reproducingCutoff_apply (r : ℝ) (hr : 0 < r) (R : ℝ) (hR : 0 < R) (ξ : E) :
    reproducingCutoff (E := E) r hr R hR ξ =
      ((⟨r, 2 * r, hr, by linarith⟩ : ContDiffBump (0 : E)) (R⁻¹ • ξ) : ℂ) := by
  dsimp only [reproducingCutoff]; exact HasCompactSupport.toSchwartzMap_toFun _ _ ξ

private lemma fourierInv_reproducingCutoff_apply (r : ℝ) (hr : 0 < r) (R : ℝ) (hR : 0 < R) (y : E) :
    (𝓕⁻ (reproducingCutoff (E := E) r hr R hR)) y =
      (R ^ finrank ℝ E : ℝ) • (𝓕⁻ (reproducingCutoff (E := E) r hr 1 one_pos)) (R • y) := by
  have h1 : (⇑(reproducingCutoff (E := E) r hr R hR) : E → ℂ) =
      fun ξ ↦ reproducingCutoff (E := E) r hr 1 one_pos (R⁻¹ • ξ) :=
    funext fun ξ ↦ by simp [reproducingCutoff_apply]
  rw [SchwartzMap.fourierInv_coe, h1, TauCeti.fourierInv_comp_smul, inv_pow, abs_inv,
    abs_of_pos (pow_pos hR _), inv_inv, inv_inv, SchwartzMap.fourierInv_coe]

private lemma convolution_fourierInv_reproducingCutoff_eq (σ : 𝓢(E, ℂ)) {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hsupp : ∀ ξ, R * r < ‖ξ‖ → σ ξ = 0) :
    SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ)
      (𝓕⁻ (reproducingCutoff (E := E) r hr R hR)) (𝓕⁻ σ) = 𝓕⁻ σ := by
  have hf : 𝓕 (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ)
      (𝓕⁻ (reproducingCutoff (E := E) r hr R hR)) (𝓕⁻ σ)) = 𝓕 (𝓕⁻ σ : 𝓢(E, ℂ)) := by
    rw [SchwartzMap.fourier_convolution]; ext ξ
    simp only [SchwartzMap.pairing_apply_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      FourierTransform.fourier_fourierInv_eq]
    by_cases hξ : ‖ξ‖ ≤ R * r
    · have hball : R⁻¹ • ξ ∈ closedBall (0 : E) r := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le),
          inv_mul_le_iff₀ hR]; exact hξ
      have h1 : reproducingCutoff (E := E) r hr R hR ξ = 1 := by
        rw [reproducingCutoff_apply]
        simp [ContDiffBump.one_of_mem_closedBall
          (⟨r, 2 * r, hr, by linarith⟩ : ContDiffBump (0 : E)) hball]
      rw [h1, one_mul]
    · rw [hsupp ξ (not_le.1 hξ), mul_zero]
  simpa only [FourierTransform.fourierInv_fourier_eq] using
    congrArg (𝓕⁻ : 𝓢(E, ℂ) → 𝓢(E, ℂ)) hf

private lemma eLpNorm_convolution_reflectTranslate_of_scale {K₀ : 𝓢(E, ℂ)} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) {p C : ℝ≥0∞}
    (hC : ∀ {R' : ℝ}, 0 < R' → ∀ {f : E → F}, Continuous f →
      (∃ (N : ℕ) (A : ℝ), ∀ x, ‖f x‖ ≤ A * (1 + ‖x‖) ^ N) →
      (∀ x, f x = ∫ y : E,
        ((R' ^ finrank ℝ E : ℝ) •
          (𝓕⁻ (reproducingCutoff (E := E) r hr 1 one_pos)) (R' • (x - y))) • f y) →
      eLpNorm (fun x ↦ ∫ y : E, ((R' ^ finrank ℝ E : ℝ) • K₀ (R' • (x - y))) • f y) p volume ≤
        C * eLpNorm f p volume)
    (σ' σ : 𝓢(E, ℂ)) (hK' : ∀ y, (𝓕⁻ σ') y = (R ^ finrank ℝ E : ℝ) • K₀ (R • y))
    (hsupp : ∀ ξ, R * r < ‖ξ‖ → σ ξ = 0) (u : 𝓢'(E, F)) :
    eLpNorm (fun x : E ↦
      u ((SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) (𝓕⁻ σ') (𝓕⁻ σ)
        ).reflectTranslateCLM ℂ x)) p volume ≤
    C * eLpNorm (fun x : E ↦ u ((𝓕⁻ σ).reflectTranslateCLM ℂ x)) p volume := by
  let f : E → F := fun x ↦ u ((𝓕⁻ σ).reflectTranslateCLM ℂ x)
  obtain ⟨N, A, -, hpoly⟩ := exists_polyBound_apply_reflectTranslateCLM u (𝓕⁻ σ)
  have hη := convolution_fourierInv_reproducingCutoff_eq σ hr hR hsupp
  have hrep (x : E) : f x = ∫ y : E, ((R ^ finrank ℝ E : ℝ) •
      (𝓕⁻ (reproducingCutoff (E := E) r hr 1 one_pos)) (R • (x - y))) • f y := by
    calc f x = u ((SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ)
            (𝓕⁻ (reproducingCutoff (E := E) r hr R hR)) (𝓕⁻ σ)).reflectTranslateCLM ℂ x) := by
          dsimp only [f]; rw [hη]
      _ = ∫ y : E, (𝓕⁻ (reproducingCutoff (E := E) r hr R hR)) (x - y) • f y :=
          apply_reflectTranslateCLM_convolution u _ _ x
      _ = _ := integral_congr_ae (.of_forall fun y ↦ by
            dsimp only; rw [fourierInv_reproducingCutoff_apply r hr R hR])
  have hconv (x : E) :
      u ((SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) (𝓕⁻ σ') (𝓕⁻ σ)
        ).reflectTranslateCLM ℂ x) =
      ∫ y : E, ((R ^ finrank ℝ E : ℝ) • K₀ (R • (x - y))) • f y := by
    rw [apply_reflectTranslateCLM_convolution]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only [f]; rw [hK'])
  simp_rw [hconv]
  exact hC hR (continuous_apply_reflectTranslateCLM u _) ⟨N, A, hpoly⟩ hrep

/-- **Full-range (`0 < p ≤ ∞`) uniform `Lᵖ` bound for Littlewood–Paley block compositions.**
For any two smooth bump functions `φ', φ : ContDiffBump (0 : E)` and any `0 < p ≤ ∞`, there is a
finite constant `C` (independent of `j`, `k`, and `u`) such that for ALL `j, k : ℕ` and ALL
tempered distributions `u : 𝓢'(E, F)`, `‖Δ'_j Δ_k u‖_p ≤ C ‖Δ_k u‖_p`. -/
theorem exists_eLpNorm_lpBlock_convolution_le (φ' φ : ContDiffBump (0 : E)) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (j k : ℕ) (u : 𝓢'(E, F)),
      eLpNorm (fun x : E ↦
        u ((SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ)
            (𝓕⁻ (φ'.inhomogeneousLittlewoodPaleySchwartzPeetreMaximal j))
            (𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartzPeetreMaximal k))).reflectTranslateCLM ℂ x))
              p volume ≤
      C * eLpNorm (fun x : E ↦
        u ((𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartzPeetreMaximal k)).reflectTranslateCLM ℂ x))
          p volume := by
  obtain ⟨L₁, hL₁⟩ := φ'.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ
  obtain ⟨L₂, hL₂⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ'
  set L : ℕ := max L₁ L₂ + 1
  have hpair (j k : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : 𝓢'(E, F),
      eLpNorm (fun x : E ↦
        u ((SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ)
            (𝓕⁻ (φ'.inhomogeneousLittlewoodPaleySchwartzPeetreMaximal j))
            (𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartzPeetreMaximal k))).reflectTranslateCLM ℂ x))
              p volume ≤
      C * eLpNorm (fun x : E ↦
        u ((𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartzPeetreMaximal k)).reflectTranslateCLM ℂ x))
          p volume := by
    have hrk : 0 < 2 ^ k * φ.rOut := mul_pos (pow_pos two_pos k) φ.rOut_pos
    obtain ⟨C, hC_top, hC⟩ := exists_eLpNorm_convolution_le_of_reproducing (F := F)
      (𝓕⁻ (φ'.inhomogeneousLittlewoodPaleySchwartzPeetreMaximal j))
      (𝓕⁻ (reproducingCutoff (E := E) (2 ^ k * φ.rOut) hrk 1 one_pos)) hp0
    exact ⟨C, hC_top, fun u ↦ eLpNorm_convolution_reflectTranslate_of_scale hrk one_pos hC _ _
      (fun y ↦ by simp) (fun ξ hξ ↦ by
        rw [one_mul] at hξ
        rw [φ.inhomogeneousLittlewoodPaleySchwartz_apply_peetre_maximal,
          φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm hξ.le, Complex.ofReal_zero]) u⟩
  choose Cpair hCpair_top hCpair using hpair
  set Csmall : ℝ≥0∞ :=
    (Finset.range L).sup (fun k ↦ Cpair 0 k) ⊔ (Finset.range L).sup (fun j ↦ Cpair j 0)
  have hCsmall_top : Csmall ≠ ⊤ := max_ne_top
    ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun k _ ↦ (hCpair_top 0 k).lt_top).ne
    ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun j _ ↦ (hCpair_top j 0).lt_top).ne
  have h2r : 0 < 2 * φ.rOut := by linarith [φ.rOut_pos]
  have hoffset (d : ℤ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (j' k' : ℕ) (_ : (j' : ℤ) - k' = d)
      (u : 𝓢'(E, F)),
      eLpNorm (fun x : E ↦
        u ((SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ)
            (𝓕⁻ (φ'.inhomogeneousLittlewoodPaleySchwartzPeetreMaximal (j' + 1)))
            (𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartzPeetreMaximal (k' +
              1)))).reflectTranslateCLM ℂ x))
        p volume ≤
      C * eLpNorm (fun x : E ↦
        u ((𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartzPeetreMaximal (k' +
          1))).reflectTranslateCLM ℂ x))
        p volume := by
    let τd : 𝓢(E, ℂ) :=
      (φ'.inhomogeneousLittlewoodPaleySchwartzPeetreMaximal 1).compCLMOfContinuousLinearEquiv ℂ
      (smulCLE (inv_ne_zero (zpow_ne_zero d two_ne_zero)))
    obtain ⟨Cd, hCd_top, hCd⟩ := exists_eLpNorm_convolution_le_of_reproducing (F := F)
      (𝓕⁻ τd) (𝓕⁻ (reproducingCutoff (E := E) (2 * φ.rOut) h2r 1 one_pos)) hp0
    refine ⟨Cd, hCd_top, fun j' k' hjk u ↦ ?_⟩
    set R : ℝ := (2 : ℝ) ^ k'
    have hR : 0 < R := pow_pos two_pos k'
    refine eLpNorm_convolution_reflectTranslate_of_scale h2r hR hCd _ _
      (fun y ↦ ?_) (fun ξ hξ ↦ ?_) u
    · have hsym : (⇑(φ'.inhomogeneousLittlewoodPaleySchwartzPeetreMaximal (j' + 1)) : E → ℂ) =
          fun ξ ↦ τd (R⁻¹ • ξ) := by
        ext ξ
        simp only [τd, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
          smulCLE_apply, φ'.inhomogeneousLittlewoodPaleySchwartz_apply_peetre_maximal]
        rw [φ'.inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply j', smul_smul]; congr 3
        rw [← hjk, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]; dsimp only [R]; field_simp
      rw [SchwartzMap.fourierInv_coe, hsym, TauCeti.fourierInv_comp_smul, inv_pow, abs_inv,
        abs_of_pos (pow_pos hR _), inv_inv, inv_inv, SchwartzMap.fourierInv_coe]
    · rw [φ.inhomogeneousLittlewoodPaleySchwartz_apply_peetre_maximal,
        φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm
          (by linarith [show R * (2 * φ.rOut) = 2 ^ (k' + 1) * φ.rOut by dsimp only [R]; ring]),
        Complex.ofReal_zero]
  choose Coff hCoff_top hCoff using hoffset
  set Cband : ℝ≥0∞ := (Finset.Ioo (-(L : ℤ)) L).sup Coff
  have hCband_top : Cband ≠ ⊤ :=
    ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun d _ ↦ (hCoff_top d).lt_top).ne
  refine ⟨Csmall ⊔ Cband, max_ne_top hCsmall_top hCband_top, fun j k u ↦ ?_⟩
  by_cases hfar : j + L₁ ≤ k ∨ k + L₂ ≤ j
  · have hzero : SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ)
        (𝓕⁻ (φ'.inhomogeneousLittlewoodPaleySchwartzPeetreMaximal j))
        (𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartzPeetreMaximal k)) = 0 := by
      have hf : 𝓕 (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ)
          (𝓕⁻ (φ'.inhomogeneousLittlewoodPaleySchwartzPeetreMaximal j))
          (𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartzPeetreMaximal k))) = 0 := by
        rw [SchwartzMap.fourier_convolution]; ext ξ
        simp only [SchwartzMap.pairing_apply_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
          FourierTransform.fourier_fourierInv_eq,
            φ'.inhomogeneousLittlewoodPaleySchwartz_apply_peetre_maximal,
          φ.inhomogeneousLittlewoodPaleySchwartz_apply_peetre_maximal, ← Complex.ofReal_mul,
            zero_apply]
        rcases hfar with h | h
        · rw [hL₁ j k h, Complex.ofReal_zero]
        · rw [mul_comm, hL₂ k j h, Complex.ofReal_zero]
      simpa only [FourierTransform.fourierInv_fourier_eq, FourierTransform.fourierInv_zero] using
        congrArg (𝓕⁻ : 𝓢(E, ℂ) → 𝓢(E, ℂ)) hf
    simp [hzero]
  · push Not at hfar
    rcases j with _ | j'
    · exact (hCpair 0 k u).trans <| by
        gcongr; exact (Finset.le_sup (f := fun k ↦ Cpair 0 k) (Finset.mem_range.2 (by omega))).trans
          ((le_max_left _ _).trans (le_max_left _ _))
    · rcases k with _ | k'
      · exact (hCpair (j' + 1) 0 u).trans <| by
          gcongr; exact (Finset.le_sup (f := fun j ↦ Cpair j 0)
            (Finset.mem_range.2 (by omega))).trans ((le_max_right _ _).trans (le_max_left _ _))
      · exact (hCoff ((j' : ℤ) - k') j' k' rfl u).trans <| by
          gcongr; exact (Finset.le_sup (f := Coff) (Finset.mem_Ioo.2 (by omega))).trans
            (le_max_right _ _)

end FullRangeConvolution

end TemperedDistribution
