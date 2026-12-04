module

public import PaperLib.Probability.SingularSPDE.DistMollifier

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Distribution.Regularization

/-!
# Dyadic Extrapolation and Multiscale Difference Operators

This module develops finite-step dyadic convolution operators (`stepOp`, `stepOpTF`), Lagrange
extrapolation weights (`exists_lagrange_weights`), multiscale difference operators (`diffOp`,
`diffOpTF`), polynomial annihilation up to arbitrary order $r$, and anisotropic Taylor remainder
bounds for rescaled test functions.

## Main declarations

* `ProbabilityTheory.stepOp`, `ProbabilityTheory.stepOpTF`: finite-step dyadic convolution
  operators on functions and test functions.
* `ProbabilityTheory.exists_lagrange_weights`, `ProbabilityTheory.diffOp`,
  `ProbabilityTheory.diffOpTF`: Lagrange-extrapolated multiscale difference operators.
* `ProbabilityTheory.diffOp_multilinear_eq_zero`, `ProbabilityTheory.abs_sub_taylor_le`,
  `ProbabilityTheory.abs_diffOpTF_le`, `ProbabilityTheory.abs_diffOpTF_anisoScale_le`,
  `ProbabilityTheory.tsupport_diffOpTF_coord`: polynomial annihilation and order-$r$ Taylor bounds.
-/

@[expose] public section

open Finset MeasureTheory TopologicalSpace ContinuousLinearMap Filter
open scoped Distributions Topology Convolution Pointwise

namespace ProbabilityTheory

section MultiscaleOperators

/-- Finite-step dyadic convolution operator on functions $h : \mathbb{R}^d \to \mathbb{R}$. -/
noncomputable def stepOp {d : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (n m : ℕ) (h : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  if n < m then
    (iterKern s ϱ n (m - n - 1) : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] h
  else h

/-- Finite-step dyadic convolution operator on test functions
$\psi \in \mathcal{D}(\mathbb{R}^d)$. -/
noncomputable def stepOpTF {d : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (n m : ℕ) (ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) :=
  if n < m then convTF (iterKern s ϱ n (m - n - 1)) ψ else ψ

@[simp] theorem stepOp_self {d : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (n : ℕ) (h : (Fin d → ℝ) → ℝ) : stepOp s ϱ n n h = h := by
  simp [stepOp]

@[simp] theorem stepOpTF_self {d : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (n : ℕ) (ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) : stepOpTF s ϱ n n ψ = ψ := by
  simp [stepOpTF]

@[simp] theorem coe_stepOpTF {d : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (n m : ℕ) (ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    (stepOpTF s ϱ n m ψ : (Fin d → ℝ) → ℝ) = stepOp s ϱ n m (ψ : (Fin d → ℝ) → ℝ) := by
  unfold stepOp stepOpTF
  split_ifs <;> rfl

theorem stepOp_add {d : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (n m : ℕ) {h₁ h₂ : (Fin d → ℝ) → ℝ} (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    (x : Fin d → ℝ) :
    stepOp s ϱ n m (fun y ↦ h₁ y + h₂ y) x = stepOp s ϱ n m h₁ x + stepOp s ϱ n m h₂ x := by
  unfold stepOp
  split_ifs with hnm
  · let k := iterKern s ϱ n (m - n - 1)
    have hc1 := k.hasCompactSupport.convolutionExists_left (lsmul ℝ ℝ) k.continuous
      (hh₁.locallyIntegrable (μ := volume)) x
    have hc2 := k.hasCompactSupport.convolutionExists_left (lsmul ℝ ℝ) k.continuous
      (hh₂.locallyIntegrable (μ := volume)) x
    exact hc1.distrib_add hc2
  · rfl

theorem stepOp_sub {d : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (n m : ℕ) {h₁ h₂ : (Fin d → ℝ) → ℝ} (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    (x : Fin d → ℝ) :
    stepOp s ϱ n m (fun y ↦ h₁ y - h₂ y) x = stepOp s ϱ n m h₁ x - stepOp s ϱ n m h₂ x := by
  unfold stepOp
  split_ifs with hnm
  · let k := iterKern s ϱ n (m - n - 1)
    have h1 := (k.hasCompactSupport.convolutionExists_left (lsmul ℝ ℝ) k.continuous
      (hh₁.locallyIntegrable (μ := volume)) x).integrable
    have h2 := (k.hasCompactSupport.convolutionExists_left (lsmul ℝ ℝ) k.continuous
      (hh₂.locallyIntegrable (μ := volume)) x).integrable
    simp only [convolution_def, lsmul_apply, smul_eq_mul, mul_sub]
    exact integral_sub h1 h2
  · rfl

theorem stepOp_const_mul {d : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (n m : ℕ) (a : ℝ) (h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    stepOp s ϱ n m (fun y ↦ a * h y) x = a * stepOp s ϱ n m h x := by
  unfold stepOp
  split_ifs with hnm
  · simp only [convolution_def, lsmul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by ring)
  · rfl

theorem stepOp_translate {d : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (n m : ℕ) (h : (Fin d → ℝ) → ℝ) (a x : Fin d → ℝ) :
    stepOp s ϱ n m (fun y ↦ h (y - a)) x = stepOp s ϱ n m h (x - a) := by
  unfold stepOp
  split_ifs with hnm
  · simp only [convolution_def, lsmul_apply, smul_eq_mul, sub_right_comm]
  · rfl

theorem continuous_stepOp {d : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (n m : ℕ) {h : (Fin d → ℝ) → ℝ} (hh : Continuous h) : Continuous (stepOp s ϱ n m h) := by
  unfold stepOp
  split_ifs with hnm
  · let k := iterKern s ϱ n (m - n - 1)
    exact (k.hasCompactSupport.contDiff_convolution_left (lsmul ℝ ℝ) k.contDiff
      (hh.locallyIntegrable (μ := volume))).continuous
  · exact hh

/-- Convolution of a compactly supported kernel with a continuous function is associative. -/
private theorem convolution_assoc_continuous {d : ℕ} (f g : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    {h : (Fin d → ℝ) → ℝ} (hh : Continuous h) (x : Fin d → ℝ) :
    ((convTF f g : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] h) x =
      ((f : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume]
        ((g : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] h)) x := by
  obtain ⟨Rf, hRf⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Fin d → ℝ)
  obtain ⟨Rg, hRg⟩ := g.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Fin d → ℝ)
  let R : ℝ := ‖x‖ + max Rf 0 + max Rg 0 + 1
  let hcut : (Fin d → ℝ) → ℝ := (Metric.closedBall (0 : Fin d → ℝ) R).indicator h
  have hmemR : ∀ u v : Fin d → ℝ, u ∈ tsupport (f : (Fin d → ℝ) → ℝ) →
      v ∈ tsupport (g : (Fin d → ℝ) → ℝ) → x - u - v ∈ Metric.closedBall (0 : Fin d → ℝ) R := by
    intro u v hu hv
    have hu' : ‖u‖ ≤ Rf := by simpa [Metric.mem_closedBall, dist_zero_right] using hRf hu
    have hv' : ‖v‖ ≤ Rg := by simpa [Metric.mem_closedBall, dist_zero_right] using hRg hv
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖x - u - v‖ ≤ ‖x - u‖ + ‖v‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + ‖u‖ + ‖v‖ := by linarith [norm_sub_le x u]
      _ ≤ R := by linarith [le_max_left Rf 0, le_max_left Rg 0]
  have hmemR_fg : ∀ w : Fin d → ℝ, w ∈ Function.support (convTF f g : (Fin d → ℝ) → ℝ) →
      x - w ∈ Metric.closedBall (0 : Fin d → ℝ) R := by
    intro w hw
    rcases Set.mem_add.mp (MeasureTheory.support_convolution_subset (lsmul ℝ ℝ) hw) with
      ⟨u, hu, v, hv, rfl⟩
    simpa [sub_add_eq_sub_sub] using hmemR u v (subset_tsupport _ hu) (subset_tsupport _ hv)
  have hL : ((convTF f g : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] h) x =
      ((convTF f g : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] hcut) x := by
    simp only [convolution_def, lsmul_apply, smul_eq_mul]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    by_cases hw : (convTF f g : (Fin d → ℝ) → ℝ) w = 0
    · simp [hw]
    · simp [hcut, Set.indicator_of_mem (hmemR_fg w hw)]
  have hR : ((f : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume]
        ((g : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] h)) x =
      ((f : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume]
        ((g : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] hcut)) x := by
    simp only [convolution_def, lsmul_apply, smul_eq_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu : (f : (Fin d → ℝ) → ℝ) u = 0
    · simp [hu]
    · dsimp only
      congr 1
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      by_cases hv : (g : (Fin d → ℝ) → ℝ) v = 0
      · simp [hv]
      · simp [hcut, Set.indicator_of_mem (hmemR u v (subset_tsupport _ hu) (subset_tsupport _ hv))]
  rw [hL, hR]
  have hf_int : Integrable (f : (Fin d → ℝ) → ℝ) volume :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hg_int : Integrable (g : (Fin d → ℝ) → ℝ) volume :=
    g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin d → ℝ) R).exists_bound_of_continuousOn
    hh.continuousOn
  have hhcut_meas : AEStronglyMeasurable hcut volume :=
    hh.aestronglyMeasurable.indicator Metric.isClosed_closedBall.measurableSet
  have hhcut_bdd : ∀ᵐ y ∂volume, ‖hcut y‖ ≤ max M 0 := ae_of_all _ fun y ↦ by
    by_cases hy : y ∈ Metric.closedBall (0 : Fin d → ℝ) R
    · simp only [hcut, Set.indicator_of_mem hy]; exact (hM y hy).trans (le_max_left _ _)
    · simp only [hcut, Set.indicator_of_notMem hy, norm_zero]; exact le_max_right _ _
  exact congrFun (MeasureTheory.convolution_assoc_of_integrable_of_ae_norm_le
    (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ) (fun _ _ _ ↦ by simp [mul_assoc])
    (μ := volume) hf_int hg_int hhcut_meas hhcut_bdd) x

theorem stepOp_comp {d : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    {n k m : ℕ} (hnk : n ≤ k) (hkm : k ≤ m) {h : (Fin d → ℝ) → ℝ} (hh : Continuous h) :
    stepOp s ϱ n k (stepOp s ϱ k m h) = stepOp s ϱ n m h := by
  rcases eq_or_lt_of_le hnk with rfl | hnk'
  · simp
  · rcases eq_or_lt_of_le hkm with rfl | hkm'
    · simp
    · ext x
      have hnm : n < m := hnk'.trans hkm'
      simp only [stepOp, hnk', hkm', hnm, ↓reduceIte]
      rw [← convolution_assoc_continuous (iterKern s ϱ n (k - n - 1))
        (iterKern s ϱ k (m - k - 1)) hh x]
      have hidx : iterKern s ϱ n (m - n - 1) =
          convTF (iterKern s ϱ n (k - n - 1)) (iterKern s ϱ k (m - k - 1)) := by
        have h1 : n + (k - n - 1) + 1 = k := by omega
        have h2 : (k - n - 1) + (m - k - 1) + 1 = m - n - 1 := by omega
        have hconv := iterKern_convTF_iterKern s ϱ n (k - n - 1) (m - k - 1)
        rw [h1, h2] at hconv
        exact hconv.symm
      rw [hidx]

theorem stepOpTF_comp {d : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    {n k m : ℕ} (hnk : n ≤ k) (hkm : k ≤ m) (ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    stepOpTF s ϱ n k (stepOpTF s ϱ k m ψ) = stepOpTF s ϱ n m ψ := by
  ext x
  simpa [coe_stepOpTF] using congrFun (stepOp_comp s ϱ hnk hkm ψ.continuous) x

theorem stepOpTF_dyadScale_refinable {d : ℕ} (s : Fin d → ℕ)
    {ϱ φ₀ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (href : φ₀ = convTF (dScale s 1 ϱ) (dScale s 1 φ₀)) {n m : ℕ} (hnm : n ≤ m) :
    stepOpTF s ϱ n m (dScale s m φ₀) = dScale s n φ₀ := by
  rcases eq_or_lt_of_le hnm with rfl | hlt
  · simp
  · simp only [stepOpTF, hlt, ↓reduceIte]
    have hidx : n + (m - n - 1) + 1 = m := by omega
    simpa [hidx] using iterKern_convTF_dyadScale_refinable s href n (m - n - 1)

theorem stepOp_one_step {d : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (n : ℕ) (h : (Fin d → ℝ) → ℝ) :
    stepOp s ϱ n (n + 1) h =
      (dScale s (n + 1) ϱ : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] h := by
  simp [stepOp]

/-- Self-adjointness of `stepOp` for an even kernel $\varrho$. -/
theorem integral_stepOp_mul {d : ℕ} {s : Fin d → ℕ} {ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hϱe : ∀ z, ϱ (-z) = ϱ z) (n m : ℕ) {h : (Fin d → ℝ) → ℝ} (hh : Continuous h)
    (ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    ∫ x, stepOp s ϱ n m h x * ψ x = ∫ x, h x * stepOpTF s ϱ n m ψ x := by
  by_cases hnm : n < m
  · simp only [stepOp, stepOpTF, hnm, ↓reduceIte, convTF_apply, convolution_def, lsmul_apply,
      smul_eq_mul]
    let k := iterKern s ϱ n (m - n - 1)
    have hke : ∀ z, k (-z) = k z := iterKern_even hϱe n (m - n - 1)
    have hprod_int : Integrable (Function.uncurry fun x y : Fin d → ℝ ↦
        (k : (Fin d → ℝ) → ℝ) (x - y) * h y * ψ x) (volume.prod volume) := by
      have hcont : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
          (k : (Fin d → ℝ) → ℝ) (p.1 - p.2) * h p.2 * ψ p.1) :=
        ((k.continuous.comp (continuous_fst.sub continuous_snd)).mul
          (hh.comp continuous_snd)).mul (ψ.continuous.comp continuous_fst)
      let K₁ : Set (Fin d → ℝ) := tsupport (ψ : (Fin d → ℝ) → ℝ)
      let K₂ : Set (Fin d → ℝ) :=
        (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.1 - p.2) '' (K₁ ×ˢ tsupport (k : (Fin d → ℝ) → ℝ))
      have hK : IsCompact (K₁ ×ˢ K₂) :=
        ψ.hasCompactSupport.isCompact.prod
          ((ψ.hasCompactSupport.isCompact.prod k.hasCompactSupport.isCompact).image
            (continuous_fst.sub continuous_snd))
      have hcs : HasCompactSupport (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
          (k : (Fin d → ℝ) → ℝ) (p.1 - p.2) * h p.2 * ψ p.1) := by
        refine HasCompactSupport.of_support_subset_isCompact hK fun p hp ↦ ?_
        simp only [Function.mem_support] at hp
        have hψp : p.1 ∈ K₁ := subset_tsupport _ (right_ne_zero_of_mul hp)
        have hkp : p.1 - p.2 ∈ tsupport (k : (Fin d → ℝ) → ℝ) :=
          subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul hp))
        exact ⟨hψp, ⟨(p.1, p.1 - p.2), ⟨hψp, hkp⟩, sub_sub_cancel p.1 p.2⟩⟩
      exact hcont.integrable_of_hasCompactSupport hcs
    have hL : ∫ x, (∫ t, (k : (Fin d → ℝ) → ℝ) t * h (x - t)) * ψ x =
        ∫ x, ∫ y, (k : (Fin d → ℝ) → ℝ) (x - y) * h y * ψ x := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [← integral_mul_const]
      have hsub := integral_sub_left_eq_self
        (fun y : Fin d → ℝ ↦ (k : (Fin d → ℝ) → ℝ) (x - y) * h y * ψ x) volume x
      simpa [sub_sub_cancel] using hsub
    have hR : ∫ y, h y * ∫ t, (k : (Fin d → ℝ) → ℝ) t * ψ (y - t) =
        ∫ y, ∫ x, (k : (Fin d → ℝ) → ℝ) (x - y) * h y * ψ x := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      have hsub := integral_sub_left_eq_self
        (fun x : Fin d → ℝ ↦ (k : (Fin d → ℝ) → ℝ) (x - y) * h y * ψ x) volume y
      rw [← hsub]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only
      have h1 : y - t - y = -t := by abel
      rw [h1, hke t]; ring
    rw [hL, hR]
    exact MeasureTheory.integral_integral_swap hprod_int
  · simp [stepOp, stepOpTF, hnm]

/-- Pointwise bound on `stepOp` in terms of a neighborhood bound on `h`. -/
theorem abs_stepOp_le {d : ℕ} {s : Fin d → ℕ} (hs : ∀ i, 0 < s i)
    {ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)} (hϱ0 : ∀ z, 0 ≤ ϱ z)
    (hϱ1 : ∫ z, (ϱ : (Fin d → ℝ) → ℝ) z = 1)
    (hϱs : tsupport (ϱ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 (1 / 2))
    (n m : ℕ) {h : (Fin d → ℝ) → ℝ} (hh : Continuous h) {x : Fin d → ℝ} {B : ℝ}
    (hle : ∀ y, (∀ i, |y i - x i| ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(n : ℤ))) ^ s i) → |h y| ≤ B) :
    |stepOp s ϱ n m h x| ≤ B := by
  by_cases hnm : n < m
  · simp only [stepOp, hnm, ↓reduceIte, convolution_def, lsmul_apply, smul_eq_mul]
    let k := iterKern s ϱ n (m - n - 1)
    have hk0 : ∀ t, 0 ≤ k t := iterKern_nonneg hϱ0 n (m - n - 1)
    have hk1 : ∫ t, (k : (Fin d → ℝ) → ℝ) t = 1 := integral_iterKern hϱ1 n (m - n - 1)
    have hks := tsupport_iterKern_coord hs hϱs n (m - n - 1)
    have hint1 : Integrable (fun t : Fin d → ℝ ↦ (k : (Fin d → ℝ) → ℝ) t * h (x - t)) volume :=
      have hc := k.continuous.mul (hh.comp (continuous_const.sub continuous_id))
      hc.integrable_of_hasCompactSupport k.hasCompactSupport.mul_right
    have hint2 : Integrable (fun t : Fin d → ℝ ↦ (k : (Fin d → ℝ) → ℝ) t * B) volume :=
      (k.continuous.integrable_of_hasCompactSupport k.hasCompactSupport).mul_const B
    calc |∫ t, (k : (Fin d → ℝ) → ℝ) t * h (x - t)|
        ≤ ∫ t, |(k : (Fin d → ℝ) → ℝ) t * h (x - t)| := MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ t, (k : (Fin d → ℝ) → ℝ) t * B := by
          refine integral_mono hint1.norm hint2 fun t ↦ ?_
          by_cases hkt : k t = 0
          · simp [hkt]
          · rw [abs_mul, abs_of_nonneg (hk0 t)]
            refine mul_le_mul_of_nonneg_left (hle (x - t) fun i ↦ ?_) (hk0 t)
            have hti := hks (subset_tsupport _ hkt) i
            simpa [abs_neg] using hti
      _ = B := by rw [integral_mul_const, hk1, one_mul]
  · simp only [stepOp, hnm, ↓reduceIte]
    exact hle x fun i ↦ by
      simp only [sub_self, abs_zero]
      exact mul_nonneg (by norm_num) (pow_nonneg (zpow_nonneg (by norm_num) _) _)

/-- Support enlargement for `stepOpTF`. -/
theorem tsupport_stepOpTF_coord {d : ℕ} {s : Fin d → ℕ} (hs : ∀ i, 0 < s i)
    {ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hϱs : tsupport (ϱ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 (1 / 2))
    (n m : ℕ) {ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)} {z : Fin d → ℝ} {a : Fin d → ℝ}
    (hψ : tsupport (ψ : (Fin d → ℝ) → ℝ) ⊆ {y : Fin d → ℝ | ∀ i, |y i - z i| ≤ a i}) :
    tsupport (stepOpTF s ϱ n m ψ : (Fin d → ℝ) → ℝ) ⊆
      {x : Fin d → ℝ | ∀ i, |x i - z i| ≤ a i + (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(n : ℤ))) ^ s i} := by
  by_cases hnm : n < m
  · simp only [stepOpTF, hnm, ↓reduceIte]
    have hclosed : IsClosed {x : Fin d → ℝ | ∀ i, |x i - z i| ≤
        a i + (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(n : ℤ))) ^ s i} := by
      have : {x : Fin d → ℝ | ∀ i, |x i - z i| ≤
          a i + (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(n : ℤ))) ^ s i} =
          ⋂ i : Fin d, {x : Fin d → ℝ | |x i - z i| ≤
            a i + (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(n : ℤ))) ^ s i} := by ext x; simp
      rw [this]
      exact isClosed_iInter fun i ↦ isClosed_le
        (continuous_abs.comp ((continuous_apply i).sub continuous_const)) continuous_const
    refine closure_minimal (fun x hx i ↦ ?_) hclosed
    rcases Set.mem_add.mp (MeasureTheory.support_convolution_subset (lsmul ℝ ℝ) hx) with
      ⟨u, hu, v, hv, rfl⟩
    have hu' := tsupport_iterKern_coord hs hϱs n (m - n - 1) (subset_tsupport _ hu) i
    have hv' := hψ (subset_tsupport _ hv) i
    have htri : |u i + v i - z i| ≤ |v i - z i| + |u i| := by
      simpa [add_sub_assoc, add_comm] using abs_add_le (v i - z i) (u i)
    exact htri.trans (add_le_add hv' hu')
  · simp only [stepOpTF, hnm, ↓reduceIte]
    intro x hx i
    exact (hψ hx i).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (pow_nonneg (zpow_nonneg (by norm_num) _) _)))

/-- Lagrange interpolation weights at $0$ on the dyadic nodes $2^{-j}$ ($0 \le j \le M$). -/
theorem exists_lagrange_weights (M : ℕ) :
    ∃ c : Fin (M + 1) → ℝ,
      (∑ j : Fin (M + 1), c j = 1) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ M →
        ∑ j : Fin (M + 1), c j * ((2 : ℝ) ^ (-(j.1 : ℤ))) ^ k = 0) := by
  let v : Fin (M + 1) → ℝ := fun j ↦ (2 : ℝ) ^ (-(j.1 : ℤ))
  have hv_inj : Set.InjOn v (Finset.univ : Finset (Fin (M + 1))) := by
    intro a _ b _ hab
    have hpow : (2 : ℝ) ^ (-(a.1 : ℤ)) = (2 : ℝ) ^ (-(b.1 : ℤ)) := hab
    have heq : -(a.1 : ℤ) = -(b.1 : ℤ) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hlt).ne hpow
      · exact (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hgt).ne' hpow
    exact Fin.ext (by omega)
  let c : Fin (M + 1) → ℝ := fun j ↦ (Lagrange.basis Finset.univ v j).eval 0
  have heval : ∀ P : Polynomial ℝ, P.degree < (Finset.univ : Finset (Fin (M + 1))).card →
      ∑ j : Fin (M + 1), c j * P.eval (v j) = P.eval 0 := fun P hdeg ↦ by
    have hint := Lagrange.eq_interpolate hv_inj hdeg
    have h0 := congrArg (Polynomial.eval 0) hint
    simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C] at h0
    rw [h0]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  refine ⟨c, ?_, fun k hk1 hkM ↦ ?_⟩
  · have hdeg1 : (1 : Polynomial ℝ).degree < (Finset.univ : Finset (Fin (M + 1))).card := by
      rw [Polynomial.degree_one, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.succ_pos M
    simpa [Polynomial.eval_one, mul_one] using heval 1 hdeg1
  · have hdegk : (Polynomial.X ^ k : Polynomial ℝ).degree <
        (Finset.univ : Finset (Fin (M + 1))).card := by
      rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.lt_succ_of_le hkM
    have hk := heval (Polynomial.X ^ k) hdegk
    dsimp only [v] at hk
    rw [Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega : k ≠ 0)] at hk
    simp_rw [Polynomial.eval_pow, Polynomial.eval_X] at hk
    exact hk

private lemma testFunction_finsetSum_apply {d : ℕ} {ι : Type*} (S : Finset ι)
    (F : ι → 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) (x : Fin d → ℝ) :
    (∑ i ∈ S, F i : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) x = ∑ i ∈ S, F i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [Finset.sum_insert ha, ih]

/-- Lagrange-extrapolated multiscale difference operator on functions. -/
noncomputable def diffOp {d M : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (c : Fin (M + 1) → ℝ) (n : ℕ) (h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin (M + 1), c j *
    (stepOp s ϱ (n + 1 + j.1) (n + M + 1) h x - stepOp s ϱ (n + j.1) (n + M + 1) h x)

/-- Lagrange-extrapolated multiscale difference operator on test functions. -/
noncomputable def diffOpTF {d M : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (c : Fin (M + 1) → ℝ) (n : ℕ) (ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) :=
  ∑ j : Fin (M + 1), c j •
    (stepOpTF s ϱ (n + 1 + j.1) (n + M + 1) ψ - stepOpTF s ϱ (n + j.1) (n + M + 1) ψ)

@[simp] theorem diffOpTF_apply {d M : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (c : Fin (M + 1) → ℝ) (n : ℕ) (ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) (x : Fin d → ℝ) :
    diffOpTF s ϱ c n ψ x = diffOp s ϱ c n (ψ : (Fin d → ℝ) → ℝ) x := by
  simp only [diffOpTF, diffOp]
  rw [testFunction_finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [coe_stepOpTF]

theorem diffOp_add {d M : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (c : Fin (M + 1) → ℝ) (n : ℕ) {h₁ h₂ : (Fin d → ℝ) → ℝ}
    (hh₁ : Continuous h₁) (hh₂ : Continuous h₂) (x : Fin d → ℝ) :
    diffOp s ϱ c n (fun y ↦ h₁ y + h₂ y) x = diffOp s ϱ c n h₁ x + diffOp s ϱ c n h₂ x := by
  simp only [diffOp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [stepOp_add s ϱ _ _ hh₁ hh₂ x, stepOp_add s ϱ _ _ hh₁ hh₂ x]; ring

theorem diffOp_sub {d M : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (c : Fin (M + 1) → ℝ) (n : ℕ) {h₁ h₂ : (Fin d → ℝ) → ℝ}
    (hh₁ : Continuous h₁) (hh₂ : Continuous h₂) (x : Fin d → ℝ) :
    diffOp s ϱ c n (fun y ↦ h₁ y - h₂ y) x = diffOp s ϱ c n h₁ x - diffOp s ϱ c n h₂ x := by
  simp only [diffOp, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [stepOp_sub s ϱ _ _ hh₁ hh₂ x, stepOp_sub s ϱ _ _ hh₁ hh₂ x]; ring

theorem diffOp_const_mul {d M : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (c : Fin (M + 1) → ℝ) (n : ℕ) (a : ℝ) (h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    diffOp s ϱ c n (fun y ↦ a * h y) x = a * diffOp s ϱ c n h x := by
  simp only [diffOp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [stepOp_const_mul, stepOp_const_mul]; ring

theorem diffOp_sum {d M : ℕ} {ι : Type*} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (c : Fin (M + 1) → ℝ) (n : ℕ) (S : Finset ι) (F : ι → (Fin d → ℝ) → ℝ)
    (hF : ∀ i ∈ S, Continuous (F i)) (x : Fin d → ℝ) :
    diffOp s ϱ c n (fun y ↦ ∑ i ∈ S, F i y) x = ∑ i ∈ S, diffOp s ϱ c n (F i) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, diffOp]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h0 : ∀ a b, stepOp s ϱ a b (fun _ ↦ (0 : ℝ)) x = 0 := fun a b ↦ by
      unfold stepOp; split_ifs <;> simp [convolution_def]
    rw [h0, h0, sub_self, mul_zero]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    have hFa : Continuous (F a) := hF a (Finset.mem_insert_self a S)
    have hFS : Continuous (fun y ↦ ∑ i ∈ S, F i y) :=
      continuous_finsetSum S fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [diffOp_add s ϱ c n hFa hFS x, ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

theorem diffOp_translate {d M : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (c : Fin (M + 1) → ℝ) (n : ℕ) (h : (Fin d → ℝ) → ℝ) (a x : Fin d → ℝ) :
    diffOp s ϱ c n (fun y ↦ h (y - a)) x = diffOp s ϱ c n h (x - a) := by
  simp only [diffOp, stepOp_translate]

theorem diffOp_conv_phi {d M : ℕ} (s : Fin d → ℕ)
    {ϱ φ₀ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (href : φ₀ = convTF (dScale s 1 ϱ) (dScale s 1 φ₀))
    (c : Fin (M + 1) → ℝ) (n : ℕ) {h : (Fin d → ℝ) → ℝ} (hh : Continuous h) (x : Fin d → ℝ) :
    diffOp s ϱ c n ((dScale s (n + M + 1) φ₀ : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] h) x =
      ∑ j : Fin (M + 1), c j *
        (((dScale s (n + 1 + j.1) φ₀ : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] h) x -
          ((dScale s (n + j.1) φ₀ : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] h) x) := by
  simp only [diffOp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hstep : ∀ a : ℕ, a ≤ n + M + 1 →
      stepOp s ϱ a (n + M + 1)
        ((dScale s (n + M + 1) φ₀ : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] h) x =
      ((dScale s a φ₀ : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] h) x := fun a ha ↦ by
    rcases eq_or_lt_of_le ha with rfl | hlt
    · simp
    · simp only [stepOp, hlt, ↓reduceIte]
      rw [← convolution_assoc_continuous (iterKern s ϱ a (n + M + 1 - a - 1))
        (dScale s (n + M + 1) φ₀) hh x]
      have htf := stepOpTF_dyadScale_refinable s href ha
      simp only [stepOpTF, hlt, ↓reduceIte] at htf
      rw [htf]
  rw [hstep (n + 1 + j.1) (by omega), hstep (n + j.1) (by omega)]

/-- Polynomial annihilation of monomials of degree $< r$ by `diffOp`. -/
theorem diffOp_monomial_eq_zero {d M r : ℕ} {s : Fin d → ℕ} (hs : ∀ i, 0 < s i)
    {ϱ φ₀ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hφ₀1 : ∫ z, (φ₀ : (Fin d → ℝ) → ℝ) z = 1)
    (href : φ₀ = convTF (dScale s 1 ϱ) (dScale s 1 φ₀))
    {c : Fin (M + 1) → ℝ} (hc1 : ∑ j : Fin (M + 1), c j = 1)
    (hck : ∀ k : ℕ, 1 ≤ k → k ≤ M →
      ∑ j : Fin (M + 1), c j * ((2 : ℝ) ^ (-(j.1 : ℤ))) ^ k = 0)
    (hM : ∀ i : Fin d, r * s i ≤ M) (n : ℕ) :
    ∀ k : ℕ, k < r → ∀ (ι : Fin k → Fin d) (x : Fin d → ℝ),
      diffOp s ϱ c n (fun y ↦ ∏ l : Fin k, y (ι l)) x = 0 := by
  classical
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hkr ι x
    let p : (Fin d → ℝ) → ℝ := fun y ↦ ∏ l : Fin k, y (ι l)
    have hp_cont : Continuous p :=
      continuous_finsetProd _ fun l _ ↦ continuous_apply (ι l)
    -- Step 1: Expand `(dScale s m φ₀ ⋆ p) x` as a sum over subsets `S : Finset (Fin k)`.
    have hexpand : ∀ (m : ℕ) (u : Fin d → ℝ),
        ((dScale s m φ₀ : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] p) u =
          ∑ S : Finset (Fin k),
            ((-1 : ℝ) ^ S.card * ((2 : ℝ) ^ (-(m : ℤ))) ^ (∑ l ∈ S, s (ι l)) *
              ∫ z, (φ₀ : (Fin d → ℝ) → ℝ) z * ∏ l ∈ S, z (ι l)) *
              ∏ l ∈ Sᶜ, u (ι l) := fun m u ↦ by
      simp only [convolution_def, lsmul_apply, smul_eq_mul, p, Pi.sub_apply]
      have hpt : ∀ y : Fin d → ℝ,
          (dScale s m φ₀ : (Fin d → ℝ) → ℝ) y * ∏ l : Fin k, (u (ι l) - y (ι l)) =
          ∑ S : Finset (Fin k),
            (((-1 : ℝ) ^ S.card * ∏ l ∈ Sᶜ, u (ι l)) *
              ((dScale s m φ₀ : (Fin d → ℝ) → ℝ) y * ∏ l ∈ S, y (ι l))) := fun y ↦ by
        have hsub : ∏ l : Fin k, (u (ι l) - y (ι l)) =
            ∑ S : Finset (Fin k), (∏ l ∈ S, (-y (ι l))) * (∏ l ∈ Sᶜ, u (ι l)) := by
          have := Fintype.prod_add (fun l : Fin k ↦ -y (ι l)) (fun l : Fin k ↦ u (ι l))
          simpa [sub_eq_neg_add, Finset.compl_eq_univ_sdiff] using this
        rw [hsub, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.prod_neg]; ring
      simp_rw [hpt]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [integral_const_mul]
        have hscale : ∫ y, (dScale s m φ₀ : (Fin d → ℝ) → ℝ) y * ∏ l ∈ S, y (ι l) =
            ((2 : ℝ) ^ (-(m : ℤ))) ^ (∑ l ∈ S, s (ι l)) *
              ∫ z, (φ₀ : (Fin d → ℝ) → ℝ) z * ∏ l ∈ S, z (ι l) := by
          let lam : ℝ := (2 : ℝ) ^ (-(m : ℤ))
          have hlam : 0 < lam := zpow_pos zero_lt_two _
          have hinv : ∀ y : Fin d → ℝ, ∏ l ∈ S, y (ι l) =
              lam ^ (∑ l ∈ S, s (ι l)) * ∏ l ∈ S, anisoDil s lam (y - 0) (ι l) := fun y ↦ by
            rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun l _ ↦ ?_
            simp only [anisoDil_apply, sub_zero]
            rw [← mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_pos hlam _).ne', one_mul]
          have hfun : (fun y : Fin d → ℝ ↦
              (dScale s m φ₀ : (Fin d → ℝ) → ℝ) y * ∏ l ∈ S, y (ι l)) =
              fun y ↦ lam ^ (∑ l ∈ S, s (ι l)) *
                (lam ^ (-(∑ i : Fin d, s i : ℤ)) *
                  ((φ₀ : (Fin d → ℝ) → ℝ) (anisoDil s lam (y - 0)) *
                    ∏ l ∈ S, anisoDil s lam (y - 0) (ι l))) := by
            ext y
            rw [dyadScale_apply, hinv y]
            simp only [sub_zero]; ring
          rw [hfun, integral_const_mul]
          rw [integral_anisoDil_sub s 0 hlam
            (fun z ↦ (φ₀ : (Fin d → ℝ) → ℝ) z * ∏ l ∈ S, z (ι l))]
        rw [hscale]; ring
      · intro S _
        have hcont : Continuous (fun y : Fin d → ℝ ↦
            ((-1 : ℝ) ^ S.card * ∏ l ∈ Sᶜ, u (ι l)) *
              ((dScale s m φ₀ : (Fin d → ℝ) → ℝ) y * ∏ l ∈ S, y (ι l))) :=
          continuous_const.mul ((dScale s m φ₀).continuous.mul
            (continuous_finsetProd _ fun l _ ↦ continuous_apply (ι l)))
        have hcs : HasCompactSupport (fun y : Fin d → ℝ ↦
            ((-1 : ℝ) ^ S.card * ∏ l ∈ Sᶜ, u (ι l)) *
              ((dScale s m φ₀ : (Fin d → ℝ) → ℝ) y * ∏ l ∈ S, y (ι l))) :=
          ((dScale s m φ₀).hasCompactSupport.mul_right).mul_left
        exact hcont.integrable_of_hasCompactSupport hcs
    -- Step 2: Show `∑ j, c j * ((φ_{n+1+j} ⋆ p) x - (φ_{n+j} ⋆ p) x) = 0`.
    have hphi_zero : ∀ m : ℕ,
        ∑ j : Fin (M + 1), c j *
          ((dScale s (m + j.1) φ₀ : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] p) x = p x := by
      intro m
      simp_rw [hexpand (m + _)]
      rw [show (∑ j : Fin (M + 1), c j * ∑ S : Finset (Fin k),
            ((-1 : ℝ) ^ S.card * ((2 : ℝ) ^ (-((m + j.1 : ℕ) : ℤ))) ^ (∑ l ∈ S, s (ι l)) *
              ∫ z, (φ₀ : (Fin d → ℝ) → ℝ) z * ∏ l ∈ S, z (ι l)) * ∏ l ∈ Sᶜ, x (ι l)) =
          ∑ S : Finset (Fin k),
            ((∑ j : Fin (M + 1), c j * ((2 : ℝ) ^ (-(j.1 : ℤ))) ^ (∑ l ∈ S, s (ι l))) *
              ((-1 : ℝ) ^ S.card * ((2 : ℝ) ^ (-(m : ℤ))) ^ (∑ l ∈ S, s (ι l)) *
                (∫ z, (φ₀ : (Fin d → ℝ) → ℝ) z * ∏ l ∈ S, z (ι l)) * ∏ l ∈ Sᶜ, x (ι l))) by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpow : (2 : ℝ) ^ (-((m + j.1 : ℕ) : ℤ)) =
            (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ (-(j.1 : ℤ)) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
        rw [hpow, mul_pow]; ring]
      rw [Finset.sum_eq_single (∅ : Finset (Fin k))]
      · simp [hc1, hφ₀1, p]
      · intro S _ hSne
        have hSpos : 1 ≤ ∑ l ∈ S, s (ι l) := by
          obtain ⟨l₀, hl₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
          exact (hs (ι l₀)).trans_le
            (Finset.single_le_sum (f := fun l ↦ s (ι l)) (fun l _ ↦ Nat.zero_le _) hl₀)
        have hSM : ∑ l ∈ S, s (ι l) ≤ M := by
          have hcard : S.card ≤ k := by simpa using Finset.card_le_univ S
          rcases S.eq_empty_or_nonempty with rfl | hne
          · simp
          · obtain ⟨l₀, _, hl₀⟩ := Finset.exists_max_image S (fun l ↦ s (ι l)) hne
            calc ∑ l ∈ S, s (ι l) ≤ ∑ _l ∈ S, s (ι l₀) := Finset.sum_le_sum hl₀
              _ = S.card * s (ι l₀) := by simp
              _ ≤ r * s (ι l₀) := Nat.mul_le_mul_right _ (hcard.trans hkr.le)
              _ ≤ M := hM (ι l₀)
        rw [hck _ hSpos hSM, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hLHS : diffOp s ϱ c n
        ((dScale s (n + M + 1) φ₀ : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] p) x = 0 := by
      rw [diffOp_conv_phi s href c n hp_cont x]
      have hsplit : ∑ j : Fin (M + 1), c j *
          (((dScale s (n + 1 + j.1) φ₀ : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] p) x -
            ((dScale s (n + j.1) φ₀ : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] p) x) =
          (∑ j : Fin (M + 1), c j *
            ((dScale s (n + 1 + j.1) φ₀ : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] p) x) -
          (∑ j : Fin (M + 1), c j *
            ((dScale s (n + j.1) φ₀ : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] p) x) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ mul_sub _ _ _
      rw [hsplit, hphi_zero (n + 1), hphi_zero n, sub_self]
    -- Step 3: Apply `diffOp` to the expansion of `dScale s (n + M + 1) φ₀ ⋆ p`.
    have hfun_eq : ((dScale s (n + M + 1) φ₀ : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] p) =
        fun u ↦ ∑ S : Finset (Fin k),
          (((-1 : ℝ) ^ S.card * ((2 : ℝ) ^ (-((n + M + 1 : ℕ) : ℤ))) ^ (∑ l ∈ S, s (ι l)) *
            ∫ z, (φ₀ : (Fin d → ℝ) → ℝ) z * ∏ l ∈ S, z (ι l)) * ∏ l ∈ Sᶜ, u (ι l)) :=
      funext (hexpand (n + M + 1))
    rw [hfun_eq, diffOp_sum] at hLHS
    · rw [Finset.sum_eq_single (∅ : Finset (Fin k))] at hLHS
      · simpa [hφ₀1, p] using hLHS
      · intro S _ hSne
        rw [diffOp_const_mul]
        have hlt : Sᶜ.card < k := by
          have hsum := Finset.card_add_card_compl S
          have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
          rw [Fintype.card_fin] at hsum; omega
        let T : Finset (Fin k) := Sᶜ
        let e : Fin T.card ≃ {l : Fin k // l ∈ T} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
        have hprod_eq : (fun u : Fin d → ℝ ↦ ∏ l ∈ T, u (ι l)) =
            fun u ↦ ∏ j : Fin T.card, u (ι (e j).1) := by
          ext u
          rw [← Finset.prod_coe_sort T (fun l ↦ u (ι l))]
          exact (Equiv.prod_comp e (fun l : {l : Fin k // l ∈ T} ↦ u (ι l.1))).symm
        change _ * diffOp s ϱ c n (fun u ↦ ∏ l ∈ T, u (ι l)) x = 0
        rw [hprod_eq, ih T.card hlt (hlt.trans hkr) (fun j ↦ ι (e j).1) x, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro S _
      exact continuous_const.mul (continuous_finsetProd _ fun l _ ↦ continuous_apply (ι l))

/-- Polynomial annihilation of homogeneous continuous multilinear polynomials of degree $< r$
centered at $x$ by `diffOp`. -/
theorem diffOp_multilinear_eq_zero {d M r : ℕ} {s : Fin d → ℕ} (hs : ∀ i, 0 < s i)
    {ϱ φ₀ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hφ₀1 : ∫ z, (φ₀ : (Fin d → ℝ) → ℝ) z = 1)
    (href : φ₀ = convTF (dScale s 1 ϱ) (dScale s 1 φ₀))
    {c : Fin (M + 1) → ℝ} (hc1 : ∑ j : Fin (M + 1), c j = 1)
    (hck : ∀ k : ℕ, 1 ≤ k → k ≤ M →
      ∑ j : Fin (M + 1), c j * ((2 : ℝ) ^ (-(j.1 : ℤ))) ^ k = 0)
    (hM : ∀ i : Fin d, r * s i ≤ M) (n : ℕ) {k : ℕ} (hk : k < r)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Fin d → ℝ) ℝ) (x : Fin d → ℝ) :
    diffOp s ϱ c n (fun y ↦ A (fun _ ↦ y - x)) x = 0 := by
  have htr : diffOp s ϱ c n (fun y ↦ A (fun _ ↦ y - x)) x =
      diffOp s ϱ c n (fun y ↦ A (fun _ ↦ y)) 0 := by
    simpa [sub_self] using diffOp_translate s ϱ c n (fun y ↦ A (fun _ ↦ y)) x x
  rw [htr]
  have hexpand : (fun y : Fin d → ℝ ↦ A (fun _ ↦ y)) =
      fun y ↦ ∑ ι : Fin k → Fin d,
        A (fun l ↦ Pi.single (ι l) (1 : ℝ)) * (∏ l : Fin k, y (ι l)) := by
    ext y
    have hy : ∀ l : Fin k, y = ∑ i : Fin d, y i • Pi.single i (1 : ℝ) := fun _ ↦ by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have h1 : A (fun _ ↦ y) =
        A.toMultilinearMap (fun _ ↦ ∑ i : Fin d, y i • Pi.single i (1 : ℝ)) := by
      change A.toMultilinearMap (fun _ ↦ y) = _
      congr 1; funext l; exact hy l
    rw [h1, A.toMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun ι _ ↦ ?_
    rw [A.toMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]; rfl
  rw [hexpand, diffOp_sum]
  · refine Finset.sum_eq_zero fun ι _ ↦ ?_
    rw [diffOp_const_mul, diffOp_monomial_eq_zero hs hφ₀1 href hc1 hck hM n k hk ι 0, mul_zero]
  · intro ι _
    exact continuous_const.mul (continuous_finsetProd _ fun l _ ↦ continuous_apply (ι l))

end MultiscaleOperators

/-! ### Multivariate Taylor remainder and order-$r$ bounds on `diffOpTF` -/

section TaylorBounds

private lemma iteratedDeriv_comp_line {d : ℕ} {φ : (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (w h : Fin d → ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ φ (w + u • h)) t =
      iteratedFDeriv ℝ k φ (w + t • h) (fun _ ↦ h) := by
  let L : ℝ →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) h
  have hline : (fun u : ℝ ↦ φ (w + u • h)) = (fun v ↦ φ (w + v)) ∘ L := by
    ext u; simp [L]
  have hφ' : ContDiff ℝ (⊤ : ℕ∞) (fun v : Fin d → ℝ ↦ φ (w + v)) :=
    hφ.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, hline,
    L.iteratedFDeriv_comp_right hφ' t (by exact_mod_cast le_top)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, L,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
  rw [iteratedFDeriv_comp_add_left]

/-- Order-$r$ multivariate Taylor remainder bound for smooth functions on $\mathbb{R}^d$,
uniformly valid for all $r \in \mathbb{N}$ including $r = 0$. -/
theorem abs_sub_taylor_le {d : ℕ} {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (r : ℕ)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ u, ‖iteratedFDeriv ℝ r φ u‖ ≤ B) (w h : Fin d → ℝ) :
    |φ (w + h) - ∑ k ∈ Finset.range r,
      ((Nat.factorial k : ℝ)⁻¹ * iteratedFDeriv ℝ k φ w (fun _ ↦ h))| ≤ B * ‖h‖ ^ r := by
  cases r with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one]
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hB (w + h)
  | succ m =>
    let g : ℝ → ℝ := fun u ↦ φ (w + u • h)
    have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
      hφ.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hgb : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖iteratedDerivWithin (m + 1) g (Set.Icc 0 1) t‖ ≤ B * ‖h‖ ^ (m + 1) := fun t ht ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hg.contDiffAt.of_le (by simp)) ht, iteratedDeriv_comp_line hφ w h (m + 1) t]
      calc ‖iteratedFDeriv ℝ (m + 1) φ (w + t • h) (fun _ ↦ h)‖
          ≤ ‖iteratedFDeriv ℝ (m + 1) φ (w + t • h)‖ * ∏ _l : Fin (m + 1), ‖h‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ (m + 1) φ (w + t • h)‖ * ‖h‖ ^ (m + 1) := by simp
        _ ≤ B * ‖h‖ ^ (m + 1) := mul_le_mul_of_nonneg_right (hB _) (pow_nonneg (norm_nonneg _) _)
    have htay := taylor_mean_remainder_bound (a := (0 : ℝ)) (b := 1) (n := m)
      (hg.contDiffOn.of_le (by simp)) (Set.right_mem_Icc.mpr zero_le_one) hgb
    have hpoly : taylorWithinEval g m (Set.Icc 0 1) 0 1 =
        ∑ k ∈ Finset.range (m + 1),
          ((Nat.factorial k : ℝ)⁻¹ * iteratedFDeriv ℝ k φ w (fun _ ↦ h)) := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hg.contDiffAt.of_le (by simp)) (Set.left_mem_Icc.mpr zero_le_one),
        iteratedDeriv_comp_line hφ w h k 0]
      simp [smul_eq_mul]
    rw [hpoly, sub_zero, one_pow, mul_one, Real.norm_eq_abs] at htay
    have hfac : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hg1 : g 1 = φ (w + h) := by simp [g]
    rw [← hg1]
    exact htay.trans (div_le_self (mul_nonneg hB0 (pow_nonneg (norm_nonneg _) _)) hfac)

/-- Pointwise bound on `diffOpTF` for any test function $\psi \in \mathcal{D}(\mathbb{R}^d)$
with $r$-th derivative bounded by $B$. -/
theorem abs_diffOpTF_le {d M r : ℕ} {s : Fin d → ℕ} (hs : ∀ i, 0 < s i)
    {ϱ φ₀ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)} (hϱ0 : ∀ z, 0 ≤ ϱ z)
    (hϱ1 : ∫ z, (ϱ : (Fin d → ℝ) → ℝ) z = 1)
    (hϱs : tsupport (ϱ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 (1 / 2))
    (hφ₀1 : ∫ z, (φ₀ : (Fin d → ℝ) → ℝ) z = 1)
    (href : φ₀ = convTF (dScale s 1 ϱ) (dScale s 1 φ₀))
    {c : Fin (M + 1) → ℝ} (hc1 : ∑ j : Fin (M + 1), c j = 1)
    (hck : ∀ k : ℕ, 1 ≤ k → k ≤ M →
      ∑ j : Fin (M + 1), c j * ((2 : ℝ) ^ (-(j.1 : ℤ))) ^ k = 0)
    (hM : ∀ i : Fin d, r * s i ≤ M) (n : ℕ)
    {ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ u, ‖iteratedFDeriv ℝ r (ψ : (Fin d → ℝ) → ℝ) u‖ ≤ B) (x : Fin d → ℝ) :
    |diffOpTF s ϱ c n ψ x| ≤
      (2 * ∑ j : Fin (M + 1), |c j|) * B * ((2 : ℝ) ^ (-(n : ℤ))) ^ r := by
  let P : (Fin d → ℝ) → ℝ := fun y ↦
    ∑ k ∈ Finset.range r,
      ((Nat.factorial k : ℝ)⁻¹ * iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) x (fun _ ↦ y - x))
  have hP_cont : Continuous P :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul
      ((iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) x).cont.comp
        (continuous_pi fun _ ↦ continuous_id.sub continuous_const))
  have hP_zero : diffOp s ϱ c n P x = 0 := by
    rw [diffOp_sum]
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [diffOp_const_mul,
        diffOp_multilinear_eq_zero hs hφ₀1 href hc1 hck hM n (Finset.mem_range.mp hk) _ x,
        mul_zero]
    · intro k _
      exact continuous_const.mul ((iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) x).cont.comp
        (continuous_pi fun _ ↦ continuous_id.sub continuous_const))
  have hsub : diffOpTF s ϱ c n ψ x = diffOp s ϱ c n (fun y ↦ ψ y - P y) x := by
    rw [diffOpTF_apply, diffOp_sub s ϱ c n ψ.continuous hP_cont x, hP_zero, sub_zero]
  rw [hsub, diffOp]
  have hrem : ∀ (a : ℕ), n ≤ a →
      |stepOp s ϱ a (n + M + 1) (fun y ↦ ψ y - P y) x| ≤ B * ((2 : ℝ) ^ (-(n : ℤ))) ^ r := by
    intro a ha
    refine abs_stepOp_le hs hϱ0 hϱ1 hϱs a (n + M + 1) (ψ.continuous.sub hP_cont) fun y hy ↦ ?_
    have hyx : ‖y - x‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
      refine (pi_norm_le_iff_of_nonneg (zpow_nonneg (by norm_num) _)).mpr fun i ↦ ?_
      have h2a : (2 : ℝ) ^ (-(a : ℤ)) ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2n1 : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have hpow : ((2 : ℝ) ^ (-(a : ℤ))) ^ s i ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
        (pow_le_pow_left₀ (zpow_nonneg (by norm_num) _) h2a (s i)).trans
          ((pow_le_pow_of_le_one (zpow_nonneg (by norm_num) _) h2n1 (hs i)).trans_eq (pow_one _))
      have hi := hy i
      rw [Real.norm_eq_abs, Pi.sub_apply]
      nlinarith [zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(n : ℤ))]
    have htay := abs_sub_taylor_le ψ.contDiff r hB0 hB x (y - x)
    rw [add_sub_cancel] at htay
    exact htay.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hyx r) hB0)
  calc |∑ j : Fin (M + 1), c j *
          (stepOp s ϱ (n + 1 + j.1) (n + M + 1) (fun y ↦ ψ y - P y) x -
            stepOp s ϱ (n + j.1) (n + M + 1) (fun y ↦ ψ y - P y) x)|
      ≤ ∑ j : Fin (M + 1), |c j *
          (stepOp s ϱ (n + 1 + j.1) (n + M + 1) (fun y ↦ ψ y - P y) x -
            stepOp s ϱ (n + j.1) (n + M + 1) (fun y ↦ ψ y - P y) x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (M + 1), |c j| * (2 * (B * ((2 : ℝ) ^ (-(n : ℤ))) ^ r)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h1 := hrem (n + 1 + j.1) (by omega)
        have h2 := hrem (n + j.1) (by omega)
        exact (abs_sub _ _).trans (by linarith)
    _ = (2 * ∑ j : Fin (M + 1), |c j|) * B * ((2 : ℝ) ^ (-(n : ℤ))) ^ r := by
        rw [← Finset.sum_mul]; ring

/-- Order-$r$ bound on `diffOpTF` applied to an anisotropically rescaled unit-ball test function
$\varphi_z^\lambda$ for $2^{-n} \le \lambda \le 1$. -/
theorem abs_diffOpTF_anisoScale_le {d M r : ℕ} {s : Fin d → ℕ} (hs : ∀ i, 0 < s i)
    {ϱ φ₀ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)} (hϱ0 : ∀ z, 0 ≤ ϱ z)
    (hϱ1 : ∫ z, (ϱ : (Fin d → ℝ) → ℝ) z = 1)
    (hϱs : tsupport (ϱ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 (1 / 2))
    (hφ₀1 : ∫ z, (φ₀ : (Fin d → ℝ) → ℝ) z = 1)
    (href : φ₀ = convTF (dScale s 1 ϱ) (dScale s 1 φ₀))
    {c : Fin (M + 1) → ℝ} (hc1 : ∑ j : Fin (M + 1), c j = 1)
    (hck : ∀ k : ℕ, 1 ≤ k → k ≤ M →
      ∑ j : Fin (M + 1), c j * ((2 : ℝ) ^ (-(j.1 : ℤ))) ^ k = 0)
    (hM : ∀ i : Fin d, r * s i ≤ M) (n : ℕ)
    {z : Fin d → ℝ} {lam : ℝ} (hlam : 0 < lam) (hn_le : (2 : ℝ) ^ (-(n : ℤ)) ≤ lam)
    {φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hφr : ∀ u, ‖iteratedFDeriv ℝ r (φ : (Fin d → ℝ) → ℝ) u‖ ≤ 1) (x : Fin d → ℝ) :
    |diffOpTF s ϱ c n (anisoScale s z hlam φ) x| ≤
      (2 * ∑ j : Fin (M + 1), |c j|) * lam ^ (-(∑ i : Fin d, s i : ℤ)) *
        ((2 : ℝ) ^ (-(n : ℤ)) / lam) ^ r := by
  let ψ := anisoScale s z hlam φ
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := (anisoDilCLE s hlam).toContinuousLinearMap
  let w : Fin d → ℝ := anisoDil s lam (x - z)
  let P : (Fin d → ℝ) → ℝ := fun y ↦
    lam ^ (-(∑ i : Fin d, s i : ℤ)) * ∑ k ∈ Finset.range r,
      ((Nat.factorial k : ℝ)⁻¹ * iteratedFDeriv ℝ k (φ : (Fin d → ℝ) → ℝ) w (fun _ ↦ L (y - x)))
  have hP_cont : Continuous P :=
    continuous_const.mul (continuous_finsetSum _ fun k _ ↦ continuous_const.mul
      ((iteratedFDeriv ℝ k (φ : (Fin d → ℝ) → ℝ) w).cont.comp
        (continuous_pi fun _ ↦ L.continuous.comp (continuous_id.sub continuous_const))))
  have hP_zero : diffOp s ϱ c n P x = 0 := by
    rw [diffOp_const_mul, diffOp_sum]
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k hk ↦ ?_)
      let Ak : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Fin d → ℝ) ℝ :=
        (iteratedFDeriv ℝ k (φ : (Fin d → ℝ) → ℝ) w).compContinuousLinearMap (fun _ ↦ L)
      have hAk : (fun y : Fin d → ℝ ↦
          iteratedFDeriv ℝ k (φ : (Fin d → ℝ) → ℝ) w (fun _ ↦ L (y - x))) =
          fun y ↦ Ak (fun _ ↦ y - x) := rfl
      rw [diffOp_const_mul, hAk,
        diffOp_multilinear_eq_zero hs hφ₀1 href hc1 hck hM n (Finset.mem_range.mp hk) Ak x,
        mul_zero]
    · intro k _
      exact continuous_const.mul ((iteratedFDeriv ℝ k (φ : (Fin d → ℝ) → ℝ) w).cont.comp
        (continuous_pi fun _ ↦ L.continuous.comp (continuous_id.sub continuous_const)))
  have hsub : diffOpTF s ϱ c n ψ x = diffOp s ϱ c n (fun y ↦ ψ y - P y) x := by
    rw [diffOpTF_apply, diffOp_sub s ϱ c n ψ.continuous hP_cont x, hP_zero, sub_zero]
  rw [hsub, diffOp]
  let bound : ℝ := lam ^ (-(∑ i : Fin d, s i : ℤ)) * ((2 : ℝ) ^ (-(n : ℤ)) / lam) ^ r
  have hrem : ∀ a : ℕ, n ≤ a →
      |stepOp s ϱ a (n + M + 1) (fun y ↦ ψ y - P y) x| ≤ bound := fun a ha ↦ by
    refine abs_stepOp_le hs hϱ0 hϱ1 hϱs a (n + M + 1) (ψ.continuous.sub hP_cont)
      fun y hy ↦ ?_
    have hL_norm : ‖L (y - x)‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) / lam := by
      refine (pi_norm_le_iff_of_nonneg (div_nonneg (zpow_nonneg (by norm_num) _) hlam.le)).mpr
        fun i ↦ ?_
      have h2a : (2 : ℝ) ^ (-(a : ℤ)) ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hratio1 : (2 : ℝ) ^ (-(n : ℤ)) / lam ≤ 1 := (div_le_one hlam).mpr hn_le
      have hratio0 : 0 ≤ (2 : ℝ) ^ (-(n : ℤ)) / lam :=
        div_nonneg (zpow_nonneg (by norm_num) _) hlam.le
      have hi := hy i
      have hLy : ‖L (y - x) i‖ = lam ^ (-(s i : ℤ)) * |y i - x i| := by
        simp [L, anisoDilCLE_apply, anisoDil_apply, Real.norm_eq_abs, abs_of_pos hlam]
      rw [hLy]
      calc lam ^ (-(s i : ℤ)) * |y i - x i|
          ≤ lam ^ (-(s i : ℤ)) * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (-(a : ℤ))) ^ s i) :=
            mul_le_mul_of_nonneg_left hi (zpow_nonneg hlam.le _)
        _ ≤ lam ^ (-(s i : ℤ)) * ((2 : ℝ) ^ (-(n : ℤ))) ^ s i := by
            refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg hlam.le _)
            have hpow_le := pow_le_pow_left₀ (zpow_nonneg (by norm_num) _) h2a (s i)
            nlinarith [pow_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(n : ℤ))) (s i)]
        _ = ((2 : ℝ) ^ (-(n : ℤ)) / lam) ^ s i := by
            rw [div_pow, zpow_neg, zpow_natCast, div_eq_inv_mul]
        _ ≤ (2 : ℝ) ^ (-(n : ℤ)) / lam :=
            (pow_le_pow_of_le_one hratio0 hratio1 (hs i)).trans_eq (pow_one _)
    have hadd : anisoDil s lam (y - z) = w + L (y - x) := by
      ext i; simp only [w, L, anisoDil_apply, Pi.add_apply, Pi.sub_apply]
      change lam ^ (-(s i : ℤ)) * (y i - z i) =
        lam ^ (-(s i : ℤ)) * (x i - z i) + lam ^ (-(s i : ℤ)) * (y i - x i)
      ring
    have hdiff : ψ y - P y = lam ^ (-(∑ i : Fin d, s i : ℤ)) *
        (φ (w + L (y - x)) - ∑ k ∈ Finset.range r,
          ((Nat.factorial k : ℝ)⁻¹ *
            iteratedFDeriv ℝ k (φ : (Fin d → ℝ) → ℝ) w (fun _ ↦ L (y - x)))) := by
      simp only [ψ, anisoScale_apply, P, hadd]; ring
    change |ψ y - P y| ≤ bound
    rw [hdiff, abs_mul, abs_of_pos (zpow_pos hlam _)]
    refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg hlam.le _)
    have htay := abs_sub_taylor_le φ.contDiff r zero_le_one hφr w (L (y - x))
    rw [one_mul] at htay
    exact htay.trans (pow_le_pow_left₀ (norm_nonneg _) hL_norm r)
  calc |∑ j : Fin (M + 1), c j *
          (stepOp s ϱ (n + 1 + j.1) (n + M + 1) (fun y ↦ ψ y - P y) x -
            stepOp s ϱ (n + j.1) (n + M + 1) (fun y ↦ ψ y - P y) x)|
      ≤ ∑ j : Fin (M + 1), |c j *
          (stepOp s ϱ (n + 1 + j.1) (n + M + 1) (fun y ↦ ψ y - P y) x -
            stepOp s ϱ (n + j.1) (n + M + 1) (fun y ↦ ψ y - P y) x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (M + 1), |c j| * (2 * bound) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact (abs_sub _ _).trans (by
          linarith [hrem (n + 1 + j.1) (by omega), hrem (n + j.1) (by omega)])
    _ = (2 * ∑ j : Fin (M + 1), |c j|) * lam ^ (-(∑ i : Fin d, s i : ℤ)) *
          ((2 : ℝ) ^ (-(n : ℤ)) / lam) ^ r := by
        rw [← Finset.sum_mul]; dsimp [bound]; ring

/-- Coordinate support enlargement for `diffOpTF`. -/
theorem tsupport_diffOpTF_coord {d M : ℕ} {s : Fin d → ℕ} (hs : ∀ i, 0 < s i)
    {ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hϱs : tsupport (ϱ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 (1 / 2))
    (c : Fin (M + 1) → ℝ) (n : ℕ) {ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    {z : Fin d → ℝ} {a : Fin d → ℝ}
    (hψ : tsupport (ψ : (Fin d → ℝ) → ℝ) ⊆ {y : Fin d → ℝ | ∀ i, |y i - z i| ≤ a i}) :
    tsupport (diffOpTF s ϱ c n ψ : (Fin d → ℝ) → ℝ) ⊆
      {x : Fin d → ℝ | ∀ i, |x i - z i| ≤ a i + (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(n : ℤ))) ^ s i} := by
  have hclosed : IsClosed {x : Fin d → ℝ | ∀ i, |x i - z i| ≤
      a i + (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(n : ℤ))) ^ s i} := by
    have : {x : Fin d → ℝ | ∀ i, |x i - z i| ≤
        a i + (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(n : ℤ))) ^ s i} =
        ⋂ i : Fin d, {x : Fin d → ℝ | |x i - z i| ≤
          a i + (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(n : ℤ))) ^ s i} := by ext x; simp
    rw [this]
    exact isClosed_iInter fun i ↦ isClosed_le
      (continuous_abs.comp ((continuous_apply i).sub continuous_const)) continuous_const
  refine closure_minimal (fun x hx ↦ ?_) hclosed
  by_contra hnot
  apply hx
  simp only [diffOpTF_apply, diffOp]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hzero : ∀ m : ℕ, n ≤ m → stepOp s ϱ m (n + M + 1) (ψ : (Fin d → ℝ) → ℝ) x = 0 := by
    intro m hm
    rw [← coe_stepOpTF]
    refine image_eq_zero_of_notMem_tsupport fun hx' ↦ hnot fun i ↦ ?_
    have hi := tsupport_stepOpTF_coord hs hϱs m (n + M + 1) hψ hx' i
    have h2 : ((2 : ℝ) ^ (-(m : ℤ))) ^ s i ≤ ((2 : ℝ) ^ (-(n : ℤ))) ^ s i :=
      pow_le_pow_left₀ (zpow_nonneg (by norm_num) _)
        (zpow_le_zpow_right₀ (by norm_num) (by omega)) _
    linarith
  rw [hzero (n + 1 + j.1) (by omega), hzero (n + j.1) (by omega), sub_self, mul_zero]

end TaylorBounds

/-! ### Anisotropic distance, distribution pairings, and dyadic series helpers -/

section DistributionPairingHelpers

/-- Anisotropic distance $d_{\mathfrak{s}}(x, y) = \sum_{i=1}^d |x_i - y_i|^{1/\mathfrak{s}_i}$. -/
noncomputable def anisoDist {d : ℕ} (s : Fin d → ℕ) (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, |x i - y i| ^ ((s i : ℝ)⁻¹)

theorem anisoDist_def {d : ℕ} (s : Fin d → ℕ) (x y : Fin d → ℝ) :
    anisoDist s x y = ∑ i : Fin d, |x i - y i| ^ ((s i : ℝ)⁻¹) := rfl

theorem anisoDist_nonneg {d : ℕ} (s : Fin d → ℕ) (x y : Fin d → ℝ) :
    0 ≤ anisoDist s x y :=
  Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

theorem anisoDist_self {d : ℕ} {s : Fin d → ℕ} (hs : ∀ i, 0 < s i) (x : Fin d → ℝ) :
    anisoDist s x x = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (hs i).ne'))]

theorem continuous_anisoDist_left {d : ℕ} (s : Fin d → ℕ) (x : Fin d → ℝ) :
    Continuous (fun y ↦ anisoDist s y x) :=
  continuous_finsetSum _ fun i _ ↦ continuous_iff_continuousAt.mpr fun _ ↦
    ((continuous_abs.comp ((continuous_apply i).sub continuous_const)).continuousAt).rpow_const
      (Or.inr (inv_nonneg.mpr (Nat.cast_nonneg _)))

theorem anisoDist_le_of_coord_le {d : ℕ} {s : Fin d → ℕ} (hs : ∀ i, 0 < s i)
    {x y : Fin d → ℝ} {C lam : ℝ} (hC : 1 ≤ C) (hlam : 0 < lam)
    (hcoord : ∀ i, |x i - y i| ≤ C * lam ^ s i) :
    anisoDist s x y ≤ C * (d : ℝ) * lam := by
  calc anisoDist s x y
      ≤ ∑ _i : Fin d, C * lam := Finset.sum_le_sum fun i _ ↦ by
        have hp : (0 : ℝ) < (s i : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (hs i))
        have hsi1 : (1 : ℝ) ≤ (s i : ℝ) := by exact_mod_cast hs i
        have hp1 : (s i : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsi1
        have hC0 : 0 ≤ C := by linarith
        calc |x i - y i| ^ ((s i : ℝ)⁻¹)
            ≤ (C * lam ^ s i) ^ ((s i : ℝ)⁻¹) :=
              Real.rpow_le_rpow (abs_nonneg _) (hcoord i) hp.le
          _ = C ^ ((s i : ℝ)⁻¹) * (lam ^ s i) ^ ((s i : ℝ)⁻¹) :=
              Real.mul_rpow hC0 (pow_nonneg hlam.le _)
          _ = C ^ ((s i : ℝ)⁻¹) * lam := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le,
                mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hs i).ne'), Real.rpow_one]
          _ ≤ C * lam := by
              refine mul_le_mul_of_nonneg_right ?_ hlam.le
              simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC hp1
    _ = C * (d : ℝ) * lam := by simp [Finset.sum_const]; ring

theorem anisoScale_smul {d : ℕ} (s : Fin d → ℕ) (x : Fin d → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (c : ℝ) (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    anisoScale s x hlam (c • φ) = c • anisoScale s x hlam φ := by
  ext y
  simp only [anisoScale_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem exists_pos_smul_unitBall {d : ℕ} (r : ℕ)
    {φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hsupp : tsupport (φ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 1) :
    ∃ C : ℝ, 0 < C ∧
      (tsupport ((C⁻¹ • φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) : (Fin d → ℝ) → ℝ) ⊆
        Metric.closedBall 0 1 ∧
        ∀ k ≤ r, ∀ z : Fin d → ℝ,
          ‖iteratedFDeriv ℝ k ((C⁻¹ • φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
            (Fin d → ℝ) → ℝ) z‖ ≤ 1) := by
  have hbdd : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Fin d → ℝ,
      ‖iteratedFDeriv ℝ k (φ : (Fin d → ℝ) → ℝ) z‖ ≤ M := fun k ↦ by
    obtain ⟨M, hM⟩ :=
      ((φ.contDiff.continuous_iteratedFDeriv (m := k)
        (by simp)).norm).bounded_above_of_compact_support
        (φ.hasCompactSupport.iteratedFDeriv k).norm
    exact ⟨max M 0, le_max_right _ _, fun z ↦ by
      have hz := hM z
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hz
      exact hz.trans (le_max_left _ _)⟩
  choose M hM0 hM using hbdd
  let C : ℝ := 1 + ∑ k ∈ Finset.range (r + 1), M k
  have hC : 0 < C := by
    have hsum : 0 ≤ ∑ k ∈ Finset.range (r + 1), M k := Finset.sum_nonneg fun k _ ↦ hM0 k
    linarith
  have hCi : 0 < C⁻¹ := inv_pos.mpr hC
  refine ⟨C, hC, (tsupport_smul_subset_right (fun _ ↦ C⁻¹) _).trans hsupp, fun k hk z ↦ ?_⟩
  have hcoe : ((C⁻¹ • φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) : (Fin d → ℝ) → ℝ) =
      C⁻¹ • (φ : (Fin d → ℝ) → ℝ) := rfl
  rw [hcoe, iteratedFDeriv_const_smul_apply (φ.contDiff.contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_eq_abs, abs_of_pos hCi]
  have hMk : M k ≤ C := by
    have hle := Finset.single_le_sum (fun j _ ↦ hM0 j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    linarith
  calc C⁻¹ * ‖iteratedFDeriv ℝ k (φ : (Fin d → ℝ) → ℝ) z‖
      ≤ C⁻¹ * M k := mul_le_mul_of_nonneg_left (hM k z) hCi.le
    _ ≤ C⁻¹ * C := mul_le_mul_of_nonneg_left hMk hCi.le
    _ = 1 := inv_mul_cancel₀ hC.ne'

private lemma translatePairing_dyadScale {d : ℕ} {s : Fin d → ℕ}
    (T : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)) (m : ℕ)
    (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) (x : Fin d → ℝ) :
    T.translatePairing (dScale s m φ) x =
      T (anisoScale s x (zpow_pos zero_lt_two (-(m : ℤ))) φ) :=
  T.translatePairing_eq fun y ↦ (anisoScale_zero_sub s x _ φ y).symm

theorem continuous_translatePairing_dyadScale {d : ℕ} {s : Fin d → ℕ}
    (T : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)) (m : ℕ)
    (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    Continuous (fun x : Fin d → ℝ ↦
      T (anisoScale s x (zpow_pos zero_lt_two (-(m : ℤ))) φ)) := by
  have heq : (fun x : Fin d → ℝ ↦
      T (anisoScale s x (zpow_pos zero_lt_two (-(m : ℤ))) φ)) =
      T.translatePairing (dScale s m φ) :=
    funext fun x ↦ (translatePairing_dyadScale T m φ x).symm
  rw [heq]
  have hset : {x : Fin d → ℝ |
      Set.MapsTo (· + x) (tsupport (dScale s m φ : (Fin d → ℝ) → ℝ))
        ((⊤ : Opens (Fin d → ℝ)) : Set (Fin d → ℝ))} = Set.univ := by
    ext x; simp [Set.MapsTo]
  have hcont := (T.contDiffOn_translatePairing (dScale s m φ)).continuousOn
  rw [hset, continuousOn_univ] at hcont
  exact hcont

theorem apply_convTF_dyadScale {d : ℕ} {s : Fin d → ℕ}
    (T : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)) (m : ℕ)
    (φ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    T (convTF (dScale s m φ) ψ) =
      ∫ y, (ψ : (Fin d → ℝ) → ℝ) y *
        T (anisoScale s y (zpow_pos zero_lt_two (-(m : ℤ))) φ) := by
  have hconv : (convTF (dScale s m φ) ψ : (Fin d → ℝ) → ℝ) =
      (ψ : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] (dScale s m φ : (Fin d → ℝ) → ℝ) := by
    ext w
    rw [convTF_comm (dScale s m φ) ψ, convTF_apply, convolution_def]
    simp [lsmul_apply]
  have h := T.apply_eq_integral_smul_translatePairing (dScale s m φ)
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)
    ψ.hasCompactSupport (fun _ _ _ _ ↦ trivial) hconv
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [smul_eq_mul, translatePairing_dyadScale]

theorem apply_refinable_eq_stepOp {d : ℕ} {s : Fin d → ℕ}
    {ϱ φ₀ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (href : φ₀ = convTF (dScale s 1 ϱ) (dScale s 1 φ₀))
    (T : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)) (n : ℕ) (x : Fin d → ℝ) :
    T (anisoScale s x (zpow_pos zero_lt_two (-(n : ℤ))) φ₀) =
      ∫ y, (dScale s (n + 1) ϱ : (Fin d → ℝ) → ℝ) (y - x) *
        T (anisoScale s y (zpow_pos zero_lt_two (-((n + 1 : ℕ) : ℤ))) φ₀) := by
  let f : (Fin d → ℝ) → ℝ := fun y ↦ (dScale s (n + 1) ϱ : (Fin d → ℝ) → ℝ) (y - x)
  have hf_cs : HasCompactSupport f :=
    (dScale s (n + 1) ϱ).hasCompactSupport.comp_homeomorph (Homeomorph.subRight x)
  have hf_int : Integrable f volume :=
    ((dScale s (n + 1) ϱ).continuous.comp
      (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport hf_cs
  have hconv : (anisoScale s x (zpow_pos zero_lt_two (-(n : ℤ))) φ₀ : (Fin d → ℝ) → ℝ) =
      f ⋆[lsmul ℝ ℝ, volume] (dScale s (n + 1) φ₀ : (Fin d → ℝ) → ℝ) := by
    ext w
    rw [← anisoScale_zero_sub s x _ φ₀ w]
    change (dScale s n φ₀ : (Fin d → ℝ) → ℝ) (w - x) = _
    have hstep := congrArg (fun g : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) ↦ (g : (Fin d → ℝ) → ℝ))
      (stepOpTF_dyadScale_refinable s href (Nat.le_succ n))
    rw [coe_stepOpTF, stepOp_one_step] at hstep
    rw [← congrFun hstep (w - x), convolution_def, convolution_def]
    simp only [lsmul_apply, smul_eq_mul, f]
    have hshift := integral_add_right_eq_self (μ := volume)
      (fun y : Fin d → ℝ ↦ (dScale s (n + 1) ϱ : (Fin d → ℝ) → ℝ) (y - x) *
        (dScale s (n + 1) φ₀ : (Fin d → ℝ) → ℝ) (w - y)) x
    rw [← hshift]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    have h1 : t + x - x = t := by abel
    have h2 : w - x - t = w - (t + x) := by abel
    rw [h1, h2]
  have h := T.apply_eq_integral_smul_translatePairing (dScale s (n + 1) φ₀)
    hf_int hf_cs (fun _ _ _ _ ↦ trivial) hconv
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [smul_eq_mul, translatePairing_dyadScale]

theorem stepOp_translatePairing_refinable {d : ℕ} {s : Fin d → ℕ}
    {ϱ φ₀ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hϱe : ∀ z, ϱ (-z) = ϱ z)
    (href : φ₀ = convTF (dScale s 1 ϱ) (dScale s 1 φ₀))
    (T : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)) {n m : ℕ} (hnm : n ≤ m) :
    stepOp s ϱ n m (fun y ↦ T (anisoScale s y (zpow_pos zero_lt_two (-(m : ℤ))) φ₀)) =
      fun x ↦ T (anisoScale s x (zpow_pos zero_lt_two (-(n : ℤ))) φ₀) := by
  have hone : ∀ k : ℕ,
      stepOp s ϱ k (k + 1)
        (fun y ↦ T (anisoScale s y (zpow_pos zero_lt_two (-((k + 1 : ℕ) : ℤ))) φ₀)) =
        fun x ↦ T (anisoScale s x (zpow_pos zero_lt_two (-(k : ℤ))) φ₀) := fun k ↦ by
    ext x
    rw [stepOp_one_step, convolution_def]
    simp only [lsmul_apply, smul_eq_mul]
    rw [apply_refinable_eq_stepOp href T k x]
    have hsub := integral_sub_left_eq_self
      (fun y : Fin d → ℝ ↦ (dScale s (k + 1) ϱ : (Fin d → ℝ) → ℝ) (y - x) *
        T (anisoScale s y (zpow_pos zero_lt_two (-((k + 1 : ℕ) : ℤ))) φ₀)) volume x
    rw [← hsub]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    have h1 : x - t - x = -t := by abel
    rw [h1, dyadScale_even hϱe]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : n ≤ n + k := Nat.le_add_right n k
    have hle1 : n + k ≤ n + (k + 1) := by omega
    rw [← stepOp_comp s ϱ hle hle1 (continuous_translatePairing_dyadScale T (n + (k + 1)) φ₀)]
    have hstep := hone (n + k)
    rw [show n + k + 1 = n + (k + 1) from rfl] at hstep
    rw [hstep, ih]

theorem diff_extrap_pairing {d M : ℕ} {s : Fin d → ℕ}
    {ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)} (hϱe : ∀ z, ϱ (-z) = ϱ z)
    (c : Fin (M + 1) → ℝ) (h : ℕ → (Fin d → ℝ) → ℝ) (hcont : ∀ m, Continuous (h m))
    (href : ∀ n m, n ≤ m → stepOp s ϱ n m (h m) = h n)
    (ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) (n : ℕ) :
    (∑ j : Fin (M + 1), c j * ∫ x, h (n + 1 + j.1) x * ψ x) -
      (∑ j : Fin (M + 1), c j * ∫ x, h (n + j.1) x * ψ x) =
      ∫ x, h (n + M + 1) x * diffOpTF s ϱ c n ψ x := by
  have hint_step : ∀ a : ℕ,
      Integrable (fun x ↦ h (n + M + 1) x *
        (stepOpTF s ϱ a (n + M + 1) ψ : (Fin d → ℝ) → ℝ) x) volume := fun a ↦
    ((hcont (n + M + 1)).mul
      (stepOpTF s ϱ a (n + M + 1) ψ).continuous).integrable_of_hasCompactSupport
      (stepOpTF s ϱ a (n + M + 1) ψ).hasCompactSupport.mul_left
  have hterm : ∀ j : Fin (M + 1),
      c j * (∫ x, h (n + 1 + j.1) x * ψ x) - c j * (∫ x, h (n + j.1) x * ψ x) =
        ∫ x, c j * (h (n + M + 1) x *
          ((stepOpTF s ϱ (n + 1 + j.1) (n + M + 1) ψ : (Fin d → ℝ) → ℝ) x -
            (stepOpTF s ϱ (n + j.1) (n + M + 1) ψ : (Fin d → ℝ) → ℝ) x)) := fun j ↦ by
    have h1 : ∫ x, h (n + 1 + j.1) x * ψ x =
        ∫ x, h (n + M + 1) x * stepOpTF s ϱ (n + 1 + j.1) (n + M + 1) ψ x := by
      rw [← href (n + 1 + j.1) (n + M + 1) (by omega),
        integral_stepOp_mul hϱe _ _ (hcont (n + M + 1)) ψ]
    have h2 : ∫ x, h (n + j.1) x * ψ x =
        ∫ x, h (n + M + 1) x * stepOpTF s ϱ (n + j.1) (n + M + 1) ψ x := by
      rw [← href (n + j.1) (n + M + 1) (by omega),
        integral_stepOp_mul hϱe _ _ (hcont (n + M + 1)) ψ]
    rw [h1, h2, ← mul_sub, ← integral_sub (hint_step _) (hint_step _), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    ring
  rw [← Finset.sum_sub_distrib]
  simp_rw [hterm]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [diffOpTF_apply, diffOp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coe_stepOpTF, coe_stepOpTF]; ring
  · intro j _
    exact (((hint_step (n + 1 + j.1)).sub (hint_step (n + j.1))).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply]; ring)).const_mul (c j)

theorem exists_dyadic_le {lam : ℝ} (hlam : 0 < lam) :
    ∃ n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) ≤ lam := by
  have hlim : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hlam)).exists
  exact ⟨n, by simpa [zpow_neg, zpow_natCast, inv_pow] using hn.le⟩

theorem dyadic_rpow_eq_geom (c : ℝ) (n : ℕ) :
    ((2 : ℝ) ^ (-(n : ℤ))) ^ c = (((2 : ℝ) ^ c)⁻¹) ^ n := by
  rw [zpow_neg, zpow_natCast, Real.inv_rpow (pow_nonneg (by norm_num) _),
    ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow]

theorem inv_two_rpow_lt_one {c : ℝ} (hc : 0 < c) : ((2 : ℝ) ^ c)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hc)

theorem summable_dyadic_rpow {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ ↦ ((2 : ℝ) ^ (-(k : ℤ))) ^ c) := by
  simp_rw [dyadic_rpow_eq_geom]
  exact summable_geometric_of_lt_one (inv_nonneg.mpr (Real.rpow_nonneg (by norm_num) _))
    (inv_two_rpow_lt_one hc)

theorem tsum_dyadic_rpow_eq {c : ℝ} (hc : 0 < c) :
    ∑' k : ℕ, ((2 : ℝ) ^ (-(k : ℤ))) ^ c = (1 - ((2 : ℝ) ^ c)⁻¹)⁻¹ := by
  simp_rw [dyadic_rpow_eq_geom]
  exact tsum_geometric_of_lt_one (inv_nonneg.mpr (Real.rpow_nonneg (by norm_num) _))
    (inv_two_rpow_lt_one hc)

theorem telescoping_abs_le {a : ℕ → ℝ} {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ k : ℕ, |a (k + 1) - a k| ≤ C * q ^ k) (N : ℕ) :
    |a N - a 0| ≤ C * (1 - q)⁻¹ := by
  have htel : a N - a 0 = ∑ k ∈ Finset.range N, (a (k + 1) - a k) := by
    induction N with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
  rw [htel]
  calc |∑ k ∈ Finset.range N, (a (k + 1) - a k)|
      ≤ ∑ k ∈ Finset.range N, |a (k + 1) - a k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, C * q ^ k := Finset.sum_le_sum fun k _ ↦ hstep k
    _ = C * ∑ k ∈ Finset.range N, q ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left
        (((summable_geometric_of_lt_one hq0 hq1).sum_le_tsum (Finset.range N)
          fun k _ ↦ pow_nonneg hq0 k).trans_eq (tsum_geometric_of_lt_one hq0 hq1)) hC

end DistributionPairingHelpers

end ProbabilityTheory
