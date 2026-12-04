/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionalSpaces.WeightedBesov.Multiplication

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Bilinear Paraproduct Estimates in Exponential-Weighted Besov Spaces

Bilinearity and global smooth-function consistency of Rychkov's canonical dyadic product
`Distribution.weightedBesovMul`, together with the exponential-weighted Besov bilinear product
estimate $\mathcal{B}^{-\alpha, \mu_1}_{p_1, \infty} \times
\mathcal{B}^{\beta, \mu_2}_{p_2, \infty} \to \mathcal{B}^{-\alpha, \mu}_{p, \infty}$ ($0 < \alpha
< \beta \le 1$) and its $L^2$-based Besov-embedding corollary on `EuclideanSpace ℝ (Fin d)`
(Rychkov 2001; Bahouri–Chemin–Danchin 2011, Chapter 2).

## Main declarations

* `Distribution.HasDyadicMulLimit.weightedBesovMul_eq`, `Distribution.HasDyadicMulLimit.comm`,
  `Distribution.HasDyadicMulLimit.smul_left`, `Distribution.HasDyadicMulLimit.smul_right`,
  `Distribution.HasDyadicMulLimit.neg_left`, `Distribution.HasDyadicMulLimit.neg_right`,
  `Distribution.HasDyadicMulLimit.add_left`, `Distribution.HasDyadicMulLimit.add_right`,
  `Distribution.HasDyadicMulLimit.sub_left`, `Distribution.HasDyadicMulLimit.sub_right`,
  `Distribution.weightedBesovMul_smul_left`, `Distribution.weightedBesovMul_smul_right`,
  `Distribution.weightedBesovMul_neg_left`, `Distribution.weightedBesovMul_neg_right`,
  `Distribution.weightedBesovMul_add_left`, `Distribution.weightedBesovMul_add_right`,
  `Distribution.weightedBesovMul_sub_left`, `Distribution.weightedBesovMul_sub_right`:
  uniqueness, symmetry, and full bilinearity of `weightedBesovMul`.
* `Distribution.hasDyadicMulLimit_ofFun_contDiff`, `Distribution.weightedBesovMul_ofFun_contDiff`:
  consistency of `weightedBesovMul` with pointwise multiplication on arbitrary globally smooth
  functions `U, V : EuclideanSpace ℝ (Fin d) → ℝ`.
* `Distribution.exists_hasDyadicMulLimit_and_weightedBesovENorm_mul_le`:
  uniform exponential-weighted Besov bilinear product estimate and weak-* convergence.
* `Distribution.exists_hasDyadicMulLimit_and_weightedBesovENorm_mul_two_le`:
  weighted $L^2$ bilinear embedding product estimate.
-/

public section
noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction Convolution Distributions ENNReal NNReal Pointwise Topology

namespace Distribution

local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝓓R[" d "]" => 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)
local notation "𝓓'R[" d "]" => 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)

section BilinearityAndSmooth

variable {d : ℕ}

private lemma stdReproducing_spec (d : ℕ) :
    TestFunction.HasVanishingMoments 2 (stdReproducingPsi d) ∧
    ∫ x, TestFunction.conv (TestFunction.stdRychkovKernel d) (stdReproducingPsi0 d) x = 1 ∧
    (∀ N, ∑ j ∈ Finset.range (N + 1),
      TestFunction.conv (TestFunction.rychkovBlock (TestFunction.stdRychkovKernel d) j)
        (stdReproducingBlock d j) =
      TestFunction.dyadicRescale N
        (TestFunction.conv (TestFunction.stdRychkovKernel d) (stdReproducingPsi0 d))) := by
  have h := Classical.choose_spec (Classical.choose_spec
    (TestFunction.exists_localReproducingFormula 2
      (TestFunction.isRychkovKernel_iff.mp (TestFunction.isRychkovKernel_stdRychkovKernel d)).1))
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private lemma ofFun_apply_cont (F : E[d] → ℝ) (hF : Continuous F) (χ : 𝓓R[d]) :
    ofFun (⊤ : Opens (E[d])) F volume ⊤ χ = ∫ x, F x * χ x := by
  rw [ofFun_apply (hF.locallyIntegrable.locallyIntegrableOn _)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)

private lemma continuous_sum_dyadicBlock (N : ℕ) (f : 𝓓'R[d]) :
    Continuous (fun x ↦ ∑ m ∈ Finset.range (N + 1), weightedBesovDyadicBlock m f x) :=
  continuous_finsetSum _ fun m _ ↦ continuous_weightedBesovDyadicBlock m f

private lemma weightedBesovPartialMul_apply (N : ℕ) (f g : 𝓓'R[d]) (χ : 𝓓R[d]) :
    weightedBesovPartialMul N f g χ =
      ∫ x, ((∑ ℓ ∈ Finset.range (N + 1), weightedBesovDyadicBlock ℓ f x) *
        (∑ k ∈ Finset.range (N + 1), weightedBesovDyadicBlock k g x)) * χ x :=
  ofFun_apply_cont _ ((continuous_sum_dyadicBlock N f).mul (continuous_sum_dyadicBlock N g)) χ

private lemma sum_weightedBesovDyadicBlock (N : ℕ) (f : 𝓓'R[d]) :
    (fun x ↦ ∑ m ∈ Finset.range (N + 1), weightedBesovDyadicBlock m f x) =
      testConv (TestFunction.dyadicRescale N
        (TestFunction.conv (TestFunction.stdRychkovKernel d) (stdReproducingPsi0 d))) f := by
  ext x; simp_rw [weightedBesovDyadicBlock_def]; rw [← Finset.sum_apply, ← sum_testConv]
  simp_rw [TestFunction.conv_comm (stdReproducingBlock d _)
    (TestFunction.rychkovBlock (TestFunction.stdRychkovKernel d) _), (stdReproducing_spec d).2.2 N]

/-- If `weightedBesovPartialMul N f g` converges weak-* in `𝓓'(⊤, ℝ)` to `u`, then
`weightedBesovMul f g = u`. -/
theorem HasDyadicMulLimit.weightedBesovMul_eq {f g u : 𝓓'R[d]} (hu : HasDyadicMulLimit f g u) :
    weightedBesovMul f g = u := by
  classical
  have hex : ∃ v : 𝓓'R[d], HasDyadicMulLimit f g v := ⟨u, hu⟩
  rw [show weightedBesovMul f g = Classical.choose hex from dite_eq_left_of_eq_true (eq_true hex)]
  ext χ; exact tendsto_nhds_unique (Classical.choose_spec hex χ) (hu χ)

/-- Commutativity of `HasDyadicMulLimit`. -/
theorem HasDyadicMulLimit.comm {f g u : 𝓓'R[d]} (hu : HasDyadicMulLimit f g u) :
    HasDyadicMulLimit g f u := fun χ ↦ by simpa only [weightedBesovPartialMul_comm] using hu χ

/-- Left scalar homogeneity of `HasDyadicMulLimit`. -/
theorem HasDyadicMulLimit.smul_left (c : ℝ) {f g u : 𝓓'R[d]} (hu : HasDyadicMulLimit f g u) :
    HasDyadicMulLimit (c • f) g (c • u) := fun χ ↦ by
  have hsmul (ℓ : ℕ) (x : E[d]) :
      weightedBesovDyadicBlock ℓ (c • f) x = c * weightedBesovDyadicBlock ℓ f x := by
    simp only [weightedBesovDyadicBlock_smul, Pi.smul_apply, smul_eq_mul]
  rw [show (fun N ↦ weightedBesovPartialMul N (c • f) g χ) =
      fun N ↦ c • weightedBesovPartialMul N f g χ by
    ext N
    simp only [weightedBesovPartialMul_apply, hsmul, ← Finset.mul_sum, mul_assoc, smul_eq_mul]
    exact integral_const_mul c _]
  exact (hu χ).const_smul c

/-- Right scalar homogeneity of `HasDyadicMulLimit`. -/
theorem HasDyadicMulLimit.smul_right (c : ℝ) {f g u : 𝓓'R[d]} (hu : HasDyadicMulLimit f g u) :
    HasDyadicMulLimit f (c • g) (c • u) := (hu.comm.smul_left c).comm

/-- Left negation of `HasDyadicMulLimit`. -/
theorem HasDyadicMulLimit.neg_left {f g u : 𝓓'R[d]} (hu : HasDyadicMulLimit f g u) :
    HasDyadicMulLimit (-f) g (-u) := by
  simpa only [neg_one_smul] using hu.smul_left (-1)

/-- Right negation of `HasDyadicMulLimit`. -/
theorem HasDyadicMulLimit.neg_right {f g u : 𝓓'R[d]} (hu : HasDyadicMulLimit f g u) :
    HasDyadicMulLimit f (-g) (-u) := hu.comm.neg_left.comm

/-- Left additivity of `HasDyadicMulLimit`. -/
theorem HasDyadicMulLimit.add_left {f₁ f₂ g u₁ u₂ : 𝓓'R[d]}
    (h₁ : HasDyadicMulLimit f₁ g u₁) (h₂ : HasDyadicMulLimit f₂ g u₂) :
    HasDyadicMulLimit (f₁ + f₂) g (u₁ + u₂) := fun χ ↦ by
  have hint (N : ℕ) (h : 𝓓'R[d]) : Integrable (fun x ↦
      ((∑ ℓ ∈ Finset.range (N + 1), weightedBesovDyadicBlock ℓ h x) *
        (∑ k ∈ Finset.range (N + 1), weightedBesovDyadicBlock k g x)) * χ x) volume :=
    (((continuous_sum_dyadicBlock N h).mul (continuous_sum_dyadicBlock N g)).mul
      χ.continuous).integrable_of_hasCompactSupport χ.hasCompactSupport.mul_left
  rw [show (fun N ↦ weightedBesovPartialMul N (f₁ + f₂) g χ) =
      fun N ↦ weightedBesovPartialMul N f₁ g χ + weightedBesovPartialMul N f₂ g χ by
    ext N; simp only [weightedBesovPartialMul_apply, weightedBesovDyadicBlock_add, Pi.add_apply,
      Finset.sum_add_distrib, ← integral_add (hint N f₁) (hint N f₂)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)]
  exact (h₁ χ).add (h₂ χ)

/-- Right additivity of `HasDyadicMulLimit`. -/
theorem HasDyadicMulLimit.add_right {f g₁ g₂ u₁ u₂ : 𝓓'R[d]}
    (h₁ : HasDyadicMulLimit f g₁ u₁) (h₂ : HasDyadicMulLimit f g₂ u₂) :
    HasDyadicMulLimit f (g₁ + g₂) (u₁ + u₂) := (h₁.comm.add_left h₂.comm).comm

/-- Left subtractivity of `HasDyadicMulLimit`. -/
theorem HasDyadicMulLimit.sub_left {f₁ f₂ g u₁ u₂ : 𝓓'R[d]}
    (h₁ : HasDyadicMulLimit f₁ g u₁) (h₂ : HasDyadicMulLimit f₂ g u₂) :
    HasDyadicMulLimit (f₁ - f₂) g (u₁ - u₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h₁.add_left h₂.neg_left

/-- Right subtractivity of `HasDyadicMulLimit`. -/
theorem HasDyadicMulLimit.sub_right {f g₁ g₂ u₁ u₂ : 𝓓'R[d]}
    (h₁ : HasDyadicMulLimit f g₁ u₁) (h₂ : HasDyadicMulLimit f g₂ u₂) :
    HasDyadicMulLimit f (g₁ - g₂) (u₁ - u₂) := (h₁.comm.sub_left h₂.comm).comm

/-- Left additivity of `weightedBesovMul` when both dyadic limits exist. -/
theorem weightedBesovMul_add_left {f₁ f₂ g : 𝓓'R[d]}
    (h₁ : ∃ u, HasDyadicMulLimit f₁ g u) (h₂ : ∃ v, HasDyadicMulLimit f₂ g v) :
    weightedBesovMul (f₁ + f₂) g = weightedBesovMul f₁ g + weightedBesovMul f₂ g := by
  rcases h₁ with ⟨u, hu⟩; rcases h₂ with ⟨v, hv⟩
  rw [hu.weightedBesovMul_eq, hv.weightedBesovMul_eq, (hu.add_left hv).weightedBesovMul_eq]

/-- Right additivity of `weightedBesovMul` when both dyadic limits exist. -/
theorem weightedBesovMul_add_right {f g₁ g₂ : 𝓓'R[d]}
    (h₁ : ∃ u, HasDyadicMulLimit f g₁ u) (h₂ : ∃ v, HasDyadicMulLimit f g₂ v) :
    weightedBesovMul f (g₁ + g₂) = weightedBesovMul f g₁ + weightedBesovMul f g₂ := by
  rcases h₁ with ⟨u, hu⟩; rcases h₂ with ⟨v, hv⟩
  rw [hu.weightedBesovMul_eq, hv.weightedBesovMul_eq, (hu.add_right hv).weightedBesovMul_eq]

/-- Left subtractivity of `weightedBesovMul` when both dyadic limits exist. -/
theorem weightedBesovMul_sub_left {f₁ f₂ g : 𝓓'R[d]}
    (h₁ : ∃ u, HasDyadicMulLimit f₁ g u) (h₂ : ∃ v, HasDyadicMulLimit f₂ g v) :
    weightedBesovMul (f₁ - f₂) g = weightedBesovMul f₁ g - weightedBesovMul f₂ g := by
  rcases h₁ with ⟨u, hu⟩; rcases h₂ with ⟨v, hv⟩
  rw [hu.weightedBesovMul_eq, hv.weightedBesovMul_eq, (hu.sub_left hv).weightedBesovMul_eq]

/-- Right subtractivity of `weightedBesovMul` when both dyadic limits exist. -/
theorem weightedBesovMul_sub_right {f g₁ g₂ : 𝓓'R[d]}
    (h₁ : ∃ u, HasDyadicMulLimit f g₁ u) (h₂ : ∃ v, HasDyadicMulLimit f g₂ v) :
    weightedBesovMul f (g₁ - g₂) = weightedBesovMul f g₁ - weightedBesovMul f g₂ := by
  rcases h₁ with ⟨u, hu⟩; rcases h₂ with ⟨v, hv⟩
  rw [hu.weightedBesovMul_eq, hv.weightedBesovMul_eq, (hu.sub_right hv).weightedBesovMul_eq]

private lemma hasDyadicMulLimit_ofFun_test (χ₁ χ₂ : 𝓓R[d]) :
    HasDyadicMulLimit (ofFun (⊤ : Opens (E[d])) χ₁ volume ⊤)
      (ofFun (⊤ : Opens (E[d])) χ₂ volume ⊤)
      (ofFun (⊤ : Opens (E[d])) (fun x ↦ χ₁ x * χ₂ x) volume ⊤) := fun χ ↦ by
  set Φ₀ := TestFunction.conv (TestFunction.stdRychkovKernel d) (stdReproducingPsi0 d)
  let toBcf : 𝓓R[d] →L[ℝ] (E[d] →ᵇ ℝ) := TestFunction.mkCLM ℝ (fun ψ ↦ (ψ : E[d] →ᵇ ℝ))
    (fun _ _ ↦ by ext x; rfl) (fun _ _ ↦ by ext x; rfl) fun K _ ↦
      (ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ
        (n := (⊤ : ℕ∞)) (K := K) (E := E[d]) (F := ℝ)).continuous
  have hlim (η : 𝓓R[d]) := (toBcf.continuous.tendsto η).comp
    (TestFunction.tendsto_conv_dyadicRescale (stdReproducing_spec d).2.1 η)
  set P : ℕ → (E[d] →ᵇ ℝ) := fun N ↦ toBcf (TestFunction.conv (TestFunction.dyadicRescale N Φ₀) χ₁)
    * toBcf (TestFunction.conv (TestFunction.dyadicRescale N Φ₀) χ₂)
  set P₀ : E[d] →ᵇ ℝ := toBcf χ₁ * toBcf χ₂
  have hconv_eq (N : ℕ) (η : 𝓓R[d]) (x : E[d]) :
      ∑ m ∈ Finset.range (N + 1), weightedBesovDyadicBlock m (ofFun ⊤ η volume ⊤) x =
      TestFunction.conv (TestFunction.dyadicRescale N Φ₀) η x := by
    have hfun := sum_weightedBesovDyadicBlock N (ofFun (⊤ : Opens (E[d])) η volume ⊤)
    rw [testConv_ofFun _ η.continuous.locallyIntegrable, ← TestFunction.conv_def] at hfun
    exact congrFun hfun x
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) <| by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp ((hlim χ₁).mul (hlim χ₂))).mul_const
      (∫ x, |χ x|)
  rw [weightedBesovPartialMul_apply,
    ofFun_apply_cont (fun x ↦ χ₁ x * χ₂ x) (χ₁.continuous.mul χ₂.continuous)]
  simp_rw [hconv_eq N χ₁, hconv_eq N χ₂]
  have hint (Q : E[d] →ᵇ ℝ) : Integrable (fun x ↦ Q x * χ x) volume :=
    (Q.continuous.mul χ.continuous).integrable_of_hasCompactSupport χ.hasCompactSupport.mul_left
  rw [show (∫ x, (TestFunction.conv (TestFunction.dyadicRescale N Φ₀) χ₁ x *
        TestFunction.conv (TestFunction.dyadicRescale N Φ₀) χ₂ x) * χ x) -
      ∫ x, (χ₁ x * χ₂ x) * χ x = ∫ x, (P N x - P₀ x) * χ x from
    (integral_sub (hint (P N)) (hint P₀)).symm.trans
      (integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring))]
  refine (norm_integral_le_of_norm_le
    ((χ.continuous.abs.integrable_of_hasCompactSupport χ.hasCompactSupport.norm).const_mul _)
    (ae_of_all _ fun x ↦ ?_)).trans_eq (integral_const_mul _ _)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right ((P N - P₀).norm_coe_le_norm x) (abs_nonneg _)

/-- **Dyadic product convergence for arbitrary globally smooth functions.**
For any smooth functions `U, V : EuclideanSpace ℝ (Fin d) → ℝ` (not assumed compactly supported),
the square partial products `weightedBesovPartialMul N (ofFun U) (ofFun V)` converge weak-* in
`𝓓'(⊤, ℝ)` to `ofFun (fun x ↦ U x * V x)`. -/
theorem hasDyadicMulLimit_ofFun_contDiff {U V : E[d] → ℝ}
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hV : ContDiff ℝ (⊤ : ℕ∞) V) :
    HasDyadicMulLimit (ofFun (⊤ : Opens (E[d])) U volume ⊤)
      (ofFun (⊤ : Opens (E[d])) V volume ⊤)
      (ofFun (⊤ : Opens (E[d])) (fun x ↦ U x * V x) volume ⊤) := fun χ ↦ by
  set Φ₀ := TestFunction.conv (TestFunction.stdRychkovKernel d) (stdReproducingPsi0 d)
  obtain ⟨R₀, hR₀⟩ := Φ₀.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R₁, hR₁⟩ := χ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  set R := max R₀ 0; set Rχ := max R₁ 0
  have hΦ₀R := hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 0))
  have hχR := hR₁.trans (closedBall_subset_closedBall (le_max_left R₁ 0))
  set K := closedBall (0 : E[d]) (Rχ + R + 1)
  obtain ⟨θ, hθ₁, -⟩ := TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞))
    (Ω := (⊤ : Opens (E[d]))) (isCompact_closedBall 0 (Rχ + R + 1)) (subset_univ _)
  have hθK : ∀ y ∈ K, θ y = 1 := fun y hy ↦ hθ₁.self_of_nhdsSet y hy
  obtain ⟨χU, hχU⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn (Ω := ⊤) hU.contDiffOn θ
  obtain ⟨χV, hχV⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn (Ω := ⊤) hV.contDiffOn θ
  have hloc (G : E[d] → ℝ) (hG : Continuous G) (η : 𝓓R[d])
      (hη : (η : E[d] → ℝ) = fun y ↦ G y • θ y) (N : ℕ) {x : E[d]} (hx : x ∈ closedBall 0 Rχ) :
      ∑ m ∈ Finset.range (N + 1), weightedBesovDyadicBlock m (ofFun ⊤ G volume ⊤) x =
      ∑ m ∈ Finset.range (N + 1), weightedBesovDyadicBlock m (ofFun ⊤ η volume ⊤) x := by
    have hsum (H : E[d] → ℝ) (hH : Continuous H) :
        ∑ m ∈ Finset.range (N + 1), weightedBesovDyadicBlock m (ofFun ⊤ H volume ⊤) x =
        ((TestFunction.dyadicRescale N Φ₀ : E[d] → ℝ) ⋆[mul ℝ ℝ, volume] H) x := by
      have h := congrFun (sum_weightedBesovDyadicBlock N (ofFun ⊤ H volume ⊤)) x
      change _ = testConv (TestFunction.dyadicRescale N Φ₀) _ x at h
      rwa [testConv_ofFun _ hH.locallyIntegrable] at h
    rw [hsum G hG, hsum η η.continuous, convolution_def, convolution_def]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ∈ tsupport (TestFunction.dyadicRescale N Φ₀ : E[d] → ℝ)
    · have htR := mem_closedBall_zero_iff.mp
        (TestFunction.tsupport_dyadicRescale_subset_closedBall N hΦ₀R ht)
      have hxtK : x - t ∈ K := mem_closedBall_zero_iff.mpr <|
        (norm_sub_le x t).trans (by linarith [mem_closedBall_zero_iff.mp hx])
      have hη_eq : η (x - t) = G (x - t) := by
        simpa [smul_eq_mul, hθK (x - t) hxtK] using congrFun hη (x - t)
      simp [hη_eq]
    · dsimp only; rw [image_eq_zero_of_notMem_tsupport ht]; simp
  have hSN (N : ℕ) : weightedBesovPartialMul N (ofFun ⊤ U volume ⊤) (ofFun ⊤ V volume ⊤) χ =
      weightedBesovPartialMul N (ofFun ⊤ χU volume ⊤) (ofFun ⊤ χV volume ⊤) χ := by
    rw [weightedBesovPartialMul_apply, weightedBesovPartialMul_apply]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ tsupport (χ : E[d] → ℝ)
    · dsimp only
      rw [hloc U hU.continuous χU hχU N (hχR hx), hloc V hV.continuous χV hχV N (hχR hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hrhs : ofFun (⊤ : Opens (E[d])) (fun x ↦ U x * V x) volume ⊤ χ =
      ofFun (⊤ : Opens (E[d])) (fun x ↦ χU x * χV x) volume ⊤ χ := by
    rw [ofFun_apply_cont (fun x ↦ U x * V x) (hU.continuous.mul hV.continuous),
      ofFun_apply_cont (fun x ↦ χU x * χV x) (χU.continuous.mul χV.continuous)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ tsupport (χ : E[d] → ℝ)
    · have hxK : x ∈ K := mem_closedBall_zero_iff.mpr <| by
        linarith [mem_closedBall_zero_iff.mp (hχR hx), le_max_right R₀ 0]
      have hUx : χU x = U x := by simpa [smul_eq_mul, hθK x hxK] using congrFun hχU x
      have hVx : χV x = V x := by simpa [smul_eq_mul, hθK x hxK] using congrFun hχV x
      dsimp only; rw [hUx, hVx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  simp_rw [hSN, hrhs]; exact hasDyadicMulLimit_ofFun_test χU χV χ

/-- **Consistency of `weightedBesovMul` on arbitrary globally smooth functions.**
For any smooth functions `U, V : EuclideanSpace ℝ (Fin d) → ℝ` (not assumed compactly supported),
`weightedBesovMul` of their canonical distributions equals `ofFun (fun x ↦ U x * V x)`. -/
theorem weightedBesovMul_ofFun_contDiff {U V : E[d] → ℝ}
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hV : ContDiff ℝ (⊤ : ℕ∞) V) :
    weightedBesovMul (ofFun (⊤ : Opens (E[d])) U volume ⊤)
      (ofFun (⊤ : Opens (E[d])) V volume ⊤) =
      ofFun (⊤ : Opens (E[d])) (fun x ↦ U x * V x) volume ⊤ :=
  (hasDyadicMulLimit_ofFun_contDiff hU hV).weightedBesovMul_eq

end BilinearityAndSmooth

section BilinearEstimate

private lemma stdReproducingBlock_eq_ite (d m : ℕ) :
    stdReproducingBlock d m =
      if m = 0 then stdReproducingPsi0 d else TestFunction.dyadicRescale m (stdReproducingPsi d) :=
  rfl

private lemma norm_iteratedFDeriv_dyadicRescale_le {d : ℕ} (φ : 𝓓R[d]) (i : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (m : ℕ) (z : E[d]),
      ‖iteratedFDeriv ℝ i (TestFunction.dyadicRescale m φ : E[d] → ℝ) z‖ ≤
        B * (2 : ℝ) ^ (d * m + i * m) := by
  obtain ⟨B₀, hB₀⟩ := (φ.hasCompactSupport.iteratedFDeriv i).norm.exists_bound_of_continuous
    (φ.contDiff.continuous_iteratedFDeriv (by simp)).norm
  set B := max B₀ 0
  refine ⟨B, le_max_right _ _, fun m z ↦ ?_⟩
  have hcd : ContDiff ℝ i (φ : E[d] → ℝ) := φ.contDiff.of_le (by simp)
  let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ ((2 : ℝ) ^ (d * m))
  rw [show (TestFunction.dyadicRescale m φ : E[d] → ℝ) = L ∘ fun x ↦ φ ((2 : ℝ) ^ m • x) by
    ext x; simp [L, TestFunction.dyadicRescale_apply]]
  refine (L.norm_iteratedFDeriv_comp_left (f := fun x : E[d] ↦ φ ((2 : ℝ) ^ m • x))
    (hcd.comp (contDiff_const_smul ((2 : ℝ) ^ m))).contDiffAt le_rfl).trans ?_
  rw [iteratedFDeriv_comp_const_smul ((2 : ℝ) ^ m) hcd, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have hL : ‖L‖ ≤ (2 : ℝ) ^ (d * m) := L.opNorm_le_bound (by positivity) fun y ↦ by
    simp [L, Real.norm_eq_abs]
  have hBz : ‖iteratedFDeriv ℝ i (φ : E[d] → ℝ) ((2 : ℝ) ^ m • z)‖ ≤ B := by
    simpa only [norm_norm] using (hB₀ _).trans (le_max_left _ _)
  exact (mul_le_mul hL (mul_le_mul_of_nonneg_left hBz (by positivity))
    (by positivity) (by positivity)).trans_eq (by rw [← pow_mul, mul_comm m i, pow_add]; ring)

private lemma integrable_kernel_prod {d : ℕ} (R : ℝ) (x : E[d]) {K₁ K₂ U : E[d] → ℝ}
    (hK₁ : Continuous K₁) (hK₂ : Continuous K₂) (hU : Continuous U)
    (h₁ : ∀ y ∉ closedBall x R, K₁ y = 0)
    (h₂ : ∀ y ∈ closedBall x R, ∀ u ∉ closedBall x (2 * R), K₂ (y - u) = 0) :
    Integrable (Function.uncurry fun y u ↦ K₁ y * (K₂ (y - u) * U u)) (volume.prod volume) := by
  refine (hK₁.comp continuous_fst |>.mul ((hK₂.comp (continuous_fst.sub continuous_snd)).mul
    (hU.comp continuous_snd))).integrable_of_hasCompactSupport (HasCompactSupport.intro
      ((isCompact_closedBall x R).prod (isCompact_closedBall x (2 * R))) fun p hp ↦ ?_)
  by_cases hy : p.1 ∈ closedBall x R
  · exact mul_eq_zero_of_right _ (mul_eq_zero_of_left (h₂ p.1 hy p.2 fun hu ↦ hp ⟨hy, hu⟩) _)
  · exact mul_eq_zero_of_left (h₁ p.1 hy) _

private lemma exists_resonant_and_block_bounds (d : ℕ) :
    let φ₀ := TestFunction.stdRychkovKernel d
    ∃ (θ₀ : 𝓓R[d]) (K A₁ C_res : ℝ), 0 < K ∧ 0 < A₁ ∧ 0 ≤ C_res ∧ (∀ x, 0 ≤ θ₀ x) ∧
      (∀ m, (∀ x, K ≤ ‖x‖ → TestFunction.rychkovBlock φ₀ m x = 0) ∧
        (∀ x, K ≤ ‖x‖ → stdReproducingBlock d m x = 0) ∧
        (∀ x, K ≤ ‖x‖ → TestFunction.dyadicRescale m θ₀ x = 0) ∧
        eLpNorm (TestFunction.rychkovBlock φ₀ m : E[d] → ℝ) 1 volume ≤ ENNReal.ofReal A₁ ∧
        eLpNorm (stdReproducingBlock d m : E[d] → ℝ) 1 volume ≤ ENNReal.ofReal A₁ ∧
        eLpNorm (TestFunction.dyadicRescale m θ₀ : E[d] → ℝ) 1 volume ≤ ENNReal.ofReal A₁) ∧
      (∀ {j k ℓ : ℕ}, max j k < ℓ → ∀ (f g : 𝓓'R[d]) (x : E[d]),
        ‖((TestFunction.rychkovBlock φ₀ j : E[d] → ℝ) ⋆[mul ℝ ℝ, volume]
            (fun y ↦ weightedBesovDyadicBlock ℓ f y * weightedBesovDyadicBlock k g y)) x‖ ≤
          C_res * (2 : ℝ) ^ (-3 * ((ℓ - max j k : ℕ) : ℝ)) *
            ((TestFunction.dyadicRescale j θ₀ : E[d] → ℝ) ⋆[mul ℝ ℝ, volume]
              (fun z ↦ |testConv (TestFunction.rychkovBlock φ₀ ℓ) f z| *
                ((TestFunction.dyadicRescale k θ₀ : E[d] → ℝ) ⋆[mul ℝ ℝ, volume]
                  (fun v ↦ |testConv (TestFunction.rychkovBlock φ₀ k) g v|)) z)) x) := by
  classical
  intro φ₀
  let S₄ : Finset 𝓓R[d] :=
    {φ₀, TestFunction.rychkovDiff φ₀, stdReproducingPsi0 d, stdReproducingPsi d}
  choose rad hrad using fun η : 𝓓R[d] ↦
    η.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : E[d])
  set R := max (S₄.sup' ⟨φ₀, by simp [S₄]⟩ rad) 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hrad_S₄ {η : 𝓓R[d]} (hη : η ∈ S₄) : tsupport (η : E[d] → ℝ) ⊆ closedBall 0 R :=
    (hrad η).trans (closedBall_subset_closedBall ((Finset.le_sup' rad hη).trans (le_max_left _ _)))
  obtain ⟨θ₀, hθ₀_one, hθ₀_Icc⟩ := TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞))
    (Ω := (⊤ : Opens (E[d]))) (isCompact_closedBall (0 : E[d]) (2 * R)) (subset_univ _)
  have hθ₀_nn (x : E[d]) : 0 ≤ θ₀ x := (hθ₀_Icc x).1
  set K := max R (max (rad θ₀) 0) + 1
  have hK : 0 < K := by linarith [le_max_left R (max (rad θ₀) 0)]
  let blk (η₀ η : 𝓓R[d]) (m : ℕ) : 𝓓R[d] := if m = 0 then η₀ else TestFunction.dyadicRescale m η
  have hsupp_S₄ {η₀ η : 𝓓R[d]} (h₀ : η₀ ∈ S₄) (h₁ : η ∈ S₄) (m : ℕ) :
      tsupport (blk η₀ η m : E[d] → ℝ) ⊆ closedBall 0 (((2 : ℝ) ^ m)⁻¹ * R) := by
    rcases eq_or_ne m 0 with rfl | hm
    · simpa [blk] using hrad_S₄ h₀
    · simp only [blk, hm, ↓reduceIte]; simpa only [zpow_neg, zpow_natCast] using
        TestFunction.tsupport_dyadicRescale_subset m (hrad_S₄ h₁)
  have hφ_supp (m : ℕ) : tsupport (TestFunction.rychkovBlock φ₀ m : E[d] → ℝ) ⊆
      closedBall 0 (((2 : ℝ) ^ m)⁻¹ * R) := by
    rw [TestFunction.rychkovBlock_def]; exact hsupp_S₄ (by simp [S₄]) (by simp [S₄]) m
  have hψ_supp (m : ℕ) : tsupport (stdReproducingBlock d m : E[d] → ℝ) ⊆
      closedBall 0 (((2 : ℝ) ^ m)⁻¹ * R) := by
    rw [stdReproducingBlock_eq_ite]; exact hsupp_S₄ (by simp [S₄]) (by simp [S₄]) m
  let S₅ : Finset 𝓓R[d] := insert θ₀ S₄
  set A₁ := max (S₅.sup' ⟨θ₀, by simp [S₅]⟩ fun η ↦ (eLpNorm (η : E[d] → ℝ) 1 volume).toReal) 1
  have hblk_S₅ {η₀ η : 𝓓R[d]} (h₀ : η₀ ∈ S₅) (h₁ : η ∈ S₅) (m : ℕ) :
      (∀ x, K ≤ ‖x‖ → blk η₀ η m x = 0) ∧
        eLpNorm (blk η₀ η m : E[d] → ℝ) 1 volume ≤ ENNReal.ofReal A₁ := by
    have hrad5 {ξ : 𝓓R[d]} (hξ : ξ ∈ S₅) : tsupport (ξ : E[d] → ℝ) ⊆ closedBall 0 (K - 1) := by
      rcases Finset.mem_insert.mp hξ with hξ0 | h4
      · rw [hξ0]; exact (hrad θ₀).trans (closedBall_subset_closedBall
          (by dsimp [K]; linarith [le_max_left (rad θ₀) 0, le_max_right R (max (rad θ₀) 0)]))
      · exact (hrad_S₄ h4).trans (closedBall_subset_closedBall
          (by dsimp [K]; linarith [le_max_left R (max (rad θ₀) 0)]))
    have hsub : tsupport (blk η₀ η m : E[d] → ℝ) ⊆ closedBall 0 (K - 1) := by
      rcases eq_or_ne m 0 with rfl | hm
      · simpa [blk] using hrad5 h₀
      · simp only [blk, hm, ↓reduceIte]
        exact TestFunction.tsupport_dyadicRescale_subset_closedBall m (hrad5 h₁)
    have hL1 {ξ : 𝓓R[d]} (hξ : ξ ∈ S₅) :
        eLpNorm (ξ : E[d] → ℝ) 1 volume ≤ ENNReal.ofReal A₁ := by
      rw [← ENNReal.ofReal_toReal
        (ξ.continuous.memLp_of_hasCompactSupport ξ.hasCompactSupport).eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal ((Finset.le_sup'
        (fun ζ : 𝓓R[d] ↦ (eLpNorm (ζ : E[d] → ℝ) 1 volume).toReal) hξ).trans (le_max_left _ _))
    refine ⟨fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ by
      linarith [mem_closedBall_zero_iff.mp (hsub hm)], ?_⟩
    rcases eq_or_ne m 0 with rfl | hm
    · simpa [blk] using hL1 h₀
    · simp only [blk, hm, ↓reduceIte, TestFunction.eLpNorm_one_dyadicRescale]; exact hL1 h₁
  choose B_fn _ hB_fn using fun p : 𝓓R[d] × ℕ ↦ norm_iteratedFDeriv_dyadicRescale_le p.1 p.2
  let P₄ := S₄ ×ˢ Finset.range 4
  set B₃ := max (P₄.sup' ⟨(φ₀, 0), by simp [P₄, S₄]⟩ B_fn) 1
  have hderiv_ite {η₀ η : 𝓓R[d]} (h₀ : η₀ ∈ S₄) (h₁ : η ∈ S₄) {i : ℕ} (hi : i ≤ 3)
      (m : ℕ) (z : E[d]) :
      ‖iteratedFDeriv ℝ i (blk η₀ η m : E[d] → ℝ) z‖ ≤ B₃ * (2 : ℝ) ^ (d * m + i * m) := by
    rcases eq_or_ne m 0 with rfl | hm
    · have h0 := hB_fn (η₀, i) 0 z
      simp only [blk, ↓reduceIte, mul_zero, add_zero, pow_zero, mul_one,
        TestFunction.dyadicRescale_zero] at h0 ⊢
      exact h0.trans ((Finset.le_sup' B_fn (Finset.mem_product.mpr
        ⟨h₀, Finset.mem_range.mpr (by omega)⟩)).trans (le_max_left _ _))
    · simp only [blk, hm, ↓reduceIte]
      exact (hB_fn (η, i) m z).trans (mul_le_mul_of_nonneg_right
        ((Finset.le_sup' B_fn (Finset.mem_product.mpr
          ⟨h₁, Finset.mem_range.mpr (by omega)⟩)).trans (le_max_left _ _)) (by positivity))
  set C_res := (6 : ℝ)⁻¹ * (8 * B₃ ^ 2) * R ^ 3 * (∫ u, |stdReproducingPsi d u|)
  have hCres_nn : 0 ≤ C_res := by
    have : 0 ≤ ∫ u, |stdReproducingPsi d u| := integral_nonneg fun _ ↦ abs_nonneg _
    have : 0 < B₃ := lt_of_lt_of_le zero_lt_one (le_max_right _ _); positivity
  have hθ_blk (m : ℕ) : TestFunction.dyadicRescale m θ₀ = blk θ₀ θ₀ m := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp [blk]
    · simp [blk, hm]
  refine ⟨θ₀, K, A₁, C_res, hK, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hCres_nn, hθ₀_nn,
    fun m ↦ by
      have hφm := hblk_S₅ (η₀ := φ₀) (η := TestFunction.rychkovDiff φ₀)
        (by simp [S₅, S₄]) (by simp [S₅, S₄]) m
      have hψm := hblk_S₅ (η₀ := stdReproducingPsi0 d) (η := stdReproducingPsi d)
        (by simp [S₅, S₄]) (by simp [S₅, S₄]) m
      have hθm := hblk_S₅ (η₀ := θ₀) (η := θ₀) (by simp [S₅]) (by simp [S₅]) m
      rw [TestFunction.rychkovBlock_def, stdReproducingBlock_eq_ite, hθ_blk m]
      exact ⟨hφm.1, hψm.1, hθm.1, hφm.2, hψm.2, hθm.2⟩,
    fun {j k ℓ} hℓ f g x ↦ ?_⟩
  set φ_j := TestFunction.rychkovBlock φ₀ j
  set ψ_ℓ := stdReproducingBlock d ℓ; set ψ_k := stdReproducingBlock d k
  set θ_j := TestFunction.dyadicRescale j θ₀; set θ_k := TestFunction.dyadicRescale k θ₀
  set F := testConv (TestFunction.rychkovBlock φ₀ ℓ) f
  set G := testConv (TestFunction.rychkovBlock φ₀ k) g
  set D := C_res * (2 : ℝ) ^ (-3 * ((ℓ - max j k : ℕ) : ℝ))
  have hθ_nn (m : ℕ) (w : E[d]) : 0 ≤ TestFunction.dyadicRescale m θ₀ w := by
    rw [TestFunction.dyadicRescale_apply]; exact mul_nonneg (by positivity) (hθ₀_nn _)
  have hker (z v : E[d]) :
      |∫ y, φ_j (x - y) * ψ_ℓ (y - z) * ψ_k (y - v)| ≤ D * θ_j (x - z) * θ_k (z - v) := by
    by_cases hballs : x - z ∈ closedBall (0 : E[d]) (((2 : ℝ) ^ j)⁻¹ * (2 * R)) ∧
        z - v ∈ closedBall (0 : E[d]) (((2 : ℝ) ^ k)⁻¹ * (2 * R))
    · have hθ_eq (m : ℕ) {w : E[d]} (hw : w ∈ closedBall (0 : E[d]) (((2 : ℝ) ^ m)⁻¹ * (2 * R))) :
          TestFunction.dyadicRescale m θ₀ w = (2 : ℝ) ^ (d * m) := by
        rw [TestFunction.dyadicRescale_apply,
          hθ₀_one.self_of_nhdsSet ((2 : ℝ) ^ m • w) _, mul_one]
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hw) (by positivity)).trans_eq
          (mul_inv_cancel_left₀ (by positivity : ((2 : ℝ) ^ m) ≠ 0) (2 * R))
      rw [show θ_j (x - z) = (2 : ℝ) ^ (d * j) from hθ_eq j hballs.1,
        show θ_k (z - v) = (2 : ℝ) ^ (d * k) from hθ_eq k hballs.2]
      have hψℓ_eq : ψ_ℓ = TestFunction.dyadicRescale ℓ (stdReproducingPsi d) := by
        dsimp only [ψ_ℓ]; rw [stdReproducingBlock_eq_ite]; simp [show ℓ ≠ 0 by omega]
      let f₁ : E[d] → ℝ := fun w ↦ φ_j ((x - z) + w)
      let f₂ : E[d] → ℝ := fun w ↦ ψ_k ((z - v) + (-w))
      let H : E[d] → ℝ := fun w ↦ f₁ w * f₂ w
      have hshift : (∫ y, φ_j (x - y) * ψ_ℓ (y - z) * ψ_k (y - v)) =
          ∫ u, stdReproducingPsi d u * H ((0 : E[d]) - ((2 : ℝ) ^ ℓ)⁻¹ • u) := by
        have htr : (∫ y, φ_j (x - y) * ψ_ℓ (y - z) * ψ_k (y - v)) =
            ∫ t, φ_j ((x - z) - t) * ψ_ℓ t * ψ_k ((z - v) + t) := by
          rw [← integral_add_right_eq_self (μ := volume)
            (fun t : E[d] ↦ φ_j ((x - z) - t) * ψ_ℓ t * ψ_k ((z - v) + t)) (-z)]
          exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; congr 3 <;> abel)
        rw [htr, show (fun t : E[d] ↦ φ_j ((x - z) - t) * ψ_ℓ t * ψ_k ((z - v) + t)) =
            fun t : E[d] ↦ (2 : ℝ) ^ (d * ℓ) * (stdReproducingPsi d ((2 : ℝ) ^ ℓ • t) *
              H ((0 : E[d]) - ((2 : ℝ) ^ ℓ)⁻¹ • ((2 : ℝ) ^ ℓ • t))) by
          ext t; rw [hψℓ_eq, TestFunction.dyadicRescale_apply, inv_smul_smul₀ (by positivity)]
          dsimp only [H, f₁, f₂]; rw [zero_sub, neg_neg, ← sub_eq_add_neg]; ring,
          integral_const_mul, Measure.integral_comp_smul volume
            (fun u ↦ stdReproducingPsi d u * H ((0 : E[d]) - ((2 : ℝ) ^ ℓ)⁻¹ • u)) ((2 : ℝ) ^ ℓ)]
        simp only [finrank_euclideanSpace_fin, smul_eq_mul, abs_inv, abs_pow, abs_two,
          ← pow_mul, mul_comm ℓ d]
        rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      have hf₁_cd : ContDiff ℝ (3 : ℕ) f₁ :=
        (φ_j.contDiff.of_le (by simp)).comp (contDiff_const.add contDiff_id)
      have hf₂_cd : ContDiff ℝ (3 : ℕ) f₂ :=
        (ψ_k.contDiff.of_le (by simp)).comp (contDiff_const.add contDiff_neg)
      set M₃ := 8 * B₃ ^ 2 * (2 : ℝ) ^ (d * j) * (2 : ℝ) ^ (d * k) * (2 : ℝ) ^ (3 * max j k)
      have hH_deriv (w : E[d]) : ‖iteratedFDeriv ℝ 3 H w‖ ≤ M₃ := by
        refine (norm_iteratedFDeriv_mul_le (N := (3 : ℕ)) hf₁_cd hf₂_cd w le_rfl).trans ?_
        have hterm (i : ℕ) (hi : i ∈ Finset.range 4) :
            (Nat.choose 3 i : ℝ) * ‖iteratedFDeriv ℝ i f₁ w‖ * ‖iteratedFDeriv ℝ (3 - i) f₂ w‖ ≤
            (Nat.choose 3 i : ℝ) *
              (B₃ ^ 2 * ((2 : ℝ) ^ (d * j) * (2 : ℝ) ^ (d * k) * (2 : ℝ) ^ (3 * max j k))) := by
          have hi3 : i ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hd₁ : ‖iteratedFDeriv ℝ i f₁ w‖ ≤ B₃ * (2 : ℝ) ^ (d * j + i * j) := by
            dsimp only [f₁, φ_j]; rw [iteratedFDeriv_comp_add_left, TestFunction.rychkovBlock_def]
            exact hderiv_ite (by simp [S₄]) (by simp [S₄]) hi3 j _
          have hd₂ : ‖iteratedFDeriv ℝ (3 - i) f₂ w‖ ≤ B₃ * (2 : ℝ) ^ (d * k + (3 - i) * k) := by
            change ‖iteratedFDeriv ℝ (3 - i) ((fun u ↦ ψ_k ((z - v) + u)) ∘
              LinearIsometryEquiv.neg ℝ (E := E[d])) w‖ ≤ _
            dsimp only [ψ_k]
            rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right, iteratedFDeriv_comp_add_left,
              stdReproducingBlock_eq_ite]
            exact hderiv_ite (by simp [S₄]) (by simp [S₄]) (by omega) k _
          have hexp : i * j + (3 - i) * k ≤ 3 * max j k :=
            (Nat.add_le_add (Nat.mul_le_mul_left i (le_max_left j k))
              (Nat.mul_le_mul_left _ (le_max_right j k))).trans_eq
              (by rw [← Nat.add_mul, Nat.add_sub_of_le hi3])
          have hpow : (2 : ℝ) ^ (d * j + i * j) * (2 : ℝ) ^ (d * k + (3 - i) * k) ≤
              (2 : ℝ) ^ (d * j) * (2 : ℝ) ^ (d * k) * (2 : ℝ) ^ (3 * max j k) := by
            rw [pow_add, pow_add, show (2 : ℝ) ^ (d * j) * (2 : ℝ) ^ (i * j) *
                ((2 : ℝ) ^ (d * k) * (2 : ℝ) ^ ((3 - i) * k)) =
              (2 : ℝ) ^ (d * j) * (2 : ℝ) ^ (d * k) * (2 : ℝ) ^ (i * j + (3 - i) * k) by
              rw [pow_add]; ring]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hexp) (by positivity)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul hd₁ hd₂ (norm_nonneg _) (by positivity)).trans
              ((by ring : _ = B₃ ^ 2 * _).trans_le
                (mul_le_mul_of_nonneg_left hpow (sq_nonneg B₃)))) (Nat.cast_nonneg _)
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.sum_mul, show (∑ i ∈ Finset.range 4, (Nat.choose 3 i : ℝ)) = 8 by
          norm_num [Finset.sum_range_succ, Nat.choose]]
        dsimp only [M₃]; linarith
      rw [hshift]
      refine (TestFunction.abs_integral_mul_comp_le_of_hasVanishingMoments
        (stdReproducing_spec d).1 (hrad_S₄ (by simp [S₄])) (hf₁_cd.mul hf₂_cd)
        (x := (0 : E[d])) (h := ((2 : ℝ) ^ ℓ)⁻¹) (M := M₃) (by positivity)
        (fun w _ ↦ hH_deriv w)).trans_eq ?_
      have hpow3 : (2 : ℝ) ^ (3 * max j k) * (((2 : ℝ) ^ ℓ)⁻¹) ^ 3 =
          (2 : ℝ) ^ (-3 * ((ℓ - max j k : ℕ) : ℝ)) := by
        have hsplit : 3 * ℓ = 3 * max j k + 3 * (ℓ - max j k) := by omega
        rw [inv_pow, ← pow_mul, mul_comm ℓ 3, hsplit, pow_add, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (by positivity), one_mul,
          show -3 * ((ℓ - max j k : ℕ) : ℝ) = -((3 * (ℓ - max j k) : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_neg two_pos.le, Real.rpow_natCast]
      rw [show Nat.factorial (2 + 1) = 6 from rfl, show R ^ (2 + 1) = R ^ 3 from rfl,
        show (((2 : ℝ) ^ ℓ)⁻¹) ^ (2 + 1) = (((2 : ℝ) ^ ℓ)⁻¹) ^ 3 from rfl]
      push_cast; dsimp only [D, C_res, M₃]
      exact (by ring : _ = (6 : ℝ)⁻¹ * (8 * B₃ ^ 2) * R ^ 3 * (∫ u, |stdReproducingPsi d u|) *
        ((2 : ℝ) ^ (3 * max j k) * (((2 : ℝ) ^ ℓ)⁻¹) ^ 3) *
        (2 : ℝ) ^ (d * j) * (2 : ℝ) ^ (d * k)).trans (by rw [hpow3])
    · rw [integral_eq_zero_of_ae (ae_of_all _ fun y ↦ by
        dsimp only [Pi.zero_apply]; by_contra hne
        have hxy := mem_closedBall_zero_iff.mp
          (hφ_supp j (subset_tsupport _ fun h0 ↦ hne (by rw [h0]; ring)))
        have hyz := mem_closedBall_zero_iff.mp
          (hψ_supp ℓ (subset_tsupport _ fun h0 ↦ hne (by rw [h0]; ring)))
        have hyv := mem_closedBall_zero_iff.mp
          (hψ_supp k (subset_tsupport _ fun h0 ↦ hne (by rw [h0]; ring)))
        have hlj : ((2 : ℝ) ^ ℓ)⁻¹ * R ≤ ((2 : ℝ) ^ j)⁻¹ * R := mul_le_mul_of_nonneg_right
          (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))) hR.le
        have hlk : ((2 : ℝ) ^ ℓ)⁻¹ * R ≤ ((2 : ℝ) ^ k)⁻¹ * R := mul_le_mul_of_nonneg_right
          (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))) hR.le
        refine hballs ⟨mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr ?_⟩
        · have htri := norm_add_le (x - y) (y - z); rw [sub_add_sub_cancel] at htri; linarith
        · have htri := norm_sub_le (y - v) (y - z); rw [sub_sub_sub_cancel_left] at htri; linarith),
        abs_zero]
      have := hθ_nn j (x - z); have := hθ_nn k (z - v); dsimp only [D]; positivity
  have hF_cont : Continuous F := continuous_testConv _ f
  have hG_cont : Continuous G := continuous_testConv _ g
  have hblk_eq (m : ℕ) (h : 𝓓'R[d]) (y : E[d]) : weightedBesovDyadicBlock m h y =
      ∫ u, stdReproducingBlock d m (y - u) * testConv (TestFunction.rychkovBlock φ₀ m) h u := by
    rw [weightedBesovDyadicBlock_def, ← testConv_conv, convolution_mul_swap]
  have hvan_y {y : E[d]} (hy : y ∉ closedBall x R) : φ_j (x - y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hy <| by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact (mem_closedBall_zero_iff.mp (hφ_supp j hm)).trans
        (mul_le_of_le_one_left hR.le (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))))
  have hvan_u (m : ℕ) {y u : E[d]} (hy : y ∈ closedBall x R) (hu : u ∉ closedBall x (2 * R)) :
      stdReproducingBlock d m (y - u) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hu <| by
      have hyx : ‖y - x‖ ≤ R := by rwa [← dist_eq_norm, ← mem_closedBall]
      have hyu := (mem_closedBall_zero_iff.mp (hψ_supp m hm)).trans
        (mul_le_of_le_one_left hR.le (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))))
      rw [mem_closedBall, dist_eq_norm]
      have htri := norm_sub_le (y - x) (y - u); rw [sub_sub_sub_cancel_left] at htri; linarith
  have hint_yz := integrable_kernel_prod R x
    (K₁ := fun y ↦ φ_j (x - y) * weightedBesovDyadicBlock k g y)
    ((φ_j.continuous.comp (continuous_const.sub continuous_id)).mul
      (continuous_weightedBesovDyadicBlock k g))
    ψ_ℓ.continuous hF_cont (fun _ hy ↦ mul_eq_zero_of_left (hvan_y hy) _)
    fun _ hy _ hz ↦ hvan_u ℓ hy hz
  have hint_yv (z : E[d]) := integrable_kernel_prod R x
    (K₁ := fun y ↦ φ_j (x - y) * ψ_ℓ (y - z))
    ((φ_j.continuous.comp (continuous_const.sub continuous_id)).mul
      (ψ_ℓ.continuous.comp (continuous_id.sub continuous_const)))
    ψ_k.continuous hG_cont (fun _ hy ↦ mul_eq_zero_of_left (hvan_y hy) _)
    fun _ hy _ hv ↦ hvan_u k hy hv
  have hfub : ((φ_j : E[d] → ℝ) ⋆[mul ℝ ℝ, volume]
      (fun y ↦ weightedBesovDyadicBlock ℓ f y * weightedBesovDyadicBlock k g y)) x =
      ∫ z, F z * ∫ v, G v * ∫ y, φ_j (x - y) * ψ_ℓ (y - z) * ψ_k (y - v) := by
    rw [convolution_mul_swap, show (∫ y, φ_j (x - y) * (weightedBesovDyadicBlock ℓ f y *
        weightedBesovDyadicBlock k g y)) =
        ∫ y, ∫ z, (φ_j (x - y) * weightedBesovDyadicBlock k g y) * (ψ_ℓ (y - z) * F z) from
      integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only; rw [hblk_eq ℓ f y, ← integral_mul_const, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)),
      integral_integral_swap hint_yz]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
    rw [show (∫ y, (φ_j (x - y) * weightedBesovDyadicBlock k g y) * (ψ_ℓ (y - z) * F z)) =
        F z * ∫ y, ∫ v, (φ_j (x - y) * ψ_ℓ (y - z)) * (ψ_k (y - v) * G v) by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only; rw [hblk_eq k g y, ← integral_const_mul, ← integral_mul_const,
          ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)),
      integral_integral_swap (hint_yv z)]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun v ↦ by
      dsimp only; rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring))
  set Hk : E[d] → ℝ := (θ_k : E[d] → ℝ) ⋆[mul ℝ ℝ, volume] (fun v ↦ |G v|)
  have hHk_cont : Continuous Hk := by
    rw [show Hk = testConv θ_k (ofFun ⊤ (fun v ↦ |G v|) volume ⊤) from
      (testConv_ofFun θ_k hG_cont.abs.locallyIntegrable).symm]
    exact continuous_testConv _ _
  have hint_conv (η : 𝓓R[d]) (w : E[d]) {U : E[d] → ℝ} (hU : Continuous U) :
      Integrable (fun u ↦ η (w - u) * U u) volume :=
    ((η.continuous.comp (continuous_const.sub continuous_id)).mul
      hU).integrable_of_hasCompactSupport
      ((η.hasCompactSupport.comp_homeomorph (Homeomorph.subLeft w)).mul_right)
  rw [hfub]
  refine (norm_integral_le_of_norm_le
    ((hint_conv θ_j x (U := fun t ↦ |F t| * Hk t) (hF_cont.abs.mul hHk_cont)).const_mul D)
    (ae_of_all _ fun z ↦ ?_)).trans_eq (by rw [integral_const_mul, convolution_mul_swap])
  rw [Real.norm_eq_abs, abs_mul]
  have hinner : |∫ v, G v * ∫ y, φ_j (x - y) * ψ_ℓ (y - z) * ψ_k (y - v)| ≤
      D * θ_j (x - z) * Hk z := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hint_conv θ_k z hG_cont.abs).const_mul (D * θ_j (x - z)))
      (ae_of_all _ fun v ↦ ?_)).trans_eq
      (by rw [integral_const_mul]; congr 1; dsimp only [Hk]; rw [convolution_mul_swap])
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hker z v) (abs_nonneg _)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hinner (abs_nonneg _)).trans_eq (by ring)

private lemma exists_dyadicPair_eLpNorm_le {d : ℕ} {μ_star α β : ℝ} (hμ_star : 0 ≤ μ_star)
    {p p₁ p₂ : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (hp₁ : 1 < p₁) (hp₁_top : p₁ ≠ ∞)
    (hp₂ : 1 < p₂) (hp₂_top : p₂ ≠ ∞) (hp_inv : p.toReal⁻¹ = p₁.toReal⁻¹ + p₂.toReal⁻¹) :
    let φ₀ := TestFunction.stdRychkovKernel d
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {μ μ₁ μ₂ : ℝ},
      μ ∈ Set.Icc (0 : ℝ) μ_star → μ₁ ∈ Set.Icc (0 : ℝ) μ_star → μ₂ ∈ Set.Icc (0 : ℝ) μ_star →
      μ / p.toReal = μ₁ / p₁.toReal + μ₂ / p₂.toReal →
      ∀ (f g : 𝓓'R[d]),
        weightedBesovENorm φ₀ (expWeight μ₁) (-α) p₁ ∞ f ≠ ∞ →
        weightedBesovENorm φ₀ (expWeight μ₂) β p₂ ∞ g ≠ ∞ →
        ∀ (j ℓ k : ℕ),
          eLpNorm ((TestFunction.rychkovBlock φ₀ j : E[d] → ℝ) ⋆[mul ℝ ℝ, volume]
              (fun y ↦ weightedBesovDyadicBlock ℓ f y * weightedBesovDyadicBlock k g y))
            p (weightedVolume (expWeight μ)) ≤
            ENNReal.ofReal (C₀ * (2 : ℝ) ^ (α * (ℓ : ℝ) - β * (k : ℝ) -
                3 * ((ℓ - max j k : ℕ) : ℝ)) *
              (weightedBesovENorm φ₀ (expWeight μ₁) (-α) p₁ ∞ f).toReal *
              (weightedBesovENorm φ₀ (expWeight μ₂) β p₂ ∞ g).toReal) := by
  intro φ₀
  obtain ⟨θ₀, K, A₁, C_res, hK, hA₁, hCres_nn, hθ₀_nn, hblk, hres⟩ :=
    exists_resonant_and_block_bounds d
  have hp_r := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top
  have hp₁_r := ENNReal.toReal_pos (zero_lt_one.trans hp₁).ne' hp₁_top
  have hp₂_r := ENNReal.toReal_pos (zero_lt_one.trans hp₂).ne' hp₂_top
  have hinv_enn : p⁻¹ = p₁⁻¹ + p₂⁻¹ := by
    rw [show p⁻¹ = ENNReal.ofReal p.toReal⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos hp_r, ENNReal.ofReal_toReal hp_top],
      show p₁⁻¹ = ENNReal.ofReal p₁.toReal⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos hp₁_r, ENNReal.ofReal_toReal hp₁_top],
      show p₂⁻¹ = ENNReal.ofReal p₂.toReal⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos hp₂_r, ENNReal.ofReal_toReal hp₂_top],
      hp_inv, ENNReal.ofReal_add (by positivity) (by positivity)]
  set E_r : ℝ≥0∞ → ℝ := fun r ↦ Real.exp (μ_star * K / r.toReal) * A₁
  have hEr_pos {r : ℝ≥0∞} : 0 < E_r r := mul_pos (Real.exp_pos _) hA₁
  have hEp_ge : A₁ ≤ E_r p :=
    (one_mul A₁).symm.trans_le (mul_le_mul_of_nonneg_right
      (Real.one_le_exp (div_nonneg (mul_nonneg hμ_star hK.le) hp_r.le)) hA₁.le)
  set C₀ := max (E_r p * E_r p₁ * E_r p₂) (C_res * E_r p * E_r p₂ + 1)
  have hconv_step {r : ℝ≥0∞} (hr : 1 < r) (hr_top : r ≠ ∞) {ν : ℝ} (hν : ν ∈ Set.Icc 0 μ_star)
      {η : 𝓓R[d]} (hvan : ∀ x, K ≤ ‖x‖ → η x = 0)
      (hL1 : eLpNorm (η : E[d] → ℝ) 1 volume ≤ ENNReal.ofReal A₁)
      {U : E[d] → ℝ} (hU_meas : AEStronglyMeasurable U volume) {B : ℝ}
      (hU : eLpNorm U r (weightedVolume (expWeight ν)) ≤ ENNReal.ofReal B) :
      eLpNorm ((η : E[d] → ℝ) ⋆[mul ℝ ℝ, volume] U) r (weightedVolume (expWeight ν)) ≤
        ENNReal.ofReal (E_r r * B) :=
    (eLpNorm_convolution_expWeight_le hr.le hr_top hν.1 hν.2
      η.continuous.aestronglyMeasurable hU_meas hvan).trans <|
      (mul_le_mul' (mul_le_mul_right hL1 _) hU).trans_eq <| by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hEr_pos.le]
  refine ⟨C₀, lt_of_lt_of_le (mul_pos (mul_pos (hA₁.trans_le hEp_ge) hEr_pos) hEr_pos)
    (le_max_left _ _), fun {μ μ₁ μ₂} hμ hμ₁ hμ₂ hμ_eq f g hf_fin hg_fin j ℓ k ↦ ?_⟩
  set Mf := (weightedBesovENorm φ₀ (expWeight μ₁) (-α) p₁ ∞ f).toReal
  set Mg := (weightedBesovENorm φ₀ (expWeight μ₂) β p₂ ∞ g).toReal
  set F := testConv (TestFunction.rychkovBlock φ₀ ℓ) f
  set G := testConv (TestFunction.rychkovBlock φ₀ k) g
  have hterm_le (s : ℝ) (r : ℝ≥0∞) (ν : ℝ) (h : 𝓓'R[d])
      (hh : weightedBesovENorm φ₀ (expWeight ν) s r ∞ h ≠ ∞) (m : ℕ) :
      eLpNorm (testConv (TestFunction.rychkovBlock φ₀ m) h) r (weightedVolume (expWeight ν)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-s * (m : ℝ)) *
          (weightedBesovENorm φ₀ (expWeight ν) s r ∞ h).toReal) := by
    have ht := weightedBesovTerm_le_weightedBesovENorm φ₀ (expWeight ν) s r
      (zero_lt_one.trans_le le_top) h m
    rw [weightedBesovTerm_def, ← ENNReal.ofReal_toReal hh] at ht
    refine (by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos,
      show -s * (m : ℝ) + (m : ℝ) * s = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one, one_mul] :
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-s * (m : ℝ))) * _).trans_le
      ((mul_le_mul_right ht _).trans_eq (ENNReal.ofReal_mul (by positivity)).symm)
  have hF_bd : eLpNorm F p₁ (weightedVolume (expWeight μ₁)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (α * (ℓ : ℝ)) * Mf) := by
    simpa only [neg_neg] using hterm_le (-α) p₁ μ₁ f hf_fin ℓ
  have hG_bd : eLpNorm G p₂ (weightedVolume (expWeight μ₂)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-β * (k : ℝ)) * Mg) := hterm_le β p₂ μ₂ g hg_fin k
  have hMf_nn : 0 ≤ Mf := ENNReal.toReal_nonneg
  have hMg_nn : 0 ≤ Mg := ENNReal.toReal_nonneg
  rcases le_or_gt ℓ (max j k) with hℓ_le | hℓ_gt
  · rw [Nat.sub_eq_zero_of_le hℓ_le, Nat.cast_zero, mul_zero, sub_zero]
    have hδ_eq (m : ℕ) (h : 𝓓'R[d]) : weightedBesovDyadicBlock m h =
        (stdReproducingBlock d m : E[d] → ℝ) ⋆[mul ℝ ℝ, volume]
          testConv (TestFunction.rychkovBlock φ₀ m) h := by
      ext y; rw [weightedBesovDyadicBlock_def]; exact (testConv_conv _ _ h y).symm
    have hδf := hδ_eq ℓ f ▸ hconv_step hp₁ hp₁_top hμ₁ (hblk ℓ).2.1 (hblk ℓ).2.2.2.2.1
      (continuous_testConv _ f).aestronglyMeasurable hF_bd
    have hδg := hδ_eq k g ▸ hconv_step hp₂ hp₂_top hμ₂ (hblk k).2.1 (hblk k).2.2.2.2.1
      (continuous_testConv _ g).aestronglyMeasurable hG_bd
    have hprod := (eLpNorm_mul_expWeight_le hp.le hp₁.le hp₂.le hp_top hp₁_top hp₂_top
      hinv_enn hμ_eq _ _).trans ((mul_le_mul' hδf hδg).trans_eq
        (ENNReal.ofReal_mul (by positivity)).symm)
    refine (hconv_step hp hp_top hμ (hblk j).1 (hblk j).2.2.2.1
      ((continuous_weightedBesovDyadicBlock ℓ f).mul
        (continuous_weightedBesovDyadicBlock k g)).aestronglyMeasurable hprod).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hexp_eq : (2 : ℝ) ^ (α * (ℓ : ℝ)) * (2 : ℝ) ^ (-β * (k : ℝ)) =
        (2 : ℝ) ^ (α * (ℓ : ℝ) - β * (k : ℝ)) := by rw [← Real.rpow_add two_pos]; congr 1; ring
    exact (by rw [← hexp_eq]; ring : _ = (E_r p * E_r p₁ * E_r p₂) * _ * Mf * Mg).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hMf_nn) hMg_nn)
  · set θ_j := TestFunction.dyadicRescale j θ₀; set θ_k := TestFunction.dyadicRescale k θ₀
    set Hk : E[d] → ℝ := (θ_k : E[d] → ℝ) ⋆[mul ℝ ℝ, volume] (fun v ↦ |G v|)
    set D := C_res * (2 : ℝ) ^ (-3 * ((ℓ - max j k : ℕ) : ℝ))
    have hD_nn : 0 ≤ D := mul_nonneg hCres_nn (by positivity)
    have habs_eq {ν : ℝ} {r : ℝ≥0∞} {U : E[d] → ℝ} (hU : Continuous U) :
        eLpNorm (fun z ↦ |U z|) r (weightedVolume (expWeight ν)) =
          eLpNorm U r (weightedVolume (expWeight ν)) := by
      rw [show (fun z ↦ |U z|) = fun z ↦ ‖U z‖ by ext z; exact (Real.norm_eq_abs _).symm]
      exact eLpNorm_norm U (hU.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _))
    have hpt_le : eLpNorm ((TestFunction.rychkovBlock φ₀ j : E[d] → ℝ) ⋆[mul ℝ ℝ, volume]
        (fun y ↦ weightedBesovDyadicBlock ℓ f y * weightedBesovDyadicBlock k g y))
        p (weightedVolume (expWeight μ)) ≤
        ENNReal.ofReal D * eLpNorm ((θ_j : E[d] → ℝ) ⋆[mul ℝ ℝ, volume]
          (fun z ↦ |F z| * Hk z)) p (weightedVolume (expWeight μ)) := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
        (((TestFunction.rychkovBlock φ₀ j).continuous.aestronglyMeasurable.convolution (mul ℝ ℝ)
          ((continuous_weightedBesovDyadicBlock ℓ f).mul
            (continuous_weightedBesovDyadicBlock k g)).aestronglyMeasurable).mono_ac
          (withDensity_absolutelyContinuous _ _)) (Eventually.of_forall fun x ↦ ?_)
      have hθ_nn (m : ℕ) (w : E[d]) : 0 ≤ TestFunction.dyadicRescale m θ₀ w := by
        rw [TestFunction.dyadicRescale_apply]; exact mul_nonneg (by positivity) (hθ₀_nn _)
      have hrhs_nn : 0 ≤ ((θ_j : E[d] → ℝ) ⋆[mul ℝ ℝ, volume] (fun z ↦ |F z| * Hk z)) x := by
        rw [convolution_mul_swap]
        refine integral_nonneg fun _ ↦ mul_nonneg (hθ_nn j _) (mul_nonneg (abs_nonneg _) ?_)
        dsimp only [Hk]; rw [convolution_mul_swap]
        exact integral_nonneg fun _ ↦ mul_nonneg (hθ_nn k _) (abs_nonneg _)
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal hrhs_nn, ← ENNReal.ofReal_mul hD_nn,
        ← Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (hres hℓ_gt f g x)
    have hHk_le := hconv_step hp₂ hp₂_top hμ₂ (hblk k).2.2.1 (hblk k).2.2.2.2.2
      (continuous_testConv _ g).abs.aestronglyMeasurable
      ((habs_eq (continuous_testConv _ g)).trans_le hG_bd)
    have hprod := (eLpNorm_mul_expWeight_le hp.le hp₁.le hp₂.le hp_top hp₁_top hp₂_top
      hinv_enn hμ_eq _ _).trans
        ((mul_le_mul' ((habs_eq (continuous_testConv _ f)).trans_le hF_bd) hHk_le).trans_eq
          (ENNReal.ofReal_mul (by positivity)).symm)
    have houter := hconv_step hp hp_top hμ (hblk j).2.2.1 (hblk j).2.2.2.2.2
      ((continuous_testConv _ f).abs.aestronglyMeasurable.mul
        (θ_k.continuous.aestronglyMeasurable.convolution (mul ℝ ℝ)
          (continuous_testConv _ g).abs.aestronglyMeasurable)) hprod
    refine (hpt_le.trans (mul_le_mul_right houter _)).trans ?_
    rw [← ENNReal.ofReal_mul hD_nn]; refine ENNReal.ofReal_le_ofReal ?_
    have hexp_eq : (2 : ℝ) ^ (-3 * ((ℓ - max j k : ℕ) : ℝ)) *
        ((2 : ℝ) ^ (α * (ℓ : ℝ)) * (2 : ℝ) ^ (-β * (k : ℝ))) =
        (2 : ℝ) ^ (α * (ℓ : ℝ) - β * (k : ℝ) - 3 * ((ℓ - max j k : ℕ) : ℝ)) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
    have hC2_le : C_res * E_r p * E_r p₂ ≤ C₀ :=
      (by linarith : C_res * E_r p * E_r p₂ ≤ C_res * E_r p * E_r p₂ + 1).trans (le_max_right _ _)
    exact (by dsimp only [D]; rw [← hexp_eq]; ring :
      _ = (C_res * E_r p * E_r p₂) * _ * Mf * Mg).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC2_le (by positivity)) hMf_nn) hMg_nn)

private lemma dyadic_exp_le {α β s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hsα : α ≤ s) (_hsβ : s < β) (j ℓ k : ℕ) :
    -(s * (j : ℝ)) + (α * (ℓ : ℝ) - β * (k : ℝ) - 3 * ((ℓ - max j k : ℕ) : ℝ)) ≤
      -(s - α) * ((j - k : ℕ) : ℝ) - (β - α) * (k : ℝ) -
        α * |(ℓ : ℝ) - ((max j k : ℕ) : ℝ)| := by
  set m := max j k
  have hℓ_part : α * (ℓ : ℝ) - 3 * ((ℓ - m : ℕ) : ℝ) ≤
      α * (m : ℝ) - α * |(ℓ : ℝ) - (m : ℝ)| := by
    rcases le_or_gt ℓ m with hle | hgt
    · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero,
        abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hle))]; linarith
    · have hmℓ : (m : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hgt.le
      rw [Nat.cast_sub hgt.le, abs_of_nonneg (sub_nonneg.mpr hmℓ)]; nlinarith [hα1, hmℓ]
  rcases le_or_gt k j with hkj | hjk
  · rw [show m = j from max_eq_left hkj] at hℓ_part ⊢; rw [Nat.cast_sub hkj]
    nlinarith [hα0, hsα, Nat.cast_nonneg (α := ℝ) k]
  · rw [show m = k from max_eq_right hjk.le] at hℓ_part ⊢
    rw [Nat.sub_eq_zero_of_le hjk.le, Nat.cast_zero, mul_zero]
    nlinarith [hα0, hsα, Nat.cast_nonneg (α := ℝ) j]

private lemma sum_finset_two_rpow_le {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (j M : ℕ) :
    ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
      (2 : ℝ) ^ (-c₁ * (p.2 : ℝ) - c₂ * |(p.1 : ℝ) - ((max j p.2 : ℕ) : ℝ)|) ≤
      (1 - (2 : ℝ) ^ (-c₁))⁻¹ * (2 * (1 - (2 : ℝ) ^ (-c₂))⁻¹) := by
  have hinj_sum {γ : ℝ} (hγ : 0 < γ) {S : Finset ℕ} {g : ℕ → ℕ} (hg : Set.InjOn g S) :
      ∑ x ∈ S, (2 : ℝ) ^ (-γ * (g x : ℝ)) ≤ (1 - (2 : ℝ) ^ (-γ))⁻¹ := by
    set r := (2 : ℝ) ^ (-γ)
    have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    simp_rw [show ∀ n : ℕ, (2 : ℝ) ^ (-γ * (n : ℝ)) = r ^ n from fun n ↦ by
      dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]]
    rw [← Finset.sum_image (f := fun n ↦ r ^ n) hg,
      ← tsum_geometric_of_lt_one (by positivity) hr_lt1]
    exact Summable.sum_le_tsum _ (fun _ _ ↦ by positivity)
      (summable_geometric_of_lt_one (by positivity) hr_lt1)
  have hinner (k : ℕ) : ∑ ℓ ∈ Finset.range (M + 1),
      (2 : ℝ) ^ (-c₂ * |(ℓ : ℝ) - ((max j k : ℕ) : ℝ)|) ≤ 2 * (1 - (2 : ℝ) ^ (-c₂))⁻¹ := by
    set m := max j k
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (M + 1)) (· ≤ m)]
    have h1 : ∑ ℓ ∈ (Finset.range (M + 1)).filter (· ≤ m),
        (2 : ℝ) ^ (-c₂ * |(ℓ : ℝ) - (m : ℝ)|) ≤ (1 - (2 : ℝ) ^ (-c₂))⁻¹ := by
      refine (Finset.sum_congr rfl fun ℓ hℓ ↦ ?_).trans_le
        (hinj_sum hc₂ (g := (m - ·)) fun a ha b hb hab ↦ by
          have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
          dsimp only at hab; omega)
      have hle := (Finset.mem_filter.mp hℓ).2
      rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hle)), Nat.cast_sub hle, neg_sub]
    have h2 : ∑ ℓ ∈ (Finset.range (M + 1)).filter (fun ℓ ↦ ¬ ℓ ≤ m),
        (2 : ℝ) ^ (-c₂ * |(ℓ : ℝ) - (m : ℝ)|) ≤ (1 - (2 : ℝ) ^ (-c₂))⁻¹ := by
      refine (Finset.sum_congr rfl fun ℓ hℓ ↦ ?_).trans_le
        (hinj_sum hc₂ (g := (· - m)) fun a ha b hb hab ↦ by
          have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
          dsimp only at hab; omega)
      have hgt := le_of_not_ge (Finset.mem_filter.mp hℓ).2
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hgt)), Nat.cast_sub hgt]
    linarith
  rw [Finset.sum_product_right]; dsimp only
  refine (Finset.sum_le_sum (g := fun k : ℕ ↦ (2 : ℝ) ^ (-c₁ * (k : ℝ)) *
      (2 * (1 - (2 : ℝ) ^ (-c₂))⁻¹)) fun k _ ↦ ?_).trans ?_
  · rw [show ∑ ℓ ∈ Finset.range (M + 1),
        (2 : ℝ) ^ (-c₁ * (k : ℝ) - c₂ * |(ℓ : ℝ) - ((max j k : ℕ) : ℝ)|) =
      (2 : ℝ) ^ (-c₁ * (k : ℝ)) * ∑ ℓ ∈ Finset.range (M + 1),
        (2 : ℝ) ^ (-c₂ * |(ℓ : ℝ) - ((max j k : ℕ) : ℝ)|) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Real.rpow_add two_pos]; congr 1; ring]
    exact mul_le_mul_of_nonneg_left (hinner k) (by positivity)
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hinj_sum hc₁ (g := id) Function.injective_id.injOn) <| by
      have := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith : -c₂ < 0))
      positivity

private lemma eLpNorm_testConv_ofFun_sum_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : ℝ)
    (T : Finset (ℕ × ℕ)) (f g : 𝓓'R[d]) (j : ℕ) :
    let φ_j := TestFunction.rychkovBlock (TestFunction.stdRychkovKernel d) j
    eLpNorm (testConv φ_j (ofFun (⊤ : Opens (E[d]))
        (fun x ↦ ∑ q ∈ T, weightedBesovDyadicBlock q.1 f x *
          weightedBesovDyadicBlock q.2 g x) volume ⊤))
      p (weightedVolume (expWeight μ)) ≤
      ∑ q ∈ T, eLpNorm ((φ_j : E[d] → ℝ) ⋆[mul ℝ ℝ, volume]
          (fun x ↦ weightedBesovDyadicBlock q.1 f x * weightedBesovDyadicBlock q.2 g x))
        p (weightedVolume (expWeight μ)) := by
  intro φ_j
  have hcont : Continuous (fun x ↦ ∑ q ∈ T,
      weightedBesovDyadicBlock q.1 f x * weightedBesovDyadicBlock q.2 g x) :=
    continuous_finsetSum _ fun q _ ↦
      (continuous_weightedBesovDyadicBlock q.1 f).mul (continuous_weightedBesovDyadicBlock q.2 g)
  rw [show testConv φ_j (ofFun ⊤ (fun x ↦ ∑ q ∈ T, weightedBesovDyadicBlock q.1 f x *
        weightedBesovDyadicBlock q.2 g x) volume ⊤) =
      ∑ q ∈ T, ((φ_j : E[d] → ℝ) ⋆[mul ℝ ℝ, volume]
        (fun x ↦ weightedBesovDyadicBlock q.1 f x * weightedBesovDyadicBlock q.2 g x)) by
    rw [testConv_ofFun _ hcont.locallyIntegrable]; ext x; rw [convolution_def, Finset.sum_apply]
    simp only [ContinuousLinearMap.mul_apply', Finset.mul_sum]
    exact integral_finsetSum T fun q _ ↦
      (φ_j.continuous.mul (((continuous_weightedBesovDyadicBlock q.1 f).mul
        (continuous_weightedBesovDyadicBlock q.2 g)).comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        φ_j.hasCompactSupport.mul_right]
  exact eLpNorm_sum_le hp

/-- **Weighted Besov bilinear product estimate.**
For `0 ≤ μ_star`, `0 < α ≤ 1`, `α < β ≤ 1`, and `1 < p, p₁, p₂ < ∞` with
`p.toReal⁻¹ = p₁.toReal⁻¹ + p₂.toReal⁻¹`, there exists `C > 0` depending only on
`(d, μ_star, α, β, p, p₁, p₂)` such that for all `μ, μ₁, μ₂ ∈ [0, μ_star]` satisfying
`μ / p.toReal = μ₁ / p₁.toReal + μ₂ / p₂.toReal` and all `f ∈ B^{-α, μ₁}_{p₁, ∞}` and
`g ∈ B^{β, μ₂}_{p₂, ∞}`, the dyadic partial products converge weak-* to `weightedBesovMul f g` and
`‖weightedBesovMul f g‖_{B^{-α, μ}_{p, ∞}} ≤ C ‖f‖_{B^{-α, μ₁}_{p₁, ∞}} ‖g‖_{B^{β, μ₂}_{p₂, ∞}}`.
-/
theorem exists_hasDyadicMulLimit_and_weightedBesovENorm_mul_le {d : ℕ} {μ_star α β : ℝ}
    (hμ_star : 0 ≤ μ_star) (hα0 : 0 < α) (hα1 : α ≤ 1) (hαβ : α < β) (hβ1 : β ≤ 1)
    {p p₁ p₂ : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (hp₁ : 1 < p₁) (hp₁_top : p₁ ≠ ∞)
    (hp₂ : 1 < p₂) (hp₂_top : p₂ ≠ ∞) (hp_inv : p.toReal⁻¹ = p₁.toReal⁻¹ + p₂.toReal⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ μ₁ μ₂ : ℝ},
      μ ∈ Set.Icc (0 : ℝ) μ_star → μ₁ ∈ Set.Icc (0 : ℝ) μ_star → μ₂ ∈ Set.Icc (0 : ℝ) μ_star →
      μ / p.toReal = μ₁ / p₁.toReal + μ₂ / p₂.toReal →
      ∀ (f g : 𝓓'R[d]),
        MemWeightedBesov (TestFunction.stdRychkovKernel d) (expWeight μ₁) (-α) p₁ ∞ f →
        MemWeightedBesov (TestFunction.stdRychkovKernel d) (expWeight μ₂) β p₂ ∞ g →
        HasDyadicMulLimit f g (weightedBesovMul f g) ∧
          weightedBesovENorm (TestFunction.stdRychkovKernel d) (expWeight μ) (-α) p ∞
              (weightedBesovMul f g) ≤
            ENNReal.ofReal C *
              weightedBesovENorm (TestFunction.stdRychkovKernel d) (expWeight μ₁) (-α) p₁ ∞ f *
              weightedBesovENorm (TestFunction.stdRychkovKernel d) (expWeight μ₂) β p₂ ∞ g := by
  set φ₀ := TestFunction.stdRychkovKernel d
  obtain ⟨C₀, hC₀_pos, hpair⟩ := exists_dyadicPair_eLpNorm_le (d := d) (α := α) (β := β)
    hμ_star hp hp_top hp₁ hp₁_top hp₂ hp₂_top hp_inv
  have hβα : 0 < β - α := sub_pos.mpr hαβ
  let geomFactor (c₁ c₂ : ℝ) := (1 - (2 : ℝ) ^ (-c₁))⁻¹ * (2 * (1 - (2 : ℝ) ^ (-c₂))⁻¹)
  have hgeom_pos {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) : 0 < geomFactor c₁ c₂ := by
    have := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith : -c₁ < 0))
    have := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith : -c₂ < 0))
    dsimp only [geomFactor]; positivity
  set C := C₀ * geomFactor (β - α) α
  have hC_pos : 0 < C := mul_pos hC₀_pos (hgeom_pos hβα hα0)
  let α_mid := (α + β) / 2
  let δ := min ((β - α) / 4) (α / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  set S_cau := geomFactor δ (α / 2)
  have hScau_pos : 0 < S_cau := hgeom_pos hδ_pos (half_pos hα0)
  refine ⟨C, hC_pos, fun {μ μ₁ μ₂} hμ hμ₁ hμ₂ hμ_eq f g hf hg ↦ ?_⟩
  have hf_fin : weightedBesovENorm φ₀ (expWeight μ₁) (-α) p₁ ∞ f ≠ ∞ :=
    (memWeightedBesov_iff .. |>.mp hf).ne
  have hg_fin : weightedBesovENorm φ₀ (expWeight μ₂) β p₂ ∞ g ≠ ∞ :=
    (memWeightedBesov_iff .. |>.mp hg).ne
  set Mf := (weightedBesovENorm φ₀ (expWeight μ₁) (-α) p₁ ∞ f).toReal
  set Mg := (weightedBesovENorm φ₀ (expWeight μ₂) β p₂ ∞ g).toReal
  have hMf_nn : 0 ≤ Mf := ENNReal.toReal_nonneg
  have hMg_nn : 0 ≤ Mg := ENNReal.toReal_nonneg
  let sqSet (n : ℕ) : Finset (ℕ × ℕ) := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  have hSN_eq (n : ℕ) : weightedBesovPartialMul n f g = ofFun (⊤ : Opens (E[d]))
      (fun x ↦ ∑ q ∈ sqSet n, weightedBesovDyadicBlock q.1 f x *
        weightedBesovDyadicBlock q.2 g x) volume ⊤ := by
    rw [weightedBesovPartialMul_def]; congr 1; ext x
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hT_bound {T : Finset (ℕ × ℕ)} {m j : ℕ} (hTm : T ⊆ sqSet m) (s A : ℝ) (hA : 0 ≤ A)
      {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
      (hexp : ∀ q ∈ T, (2 : ℝ) ^ ((j : ℝ) * (-s)) *
          (2 : ℝ) ^ (α * (q.1 : ℝ) - β * (q.2 : ℝ) - 3 * ((q.1 - max j q.2 : ℕ) : ℝ)) ≤
        A * (2 : ℝ) ^ (-c₁ * (q.2 : ℝ) - c₂ * |(q.1 : ℝ) - ((max j q.2 : ℕ) : ℝ)|)) :
      weightedBesovTerm φ₀ (expWeight μ) (-s) p (ofFun (⊤ : Opens (E[d]))
        (fun x ↦ ∑ q ∈ T, weightedBesovDyadicBlock q.1 f x *
          weightedBesovDyadicBlock q.2 g x) volume ⊤) j ≤
        ENNReal.ofReal (C₀ * geomFactor c₁ c₂ * Mf * Mg * A) := by
    rw [weightedBesovTerm_def]
    refine (mul_le_mul_right ((eLpNorm_testConv_ofFun_sum_le hp.le μ T f g j).trans
      (Finset.sum_le_sum fun q _ ↦ hpair hμ hμ₁ hμ₂ hμ_eq f g hf_fin hg_fin j q.1 q.2)) _).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (g := fun q : ℕ × ℕ ↦ ENNReal.ofReal ((C₀ * Mf * Mg * A) *
        (2 : ℝ) ^ (-c₁ * (q.2 : ℝ) - c₂ * |(q.1 : ℝ) - ((max j q.2 : ℕ) : ℝ)|)))
      fun q hq ↦ ?_).trans ?_
    · rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (((by ring : _ = (C₀ * Mf * Mg) * _).trans_le
        (mul_le_mul_of_nonneg_left (hexp q hq) (by positivity))).trans_eq (by ring))
    · rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← Finset.mul_sum]
      have hsub := (Finset.sum_le_sum_of_subset_of_nonneg hTm fun _ _ _ ↦ by positivity).trans
        (sum_finset_two_rpow_le hc₁ hc₂ j m)
      exact ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq (by dsimp [geomFactor]; ring))
  have hSN_bound (n j : ℕ) :
      weightedBesovTerm φ₀ (expWeight μ) (-α) p (weightedBesovPartialMul n f g) j ≤
        ENNReal.ofReal (C * Mf * Mg) := by
    rw [hSN_eq n]
    refine (hT_bound Subset.rfl α 1 zero_le_one hβα hα0 fun q _ ↦ ?_).trans_eq
      (by dsimp [C]; ring_nf)
    rw [one_mul, ← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [dyadic_exp_le hα0 hα1 le_rfl hαβ j q.1 q.2])
  have hcauchy_le {n m : ℕ} (hnm : n ≤ m) :
      weightedBesovENorm φ₀ (expWeight μ) (-α_mid) p ∞
        (weightedBesovPartialMul m f g - weightedBesovPartialMul n f g) ≤
        ENNReal.ofReal (C₀ * S_cau * Mf * Mg * ((2 : ℝ) ^ (-δ)) ^ (n + 1)) := by
    have hsub_sq : sqSet n ⊆ sqSet m :=
      Finset.product_subset_product (Finset.range_mono (by omega)) (Finset.range_mono (by omega))
    have hsub_dist : weightedBesovPartialMul m f g - weightedBesovPartialMul n f g =
        ofFun (⊤ : Opens (E[d])) (fun x ↦ ∑ q ∈ sqSet m \ sqSet n,
          weightedBesovDyadicBlock q.1 f x * weightedBesovDyadicBlock q.2 g x) volume ⊤ := by
      let F_T (T : Finset (ℕ × ℕ)) (x : E[d]) :=
        ∑ q ∈ T, weightedBesovDyadicBlock q.1 f x * weightedBesovDyadicBlock q.2 g x
      have hcont_T (T : Finset (ℕ × ℕ)) : Continuous (F_T T) := continuous_finsetSum _ fun q _ ↦
        (continuous_weightedBesovDyadicBlock q.1 f).mul (continuous_weightedBesovDyadicBlock q.2 g)
      have hint_T (T : Finset (ℕ × ℕ)) (χ : 𝓓R[d]) :
          Integrable (fun x ↦ F_T T x * χ x) volume :=
        ((hcont_T T).mul χ.continuous).integrable_of_hasCompactSupport χ.hasCompactSupport.mul_left
      ext χ
      rw [sub_apply, hSN_eq m, hSN_eq n, ofFun_apply_cont _ (hcont_T (sqSet m)),
        ofFun_apply_cont _ (hcont_T (sqSet n)), ofFun_apply_cont _ (hcont_T (sqSet m \ sqSet n))]
      exact (integral_sub (hint_T (sqSet m) χ) (hint_T (sqSet n) χ)).symm.trans
        (integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only [F_T]; rw [← sub_mul, Finset.sum_sdiff_eq_sub hsub_sq]))
    rw [weightedBesovENorm_top, hsub_dist]; refine iSup_le fun j ↦ ?_
    refine hT_bound Finset.sdiff_subset α_mid (((2 : ℝ) ^ (-δ)) ^ (n + 1)) (by positivity)
      hδ_pos (half_pos hα0) fun q hq ↦ ?_
    have hmax_gt : n + 1 ≤ max q.1 q.2 := by
      by_contra hlt; push Not at hlt
      exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr ((le_max_left q.1 q.2).trans_lt hlt),
          Finset.mem_range.mpr ((le_max_right q.1 q.2).trans_lt hlt)⟩)
    have hexp0 := dyadic_exp_le (α := α) (β := β) (s := α_mid) hα0 hα1
      (by dsimp only [α_mid]; linarith) (by dsimp only [α_mid]; linarith) j q.1 q.2
    have hδ1 : δ ≤ (β - α) / 4 := min_le_left _ _
    have hδ2 : δ ≤ α / 2 := min_le_right _ _
    have hsum_ge (a : ℕ) (ha : q.2 ≤ a) :
        ((n + 1 : ℕ) : ℝ) ≤ (a : ℝ) + |(q.1 : ℝ) - (a : ℝ)| :=
      (Nat.cast_le (α := ℝ).mpr hmax_gt).trans ((Nat.cast_max (α := ℝ) ..).trans_le
        (max_le (by linarith [le_abs_self ((q.1 : ℝ) - (a : ℝ))])
          (by linarith [Nat.cast_le (α := ℝ).mpr ha, abs_nonneg ((q.1 : ℝ) - (a : ℝ))])))
    have hexp_tail : -(α_mid - α) * ((j - q.2 : ℕ) : ℝ) - (β - α) * (q.2 : ℝ) -
        α * |(q.1 : ℝ) - ((max j q.2 : ℕ) : ℝ)| ≤
        -δ * ((n + 1 : ℕ) : ℝ) - δ * (q.2 : ℝ) - (α / 2) * |(q.1 : ℝ) - ((max j q.2 : ℕ) : ℝ)| := by
      dsimp only [α_mid]
      rcases le_or_gt q.2 j with hkj | hjk
      · rw [max_eq_left hkj, Nat.cast_sub hkj]
        have hkj_r : (q.2 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hkj
        nlinarith [hsum_ge j hkj, Nat.cast_nonneg (α := ℝ) q.2, hkj_r, hδ_pos, hδ1, hδ2,
          abs_nonneg ((q.1 : ℝ) - (j : ℝ))]
      · rw [max_eq_right hjk.le, Nat.sub_eq_zero_of_le hjk.le, Nat.cast_zero, mul_zero]
        nlinarith [hsum_ge q.2 le_rfl, Nat.cast_nonneg (α := ℝ) q.2, hδ_pos, hδ1, hδ2,
          abs_nonneg ((q.1 : ℝ) - (q.2 : ℝ))]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-δ)), ← Real.rpow_mul two_pos.le,
      ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hexp0, hexp_tail, hβ1])
  have hcauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      weightedBesovENorm φ₀ (expWeight μ) (-α_mid) p ∞
        (weightedBesovPartialMul m f g - weightedBesovPartialMul n f g) < ε := fun ε hε ↦ by
    let r_δ := (2 : ℝ) ^ (-δ)
    have hr_pos : 0 < r_δ := by positivity
    have hr_lt1 : r_δ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have htend0 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal
        (C₀ * S_cau * Mf * Mg * r_δ ^ (N + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]; refine ENNReal.tendsto_ofReal ?_
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1).comp
        (tendsto_add_atTop_nat 1)).const_mul (C₀ * S_cau * Mf * Mg)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend0.eventually (gt_mem_nhds hε))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hstep {a b : ℕ} (hab : a ≤ b) (ha : N ≤ a) := (hcauchy_le hab).trans_lt
      ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega)) (by positivity))).trans_lt
          (hN N le_rfl))
    rcases le_total n m with hnm | hmn
    · exact hstep hnm hn
    · rw [show weightedBesovPartialMul m f g - weightedBesovPartialMul n f g =
          -(weightedBesovPartialMul n f g - weightedBesovPartialMul m f g) by abel,
        weightedBesovENorm_neg]
      exact hstep hmn hm
  obtain ⟨u, hu_lim, -⟩ := exists_tendsto_weightedBesovENorm_of_cauchy
    (TestFunction.isRychkovKernel_iff.mp (TestFunction.isRychkovKernel_stdRychkovKernel d)).1
    (continuous_expWeight μ) (expWeight_pos μ) (-α_mid) hp.le le_top hcauchy
  have hu_dyadic : HasDyadicMulLimit f g u := fun χ ↦ by
    obtain ⟨Cχ, _, hpair_χ⟩ := exists_pairing_le_weightedBesovENorm
      (TestFunction.isRychkovKernel_stdRychkovKernel d) (continuous_expWeight μ)
      (expWeight_pos μ) (-α_mid) hp.le hp_top le_top χ
    have hrhs_lim : Tendsto (fun N ↦ ENNReal.ofReal Cχ *
        weightedBesovENorm φ₀ (expWeight μ) (-α_mid) p ∞
          (weightedBesovPartialMul N f g - u)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hu_lim (a := ENNReal.ofReal Cχ)
        (Or.inr ENNReal.ofReal_ne_top)
    have hlim_enn : Tendsto (fun N ↦ ENNReal.ofReal
        |weightedBesovPartialMul N f g χ - u χ|) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_lim (fun _ ↦ zero_le)
        fun N ↦ by simpa only [sub_apply] using hpair_χ (weightedBesovPartialMul N f g - u)
    have hlim_abs : Tendsto (fun N ↦ |weightedBesovPartialMul N f g χ - u χ|) atTop (𝓝 0) := by
      have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim_enn
      simpa [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _)] using hcomp
    rw [tendsto_iff_norm_sub_tendsto_zero]; simpa only [Real.norm_eq_abs] using hlim_abs
  have hmul_eq : weightedBesovMul f g = u := hu_dyadic.weightedBesovMul_eq
  refine ⟨hmul_eq ▸ hu_dyadic, ?_⟩
  rw [hmul_eq, weightedBesovENorm_top]
  refine (iSup_le (a := ENNReal.ofReal (C * Mf * Mg)) fun j ↦ ?_).trans_eq ?_
  · set K_j := ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (α_mid - α)))
    have hKj_lim : Tendsto (fun N ↦ ENNReal.ofReal (C * Mf * Mg) +
        K_j * weightedBesovENorm φ₀ (expWeight μ) (-α_mid) p ∞
          (weightedBesovPartialMul N f g - u)) atTop (𝓝 (ENNReal.ofReal (C * Mf * Mg))) := by
      simpa using tendsto_const_nhds.add
        (ENNReal.Tendsto.const_mul hu_lim (a := K_j) (Or.inr ENNReal.ofReal_ne_top))
    refine ge_of_tendsto hKj_lim (Eventually.of_forall fun N ↦ ?_)
    have htri : weightedBesovTerm φ₀ (expWeight μ) (-α) p u j ≤
        weightedBesovTerm φ₀ (expWeight μ) (-α) p (weightedBesovPartialMul N f g) j +
          weightedBesovTerm φ₀ (expWeight μ) (-α) p (weightedBesovPartialMul N f g - u) j := by
      conv_lhs => rw [show u = weightedBesovPartialMul N f g +
        -(weightedBesovPartialMul N f g - u) by abel]
      exact (weightedBesovTerm_add_le φ₀ (expWeight μ) (-α) hp.le _ _ j).trans_eq
        (by rw [weightedBesovTerm_neg])
    have hdiff_j : weightedBesovTerm φ₀ (expWeight μ) (-α) p
        (weightedBesovPartialMul N f g - u) j ≤
        K_j * weightedBesovENorm φ₀ (expWeight μ) (-α_mid) p ∞
          (weightedBesovPartialMul N f g - u) := by
      rw [show weightedBesovTerm φ₀ (expWeight μ) (-α) p (weightedBesovPartialMul N f g - u) j =
          K_j * weightedBesovTerm φ₀ (expWeight μ) (-α_mid) p
            (weightedBesovPartialMul N f g - u) j by
        rw [weightedBesovTerm_def, weightedBesovTerm_def, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]; congr 3; ring]
      exact mul_le_mul_right (weightedBesovTerm_le_weightedBesovENorm φ₀ (expWeight μ) (-α_mid)
        p (zero_lt_one.trans_le le_top) _ j) _
    exact htri.trans (add_le_add (hSN_bound N j) hdiff_j)
  · rw [ENNReal.ofReal_mul (mul_nonneg hC_pos.le hMf_nn), ENNReal.ofReal_mul hC_pos.le,
      ENNReal.ofReal_toReal hf_fin, ENNReal.ofReal_toReal hg_fin]

/-- **Weighted $L^2$ bilinear embedding product estimate.**
For `0 < μ_star`, `0 < α ≤ 1`, `0 < κ ≤ 1`, `2 < p.toReal`, `p ≠ ∞`, and `α + d / p.toReal < κ`,
there exists `C > 0` depending only on `(d, μ_star, α, κ, p)` such that for all
`μ, ν ∈ [0, μ_star]` with `0 < μ - ν ≤ 2 * μ_star / p.toReal` and `ν ≤ μ_star * (1 - 2 / p.toReal)`,
setting `ε := (p.toReal / 2) * (μ - ν)`, and for all `f ∈ B^{κ, ν}_{2, ∞}` and
`g ∈ B^{-α, ε}_{p, ∞}`, the dyadic partial products converge weak-* to `weightedBesovMul f g` and
`‖weightedBesovMul f g‖_{B^{-α, μ}_{2, ∞}} ≤ C ‖f‖_{B^{κ, ν}_{2, ∞}} ‖g‖_{B^{-α, ε}_{p, ∞}}`. -/
theorem exists_hasDyadicMulLimit_and_weightedBesovENorm_mul_two_le {d : ℕ} {μ_star α κ : ℝ}
    (hμ_star : 0 < μ_star) (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    {p : ℝ≥0∞} (hp2 : 2 < p.toReal) (hp_top : p ≠ ∞) (hακ : α + (d : ℝ) / p.toReal < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ ν : ℝ},
      μ ∈ Set.Icc (0 : ℝ) μ_star → ν ∈ Set.Icc (0 : ℝ) μ_star →
      0 < μ - ν → μ - ν ≤ 2 * μ_star / p.toReal → ν ≤ μ_star * (1 - 2 / p.toReal) →
      let ε := (p.toReal / 2) * (μ - ν)
      ∀ (f g : 𝓓'R[d]),
        MemWeightedBesov (TestFunction.stdRychkovKernel d) (expWeight ν) κ 2 ∞ f →
        MemWeightedBesov (TestFunction.stdRychkovKernel d) (expWeight ε) (-α) p ∞ g →
        HasDyadicMulLimit f g (weightedBesovMul f g) ∧
          weightedBesovENorm (TestFunction.stdRychkovKernel d) (expWeight μ) (-α) 2 ∞
              (weightedBesovMul f g) ≤
            ENNReal.ofReal C *
              weightedBesovENorm (TestFunction.stdRychkovKernel d) (expWeight ν) κ 2 ∞ f *
              weightedBesovENorm (TestFunction.stdRychkovKernel d) (expWeight ε) (-α) p ∞ g := by
  have hp_pos : 0 < p.toReal := by linarith
  have hp_gt1 : 1 < p := by
    rw [← ENNReal.ofReal_toReal hp_top, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr (by linarith)
  let q_inv : ℝ := (2 : ℝ)⁻¹ - p.toReal⁻¹
  have hq_inv_pos : 0 < q_inv := sub_pos.mpr (inv_strictAnti₀ zero_lt_two hp2)
  set q : ℝ≥0∞ := ENNReal.ofReal q_inv⁻¹
  have hq_top : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_toReal : q.toReal = q_inv⁻¹ := ENNReal.toReal_ofReal (inv_nonneg.mpr hq_inv_pos.le)
  have h2_lt_q_r : 2 < q.toReal := by
    rw [hq_toReal]; exact (lt_inv_comm₀ zero_lt_two hq_inv_pos).mpr
      (by dsimp only [q_inv]; linarith [inv_pos.mpr hp_pos])
  have h2_lt_q : (2 : ℝ≥0∞) < q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hq_inv_pos)).mpr (by rwa [← hq_toReal])
  have htwo_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hinv_two : (2 : ℝ≥0∞).toReal⁻¹ = p.toReal⁻¹ + q.toReal⁻¹ := by
    rw [htwo_toReal, hq_toReal, inv_inv]; dsimp only [q_inv]; ring
  let β : ℝ := κ - (d : ℝ) / p.toReal
  have hαβ : α < β := by dsimp only [β]; linarith
  have hβ1 : β ≤ 1 := by
    have := div_nonneg (Nat.cast_nonneg (α := ℝ) d) hp_pos.le; dsimp only [β]; linarith [hκ1]
  have hβ_pos : 0 < β := by
    rcases eq_or_ne d 0 with rfl | _
    · simpa [β] using hκ0
    · exact hα0.trans hαβ
  have hκ_eq : κ = β + (d : ℝ) * ((2 : ℝ≥0∞).toReal⁻¹ - q.toReal⁻¹) := by
    rw [htwo_toReal, hq_toReal, inv_inv]; dsimp only [β, q_inv]; ring
  obtain ⟨C_emb, hCemb_pos, hemb⟩ := exists_weightedBesovENorm_embed_le
    (TestFunction.isRychkovKernel_stdRychkovKernel d) (by norm_num : (1 : ℝ≥0∞) < 2) h2_lt_q hq_top
    (κ := κ) (κ' := β) (by norm_num; linarith [hβ_pos, hβ1]) hκ_eq hμ_star.le
  obtain ⟨C_bil, hCbil_pos, hbil⟩ := exists_hasDyadicMulLimit_and_weightedBesovENorm_mul_le
    (d := d) hμ_star.le hα0 hα1 hαβ hβ1 (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num)
    hp_gt1 hp_top ((by norm_num : (1 : ℝ≥0∞) < 2).trans h2_lt_q) hq_top hinv_two
  refine ⟨C_bil * C_emb, mul_pos hCbil_pos hCemb_pos,
    fun {μ ν} hμ hν hμν_pos hμν_le hν_le f g hf hg ↦ ?_⟩
  set ε := (p.toReal / 2) * (μ - ν)
  have hε_Icc : ε ∈ Set.Icc (0 : ℝ) μ_star := ⟨by dsimp only [ε]; positivity,
    (mul_le_mul_of_nonneg_left hμν_le (by positivity)).trans_eq (by field_simp [hp_pos.ne'])⟩
  set ν' := (q.toReal / (2 : ℝ≥0∞).toReal) * ν
  have hq_pos : 0 < q.toReal := by linarith
  have hν'_Icc : ν' ∈ Set.Icc (0 : ℝ) μ_star := ⟨by
    dsimp only [ν']; rw [htwo_toReal]; have := hν.1; positivity, by
    dsimp only [ν']; rw [htwo_toReal]
    have hq_rel : (q.toReal / 2) * (1 - 2 / p.toReal) = 1 := by
      rw [show 1 - 2 / p.toReal = 2 / q.toReal by
        rw [div_eq_mul_inv, div_eq_mul_inv, hq_toReal, inv_inv]; dsimp only [q_inv]; ring]
      field_simp [hq_pos.ne']
    exact (mul_le_mul_of_nonneg_left hν_le (by positivity)).trans_eq
      (by rw [mul_left_comm, hq_rel, mul_one])⟩
  have hμ_holder : μ / (2 : ℝ≥0∞).toReal = ε / p.toReal + ν' / q.toReal := by
    dsimp only [ε, ν']; rw [htwo_toReal]; field_simp [hp_pos.ne', hq_pos.ne']; ring
  have hf_emb_le := hemb ν ν' hν.1 hν'_Icc.2 rfl f
  have hf_mem_q : MemWeightedBesov (TestFunction.stdRychkovKernel d) (expWeight ν') β q ∞ f := by
    rw [memWeightedBesov_iff] at hf ⊢
    exact hf_emb_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)
  obtain ⟨hgf_lim, hgf_norm⟩ := hbil hμ hε_Icc hν'_Icc hμ_holder g f hg hf_mem_q
  refine ⟨by rw [weightedBesovMul_comm]; exact hgf_lim.comm, ?_⟩
  rw [weightedBesovMul_comm]
  refine (hgf_norm.trans (mul_le_mul_right hf_emb_le _)).trans_eq ?_
  rw [ENNReal.ofReal_mul hCbil_pos.le]; ring

end BilinearEstimate

end Distribution
end
