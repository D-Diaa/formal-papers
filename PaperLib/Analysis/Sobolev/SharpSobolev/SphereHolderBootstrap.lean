/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SharpSobolev.SphereMoser
public import PaperLib.Analysis.Sobolev.SharpSobolev.SphereVolume
public import TauCeti.Analysis.PDE.Regularity.Hessian.Classical
public import TauCeti.Analysis.PDE.Regularity.Inhomogeneous

import TauCeti.Analysis.PDE.Yamabe.Bubble.Energy
import TauCeti.Analysis.SpecialFunctions.Pow.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Conformal Stereographic Pullback and Local De Giorgi–Schauder Bootstrap on `Sⁿ`

Let `E` be a real inner product space of dimension `n + 1` with `n > 2`, and let
`Sⁿ = sphere (0 : E) 1` carry its canonical analytic round Riemannian metric
(`TauCeti.sphereRoundMetric`). Write `pₙ = 2 n / (n - 2)` (`TauCeti.Yamabe.criticalExponent n`) and
`aₙ = 4 (n - 1) / (n - 2)` (`TauCeti.Yamabe.conformalCoefficient n`).

Suppose `u ∈ SobolevH1 (𝓡 n) (sphere (0 : E) 1)` is a.e. nonnegative (`0 ≤ᵐ toLp u`) and solves
weakly on `Sⁿ` a critical-exponent conformal-type equation

`∫ x, c₀ * toLp u x * toLp φ x dV + aₙ * dirichletForm u φ =
  ∫ x, V x * (toLp u x) ^ (pₙ - 1) * toLp φ x dV`   (`∀ φ ∈ H¹(Sⁿ)`),

where `c₀ : ℝ` is a constant and `V : Sⁿ → ℝ` is continuous and locally Hölder continuous in
equatorial stereographic charts.

This module establishes:

1. **Conformal chart pullback to Euclidean Poisson equations**: around any pole `v ∈ Sⁿ`, reading
   `u` in the equatorial stereographic chart `Φ = equatorialStereoInv v : ℝⁿ → Sⁿ \ {v}` and
   multiplying by the standard Yamabe bubble `U = Yamabe.bubble 1 0` produces a local `H¹` function
   `w = U · (u ∘ Φ)` on every open ball `B(0, R)` (`R > 0`) that weakly solves the constant-
   coefficient Euclidean Poisson equation `-Δw = f_v`, where `f_v = conformalForcing c₀ V v w`.
2. **Brezis–Kato / Moser `L^q` wrapper for signed `c₀ : ℝ`**: `memLp_forall_of_weak_pde_const`
   upgrades `toLp u` to `L^q(Sⁿ)` for every finite `q ≠ ⊤`.
3. **De Giorgi–Nash–Moser `C^{0, α}` regularity + interior Schauder `C²` bootstrap**: on `B(0, 2)`,
   `f_v ∈ L^n(B(0, 2))` (`n > n / 2`), so De Giorgi's inhomogeneous theorem makes the precise
   representative of `w` Hölder continuous on `B(0, 1)`; consequently `f_v` is Hölder continuous on
   `B(0, 1)`, and interior Schauder theory upgrades `w` to a local `C²` classical solution on
   `B(0, 1)` (`exists_contDiffOn_two_conformal_ball`).

Global `C²` and `C^∞` gluing, classical Laplace–Beltrami PDE satisfaction, and Hopf's strong
minimum principle on `Sⁿ` are proved in
`PaperLib.Analysis.Sobolev.SharpSobolev.SphereRegularity`.

## Main declarations

* `TauCeti.Manifold.SobolevH1.exists_conformalChartCLM_ball`: continuous linear conformal
  stereographic `H¹` chart pullback `SobolevH1 (𝓡 n) Sⁿ →L[ℝ] W1p volume ⟨ball 0 R, isOpen_ball⟩ 2`.
* `TauCeti.Manifold.SobolevH1.conformalForcing`,
  `TauCeti.Manifold.SobolevH1.conformalForcing_def`,
  `TauCeti.Manifold.SobolevH1.conformalForcing_apply`,
  `TauCeti.Manifold.SobolevH1.conformalForcing_mul_div_bubble_eq`: Euclidean Poisson right-hand
  side under conformal stereographic pullback and its pointwise change-of-variables identity.
* `TauCeti.Manifold.SobolevH1.memLp_conformalForcing_ball`,
  `TauCeti.Manifold.SobolevH1.energyFormH1_conformalChart_eq_setIntegral`: `L^r(B(0, R))`
  integrability of `conformalForcing` and weak Euclidean Poisson identity `-Δ(T u) = f_v` on
  `B(0, R)`.
* `TauCeti.Manifold.SobolevH1.memLp_forall_of_weak_pde_const`: `L^q` Moser integrability for
  general signed `c₀ : ℝ`.
* `TauCeti.Manifold.SobolevH1.exists_contDiffOn_two_conformal_ball`: local `C²` classical Poisson
  regularity on `B(0, 1)` around any pole `v ∈ Sⁿ`.
* `TauCeti.Manifold.SobolevH1.contMDiff_one_localHolder_sphere`: any `C¹` potential `V : Sⁿ → ℝ`
  satisfies the local stereographic Hölder hypothesis.
-/

public section

noncomputable section

open Bundle Filter Function InnerProductSpace Laplacian MeasureTheory Metric Module Set
open TopologicalSpace TauCeti.MeasureTheory TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold NNReal Topology

namespace TauCeti.Manifold.SobolevH1

/-! ### Hölder continuity helpers on Euclidean balls -/

section HolderHelpers

private theorem holderOnWith_nonneg_rpow {X : Type*} [PseudoMetricSpace X] {s : Set X}
    {g : X → ℝ} {Kg M α : ℝ≥0} {q : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hq : 0 < q)
    (hg0 : ∀ x ∈ s, 0 ≤ g x) (hgM : ∀ x ∈ s, g x ≤ M) (hgH : HolderOnWith Kg α g s) :
    ∃ K' : ℝ≥0, ∃ β : ℝ≥0, 0 < β ∧ β < 1 ∧
      HolderOnWith K' β (fun x ↦ (g x) ^ q) s := by
  rcases lt_or_ge q 1 with hq1 | hq1
  · lift q to ℝ≥0 using hq.le
    have hq_pos : (0 : ℝ≥0) < q := by exact_mod_cast hq
    have hq_lt1 : q < 1 := by exact_mod_cast hq1
    have hβ_pos : 0 < α * q := mul_pos hα hq_pos
    have hβ_lt1 : α * q < 1 := (mul_le_of_le_one_left hq_pos.le hα1).trans_lt hq_lt1
    refine ⟨Kg ^ (q : ℝ), α * q, hβ_pos, hβ_lt1, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    rw [Real.dist_eq, NNReal.coe_mul]
    calc |(g x) ^ (q : ℝ) - (g y) ^ (q : ℝ)|
        ≤ |g x - g y| ^ (q : ℝ) :=
          Real.abs_rpow_sub_rpow_le (hg0 x hx) (hg0 y hy) hq.le hq1.le
      _ ≤ ((Kg : ℝ) * dist x y ^ (α : ℝ)) ^ (q : ℝ) := by
          refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq.le
          simpa only [Real.dist_eq] using hgH.dist_le hx hy
      _ = ((Kg ^ (q : ℝ) : ℝ≥0) : ℝ) * dist x y ^ ((α : ℝ) * (q : ℝ)) := by
          rw [Real.mul_rpow Kg.coe_nonneg (Real.rpow_nonneg dist_nonneg _),
            ← Real.rpow_mul dist_nonneg, NNReal.coe_rpow]
  · set L : ℝ≥0 := ⟨q * (M : ℝ) ^ (q - 1), by positivity⟩
    have hlip : ∀ a ∈ Icc (0 : ℝ) (M : ℝ), ∀ b ∈ Icc (0 : ℝ) (M : ℝ),
        |a ^ q - b ^ q| ≤ (L : ℝ) * |a - b| := by
      have hconv : Convex ℝ (Icc (0 : ℝ) (M : ℝ)) := convex_Icc (0 : ℝ) (M : ℝ)
      have hdiff : ∀ t ∈ Icc (0 : ℝ) (M : ℝ),
          HasDerivWithinAt (fun r : ℝ ↦ r ^ q) (q * t ^ (q - 1)) (Icc (0 : ℝ) (M : ℝ)) t :=
        fun t _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hq1)).hasDerivWithinAt
      have hbound : ∀ t ∈ Icc (0 : ℝ) (M : ℝ), ‖q * t ^ (q - 1)‖₊ ≤ L := fun t ht ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg
          (mul_nonneg hq.le (Real.rpow_nonneg ht.1 _))]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 (by linarith)) hq.le
      have hL := hconv.lipschitzOnWith_of_nnNorm_hasDerivWithin_le hdiff hbound
      intro a ha b hb
      simpa only [Real.dist_eq] using hL.dist_le_mul a ha b hb
    set β : ℝ≥0 := min α (1 / 2)
    have hβ_pos : 0 < β := lt_min hα (by norm_num)
    have hβ_lt1 : β < 1 := (min_le_right α (1 / 2)).trans_lt (by norm_num)
    have hβ_le : β ≤ α := min_le_left _ _
    have hg_bdd : ∀ x ∈ s, ∀ y ∈ s, dist (g x) (g y) ≤ (2 * M : ℝ≥0) := fun x hx y hy ↦ by
      rw [Real.dist_eq]
      have h1 := hg0 x hx; have h2 := hgM x hx; have h3 := hg0 y hy; have h4 := hgM y hy
      push_cast; rw [abs_le]; constructor <;> linarith
    have hg_β : HolderOnWith (Kg * (1 : ℝ≥0) ^ ((α : ℝ) - β) + (2 * M) * (1 : ℝ≥0) ^ (-(β : ℝ)))
        β g s :=
      HolderOnWith.of_le_of_dist_le (fun x hx y hy _ ↦ hgH.dist_le hx hy) hg_bdd hβ_le one_pos
    set Kg' : ℝ≥0 := Kg * (1 : ℝ≥0) ^ ((α : ℝ) - β) + (2 * M) * (1 : ℝ≥0) ^ (-(β : ℝ))
    refine ⟨L * Kg', β, hβ_pos, hβ_lt1, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    rw [Real.dist_eq, NNReal.coe_mul]
    calc |(g x) ^ q - (g y) ^ q|
        ≤ (L : ℝ) * |g x - g y| :=
          hlip (g x) ⟨hg0 x hx, hgM x hx⟩ (g y) ⟨hg0 y hy, hgM y hy⟩
      _ ≤ (L : ℝ) * ((Kg' : ℝ) * dist x y ^ (β : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ L.coe_nonneg
          simpa only [Real.dist_eq] using hg_β.dist_le hx hy
      _ = (L : ℝ) * (Kg' : ℝ) * dist x y ^ (β : ℝ) := by ring

private theorem holderOnWith_mul_real {X : Type*} [PseudoMetricSpace X] {s : Set X}
    {f g : X → ℝ} {Kf Kg Mf Mg β : ℝ≥0}
    (hf : HolderOnWith Kf β f s) (hg : HolderOnWith Kg β g s)
    (hfb : ∀ x ∈ s, |f x| ≤ Mf) (hgb : ∀ x ∈ s, |g x| ≤ Mg) :
    ∃ K : ℝ≥0, HolderOnWith K β (fun x ↦ f x * g x) s :=
  ⟨_, (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holderOnWith_comp₂ hf hg
    (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hfb x hx)
    (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hgb x hx)⟩

private theorem contDiff_holderOnWith_closedBall {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : F → ℝ} (hf : ContDiff ℝ 1 f)
    (x₀ : F) (r : ℝ) (β : ℝ≥0) (hβ1 : β ≤ 1) :
    ∃ K M : ℝ≥0, HolderOnWith K β f (closedBall x₀ r) ∧
      ∀ x ∈ closedBall x₀ r, |f x| ≤ M := by
  have hK : IsCompact (closedBall x₀ (max r 1)) := isCompact_closedBall x₀ (max r 1)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  set N₀ : ℝ≥0 := ⟨max M₀ 0, le_max_right _ _⟩
  set N₁ : ℝ≥0 := ⟨max M₁ 0, le_max_right _ _⟩
  have hsub : closedBall x₀ r ⊆ closedBall x₀ (max r 1) :=
    closedBall_subset_closedBall (le_max_left r 1)
  have hfb : ∀ x ∈ closedBall x₀ (max r 1), |f x| ≤ N₀ := fun x hx ↦ by
    have h := hM₀ x hx
    exact (Real.norm_eq_abs (f x) ▸ h).trans (le_max_left M₀ 0)
  have hdb : ∀ x ∈ closedBall x₀ (max r 1), ‖fderiv ℝ f x‖₊ ≤ N₁ := fun x hx ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hM₁ x hx).trans (le_max_left M₁ 0)
  have hlip : LipschitzOnWith N₁ f (closedBall x₀ (max r 1)) :=
    (convex_closedBall x₀ (max r 1)).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ (hf.differentiable one_ne_zero) x) hdb
  have hbdd2 : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r, dist (f x) (f y) ≤ (2 * N₀ : ℝ≥0) :=
    fun x hx y hy ↦ by
      rw [Real.dist_eq]
      have h1 := hfb x (hsub hx); have h2 := hfb y (hsub hy)
      push_cast; rw [abs_le]
      have h1' := abs_le.1 h1; have h2' := abs_le.1 h2
      constructor <;> linarith
  have hhold : HolderOnWith (N₁ * (1 : ℝ≥0) ^ ((1 : ℝ) - β) + (2 * N₀) * (1 : ℝ≥0) ^ (-(β : ℝ)))
      β f (closedBall x₀ r) :=
    HolderOnWith.of_le_of_dist_le (β := 1) (γ := β)
      (fun x hx y hy _ ↦ by
        rw [NNReal.coe_one, Real.rpow_one]
        exact hlip.dist_le_mul x (hsub hx) y (hsub hy))
      hbdd2 hβ1 one_pos
  exact ⟨_, N₀, hhold, fun x hx ↦ hfb x (hsub hx)⟩

end HolderHelpers

/-! ### Conformal `H¹` chart map and Euclidean Poisson pullback -/

/-- Abstract precomposition in `L^q` (`q > 0`) under a pushforward bound `μ.map Φ ≤ C • ν`. -/
private theorem memLp_comp_of_map_le_smul_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {Φ : α → β} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hΦ : Measurable Φ) (hmap : μ.map Φ ≤ C • ν) {q : ℝ} (hq0 : 0 < q) {f : β → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) ν) :
    MemLp (fun y ↦ f (Φ y)) (ENNReal.ofReal q) μ := by
  have hqp : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hfm : AEStronglyMeasurable (fun y ↦ f (Φ y)) μ :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (QuasiMeasurePreserving.of_map_le_smul hΦ hmap)
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp ENNReal.ofReal_ne_top hfm,
    ENNReal.toReal_ofReal hq0.le]
  have hlint_map : (∫⁻ y, ‖f (Φ y)‖ₑ ^ q ∂μ) ≤ C * ∫⁻ x, ‖f x‖ₑ ^ q ∂ν := by
    have hm_rpow : AEMeasurable (fun x ↦ ‖f x‖ₑ ^ q) (μ.map Φ) :=
      ((hf.aestronglyMeasurable.eNorm.pow_const q).mono_ac
        (QuasiMeasurePreserving.of_map_le_smul hΦ hmap).absolutelyContinuous)
    calc ∫⁻ y, ‖f (Φ y)‖ₑ ^ q ∂μ
        = ∫⁻ x, ‖f x‖ₑ ^ q ∂(μ.map Φ) := (lintegral_map' hm_rpow hΦ.aemeasurable).symm
      _ ≤ ∫⁻ x, ‖f x‖ₑ ^ q ∂(C • ν) := lintegral_mono' hmap le_rfl
      _ = C * ∫⁻ x, ‖f x‖ₑ ^ q ∂ν := lintegral_smul_measure _ _
  have hlint_nu : ∫⁻ x, ‖f x‖ₑ ^ q ∂ν < ⊤ := by
    have h2 : eLpNorm f (ENNReal.ofReal q) ν < ⊤ := hf
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le] at h2
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hq0)).1 h2
  exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hq0)).2
    (hlint_map.trans_lt (ENNReal.mul_lt_top hC.lt_top hlint_nu))

section ConformalChart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-- Pushforward bound for Lebesgue measure on `ball 0 R` under `equatorialStereoInv v`. -/
private theorem map_restrict_ball_equatorialStereoInv_le (hn : 0 < n) (v : sphere (0 : E) 1)
    (R : ℝ) :
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R)).map
      (equatorialStereoInv v) ≤
      ENNReal.ofReal (((2 / (1 + max R 0 ^ 2)) ^ n)⁻¹) •
        riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  have hΦ_meas : Measurable (equatorialStereoInv (n := n) v) :=
    (contMDiff_equatorialStereoInv (m := 0) v).continuous.measurable
  have hm₀ : 0 < (2 / (1 + max R 0 ^ 2)) ^ n := by positivity
  rw [Measure.le_iff]; intro s hs
  rw [Measure.map_apply hΦ_meas hs, smul_apply, smul_eq_mul,
    ← lintegral_indicator_one hs, ← lintegral_indicator_one (hΦ_meas hs),
    lintegral_comp_equatorialStereoInv hn v]
  refine (?_ : _ ≤ ENNReal.ofReal (((2 / (1 + max R 0 ^ 2)) ^ n)⁻¹) *
      ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ n) *
          s.indicator 1 (equatorialStereoInv v y)).trans
    (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' isOpen_ball.measurableSet fun y hy ↦ ?_
  have hyR : ‖y‖ ≤ max R 0 := (mem_ball_zero_iff.1 hy).le.trans (le_max_left R 0)
  have h1 : 1 + ‖y‖ ^ 2 ≤ 1 + max R 0 ^ 2 :=
    add_le_add_right (pow_le_pow_left₀ (norm_nonneg y) hyR 2) 1
  have hmul : 1 ≤ ((2 / (1 + max R 0 ^ 2)) ^ n)⁻¹ * (2 / (1 + ‖y‖ ^ 2)) ^ n := by
    rw [inv_mul_eq_div, one_le_div hm₀]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left zero_le_two (by positivity) h1) n
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hm₀.le)]
  by_cases hys : equatorialStereoInv v y ∈ s
  · simp only [Set.indicator, Set.mem_preimage, hys, ite_true, Pi.one_apply, mul_one]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hmul
  · simp [Set.indicator, Set.mem_preimage, hys]

/-- Pullback of `L^q(Sⁿ)` to `L^q(B(0, R))` along `equatorialStereoInv v`. -/
private theorem memLp_comp_equatorialStereoInv_ball (hn : 0 < n) (v : sphere (0 : E) 1)
    {R : ℝ} {q : ℝ} (hq : 1 ≤ q) {f : sphere (0 : E) 1 → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) (riemannianVolume (𝓡 n) (sphere (0 : E) 1))) :
    MemLp (fun y ↦ f (equatorialStereoInv v y)) (ENNReal.ofReal q)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R)) :=
  memLp_comp_of_map_le_smul_real ENNReal.ofReal_ne_top
    (contMDiff_equatorialStereoInv (m := 0) v).continuous.measurable
    (map_restrict_ball_equatorialStereoInv_le hn v R) (by linarith) hf

private instance instIsManifoldOneSphere : IsManifold (𝓡 n) 1 (sphere (0 : E) 1) :=
  IsManifold.of_le (n := ω) (by simp)

private instance instIsManifoldTopSphere : IsManifold (𝓡 n) ∞ (sphere (0 : E) 1) :=
  IsManifold.of_le (n := ω) (by simp)

/-- Bounded multiplication by `Yamabe.bubble 1 0` on `L²(ball 0 R)`. -/
private theorem exists_mul_bubble_clm_ball (n : ℕ) (R : ℝ) :
    ∃ M_U : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R)) →L[ℝ]
        Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R)),
      ∀ f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R)),
        M_U f =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
          fun y ↦ Yamabe.bubble 1 0 y * f y := by
  have hU_smooth : ContDiff ℝ ∞ (Yamabe.bubble (E := EuclideanSpace ℝ (Fin n)) 1 0) :=
    Yamabe.contDiff_bubble 1 0
  obtain ⟨MU, hMU⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_bound_of_continuousOn
      hU_smooth.continuous.continuousOn
  have hM_U0 : 0 ≤ max MU 0 := le_max_right _ _
  have hU_le : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R,
      |Yamabe.bubble 1 0 y| ≤ max MU 0 := fun y hy ↦
    (Real.norm_eq_abs (Yamabe.bubble 1 0 y) ▸ hMU y (ball_subset_closedBall hy)).trans
      (le_max_left MU 0)
  have hmul_mem (f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R))) :
      MemLp (fun y ↦ Yamabe.bubble 1 0 y * f y) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R)) :=
    MemLp.of_le_mul (Lp.memLp f)
      (hU_smooth.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      ((ae_restrict_mem isOpen_ball.measurableSet).mono fun y hy ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hU_le y hy) (norm_nonneg _))
  let L_lin : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R)) →ₗ[ℝ]
      Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R)) :=
    { toFun f := (hmul_mem f).toLp (fun y ↦ Yamabe.bubble 1 0 y * f y)
      map_add' f g := Lp.ext <| by
        filter_upwards [(hmul_mem (f + g)).coeFn_toLp,
          Lp.coeFn_add ((hmul_mem f).toLp _) ((hmul_mem g).toLp _),
          (hmul_mem f).coeFn_toLp, (hmul_mem g).coeFn_toLp, Lp.coeFn_add f g]
          with y hfg hadd hf hg hfg_add
        rw [hfg, hadd, Pi.add_apply, hf, hg, hfg_add, Pi.add_apply, mul_add]
      map_smul' c f := Lp.ext <| by
        filter_upwards [(hmul_mem (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((hmul_mem f).toLp _),
          (hmul_mem f).coeFn_toLp, Lp.coeFn_smul c f] with y hcf hsmul hf hcf_smul
        change (hmul_mem (c • f)).toLp _ y = (c • (hmul_mem f).toLp _) y
        rw [hcf, hsmul, Pi.smul_apply, hf, hcf_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_left_comm] }
  have hnorm (f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R))) :
      ‖L_lin f‖ ≤ max MU 0 * ‖f‖ := by
    have hle : ‖L_lin f‖ ≤ ‖max MU 0 • f‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [(hmul_mem f).coeFn_toLp, Lp.coeFn_smul (max MU 0) f,
        ae_restrict_mem isOpen_ball.measurableSet] with y h1 h2 hy
      change ‖(hmul_mem f).toLp _ y‖ ≤ _
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Real.norm_eq_abs,
        Real.norm_of_nonneg hM_U0]
      exact mul_le_mul_of_nonneg_right (hU_le y hy) (norm_nonneg _)
    simpa only [norm_smul, Real.norm_of_nonneg hM_U0] using hle
  exact ⟨L_lin.mkContinuous (max MU 0) hnorm, fun f ↦ (hmul_mem f).coeFn_toLp⟩

/-- Bounded operator `L²(Sⁿ) → L²(ball 0 R)` sending `g ↦ U · (g ∘ Φ)`. -/
private theorem exists_conformalL2Pullback_ball (hn : 0 < n) (v : sphere (0 : E) 1) (R : ℝ) :
    ∃ P : Lp ℝ 2 (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) →L[ℝ]
        Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R)),
      ∀ {g : Lp ℝ 2 (riemannianVolume (𝓡 n) (sphere (0 : E) 1))} {G : sphere (0 : E) 1 → ℝ},
        g =ᵐ[riemannianVolume (𝓡 n) (sphere (0 : E) 1)] G →
          P g =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
            fun y ↦ Yamabe.bubble 1 0 y * G (equatorialStereoInv v y) := by
  have hΦ_meas : Measurable (equatorialStereoInv (n := n) v) :=
    (contMDiff_equatorialStereoInv (m := 0) v).continuous.measurable
  have hmap := map_restrict_ball_equatorialStereoInv_le hn v R
  obtain ⟨M_U, hM_U⟩ := exists_mul_bubble_clm_ball n R
  refine ⟨M_U.comp (Lp.compOfMapLeSmul ℝ hΦ_meas ENNReal.ofReal_ne_top hmap), fun {g G} hg ↦ ?_⟩
  filter_upwards [hM_U (Lp.compOfMapLeSmul ℝ hΦ_meas ENNReal.ofReal_ne_top hmap g),
    Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) hΦ_meas ENNReal.ofReal_ne_top hmap g,
    (QuasiMeasurePreserving.of_map_le_smul hΦ_meas hmap).ae_eq_comp hg] with y h1 h2 h3
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply] at h1 h2 h3 ⊢
  rw [h1, h2, h3]

/-- Smooth conformal pullback `u ↦ U · (u ∘ Φ)` as an element of
`W^{1,2}(⟨ball 0 R, isOpen_ball⟩)` with explicit `H¹` norm control. -/
private theorem exists_w1p_conformalSmooth_ball (hn : 2 < n) (v : sphere (0 : E) 1) (R : ℝ)
    (u : C^∞⟮𝓡 n, sphere (0 : E) 1; ℝ⟯) :
    ∃ W : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⟨ball 0 R, isOpen_ball⟩ 2,
      W1p.value W =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
          (fun y ↦ Yamabe.bubble 1 0 y * u (equatorialStereoInv v y)) ∧
        W1p.gradient W =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
          ∇ (fun y ↦ Yamabe.bubble 1 0 y * u (equatorialStereoInv v y)) ∧
        ‖W1p.gradient W‖ ≤ Real.sqrt (max 1 ((n : ℝ) * (n - 2) / 4)) * ‖ofSmooth u‖ := by
  have hU_smooth : ContDiff ℝ ∞ (Yamabe.bubble (E := EuclideanSpace ℝ (Fin n)) 1 0) :=
    Yamabe.contDiff_bubble 1 0
  have hu_mdiff : ContMDiff (𝓡 n) 𝓘(ℝ) 1 u := u.contMDiff.of_le (by simp)
  have hw_c1 : ContDiff ℝ 1
      (fun y : EuclideanSpace ℝ (Fin n) ↦ Yamabe.bubble 1 0 y * u (equatorialStereoInv v y)) :=
    (hU_smooth.of_le (by simp)).mul (hu_mdiff.comp (contMDiff_equatorialStereoInv v)).contDiff
  obtain ⟨W, hWv, hWg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (Omega := (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n)))) (p := 2)
    isOpen_univ hw_c1.contDiffOn (isCompact_closedBall 0 R) ball_subset_closedBall (subset_univ _)
  refine ⟨W, hWv, hWg, ?_⟩
  have hnorm_sq : ‖W1p.gradient W‖ ^ 2 =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖fderiv ℝ (fun z ↦ Yamabe.bubble 1 0 z * u (equatorialStereoInv v z)) y‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (hWg.mono fun y hy ↦ by
      dsimp only
      rw [hy, norm_gradient_eq_norm_fderiv])
  have hint_global : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖fderiv ℝ (fun z ↦ Yamabe.bubble 1 0 z * u (equatorialStereoInv v z)) y‖ ^ 2) := by
    obtain ⟨Mu, hMu⟩ := isCompact_univ.exists_bound_of_continuousOn (map_continuous u).continuousOn
    have hint_grad : Integrable (fun x ↦ ‖Manifold.mgradient (𝓡 n) u x‖ ^ 2)
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
      (Manifold.continuous_norm_sq_mgradient hu_mdiff).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← map_withDensity_equatorialStereoInv (by omega) v] at hint_grad
    have hint_term1 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        Yamabe.bubble 1 0 y ^ 2 * ‖fderiv ℝ (u ∘ equatorialStereoInv v) y‖ ^ 2) := by
      refine ((integrable_withDensity_iff
        (ENNReal.continuous_ofReal.measurable.comp
          ((continuous_const.div (continuous_const.add (continuous_norm.pow 2))
            fun y ↦ ne_of_gt (by positivity : 0 < 1 + ‖y‖ ^ 2)).pow n).measurable)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp
          ((measurableEmbedding_equatorialStereoInv (n := n) v).integrable_map_iff.mp
            hint_grad)).congr (Filter.Eventually.of_forall fun y ↦ ?_)
      have hlam : 0 < 2 / (1 + ‖y‖ ^ 2) := by positivity
      dsimp only [Function.comp_apply, Pi.pow_apply, Pi.div_apply, Pi.add_apply]
      rw [ENNReal.toReal_ofReal (pow_nonneg hlam.le n),
        norm_mgradient_equatorialStereoInv_sq v (hu_mdiff.mdifferentiable one_ne_zero _),
        mul_comm (_ * _) ((2 / (1 + ‖y‖ ^ 2)) ^ n), ← mul_assoc]
      congr 1
      have hsq := Yamabe.bubble_sq (E := EuclideanSpace ℝ (Fin n))
        (by rw [finrank_euclideanSpace_fin]; omega) zero_le_one (0 : EuclideanSpace ℝ (Fin n)) y
      rw [finrank_euclideanSpace_fin] at hsq; simp only [mul_one, one_pow, sub_zero] at hsq
      rw [hsq, zpow_neg, zpow_two, ← sq,
        show (2 / (1 + ‖y‖ ^ 2)) ^ n =
          (2 / (1 + ‖y‖ ^ 2)) ^ (n - 2) * (2 / (1 + ‖y‖ ^ 2)) ^ 2 by
            rw [← pow_add, Nat.sub_add_cancel (by omega)],
        mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hlam.ne'), mul_one]
    have hint_term2 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        ‖fderiv ℝ (Yamabe.bubble (E := EuclideanSpace ℝ (Fin n)) 1 0) y‖ ^ 2) := by
      simpa [finrank_euclideanSpace_fin] using
        Yamabe.integrable_norm_fderiv_bubble_sq (volume : Measure (EuclideanSpace ℝ (Fin n)))
          (by rw [finrank_euclideanSpace_fin]; exact hn) one_pos (0 : EuclideanSpace ℝ (Fin n))
    refine (((hint_term1.const_mul 2).add
        ((hint_term2.const_mul ((max Mu 0) ^ 2)).const_mul 2))).mono'
      ((hw_c1.continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hfd : fderiv ℝ (fun z ↦ Yamabe.bubble 1 0 z * u (equatorialStereoInv v z)) y =
        Yamabe.bubble 1 0 y • fderiv ℝ (u ∘ equatorialStereoInv v) y +
          u (equatorialStereoInv v y) •
            fderiv ℝ (Yamabe.bubble (E := EuclideanSpace ℝ (Fin n)) 1 0) y :=
      fderiv_mul ((hU_smooth.of_le (m := 1) (by simp)).differentiable one_ne_zero y)
        (((hu_mdiff.comp (contMDiff_equatorialStereoInv v)).contDiff).differentiable one_ne_zero y)
    have htri : ‖fderiv ℝ (fun z ↦ Yamabe.bubble 1 0 z * u (equatorialStereoInv v z)) y‖ ≤
        Yamabe.bubble 1 0 y * ‖fderiv ℝ (u ∘ equatorialStereoInv v) y‖ +
          max Mu 0 * ‖fderiv ℝ (Yamabe.bubble (E := EuclideanSpace ℝ (Fin n)) 1 0) y‖ := by
      rw [hfd]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (Yamabe.bubble_pos one_pos 0 y).le]
      · rw [norm_smul, Real.norm_eq_abs]
        have h1 := hMu (equatorialStereoInv v y) (mem_univ _)
        exact mul_le_mul_of_nonneg_right
          ((Real.norm_eq_abs (u (equatorialStereoInv v y)) ▸ h1).trans (le_max_left Mu 0))
          (norm_nonneg _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (Yamabe.bubble 1 0 y * ‖fderiv ℝ (u ∘ equatorialStereoInv v) y‖ -
      max Mu 0 * ‖fderiv ℝ (Yamabe.bubble (E := EuclideanSpace ℝ (Fin n)) 1 0) y‖)]
  have hK₁0 : 0 ≤ max (1 : ℝ) ((n : ℝ) * (n - 2) / 4) := le_max_of_le_left zero_le_one
  have hsq_le : ‖W1p.gradient W‖ ^ 2 ≤
      max (1 : ℝ) ((n : ℝ) * (n - 2) / 4) * ‖ofSmooth u‖ ^ 2 := by
    calc ‖W1p.gradient W‖ ^ 2
        = ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R,
            ‖fderiv ℝ (fun z ↦ Yamabe.bubble 1 0 z * u (equatorialStereoInv v z)) y‖ ^ 2 := hnorm_sq
      _ ≤ ∫ y, ‖fderiv ℝ (fun z ↦ Yamabe.bubble 1 0 z * u (equatorialStereoInv v z)) y‖ ^ 2 :=
          setIntegral_le_integral hint_global (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      _ = ∫ x, (‖Manifold.mgradient (𝓡 n) u x‖ ^ 2 + ((n : ℝ) * (n - 2) / 4) * u x ^ 2)
            ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) :=
          integral_norm_fderiv_bubble_mul_sq_eq hn v hu_mdiff
      _ ≤ max (1 : ℝ) ((n : ℝ) * (n - 2) / 4) * ‖ofSmooth u‖ ^ 2 := by
          rw [norm_ofSmooth_sq]
          have hi1 : Integrable (fun x ↦ ‖Manifold.mgradient (𝓡 n) u x‖ ^ 2)
              (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
            (Manifold.continuous_norm_sq_mgradient hu_mdiff).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hi2 : Integrable (fun x ↦ u x ^ 2)
              (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
            ((map_continuous u).pow 2).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          rw [integral_add hi1 (hi2.const_mul _), integral_const_mul, mul_add]
          have h1 : ∫ x, ‖Manifold.mgradient (𝓡 n) u x‖ ^ 2
                ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) ≤
              max (1 : ℝ) ((n : ℝ) * (n - 2) / 4) *
                ∫ x, ‖Manifold.mgradient (𝓡 n) u x‖ ^ 2
                  ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) :=
            le_mul_of_one_le_left (integral_nonneg fun _ ↦ sq_nonneg _) (le_max_left _ _)
          have h2 : ((n : ℝ) * (n - 2) / 4) *
                ∫ x, u x ^ 2 ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) ≤
              max (1 : ℝ) ((n : ℝ) * (n - 2) / 4) *
                ∫ x, u x ^ 2 ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (integral_nonneg fun _ ↦ sq_nonneg _)
          linarith
  have hrhs_sq : max (1 : ℝ) ((n : ℝ) * (n - 2) / 4) * ‖ofSmooth u‖ ^ 2 =
      (Real.sqrt (max 1 ((n : ℝ) * (n - 2) / 4)) * ‖ofSmooth u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK₁0]
  rw [hrhs_sq] at hsq_le
  exact le_of_sq_le_sq hsq_le (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- **Conformal stereographic `H¹` chart pullback on coordinate balls.**
For `n > 2`, any pole `v ∈ Sⁿ`, and any radius `R : ℝ`, reading `u ∈ H¹(Sⁿ)` in the equatorial
stereographic chart `Φ_v = equatorialStereoInv v` and multiplying by the unit Yamabe bubble
`U = Yamabe.bubble 1 0` defines a continuous linear map
`T : SobolevH1 (𝓡 n) (sphere (0 : E) 1) →L[ℝ] W1p volume ⟨ball 0 R, isOpen_ball⟩ 2` sending smooth
functions `u` to `U · (u ∘ Φ_v)` in value and weak gradient, and general `u ∈ H¹(Sⁿ)` to
`U · (toLp u ∘ Φ_v)` in `L²(B(0, R))`. -/
theorem exists_conformalChartCLM_ball (hn : 2 < n) (v : sphere (0 : E) 1) (R : ℝ) :
    ∃ T : SobolevH1 (𝓡 n) (sphere (0 : E) 1) →L[ℝ]
        W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⟨ball 0 R, isOpen_ball⟩ 2,
      (∀ u : C^∞⟮𝓡 n, sphere (0 : E) 1; ℝ⟯,
        W1p.value (T (ofSmooth u)) =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
            (fun y ↦ Yamabe.bubble 1 0 y * u (equatorialStereoInv v y)) ∧
          W1p.gradient (T (ofSmooth u)) =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
            ∇ (fun y ↦ Yamabe.bubble 1 0 y * u (equatorialStereoInv v y))) ∧
      (∀ u : SobolevH1 (𝓡 n) (sphere (0 : E) 1),
        W1p.value (T u) =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
          fun y ↦ Yamabe.bubble 1 0 y * toLp u (equatorialStereoInv v y)) := by
  obtain ⟨P, hP⟩ := exists_conformalL2Pullback_ball (n := n) (by omega) v R
  choose T₀ hT₀v hT₀g hT₀_grad using exists_w1p_conformalSmooth_ball hn v R
  have hval (u : C^∞⟮𝓡 n, sphere (0 : E) 1; ℝ⟯) : W1p.value (T₀ u) = P (toLp (ofSmooth u)) :=
    Lp.ext ((hT₀v u).trans (hP (toLp_ofSmooth_ae_eq u)).symm)
  have hbound (u : C^∞⟮𝓡 n, sphere (0 : E) 1; ℝ⟯) :
      ‖T₀ u‖ ≤ (‖P‖ + Real.sqrt (max 1 ((n : ℝ) * (n - 2) / 4))) * ‖ofSmooth u‖ := by
    calc ‖T₀ u‖ ≤ ‖W1p.value (T₀ u)‖ + ‖W1p.gradient (T₀ u)‖ :=
          W1p.norm_le_norm_value_add_norm_gradient _
      _ ≤ ‖P‖ * ‖ofSmooth u‖ + Real.sqrt (max 1 ((n : ℝ) * (n - 2) / 4)) * ‖ofSmooth u‖ := by
          refine add_le_add ?_ (hT₀_grad u)
          rw [hval]
          exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_toLp_le _) (norm_nonneg P))
      _ = _ := by ring
  let T₁ : PreSobolevH1 (𝓡 n) (sphere (0 : E) 1) →ₗ[ℝ]
      W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⟨ball 0 R, isOpen_ball⟩ 2 :=
    { toFun s := T₀ (PreSobolevH1.ofPreSobolevH1 s)
      map_add' s₁ s₂ := W1p.ext_value <| by
        simp only [← W1p.valueL_apply, map_add]
        simp only [W1p.valueL_apply, hval, map_add]
      map_smul' c s := W1p.ext_value <| by
        simp only [← W1p.valueL_apply, map_smul]
        simp only [W1p.valueL_apply, hval, map_smul, RingHom.id_apply] }
  have hT₁u (u : C^∞⟮𝓡 n, sphere (0 : E) 1; ℝ⟯) : T₁ (PreSobolevH1.toPreSobolevH1 u) = T₀ u := by
    simp only [T₁, LinearMap.coe_mk, AddHom.coe_mk, PreSobolevH1.ofPreSobolevH1_toPreSobolevH1]
  have hT₁ (s : PreSobolevH1 (𝓡 n) (sphere (0 : E) 1)) :
      ‖T₁ s‖ ≤ (‖P‖ + Real.sqrt (max 1 ((n : ℝ) * (n - 2) / 4))) * ‖s‖ := by
    obtain ⟨u, rfl⟩ := PreSobolevH1.toPreSobolevH1.surjective s
    have h := hbound u
    rwa [ofSmooth_apply, UniformSpace.Completion.norm_coe, ← hT₁u] at h
  let T := (T₁.mkContinuous (‖P‖ + Real.sqrt (max 1 ((n : ℝ) * (n - 2) / 4))) hT₁).fromCompletion
  have hTu (u : C^∞⟮𝓡 n, sphere (0 : E) 1; ℝ⟯) : T (ofSmooth u) = T₀ u := by
    rw [ofSmooth_apply, ContinuousLinearMap.fromCompletion_apply_coe,
      LinearMap.mkContinuous_apply, hT₁u]
  have hTP : W1p.valueL.comp T = P.comp toLp := by
    ext1 w
    induction w using induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | h u =>
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, W1p.valueL_apply,
        hTu, hval]
  refine ⟨T, fun u ↦ ?_, fun w ↦ ?_⟩
  · rw [hTu]; exact ⟨hT₀v u, hT₀g u⟩
  · have h := congr($hTP w)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, W1p.valueL_apply] at h
    rw [h]
    exact hP (Filter.EventuallyEq.refl _ _)

/-! ### Conformal Weak-Poisson Identity on `B(0, R)` -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Conformal Euclidean Poisson right-hand side on `ℝⁿ` associated to the sphere equation
`∫ c₀ u φ dV + aₙ D(u, φ) = ∫ V u^(pₙ - 1) φ dV`: for `w = U · (u ∘ Φ)`, the critical power
`U^{pₙ - (pₙ - 1) - 1} = U^0 = 1` cancels completely, leaving `(max w 0)^{pₙ - 1}`. -/
def conformalForcing (c₀ : ℝ) (V : sphere (0 : E) 1 → ℝ) (v : sphere (0 : E) 1)
    (w_fn : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Yamabe.conformalCoefficient n)⁻¹ * V (equatorialStereoInv v y) *
      (max (w_fn y) 0) ^ (Yamabe.criticalExponent n - 1) +
    (((n : ℝ) * (n - 2) / 4) - (Yamabe.conformalCoefficient n)⁻¹ * c₀) *
      (2 / (1 + ‖y‖ ^ 2)) ^ 2 * w_fn y

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem conformalForcing_def (c₀ : ℝ) (V : sphere (0 : E) 1 → ℝ) (v : sphere (0 : E) 1)
    (w_fn : EuclideanSpace ℝ (Fin n) → ℝ) :
    conformalForcing c₀ V v w_fn = fun y ↦
      (Yamabe.conformalCoefficient n)⁻¹ * V (equatorialStereoInv v y) *
          (max (w_fn y) 0) ^ (Yamabe.criticalExponent n - 1) +
        (((n : ℝ) * (n - 2) / 4) - (Yamabe.conformalCoefficient n)⁻¹ * c₀) *
          (2 / (1 + ‖y‖ ^ 2)) ^ 2 * w_fn y :=
  (rfl)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp, grind =]
theorem conformalForcing_apply (c₀ : ℝ) (V : sphere (0 : E) 1 → ℝ) (v : sphere (0 : E) 1)
    (w_fn : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    conformalForcing c₀ V v w_fn y =
      (Yamabe.conformalCoefficient n)⁻¹ * V (equatorialStereoInv v y) *
          (max (w_fn y) 0) ^ (Yamabe.criticalExponent n - 1) +
        (((n : ℝ) * (n - 2) / 4) - (Yamabe.conformalCoefficient n)⁻¹ * c₀) *
          (2 / (1 + ‖y‖ ^ 2)) ^ 2 * w_fn y :=
  (rfl)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise algebraic identity relating the sphere PDE integrand to `conformalForcing`. -/
theorem conformalForcing_mul_div_bubble_eq (hn : 2 < n) (c₀ : ℝ)
    (V : sphere (0 : E) 1 → ℝ) (v : sphere (0 : E) 1) {u_val : ℝ} (hu0 : 0 ≤ u_val)
    (y : EuclideanSpace ℝ (Fin n)) (φ_y : ℝ) :
    let U_y := Yamabe.bubble (E := EuclideanSpace ℝ (Fin n)) 1 0 y
    conformalForcing c₀ V v (fun _ ↦ U_y * u_val) y * φ_y =
      (2 / (1 + ‖y‖ ^ 2)) ^ n *
        ((Yamabe.conformalCoefficient n)⁻¹ *
          (V (equatorialStereoInv v y) * u_val ^ (Yamabe.criticalExponent n - 1) - c₀ * u_val) +
          ((n : ℝ) * (n - 2) / 4) * u_val) *
        (φ_y / U_y) := by
  intro U_y
  set p := Yamabe.criticalExponent n
  have hUpos : 0 < U_y := Yamabe.bubble_pos one_pos 0 y
  have hUne : U_y ≠ 0 := hUpos.ne'
  have hUp : U_y ^ p = (2 / (1 + ‖y‖ ^ 2)) ^ n := by
    simpa [finrank_euclideanSpace_fin, U_y, p] using
      Yamabe.bubble_rpow_criticalExponent (E := EuclideanSpace ℝ (Fin n))
        (by rw [finrank_euclideanSpace_fin]; omega) one_pos (0 : EuclideanSpace ℝ (Fin n)) y
  have hU2 : U_y ^ 2 * (2 / (1 + ‖y‖ ^ 2)) ^ 2 = (2 / (1 + ‖y‖ ^ 2)) ^ n := by
    have hsq := Yamabe.bubble_sq (E := EuclideanSpace ℝ (Fin n))
      (by rw [finrank_euclideanSpace_fin]; omega) zero_le_one (0 : EuclideanSpace ℝ (Fin n)) y
    rw [finrank_euclideanSpace_fin] at hsq; simp only [mul_one, one_pow, sub_zero] at hsq
    change Yamabe.bubble 1 0 y ^ 2 * _ = _
    rw [hsq, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hw0 : 0 ≤ U_y * u_val := mul_nonneg hUpos.le hu0
  have hUp_split : U_y ^ (p - 1) * U_y = (2 / (1 + ‖y‖ ^ 2)) ^ n := by
    rw [← hUp, ← Real.rpow_add_one hUne (p - 1)]; congr 1; ring
  rw [conformalForcing_apply]
  change ((Yamabe.conformalCoefficient n)⁻¹ * V (equatorialStereoInv v y) *
      (max (U_y * u_val) 0) ^ (p - 1) +
    (((n : ℝ) * (n - 2) / 4) - (Yamabe.conformalCoefficient n)⁻¹ * c₀) *
      (2 / (1 + ‖y‖ ^ 2)) ^ 2 * (U_y * u_val)) * φ_y = _
  rw [max_eq_left hw0, Real.mul_rpow hUpos.le hu0]
  have h1 : U_y ^ (p - 1) = (2 / (1 + ‖y‖ ^ 2)) ^ n / U_y := eq_div_of_mul_eq hUne hUp_split
  have h2 : (2 / (1 + ‖y‖ ^ 2)) ^ 2 * U_y = (2 / (1 + ‖y‖ ^ 2)) ^ n / U_y := by
    refine eq_div_of_mul_eq hUne ?_
    calc (2 / (1 + ‖y‖ ^ 2)) ^ 2 * U_y * U_y
        = U_y ^ 2 * (2 / (1 + ‖y‖ ^ 2)) ^ 2 := by ring
      _ = (2 / (1 + ‖y‖ ^ 2)) ^ n := hU2
  rw [h1, show ((n : ℝ) * (n - 2) / 4 - (Yamabe.conformalCoefficient n)⁻¹ * c₀) *
      (2 / (1 + ‖y‖ ^ 2)) ^ 2 * (U_y * u_val) =
      ((n : ℝ) * (n - 2) / 4 - (Yamabe.conformalCoefficient n)⁻¹ * c₀) *
      ((2 / (1 + ‖y‖ ^ 2)) ^ 2 * U_y) * u_val by ring, h2]
  ring

/-- Conformal weak-Laplacian identity extended by `H¹(Sⁿ)` continuity from smooth functions to
arbitrary `u ∈ H¹(Sⁿ)`: for every test function `ψ ∈ 𝓓(⟨ball 0 R, isOpen_ball⟩, ℝ)` with
`φ_S = ofSmooth ⟨stereoPullbackDivBubble v ψ, ...⟩`,
`energyFormH1 1 0 0 (T u) (ofTestFunctionₗ ψ) = D(u, φ_S) + (n(n-2)/4) ∫ (toLp u) φ_S dV`. -/
private theorem energyFormH1_conformalChart_ofTestFunction (hn : 2 < n) (v : sphere (0 : E) 1)
    (R : ℝ)
    (T : SobolevH1 (𝓡 n) (sphere (0 : E) 1) →L[ℝ]
      W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⟨ball 0 R, isOpen_ball⟩ 2)
    (hTsmooth : ∀ u : C^∞⟮𝓡 n, sphere (0 : E) 1; ℝ⟯,
      W1p.value (T (ofSmooth u)) =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
          (fun y ↦ Yamabe.bubble 1 0 y * u (equatorialStereoInv v y)) ∧
        W1p.gradient (T (ofSmooth u)) =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
          ∇ (fun y ↦ Yamabe.bubble 1 0 y * u (equatorialStereoInv v y)))
    (u : SobolevH1 (𝓡 n) (sphere (0 : E) 1))
    (ψ : 𝓓((⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    let φ_sm : C^∞⟮𝓡 n, sphere (0 : E) 1; ℝ⟯ :=
      ⟨stereoPullbackDivBubble v ψ,
        contMDiff_stereoPullbackDivBubble v ψ.contDiff ψ.hasCompactSupport⟩
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 (T u)
        (W1p.ofTestFunctionₗ volume ⟨ball 0 R, isOpen_ball⟩ 2 ψ) =
      dirichletForm u (ofSmooth φ_sm) +
        ((n : ℝ) * (n - 2) / 4) *
          ∫ x, toLp u x * φ_sm x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  intro φ_sm
  let B_R : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 R, isOpen_ball⟩
  have hclosed : IsClosed {w : SobolevH1 (𝓡 n) (sphere (0 : E) 1) |
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 (T w)
          (W1p.ofTestFunctionₗ volume B_R 2 ψ) =
        dirichletForm w (ofSmooth φ_sm) +
          ((n : ℝ) * (n - 2) / 4) * ⟪toLp w, toLp (ofSmooth φ_sm)⟫_ℝ} := by
    have hc1 : Continuous (fun w : SobolevH1 (𝓡 n) (sphere (0 : E) 1) ↦
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 (T w)
          (W1p.ofTestFunctionₗ volume B_R 2 ψ)) := by
      simp_rw [energyFormH1_one_zero_zero_eq_inner (ι := Fin n), ← W1p.gradientL_apply]
      fun_prop
    have hc2 : Continuous (fun w : SobolevH1 (𝓡 n) (sphere (0 : E) 1) ↦
        dirichletForm w (ofSmooth φ_sm) +
          ((n : ℝ) * (n - 2) / 4) * ⟪toLp w, toLp (ofSmooth φ_sm)⟫_ℝ) := by
      fun_prop
    exact isClosed_eq hc1 hc2
  rw [← inner_toLp_ofSmooth_right u φ_sm]
  refine induction_on u hclosed fun u_sm ↦ ?_
  change energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 (T (ofSmooth u_sm))
      (W1p.ofTestFunctionₗ volume B_R 2 ψ) =
    dirichletForm (ofSmooth u_sm) (ofSmooth φ_sm) +
      ((n : ℝ) * (n - 2) / 4) * ⟪toLp (ofSmooth u_sm), toLp (ofSmooth φ_sm)⟫_ℝ
  rw [energyFormH1_one_zero_zero_eq_inner (ι := Fin n), L2.inner_def, W1p.gradient_ofTestFunctionₗ,
    dirichletForm_ofSmooth, inner_toLp_ofSmooth_right]
  change (∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ⟪W1p.gradient (T (ofSmooth u_sm)) y,
          gradientTestFunctionLp (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) 2 ψ y⟫_ℝ) = _
  have hLHS : (∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ⟪W1p.gradient (T (ofSmooth u_sm)) y,
          gradientTestFunctionLp (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) 2 ψ y⟫_ℝ) =
      ∫ y, ⟪∇ (fun z ↦ Yamabe.bubble 1 0 z * u_sm (equatorialStereoInv v z)) y,
        ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) y⟫_ℝ := by
    have h1 : (∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ⟪W1p.gradient (T (ofSmooth u_sm)) y,
            gradientTestFunctionLp (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) 2 ψ y⟫_ℝ) =
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ⟪∇ (fun z ↦ Yamabe.bubble 1 0 z * u_sm (equatorialStereoInv v z)) y,
            ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) y⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [(hTsmooth u_sm).2,
        gradientTestFunctionLp_apply_ae
          (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) 2 ψ]
        with y hy1 hy2
      rw [hy1, hy2]
    rw [h1]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      have hnot : y ∉ tsupport (ψ : EuclideanSpace ℝ (Fin n) → ℝ) :=
        fun hmem ↦ hy (ψ.tsupport_subset hmem)
      rw [gradient_of_notMem_tsupport hnot, inner_zero_right]
  rw [hLHS, integral_inner_gradient_bubble_mul_eq hn v (u_sm.contMDiff.of_le (by simp))
    (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport]
  have hi1 : Integrable (fun x ↦ ⟪Manifold.mgradient (𝓡 n) u_sm x,
      Manifold.mgradient (𝓡 n) φ_sm x⟫_ℝ) (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
    (Manifold.continuous_inner_mgradient (u_sm.contMDiff.of_le (by simp))
      (φ_sm.contMDiff.of_le (by simp))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun x ↦ u_sm x * φ_sm x) (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
    ((map_continuous u_sm).mul (map_continuous φ_sm)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hRHS : ∫ x, toLp (ofSmooth u_sm) x * φ_sm x
      ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      ∫ x, u_sm x * φ_sm x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) :=
    integral_congr_ae ((toLp_ofSmooth_ae_eq u_sm).mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hRHS, ← integral_const_mul, ← integral_add hi1 (hi2.const_mul _)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    have hcoe : (φ_sm : sphere (0 : E) 1 → ℝ) = stereoPullbackDivBubble v ψ := rfl
    rw [hcoe]; ring)

/-- **`L^r` integrability of `conformalForcing` on coordinate balls.**
Whenever `n > 2`, `V : Sⁿ → ℝ` is continuous, `toLp u ∈ L^q(Sⁿ)` for every finite `q ≠ ⊤`, and
`w_rep =ᵐ U · (toLp u ∘ Φ_v)` on `B(0, R)`, the Euclidean conformal forcing
`conformalForcing c₀ V v w_rep` belongs to `L^r(B(0, R))` for every `r ≥ 1`. -/
theorem memLp_conformalForcing_ball (hn : 2 < n) (c₀ : ℝ)
    {V : sphere (0 : E) 1 → ℝ} (hV : Continuous V) (v : sphere (0 : E) 1) (R : ℝ)
    {u : SobolevH1 (𝓡 n) (sphere (0 : E) 1)}
    (hu_lp : ∀ q : ℝ≥0∞, q ≠ ⊤ →
      MemLp (toLp u) q (riemannianVolume (𝓡 n) (sphere (0 : E) 1)))
    {w_rep : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_ae : w_rep =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
      fun y ↦ Yamabe.bubble 1 0 y * toLp u (equatorialStereoInv v y))
    {r : ℝ} (hr : 1 ≤ r) :
    MemLp (conformalForcing c₀ V v w_rep) (ENNReal.ofReal r)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R)) := by
  set p := Yamabe.criticalExponent n
  have hp : 2 < p := Yamabe.two_lt_criticalExponent hn
  have hp1 : 1 < p - 1 := by linarith
  have hrp : 1 ≤ r * (p - 1) := by nlinarith
  obtain ⟨MV, hMV⟩ := isCompact_univ.exists_bound_of_continuousOn hV.continuousOn
  have hU_smooth : ContDiff ℝ ∞ (Yamabe.bubble (E := EuclideanSpace ℝ (Fin n)) 1 0) :=
    Yamabe.contDiff_bubble 1 0
  obtain ⟨MU, hMU⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_bound_of_continuousOn
      hU_smooth.continuous.continuousOn
  have hu_rp_ball : MemLp (fun y ↦ toLp u (equatorialStereoInv v y))
      (ENNReal.ofReal (r * (Yamabe.criticalExponent n - 1)))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R)) :=
    memLp_comp_equatorialStereoInv_ball (n := n) (by omega) v hrp
      (hu_lp (ENNReal.ofReal (r * (Yamabe.criticalExponent n - 1))) ENNReal.ofReal_ne_top)
  have hu_r_ball : MemLp (fun y ↦ toLp u (equatorialStereoInv v y))
      (ENNReal.ofReal r)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R)) :=
    memLp_comp_equatorialStereoInv_ball (n := n) (by omega) v hr
      (hu_lp (ENNReal.ofReal r) ENNReal.ofReal_ne_top)
  have hpow_mem : MemLp
      (fun y ↦ |toLp u (equatorialStereoInv v y)| ^ (Yamabe.criticalExponent n - 1))
      (ENNReal.ofReal r)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R)) := by
    have hm : AEStronglyMeasurable
        (fun y ↦ |toLp u (equatorialStereoInv v y)| ^ (Yamabe.criticalExponent n - 1))
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R)) :=
      (hu_rp_ball.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable
    rw [memLp_iff]
    have hp1_pos : 0 < Yamabe.criticalExponent n - 1 := by
      linarith [Yamabe.two_lt_criticalExponent hn]
    have heq := eLpNorm_norm_rpow (fun y ↦ toLp u (equatorialStereoInv v y))
      hu_rp_ball.aestronglyMeasurable hp1_pos
      (p := ENNReal.ofReal r)
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R))
    rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ r)] at heq
    simpa only [Real.norm_eq_abs] using
      heq.trans_lt (ENNReal.rpow_lt_top_of_nonneg hp1_pos.le hu_rp_ball.eLpNorm_ne_top)
  let C₁ : ℝ := |(Yamabe.conformalCoefficient n)⁻¹| * max MV 0 *
      (max MU 0) ^ (Yamabe.criticalExponent n - 1)
  let C₂ : ℝ := |((n : ℝ) * (n - 2) / 4) - (Yamabe.conformalCoefficient n)⁻¹ * c₀| * 4 * max MU 0
  have hdom_mem : MemLp
      (fun y ↦ C₁ * |toLp u (equatorialStereoInv v y)| ^ (Yamabe.criticalExponent n - 1) +
        C₂ * |toLp u (equatorialStereoInv v y)|)
      (ENNReal.ofReal r)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R)) :=
    (hpow_mem.const_mul C₁).add (hu_r_ball.norm.const_mul C₂)
  have hw_meas : AEStronglyMeasurable w_rep
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R)) :=
    ((hU_smooth.continuous.aestronglyMeasurable.mul
      hu_r_ball.aestronglyMeasurable).congr hw_ae.symm)
  have hf_meas : AEStronglyMeasurable (conformalForcing c₀ V v w_rep)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R)) := by
    rw [conformalForcing_def]
    have hm1 : AEStronglyMeasurable
        (fun y ↦ (max (w_rep y) 0) ^ (Yamabe.criticalExponent n - 1))
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R)) :=
      ((hw_meas.aemeasurable.max aemeasurable_const).pow_const _).aestronglyMeasurable
    have hmV : AEStronglyMeasurable (fun y ↦ V (equatorialStereoInv (n := n) v y))
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R)) :=
      (hV.comp (contMDiff_equatorialStereoInv (n := n) (m := 0) v).continuous).aestronglyMeasurable
    have hmW : AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin n) ↦ (2 / (1 + ‖y‖ ^ 2)) ^ 2)
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R)) :=
      ((continuous_const.div (continuous_const.add (continuous_norm.pow 2))
        fun y ↦ ne_of_gt (by positivity : 0 < 1 + ‖y‖ ^ 2)).pow 2).aestronglyMeasurable
    exact (((hmV.const_mul _).mul hm1)).add ((hmW.const_mul _).mul hw_meas)
  refine hdom_mem.mono' hf_meas ?_
  filter_upwards [hw_ae, ae_restrict_mem isOpen_ball.measurableSet] with y hwy hy
  rw [conformalForcing_apply]
  have hVy : |V (equatorialStereoInv v y)| ≤ max MV 0 :=
    (Real.norm_eq_abs _ ▸ hMV _ (mem_univ _)).trans (le_max_left MV 0)
  have hUy : Yamabe.bubble 1 0 y ≤ max MU 0 :=
    (le_abs_self _).trans
      ((Real.norm_eq_abs _ ▸ hMU y (ball_subset_closedBall hy)).trans (le_max_left MU 0))
  have hU0 : 0 ≤ Yamabe.bubble 1 0 y := (Yamabe.bubble_pos one_pos 0 y).le
  have hmax_le : max (w_rep y) 0 ≤ max MU 0 * |toLp u (equatorialStereoInv v y)| := by
    rw [hwy]
    refine max_le ?_ (mul_nonneg (le_max_right _ _) (abs_nonneg _))
    exact (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg hU0]
      exact mul_le_mul_of_nonneg_right hUy (abs_nonneg _))
  have hrpow_le : (max (w_rep y) 0) ^ (p - 1) ≤
      (max MU 0) ^ (p - 1) * |toLp u (equatorialStereoInv v y)| ^ (p - 1) := by
    rw [← Real.mul_rpow (le_max_right _ _) (abs_nonneg _)]
    exact Real.rpow_le_rpow (le_max_right _ _) hmax_le (by linarith)
  have hconf_le : (2 / (1 + ‖y‖ ^ 2)) ^ 2 ≤ 4 := by
    have hden1 : 1 ≤ 1 + ‖y‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have h1 : 2 / (1 + ‖y‖ ^ 2) ≤ 2 := div_le_self zero_le_two hden1
    calc (2 / (1 + ‖y‖ ^ 2)) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 4 := by norm_num
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
    calc |(Yamabe.conformalCoefficient n)⁻¹| * |V (equatorialStereoInv v y)| *
          max (w_rep y) 0 ^ (p - 1)
        ≤ |(Yamabe.conformalCoefficient n)⁻¹| * max MV 0 *
          ((max MU 0) ^ (p - 1) * |toLp u (equatorialStereoInv v y)| ^ (p - 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hVy (abs_nonneg _)) hrpow_le
            (Real.rpow_nonneg (le_max_right _ _) _)
            (mul_nonneg (abs_nonneg _) (le_max_right _ _))
      _ = C₁ * |toLp u (equatorialStereoInv v y)| ^ (p - 1) := by dsimp only [C₁]; ring
  · have hcw0 : 0 ≤ (2 / (1 + ‖y‖ ^ 2)) ^ 2 := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg hcw0, hwy, abs_mul, abs_of_nonneg hU0]
    calc |((n : ℝ) * (n - 2) / 4) - (Yamabe.conformalCoefficient n)⁻¹ * c₀| *
          (2 / (1 + ‖y‖ ^ 2)) ^ 2 * (Yamabe.bubble 1 0 y * |toLp u (equatorialStereoInv v y)|)
        ≤ |((n : ℝ) * (n - 2) / 4) - (Yamabe.conformalCoefficient n)⁻¹ * c₀| * 4 *
          (max MU 0 * |toLp u (equatorialStereoInv v y)|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hconf_le (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hUy (abs_nonneg _)) (mul_nonneg hU0 (abs_nonneg _))
            (mul_nonneg (abs_nonneg _) (by norm_num))
      _ = C₂ * |toLp u (equatorialStereoInv v y)| := by dsimp only [C₂]; ring

private theorem energyFormH1_conformalChart_ofTestFunction_eq_setIntegral (hn : 2 < n) (c₀ : ℝ)
    {V : sphere (0 : E) 1 → ℝ} (hV : Continuous V) (v : sphere (0 : E) 1) (R : ℝ)
    {u : SobolevH1 (𝓡 n) (sphere (0 : E) 1)}
    (hu0 : ∀ᵐ x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1), 0 ≤ toLp u x)
    (hu_lp : ∀ q : ℝ≥0∞, q ≠ ⊤ →
      MemLp (toLp u) q (riemannianVolume (𝓡 n) (sphere (0 : E) 1)))
    (hPDE : ∀ φ : SobolevH1 (𝓡 n) (sphere (0 : E) 1),
      ∫ x, c₀ * toLp u x * toLp φ x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) +
        Yamabe.conformalCoefficient n * dirichletForm u φ =
        ∫ x, V x * (toLp u x) ^ (Yamabe.criticalExponent n - 1) * toLp φ x
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1))
    (T : SobolevH1 (𝓡 n) (sphere (0 : E) 1) →L[ℝ]
      W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⟨ball 0 R, isOpen_ball⟩ 2)
    (hTsmooth : ∀ u_sm : C^∞⟮𝓡 n, sphere (0 : E) 1; ℝ⟯,
      W1p.value (T (ofSmooth u_sm)) =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
          (fun y ↦ Yamabe.bubble 1 0 y * u_sm (equatorialStereoInv v y)) ∧
        W1p.gradient (T (ofSmooth u_sm)) =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
          ∇ (fun y ↦ Yamabe.bubble 1 0 y * u_sm (equatorialStereoInv v y)))
    {w_rep : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_ae : w_rep =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
      fun y ↦ Yamabe.bubble 1 0 y * toLp u (equatorialStereoInv v y))
    (ψ : 𝓓((⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 (T u)
        (W1p.ofTestFunctionₗ volume ⟨ball 0 R, isOpen_ball⟩ 2 ψ) =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        conformalForcing c₀ V v w_rep y * (ψ : EuclideanSpace ℝ (Fin n) → ℝ) y := by
  have han_pos : 0 < Yamabe.conformalCoefficient n := Yamabe.conformalCoefficient_pos hn
  have hp0 : 0 < Yamabe.criticalExponent n - 1 := by
    linarith [Yamabe.two_lt_criticalExponent hn]
  let φ_sm : C^∞⟮𝓡 n, sphere (0 : E) 1; ℝ⟯ :=
    ⟨stereoPullbackDivBubble v ψ,
      contMDiff_stereoPullbackDivBubble v ψ.contDiff ψ.hasCompactSupport⟩
  rw [energyFormH1_conformalChart_ofTestFunction hn v R T hTsmooth u ψ]
  have h_pde := hPDE (ofSmooth φ_sm)
  have hφ_ae := toLp_ofSmooth_ae_eq φ_sm
  have hD_eq : dirichletForm u (ofSmooth φ_sm) =
      (Yamabe.conformalCoefficient n)⁻¹ *
        (∫ x, V x * (toLp u x) ^ (Yamabe.criticalExponent n - 1) * φ_sm x
            ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) -
          ∫ x, c₀ * toLp u x * φ_sm x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
    have hc1 : ∫ x, c₀ * toLp u x * toLp (ofSmooth φ_sm) x
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
        ∫ x, c₀ * toLp u x * φ_sm x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) :=
      integral_congr_ae (hφ_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    have hc2 : ∫ x, V x * (toLp u x) ^ (Yamabe.criticalExponent n - 1) *
          toLp (ofSmooth φ_sm) x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
        ∫ x, V x * (toLp u x) ^ (Yamabe.criticalExponent n - 1) * φ_sm x
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) :=
      integral_congr_ae (hφ_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hc1, hc2] at h_pde
    rw [inv_mul_eq_div, eq_div_iff han_pos.ne']
    linarith
  have hφ_c : Continuous (φ_sm : sphere (0 : E) 1 → ℝ) := map_continuous φ_sm
  obtain ⟨MV, hMV⟩ := isCompact_univ.exists_bound_of_continuousOn hV.continuousOn
  obtain ⟨Mφ, hMφ⟩ := isCompact_univ.exists_bound_of_continuousOn hφ_c.continuousOn
  have hint_uφ : Integrable (fun x ↦ toLp u x * φ_sm x)
      (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
    have h1 : Integrable (fun x ↦ ‖toLp u x‖)
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
      ((Lp.memLp (toLp u)).integrable one_le_two).norm
    exact (h1.const_mul (max Mφ 0)).mono'
      ((Lp.aestronglyMeasurable (toLp u)).mul hφ_c.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [norm_mul, mul_comm (max Mφ 0)]
        exact mul_le_mul_of_nonneg_left
          ((hMφ x (mem_univ x)).trans (le_max_left Mφ 0)) (norm_nonneg _))
  have hint_Vuφ : Integrable
      (fun x ↦ V x * (toLp u x) ^ (Yamabe.criticalExponent n - 1) * φ_sm x)
      (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
    have hup_lp := hu_lp (ENNReal.ofReal (Yamabe.criticalExponent n - 1)) ENNReal.ofReal_ne_top
    have hm : AEStronglyMeasurable (fun x ↦ ‖toLp u x‖ ^ (Yamabe.criticalExponent n - 1))
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
      ((Lp.aestronglyMeasurable (toLp u)).norm.aemeasurable.pow_const _).aestronglyMeasurable
    have h1 : eLpNorm (fun x ↦ ‖toLp u x‖ ^ (Yamabe.criticalExponent n - 1)) 1
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) < ⊤ := by
      rw [eLpNorm_norm_rpow (toLp u) (Lp.aestronglyMeasurable (toLp u)) hp0, one_mul]
      exact ENNReal.rpow_lt_top_of_nonneg hp0.le hup_lp.eLpNorm_ne_top
    have hint_up : Integrable (fun x ↦ ‖toLp u x‖ ^ (Yamabe.criticalExponent n - 1))
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
      ⟨hm, by rwa [hasFiniteIntegral_iff_eNorm, ← eLpNorm_one_eq_lintegral_eNorm hm]⟩
    have hm_full : AEStronglyMeasurable
        (fun x ↦ V x * (toLp u x) ^ (Yamabe.criticalExponent n - 1) * φ_sm x)
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
      ((hV.aestronglyMeasurable.mul
        (((Lp.aestronglyMeasurable (toLp u)).aemeasurable.pow_const _).aestronglyMeasurable)).mul
        hφ_c.aestronglyMeasurable)
    refine (hint_up.const_mul (max MV 0 * max Mφ 0)).mono' hm_full ?_
    filter_upwards [hu0] with x hux
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hux _), Real.norm_of_nonneg hux]
    have hVx : ‖V x‖ ≤ max MV 0 := (hMV x (mem_univ x)).trans (le_max_left MV 0)
    have hφx : ‖φ_sm x‖ ≤ max Mφ 0 := (hMφ x (mem_univ x)).trans (le_max_left Mφ 0)
    calc ‖V x‖ * (toLp u x) ^ (Yamabe.criticalExponent n - 1) * ‖φ_sm x‖
        = (‖V x‖ * ‖φ_sm x‖) * (toLp u x) ^ (Yamabe.criticalExponent n - 1) := by ring
      _ ≤ (max MV 0 * max Mφ 0) * (toLp u x) ^ (Yamabe.criticalExponent n - 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hVx hφx (norm_nonneg _) (le_max_right _ _)) (Real.rpow_nonneg hux _)
  have hcomb : dirichletForm u (ofSmooth φ_sm) +
        ((n : ℝ) * (n - 2) / 4) *
          ∫ x, toLp u x * φ_sm x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      ∫ x, ((Yamabe.conformalCoefficient n)⁻¹ *
          (V x * (toLp u x) ^ (Yamabe.criticalExponent n - 1) - c₀ * toLp u x) +
        ((n : ℝ) * (n - 2) / 4) * toLp u x) * φ_sm x
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
    rw [hD_eq]
    have h_c0 : ∫ x, c₀ * toLp u x * φ_sm x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
        c₀ * ∫ x, toLp u x * φ_sm x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    have hi_sub : Integrable
        (fun x ↦ V x * (toLp u x) ^ (Yamabe.criticalExponent n - 1) * φ_sm x -
          c₀ * (toLp u x * φ_sm x))
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
      hint_Vuφ.sub (hint_uφ.const_mul c₀)
    rw [h_c0, ← integral_const_mul c₀,
      ← integral_sub hint_Vuφ (hint_uφ.const_mul c₀),
      ← integral_const_mul (Yamabe.conformalCoefficient n)⁻¹,
      ← integral_const_mul ((n : ℝ) * (n - 2) / 4),
      ← integral_add (hi_sub.const_mul (Yamabe.conformalCoefficient n)⁻¹)
        (hint_uφ.const_mul ((n : ℝ) * (n - 2) / 4))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  rw [hcomb, integral_comp_equatorialStereoInv (by omega) v]
  have hu0_eucl : ∀ᵐ y : EuclideanSpace ℝ (Fin n),
      0 ≤ toLp u (equatorialStereoInv v y) := by
    have hmeas_w : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ n)) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((continuous_const.div (continuous_const.add (continuous_norm.pow 2))
          fun y ↦ ne_of_gt (by positivity : 0 < 1 + ‖y‖ ^ 2)).pow n).measurable
    have hmp : MeasurePreserving (equatorialStereoInv (n := n) v)
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
          (fun y ↦ ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ n)))
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
      ⟨(contMDiff_equatorialStereoInv (m := 0) v).continuous.measurable,
        map_withDensity_equatorialStereoInv (by omega) v⟩
    exact ((ae_withDensity_iff hmeas_w).1 (hmp.quasiMeasurePreserving.ae hu0)).mono fun y hy ↦
      hy (ne_of_gt (ENNReal.ofReal_pos.2 (by positivity)))
  have hsupp : ∫ y : EuclideanSpace ℝ (Fin n),
        (2 / (1 + ‖y‖ ^ 2)) ^ n *
          (((Yamabe.conformalCoefficient n)⁻¹ *
              (V (equatorialStereoInv v y) *
                  (toLp u (equatorialStereoInv v y)) ^ (Yamabe.criticalExponent n - 1) -
                c₀ * toLp u (equatorialStereoInv v y)) +
            ((n : ℝ) * (n - 2) / 4) * toLp u (equatorialStereoInv v y)) *
          φ_sm (equatorialStereoInv v y)) =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        (2 / (1 + ‖y‖ ^ 2)) ^ n *
          (((Yamabe.conformalCoefficient n)⁻¹ *
              (V (equatorialStereoInv v y) *
                  (toLp u (equatorialStereoInv v y)) ^ (Yamabe.criticalExponent n - 1) -
                c₀ * toLp u (equatorialStereoInv v y)) +
            ((n : ℝ) * (n - 2) / 4) * toLp u (equatorialStereoInv v y)) *
          φ_sm (equatorialStereoInv v y)) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      have hψ0 : (ψ : EuclideanSpace ℝ (Fin n) → ℝ) y = 0 := ψ.zero_on_compl hy
      have hφ0 : φ_sm (equatorialStereoInv v y) = 0 := by
        change stereoPullbackDivBubble v ψ (equatorialStereoInv v y) = 0
        rw [stereoPullbackDivBubble_equatorialStereoInv, hψ0, zero_div]
      rw [hφ0, mul_zero, mul_zero]).symm
  rw [hsupp]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hu0_eucl, hw_ae] with y huy hwy
  have hφ_eq : φ_sm (equatorialStereoInv v y) = ψ y / Yamabe.bubble 1 0 y :=
    stereoPullbackDivBubble_equatorialStereoInv v ψ y
  have hfor_eq : conformalForcing c₀ V v w_rep y =
      conformalForcing c₀ V v
        (fun _ ↦ Yamabe.bubble 1 0 y * toLp u (equatorialStereoInv v y)) y := by
    simp only [conformalForcing_apply, hwy]
  rw [hfor_eq, conformalForcing_mul_div_bubble_eq hn c₀ V v huy y (ψ y), hφ_eq]
  ring

/-- **Conformal stereographic pullback to local weak Euclidean Poisson equations.**
If `u ∈ H¹(Sⁿ)` (`n > 2`) is a.e. nonnegative, belongs to `L^q(Sⁿ)` for all finite `q ≠ ⊤`, and
solves weakly `∫ c₀ u φ dV + aₙ D(u, φ) = ∫ V u ^ (pₙ - 1) φ dV` on `Sⁿ` for continuous `V`, then
for any conformal chart operator `T` on `B_R = ⟨ball 0 R, isOpen_ball⟩` agreeing on smooth
functions with `u_sm ↦ U · (u_sm ∘ Φ_v)` and any representative `w_rep =ᵐ U · (toLp u ∘ Φ_v)` on
`B(0, R)`, `T u` weakly solves `-Δ(T u) = conformalForcing c₀ V v w_rep` against every
`v₀ ∈ W1p0 volume ⟨ball 0 R, isOpen_ball⟩ 2`. -/
theorem energyFormH1_conformalChart_eq_setIntegral (hn : 2 < n) (c₀ : ℝ)
    {V : sphere (0 : E) 1 → ℝ} (hV : Continuous V) (v : sphere (0 : E) 1) (R : ℝ)
    {u : SobolevH1 (𝓡 n) (sphere (0 : E) 1)}
    (hu0 : ∀ᵐ x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1), 0 ≤ toLp u x)
    (hu_lp : ∀ q : ℝ≥0∞, q ≠ ⊤ →
      MemLp (toLp u) q (riemannianVolume (𝓡 n) (sphere (0 : E) 1)))
    (hPDE : ∀ φ : SobolevH1 (𝓡 n) (sphere (0 : E) 1),
      ∫ x, c₀ * toLp u x * toLp φ x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) +
        Yamabe.conformalCoefficient n * dirichletForm u φ =
        ∫ x, V x * (toLp u x) ^ (Yamabe.criticalExponent n - 1) * toLp φ x
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1))
    (T : SobolevH1 (𝓡 n) (sphere (0 : E) 1) →L[ℝ]
      W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⟨ball 0 R, isOpen_ball⟩ 2)
    (hTsmooth : ∀ u_sm : C^∞⟮𝓡 n, sphere (0 : E) 1; ℝ⟯,
      W1p.value (T (ofSmooth u_sm)) =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
          (fun y ↦ Yamabe.bubble 1 0 y * u_sm (equatorialStereoInv v y)) ∧
        W1p.gradient (T (ofSmooth u_sm)) =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
          ∇ (fun y ↦ Yamabe.bubble 1 0 y * u_sm (equatorialStereoInv v y)))
    {w_rep : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_ae : w_rep =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
      fun y ↦ Yamabe.bubble 1 0 y * toLp u (equatorialStereoInv v y)) :
    ∀ v₀ : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 (T u)
          (v₀ : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ 2) =
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R,
          conformalForcing c₀ V v w_rep y *
            W1p.value
              (v₀ : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ 2) y := by
  have hf_mem2 : MemLp (conformalForcing c₀ V v w_rep) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n)))) := by
    change MemLp (conformalForcing c₀ V v w_rep) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 R))
    simpa only [ENNReal.ofReal_ofNat] using
      memLp_conformalForcing_ball hn c₀ hV v R hu_lp hw_ae one_le_two
  have h1_ell := uniformlyEllipticOn_const_one_one (n := Fin n)
    (ball (0 : EuclideanSpace ℝ (Fin n)) R)
  have hcoeff : MemLp (fun x ↦ energyIntegrand
      ((fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x)
      ((0 : EuclideanSpace ℝ (Fin n) → ℝ) x)) ⊤
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n)))) :=
    memLp_energyIntegrand_of_bounds (mu := volume)
      (Omega := (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))))
      (b := 0) (c := 0) (beta := 0) (gamma := 0) h1_ell.upper_nonneg aestronglyMeasurable_const
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _x hx eta xi ↦ h1_ell.upper_bound hx eta xi) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have htest : ∀ ψ : 𝓓((⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 (T u)
          (W1p.ofTestFunctionₗ volume ⟨ball 0 R, isOpen_ball⟩ 2 ψ) =
        ∫ y in (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))),
          (hf_mem2.toLp _) y * (ψ : EuclideanSpace ℝ (Fin n) → ℝ) y := by
    intro ψ
    rw [energyFormH1_conformalChart_ofTestFunction_eq_setIntegral hn c₀ hV v R hu0 hu_lp hPDE
      T hTsmooth hw_ae ψ]
    refine integral_congr_ae ?_
    filter_upwards [hf_mem2.coeFn_toLp] with y hy
    rw [hy]
  intro v₀
  refine ((forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff
    (hf_mem2.toLp _) (T u)).2 htest v₀).trans ?_
  refine integral_congr_ae ?_
  filter_upwards [hf_mem2.coeFn_toLp] with y hy
  rw [hy]

end ConformalChart

/-! ### Moser `L^q` Bootstrap and Local De Giorgi–Schauder `C²` Bootstrap -/

section RegularityBootstrap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-- Generalization of `memLp_forall_of_weak_pde` to arbitrary `c₀ : ℝ` (including negative `c₀`)
in `∫ c₀ u φ dV + aₙ D(u, φ) = ∫ V u^(pₙ - 1) φ dV`. -/
theorem memLp_forall_of_weak_pde_const (hn : 2 < n) {c₀ : ℝ}
    {V : sphere (0 : E) 1 → ℝ} (hV : Continuous V)
    (hSob : ∃ C > 0, ∀ v : SobolevH1 (𝓡 n) (sphere (0 : E) 1),
      MemLp (toLp v) (ENNReal.ofReal (Yamabe.criticalExponent n))
          (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ∧
        (∫ x, |toLp v x| ^ Yamabe.criticalExponent n
            ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ^ (2 / Yamabe.criticalExponent n) ≤
          C * (∫ x, (toLp v x) ^ 2 ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) +
            dirichletForm v v))
    {u : SobolevH1 (𝓡 n) (sphere (0 : E) 1)}
    (hu0 : ∀ᵐ x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1), 0 ≤ toLp u x)
    (hPDE : ∀ φ : SobolevH1 (𝓡 n) (sphere (0 : E) 1),
      ∫ x, c₀ * toLp u x * toLp φ x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) +
        Yamabe.conformalCoefficient n * dirichletForm u φ =
        ∫ x, V x * (toLp u x) ^ (Yamabe.criticalExponent n - 1) * toLp φ x
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1))
    (q : ℝ≥0∞) (hq : q ≠ ⊤) :
    MemLp (toLp u) q (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hV.continuousOn
  refine memLp_forall_of_subsolution (a := |c₀|) (M₀ := max M₀ 0)
    (Yamabe.two_lt_criticalExponent hn) (Yamabe.conformalCoefficient_pos hn)
    (abs_nonneg c₀) (le_max_right _ _) hSob hu0 (fun φ hφ0 hint ↦ ?_) q hq
  have huφ_int : Integrable (fun x ↦ c₀ * toLp u x * toLp φ x)
      (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
    ((Lp.memLp (toLp u)).integrable_mul (Lp.memLp (toLp φ))).const_mul c₀ |>.congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply, mul_assoc])
  have hV_int : Integrable
      (fun x ↦ V x * (toLp u x) ^ (Yamabe.criticalExponent n - 1) * toLp φ x)
      (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
    have hup_meas : AEStronglyMeasurable
        (fun x ↦ (toLp u x) ^ (Yamabe.criticalExponent n - 1))
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
      ((Lp.aestronglyMeasurable (toLp u)).aemeasurable.pow_const _).aestronglyMeasurable
    refine hint.mono'
      ((hV.aestronglyMeasurable.mul hup_meas).mul (Lp.aestronglyMeasurable (toLp φ))) ?_
    filter_upwards [hu0, hφ0] with x hux hφx
    have hVx : |V x| ≤ max M₀ 0 :=
      (Real.norm_eq_abs (V x) ▸ hM₀ x (mem_univ x)).trans (le_max_left M₀ 0)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hux _),
      abs_of_nonneg hφx]
    calc |V x| * (toLp u x) ^ (Yamabe.criticalExponent n - 1) * toLp φ x
        ≤ max M₀ 0 * (toLp u x) ^ (Yamabe.criticalExponent n - 1) * toLp φ x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hVx (Real.rpow_nonneg hux _)) hφx
      _ ≤ (|c₀| * toLp u x + max M₀ 0 * (toLp u x) ^ (Yamabe.criticalExponent n - 1)) *
            toLp φ x := by
          rw [add_mul]
          exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (abs_nonneg _) hux) hφx)
  have hpde := hPDE φ
  have hle : ∫ x, V x * (toLp u x) ^ (Yamabe.criticalExponent n - 1) * toLp φ x
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) -
      ∫ x, c₀ * toLp u x * toLp φ x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) ≤
      ∫ x, (|c₀| * toLp u x + max M₀ 0 * (toLp u x) ^ (Yamabe.criticalExponent n - 1)) *
        toLp φ x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
    rw [← integral_sub hV_int huφ_int]
    refine integral_mono_ae (hV_int.sub huφ_int) hint ?_
    filter_upwards [hu0, hφ0] with x hux hφx
    have hVx : V x ≤ max M₀ 0 :=
      (le_abs_self _).trans
        ((Real.norm_eq_abs (V x) ▸ hM₀ x (mem_univ x)).trans (le_max_left M₀ 0))
    have hc0x : -c₀ ≤ |c₀| := neg_le_abs c₀
    have h1 : V x * (toLp u x) ^ (Yamabe.criticalExponent n - 1) * toLp φ x ≤
        max M₀ 0 * (toLp u x) ^ (Yamabe.criticalExponent n - 1) * toLp φ x :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hVx (Real.rpow_nonneg hux _)) hφx
    have h2 : (-c₀) * toLp u x * toLp φ x ≤ |c₀| * toLp u x * toLp φ x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc0x hux) hφx
    change V x * (toLp u x) ^ (Yamabe.criticalExponent n - 1) * toLp φ x -
        c₀ * toLp u x * toLp φ x ≤ _
    linarith
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- If `w_rep` is nonnegative and `α_dg`-Hölder on `ball 0 1` and `V ∘ Φ_v` is `α_V`-Hölder on
`ball 0 1`, then `conformalForcing c₀ V v w_rep` is `β`-Hölder on `ball 0 1` for some
`0 < β < 1`. -/
private theorem exists_holderOnWith_conformalForcing_ball (hn : 2 < n) (c₀ : ℝ)
    {V : sphere (0 : E) 1 → ℝ} (hV : Continuous V) (v : sphere (0 : E) 1)
    {α_V K_V α_dg K_dg : ℝ≥0} (hα_V : 0 < α_V) (hα_dg : 0 < α_dg) (hα_dg1 : α_dg ≤ 1)
    (hVH : HolderOnWith K_V α_V (fun y ↦ V (equatorialStereoInv (n := n) v y)) (ball 0 1))
    {w_rep : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_nonneg : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, 0 ≤ w_rep y)
    (hw_hold_dg : HolderOnWith K_dg α_dg w_rep (ball 0 1)) :
    ∃ (β K_f : ℝ≥0), 0 < β ∧ β < 1 ∧
      HolderOnWith K_f β (conformalForcing c₀ V v w_rep) (ball 0 1) := by
  have hw_bdd : ∃ Mw : ℝ≥0, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, w_rep y ≤ Mw := by
    refine ⟨⟨|w_rep 0| + K_dg, add_nonneg (abs_nonneg _) K_dg.coe_nonneg⟩, fun y hy ↦ ?_⟩
    have hd := hw_hold_dg.dist_le hy (mem_ball_self one_pos)
    rw [Real.dist_eq, dist_zero_right] at hd
    have hy1 : ‖y‖ ^ (α_dg : ℝ) ≤ 1 :=
      Real.rpow_le_one (norm_nonneg y) (mem_ball_zero_iff.1 hy).le hα_dg.le
    have hle1 : |w_rep y - w_rep 0| ≤ K_dg :=
      hd.trans (mul_le_of_le_one_right K_dg.coe_nonneg hy1)
    have htri := abs_sub_abs_le_abs_sub (w_rep y) (w_rep 0)
    change w_rep y ≤ |w_rep 0| + K_dg
    linarith [le_abs_self (w_rep y)]
  obtain ⟨Mw, hMw⟩ := hw_bdd
  obtain ⟨MV, hMV⟩ := isCompact_univ.exists_bound_of_continuousOn hV.continuousOn
  set MV_nn : ℝ≥0 := ⟨max MV 0, le_max_right _ _⟩
  have hVb : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      |V (equatorialStereoInv v y)| ≤ MV_nn := fun y _ ↦
    (Real.norm_eq_abs _ ▸ hMV _ (mem_univ _)).trans (le_max_left MV 0)
  obtain ⟨Krpow, β₁, hβ₁_pos, hβ₁_lt1, hrpowH⟩ :=
    holderOnWith_nonneg_rpow hα_dg hα_dg1
      (by linarith [Yamabe.two_lt_criticalExponent hn] : 0 < Yamabe.criticalExponent n - 1)
      hw_nonneg hMw hw_hold_dg
  set β : ℝ≥0 := min β₁ (min α_V (min α_dg (1 / 2)))
  have hβ_pos : 0 < β := lt_min hβ₁_pos (lt_min hα_V (lt_min hα_dg (by norm_num)))
  have hβ_lt1 : β < 1 :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
      ((min_le_right _ _).trans_lt (by norm_num)))
  obtain ⟨Krpow', hrpowH_β⟩ := HolderOnWith.exists_holderOnWith_of_le (s := β) ⟨Krpow, hrpowH⟩
    (min_le_left _ _) isBounded_ball
  obtain ⟨KV', hVH_β⟩ := HolderOnWith.exists_holderOnWith_of_le (s := β) ⟨K_V, hVH⟩
    ((min_le_right _ _).trans (min_le_left _ _)) isBounded_ball
  obtain ⟨Kw', hwH_β⟩ := HolderOnWith.exists_holderOnWith_of_le (s := β) ⟨K_dg, hw_hold_dg⟩
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) isBounded_ball
  have hcw_c1 : ContDiff ℝ 1
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (2 / (1 + ‖y‖ ^ 2)) ^ 2) :=
    ((contDiff_const (c := (2 : ℝ))).div (contDiff_const.add (contDiff_norm_sq ℝ))
      fun y ↦ ne_of_gt (by positivity : 0 < 1 + ‖y‖ ^ 2)).pow 2
  obtain ⟨Kcw, Mcw, hcwH_cl, hcwb_cl⟩ :=
    contDiff_holderOnWith_closedBall hcw_c1 0 1 β hβ_lt1.le
  have hcwH_β : HolderOnWith Kcw β
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (2 / (1 + ‖y‖ ^ 2)) ^ 2) (ball 0 1) :=
    hcwH_cl.mono ball_subset_closedBall
  have hcwb : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      |(2 / (1 + ‖y‖ ^ 2)) ^ 2| ≤ (Mcw : ℝ) := fun y hy ↦ hcwb_cl y (ball_subset_closedBall hy)
  have hrpow_max_H : HolderOnWith Krpow' β
      (fun y ↦ (max (w_rep y) 0) ^ (Yamabe.criticalExponent n - 1)) (ball 0 1) := by
    intro x hx y hy
    dsimp only
    rw [max_eq_left (hw_nonneg x hx), max_eq_left (hw_nonneg y hy)]
    exact hrpowH_β x hx y hy
  set Mrpow : ℝ≥0 := ⟨(Mw : ℝ) ^ (Yamabe.criticalExponent n - 1), by positivity⟩
  have hrpow_b : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      |(max (w_rep y) 0) ^ (Yamabe.criticalExponent n - 1)| ≤ Mrpow := fun y hy ↦ by
    rw [max_eq_left (hw_nonneg y hy), abs_of_nonneg (Real.rpow_nonneg (hw_nonneg y hy) _)]
    exact Real.rpow_le_rpow (hw_nonneg y hy) (hMw y hy)
      (by linarith [Yamabe.two_lt_criticalExponent hn])
  obtain ⟨Kprod1, hprod1⟩ := holderOnWith_mul_real hVH_β hrpow_max_H hVb hrpow_b
  obtain ⟨Kprod2, hprod2⟩ := holderOnWith_mul_real hcwH_β hwH_β hcwb
    (fun y hy ↦ by rw [abs_of_nonneg (hw_nonneg y hy)]; exact hMw y hy)
  set c₁_nn : ℝ≥0 := ⟨|(Yamabe.conformalCoefficient n)⁻¹|, abs_nonneg _⟩
  set c₂_nn : ℝ≥0 :=
    ⟨|((n : ℝ) * (n - 2) / 4) - (Yamabe.conformalCoefficient n)⁻¹ * c₀|, abs_nonneg _⟩
  have hsmul1 : HolderOnWith (c₁_nn * Kprod1) β
      (fun y ↦ (Yamabe.conformalCoefficient n)⁻¹ *
        (V (equatorialStereoInv v y) *
          (max (w_rep y) 0) ^ (Yamabe.criticalExponent n - 1))) (ball 0 1) := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using hprod1.dist_le hx hy)
      c₁_nn.coe_nonneg
  have hsmul2 : HolderOnWith (c₂_nn * Kprod2) β
      (fun y ↦ (((n : ℝ) * (n - 2) / 4) - (Yamabe.conformalCoefficient n)⁻¹ * c₀) *
        ((2 / (1 + ‖y‖ ^ 2)) ^ 2 * w_rep y)) (ball 0 1) := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using hprod2.dist_le hx hy)
      c₂_nn.coe_nonneg
  refine ⟨β, c₁_nn * Kprod1 + c₂_nn * Kprod2, hβ_pos, hβ_lt1, fun x hx y hy ↦ ?_⟩
  have hsum := (hsmul1.add hsmul2) x hx y hy
  have hrew : ∀ z, conformalForcing c₀ V v w_rep z =
      (Yamabe.conformalCoefficient n)⁻¹ *
          (V (equatorialStereoInv v z) *
            (max (w_rep z) 0) ^ (Yamabe.criticalExponent n - 1)) +
        (((n : ℝ) * (n - 2) / 4) - (Yamabe.conformalCoefficient n)⁻¹ * c₀) *
          ((2 / (1 + ‖z‖ ^ 2)) ^ 2 * w_rep z) := fun z ↦ by
    rw [conformalForcing_apply]; ring
  rw [hrew x, hrew y]
  exact hsum

/-- Local `C²` regularity and classical Poisson equation `-Δ w_v = conformalForcing ...` on the unit
ball `B(0, 1) ⊆ ℝⁿ` around any pole `v ∈ Sⁿ` (meaning near the antipode `-v = Φ 0`). -/
theorem exists_contDiffOn_two_conformal_ball (hn : 2 < n) (c₀ : ℝ)
    {V : sphere (0 : E) 1 → ℝ} (hV : Continuous V)
    (hV_hold : ∀ v : sphere (0 : E) 1, ∃ α_V K_V : ℝ≥0, 0 < α_V ∧ α_V ≤ 1 ∧
      HolderOnWith K_V α_V (fun y ↦ V (equatorialStereoInv (n := n) v y)) (ball 0 1))
    (v : sphere (0 : E) 1)
    {u : SobolevH1 (𝓡 n) (sphere (0 : E) 1)}
    (hu0 : ∀ᵐ x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1), 0 ≤ toLp u x)
    (hu_lp : ∀ q : ℝ≥0∞, q ≠ ⊤ →
      MemLp (toLp u) q (riemannianVolume (𝓡 n) (sphere (0 : E) 1)))
    (hPDE : ∀ φ : SobolevH1 (𝓡 n) (sphere (0 : E) 1),
      ∫ x, c₀ * toLp u x * toLp φ x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) +
        Yamabe.conformalCoefficient n * dirichletForm u φ =
        ∫ x, V x * (toLp u x) ^ (Yamabe.criticalExponent n - 1) * toLp φ x
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 g (ball 0 1) ∧
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, 0 ≤ g y) ∧
      (g =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)]
        fun y ↦ Yamabe.bubble 1 0 y * toLp u (equatorialStereoInv v y)) ∧
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        -Δ g y = conformalForcing c₀ V v g y) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  obtain ⟨T, hTsmooth, hTval⟩ := exists_conformalChartCLM_ball hn v 2
  let Ω : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball 0 2, isOpen_ball⟩
  let B₁ : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball 0 1, isOpen_ball⟩
  have hB₁Ω : B₁ ≤ Ω := ball_subset_ball one_le_two
  let w_rep : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    preciseRepresentative volume (W1p.value (T u))
  have hw_ae2 : W1p.value (T u) =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 2)]
      w_rep :=
    W1p.ae_eq_preciseRepresentative (T u)
  have hw_u2 : w_rep =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 2)]
      fun y ↦ Yamabe.bubble 1 0 y * toLp u (equatorialStereoInv v y) :=
    hw_ae2.symm.trans (hTval u)
  have hweak : ∀ φ : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (T u) (φ : W1p volume Ω 2) =
        ∫ y in Ω, conformalForcing c₀ V v w_rep y * W1p.value (φ : W1p volume Ω 2) y :=
    energyFormH1_conformalChart_eq_setIntegral hn c₀ hV v 2 hu0 hu_lp hPDE
      T hTsmooth hw_u2
  have hf_r : MemLp (conformalForcing c₀ V v w_rep) (m + 1 : ℝ≥0)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
    have h1 := memLp_conformalForcing_ball hn c₀ hV v 2 hu_lp hw_u2
      (r := ((m + 1 : ℕ) : ℝ)) (by exact_mod_cast (show 1 ≤ m + 1 by omega))
    have heq_r : ENNReal.ofReal ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℝ≥0) : ℝ≥0∞) := by
      rw [← NNReal.coe_natCast (m + 1), ENNReal.ofReal_coe_nnreal]
      push_cast; rfl
    rwa [heq_r] at h1
  have hf_2 : MemLp (conformalForcing c₀ V v w_rep) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
    have h2 := memLp_conformalForcing_ball hn c₀ hV v 2 hu_lp hw_u2 one_le_two
    rw [ENNReal.ofReal_ofNat] at h2
    exact h2
  obtain ⟨α_dg, C_dg, hα_dg, hα_dg1, -, hDG⟩ :=
    exists_holderOnWith_preciseRepresentative_of_memLp
      (ι := Fin (m + 1)) (mu := volume) (lam := 1) (Lam := 1) (r := (m + 1 : ℝ≥0))
      (by exact_mod_cast (show 1 < m + 1 by omega))
      (by simp only [Fintype.card_fin]; push_cast; linarith)
  have hthick : cthickening (1 / 2) (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
    rw [cthickening_ball (by norm_num) one_pos]
    exact closedBall_subset_ball (by norm_num)
  have hw_hold_dg := hDG (uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const
    hf_r hweak (by norm_num : (0 : ℝ) < 1 / 2) hthick
  have hw_cont : ContinuousOn w_rep (ball 0 1) := hw_hold_dg.continuousOn hα_dg
  have hw_u1 : w_rep =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)]
      fun y ↦ Yamabe.bubble 1 0 y * toLp u (equatorialStereoInv v y) :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball one_le_two) hw_u2
  have hw_nonneg : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, 0 ≤ w_rep y := by
    have hu0_eucl : ∀ᵐ y : EuclideanSpace ℝ (Fin (m + 1)),
        0 ≤ toLp u (equatorialStereoInv v y) := by
      have hmeas_w : Measurable (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
          ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ (m + 1))) :=
        ENNReal.continuous_ofReal.measurable.comp
          ((continuous_const.div (continuous_const.add (continuous_norm.pow 2))
            fun y ↦ ne_of_gt (by positivity : 0 < 1 + ‖y‖ ^ 2)).pow (m + 1)).measurable
      have hmp : MeasurePreserving (equatorialStereoInv (n := m + 1) v)
          ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).withDensity
            (fun y ↦ ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ (m + 1))))
          (riemannianVolume (𝓡 (m + 1)) (sphere (0 : E) 1)) :=
        ⟨(contMDiff_equatorialStereoInv (m := 0) v).continuous.measurable,
          map_withDensity_equatorialStereoInv (by omega) v⟩
      exact ((ae_withDensity_iff hmeas_w).1 (hmp.quasiMeasurePreserving.ae hu0)).mono fun y hy ↦
        hy (ne_of_gt (ENNReal.ofReal_pos.2 (by positivity)))
    have hae_min : (fun y ↦ min (w_rep y) 0) =ᵐ[volume.restrict (ball 0 1)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hw_u1, ae_restrict_of_ae hu0_eucl] with y hwy huy
      exact min_eq_right (hwy.symm ▸ mul_nonneg (Yamabe.bubble_pos one_pos 0 y).le huy)
    intro y hy
    have hmin0 := Measure.eqOn_open_of_ae_eq hae_min isOpen_ball
      (hw_cont.inf continuousOn_const) continuousOn_const hy
    exact min_eq_right_iff.1 hmin0
  obtain ⟨α_V, K_V, hα_V, -, hVH⟩ := hV_hold v
  obtain ⟨β, K_f, hβ_pos, hβ_lt1, hforcing_hold⟩ :=
    exists_holderOnWith_conformalForcing_ball hn c₀ hV v hα_V hα_dg hα_dg1 hVH hw_nonneg hw_hold_dg
  obtain ⟨hw_c2, hΔw⟩ := contDiffOn_preciseRepresentative_and_neg_laplacian_eq
    (n := m) hβ_pos hβ_lt1 hf_2 hweak hB₁Ω
    (fun y hy ↦ ⟨ball 0 1, isOpen_ball.mem_nhds hy, K_f, hforcing_hold⟩)
  exact ⟨w_rep, hw_c2, hw_nonneg, hw_u1, hΔw⟩

end RegularityBootstrap

section SmoothHolder

/-- Any `C¹` function `V : Sⁿ → ℝ` is locally Lipschitz (hence `1`-Hölder) in every equatorial
stereographic chart on `B(0, 1)`. -/
theorem contMDiff_one_localHolder_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    {V : sphere (0 : E) 1 → ℝ} (hV : ContMDiff (𝓡 n) 𝓘(ℝ) 1 V) (v : sphere (0 : E) 1) :
    ∃ α_V K_V : ℝ≥0, 0 < α_V ∧ α_V ≤ 1 ∧
      HolderOnWith K_V α_V (fun y ↦ V (equatorialStereoInv (n := n) v y)) (ball 0 1) := by
  have hVc1 : ContDiff ℝ 1 (fun y ↦ V (equatorialStereoInv v y)) :=
    (hV.comp (contMDiff_equatorialStereoInv v)).contDiff
  obtain ⟨K, -, hH, -⟩ := contDiff_holderOnWith_closedBall hVc1 0 1 1 le_rfl
  exact ⟨1, K, one_pos, le_rfl, hH.mono ball_subset_closedBall⟩

end SmoothHolder

end TauCeti.Manifold.SobolevH1

end
