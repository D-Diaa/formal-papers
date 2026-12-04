/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.MabuchiEnergy.DelignePairing
public import PaperLib.Geometry.ComplexGeometricAnalysis.SlopeStability.HermitianEinstein
public import TauCeti.Geometry.Manifold.Instances.OnePoint.LineBundle

import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerBochner
import TauCeti.Geometry.Manifold.VectorBundle.Prod

/-!
# Non-Polystable Sharpness Witness `𝒪(1) ⊕ 𝒪(-1)` over `OnePoint ℂ` (under standard Lean axioms)

Under standard Lean axioms, hypothesis-sharpness witness for the Donaldson–Uhlenbeck–Yau
correspondence: constructs
the split rank-2 holomorphic vector bundle `𝒪(1) ⊕ 𝒪(-1)` (`OnePointTwistOneProdNegOne`) over
`OnePoint ℂ` with the Fubini–Study Kähler form and proves via the Kähler–Bochner vanishing theorems
and a Riesz-dual anti-holomorphic section that it admits no Hermitian–Einstein metric.

## Main declarations

- `TauCeti.OnePointTwistOneProdNegOne`,
  `TauCeti.twistOneProdNegOne_not_admitsHermitianEinsteinMetric`.
-/

@[expose] public section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle MeasureTheory Set VectorField
open scoped ContDiff InnerProductSpace Manifold Topology TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

section TwistOneProdNegOneSharpness

/-- Direct-sum holomorphic vector bundle `𝒪(1) ⊕ 𝒪(-1)` over `OnePoint ℂ`. -/
abbrev OnePointTwistOneProdNegOne : OnePoint ℂ → Type :=
  (OnePoint.twistCore (𝕜 := ℂ) 1).Fiber ×ᵇ (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber

/-- `C^∞` vector-bundle core instance for `OnePoint.twistCore k` at smoothness `∞`. -/
local instance instTwistCoreIsContMDiffTop (k : ℤ) :
    (OnePoint.twistCore (𝕜 := ℂ) k).IsContMDiff 𝓘(ℂ, ℂ) ∞ where
  contMDiffOn_coordChange i j :=
    ((OnePoint.isContMDiff_twistCore (𝕜 := ℂ) k).contMDiffOn_coordChange i j).of_le (by simp)

/-- Real scalar continuity on fibers of `𝒪(1) ⊕ 𝒪(-1)` over `OnePoint ℂ`. -/
local instance instContinuousSMulRealTwistSum (x : OnePoint ℂ) :
    ContinuousSMul ℝ (OnePointTwistOneProdNegOne x) :=
  inferInstanceAs (ContinuousSMul ℝ (ℂ × ℂ))

/-- Real vector-bundle instance on the direct sum `𝒪(1) ⊕ 𝒪(-1)` over `OnePoint ℂ`. -/
local instance instVectorBundleRealTwistSum :
    VectorBundle ℝ (ℂ × ℂ) OnePointTwistOneProdNegOne :=
  VectorBundle.restrictScalars ℝ ℂ (ℂ × ℂ) OnePointTwistOneProdNegOne

/-- Smooth real vector-bundle instance on `𝒪(1) ⊕ 𝒪(-1)` over `OnePoint ℂ`. -/
local instance instContMDiffVectorBundleRealTwistSum :
    ContMDiffVectorBundle ∞ (ℂ × ℂ) OnePointTwistOneProdNegOne 𝓘(ℝ, ℂ) :=
  contMDiffVectorBundle_restrictScalars_real ℂ (ℂ × ℂ) OnePointTwistOneProdNegOne

private def twistSumHermitianForm
    (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ (ℂ × ℂ) OnePointTwistOneProdNegOne)
    (p : OnePoint ℂ) (u w : OnePointTwistOneProdNegOne p) : ℂ :=
  (h.inner p u w : ℂ) + Complex.I * (h.inner p (Complex.I • u) w : ℂ)

private theorem twistSumHermitianForm_add_left
    (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ (ℂ × ℂ) OnePointTwistOneProdNegOne)
    (p : OnePoint ℂ) (u₁ u₂ w : OnePointTwistOneProdNegOne p) :
    twistSumHermitianForm h p (u₁ + u₂) w =
      twistSumHermitianForm h p u₁ w + twistSumHermitianForm h p u₂ w := by
  dsimp only [twistSumHermitianForm]
  rw [smul_add, map_add, map_add, add_apply, add_apply]; push_cast; ring

private theorem twistSumHermitianForm_add_right
    (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ (ℂ × ℂ) OnePointTwistOneProdNegOne)
    (p : OnePoint ℂ) (u w₁ w₂ : OnePointTwistOneProdNegOne p) :
    twistSumHermitianForm h p u (w₁ + w₂) =
      twistSumHermitianForm h p u w₁ + twistSumHermitianForm h p u w₂ := by
  dsimp only [twistSumHermitianForm]; rw [map_add, map_add]; push_cast; ring

private theorem twistSumHermitianForm_sub_left
    (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ (ℂ × ℂ) OnePointTwistOneProdNegOne)
    (p : OnePoint ℂ) (u₁ u₂ w : OnePointTwistOneProdNegOne p) :
    twistSumHermitianForm h p (u₁ - u₂) w =
      twistSumHermitianForm h p u₁ w - twistSumHermitianForm h p u₂ w := by
  dsimp only [twistSumHermitianForm]
  rw [smul_sub, map_sub, map_sub, sub_apply, sub_apply]; push_cast; ring

private theorem twistSumHermitianForm_sub_right
    (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ (ℂ × ℂ) OnePointTwistOneProdNegOne)
    (p : OnePoint ℂ) (u w₁ w₂ : OnePointTwistOneProdNegOne p) :
    twistSumHermitianForm h p u (w₁ - w₂) =
      twistSumHermitianForm h p u w₁ - twistSumHermitianForm h p u w₂ := by
  dsimp only [twistSumHermitianForm]; rw [map_sub, map_sub]; push_cast; ring

private theorem twistSumHermitianForm_smul_left
    (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ (ℂ × ℂ) OnePointTwistOneProdNegOne)
    (p : OnePoint ℂ) (c : ℂ) (u w : OnePointTwistOneProdNegOne p) :
    twistSumHermitianForm h p (c • u) w = star c * twistSumHermitianForm h p u w := by
  have hcoe (r : ℝ) (v : OnePointTwistOneProdNegOne p) : (r : ℂ) • v = r • v := by
    rw [← Complex.coe_algebraMap, algebraMap_smul]
  have hdecomp : c • u = c.re • u + c.im • (Complex.I • u) := by
    rw [← hcoe, ← hcoe, smul_smul, ← add_smul, Complex.re_add_im]
  have hII (v : OnePointTwistOneProdNegOne p) : Complex.I • (Complex.I • v) = -v := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hre (r : ℝ) (v : OnePointTwistOneProdNegOne p) :
      twistSumHermitianForm h p (r • v) w = r * twistSumHermitianForm h p v w := by
    dsimp only [twistSumHermitianForm]
    rw [smul_comm Complex.I r, map_smul, map_smul, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    push_cast; ring
  have hIm (v : OnePointTwistOneProdNegOne p) :
      twistSumHermitianForm h p (Complex.I • v) w = -Complex.I * twistSumHermitianForm h p v w := by
    dsimp only [twistSumHermitianForm]; rw [hII, map_neg, neg_apply]; apply Complex.ext <;> simp
  rw [hdecomp, twistSumHermitianForm_add_left, hre, hre, hIm]; apply Complex.ext <;> simp

private theorem twistSumHermitianForm_smul_right
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ (ℂ × ℂ) OnePointTwistOneProdNegOne}
    (hI : ∀ x (u w : OnePointTwistOneProdNegOne x),
      h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (p : OnePoint ℂ) (c : ℂ) (u w : OnePointTwistOneProdNegOne p) :
    twistSumHermitianForm h p u (c • w) = c * twistSumHermitianForm h p u w := by
  have hcoe (r : ℝ) (v : OnePointTwistOneProdNegOne p) : (r : ℂ) • v = r • v := by
    rw [← Complex.coe_algebraMap, algebraMap_smul]
  have hdecomp : c • w = c.re • w + c.im • (Complex.I • w) := by
    rw [← hcoe, ← hcoe, smul_smul, ← add_smul, Complex.re_add_im]
  have hI_anti (v₁ v₂ : OnePointTwistOneProdNegOne p) :
      h.inner p v₁ (Complex.I • v₂) = -h.inner p (Complex.I • v₁) v₂ := by
    have := hI p v₁ (Complex.I • v₂)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at this; linarith
  have hre (r : ℝ) (v : OnePointTwistOneProdNegOne p) :
      twistSumHermitianForm h p u (r • v) = r * twistSumHermitianForm h p u v := by
    dsimp only [twistSumHermitianForm]; rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    push_cast; ring
  have hIm (v : OnePointTwistOneProdNegOne p) :
      twistSumHermitianForm h p u (Complex.I • v) = Complex.I * twistSumHermitianForm h p u v := by
    dsimp only [twistSumHermitianForm]; rw [hI_anti, hI p u v]; apply Complex.ext <;> simp
  rw [hdecomp, twistSumHermitianForm_add_right, hre, hre, hIm]; apply Complex.ext <;> simp; ring

private theorem twistSumHermitianForm_conj
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ (ℂ × ℂ) OnePointTwistOneProdNegOne}
    (hI : ∀ x (u w : OnePointTwistOneProdNegOne x),
      h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (p : OnePoint ℂ) (u w : OnePointTwistOneProdNegOne p) :
    star (twistSumHermitianForm h p u w) = twistSumHermitianForm h p w u := by
  dsimp only [twistSumHermitianForm]
  have hI_anti : h.inner p (Complex.I • w) u = -h.inner p (Complex.I • u) w := by
    rw [h.symm p (Complex.I • w) u]
    have := hI p u (Complex.I • w)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at this; linarith
  rw [h.symm p w u, hI_anti]; apply Complex.ext <;> simp

private theorem twistSumHermitianForm_self_eq_zero
    (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ (ℂ × ℂ) OnePointTwistOneProdNegOne)
    (p : OnePoint ℂ) {u : OnePointTwistOneProdNegOne p}
    (hu : twistSumHermitianForm h p u u = 0) : u = 0 := by
  by_contra hne
  have hre := congrArg Complex.re hu
  simp only [twistSumHermitianForm, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.zero_re, mul_zero, zero_mul,
    sub_zero, add_zero] at hre
  exact (h.pos p u hne).ne' hre

private theorem twistSumHermitianForm_gram_ne_zero
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ (ℂ × ℂ) OnePointTwistOneProdNegOne}
    (hI : ∀ x (u w : OnePointTwistOneProdNegOne x),
      h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (p : OnePoint ℂ) (u₁ u₂ : OnePointTwistOneProdNegOne p)
    (hlin : ∀ a b : ℂ, a • u₁ + b • u₂ = 0 → a = 0 ∧ b = 0) :
    twistSumHermitianForm h p u₁ u₁ * twistSumHermitianForm h p u₂ u₂ -
      twistSumHermitianForm h p u₁ u₂ * twistSumHermitianForm h p u₂ u₁ ≠ 0 := by
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦
    one_ne_zero (hlin 1 0 (by rw [one_smul, zero_smul, add_zero]; exact h0)).1
  have ha_ne : twistSumHermitianForm h p u₁ u₁ ≠ 0 :=
    fun h0 ↦ hu₁_ne (twistSumHermitianForm_self_eq_zero h p h0)
  let w : OnePointTwistOneProdNegOne p :=
    twistSumHermitianForm h p u₁ u₁ • u₂ - twistSumHermitianForm h p u₁ u₂ • u₁
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have h' : (-twistSumHermitianForm h p u₁ u₂) • u₁ +
        twistSumHermitianForm h p u₁ u₁ • u₂ = 0 := by
      calc (-twistSumHermitianForm h p u₁ u₂) • u₁ + twistSumHermitianForm h p u₁ u₁ • u₂
          = twistSumHermitianForm h p u₁ u₁ • u₂ - twistSumHermitianForm h p u₁ u₂ • u₁ := by
            rw [neg_smul, add_comm, ← sub_eq_add_neg]
        _ = 0 := h0
    exact ha_ne (hlin (-twistSumHermitianForm h p u₁ u₂) (twistSumHermitianForm h p u₁ u₁) h').2
  have hww : twistSumHermitianForm h p w w =
      star (twistSumHermitianForm h p u₁ u₁) *
        (twistSumHermitianForm h p u₁ u₁ * twistSumHermitianForm h p u₂ u₂ -
          twistSumHermitianForm h p u₁ u₂ * twistSumHermitianForm h p u₂ u₁) := by
    dsimp only [w]
    rw [twistSumHermitianForm_sub_left, twistSumHermitianForm_sub_right,
      twistSumHermitianForm_sub_right, twistSumHermitianForm_smul_left,
      twistSumHermitianForm_smul_left, twistSumHermitianForm_smul_left,
      twistSumHermitianForm_smul_left, twistSumHermitianForm_smul_right hI,
      twistSumHermitianForm_smul_right hI, twistSumHermitianForm_smul_right hI,
      twistSumHermitianForm_smul_right hI, twistSumHermitianForm_conj hI p u₁ u₂]
    ring
  intro hD0; rw [hD0, mul_zero] at hww
  exact hw_ne (twistSumHermitianForm_self_eq_zero h p hww)

private def twistSumFrame₁ (p₀ p : OnePoint ℂ) : OnePointTwistOneProdNegOne p :=
  (OnePoint.twistTransition (𝕜 := ℂ) 1 p₀ p p, (0 : ℂ))

private def twistSumFrame₂ (p₀ p : OnePoint ℂ) : OnePointTwistOneProdNegOne p :=
  ((0 : ℂ), OnePoint.twistTransition (𝕜 := ℂ) (-1) p₀ p p)

private def twistSumFst {p : OnePoint ℂ} (w : OnePointTwistOneProdNegOne p) : ℂ := w.1

private def twistSumSnd {p : OnePoint ℂ} (w : OnePointTwistOneProdNegOne p) : ℂ := w.2

private def twistSumRieszDual
    (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ (ℂ × ℂ) OnePointTwistOneProdNegOne)
    (p : OnePoint ℂ) : OnePointTwistOneProdNegOne p :=
  let b₁ : OnePointTwistOneProdNegOne p := ((1 : ℂ), (0 : ℂ))
  let b₂ : OnePointTwistOneProdNegOne p := ((0 : ℂ), (1 : ℂ))
  let det : ℂ := twistSumHermitianForm h p b₁ b₁ * twistSumHermitianForm h p b₂ b₂ -
    twistSumHermitianForm h p b₁ b₂ * twistSumHermitianForm h p b₂ b₁
  let f : ℂ := OnePoint.identitySection (𝕜 := ℂ) p
  ((star (-(twistSumHermitianForm h p b₂ b₁ * f) / det) : ℂ),
   (star (twistSumHermitianForm h p b₁ b₁ * f / det) : ℂ))

private theorem twistSumRieszDual_inner
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ (ℂ × ℂ) OnePointTwistOneProdNegOne}
    (hI : ∀ x (u w : OnePointTwistOneProdNegOne x),
      h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (p : OnePoint ℂ) (w : OnePointTwistOneProdNegOne p) :
    twistSumHermitianForm h p (twistSumRieszDual h p) w =
      OnePoint.identitySection (𝕜 := ℂ) p * twistSumSnd w := by
  let b₁ : OnePointTwistOneProdNegOne p := ((1 : ℂ), (0 : ℂ))
  let b₂ : OnePointTwistOneProdNegOne p := ((0 : ℂ), (1 : ℂ))
  let a := twistSumHermitianForm h p b₁ b₁; let b := twistSumHermitianForm h p b₁ b₂
  let c := twistSumHermitianForm h p b₂ b₁; let d := twistSumHermitianForm h p b₂ b₂
  let det : ℂ := a * d - b * c
  have hdet : det ≠ 0 := twistSumHermitianForm_gram_ne_zero hI p b₁ b₂ fun α β hab ↦
    ⟨by have h1 : α * 1 + β * 0 = 0 := congrArg Prod.fst hab; simpa using h1,
     by have h2 : α * 0 + β * 1 = 0 := congrArg Prod.snd hab; simpa using h2⟩
  let f : ℂ := OnePoint.identitySection (𝕜 := ℂ) p
  have hξ_lin : twistSumRieszDual h p =
      (star (-(c * f) / det) : ℂ) • b₁ + (star (a * f / det) : ℂ) • b₂ := by
    apply Prod.ext
    · change (star (-(c * f) / det) : ℂ) =
        (star (-(c * f) / det) : ℂ) * 1 + (star (a * f / det) : ℂ) * 0; ring
    · change (star (a * f / det) : ℂ) =
        (star (-(c * f) / det) : ℂ) * 0 + (star (a * f / det) : ℂ) * 1; ring
  have hw_lin : w = twistSumFst w • b₁ + twistSumSnd w • b₂ := by
    apply Prod.ext
    · change twistSumFst w = twistSumFst w * 1 + twistSumSnd w * 0; ring
    · change twistSumSnd w = twistSumFst w * 0 + twistSumSnd w * 1; ring
  have h1 : twistSumHermitianForm h p (twistSumRieszDual h p) b₁ = 0 := by
    rw [hξ_lin, twistSumHermitianForm_add_left, twistSumHermitianForm_smul_left,
      twistSumHermitianForm_smul_left, star_star, star_star]
    change -(c * f) / det * a + a * f / det * c = 0; field_simp [hdet]; ring
  have h2 : twistSumHermitianForm h p (twistSumRieszDual h p) b₂ = f := by
    rw [hξ_lin, twistSumHermitianForm_add_left, twistSumHermitianForm_smul_left,
      twistSumHermitianForm_smul_left, star_star, star_star]
    change -(c * f) / det * b + a * f / det * d = f
    rw [show -(c * f) / det * b + a * f / det * d = f * (a * d - b * c) / (a * d - b * c) by
      dsimp only [det]; ring, mul_div_cancel_right₀ _ hdet]
  conv_lhs => rw [hw_lin]
  rw [twistSumHermitianForm_add_right, twistSumHermitianForm_smul_right hI,
    twistSumHermitianForm_smul_right hI, h1, h2]; ring

private theorem twistSum_baseSet (p₀ : OnePoint ℂ) :
    (trivializationAt (ℂ × ℂ) OnePointTwistOneProdNegOne p₀).baseSet = (chartAt ℂ p₀).source := by
  change ((OnePoint.twistCore (𝕜 := ℂ) 1).localTriv
      ((OnePoint.twistCore (𝕜 := ℂ) 1).indexAt p₀)).baseSet ∩
    ((OnePoint.twistCore (𝕜 := ℂ) (-1)).localTriv
      ((OnePoint.twistCore (𝕜 := ℂ) (-1)).indexAt p₀)).baseSet = (chartAt ℂ p₀).source
  rw [OnePoint.twistCore_indexAt, OnePoint.twistCore_indexAt,
    OnePoint.twistCore_localTriv_baseSet, OnePoint.twistCore_localTriv_baseSet, inter_self]

private theorem twistSum_triv_symm (p₀ p : OnePoint ℂ) (hp : p ∈ (chartAt ℂ p₀).source)
    (v : ℂ × ℂ) :
    (trivializationAt (ℂ × ℂ) OnePointTwistOneProdNegOne p₀).symm p v =
      v.1 • twistSumFrame₁ p₀ p + v.2 • twistSumFrame₂ p₀ p := by
  have hmem : p ∈ (trivializationAt (ℂ × ℂ) OnePointTwistOneProdNegOne p₀).baseSet := by
    rwa [twistSum_baseSet]
  have hprod : (trivializationAt (ℂ × ℂ) OnePointTwistOneProdNegOne p₀).symm p v =
      ((trivializationAt ℂ (OnePoint.twistCore (𝕜 := ℂ) 1).Fiber p₀).symm p v.1,
       (trivializationAt ℂ (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber p₀).symm p v.2) := by
    rw [Trivialization.symm_apply _ hmem]
    exact cast_eq (rfl : OnePointTwistOneProdNegOne p = OnePointTwistOneProdNegOne p) _
  rw [hprod]; apply Prod.ext
  · have h1 := VectorBundleCore.localTriv_symm_apply (OnePoint.twistCore (𝕜 := ℂ) 1)
      (i := p₀) (b := p) (by rwa [OnePoint.twistCore_localTriv_baseSet]) v.1
    rw [OnePoint.twistCore_indexAt, OnePoint.twistCore_coordChange_apply] at h1
    change ((OnePoint.twistCore (𝕜 := ℂ) 1).localTriv
        ((OnePoint.twistCore (𝕜 := ℂ) 1).indexAt p₀)).symm p v.1 = _
    rw [OnePoint.twistCore_indexAt, h1]
    change OnePoint.twistTransition (𝕜 := ℂ) 1 p₀ p p * v.1 =
      v.1 * OnePoint.twistTransition (𝕜 := ℂ) 1 p₀ p p + v.2 * (0 : ℂ); ring
  · have h2 := VectorBundleCore.localTriv_symm_apply (OnePoint.twistCore (𝕜 := ℂ) (-1))
      (i := p₀) (b := p) (by rwa [OnePoint.twistCore_localTriv_baseSet]) v.2
    rw [OnePoint.twistCore_indexAt, OnePoint.twistCore_coordChange_apply] at h2
    change ((OnePoint.twistCore (𝕜 := ℂ) (-1)).localTriv
        ((OnePoint.twistCore (𝕜 := ℂ) (-1)).indexAt p₀)).symm p v.2 = _
    rw [OnePoint.twistCore_indexAt, h2]
    change OnePoint.twistTransition (𝕜 := ℂ) (-1) p₀ p p * v.2 =
      v.1 * (0 : ℂ) + v.2 * OnePoint.twistTransition (𝕜 := ℂ) (-1) p₀ p p; ring

private theorem twistSum_triv_apply (p₀ p : OnePoint ℂ) (hp : p ∈ (chartAt ℂ p₀).source)
    (c₁ c₂ : ℂ) :
    (trivializationAt (ℂ × ℂ) OnePointTwistOneProdNegOne p₀
      ⟨p, c₁ • twistSumFrame₁ p₀ p + c₂ • twistSumFrame₂ p₀ p⟩).2 = (c₁, c₂) := by
  have hmem : p ∈ (trivializationAt (ℂ × ℂ) OnePointTwistOneProdNegOne p₀).baseSet := by
    rwa [twistSum_baseSet]
  rw [← twistSum_triv_symm p₀ p hp (c₁, c₂)]
  exact congrArg Prod.snd
    ((trivializationAt (ℂ × ℂ) OnePointTwistOneProdNegOne p₀).apply_mk_symm hmem (c₁, c₂))

private theorem contMDiffOn_identitySection_mul_snd_frame₂ (p₀ : OnePoint ℂ) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞
      (fun p ↦ OnePoint.identitySection (𝕜 := ℂ) p * twistSumSnd (twistSumFrame₂ p₀ p))
      (chartAt ℂ p₀).source := by
  induction p₀ using OnePoint.rec with
  | infty =>
    refine (contMDiffOn_const (c := (1 : ℂ))).congr fun p hp ↦ ?_
    induction p using OnePoint.rec with
    | infty =>
      change OnePoint.identitySection (𝕜 := ℂ) OnePoint.infty *
        OnePoint.twistTransition (𝕜 := ℂ) (-1) OnePoint.infty OnePoint.infty OnePoint.infty = 1
      rw [OnePoint.twistTransition_self]; simp
    | coe z =>
      have hz : z ≠ 0 := by simpa using hp
      change OnePoint.identitySection (𝕜 := ℂ) (z : OnePoint ℂ) *
        OnePoint.twistTransition (𝕜 := ℂ) (-1) OnePoint.infty (z : OnePoint ℂ)
          (z : OnePoint ℂ) = 1
      rw [OnePoint.twistTransition_infty_coe]; simp [hz]
  | coe z₀ =>
    refine contMDiffOn_chart.congr fun p hp ↦ ?_
    induction p using OnePoint.rec with
    | infty => simp at hp
    | coe z =>
      change OnePoint.identitySection (𝕜 := ℂ) (z : OnePoint ℂ) *
        OnePoint.twistTransition (𝕜 := ℂ) (-1) (z₀ : OnePoint ℂ) (z : OnePoint ℂ)
          (z : OnePoint ℂ) = _
      rw [OnePoint.twistTransition_coe_coe]; simp

private theorem contMDiffOn_twistSumFrame_holo (p₀ : OnePoint ℂ) (v : ℂ × ℂ) :
    ContMDiffOn 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ × ℂ)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (ℂ × ℂ) p
        (v.1 • twistSumFrame₁ p₀ p + v.2 • twistSumFrame₂ p₀ p))
      (chartAt ℂ p₀).source := by
  rw [(trivializationAt (ℂ × ℂ) OnePointTwistOneProdNegOne p₀).contMDiffOn_section_iff
    (IB := 𝓘(ℂ, ℂ)) (chartAt ℂ p₀).open_source (by rw [twistSum_baseSet])]
  exact contMDiffOn_const.congr fun p hp ↦ twistSum_triv_apply p₀ p hp v.1 v.2

private theorem contMDiff_twistSumRieszDual
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ (ℂ × ℂ) OnePointTwistOneProdNegOne}
    (hI : ∀ x (u w : OnePointTwistOneProdNegOne x),
      h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ × ℂ)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (ℂ × ℂ) p (twistSumRieszDual h p)) := fun p₀ ↦ by
  let U := (chartAt ℂ p₀).source
  have hU : IsOpen U := (chartAt ℂ p₀).open_source
  have hp₀U : p₀ ∈ U := mem_chart_source ℂ p₀
  have he_smooth (u : Π p, OnePointTwistOneProdNegOne p)
      (hu : ContMDiffOn 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ × ℂ)) ∞
        (fun p ↦ Bundle.TotalSpace.mk' (ℂ × ℂ) p (u p)) U) :
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ × ℂ)) ∞
        (fun p ↦ Bundle.TotalSpace.mk' (ℂ × ℂ) p (u p)) U :=
    fun p hp ↦ by simpa using (hu p hp).restrictScalars ℝ
  have hinner_smooth (u w : Π p, OnePointTwistOneProdNegOne p)
      (hu : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ × ℂ)) ∞
        (fun p ↦ Bundle.TotalSpace.mk' (ℂ × ℂ) p (u p)) U)
      (hw : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ × ℂ)) ∞
        (fun p ↦ Bundle.TotalSpace.mk' (ℂ × ℂ) p (w p)) U) :
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun p ↦ twistSumHermitianForm h p (u p) (w p)) U := by
    have hre := contMDiffOn_metric_inner h hu hw
    have hIu : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ × ℂ)) ∞
        (fun p ↦ Bundle.TotalSpace.mk' (ℂ × ℂ) p (Complex.I • u p)) U :=
      fun p hp ↦ (contMDiffWithinAt_const (c := Complex.I)).smul_totalSpace (hu p hp)
    exact (Complex.ofRealCLM.contMDiff.comp_contMDiffOn hre).add
      ((Complex.I • Complex.ofRealCLM).contMDiff.comp_contMDiffOn
        (contMDiffOn_metric_inner h hIu hw))
  have he₁ℝ := he_smooth (twistSumFrame₁ p₀)
    ((contMDiffOn_twistSumFrame_holo p₀ (1, 0)).congr fun p _ ↦ by simp)
  have he₂ℝ := he_smooth (twistSumFrame₂ p₀)
    ((contMDiffOn_twistSumFrame_holo p₀ (0, 1)).congr fun p _ ↦ by simp)
  let g₁₁ : OnePoint ℂ → ℂ :=
    fun p ↦ twistSumHermitianForm h p (twistSumFrame₁ p₀ p) (twistSumFrame₁ p₀ p)
  let g₁₂ : OnePoint ℂ → ℂ :=
    fun p ↦ twistSumHermitianForm h p (twistSumFrame₁ p₀ p) (twistSumFrame₂ p₀ p)
  let g₂₁ : OnePoint ℂ → ℂ :=
    fun p ↦ twistSumHermitianForm h p (twistSumFrame₂ p₀ p) (twistSumFrame₁ p₀ p)
  let g₂₂ : OnePoint ℂ → ℂ :=
    fun p ↦ twistSumHermitianForm h p (twistSumFrame₂ p₀ p) (twistSumFrame₂ p₀ p)
  let f₂ : OnePoint ℂ → ℂ :=
    fun p ↦ OnePoint.identitySection (𝕜 := ℂ) p * twistSumSnd (twistSumFrame₂ p₀ p)
  let D : OnePoint ℂ → ℂ := fun p ↦ g₁₁ p * g₂₂ p - g₁₂ p * g₂₁ p
  have hD_ne (p : OnePoint ℂ) (hp : p ∈ U) : D p ≠ 0 :=
    twistSumHermitianForm_gram_ne_zero hI p (twistSumFrame₁ p₀ p) (twistSumFrame₂ p₀ p)
      fun a b hab ↦ by
        have h0 := twistSum_triv_apply p₀ p hp a b; rw [hab] at h0
        have hzero : (trivializationAt (ℂ × ℂ) OnePointTwistOneProdNegOne p₀
            ⟨p, (0 : OnePointTwistOneProdNegOne p)⟩).2 = 0 :=
          ((trivializationAt (ℂ × ℂ) OnePointTwistOneProdNegOne p₀).linear ℂ
            (by rwa [twistSum_baseSet])).map_zero
        rw [hzero] at h0; exact ⟨congrArg Prod.fst h0.symm, congrArg Prod.snd h0.symm⟩
  let c₁ : OnePoint ℂ → ℂ := fun p ↦ Complex.conjCLE (-(g₂₁ p * f₂ p) / D p)
  let c₂ : OnePoint ℂ → ℂ := fun p ↦ Complex.conjCLE (g₁₁ p * f₂ p / D p)
  have hξ_eq (p : OnePoint ℂ) (hp : p ∈ U) :
      twistSumRieszDual h p = c₁ p • twistSumFrame₁ p₀ p + c₂ p • twistSumFrame₂ p₀ p := by
    let w : OnePointTwistOneProdNegOne p := c₁ p • twistSumFrame₁ p₀ p + c₂ p • twistSumFrame₂ p₀ p
    have hD := hD_ne p hp
    have h1 : twistSumHermitianForm h p w (twistSumFrame₁ p₀ p) = 0 := by
      simp only [w, twistSumHermitianForm_add_left, twistSumHermitianForm_smul_left, c₁, c₂,
        Complex.conjCLE_apply, Complex.star_def, starRingEnd_self_apply]
      change -(g₂₁ p * f₂ p) / D p * g₁₁ p + g₁₁ p * f₂ p / D p * g₂₁ p = 0
      field_simp [hD]; ring
    have h2 : twistSumHermitianForm h p w (twistSumFrame₂ p₀ p) = f₂ p := by
      simp only [w, twistSumHermitianForm_add_left, twistSumHermitianForm_smul_left, c₁, c₂,
        Complex.conjCLE_apply, Complex.star_def, starRingEnd_self_apply]
      change -(g₂₁ p * f₂ p) / D p * g₁₂ p + g₁₁ p * f₂ p / D p * g₂₂ p = f₂ p
      rw [show -(g₂₁ p * f₂ p) / D p * g₁₂ p + g₁₁ p * f₂ p / D p * g₂₂ p =
          f₂ p * (g₁₁ p * g₂₂ p - g₁₂ p * g₂₁ p) / (g₁₁ p * g₂₂ p - g₁₂ p * g₂₁ p) by
        dsimp only [D]; ring, mul_div_cancel_right₀ _ hD]
    have hd :
        twistSumHermitianForm h p (twistSumRieszDual h p - w) (twistSumRieszDual h p - w) = 0 := by
      have hcoord := twistSum_triv_symm p₀ p hp
        (trivializationAt (ℂ × ℂ) OnePointTwistOneProdNegOne p₀ ⟨p, twistSumRieszDual h p - w⟩).2
      rw [(trivializationAt (ℂ × ℂ) OnePointTwistOneProdNegOne p₀).symm_apply_apply_mk
        (by rwa [twistSum_baseSet]) (twistSumRieszDual h p - w)] at hcoord
      conv_lhs => rhs; rw [hcoord]
      rw [twistSumHermitianForm_add_right, twistSumHermitianForm_smul_right hI,
        twistSumHermitianForm_smul_right hI, twistSumHermitianForm_sub_left,
        twistSumHermitianForm_sub_left, twistSumRieszDual_inner hI, twistSumRieszDual_inner hI,
        h1, h2]
      simp [twistSumFrame₁, f₂, twistSumSnd]
    exact sub_eq_zero.mp (twistSumHermitianForm_self_eq_zero h p hd)
  have hmulℝ {a b : OnePoint ℂ → ℂ} (ha : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a U)
      (hb : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b U) :
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun p ↦ a p * b p) U :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp_contMDiffOn (ha.prodMk_space hb)
  have hdivℝ {a b : OnePoint ℂ → ℂ} (ha : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a U)
      (hb : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b U) (hb0 : ∀ p ∈ U, b p ≠ 0) :
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun p ↦ a p / b p) U :=
    (hmulℝ ha fun p hp ↦ ((contDiffAt_inv (𝕜 := ℝ) (hb0 p hp)).contMDiffAt).comp_contMDiffWithinAt p
      (hb p hp)).congr fun p _ ↦ div_eq_mul_inv (a p) (b p)
  have hg₁₁ := hinner_smooth (twistSumFrame₁ p₀) (twistSumFrame₁ p₀) he₁ℝ he₁ℝ
  have hg₁₂ := hinner_smooth (twistSumFrame₁ p₀) (twistSumFrame₂ p₀) he₁ℝ he₂ℝ
  have hg₂₁ := hinner_smooth (twistSumFrame₂ p₀) (twistSumFrame₁ p₀) he₂ℝ he₁ℝ
  have hg₂₂ := hinner_smooth (twistSumFrame₂ p₀) (twistSumFrame₂ p₀) he₂ℝ he₂ℝ
  have hf₂ℝ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f₂ U := fun p hp ↦ by
    simpa using (contMDiffOn_identitySection_mul_snd_frame₂ p₀ p hp).restrictScalars ℝ
  have hD_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ D U := (hmulℝ hg₁₁ hg₂₂).sub (hmulℝ hg₁₂ hg₂₁)
  have hc₁ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c₁ U :=
    Complex.conjCLE.toContinuousLinearMap.contMDiff.comp_contMDiffOn
      (hdivℝ (hmulℝ hg₂₁ hf₂ℝ).neg hD_sm hD_ne)
  have hc₂ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c₂ U :=
    Complex.conjCLE.toContinuousLinearMap.contMDiff.comp_contMDiffOn
      (hdivℝ (hmulℝ hg₁₁ hf₂ℝ) hD_sm hD_ne)
  have hξ_on : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ × ℂ)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (ℂ × ℂ) p (twistSumRieszDual h p)) U := by
    rw [(trivializationAt (ℂ × ℂ) OnePointTwistOneProdNegOne p₀).contMDiffOn_section_iff
      (IB := 𝓘(ℝ, ℂ)) hU (by rw [twistSum_baseSet])]
    exact (hc₁.prodMk_space hc₂).congr fun p hp ↦ by rw [hξ_eq p hp, twistSum_triv_apply p₀ p hp]
  exact hξ_on.contMDiffAt (hU.mem_nhds hp₀U)

private theorem antiholomorphic_twistSumRieszDual
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ (ℂ × ℂ) OnePointTwistOneProdNegOne}
    {hI : ∀ x (u w : OnePointTwistOneProdNegOne x),
      h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, ℂ) (ℂ × ℂ) OnePointTwistOneProdNegOne}
    (hC : IsBundleChernConnection ℂ (ℂ × ℂ) OnePointTwistOneProdNegOne h hI cov)
    (x : OnePoint ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    cov (twistSumRieszDual h) x
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ) x v) =
      (-Complex.I) • cov (twistSumRieszDual h) x v := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)
  let U := (chartAt ℂ x).source
  have hU : IsOpen U := (chartAt ℂ x).open_source
  have hxU : x ∈ U := mem_chart_source ℂ x
  have hξℝ := (contMDiff_twistSumRieszDual hI).mdifferentiable (by simp) x
  have hhol_jcov (u : Π p, OnePointTwistOneProdNegOne p)
      (hu : ContMDiffOn 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ × ℂ)) ∞
        (fun p ↦ Bundle.TotalSpace.mk' (ℂ × ℂ) p (u p)) U) :
      MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ × ℂ))
          (fun p ↦ Bundle.TotalSpace.mk' (ℂ × ℂ) p (u p)) x ∧
        cov u x (J x v) = Complex.I • cov u x v := by
    have huℂ := hu.contMDiffAt (hU.mem_nhds hxU)
    have huℝ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ × ℂ))
        (fun p ↦ Bundle.TotalSpace.mk' (ℂ × ℂ) p (u p)) x := by
      simpa using (huℂ.restrictScalars ℝ).mdifferentiableAt (by simp)
    refine ⟨huℝ, ?_⟩
    have hloc : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ)
        (fun y ↦ (trivializationAt (ℂ × ℂ) OnePointTwistOneProdNegOne x ⟨y, u y⟩).2) x :=
      ((contMDiffAt_section_iff x).mp huℂ).mdifferentiableAt (by simp)
    have hps := (isPseudoholomorphicAt_ofComplexManifold_iff (E := ℂ) (E' := ℂ × ℂ)).mpr hloc
    have hdbar0 : holomorphicDbar ℂ (ℂ × ℂ) OnePointTwistOneProdNegOne u x = 0 := by
      apply ContinuousLinearMap.ext; intro w
      have hlin' : (mvfderiv 𝓘(ℝ, ℂ)
            (fun y ↦ (trivializationAt (ℂ × ℂ) OnePointTwistOneProdNegOne x ⟨y, u y⟩).2) x)
          (J x w) = Complex.I •
            (mvfderiv 𝓘(ℝ, ℂ)
              (fun y ↦ (trivializationAt (ℂ × ℂ) OnePointTwistOneProdNegOne x ⟨y, u y⟩).2) x)
            w := by
        rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
        exact (hps.mfderiv_apply_commute w).trans
          (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ × ℂ) _ _)
      rw [holomorphicDbar_apply, hlin', map_smul, smul_smul]; simp
    have h0 := hC.zeroOnePart_eq_holomorphicDbar huℝ
    rw [hdbar0] at h0
    simpa using (SmoothAlmostComplexStructure.isOneZeroForm_iff.mp
      (J.isOneZeroForm_iff_zeroOnePart_eq_zero.mpr h0)) v
  have hpair_zero (u : Π p, OnePointTwistOneProdNegOne p)
      (hu : ContMDiffOn 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ × ℂ)) ∞
        (fun p ↦ Bundle.TotalSpace.mk' (ℂ × ℂ) p (u p)) U)
      (hf : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞
        (fun p ↦ twistSumHermitianForm h p (twistSumRieszDual h p) (u p)) U) :
      twistSumHermitianForm h x (cov (twistSumRieszDual h) x (J x v) -
        (-Complex.I) • cov (twistSumRieszDual h) x v) (u x) = 0 := by
    obtain ⟨huℝ, hJu⟩ := hhol_jcov u hu
    have hderiv_v := hC.mvfderiv_hermitianInner hξℝ huℝ v
    have hderiv_Jv := hC.mvfderiv_hermitianInner hξℝ huℝ (J x v)
    have hfℂ := (hf.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)
    have hf_J : mvfderiv 𝓘(ℝ, ℂ)
        (fun p ↦ twistSumHermitianForm h p (twistSumRieszDual h p) (u p)) x (J x v) =
        Complex.I * mvfderiv 𝓘(ℝ, ℂ)
          (fun p ↦ twistSumHermitianForm h p (twistSumRieszDual h p) (u p)) x v := by
      have hps := (isPseudoholomorphicAt_ofComplexManifold_iff (E := ℂ) (E' := ℂ)).mpr hfℂ
      rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
      exact (hps.mfderiv_apply_commute v).trans
        (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) _ _)
    change mvfderiv 𝓘(ℝ, ℂ) (fun p ↦ twistSumHermitianForm h p (twistSumRieszDual h p) (u p)) x v =
      twistSumHermitianForm h x (cov (twistSumRieszDual h) x v) (u x) +
        twistSumHermitianForm h x (twistSumRieszDual h x) (cov u x v) at hderiv_v
    change mvfderiv 𝓘(ℝ, ℂ)
      (fun p ↦ twistSumHermitianForm h p (twistSumRieszDual h p) (u p)) x (J x v) =
      twistSumHermitianForm h x (cov (twistSumRieszDual h) x (J x v)) (u x) +
        twistSumHermitianForm h x (twistSumRieszDual h x) (cov u x (J x v)) at hderiv_Jv
    rw [hderiv_Jv, hderiv_v, hJu, twistSumHermitianForm_smul_right hI] at hf_J
    rw [twistSumHermitianForm_sub_left, twistSumHermitianForm_smul_left]
    simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg]
    linear_combination hf_J
  have h1 := hpair_zero (twistSumFrame₁ x)
    ((contMDiffOn_twistSumFrame_holo x (1, 0)).congr fun p _ ↦ by simp)
    ((contMDiffOn_const (c := (0 : ℂ))).congr fun p _ ↦ by
      simp [twistSumRieszDual_inner hI, twistSumFrame₁, twistSumSnd])
  have h2 := hpair_zero (twistSumFrame₂ x)
    ((contMDiffOn_twistSumFrame_holo x (0, 1)).congr fun p _ ↦ by simp)
    ((contMDiffOn_identitySection_mul_snd_frame₂ x).congr fun p _ ↦
      twistSumRieszDual_inner hI p (twistSumFrame₂ x p))
  let d : OnePointTwistOneProdNegOne x :=
    cov (twistSumRieszDual h) x (J x v) - (-Complex.I) • cov (twistSumRieszDual h) x v
  have hcoord := twistSum_triv_symm x x hxU
    (trivializationAt (ℂ × ℂ) OnePointTwistOneProdNegOne x ⟨x, d⟩).2
  rw [(trivializationAt (ℂ × ℂ) OnePointTwistOneProdNegOne x).symm_apply_apply_mk
    (by rwa [twistSum_baseSet]) d] at hcoord
  have hd0 : twistSumHermitianForm h x d d = 0 := by
    conv_lhs => rhs; rw [hcoord]
    rw [twistSumHermitianForm_add_right, twistSumHermitianForm_smul_right hI,
      twistSumHermitianForm_smul_right hI, h1, h2]
    ring
  exact sub_eq_zero.mp (twistSumHermitianForm_self_eq_zero h x hd0)

/-- **Sharpness (under standard Lean axioms) Counterexample 2 (polystability is sharp for HE
existence)**:
the rank-2 holomorphic vector bundle `𝒪(1) ⊕ 𝒪(-1)` over `(OnePoint ℂ, ω_FS)` admits NO smooth
Hermitian–Einstein metric. Proved under standard Lean axioms via the three-way Kähler Bochner
trichotomy
(`γ < 0`, `γ = 0`, `γ > 0`) applied to `(OnePoint.identitySection, 0)` and its chart-invariant
Riesz-dual anti-holomorphic section. -/
theorem twistOneProdNegOne_not_admitsHermitianEinsteinMetric :
    ¬ AdmitsHermitianEinsteinMetric (ℂ × ℂ) OnePointTwistOneProdNegOne
        OnePoint.isKahler_fubiniStudyForm := by
  rintro ⟨h, hI, γ, cov, hcov, hC, hHE⟩
  let s : Π p : OnePoint ℂ, OnePointTwistOneProdNegOne p :=
    fun p ↦ (OnePoint.identitySection (𝕜 := ℂ) p, (0 : ℂ))
  have hs : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ × ℂ)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (ℂ × ℂ) p (s p)) := fun p ↦ by
    rw [Bundle.contMDiffAt_totalSpace_prod_iff]
    refine ⟨(OnePoint.contMDiff_identitySection.of_le (by simp)) p, ?_⟩
    have h0 : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ∞
        (fun q ↦ TotalSpace.mk' ℂ (E := (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber) q (0 : ℂ)) := by
      rw [OnePoint.contMDiff_section_twistCore_iff]
      exact ⟨contMDiffOn_const, by simp [contMDiffOn_const]⟩
    exact h0 p
  have hs1_ne : s ((1 : ℂ) : OnePoint ℂ) ≠ 0 := by
    intro h0
    have h1 : (OnePoint.identitySection (𝕜 := ℂ) ((1 : ℂ) : OnePoint ℂ) : ℂ) = 0 :=
      congrArg Prod.fst h0
    simp at h1
  rcases lt_trichotomy γ 0 with hγ_neg | rfl | hγ_pos
  · exact hs1_ne (holomorphic_section_eq_zero_of_isHermitianEinstein_neg hC hγ_neg hHE hs
      ((1 : ℂ) : OnePoint ℂ))
  · have hconst := norm_sq_holomorphic_section_const_of_isHermitianEinstein_zero hC hHE hs
      ((1 : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ)
    have hs0 : s ((0 : ℂ) : OnePoint ℂ) = 0 := by
      change (OnePoint.identitySection (𝕜 := ℂ) ((0 : ℂ) : OnePoint ℂ), (0 : ℂ)) = (0, 0); simp
    rw [hs0, map_zero] at hconst
    exact (h.pos ((1 : ℂ) : OnePoint ℂ) (s ((1 : ℂ) : OnePoint ℂ)) hs1_ne).ne' hconst
  · have hξ1 := antiholomorphic_section_eq_zero_of_isHermitianEinstein_pos hC hγ_pos hHE
      (contMDiff_twistSumRieszDual hI) (antiholomorphic_twistSumRieszDual hC) ((1 : ℂ) : OnePoint ℂ)
    have hcontra := twistSumRieszDual_inner hI ((1 : ℂ) : OnePoint ℂ) ((0 : ℂ), (1 : ℂ))
    rw [hξ1] at hcontra
    simp [twistSumHermitianForm, twistSumSnd] at hcontra


end TwistOneProdNegOneSharpness

end TauCeti
end
