module

public import PaperLib.Analysis.BanachLocalTheory.ComplexLpDistance
public import PaperLib.Analysis.NormedSpace.UniformSmoothness
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.Convex.Uniform.Modulus

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Clarkson

/-!
# Hanner's Inequalities and Lindenstrauss Duality on Finite `ℓᵖ`

This module establishes the foundational isometric duality specialization and sharp two-vector
power inequalities on finite real `ℓᵖ` spaces `PiLp p (fun _ : ι ↦ ℝ)` for `[Fintype ι]`:

1. **Finite `ℓᵖ` duality and Lindenstrauss specialization**: using `PiLp.strongDualEquiv` from
   `PaperLib.Analysis.BanachLocalTheory.ComplexLpDistance`, we specialize Lindenstrauss's
   duality formula (`PiLp.modulusOfSmoothness_eq_sSup_holderConjugate`) and qualitative
   uniform-smoothness / uniform-convexity duality
   (`PiLp.isUniformlySmooth_iff_uniformConvexSpace_holderConjugate`).
2. **Sharp Hanner's inequalities** (`PiLp.norm_add_rpow_add_norm_sub_rpow_le` for `2 ≤ p < ∞`,
   `PiLp.le_norm_add_rpow_add_norm_sub_rpow` for `1 < p ≤ 2`), together with the two-vector
   Clarkson inequalities (`PiLp.norm_add_rpow_add_norm_sub_rpow_le_clarkson` for `2 ≤ p < ∞`,
   `PiLp.norm_add_rpow_add_norm_sub_rpow_le_two_mul` for `1 ≤ p ≤ 2`), and shared helper
   monotone/norm-power lemmas used by `PaperLib.Analysis.NormedSpace.LpHannerModuli`.

## Main declarations

* `PiLp.modulusOfSmoothness_eq_sSup_holderConjugate`,
  `PiLp.isUniformlySmooth_iff_uniformConvexSpace_holderConjugate`
* `PiLp.norm_add_rpow_add_norm_sub_rpow_le`, `PiLp.le_norm_add_rpow_add_norm_sub_rpow`
* `PiLp.norm_add_rpow_add_norm_sub_rpow_le_clarkson`,
  `PiLp.norm_add_rpow_add_norm_sub_rpow_le_two_mul`
-/

open Filter Metric Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace PiLp

/-! ### Finite `ℓᵖ` duality and Lindenstrauss specialization -/

section Duality

private lemma nontrivial_of_nonempty {ι : Type*} [Nonempty ι] (p : ℝ≥0∞) :
    Nontrivial (PiLp p (fun _ : ι ↦ ℝ)) := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨⟨PiLp.single p i₀ 1, 0, fun h ↦ ?_⟩⟩
  have := congrArg (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦ x i₀) h
  simp at this

variable {ι : Type*} [Fintype ι]

/-- **Lindenstrauss duality on finite `ℓᵖ` spaces.** For every nonempty finite index type `ι`,
Hölder conjugate exponents `1 ≤ p, q ≤ ∞`, and `τ ≥ 0`,
`ρ_{ℓ^p}(τ) = sup_{ε ∈ [0, 2]} (τ ε / 2 - δ_{ℓ^q}(ε))`. -/
public theorem modulusOfSmoothness_eq_sSup_holderConjugate [Nonempty ι]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    NormedSpace.modulusOfSmoothness (PiLp p (fun _ : ι ↦ ℝ)) τ =
      sSup ((fun ε : ℝ ↦ τ * ε / 2 -
        TauCeti.modulusOfConvexity (PiLp q (fun _ : ι ↦ ℝ)) ε) '' Icc 0 2) := by
  have : Nontrivial (PiLp p (fun _ : ι ↦ ℝ)) := nontrivial_of_nonempty p
  have : p.HolderConjugate q := hpq
  rw [NormedSpace.modulusOfSmoothness_eq_sSup_strongDual (𝕜 := ℝ) hτ]
  congr 1
  ext y
  simp only [Set.mem_image]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
  rw [(PiLp.strongDualEquiv ℝ ι p q).modulusOfConvexity_eq ε]

/-- Qualitative duality between uniform smoothness of `PiLp p (fun _ : ι ↦ ℝ)` and uniform
convexity of `PiLp q (fun _ : ι ↦ ℝ)` for Hölder conjugate exponents `1 ≤ p, q ≤ ∞`. -/
public theorem isUniformlySmooth_iff_uniformConvexSpace_holderConjugate
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) :
    NormedSpace.IsUniformlySmooth (PiLp p (fun _ : ι ↦ ℝ)) ↔
      UniformConvexSpace (PiLp q (fun _ : ι ↦ ℝ)) := by
  have : p.HolderConjugate q := hpq
  rw [NormedSpace.isUniformlySmooth_iff_uniformConvexSpace_strongDual (𝕜 := ℝ),
    TauCeti.uniformConvexSpace_iff_modulusOfConvexity_pos,
    TauCeti.uniformConvexSpace_iff_modulusOfConvexity_pos]
  refine forall₂_congr fun ε _ ↦ ?_
  rw [(PiLp.strongDualEquiv ℝ ι p q).modulusOfConvexity_eq ε]

end Duality

/-! ### Elementary power and convexity helpers for Hanner's inequalities -/

section ScalarHelpers

public lemma hasDerivAt_abs_rpow {q : ℝ} (hq : 1 < q) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ q) (q * |x| ^ (q - 1) * Real.sign x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hsub : HasDerivAt (fun t : ℝ ↦ (-t) ^ q) (q * (-x) ^ (q - 1) * (-1)) x := by
      have h := ((hasDerivAt_id x).neg).rpow_const (p := q) (Or.inl (neg_pos.mpr hx).ne')
      simpa [mul_comm, mul_assoc, mul_left_comm] using h
    refine (hsub.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [eventually_lt_nhds hx] with t ht
      rw [abs_of_neg ht]
    · rw [abs_of_neg hx, Real.sign_of_neg hx]
  · simp only [abs_zero, Real.zero_rpow (by linarith : q - 1 ≠ 0), mul_zero, Real.sign_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbd : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t⁻¹ • (|0 + t| ^ q - |0| ^ q)‖ ≤ |t| ^ (q - 1) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      rw [zero_add, abs_zero, Real.zero_rpow (by linarith), sub_zero, smul_eq_mul,
        norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      have htpos : 0 < |t| := abs_pos.mpr ht
      have heq : |t|⁻¹ * |t| ^ q = |t| ^ (q - 1) := by
        calc |t|⁻¹ * |t| ^ q = |t| ^ (-1 : ℝ) * |t| ^ q := by rw [Real.rpow_neg_one]
          _ = |t| ^ (q - 1) := by rw [← Real.rpow_add htpos, add_comm, sub_eq_add_neg]
      exact heq.le
    have h0 : Tendsto (fun t : ℝ ↦ |t| ^ (q - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ |t| ^ (q - 1)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
      have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      simpa [Real.zero_rpow (by linarith : q - 1 ≠ 0)] using h
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd h0)
  · have hsub : HasDerivAt (fun t : ℝ ↦ t ^ q) (q * x ^ (q - 1) * 1) x := by
      have h := (hasDerivAt_id x).rpow_const (p := q) (Or.inl hx.ne')
      simpa [mul_comm, mul_assoc, mul_left_comm] using h
    refine (hsub.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [eventually_gt_nhds hx] with t ht
      rw [abs_of_pos ht]
    · rw [abs_of_pos hx, Real.sign_of_pos hx]

private lemma abs_add_rpow_add_abs_sub_rpow_eq (r s q : ℝ) :
    |r + s| ^ q + |r - s| ^ q = (|r| + |s|) ^ q + |(|r| - |s|)| ^ q := by
  rcases le_total 0 r with hr | hr <;> rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hr, abs_of_nonneg hs, abs_of_nonneg (add_nonneg hr hs)]
  · rw [abs_of_nonneg hr, abs_of_nonpos hs, sub_neg_eq_add, add_comm]
    have h1 : |r + s| = |r - -s| := by rw [sub_neg_eq_add]
    have h2 : |r - s| = r + -s := by rw [sub_eq_add_neg, abs_of_nonneg (by linarith)]
    rw [h1, h2, add_comm]
  · rw [abs_of_nonpos hr, abs_of_nonneg hs]
    have h1 : |r + s| = |-r - s| := by rw [← abs_neg (r + s)]; ring_nf
    have h2 : |r - s| = |-r + s| := by rw [← abs_neg (r - s)]; ring_nf
    rw [h1, h2, abs_of_nonneg (add_nonneg (neg_nonneg.mpr hr) hs), add_comm]
  · rw [abs_of_nonpos hr, abs_of_nonpos hs]
    have h1 : |r + s| = |-r + -s| := by rw [← abs_neg (r + s)]; ring_nf
    have h2 : |r - s| = |-r - -s| := by rw [← abs_neg (r - s)]; ring_nf
    rw [h1, h2, abs_of_nonneg (add_nonneg (neg_nonneg.mpr hr) (neg_nonneg.mpr hs))]

public lemma abs_add_rpow_add_abs_sub_rpow_mono_right {q : ℝ} (hq : 1 ≤ q) (a : ℝ) :
    MonotoneOn (fun t : ℝ ↦ |a + t| ^ q + |a - t| ^ q) (Ici 0) := by
  let φ : ℝ → ℝ := fun t ↦ |a + t| ^ q + |a - t| ^ q
  have hconv1 : ConvexOn ℝ univ (fun t : ℝ ↦ |a + t| ^ q) := by
    refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
    have htri : |a + (α * x + β * y)| ≤ α * |a + x| + β * |a + y| := by
      have heq : a + (α * x + β * y) = α * (a + x) + β * (a + y) := by
        calc a + (α * x + β * y) = (α + β) * a + (α * x + β * y) := by rw [hαβ, one_mul]
          _ = α * (a + x) + β * (a + y) := by ring
      rw [heq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
    change |a + (α * x + β * y)| ^ q ≤ α * |a + x| ^ q + β * |a + y| ^ q
    calc |a + (α * x + β * y)| ^ q
        ≤ (α * |a + x| + β * |a + y|) ^ q :=
          Real.rpow_le_rpow (abs_nonneg _) htri (by linarith)
      _ ≤ α * |a + x| ^ q + β * |a + y| ^ q :=
          (convexOn_rpow hq).2 (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (abs_nonneg _)) hα hβ hαβ
  have hconv2 : ConvexOn ℝ univ (fun t : ℝ ↦ |a - t| ^ q) := by
    refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
    have htri : |a - (α * x + β * y)| ≤ α * |a - x| + β * |a - y| := by
      have heq : a - (α * x + β * y) = α * (a - x) + β * (a - y) := by
        calc a - (α * x + β * y) = (α + β) * a - (α * x + β * y) := by rw [hαβ, one_mul]
          _ = α * (a - x) + β * (a - y) := by ring
      rw [heq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
    change |a - (α * x + β * y)| ^ q ≤ α * |a - x| ^ q + β * |a - y| ^ q
    calc |a - (α * x + β * y)| ^ q
        ≤ (α * |a - x| + β * |a - y|) ^ q :=
          Real.rpow_le_rpow (abs_nonneg _) htri (by linarith)
      _ ≤ α * |a - x| ^ q + β * |a - y| ^ q :=
          (convexOn_rpow hq).2 (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (abs_nonneg _)) hα hβ hαβ
  have hconv : ConvexOn ℝ univ φ := hconv1.add hconv2
  have heven : ∀ t : ℝ, φ (-t) = φ t := fun t ↦ by
    dsimp [φ]
    rw [← sub_eq_add_neg, sub_neg_eq_add, add_comm]
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  rcases eq_or_lt_of_le (le_trans ht₁ ht₁₂) with h0 | ht₂_pos
  · have ht₁0 : t₁ = 0 := le_antisymm (ht₁₂.trans h0.symm.le) ht₁
    rw [ht₁0, ← h0]
  · set α := (t₂ + t₁) / (2 * t₂)
    set β := (t₂ - t₁) / (2 * t₂)
    have hα : 0 ≤ α := div_nonneg (by linarith [mem_Ici.mp ht₁]) (by linarith)
    have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr ht₁₂) (by linarith)
    have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [ht₂_pos.ne']; ring
    have hcomb : α • t₂ + β • (-t₂) = t₁ := by
      dsimp [α, β]
      field_simp [ht₂_pos.ne']; ring
    have hc := hconv.2 (mem_univ t₂) (mem_univ (-t₂)) hα hβ hαβ
    rw [hcomb, heven t₂, smul_eq_mul, smul_eq_mul, ← add_mul, hαβ, one_mul] at hc
    exact hc

public lemma abs_add_rpow_add_abs_sub_rpow_mono_left {q : ℝ} (hq : 1 ≤ q) (b : ℝ) :
    MonotoneOn (fun s : ℝ ↦ |s + b| ^ q + |s - b| ^ q) (Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  have h1 := abs_add_rpow_add_abs_sub_rpow_mono_right hq b hs₁ hs₂ hs₁₂
  simpa only [add_comm _ b, abs_sub_comm _ b] using h1

private noncomputable def hannerDerivFactor (q v : ℝ) : ℝ :=
  (1 + v) ^ (q - 1) + Real.sign (1 - v) * |1 - v| ^ (q - 1)

private lemma hannerDerivFactor_zero (q : ℝ) : hannerDerivFactor q 0 = 2 := by
  simp [hannerDerivFactor]; norm_num

public lemma continuous_sign_mul_abs_sub_rpow {q : ℝ} (hq : 1 < q) :
    Continuous (fun v : ℝ ↦ Real.sign (1 - v) * |1 - v| ^ (q - 1)) := by
  rw [continuous_iff_continuousAt]
  intro v
  rcases lt_trichotomy v 1 with hv | rfl | hv
  · have hconst : (fun w : ℝ ↦ Real.sign (1 - w) * |1 - w| ^ (q - 1)) =ᶠ[𝓝 v]
        (fun w : ℝ ↦ (1 - w) ^ (q - 1)) := by
      filter_upwards [eventually_lt_nhds hv] with w hw
      rw [Real.sign_of_pos (sub_pos.mpr hw), one_mul, abs_of_pos (sub_pos.mpr hw)]
    exact ((continuous_const.sub continuous_id).rpow_const
      (fun _ ↦ Or.inr (by linarith))).continuousAt.congr hconst.symm
  · have h0 : Tendsto (fun w : ℝ ↦ |1 - w| ^ (q - 1)) (𝓝 1) (𝓝 0) := by
      have hcont : Continuous (fun w : ℝ ↦ |1 - w| ^ (q - 1)) :=
        (continuous_const.sub continuous_id).abs.rpow_const fun _ ↦ Or.inr (by linarith)
      simpa [Real.zero_rpow (by linarith : q - 1 ≠ 0)] using hcont.tendsto 1
    have hsq : Tendsto (fun w : ℝ ↦ Real.sign (1 - w) * |1 - w| ^ (q - 1)) (𝓝 1) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hbd : ∀ w : ℝ, ‖Real.sign (1 - w) * |1 - w| ^ (q - 1)‖ ≤ |1 - w| ^ (q - 1) := by
        intro w
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        refine mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) ?_
        rw [Real.norm_eq_abs]
        rcases lt_trichotomy (1 - w) 0 with h | h | h <;>
          simp [Real.sign_of_neg, Real.sign_of_pos, h]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd h0
    rw [ContinuousAt, sub_self, Real.sign_zero, zero_mul]
    exact hsq
  · have hconst : (fun w : ℝ ↦ Real.sign (1 - w) * |1 - w| ^ (q - 1)) =ᶠ[𝓝 v]
        (fun w : ℝ ↦ -((w - 1) ^ (q - 1))) := by
      filter_upwards [eventually_gt_nhds hv] with w hw
      rw [Real.sign_of_neg (sub_neg.mpr hw), abs_of_neg (sub_neg.mpr hw), neg_sub]
      ring
    exact ((continuous_id.sub continuous_const).rpow_const
      (fun _ ↦ Or.inr (by linarith))).neg.continuousAt.congr hconst.symm

private lemma hannerDerivFactor_continuousOn {q : ℝ} (hq : 1 < q) :
    ContinuousOn (hannerDerivFactor q) (Ici 0) :=
  (((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)).add
    (continuous_sign_mul_abs_sub_rpow hq)).continuousOn

private lemma hasDerivAt_hannerDerivFactor_Ioo {q v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    HasDerivAt (hannerDerivFactor q)
      ((q - 1) * (1 + v) ^ (q - 2) - (q - 1) * (1 - v) ^ (q - 2)) v := by
  have h1 : HasDerivAt (fun w : ℝ ↦ (1 + w) ^ (q - 1)) ((q - 1) * (1 + v) ^ (q - 2)) v := by
    have hv1p : 0 < 1 + v := by linarith
    have h := ((hasDerivAt_id v).const_add 1).rpow_const (p := q - 1) (Or.inl hv1p.ne')
    refine h.congr_deriv ?_
    change 1 * (q - 1) * (1 + v) ^ (q - 1 - 1) = (q - 1) * (1 + v) ^ (q - 2)
    ring_nf
  have h2 : HasDerivAt (fun w : ℝ ↦ Real.sign (1 - w) * |1 - w| ^ (q - 1))
      (-((q - 1) * (1 - v) ^ (q - 2))) v := by
    have hd : HasDerivAt (fun w : ℝ ↦ (1 - w) ^ (q - 1)) (-((q - 1) * (1 - v) ^ (q - 2))) v := by
      have h := ((hasDerivAt_id v).const_sub 1).rpow_const (p := q - 1)
        (Or.inl (sub_pos.mpr hv1).ne')
      refine h.congr_deriv ?_
      change -1 * (q - 1) * (1 - v) ^ (q - 1 - 1) = -((q - 1) * (1 - v) ^ (q - 2))
      ring_nf
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hv0 hv1] with w hw
    rw [Real.sign_of_pos (sub_pos.mpr hw.2), one_mul, abs_of_pos (sub_pos.mpr hw.2)]
  exact (h1.add h2).congr_deriv (by ring)

private lemma hasDerivAt_hannerDerivFactor_Ioi {q v : ℝ} (hv1 : 1 < v) :
    HasDerivAt (hannerDerivFactor q)
      ((q - 1) * (1 + v) ^ (q - 2) - (q - 1) * (v - 1) ^ (q - 2)) v := by
  have h1 : HasDerivAt (fun w : ℝ ↦ (1 + w) ^ (q - 1)) ((q - 1) * (1 + v) ^ (q - 2)) v := by
    have hv1p : 0 < 1 + v := by linarith
    have h := ((hasDerivAt_id v).const_add 1).rpow_const (p := q - 1) (Or.inl hv1p.ne')
    refine h.congr_deriv ?_
    change 1 * (q - 1) * (1 + v) ^ (q - 1 - 1) = (q - 1) * (1 + v) ^ (q - 2)
    ring_nf
  have h2 : HasDerivAt (fun w : ℝ ↦ Real.sign (1 - w) * |1 - w| ^ (q - 1))
      (-((q - 1) * (v - 1) ^ (q - 2))) v := by
    have hd : HasDerivAt (fun w : ℝ ↦ -((w - 1) ^ (q - 1)))
        (-((q - 1) * (v - 1) ^ (q - 2))) v := by
      have h := (((hasDerivAt_id v).sub_const 1).rpow_const (p := q - 1)
        (Or.inl (sub_pos.mpr hv1).ne')).neg
      refine h.congr_deriv ?_
      change -(1 * (q - 1) * (v - 1) ^ (q - 1 - 1)) = -((q - 1) * (v - 1) ^ (q - 2))
      ring_nf
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hv1] with w hw
    rw [Real.sign_of_neg (sub_neg.mpr hw), abs_of_neg (sub_neg.mpr hw), neg_sub]
    ring
  exact (h1.add h2).congr_deriv (by ring)

private lemma hannerDerivFactor_antitoneOn {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) :
    AntitoneOn (hannerDerivFactor q) (Ici 0) := by
  have hcont := hannerDerivFactor_continuousOn hq1
  have hIcc : AntitoneOn (hannerDerivFactor q) (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (hcont.mono Icc_subset_Ici_self) (f' := fun v ↦
        (q - 1) * (1 + v) ^ (q - 2) - (q - 1) * (1 - v) ^ (q - 2)) ?_ ?_
    · intro v hv
      rw [interior_Icc] at hv
      exact (hasDerivAt_hannerDerivFactor_Ioo hv.1 hv.2).hasDerivWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have hpow : (1 + v) ^ (q - 2) ≤ (1 - v) ^ (q - 2) :=
        Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hv.2) (by linarith [hv.1]) (by linarith)
      nlinarith [show 0 ≤ q - 1 by linarith]
  have hIci : AntitoneOn (hannerDerivFactor q) (Ici 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
      (hcont.mono (Ici_subset_Ici.mpr zero_le_one)) (f' := fun v ↦
        (q - 1) * (1 + v) ^ (q - 2) - (q - 1) * (v - 1) ^ (q - 2)) ?_ ?_
    · intro v hv
      rw [interior_Ici] at hv
      exact (hasDerivAt_hannerDerivFactor_Ioi hv).hasDerivWithinAt
    · intro v hv
      rw [interior_Ici] at hv
      have hpow : (1 + v) ^ (q - 2) ≤ (v - 1) ^ (q - 2) :=
        Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hv) (by linarith) (by linarith)
      nlinarith [show 0 ≤ q - 1 by linarith]
  intro v hv w hw hvw
  rcases le_total v 1 with hv1 | hv1 <;> rcases le_total w 1 with hw1 | hw1
  · exact hIcc ⟨hv, hv1⟩ ⟨hw, hw1⟩ hvw
  · exact (hIci le_rfl hw1 hw1).trans (hIcc ⟨hv, hv1⟩ ⟨zero_le_one, le_rfl⟩ hv1)
  · have : v = 1 := le_antisymm (hvw.trans hw1) hv1
    subst this
    exact hIcc ⟨zero_le_one, le_rfl⟩ ⟨hw, hw1⟩ hvw
  · exact hIci hv1 hw1 hvw

private lemma hannerDerivFactor_monotoneOn {q : ℝ} (hq2 : 2 ≤ q) :
    MonotoneOn (hannerDerivFactor q) (Ici 0) := by
  have hq1 : 1 < q := by linarith
  have hcont := hannerDerivFactor_continuousOn hq1
  have hIcc : MonotoneOn (hannerDerivFactor q) (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (hcont.mono Icc_subset_Ici_self) (f' := fun v ↦
        (q - 1) * (1 + v) ^ (q - 2) - (q - 1) * (1 - v) ^ (q - 2)) ?_ ?_
    · intro v hv
      rw [interior_Icc] at hv
      exact (hasDerivAt_hannerDerivFactor_Ioo hv.1 hv.2).hasDerivWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have hpow : (1 - v) ^ (q - 2) ≤ (1 + v) ^ (q - 2) :=
        Real.rpow_le_rpow (by linarith [hv.2]) (by linarith [hv.1]) (by linarith)
      nlinarith [show 0 ≤ q - 1 by linarith]
  have hIci : MonotoneOn (hannerDerivFactor q) (Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      (hcont.mono (Ici_subset_Ici.mpr zero_le_one)) (f' := fun v ↦
        (q - 1) * (1 + v) ^ (q - 2) - (q - 1) * (v - 1) ^ (q - 2)) ?_ ?_
    · intro v hv
      rw [interior_Ici] at hv
      exact (hasDerivAt_hannerDerivFactor_Ioi hv).hasDerivWithinAt
    · intro v hv
      rw [interior_Ici] at hv
      have hv1 : (1 : ℝ) < v := hv
      have hpow : (v - 1) ^ (q - 2) ≤ (1 + v) ^ (q - 2) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      nlinarith [show 0 ≤ q - 1 by linarith]
  intro v hv w hw hvw
  rcases le_total v 1 with hv1 | hv1 <;> rcases le_total w 1 with hw1 | hw1
  · exact hIcc ⟨hv, hv1⟩ ⟨hw, hw1⟩ hvw
  · exact (hIcc ⟨hv, hv1⟩ ⟨zero_le_one, le_rfl⟩ hv1).trans (hIci le_rfl hw1 hw1)
  · have : v = 1 := le_antisymm (hvw.trans hw1) hv1
    subst this
    exact hIcc ⟨zero_le_one, le_rfl⟩ ⟨hw, hw1⟩ hvw
  · exact hIci hv1 hw1 hvw

private noncomputable def hannerG (q Y : ℝ) : ℝ :=
  (1 + Y ^ (1 / q)) ^ q + |1 - Y ^ (1 / q)| ^ q

private lemma hasDerivAt_hannerG {q Y : ℝ} (hq : 1 < q) (hY : 0 < Y) :
    HasDerivAt (hannerG q) (hannerDerivFactor q (Y ^ (-(1 / q)))) Y := by
  have hq0 : q ≠ 0 := by linarith
  have hYpow : HasDerivAt (fun t : ℝ ↦ t ^ (1 / q)) ((1 / q) * Y ^ (1 / q - 1)) Y := by
    have h := (hasDerivAt_id Y).rpow_const (p := 1 / q) (Or.inl hY.ne')
    simpa [mul_comm, mul_assoc, mul_left_comm] using h
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t ^ (1 / q)) ^ q)
      (q * (1 + Y ^ (1 / q)) ^ (q - 1) * ((1 / q) * Y ^ (1 / q - 1))) Y := by
    have ha := (hYpow.const_add 1).rpow_const (p := q) (Or.inl (by positivity))
    simpa [mul_comm, mul_assoc, mul_left_comm] using ha
  have h2 : HasDerivAt (fun t : ℝ ↦ |1 - t ^ (1 / q)| ^ q)
      ((q * |1 - Y ^ (1 / q)| ^ (q - 1) * Real.sign (1 - Y ^ (1 / q))) *
        (-((1 / q) * Y ^ (1 / q - 1)))) Y := by
    have hcomp := (hasDerivAt_abs_rpow hq (1 - Y ^ (1 / q))).comp Y (hYpow.const_sub 1)
    exact hcomp.congr_deriv (by ring)
  refine (h1.add h2).congr_deriv ?_
  have hYu : 0 < Y ^ (1 / q) := Real.rpow_pos_of_pos hY _
  have hYv : Y ^ (1 / q - 1) = (Y ^ (-(1 / q))) ^ (q - 1) := by
    rw [← Real.rpow_mul hY.le]
    congr 1; field_simp [hq0]; ring
  have hmul1 : (1 + Y ^ (1 / q)) * Y ^ (-(1 / q)) = 1 + Y ^ (-(1 / q)) := by
    rw [add_mul, one_mul, ← Real.rpow_add hY, add_neg_cancel, Real.rpow_zero, add_comm]
  have hmul2 : |1 - Y ^ (1 / q)| * Y ^ (-(1 / q)) = |1 - Y ^ (-(1 / q))| := by
    have hneg : 0 < Y ^ (-(1 / q)) := Real.rpow_pos_of_pos hY _
    calc |1 - Y ^ (1 / q)| * Y ^ (-(1 / q))
        = |1 - Y ^ (1 / q)| * |Y ^ (-(1 / q))| := by rw [abs_of_pos hneg]
      _ = |(1 - Y ^ (1 / q)) * Y ^ (-(1 / q))| := (abs_mul _ _).symm
      _ = |Y ^ (-(1 / q)) - 1| := by
          rw [sub_mul, one_mul, ← Real.rpow_add hY, add_neg_cancel, Real.rpow_zero]
      _ = |1 - Y ^ (-(1 / q))| := abs_sub_comm _ _
  have hsign : Real.sign (1 - Y ^ (1 / q)) = -Real.sign (1 - Y ^ (-(1 / q))) := by
    rcases lt_trichotomy (Y ^ (1 / q)) 1 with h | h | h
    · have hinv : 1 < Y ^ (-(1 / q)) := by
        rw [Real.rpow_neg hY.le]; exact (one_lt_inv₀ hYu).mpr h
      rw [Real.sign_of_pos (sub_pos.mpr h), Real.sign_of_neg (sub_neg.mpr hinv), neg_neg]
    · have hinv : Y ^ (-(1 / q)) = 1 := by rw [Real.rpow_neg hY.le, h, inv_one]
      rw [h, hinv, sub_self, Real.sign_zero, neg_zero]
    · have hinv : Y ^ (-(1 / q)) < 1 := by
        rw [Real.rpow_neg hY.le]; exact inv_lt_one_of_one_lt₀ h
      rw [Real.sign_of_neg (sub_neg.mpr h), Real.sign_of_pos (sub_pos.mpr hinv)]
  calc q * (1 + Y ^ (1 / q)) ^ (q - 1) * ((1 / q) * Y ^ (1 / q - 1)) +
        q * |1 - Y ^ (1 / q)| ^ (q - 1) * Real.sign (1 - Y ^ (1 / q)) *
          (-((1 / q) * Y ^ (1 / q - 1)))
      = (1 + Y ^ (1 / q)) ^ (q - 1) * Y ^ (1 / q - 1) -
          Real.sign (1 - Y ^ (1 / q)) * (|1 - Y ^ (1 / q)| ^ (q - 1) * Y ^ (1 / q - 1)) := by
        field_simp [hq0]; ring
    _ = ((1 + Y ^ (1 / q)) * Y ^ (-(1 / q))) ^ (q - 1) -
          Real.sign (1 - Y ^ (1 / q)) *
            ((|1 - Y ^ (1 / q)| * Y ^ (-(1 / q))) ^ (q - 1)) := by
        rw [hYv, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (abs_nonneg _) (by positivity)]
    _ = hannerDerivFactor q (Y ^ (-(1 / q))) := by
        rw [hmul1, hmul2, hsign, hannerDerivFactor]; ring

private lemma continuousOn_hannerG {q : ℝ} (hq : 1 < q) : ContinuousOn (hannerG q) (Ici 0) := by
  have h1 : Continuous (fun Y : ℝ ↦ Y ^ (1 / q)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)
  have h2 : Continuous (fun Y : ℝ ↦ (1 + Y ^ (1 / q)) ^ q) :=
    (continuous_const.add h1).rpow_const fun _ ↦ Or.inr (by linarith)
  have h3 : Continuous (fun Y : ℝ ↦ |1 - Y ^ (1 / q)| ^ q) :=
    (continuous_const.sub h1).abs.rpow_const fun _ ↦ Or.inr (by linarith)
  exact (h2.add h3).continuousOn

private lemma convexOn_hannerG {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) :
    ConvexOn ℝ (Ici 0) (hannerG q) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) (continuousOn_hannerG hq1) ?_ ?_
  · rw [interior_Ici]
    intro Y hY
    exact (hasDerivAt_hannerG hq1 hY).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro Y₁ hY₁ Y₂ hY₂ hY₁₂
    rw [(hasDerivAt_hannerG hq1 hY₁).deriv, (hasDerivAt_hannerG hq1 hY₂).deriv]
    have hpow : Y₂ ^ (-(1 / q)) ≤ Y₁ ^ (-(1 / q)) :=
      Real.rpow_le_rpow_of_nonpos hY₁ hY₁₂ (by rw [neg_nonpos]; positivity)
    exact hannerDerivFactor_antitoneOn hq1 hq2 (Real.rpow_nonneg hY₂.le _)
      (Real.rpow_nonneg hY₁.le _) hpow

private lemma concaveOn_hannerG {q : ℝ} (hq2 : 2 ≤ q) :
    ConcaveOn ℝ (Ici 0) (hannerG q) := by
  have hq1 : 1 < q := by linarith
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) (continuousOn_hannerG hq1) ?_ ?_
  · rw [interior_Ici]
    intro Y hY
    exact (hasDerivAt_hannerG hq1 hY).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro Y₁ hY₁ Y₂ hY₂ hY₁₂
    rw [(hasDerivAt_hannerG hq1 hY₁).deriv, (hasDerivAt_hannerG hq1 hY₂).deriv]
    have hpow : Y₂ ^ (-(1 / q)) ≤ Y₁ ^ (-(1 / q)) :=
      Real.rpow_le_rpow_of_nonpos hY₁ hY₁₂ (by rw [neg_nonpos]; positivity)
    exact hannerDerivFactor_monotoneOn hq2 (Real.rpow_nonneg hY₂.le _)
      (Real.rpow_nonneg hY₁.le _) hpow

private lemma hanner_tangent_le {q Y₀ Y : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) (hY₀ : 0 < Y₀)
    (hY : 0 ≤ Y) :
    hannerG q Y₀ + hannerDerivFactor q (Y₀ ^ (-(1 / q))) * (Y - Y₀) ≤ hannerG q Y := by
  have hconv := convexOn_hannerG hq1 hq2
  have hd := hasDerivAt_hannerG hq1 hY₀
  rcases lt_trichotomy Y Y₀ with hlt | rfl | hgt
  · have hsl := hconv.slope_le_of_hasDerivAt (mem_Ici.mpr hY) (mem_Ici.mpr hY₀.le) hlt hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hsl
    linarith
  · simp
  · have hsl := hconv.le_slope_of_hasDerivAt (mem_Ici.mpr hY₀.le) (mem_Ici.mpr hY) hgt hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hsl
    linarith

private lemma le_hanner_tangent {q Y₀ Y : ℝ} (hq2 : 2 ≤ q) (hY₀ : 0 < Y₀) (hY : 0 ≤ Y) :
    hannerG q Y ≤ hannerG q Y₀ + hannerDerivFactor q (Y₀ ^ (-(1 / q))) * (Y - Y₀) := by
  have hconc := concaveOn_hannerG hq2
  have hd := hasDerivAt_hannerG (by linarith : 1 < q) hY₀
  rcases lt_trichotomy Y Y₀ with hlt | rfl | hgt
  · have hsl := hconc.le_slope_of_hasDerivAt (mem_Ici.mpr hY) (mem_Ici.mpr hY₀.le) hlt hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hsl
    linarith
  · simp
  · have hsl := hconc.slope_le_of_hasDerivAt (mem_Ici.mpr hY₀.le) (mem_Ici.mpr hY) hgt hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hsl
    linarith

end ScalarHelpers

/-! ### Sharp Hanner's inequalities and Clarkson inequalities on `PiLp` -/

section Hanner

variable {ι : Type*} [Fintype ι]

public lemma norm_rpow_eq_sum_abs {p : ℝ≥0∞} (hp₀ : 0 < p.toReal)
    (x : PiLp p (fun _ : ι ↦ ℝ)) :
    ‖x‖ ^ p.toReal = ∑ i : ι, |x i| ^ p.toReal := by
  rw [PiLp.norm_eq_sum hp₀, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg (norm_nonneg _) _), one_div_mul_cancel hp₀.ne', Real.rpow_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs]

private lemma hanner_coord_sum {p : ℝ≥0∞} (hp₀ : 0 < p.toReal)
    (x y : PiLp p (fun _ : ι ↦ ℝ)) (A B : ℝ) :
    ∑ i : ι, (A * |x i| ^ p.toReal + B * |y i| ^ p.toReal) =
      A * ‖x‖ ^ p.toReal + B * ‖y‖ ^ p.toReal := by
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, norm_rpow_eq_sum_abs hp₀]

private lemma hannerG_ratio_mul {q a b : ℝ} (hq₀ : 0 < q) (ha : 0 < a) (hb : 0 ≤ b) :
    hannerG q ((b / a) ^ q) * a ^ q = (a + b) ^ q + |a - b| ^ q := by
  have hba : ((b / a) ^ q) ^ (1 / q) = b / a := by
    rw [← Real.rpow_mul (div_nonneg hb ha.le), mul_one_div_cancel hq₀.ne', Real.rpow_one]
  rw [hannerG, hba, add_mul]
  congr 1
  · rw [← Real.mul_rpow (by positivity) ha.le, add_mul, one_mul, div_mul_cancel₀ _ ha.ne']
  · rw [← abs_of_pos ha, ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul, sub_mul,
      one_mul, abs_of_pos ha, div_mul_cancel₀ _ ha.ne']

/-- **Sharp Hanner inequality for `2 ≤ p < ∞`.** For all `x, y : PiLp p (fun _ : ι ↦ ℝ)`,
`‖x + y‖ ^ p.toReal + ‖x - y‖ ^ p.toReal ≤ (‖x‖ + ‖y‖) ^ p.toReal + |‖x‖ - ‖y‖| ^ p.toReal`. -/
public theorem norm_add_rpow_add_norm_sub_rpow_le {p : ℝ≥0∞} (hp₂ : 2 ≤ p) (hp_top : p ≠ ∞)
    (x y : PiLp p (fun _ : ι ↦ ℝ)) :
    ‖x + y‖ ^ p.toReal + ‖x - y‖ ^ p.toReal ≤
      (‖x‖ + ‖y‖) ^ p.toReal + |‖x‖ - ‖y‖| ^ p.toReal := by
  have : Fact (1 ≤ p) := ⟨(by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp₂⟩
  set q := p.toReal
  have hq₂ : 2 ≤ q := by simpa [q] using ENNReal.toReal_mono hp_top hp₂
  have hq₀ : 0 < q := by linarith
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · have hxi : ∀ i : ι, x i = 0 := fun i ↦ by
      have h0 : ‖x i‖ ≤ 0 := (PiLp.norm_apply_le x i).trans_eq hx0.symm
      exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
    have hx_eq : x = 0 := PiLp.ext hxi
    subst hx_eq; simp
  rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
  · have hyi : ∀ i : ι, y i = 0 := fun i ↦ by
      have h0 : ‖y i‖ ≤ 0 := (PiLp.norm_apply_le y i).trans_eq hy0.symm
      exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
    have hy_eq : y = 0 := PiLp.ext hyi
    subst hy_eq; simp
  set Y₀ := (‖y‖ / ‖x‖) ^ q
  have hY₀ : 0 < Y₀ := by dsimp [Y₀]; positivity
  set B := hannerDerivFactor q (Y₀ ^ (-(1 / q)))
  set A := hannerG q Y₀ - B * Y₀
  have hB_ge : 2 ≤ B := by
    rw [← hannerDerivFactor_zero q]
    exact hannerDerivFactor_monotoneOn hq₂ le_rfl (Real.rpow_nonneg hY₀.le _)
      (Real.rpow_nonneg hY₀.le _)
  have hcoord : ∀ i : ι,
      |x i + y i| ^ q + |x i - y i| ^ q ≤ A * |x i| ^ q + B * |y i| ^ q := by
    intro i
    rw [abs_add_rpow_add_abs_sub_rpow_eq]
    rcases eq_or_lt_of_le (abs_nonneg (x i)) with hxi0 | hxi_pos
    · have hxi' : |x i| = 0 := hxi0.symm
      rw [hxi', zero_add, zero_sub, abs_neg, abs_abs, Real.zero_rpow hq₀.ne', mul_zero, zero_add]
      calc |y i| ^ q + |y i| ^ q = 2 * |y i| ^ q := by ring
        _ ≤ B * |y i| ^ q := mul_le_mul_of_nonneg_right hB_ge (by positivity)
    · have htan := le_hanner_tangent hq₂ hY₀
        (Real.rpow_nonneg (div_nonneg (abs_nonneg (y i)) hxi_pos.le) q)
      have hmul := mul_le_mul_of_nonneg_right htan (Real.rpow_nonneg hxi_pos.le q)
      rw [hannerG_ratio_mul hq₀ hxi_pos (abs_nonneg (y i))] at hmul
      refine hmul.trans_eq ?_
      have hdiv_pow : (|y i| / |x i|) ^ q * |x i| ^ q = |y i| ^ q := by
        rw [Real.div_rpow (abs_nonneg _) hxi_pos.le, div_mul_cancel₀ _
          (Real.rpow_pos_of_pos hxi_pos q).ne']
      calc (hannerG q Y₀ + B * ((|y i| / |x i|) ^ q - Y₀)) * |x i| ^ q
          = (hannerG q Y₀ - B * Y₀) * |x i| ^ q + B * ((|y i| / |x i|) ^ q * |x i| ^ q) := by
            ring
        _ = A * |x i| ^ q + B * |y i| ^ q := by rw [hdiv_pow]
  calc ‖x + y‖ ^ q + ‖x - y‖ ^ q
      = ∑ i : ι, (|x i + y i| ^ q + |x i - y i| ^ q) := by
        rw [norm_rpow_eq_sum_abs hq₀, norm_rpow_eq_sum_abs hq₀, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [q]
    _ ≤ ∑ i : ι, (A * |x i| ^ q + B * |y i| ^ q) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = A * ‖x‖ ^ q + B * ‖y‖ ^ q := hanner_coord_sum hq₀ x y A B
    _ = (‖x‖ + ‖y‖) ^ q + |‖x‖ - ‖y‖| ^ q := by
        have hY₀_mul : Y₀ * ‖x‖ ^ q = ‖y‖ ^ q := by
          dsimp [Y₀]
          rw [Real.div_rpow hy_pos.le hx_pos.le,
            div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx_pos q).ne']
        have heq : A * ‖x‖ ^ q + B * ‖y‖ ^ q = hannerG q Y₀ * ‖x‖ ^ q := by
          calc (hannerG q Y₀ - B * Y₀) * ‖x‖ ^ q + B * ‖y‖ ^ q
              = hannerG q Y₀ * ‖x‖ ^ q - B * (Y₀ * ‖x‖ ^ q) + B * ‖y‖ ^ q := by ring
            _ = hannerG q Y₀ * ‖x‖ ^ q := by rw [hY₀_mul]; ring
        rw [heq]
        exact hannerG_ratio_mul hq₀ hx_pos hy_pos.le

/-- **Sharp Hanner inequality for `1 < p ≤ 2`.** For all `x, y : PiLp p (fun _ : ι ↦ ℝ)`,
`(‖x‖ + ‖y‖) ^ p.toReal + |‖x‖ - ‖y‖| ^ p.toReal ≤ ‖x + y‖ ^ p.toReal + ‖x - y‖ ^ p.toReal`. -/
public theorem le_norm_add_rpow_add_norm_sub_rpow {p : ℝ≥0∞} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (x y : PiLp p (fun _ : ι ↦ ℝ)) :
    (‖x‖ + ‖y‖) ^ p.toReal + |‖x‖ - ‖y‖| ^ p.toReal ≤
      ‖x + y‖ ^ p.toReal + ‖x - y‖ ^ p.toReal := by
  have : Fact (1 ≤ p) := ⟨hp₁.le⟩
  have hp_top : p ≠ ∞ := (hp₂.trans_lt (by norm_num)).ne
  set q := p.toReal
  have hq₁ : 1 < q := by simpa [q] using ENNReal.toReal_strict_mono hp_top hp₁
  have hq₂ : q ≤ 2 := by simpa [q] using ENNReal.toReal_mono (by norm_num) hp₂
  have hq₀ : 0 < q := by linarith
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · have hxi : ∀ i : ι, x i = 0 := fun i ↦ by
      have h0 : ‖x i‖ ≤ 0 := (PiLp.norm_apply_le x i).trans_eq hx0.symm
      exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
    have hx_eq : x = 0 := PiLp.ext hxi
    subst hx_eq; simp
  rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
  · have hyi : ∀ i : ι, y i = 0 := fun i ↦ by
      have h0 : ‖y i‖ ≤ 0 := (PiLp.norm_apply_le y i).trans_eq hy0.symm
      exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
    have hy_eq : y = 0 := PiLp.ext hyi
    subst hy_eq; simp
  set Y₀ := (‖y‖ / ‖x‖) ^ q
  have hY₀ : 0 < Y₀ := by dsimp [Y₀]; positivity
  set B := hannerDerivFactor q (Y₀ ^ (-(1 / q)))
  set A := hannerG q Y₀ - B * Y₀
  have hB_le : B ≤ 2 := by
    rw [← hannerDerivFactor_zero q]
    exact hannerDerivFactor_antitoneOn hq₁ hq₂ le_rfl (Real.rpow_nonneg hY₀.le _)
      (Real.rpow_nonneg hY₀.le _)
  have hcoord : ∀ i : ι,
      A * |x i| ^ q + B * |y i| ^ q ≤ |x i + y i| ^ q + |x i - y i| ^ q := by
    intro i
    rw [abs_add_rpow_add_abs_sub_rpow_eq]
    rcases eq_or_lt_of_le (abs_nonneg (x i)) with hxi0 | hxi_pos
    · have hxi' : |x i| = 0 := hxi0.symm
      rw [hxi', zero_add, zero_sub, abs_neg, abs_abs, Real.zero_rpow hq₀.ne', mul_zero, zero_add]
      calc B * |y i| ^ q ≤ 2 * |y i| ^ q := mul_le_mul_of_nonneg_right hB_le (by positivity)
        _ = |y i| ^ q + |y i| ^ q := by ring
    · have htan := hanner_tangent_le hq₁ hq₂ hY₀
        (Real.rpow_nonneg (div_nonneg (abs_nonneg (y i)) hxi_pos.le) q)
      have hmul := mul_le_mul_of_nonneg_right htan (Real.rpow_nonneg hxi_pos.le q)
      rw [hannerG_ratio_mul hq₀ hxi_pos (abs_nonneg (y i))] at hmul
      have hdiv_pow : (|y i| / |x i|) ^ q * |x i| ^ q = |y i| ^ q := by
        rw [Real.div_rpow (abs_nonneg _) hxi_pos.le, div_mul_cancel₀ _
          (Real.rpow_pos_of_pos hxi_pos q).ne']
      have hlhs_eq : A * |x i| ^ q + B * |y i| ^ q =
          (hannerG q Y₀ + hannerDerivFactor q (Y₀ ^ (-(1 / q))) *
            ((|y i| / |x i|) ^ q - Y₀)) * |x i| ^ q := by
        dsimp [A, B]
        calc (hannerG q Y₀ - hannerDerivFactor q (Y₀ ^ (-(1 / q))) * Y₀) * |x i| ^ q +
              hannerDerivFactor q (Y₀ ^ (-(1 / q))) * |y i| ^ q
            = (hannerG q Y₀ - hannerDerivFactor q (Y₀ ^ (-(1 / q))) * Y₀) * |x i| ^ q +
                hannerDerivFactor q (Y₀ ^ (-(1 / q))) * ((|y i| / |x i|) ^ q * |x i| ^ q) := by
              rw [hdiv_pow]
          _ = (hannerG q Y₀ + hannerDerivFactor q (Y₀ ^ (-(1 / q))) *
                ((|y i| / |x i|) ^ q - Y₀)) * |x i| ^ q := by ring
      rw [hlhs_eq]
      exact hmul
  calc (‖x‖ + ‖y‖) ^ q + |‖x‖ - ‖y‖| ^ q
      = hannerG q Y₀ * ‖x‖ ^ q := (hannerG_ratio_mul hq₀ hx_pos hy_pos.le).symm
    _ = A * ‖x‖ ^ q + B * ‖y‖ ^ q := by
        have hY₀_mul : Y₀ * ‖x‖ ^ q = ‖y‖ ^ q := by
          dsimp [Y₀]
          rw [Real.div_rpow hy_pos.le hx_pos.le,
            div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx_pos q).ne']
        calc hannerG q Y₀ * ‖x‖ ^ q
            = hannerG q Y₀ * ‖x‖ ^ q - B * (Y₀ * ‖x‖ ^ q) + B * ‖y‖ ^ q := by rw [hY₀_mul]; ring
          _ = A * ‖x‖ ^ q + B * ‖y‖ ^ q := by dsimp [A]; ring
    _ = ∑ i : ι, (A * |x i| ^ q + B * |y i| ^ q) := (hanner_coord_sum hq₀ x y A B).symm
    _ ≤ ∑ i : ι, (|x i + y i| ^ q + |x i - y i| ^ q) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = ‖x + y‖ ^ q + ‖x - y‖ ^ q := by
        rw [norm_rpow_eq_sum_abs hq₀, norm_rpow_eq_sum_abs hq₀, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [q]

/-- **Clarkson's inequality for `2 ≤ p < ∞` on `PiLp`.** For all `x, y : PiLp p (fun _ : ι ↦ ℝ)`,
`‖x + y‖ ^ p.toReal + ‖x - y‖ ^ p.toReal ≤ 2 ^ (p.toReal - 1) * (‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal)`.
-/
public theorem norm_add_rpow_add_norm_sub_rpow_le_clarkson {p : ℝ≥0∞} (hp₂ : 2 ≤ p)
    (hp_top : p ≠ ∞) (x y : PiLp p (fun _ : ι ↦ ℝ)) :
    ‖x + y‖ ^ p.toReal + ‖x - y‖ ^ p.toReal ≤
      2 ^ (p.toReal - 1) * (‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal) := by
  set q := p.toReal
  have hq₂ : 2 ≤ q := by simpa [q] using ENNReal.toReal_mono hp_top hp₂
  have hq₀ : 0 < q := by linarith
  calc ‖x + y‖ ^ q + ‖x - y‖ ^ q
      = ∑ i : ι, (‖x i + y i‖ ^ q + ‖x i - y i‖ ^ q) := by
        rw [norm_rpow_eq_sum_abs hq₀, norm_rpow_eq_sum_abs hq₀, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Real.norm_eq_abs, q]
    _ ≤ ∑ i : ι, 2 ^ (q - 1) * (‖x i‖ ^ q + ‖y i‖ ^ q) :=
        Finset.sum_le_sum fun i _ ↦ TauCeti.norm_add_rpow_add_norm_sub_rpow_le hq₂ (x i) (y i)
    _ = 2 ^ (q - 1) * (‖x‖ ^ q + ‖y‖ ^ q) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, norm_rpow_eq_sum_abs hq₀,
          norm_rpow_eq_sum_abs hq₀]
        simp [Real.norm_eq_abs, q]

/-- **Dual Clarkson inequality for `1 ≤ p ≤ 2` on `PiLp`.** For all `x, y : PiLp p (fun _ : ι ↦ ℝ)`,
`‖x + y‖ ^ p.toReal + ‖x - y‖ ^ p.toReal ≤ 2 * (‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal)`. -/
public theorem norm_add_rpow_add_norm_sub_rpow_le_two_mul {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    (x y : PiLp p (fun _ : ι ↦ ℝ)) :
    ‖x + y‖ ^ p.toReal + ‖x - y‖ ^ p.toReal ≤ 2 * (‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal) := by
  have hp_top : p ≠ ∞ := (hp₂.trans_lt (by norm_num)).ne
  set q := p.toReal
  have hq₁ : 1 ≤ q := by simpa [q] using ENNReal.toReal_mono hp_top hp₁
  have hq₂ : q ≤ 2 := by simpa [q] using ENNReal.toReal_mono (by norm_num) hp₂
  have hq₀ : 0 < q := by linarith
  have hcoord : ∀ a b : ℝ, |a + b| ^ q + |a - b| ^ q ≤ 2 * (|a| ^ q + |b| ^ q) := by
    intro a b
    have hr : 0 ≤ q / 2 := by positivity
    have hr1 : 1 - q / 2 + q / 2 = 1 := by ring
    have hconc (u : ℝ) (hu : 0 ≤ u) : u ^ (q / 2) ≤ (1 - q / 2) * 1 + (q / 2) * u := by
      have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr (by linarith : q / 2 ≤ 1))
        hr zero_le_one hu hr1
      simpa [Real.one_rpow] using h
    have hsubadd {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
        (u + v) ^ (q / 2) ≤ u ^ (q / 2) + v ^ (q / 2) :=
      Real.rpow_add_le_add_rpow hu hv hr (by linarith)
    have hpow2 {u : ℝ} (hu : 0 ≤ u) : (u ^ 2) ^ (q / 2) = u ^ q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; congr 1; ring
    have hmid (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
        u ^ (q / 2) + v ^ (q / 2) ≤ 2 * ((u + v) / 2) ^ (q / 2) := by
      rcases eq_or_lt_of_le (add_nonneg hu hv) with huv | huv
      · have hu0 : u = 0 := le_antisymm (by linarith) hu
        have hv0 : v = 0 := le_antisymm (by linarith) hv
        subst hu0; subst hv0; simp [Real.zero_rpow (by linarith : q / 2 ≠ 0)]
      · set m := (u + v) / 2
        have hm : 0 < m := by dsimp [m]; positivity
        have hu' := hconc (u / m) (div_nonneg hu hm.le)
        have hv' := hconc (v / m) (div_nonneg hv hm.le)
        have hsum : u / m + v / m = 2 := by
          dsimp [m]; field_simp [hm.ne']
        have hle : (u / m) ^ (q / 2) + (v / m) ^ (q / 2) ≤ 2 := by
          calc (u / m) ^ (q / 2) + (v / m) ^ (q / 2)
              ≤ (1 - q / 2) * 1 + q / 2 * (u / m) + ((1 - q / 2) * 1 + q / 2 * (v / m)) :=
                add_le_add hu' hv'
            _ = 2 * (1 - q / 2) + q / 2 * (u / m + v / m) := by ring
            _ = 2 := by rw [hsum]; ring
        have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hm.le (q / 2))
        rw [add_mul, ← Real.mul_rpow (div_nonneg hu hm.le) hm.le,
          ← Real.mul_rpow (div_nonneg hv hm.le) hm.le, div_mul_cancel₀ _ hm.ne',
          div_mul_cancel₀ _ hm.ne'] at hmul
        exact hmul
    calc |a + b| ^ q + |a - b| ^ q
        = (|a + b| ^ 2) ^ (q / 2) + (|a - b| ^ 2) ^ (q / 2) := by
          rw [hpow2 (abs_nonneg _), hpow2 (abs_nonneg _)]
      _ ≤ 2 * ((|a + b| ^ 2 + |a - b| ^ 2) / 2) ^ (q / 2) := hmid _ _ (sq_nonneg _) (sq_nonneg _)
      _ = 2 * (|a| ^ 2 + |b| ^ 2) ^ (q / 2) := by
          congr 2; rw [sq_abs, sq_abs, sq_abs, sq_abs]; ring
      _ ≤ 2 * ((|a| ^ 2) ^ (q / 2) + (|b| ^ 2) ^ (q / 2)) := by
          gcongr; exact hsubadd (sq_nonneg _) (sq_nonneg _)
      _ = 2 * (|a| ^ q + |b| ^ q) := by rw [hpow2 (abs_nonneg _), hpow2 (abs_nonneg _)]
  calc ‖x + y‖ ^ q + ‖x - y‖ ^ q
      = ∑ i : ι, (|x i + y i| ^ q + |x i - y i| ^ q) := by
        rw [norm_rpow_eq_sum_abs hq₀, norm_rpow_eq_sum_abs hq₀, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [q]
    _ ≤ ∑ i : ι, 2 * (|x i| ^ q + |y i| ^ q) := Finset.sum_le_sum fun i _ ↦ hcoord (x i) (y i)
    _ = 2 * (‖x‖ ^ q + ‖y‖ ^ q) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, norm_rpow_eq_sum_abs hq₀,
          norm_rpow_eq_sum_abs hq₀]

end Hanner

end PiLp
