/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.Pluripotential.GuedjZeriahi

import PaperLib.Geometry.Complex.KahlerPotential
import PaperLib.Geometry.Complex.KahlerRicci.Models
import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerWirtinger
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejMeasure
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Geometry.Manifold.Instances.OnePoint.Rotation

/-!
# Pluripotential Measure Algebra, Convexity, and Unnormalized Monge–Ampère Uniqueness

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module (in
namespace `PaperLib.Geometry.Complex.Pluripotential`) develops structural pluripotential theory for
Kähler Monge–Ampère classes on compact Kähler manifolds:

1. Lattice/cone closure of `σ`-non-pluripolar Borel measures (`0`, monotonicity `μ ≤ ν`, arbitrary
   `ℝ≥0∞`-scalar multiplication, finite sums, countable/indexed `Measure.sum`, and restrictions);
2. Convexity of the cone of `σ`-plurisubharmonic functions `IsKahlerPSH` under strictly positive
   convex weights `t ∈ (0, 1)`;
3. Unconditional full-mass and finite-energy Monge–Ampère solvability (with `sSup = 0`
   normalization) for every smooth Kähler potential `φ ∈ σ.kahlerPotentials` against the perturbed
   Kähler volume measure `(σ + i ∂ ∂bar φ)^n / n!`, via Stokes cohomological mass invariance;
4. As `@[megatheorem_corollary]` consequences of `dinew_fullMass_unique`,
   `guedjZeriahi_fullMass_iff_isNonPluripolar`, and `guedjZeriahi_finiteEnergy_iff`, Dinew's
   unnormalized uniqueness up to an additive real constant (`u₁ = u₂ + c`) and convex-combination
   solvability in both `ℰ(M, σ)` and `ℰ¹(M, σ)`;
5. Non-degenerate examples on `OnePoint ℂ` exhibiting a genuinely non-constant smooth normalized
   finite-energy solution `φ(z) = (4π)⁻¹ (1 + ‖z‖²)⁻¹ - (4π)⁻¹`, `φ(∞) = -(4π)⁻¹` (proved under
   standard Lean axioms) and unnormalized Dinew constant-difference uniqueness.

## Main results

* `PaperLib.Geometry.Complex.Pluripotential.isNonPluripolarMeasure_zero`,
  `PaperLib.Geometry.Complex.Pluripotential.isNonPluripolarMeasure_of_le`,
  `PaperLib.Geometry.Complex.Pluripotential.isNonPluripolarMeasure_smul`,
  `PaperLib.Geometry.Complex.Pluripotential.isNonPluripolarMeasure_add`,
  `PaperLib.Geometry.Complex.Pluripotential.isNonPluripolarMeasure_sum`,
  `PaperLib.Geometry.Complex.Pluripotential.isNonPluripolarMeasure_measureSum`,
  `PaperLib.Geometry.Complex.Pluripotential.isNonPluripolarMeasure_restrict`: closure of
  `σ`-non-pluripolar measures.
* `PaperLib.Geometry.Complex.Pluripotential.isKahlerPSH_one_sub_smul_add_smul`: convexity of
  `σ`-plurisubharmonic potentials on `(0, 1)`.
* `PaperLib.Geometry.Complex.Pluripotential.isFullMassMASolution_of_mem_kahlerPotentials`,
  `PaperLib.Geometry.Complex.Pluripotential.isFiniteEnergyMASolution_of_mem_kahlerPotentials`,
  `PaperLib.Geometry.Complex.Pluripotential.exists_normalized_finiteEnergy_of_mem_kahlerPotentials`:
  unconditional Monge–Ampère solvability for smooth Kähler potentials.
* `PaperLib.Geometry.Complex.Pluripotential.eq_add_const_of_isFullMassMASolution`,
  `PaperLib.Geometry.Complex.Pluripotential.existsUnique_fullMass_convexCombination`,
  `PaperLib.Geometry.Complex.Pluripotential.existsUnique_finiteEnergy_convexCombination`:
  unnormalized Dinew constant-difference uniqueness and convex-combination solvability.

## References

* V. Guedj and A. Zeriahi, *The weighted Monge-Ampère energy of quasiplurisubharmonic functions*,
  J. Funct. Anal. **250** (2007), no. 2, 442–482, Theorems A and B.
* S. Dinew, *Uniqueness in $\mathcal{E}(X, \omega)$*, J. Funct. Anal. **256** (2009), no. 7,
  2113–2122, Theorem 1.
* S. Boucksom, P. Eyssidieux, V. Guedj, and A. Zeriahi, *Monge-Ampère equations in big cohomology
  classes*, Acta Math. **205** (2010), 199–262.

## Tags

Kähler manifold, pluripotential theory, non-pluripolar measure, finite energy, Monge–Ampère
equation, Dinew uniqueness
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold

namespace PaperLib.Geometry.Complex.Pluripotential

/-! ### Part 1: Cone and sum closure of non-pluripolar measures -/

section NonPluripolarAlgebra

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- The zero measure is `σ`-non-pluripolar on any Lindelöf Kähler manifold. -/
theorem isNonPluripolarMeasure_zero [LindelofSpace M] (hσ : σ.IsKahler E) :
    IsNonPluripolarMeasure hσ 0 := fun _ _ _ ↦ rfl

/-- Any Borel measure dominated by a `σ`-non-pluripolar measure is `σ`-non-pluripolar. -/
theorem isNonPluripolarMeasure_of_le [LindelofSpace M] {hσ : σ.IsKahler E}
    {μ ν : Measure M} (hle : μ ≤ ν) (hν : IsNonPluripolarMeasure hσ ν) :
    IsNonPluripolarMeasure hσ μ :=
  isNonPluripolarMeasure_of_le_smul (A := 1) (by simpa only [one_smul] using hle) hν

/-- Any `ℝ≥0∞`-scalar multiple of a `σ`-non-pluripolar measure is `σ`-non-pluripolar. -/
theorem isNonPluripolarMeasure_smul [LindelofSpace M] {hσ : σ.IsKahler E}
    {μ : Measure M} (hμ : IsNonPluripolarMeasure hσ μ) (c : ℝ≥0∞) :
    IsNonPluripolarMeasure hσ (c • μ) := fun P hPm hP ↦ by
  rw [smul_apply, smul_eq_mul, hμ P hPm hP, mul_zero]

/-- The sum of two `σ`-non-pluripolar measures is `σ`-non-pluripolar. -/
theorem isNonPluripolarMeasure_add [LindelofSpace M] {hσ : σ.IsKahler E}
    {μ₁ μ₂ : Measure M} (h₁ : IsNonPluripolarMeasure hσ μ₁)
    (h₂ : IsNonPluripolarMeasure hσ μ₂) :
    IsNonPluripolarMeasure hσ (μ₁ + μ₂) := fun P hPm hP ↦ by
  rw [add_apply, h₁ P hPm hP, h₂ P hPm hP, add_zero]

/-- Any finite sum of `σ`-non-pluripolar measures is `σ`-non-pluripolar. -/
theorem isNonPluripolarMeasure_sum [LindelofSpace M] {hσ : σ.IsKahler E}
    {ι : Type*} (s : Finset ι) {μ : ι → Measure M}
    (hμ : ∀ i ∈ s, IsNonPluripolarMeasure hσ (μ i)) :
    IsNonPluripolarMeasure hσ (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact isNonPluripolarMeasure_zero hσ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isNonPluripolarMeasure_add (hμ a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hμ i (Finset.mem_insert_of_mem hi))

/-- Any arbitrary `Measure.sum` of `σ`-non-pluripolar measures is `σ`-non-pluripolar. -/
theorem isNonPluripolarMeasure_measureSum [LindelofSpace M] {hσ : σ.IsKahler E}
    {ι : Type*} {μ : ι → Measure M} (hμ : ∀ i, IsNonPluripolarMeasure hσ (μ i)) :
    IsNonPluripolarMeasure hσ (Measure.sum μ) := fun P hPm hP ↦ by
  rw [Measure.sum_apply _ hPm]
  exact tsum_eq_zero_iff.mpr fun i ↦ hμ i P hPm hP

/-- Restricting a `σ`-non-pluripolar measure to any subset preserves `σ`-non-pluripolarity. -/
theorem isNonPluripolarMeasure_restrict [LindelofSpace M] {hσ : σ.IsKahler E}
    {μ : Measure M} (hμ : IsNonPluripolarMeasure hσ μ) (s : Set M) :
    IsNonPluripolarMeasure hσ (μ.restrict s) :=
  isNonPluripolarMeasure_of_le Measure.restrict_le_self hμ

end NonPluripolarAlgebra

/-! ### Part 2: Convexity of `IsKahlerPSH` on `(0, 1)` -/

section PSHConvexity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

private lemma ereal_abs_add_le (a b : EReal) : (a + b).abs ≤ a.abs + b.abs := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> try simp
  rw [← EReal.coe_add, EReal.abs_def, EReal.abs_def, EReal.abs_def,
    ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)

private lemma ereal_coe_mul_lt_top {c : ℝ} (hc : 0 < c) {a : EReal} (ha : a < ⊤) :
    (c : EReal) * a < ⊤ := by
  induction a using EReal.rec with
  | top => exact absurd rfl ha.ne
  | bot => rw [EReal.coe_mul_bot_of_pos hc]; exact by simp
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_lt_top _

private lemma upperSemicontinuous_coe_mul_ereal {X : Type*} [TopologicalSpace X]
    {u : X → EReal} (hu : UpperSemicontinuous u) {c : ℝ} (hc : 0 < c) :
    UpperSemicontinuous (fun x ↦ (c : EReal) * u x) := by
  intro x y hxy
  dsimp only at hxy
  induction y using EReal.rec with
  | bot => exact absurd hxy not_lt_bot
  | top =>
    have hxtop : u x < ⊤ := by
      rcases lt_or_ge (u x) ⊤ with h | h
      · exact h
      · exfalso
        rw [top_le_iff.mp h, EReal.coe_mul_top_of_pos hc] at hxy
        exact (lt_irrefl ⊤) hxy
    filter_upwards [hu x ⊤ hxtop] with z hz
    exact ereal_coe_mul_lt_top hc hz
  | coe r =>
    have hlt : u x < ((r / c : ℝ) : EReal) := by
      induction hux : u x using EReal.rec with
      | bot => exact EReal.bot_lt_coe _
      | top =>
        rw [hux, EReal.coe_mul_top_of_pos hc] at hxy
        exact absurd hxy not_top_lt
      | coe s =>
        rw [hux, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hxy
        exact EReal.coe_lt_coe_iff.mpr ((lt_div_iff₀ hc).mpr (by linarith))
    filter_upwards [hu x ((r / c : ℝ) : EReal) hlt] with z hz
    induction huz : u z using EReal.rec with
    | bot => rw [EReal.coe_mul_bot_of_pos hc]; exact EReal.bot_lt_coe r
    | top => exact absurd huz (hz.trans (EReal.coe_lt_top _)).ne
    | coe s =>
      rw [huz, EReal.coe_lt_coe_iff] at hz
      rw [← EReal.coe_mul, EReal.coe_lt_coe_iff]
      have := (lt_div_iff₀ hc).mp hz
      linarith

private lemma upperSemicontinuous_add_ereal {X : Type*} [TopologicalSpace X]
    {u v : X → EReal} (hu : UpperSemicontinuous u) (hv : UpperSemicontinuous v)
    (hutop : ∀ x, u x < ⊤) (hvtop : ∀ x, v x < ⊤) :
    UpperSemicontinuous (fun x ↦ u x + v x) := by
  intro x y hxy
  dsimp only at hxy
  induction y using EReal.rec with
  | bot => exact absurd hxy not_lt_bot
  | top =>
    exact Eventually.of_forall fun z ↦ EReal.add_lt_top (hutop z).ne (hvtop z).ne
  | coe r =>
    rcases eq_or_ne (u x) ⊥ with hux_bot | hux_ne_bot
    · rcases eq_or_ne (v x) ⊥ with hvx_bot | hvx_ne_bot
      · have hu_ev := hu x ((r / 2 : ℝ) : EReal) (by
          dsimp only; rw [hux_bot]; exact EReal.bot_lt_coe _)
        have hv_ev := hv x ((r / 2 : ℝ) : EReal) (by
          dsimp only; rw [hvx_bot]; exact EReal.bot_lt_coe _)
        filter_upwards [hu_ev, hv_ev] with z hzu hzv
        calc u z + v z < ((r / 2 : ℝ) : EReal) + ((r / 2 : ℝ) : EReal) :=
              EReal.add_lt_add hzu hzv
          _ = (r : EReal) := by rw [← EReal.coe_add, add_halves]
      · lift v x to ℝ using ⟨(hvtop x).ne, hvx_ne_bot⟩ with vx hvx
        have hu_ev := hu x ((r - vx - 1 : ℝ) : EReal)
          (by dsimp only; rw [hux_bot]; exact EReal.bot_lt_coe _)
        have hv_ev := hv x ((vx + 1 : ℝ) : EReal)
          (by dsimp only; rw [← hvx]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
        filter_upwards [hu_ev, hv_ev] with z hzu hzv
        calc u z + v z < ((r - vx - 1 : ℝ) : EReal) + ((vx + 1 : ℝ) : EReal) :=
              EReal.add_lt_add hzu hzv
          _ = (r : EReal) := by rw [← EReal.coe_add]; congr 1; ring
    · lift u x to ℝ using ⟨(hutop x).ne, hux_ne_bot⟩ with ux hux
      rcases eq_or_ne (v x) ⊥ with hvx_bot | hvx_ne_bot
      · have hu_ev := hu x ((ux + 1 : ℝ) : EReal)
          (by dsimp only; rw [← hux]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
        have hv_ev := hv x ((r - ux - 1 : ℝ) : EReal)
          (by dsimp only; rw [hvx_bot]; exact EReal.bot_lt_coe _)
        filter_upwards [hu_ev, hv_ev] with z hzu hzv
        calc u z + v z < ((ux + 1 : ℝ) : EReal) + ((r - ux - 1 : ℝ) : EReal) :=
              EReal.add_lt_add hzu hzv
          _ = (r : EReal) := by rw [← EReal.coe_add]; congr 1; ring
      · lift v x to ℝ using ⟨(hvtop x).ne, hvx_ne_bot⟩ with vx hvx
        have hxy' : ux + vx < r := EReal.coe_lt_coe_iff.mp (by
          simpa only [← EReal.coe_add] using hxy)
        set δ : ℝ := (r - (ux + vx)) / 2
        have hδ : 0 < δ := by dsimp [δ]; linarith
        have hu_ev := hu x ((ux + δ : ℝ) : EReal)
          (by dsimp only; rw [← hux]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
        have hv_ev := hv x ((vx + δ : ℝ) : EReal)
          (by dsimp only; rw [← hvx]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
        filter_upwards [hu_ev, hv_ev] with z hzu hzv
        calc u z + v z < ((ux + δ : ℝ) : EReal) + ((vx + δ : ℝ) : EReal) :=
              EReal.add_lt_add hzu hzv
          _ = (r : EReal) := by rw [← EReal.coe_add]; congr 1; dsimp [δ]; ring

private lemma tendsto_coe_mul_ereal {f : ℕ → ℝ} {a : EReal} (ha : a < ⊤)
    (hf : Tendsto (fun k ↦ (f k : EReal)) atTop (𝓝 a)) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k ↦ ((c * f k : ℝ) : EReal)) atTop (𝓝 ((c : EReal) * a)) := by
  induction a using EReal.rec with
  | top => exact absurd rfl ha.ne
  | coe r =>
    have hfr : Tendsto f atTop (𝓝 r) := EReal.tendsto_coe.mp hf
    rw [← EReal.coe_mul]
    exact EReal.tendsto_coe.mpr (tendsto_const_nhds.mul hfr)
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hc]
    rw [EReal.tendsto_nhds_bot_iff_real] at hf ⊢
    intro M
    filter_upwards [hf (M / c)] with k hk
    rw [EReal.coe_lt_coe_iff] at hk ⊢
    have := (lt_div_iff₀ hc).mp hk
    linarith

private lemma eventually_lt_of_tendsto_ereal_lt_top {g : ℕ → ℝ} {b : EReal} (hb : b < ⊤)
    (hg : Tendsto (fun k ↦ (g k : EReal)) atTop (𝓝 b)) :
    ∃ B : ℝ, ∀ᶠ k in atTop, g k < B := by
  induction b using EReal.rec with
  | top => exact absurd rfl hb.ne
  | bot =>
    refine ⟨1, ?_⟩
    rw [EReal.tendsto_nhds_bot_iff_real] at hg
    filter_upwards [hg 1] with k hk
    exact EReal.coe_lt_coe_iff.mp hk
  | coe s =>
    refine ⟨s + 1, ?_⟩
    have hgr : Tendsto g atTop (𝓝 s) := EReal.tendsto_coe.mp hg
    exact hgr.eventually (gt_mem_nhds (lt_add_one s))

private lemma tendsto_add_ereal {f g : ℕ → ℝ} {a b : EReal} (ha : a < ⊤) (hb : b < ⊤)
    (hf : Tendsto (fun k ↦ (f k : EReal)) atTop (𝓝 a))
    (hg : Tendsto (fun k ↦ (g k : EReal)) atTop (𝓝 b)) :
    Tendsto (fun k ↦ ((f k + g k : ℝ) : EReal)) atTop (𝓝 (a + b)) := by
  induction a using EReal.rec with
  | top => exact absurd rfl ha.ne
  | bot =>
    obtain ⟨B, hB⟩ := eventually_lt_of_tendsto_ereal_lt_top hb hg
    rw [EReal.bot_add, EReal.tendsto_nhds_bot_iff_real]
    rw [EReal.tendsto_nhds_bot_iff_real] at hf
    intro M
    filter_upwards [hf (M - B), hB] with k hfk hgk
    rw [EReal.coe_lt_coe_iff] at hfk ⊢
    linarith
  | coe r =>
    induction b using EReal.rec with
    | top => exact absurd rfl hb.ne
    | bot =>
      rw [EReal.add_bot, EReal.tendsto_nhds_bot_iff_real]
      rw [EReal.tendsto_nhds_bot_iff_real] at hg
      have hfr : Tendsto f atTop (𝓝 r) := EReal.tendsto_coe.mp hf
      intro M
      filter_upwards [hfr.eventually (gt_mem_nhds (lt_add_one r)), hg (M - (r + 1))] with k hfk hgk
      rw [EReal.coe_lt_coe_iff] at hgk ⊢
      linarith
    | coe s =>
      rw [← EReal.coe_add]
      exact EReal.tendsto_coe.mpr ((EReal.tendsto_coe.mp hf).add (EReal.tendsto_coe.mp hg))

/-- **Convexity of `IsKahlerPSH`**: for any `σ`-plurisubharmonic functions `u₀, u₁ ∈ PSH(M, σ)` on
a Borel Lindelöf Kähler manifold `(M, σ)` and any weight `t ∈ (0, 1)`, the convex combination
`x ↦ (1 - t) * u₀ x + t * u₁ x` belongs to `PSH(M, σ)`. -/
theorem isKahlerPSH_one_sub_smul_add_smul [BorelSpace M] [LindelofSpace M] {hσ : σ.IsKahler E}
    {u₀ u₁ : M → EReal} (hu₀ : IsKahlerPSH hσ u₀) (hu₁ : IsKahlerPSH hσ u₁)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    IsKahlerPSH hσ (fun x ↦ ((1 - t : ℝ) : EReal) * u₀ x + ((t : ℝ) : EReal) * u₁ x) := by
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have hm₀ : Measurable fun x ↦ (u₀ x).abs :=
    EReal.measurable_abs.comp (IsKahlerPSH.measurable hu₀)
  have hm₁ : Measurable fun x ↦ (u₁ x).abs :=
    EReal.measurable_abs.comp (IsKahlerPSH.measurable hu₁)
  obtain ⟨husc₀, htop₀, hint₀, φ₀, hφ₀_mem, hφ₀_mono, hφ₀_lim⟩ := hu₀
  obtain ⟨husc₁, htop₁, hint₁, φ₁, hφ₁_mem, hφ₁_mono, hφ₁_lim⟩ := hu₁
  have htop₀' : ∀ x, ((1 - t : ℝ) : EReal) * u₀ x < ⊤ :=
    fun x ↦ ereal_coe_mul_lt_top ht1 (htop₀ x)
  have htop₁' : ∀ x, ((t : ℝ) : EReal) * u₁ x < ⊤ :=
    fun x ↦ ereal_coe_mul_lt_top ht0 (htop₁ x)
  refine ⟨upperSemicontinuous_add_ereal
      (upperSemicontinuous_coe_mul_ereal husc₀ ht1)
      (upperSemicontinuous_coe_mul_ereal husc₁ ht0) htop₀' htop₁',
    fun x ↦ EReal.add_lt_top (htop₀' x).ne (htop₁' x).ne, ?_,
    ⟨fun k ↦ (1 - t) • φ₀ k + t • φ₁ k,
      fun k ↦ σ.one_sub_smul_add_smul_mem_kahlerPotentials (hφ₀_mem k) (hφ₁_mem k)
        (Set.Ioo_subset_Icc_self ht),
      fun k x ↦ by
        change (1 - t) * φ₀ (k + 1) x + t * φ₁ (k + 1) x ≤ (1 - t) * φ₀ k x + t * φ₁ k x
        exact add_le_add
          (mul_le_mul_of_nonneg_left (hφ₀_mono k x) ht1.le)
          (mul_le_mul_of_nonneg_left (hφ₁_mono k x) ht0.le),
      fun x ↦ ?_⟩⟩
  · calc ∫⁻ x, (((1 - t : ℝ) : EReal) * u₀ x + ((t : ℝ) : EReal) * u₁ x).abs ∂kahlerMeasure hσ
        ≤ ∫⁻ x, (ENNReal.ofReal (1 - t) * (u₀ x).abs + ENNReal.ofReal t * (u₁ x).abs)
            ∂kahlerMeasure hσ := lintegral_mono fun x ↦ by
          refine (ereal_abs_add_le _ _).trans ?_
          rw [EReal.abs_mul, EReal.abs_mul, EReal.abs_def, EReal.abs_def,
            abs_of_pos ht1, abs_of_pos ht0]
      _ = ENNReal.ofReal (1 - t) * (∫⁻ x, (u₀ x).abs ∂kahlerMeasure hσ) +
            ENNReal.ofReal t * (∫⁻ x, (u₁ x).abs ∂kahlerMeasure hσ) := by
          rw [lintegral_add_left (hm₀.const_mul _) _, lintegral_const_mul _ hm₀,
            lintegral_const_mul _ hm₁]
      _ < ⊤ := ENNReal.add_lt_top.mpr
          ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint₀,
           ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint₁⟩
  · have hlim : Tendsto
        (fun k ↦ (((1 - t) * φ₀ k x + t * φ₁ k x : ℝ) : EReal))
        atTop (𝓝 (((1 - t : ℝ) : EReal) * u₀ x + ((t : ℝ) : EReal) * u₁ x)) :=
      tendsto_add_ereal (htop₀' x) (htop₁' x)
        (tendsto_coe_mul_ereal (htop₀ x) (hφ₀_lim x) ht1)
        (tendsto_coe_mul_ereal (htop₁ x) (hφ₁_lim x) ht0)
    have hfun : (fun k ↦ (((((1 - t) • φ₀ k + t • φ₁ k) x : ℝ)) : EReal)) =
        fun k ↦ (((1 - t) * φ₀ k x + t * φ₁ k x : ℝ) : EReal) :=
      funext fun k ↦ by
        rw [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, ContMDiffMap.coe_smul,
          Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [hfun]
    exact hlim

end PSHConvexity

/-! ### Part 3: Unconditional Monge–Ampère solvability for smooth Kähler potentials -/

section SmoothPotentialSolutions

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- **Smooth Kähler potential Monge–Ampère solvability (full mass)**: for any smooth Kähler
potential `φ ∈ σ.kahlerPotentials` on a compact Hausdorff Kähler manifold `(M, σ)` of positive
complex dimension, `(fun x ↦ (φ x : EReal))` is a full-mass Monge–Ampère solution for the
perturbed Kähler volume measure `kahlerMeasure ((hσ.isKahler_perturbedForm_iff φ).mpr hφ)`. -/
theorem isFullMassMASolution_of_mem_kahlerPotentials [BorelSpace M] [T2Space M] [CompactSpace M]
    (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials) :
    IsFullMassMASolution hσ (fun x ↦ (φ x : EReal))
      (kahlerMeasure ((hσ.isKahler_perturbedForm_iff φ).mpr hφ)) := by
  let hφ' : (σ.perturbedForm φ).IsKahler E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  have hdens : kahlerMeasure hφ' =
      (kahlerMeasure hσ).withDensity
        (fun x ↦ ENNReal.ofReal (hσ.maRatio (σ.perturbedForm φ) rfl x)) :=
    hσ.kahlerVolMeasure_eq_withDensity_maRatio hφ' rfl
  have hmass : kahlerMeasure hφ' Set.univ = kahlerMeasure hσ Set.univ :=
    hσ.kahlerVolMeasure_perturbed_univ rfl hn hφ
  refine ⟨isKahlerPSH_of_mem_kahlerPotentials hσ hφ,
    hdens ▸ isNonPluripolarMeasure_withDensity hσ _,
    hmass, fun _ ↦ φ, fun _ ↦ hφ', fun _ _ ↦ le_rfl, fun _ ↦ tendsto_const_nhds,
    kahlerMeasure_sublevel_le_of_continuous
      (fun _ ↦ hφ') (u := ⟨φ, φ.contMDiff.continuous⟩) (fun _ _ ↦ le_rfl)
      (fun _ ↦ tendsto_const_nhds),
    fun _ ↦ tendsto_const_nhds⟩

/-- **Smooth Kähler potential Monge–Ampère solvability (finite energy)**: for any smooth Kähler
potential `φ ∈ σ.kahlerPotentials` on a compact Hausdorff Kähler manifold `(M, σ)` of positive
complex dimension, `(fun x ↦ (φ x : EReal))` is a finite-energy Monge–Ampère solution for the
perturbed Kähler volume measure `kahlerMeasure ((hσ.isKahler_perturbedForm_iff φ).mpr hφ)`. -/
theorem isFiniteEnergyMASolution_of_mem_kahlerPotentials [BorelSpace M] [T2Space M]
    [CompactSpace M] (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials) :
    IsFiniteEnergyMASolution hσ (fun x ↦ (φ x : EReal))
      (kahlerMeasure ((hσ.isKahler_perturbedForm_iff φ).mpr hφ)) :=
  isFiniteEnergyMASolution_of_continuous
    (u := ⟨φ, φ.contMDiff.continuous⟩) (isFullMassMASolution_of_mem_kahlerPotentials hn hσ hφ)

/-- **Normalized finite-energy Monge–Ampère solvability for smooth Kähler potentials**: on a
nonempty compact Hausdorff Kähler manifold `(M, σ)` of positive complex dimension, every smooth
Kähler potential `φ ∈ σ.kahlerPotentials` admits a real shift `c : ℝ` such that
`x ↦ (φ x + c : EReal)` is normalized (`sSup = 0`) and is a finite-energy Monge–Ampère solution
for the perturbed Kähler volume measure. -/
theorem exists_normalized_finiteEnergy_of_mem_kahlerPotentials [BorelSpace M] [T2Space M]
    [CompactSpace M] [Nonempty M] (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials) :
    ∃ c : ℝ, sSup (Set.range fun x : M ↦ ((φ x + c : ℝ) : EReal)) = 0 ∧
      IsFiniteEnergyMASolution hσ (fun x ↦ ((φ x + c : ℝ) : EReal))
        (kahlerMeasure ((hσ.isKahler_perturbedForm_iff φ).mpr hφ)) := by
  have hsol := isFiniteEnergyMASolution_of_mem_kahlerPotentials hn hσ hφ
  obtain ⟨c, hc⟩ := hsol.1.1.exists_add_const_sSup_range_eq_zero
  refine ⟨c, ?_, ?_⟩
  · simpa only [EReal.coe_add] using hc
  · simpa only [EReal.coe_add] using hsol.add_const c

end SmoothPotentialSolutions

/-! ### Part 4: Unnormalized Dinew uniqueness and convex combinations of measures -/

section GuedjZeriahiCorollaries

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

private lemma ereal_add_coe_sub_coe (a : EReal) (c₁ c₂ : ℝ) :
    (a + (c₁ : EReal)) + ((c₂ : ℝ) : EReal) = a + ((c₁ + c₂ : ℝ) : EReal) := by
  induction a using EReal.rec with
  | bot => simp [EReal.bot_add]
  | top => simp
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
    congr 1; ring

/-- **Dinew's unnormalized constant-difference uniqueness in `ℰ(M, σ)`** (S. Dinew 2009, Theorem 1;
V. Guedj & A. Zeriahi 2007): if `u₁, u₂ : M → EReal` are any two full-mass Monge–Ampère solutions
for the same Borel measure `μ` on a compact connected Hausdorff Kähler manifold of positive complex
dimension, then there exists a real constant `c : ℝ` such that `u₁ x = u₂ x + c` for all `x ∈ M`. -/
@[megatheorem_corollary]
theorem eq_add_const_of_isFullMassMASolution
    (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {μ : Measure M} {u₁ u₂ : M → EReal}
    (hu₁ : IsFullMassMASolution hσ u₁ μ) (hu₂ : IsFullMassMASolution hσ u₂ μ) :
    ∃ c : ℝ, ∀ x : M, u₁ x = u₂ x + (c : EReal) := by
  obtain ⟨c₁, hc₁⟩ := hu₁.1.exists_add_const_sSup_range_eq_zero
  obtain ⟨c₂, hc₂⟩ := hu₂.1.exists_add_const_sSup_range_eq_zero
  have heq := dinew_fullMass_unique hn hσ hu₁.2.2.1
    (fun x ↦ u₁ x + (c₁ : EReal)) (fun x ↦ u₂ x + (c₂ : EReal))
    (hu₁.add_const c₁) hc₁ (hu₂.add_const c₂) hc₂
  refine ⟨c₂ - c₁, fun x ↦ ?_⟩
  have hx := congrArg (fun f : M → EReal ↦ f x + ((-c₁ : ℝ) : EReal)) heq
  rw [ereal_add_coe_sub_coe (u₁ x) c₁ (-c₁), ereal_add_coe_sub_coe (u₂ x) c₂ (-c₁),
    add_neg_cancel, EReal.coe_zero, add_zero] at hx
  simpa only [sub_eq_add_neg] using hx

/-- **Convex-combination solvability in `ℰ(M, σ)`**: any convex combination
`(1 - t) • μ₁ + t • μ₂` (`t ∈ [0, 1]`) of two normalized `σ`-non-pluripolar Borel measures is
again `σ`-non-pluripolar of total mass `kahlerMeasure hσ Set.univ`, and therefore admits a unique
normalized full-mass Monge–Ampère solution `u : M → EReal` with `sSup (Set.range u) = 0`. -/
@[megatheorem_corollary]
theorem existsUnique_fullMass_convexCombination
    (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {μ₁ μ₂ : Measure M}
    (hμ₁_mass : μ₁ Set.univ = kahlerMeasure hσ Set.univ)
    (hμ₂_mass : μ₂ Set.univ = kahlerMeasure hσ Set.univ)
    (hnp₁ : IsNonPluripolarMeasure hσ μ₁) (hnp₂ : IsNonPluripolarMeasure hσ μ₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃! u : M → EReal,
      IsFullMassMASolution hσ u (ENNReal.ofReal (1 - t) • μ₁ + ENNReal.ofReal t • μ₂) ∧
        sSup (Set.range u) = 0 := by
  have hmass : (ENNReal.ofReal (1 - t) • μ₁ + ENNReal.ofReal t • μ₂) Set.univ =
      kahlerMeasure hσ Set.univ := by
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hμ₁_mass, hμ₂_mass, ← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1,
      sub_add_cancel, ENNReal.ofReal_one, one_mul]
  exact guedjZeriahi_existsUnique_fullMass_of_isNonPluripolar hn hσ hmass
    (isNonPluripolarMeasure_add (isNonPluripolarMeasure_smul hnp₁ _)
      (isNonPluripolarMeasure_smul hnp₂ _))

/-- **Convex-combination solvability in `ℰ¹(M, σ)`**: any convex combination
`(1 - t) • μ₁ + t • μ₂` (`t ∈ [0, 1]`) of two Borel measures admitting finite-energy Monge–Ampère
solutions admits a unique normalized finite-energy Monge–Ampère solution `u : M → EReal` with
`sSup (Set.range u) = 0`. -/
@[megatheorem_corollary]
theorem existsUnique_finiteEnergy_convexCombination
    (hn : 0 < Module.finrank ℂ E) (hσ : σ.IsKahler E)
    {w₁ w₂ : M → EReal} {μ₁ μ₂ : Measure M}
    (hw₁ : IsFiniteEnergyMASolution hσ w₁ μ₁) (hw₂ : IsFiniteEnergyMASolution hσ w₂ μ₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃! u : M → EReal,
      IsFiniteEnergyMASolution hσ u (ENNReal.ofReal (1 - t) • μ₁ + ENNReal.ofReal t • μ₂) ∧
        sSup (Set.range u) = 0 := by
  obtain ⟨c₁, hc₁⟩ := hw₁.1.1.exists_add_const_sSup_range_eq_zero
  obtain ⟨c₂, hc₂⟩ := hw₂.1.1.exists_add_const_sSup_range_eq_zero
  have hint₁ : ∀ (v : M → EReal) (η : Measure M),
      IsFiniteEnergyMASolution hσ v η → ∫⁻ x, (v x).abs ∂μ₁ < ⊤ :=
    (guedjZeriahi_finiteEnergy_iff hn hσ hw₁.1.2.2.1).mp ⟨_, hw₁.add_const c₁, hc₁⟩
  have hint₂ : ∀ (v : M → EReal) (η : Measure M),
      IsFiniteEnergyMASolution hσ v η → ∫⁻ x, (v x).abs ∂μ₂ < ⊤ :=
    (guedjZeriahi_finiteEnergy_iff hn hσ hw₂.1.2.2.1).mp ⟨_, hw₂.add_const c₂, hc₂⟩
  have hmass : (ENNReal.ofReal (1 - t) • μ₁ + ENNReal.ofReal t • μ₂) Set.univ =
      kahlerMeasure hσ Set.univ := by
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hw₁.1.2.2.1, hw₂.1.2.2.1, ← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1,
      sub_add_cancel, ENNReal.ofReal_one, one_mul]
  obtain ⟨u, hu, hsup⟩ := (guedjZeriahi_finiteEnergy_iff hn hσ hmass).mpr fun v η hv ↦ by
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hint₁ v η hv),
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hint₂ v η hv)⟩
  exact ⟨u, ⟨hu, hsup⟩, fun v ⟨hv, hvsup⟩ ↦
    dinew_fullMass_unique hn hσ hmass v u hv.1 hvsup hu.1 hsup⟩

end GuedjZeriahiCorollaries

/-! ### Part 5: Non-constant smooth Monge–Ampère witness on `OnePoint ℂ` -/

section NonConstantSphereWitness

private def spherePotentialBaseFn (z : ℂ) : ℝ := (4 * Real.pi)⁻¹ * (1 + ‖z‖ ^ 2)⁻¹

private lemma contDiff_spherePotentialBaseFn : ContDiff ℝ ∞ spherePotentialBaseFn := by
  have hden : ContDiff ℝ ∞ (fun z : ℂ ↦ 1 + (z.re ^ 2 + z.im ^ 2)) :=
    contDiff_const.add ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))
  have hinv : ContDiff ℝ ∞ (fun z : ℂ ↦ (4 * Real.pi)⁻¹ * (1 + (z.re ^ 2 + z.im ^ 2))⁻¹) :=
    contDiff_const.mul (hden.inv fun z ↦ by positivity)
  have hfn : spherePotentialBaseFn =
      fun z : ℂ ↦ (4 * Real.pi)⁻¹ * (1 + (z.re ^ 2 + z.im ^ 2))⁻¹ := by
    funext z
    simp only [spherePotentialBaseFn, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hfn]
  exact hinv

private def spherePotentialVal : OnePoint ℂ → ℝ
  | Option.some z => spherePotentialBaseFn z
  | Option.none => 0

private lemma spherePotentialVal_coe (z : ℂ) :
    spherePotentialVal (z : OnePoint ℂ) = spherePotentialBaseFn z := rfl

private lemma spherePotentialVal_infty : spherePotentialVal (OnePoint.infty : OnePoint ℂ) = 0 := rfl

private lemma spherePotentialVal_comp_invChart_symm (w : ℂ) :
    spherePotentialVal (OnePoint.invChart.symm w) =
      (4 * Real.pi)⁻¹ - spherePotentialBaseFn w := by
  by_cases hw : w = 0
  · subst hw
    rw [OnePoint.invChart_symm_zero, spherePotentialVal_infty, spherePotentialBaseFn]
    norm_num [norm_zero]
  · rw [OnePoint.invChart_symm_of_ne_zero hw, spherePotentialVal_coe, spherePotentialBaseFn,
      spherePotentialBaseFn, norm_inv]
    field_simp
    ring

private def spherePotential : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨spherePotentialVal, by
    intro x
    rcases eq_or_ne x (OnePoint.infty : OnePoint ℂ) with rfl | hx
    · have hcont_chart : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
          (OnePoint.invChart : OnePoint ℂ → ℂ) (OnePoint.infty : OnePoint ℂ) := by
        simpa only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp,
          OnePoint.chartAt_infty] using
          contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := (OnePoint.infty : OnePoint ℂ))
      have hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
          (fun w : ℂ ↦ (4 * Real.pi)⁻¹ - spherePotentialBaseFn w)
          (OnePoint.invChart (OnePoint.infty : OnePoint ℂ)) :=
        (contDiff_const.sub contDiff_spherePotentialBaseFn).contMDiff.contMDiffAt
      have hev : (fun y : OnePoint ℂ ↦
          (4 * Real.pi)⁻¹ - spherePotentialBaseFn (OnePoint.invChart y))
          =ᶠ[𝓝 (OnePoint.infty : OnePoint ℂ)] spherePotentialVal := by
        have hmem : (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source ∈
            𝓝 (OnePoint.infty : OnePoint ℂ) := by
          refine OnePoint.invChart.open_source.mem_nhds ?_
          rw [OnePoint.invChart_source]
          exact Set.mem_compl_singleton_iff.mpr (OnePoint.coe_ne_infty (0 : ℂ)).symm
        filter_upwards [hmem] with y hy
        rw [← spherePotentialVal_comp_invChart_symm (OnePoint.invChart y),
          OnePoint.invChart.left_inv hy]
      exact (hg.comp (OnePoint.infty : OnePoint ℂ) hcont_chart).congr_of_eventuallyEq hev.symm
    · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hx
      have hcont_chart : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
          (OnePoint.affineChart : OnePoint ℂ → ℂ) (z : OnePoint ℂ) := by
        simpa only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp,
          OnePoint.chartAt_coe] using
          contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := (z : OnePoint ℂ))
      have hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ spherePotentialBaseFn
          (OnePoint.affineChart (z : OnePoint ℂ)) :=
        contDiff_spherePotentialBaseFn.contMDiff.contMDiffAt
      have hev : (fun y : OnePoint ℂ ↦ spherePotentialBaseFn (OnePoint.affineChart y))
          =ᶠ[𝓝 (z : OnePoint ℂ)] spherePotentialVal := by
        have hmem : (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source ∈
            𝓝 (z : OnePoint ℂ) := by
          refine OnePoint.affineChart.open_source.mem_nhds ?_
          rw [OnePoint.affineChart_source]
          exact Set.mem_compl_singleton_iff.mpr (OnePoint.coe_ne_infty z)
        filter_upwards [hmem] with y hy
        have hcoe : OnePoint.affineChart.symm (OnePoint.affineChart y) = y :=
          OnePoint.affineChart.left_inv hy
        conv_rhs => rw [← hcoe]
        rw [OnePoint.affineChart_symm_apply, spherePotentialVal_coe]
      exact (hg.comp (z : OnePoint ℂ) hcont_chart).congr_of_eventuallyEq hev.symm⟩

private lemma fromTangentSpace_ofComplexManifold_complex' (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    NormedSpace.fromTangentSpace z (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ z v) =
      Complex.I * NormedSpace.fromTangentSpace z v :=
  (NormedSpace.fromTangentSpace_apply z _).trans
    ((SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) (M := ℂ) z v).trans
      (smul_eq_mul Complex.I (NormedSpace.fromTangentSpace z v)))

private lemma spherePotentialBase_realIDelDelBar_eval₂ (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    let f : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
      ⟨spherePotentialBaseFn, contDiff_spherePotentialBaseFn.contMDiff⟩
    (realIDelDelBar ℂ f).eval₂ z v (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ z v) =
      2 * (4 * Real.pi)⁻¹ * (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) ^ 3 *
        ((NormedSpace.fromTangentSpace z v).re ^ 2 +
          (NormedSpace.fromTangentSpace z v).im ^ 2) := by
  intro f
  let c₀ : ℝ := (4 * Real.pi)⁻¹
  let D : ℂ → ℝ := fun y ↦ 1 + y.re ^ 2 + y.im ^ 2
  have hD_pos (y : ℂ) : 0 < D y := by dsimp [D]; positivity
  have hD_norm (y : ℂ) : D y = 1 + ‖y‖ ^ 2 := by
    dsimp [D]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hdD (y : ℂ) : HasFDerivAt D
      ((2 * y.re) • Complex.reCLM + (2 * y.im) • Complex.imCLM) y := by
    have hr := (Complex.reCLM.hasFDerivAt (x := y)).pow 2
    have hi := (Complex.imCLM.hasFDerivAt (x := y)).pow 2
    have hsum : HasFDerivAt D _ y :=
      ((hasFDerivAt_const (1 : ℝ) y).add (hr.add hi)).congr_of_eventuallyEq
        (Eventually.of_forall fun x : ℂ ↦ by dsimp [D]; ring)
    refine hsum.congr_fderiv ?_
    ext w
    simp only [add_apply, zero_add, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      smul_eq_mul]
    ring
  have hdD_inv (y : ℂ) : HasFDerivAt (fun x ↦ (D x)⁻¹)
      ((-(D y ^ 2)⁻¹) • ((2 * y.re) • Complex.reCLM + (2 * y.im) • Complex.imCLM)) y :=
    (hasDerivAt_inv (hD_pos y).ne').comp_hasFDerivAt y (hdD y)
  have hdf (y : ℂ) : HasFDerivAt spherePotentialBaseFn
      ((-(2 * c₀ / D y ^ 2)) • (y.re • Complex.reCLM + y.im • Complex.imCLM)) y := by
    have hfn : spherePotentialBaseFn = fun x ↦ c₀ * (D x)⁻¹ := by
      funext x; rw [spherePotentialBaseFn, hD_norm]
    rw [hfn]
    refine ((hdD_inv y).const_mul c₀).congr_fderiv ?_
    ext w
    simp only [c₀, smul_apply, add_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    ring
  have hη (y : ℂ) (w : TangentSpace 𝓘(ℝ, ℂ) y) :
      (realHalfDC ℂ f).1 y ![w] =
        (c₀ / D y ^ 2) * (y.im * (NormedSpace.fromTangentSpace y w).re -
          y.re * (NormedSpace.fromTangentSpace y w).im) := by
    rw [realHalfDC_apply, mvfderiv_eq_fderiv_apply]
    have hfn : (f : ℂ → ℝ) = spherePotentialBaseFn := rfl
    have hwI : (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ y w : ℂ) =
        Complex.I * NormedSpace.fromTangentSpace y w :=
      (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) y _).symm.trans
        (fromTangentSpace_ofComplexManifold_complex' y w)
    rw [hfn, (hdf y).fderiv, hwI]
    simp only [smul_apply, add_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      zero_add]
    ring
  let Θ : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ := (realHalfDC ℂ f).1
  have hdΘ : Differentiable ℝ Θ :=
    (isSmoothForm_modelSpace_iff.1 (realHalfDC ℂ f).isSmoothForm).differentiable (by simp)
  have hcoord (u y : ℂ) : Θ y (fun _ ↦ u) = (c₀ / D y ^ 2) * (y.im * u.re - y.re * u.im) := by
    have hv : (fun _ : Fin 1 ↦ (u : TangentSpace 𝓘(ℝ, ℂ) y)) =
        ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u] := by
      ext i; fin_cases i; exact (NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) y u).symm
    change (realHalfDC ℂ f).1 y (fun _ ↦ u) = _
    rw [hv, hη, (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).apply_symm_apply]
  let v₀ : ℂ := NormedSpace.fromTangentSpace z v
  let w₀ : ℂ := Complex.I * v₀
  have hvec : ![v, SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ z v] =
      (![v₀, w₀] : Fin 2 → TangentSpace 𝓘(ℝ, ℂ) z) := by
    ext i; fin_cases i
    · dsimp only [Matrix.cons_val_zero, v₀]
      exact (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) z v).symm
    · dsimp only [Matrix.cons_val_one, w₀, v₀]
      exact (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) z _).symm.trans
        (fromTangentSpace_ofComplexManifold_complex' z v)
  rw [SmoothBundleForm.eval₂_apply, coe_realIDelDelBar, hvec]
  refine ((congrArg (fun A : ℂ [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![v₀, w₀])
    (mextDeriv_eq_extDeriv (realHalfDC ℂ f).1 z)).trans
    (extDeriv_apply_pair_of_differentiableAt (hdΘ z) v₀ w₀)).trans ?_
  have hd_inv2 : HasFDerivAt (fun y : ℂ ↦ c₀ / D y ^ 2)
      ((-(4 * c₀ / D z ^ 3)) • (z.re • Complex.reCLM + z.im • Complex.imCLM)) z := by
    have hinv2 : (fun y : ℂ ↦ c₀ / D y ^ 2) = fun y : ℂ ↦ c₀ * ((D y)⁻¹ * (D y)⁻¹) := by
      funext y; rw [div_eq_mul_inv, sq, mul_inv]
    rw [hinv2]
    refine (((hdD_inv z).mul (hdD_inv z)).const_mul c₀).congr_fderiv ?_
    ext x
    simp only [smul_apply, add_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    have hDz : D z ≠ 0 := (hD_pos z).ne'
    field_simp
    ring
  have hd_u (u : ℂ) : HasFDerivAt (fun y : ℂ ↦ Θ y fun _ ↦ u)
      ((z.im * u.re - z.re * u.im) •
          ((-(4 * c₀ / D z ^ 3)) • (z.re • Complex.reCLM + z.im • Complex.imCLM)) +
        (c₀ / D z ^ 2) • (u.re • Complex.imCLM - u.im • Complex.reCLM)) z := by
    have hfn : (fun y : ℂ ↦ Θ y fun _ ↦ u) =
        fun y : ℂ ↦ (c₀ / D y ^ 2) * (y.im * u.re - y.re * u.im) := funext (hcoord u)
    rw [hfn]
    have hL : HasFDerivAt (fun y : ℂ ↦ y.im * u.re - y.re * u.im)
        (u.re • Complex.imCLM - u.im • Complex.reCLM) z :=
      ((Complex.imCLM.hasFDerivAt (x := z)).mul_const u.re).sub
        ((Complex.reCLM.hasFDerivAt (x := z)).mul_const u.im)
    refine (hd_inv2.mul hL).congr_fderiv ?_
    ext x
    simp only [add_apply, sub_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      smul_eq_mul]
    ring
  rw [(hd_u w₀).fderiv, (hd_u v₀).fderiv]
  simp only [w₀, add_apply, sub_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, zero_add]
  have hDz : D z ≠ 0 := (hD_pos z).ne'
  dsimp only [c₀, v₀]
  rw [← hD_norm z]
  field_simp
  have hz_norm : ‖z‖ ^ 2 = D z - 1 := by rw [hD_norm z]; ring
  rw [hz_norm]
  ring

private lemma mfderiv_onePoint_some (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.some : ℂ → OnePoint ℂ) z v =
      (tangentSpaceCastModel 𝓘(ℝ, ℂ) (z : OnePoint ℂ)).symm
        (tangentSpaceCastModel 𝓘(ℝ, ℂ) z v) := by
  have hwr : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z (OnePoint.some : ℂ → OnePoint ℂ) = id := by
    funext w
    simp [writtenInExtChartAt, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.some : ℂ → OnePoint ℂ) z := by
    have h := (OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ
    rw [modelWithCornersSelf_restrictScalars] at h
    exact h.mdifferentiable (by simp) z
  rw [mfderiv]
  split_ifs
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hwr]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, fderiv_id,
    ContinuousLinearMap.id_apply]
  rfl

private lemma mfderiv_onePoint_invChart_symm_zero (v : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ)) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.invChart.symm : ℂ → OnePoint ℂ) 0 v =
      (tangentSpaceCastModel 𝓘(ℝ, ℂ) (OnePoint.invChart.symm (0 : ℂ))).symm
        (tangentSpaceCastModel 𝓘(ℝ, ℂ) (0 : ℂ) v) := by
  have hwr : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 0
      (OnePoint.invChart.symm : ℂ → OnePoint ℂ) = id := by
    funext w
    simp [writtenInExtChartAt, OnePoint.invChart_symm_zero, OnePoint.chartAt_infty]
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (OnePoint.invChart.symm : ℂ → OnePoint ℂ) 0 := by
    have h := (OnePoint.contMDiff_invChart_symm (𝕜 := ℂ)).restrictScalars ℝ
    rw [modelWithCornersSelf_restrictScalars] at h
    exact h.mdifferentiable (by simp) 0
  rw [mfderiv]
  split_ifs
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hwr]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, fderiv_id,
    ContinuousLinearMap.id_apply]
  rfl

private lemma spherePotential_mem_kahlerPotentials :
    spherePotential ∈ OnePoint.fubiniStudyForm.kahlerPotentials := by
  rw [← OnePoint.isKahler_fubiniStudyForm.isKahler_perturbedForm_iff]
  rw [TauCeti.SmoothTwoForm.isKahler_iff]
  refine ⟨OnePoint.isKahler_fubiniStudyForm.isClosed.perturbedForm spherePotential,
    ⟨OnePoint.isKahler_fubiniStudyForm.invariant.perturbedForm spherePotential, ?_⟩⟩
  rw [SmoothTwoForm.tames_iff]
  let f : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨spherePotentialBaseFn, contDiff_spherePotentialBaseFn.contMDiff⟩
  have h_pos_add (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) (hv : v ≠ 0) :
      0 < OnePoint.fubiniStudyDensity z *
        ((NormedSpace.fromTangentSpace z v).re ^ 2 +
          (NormedSpace.fromTangentSpace z v).im ^ 2) +
        2 * (4 * Real.pi)⁻¹ * (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) ^ 3 *
          ((NormedSpace.fromTangentSpace z v).re ^ 2 +
            (NormedSpace.fromTangentSpace z v).im ^ 2) := by
    have hv' : NormedSpace.fromTangentSpace z v ≠ 0 :=
      fun h0 ↦ hv ((NormedSpace.fromTangentSpace z).injective (h0.trans (map_zero _).symm))
    have hnorm_pos : 0 < (NormedSpace.fromTangentSpace z v).re ^ 2 +
        (NormedSpace.fromTangentSpace z v).im ^ 2 := by
      simpa only [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr hv'
    have hcoeff_le : |2 * (4 * Real.pi)⁻¹ * (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) ^ 3| ≤
        OnePoint.fubiniStudyDensity z / 2 := by
      rw [OnePoint.fubiniStudyDensity_def]
      have habs : |‖z‖ ^ 2 - 1| ≤ 1 + ‖z‖ ^ 2 := by
        rw [abs_le]; constructor <;> linarith [sq_nonneg ‖z‖]
      have hfac_nn : 0 ≤ 2 * (4 * Real.pi)⁻¹ / (1 + ‖z‖ ^ 2) ^ 3 := by positivity
      calc |2 * (4 * Real.pi)⁻¹ * (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) ^ 3|
          = (2 * (4 * Real.pi)⁻¹ / (1 + ‖z‖ ^ 2) ^ 3) * |‖z‖ ^ 2 - 1| := by
            rw [show 2 * (4 * Real.pi)⁻¹ * (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) ^ 3 =
              (2 * (4 * Real.pi)⁻¹ / (1 + ‖z‖ ^ 2) ^ 3) * (‖z‖ ^ 2 - 1) by ring,
              abs_mul, abs_of_nonneg hfac_nn]
        _ ≤ (2 * (4 * Real.pi)⁻¹ / (1 + ‖z‖ ^ 2) ^ 3) * (1 + ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left habs hfac_nn
        _ = (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ / 2 := by
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp; ring
    have hlow := (neg_le_abs _).trans hcoeff_le
    have hsum : 0 < OnePoint.fubiniStudyDensity z +
        2 * (4 * Real.pi)⁻¹ * (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) ^ 3 := by
      linarith [OnePoint.fubiniStudyDensity_pos z]
    calc 0 < (OnePoint.fubiniStudyDensity z +
          2 * (4 * Real.pi)⁻¹ * (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) ^ 3) *
            ((NormedSpace.fromTangentSpace z v).re ^ 2 +
              (NormedSpace.fromTangentSpace z v).im ^ 2) := mul_pos hsum hnorm_pos
      _ = _ := by ring
  have h_pos_sub (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) (hv : v ≠ 0) :
      0 < OnePoint.fubiniStudyDensity z *
        ((NormedSpace.fromTangentSpace z v).re ^ 2 +
          (NormedSpace.fromTangentSpace z v).im ^ 2) -
        2 * (4 * Real.pi)⁻¹ * (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) ^ 3 *
          ((NormedSpace.fromTangentSpace z v).re ^ 2 +
            (NormedSpace.fromTangentSpace z v).im ^ 2) := by
    have hv' : NormedSpace.fromTangentSpace z v ≠ 0 :=
      fun h0 ↦ hv ((NormedSpace.fromTangentSpace z).injective (h0.trans (map_zero _).symm))
    have hnorm_pos : 0 < (NormedSpace.fromTangentSpace z v).re ^ 2 +
        (NormedSpace.fromTangentSpace z v).im ^ 2 := by
      simpa only [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr hv'
    have hcoeff_le : |2 * (4 * Real.pi)⁻¹ * (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) ^ 3| ≤
        OnePoint.fubiniStudyDensity z / 2 := by
      rw [OnePoint.fubiniStudyDensity_def]
      have habs : |‖z‖ ^ 2 - 1| ≤ 1 + ‖z‖ ^ 2 := by
        rw [abs_le]; constructor <;> linarith [sq_nonneg ‖z‖]
      have hfac_nn : 0 ≤ 2 * (4 * Real.pi)⁻¹ / (1 + ‖z‖ ^ 2) ^ 3 := by positivity
      calc |2 * (4 * Real.pi)⁻¹ * (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) ^ 3|
          = (2 * (4 * Real.pi)⁻¹ / (1 + ‖z‖ ^ 2) ^ 3) * |‖z‖ ^ 2 - 1| := by
            rw [show 2 * (4 * Real.pi)⁻¹ * (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) ^ 3 =
              (2 * (4 * Real.pi)⁻¹ / (1 + ‖z‖ ^ 2) ^ 3) * (‖z‖ ^ 2 - 1) by ring,
              abs_mul, abs_of_nonneg hfac_nn]
        _ ≤ (2 * (4 * Real.pi)⁻¹ / (1 + ‖z‖ ^ 2) ^ 3) * (1 + ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left habs hfac_nn
        _ = (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ / 2 := by
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp; ring
    have hupp := (le_abs_self _).trans hcoeff_le
    have hsub : 0 < OnePoint.fubiniStudyDensity z -
        2 * (4 * Real.pi)⁻¹ * (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) ^ 3 := by
      linarith [OnePoint.fubiniStudyDensity_pos z]
    calc 0 < (OnePoint.fubiniStudyDensity z -
          2 * (4 * Real.pi)⁻¹ * (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) ^ 3) *
            ((NormedSpace.fromTangentSpace z v).re ^ 2 +
              (NormedSpace.fromTangentSpace z v).im ^ 2) := mul_pos hsub hnorm_pos
      _ = _ := by ring
  have hcoeℂ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ (OnePoint.some : ℂ → OnePoint ℂ) :=
    OnePoint.contMDiff_coe.of_le le_top
  have hcoeR : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (OnePoint.some : ℂ → OnePoint ℂ) := by
    simpa using hcoeℂ.restrictScalars ℝ
  intro x v hv
  rcases eq_or_ne x (OnePoint.infty : OnePoint ℂ) with rfl | hx
  · let g₀ : GL (Fin 2) ℂ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero
        (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) (by simp)
    let ψ : ℂ → OnePoint ℂ := OnePoint.invChart.symm
    have hψℂ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ ψ := OnePoint.contMDiff_invChart_symm.of_le le_top
    have hψR : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ := by simpa using hψℂ.restrictScalars ℝ
    have hψ_eq : ψ = (fun y : OnePoint ℂ ↦ g₀ • y) ∘ OnePoint.some :=
      funext OnePoint.invChart_symm_eq_smul
    have hpb_fs : SmoothForm.mpullback (fun x : OnePoint ℂ ↦ g₀ • x)
        (contMDiff_const_smul g₀) OnePoint.fubiniStudyForm = OnePoint.fubiniStudyForm := by
      refine (OnePoint.mpullback_smul_fubiniStudyForm_eq_self_iff_exists_star_mul_self_eq_scalar
        g₀).mpr ⟨1, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [g₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply]
    have hcomp_val : spherePotential.comp ⟨ψ, hψR⟩ = ContMDiffMap.const (4 * Real.pi)⁻¹ - f := by
      ext w; exact spherePotentialVal_comp_invChart_symm w
    have hpb_congr {a b : ℂ → OnePoint ℂ} (hab : a = b)
        (ha : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a) (hb : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b) :
        SmoothForm.mpullback a ha OnePoint.fubiniStudyForm =
          SmoothForm.mpullback b hb OnePoint.fubiniStudyForm := by
      subst hab; rfl
    have hpb_total : SmoothForm.mpullback ψ hψR
        (OnePoint.fubiniStudyForm.perturbedForm spherePotential) =
        SmoothForm.mpullback (OnePoint.some : ℂ → OnePoint ℂ) hcoeR OnePoint.fubiniStudyForm -
          realIDelDelBar ℂ f := by
      rw [SmoothTwoForm.perturbedForm_def, map_add]
      have h1 : SmoothForm.mpullback ψ hψR OnePoint.fubiniStudyForm =
          SmoothForm.mpullback (OnePoint.some : ℂ → OnePoint ℂ) hcoeR
            OnePoint.fubiniStudyForm := by
        rw [hpb_congr hψ_eq hψR ((contMDiff_const_smul g₀).comp hcoeR),
          SmoothForm.mpullback_comp _ _ hcoeR (contMDiff_const_smul g₀),
          LinearMap.comp_apply, hpb_fs]
      have h2 : SmoothForm.mpullback ψ hψR (realIDelDelBar ℂ spherePotential) =
          -realIDelDelBar ℂ f := by
        rw [TauCeti.mpullback_realIDelDelBar hψℂ spherePotential, hcomp_val, map_sub,
          realIDelDelBar_const, zero_sub]
      rw [h1, h2, sub_eq_add_neg]
    have hgoal_pt : ∀ (y : OnePoint ℂ) (_ : y = ψ 0) (w : TangentSpace 𝓘(ℝ, ℂ) y), w ≠ 0 →
        0 < (OnePoint.fubiniStudyForm.perturbedForm spherePotential).eval₂ y w
          (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ) y w) := by
      rintro y rfl w hw
      let v' : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) :=
        (tangentSpaceCastModel 𝓘(ℝ, ℂ) (0 : ℂ)).symm
          (tangentSpaceCastModel 𝓘(ℝ, ℂ) (ψ 0) w)
      have hv' : v' ≠ 0 := by
        intro h0
        apply hw
        have h1 := congrArg (tangentSpaceCastModel 𝓘(ℝ, ℂ) (0 : ℂ)) h0
        rw [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h1
        exact (tangentSpaceCastModel 𝓘(ℝ, ℂ) (ψ 0)).injective (h1.trans (map_zero _).symm)
      let Jv' : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) :=
        SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ (0 : ℂ) v'
      have hmfv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ 0 v' = w := by
        rw [show ψ = OnePoint.invChart.symm from rfl, mfderiv_onePoint_invChart_symm_zero v']
        dsimp only [v']
        rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
      have hJv_eq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ 0 Jv' =
          SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ) (ψ 0) w := by
        have hJ := ((isPseudoholomorphic_ofComplexManifold_iff.mpr
          (hψℂ.mdifferentiable (by simp))).isPseudoholomorphicAt 0).mfderiv_apply_commute v'
        rw [hmfv] at hJ
        exact hJ
      have hev_pb := SmoothForm.eval₂_mpullback ψ hψR
        (OnePoint.fubiniStudyForm.perturbedForm spherePotential) 0 v' Jv'
      rw [hmfv, hJv_eq, hpb_total] at hev_pb
      rw [← hev_pb, sub_eq_add_neg, SmoothBundleForm.eval₂_add, SmoothBundleForm.eval₂_neg,
        SmoothForm.eval₂_mpullback, mfderiv_onePoint_some 0 v', mfderiv_onePoint_some 0 Jv',
        ← sub_eq_add_neg]
      have hfs : SmoothBundleForm.eval₂ OnePoint.fubiniStudyForm ((0 : ℂ) : OnePoint ℂ)
          ((tangentSpaceCastModel 𝓘(ℝ, ℂ) ((0 : ℂ) : OnePoint ℂ)).symm
            (tangentSpaceCastModel 𝓘(ℝ, ℂ) (0 : ℂ) v'))
          ((tangentSpaceCastModel 𝓘(ℝ, ℂ) ((0 : ℂ) : OnePoint ℂ)).symm
            (tangentSpaceCastModel 𝓘(ℝ, ℂ) (0 : ℂ) Jv')) =
          OnePoint.fubiniStudyDensity 0 * ((NormedSpace.fromTangentSpace (0 : ℂ) v').re ^ 2 +
            (NormedSpace.fromTangentSpace (0 : ℂ) v').im ^ 2) := by
        have hJv'' : (tangentSpaceCastModel 𝓘(ℝ, ℂ) (0 : ℂ) Jv') =
            Complex.I * (tangentSpaceCastModel 𝓘(ℝ, ℂ) (0 : ℂ) v') :=
          fromTangentSpace_ofComplexManifold_complex' (0 : ℂ) v'
        change SmoothBundleForm.eval₂ OnePoint.fubiniStudyForm ((0 : ℂ) : OnePoint ℂ)
            (tangentSpaceCastModel 𝓘(ℝ, ℂ) (0 : ℂ) v')
            (tangentSpaceCastModel 𝓘(ℝ, ℂ) (0 : ℂ) Jv') = _
        rw [hJv'', OnePoint.eval₂_fubiniStudyForm_coe]
        congr 1
        set u : ℂ := tangentSpaceCastModel 𝓘(ℝ, ℂ) (0 : ℂ) v'
        simp only [Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
        have hu : u = NormedSpace.fromTangentSpace (0 : ℂ) v' := rfl
        rw [hu]
        ring
      rw [hfs, spherePotentialBase_realIDelDelBar_eval₂ 0 v']
      exact h_pos_sub 0 v' hv'
    exact hgoal_pt OnePoint.infty OnePoint.invChart_symm_zero.symm v hv
  · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hx
    have hcomp_val : spherePotential.comp ⟨OnePoint.some, hcoeR⟩ = f := by
      ext w; exact spherePotentialVal_coe w
    have hpb_total : SmoothForm.mpullback (OnePoint.some : ℂ → OnePoint ℂ) hcoeR
        (OnePoint.fubiniStudyForm.perturbedForm spherePotential) =
        SmoothForm.mpullback (OnePoint.some : ℂ → OnePoint ℂ) hcoeR OnePoint.fubiniStudyForm +
          realIDelDelBar ℂ f := by
      rw [SmoothTwoForm.perturbedForm_def, map_add,
        TauCeti.mpullback_realIDelDelBar hcoeℂ spherePotential, hcomp_val]
    let v' : TangentSpace 𝓘(ℝ, ℂ) z :=
      (tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm
        (tangentSpaceCastModel 𝓘(ℝ, ℂ) (z : OnePoint ℂ) v)
    have hv' : v' ≠ 0 := by
      intro h0
      apply hv
      have h1 := congrArg (tangentSpaceCastModel 𝓘(ℝ, ℂ) z) h0
      rw [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h1
      exact (tangentSpaceCastModel 𝓘(ℝ, ℂ) (z : OnePoint ℂ)).injective
        (h1.trans (map_zero _).symm)
    let Jv' : TangentSpace 𝓘(ℝ, ℂ) z := SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ z v'
    have hmfv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.some : ℂ → OnePoint ℂ) z v' = v := by
      rw [mfderiv_onePoint_some z v']
      dsimp only [v']
      rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
    have hJv_eq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.some : ℂ → OnePoint ℂ) z Jv' =
        SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ) (z : OnePoint ℂ) v := by
      have hJ := ((isPseudoholomorphic_ofComplexManifold_iff.mpr
        (hcoeℂ.mdifferentiable (by simp))).isPseudoholomorphicAt z).mfderiv_apply_commute v'
      rw [hmfv] at hJ
      exact hJ
    have hev_pb := SmoothForm.eval₂_mpullback (OnePoint.some : ℂ → OnePoint ℂ) hcoeR
      (OnePoint.fubiniStudyForm.perturbedForm spherePotential) z v' Jv'
    rw [hmfv, hJv_eq, hpb_total] at hev_pb
    rw [← hev_pb, SmoothBundleForm.eval₂_add, SmoothForm.eval₂_mpullback,
      mfderiv_onePoint_some z v', mfderiv_onePoint_some z Jv']
    have hfs : SmoothBundleForm.eval₂ OnePoint.fubiniStudyForm (z : OnePoint ℂ)
        ((tangentSpaceCastModel 𝓘(ℝ, ℂ) (z : OnePoint ℂ)).symm
          (tangentSpaceCastModel 𝓘(ℝ, ℂ) z v'))
        ((tangentSpaceCastModel 𝓘(ℝ, ℂ) (z : OnePoint ℂ)).symm
          (tangentSpaceCastModel 𝓘(ℝ, ℂ) z Jv')) =
        OnePoint.fubiniStudyDensity z * ((NormedSpace.fromTangentSpace z v').re ^ 2 +
          (NormedSpace.fromTangentSpace z v').im ^ 2) := by
      have hJv'' : (tangentSpaceCastModel 𝓘(ℝ, ℂ) z Jv') =
          Complex.I * (tangentSpaceCastModel 𝓘(ℝ, ℂ) z v') :=
        fromTangentSpace_ofComplexManifold_complex' z v'
      change SmoothBundleForm.eval₂ OnePoint.fubiniStudyForm (z : OnePoint ℂ)
          (tangentSpaceCastModel 𝓘(ℝ, ℂ) z v')
          (tangentSpaceCastModel 𝓘(ℝ, ℂ) z Jv') = _
      rw [hJv'', OnePoint.eval₂_fubiniStudyForm_coe]
      congr 1
      set u : ℂ := tangentSpaceCastModel 𝓘(ℝ, ℂ) z v'
      simp only [Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
      have hu : u = NormedSpace.fromTangentSpace z v' := rfl
      rw [hu]
      ring
    rw [hfs, spherePotentialBase_realIDelDelBar_eval₂ z v']
    exact h_pos_add z v' hv'

/-- Non-degenerate, genuinely non-constant smooth Monge–Ampère solution witness on
`OnePoint ℂ` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
`u(x) := spherePotential x - (4 * Real.pi)⁻¹` satisfies `u(0) = 0 ≠ -(4 * Real.pi)⁻¹ = u(∞)`,
`sSup (Set.range u) = 0`, and solves both full-mass and finite-energy Monge–Ampère equations for
the perturbed Fubini–Study Kähler volume measure. -/
example :
    let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
    let _ : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
    let hφ' := (OnePoint.isKahler_fubiniStudyForm.isKahler_perturbedForm_iff spherePotential).mpr
      spherePotential_mem_kahlerPotentials
    let u : OnePoint ℂ → EReal := fun x ↦ ((spherePotential x - (4 * Real.pi)⁻¹ : ℝ) : EReal)
    u ((0 : ℂ) : OnePoint ℂ) ≠ u (OnePoint.infty : OnePoint ℂ) ∧
      sSup (Set.range u) = 0 ∧
      IsFullMassMASolution OnePoint.isKahler_fubiniStudyForm u (kahlerMeasure hφ') ∧
      IsFiniteEnergyMASolution OnePoint.isKahler_fubiniStudyForm u (kahlerMeasure hφ') := by
  let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
  have : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
  have hsol := isFiniteEnergyMASolution_of_mem_kahlerPotentials
    (by simp : 0 < Module.finrank ℂ ℂ) OnePoint.isKahler_fubiniStudyForm
    spherePotential_mem_kahlerPotentials
  have hshift := hsol.add_const (-(4 * Real.pi)⁻¹ : ℝ)
  have hu_eq : (fun x ↦ ((spherePotential x - (4 * Real.pi)⁻¹ : ℝ) : EReal)) =
      (fun x ↦ (spherePotential x : EReal) + ((-(4 * Real.pi)⁻¹ : ℝ) : EReal)) := by
    funext x; rw [← EReal.coe_add, sub_eq_add_neg]
  have h0 : spherePotential ((0 : ℂ) : OnePoint ℂ) = (4 * Real.pi)⁻¹ := by
    change spherePotentialBaseFn 0 = (4 * Real.pi)⁻¹
    simp [spherePotentialBaseFn]
  have hinfty : spherePotential (OnePoint.infty : OnePoint ℂ) = 0 := rfl
  have hsup : sSup (Set.range fun x : OnePoint ℂ ↦
      ((spherePotential x - (4 * Real.pi)⁻¹ : ℝ) : EReal)) = 0 := by
    refine le_antisymm (sSup_le ?_) (le_sSup ⟨((0 : ℂ) : OnePoint ℂ), ?_⟩)
    · rintro _ ⟨x, rfl⟩
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      rcases eq_or_ne x (OnePoint.infty : OnePoint ℂ) with rfl | hx
      · rw [hinfty]; linarith [show (0 : ℝ) < (4 * Real.pi)⁻¹ by positivity]
      · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hx
        change spherePotentialBaseFn z - (4 * Real.pi)⁻¹ ≤ 0
        have hle : spherePotentialBaseFn z ≤ (4 * Real.pi)⁻¹ := by
          rw [spherePotentialBaseFn]
          exact mul_le_of_le_one_right (by positivity)
            (inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖z‖]))
        linarith
    · dsimp only; rw [h0, sub_self, EReal.coe_zero]
  refine ⟨?_, hsup, ?_, ?_⟩
  · dsimp only
    rw [h0, hinfty, sub_self, zero_sub, EReal.coe_zero]
    intro heq
    have hne : (0 : ℝ) ≠ -(4 * Real.pi)⁻¹ := (neg_lt_zero.mpr (by positivity)).ne'
    exact hne (EReal.coe_eq_coe_iff.mp heq)
  · rw [hu_eq]; exact hshift.1
  · rw [hu_eq]; exact hshift

/-- Non-degenerate application of Dinew's unnormalized constant-difference uniqueness
`eq_add_const_of_isFullMassMASolution` on `OnePoint ℂ` comparing `spherePotential` and its
shifted normalization `spherePotential - (4 * Real.pi)⁻¹`. -/
example :
    let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
    let _ : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
    ∃ c : ℝ, ∀ x : OnePoint ℂ,
      (spherePotential x : EReal) =
        ((spherePotential x - (4 * Real.pi)⁻¹ : ℝ) : EReal) + (c : EReal) := by
  let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
  have : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
  have h1 := isFullMassMASolution_of_mem_kahlerPotentials (by simp : 0 < Module.finrank ℂ ℂ)
    OnePoint.isKahler_fubiniStudyForm spherePotential_mem_kahlerPotentials
  have h2 := h1.add_const (-(4 * Real.pi)⁻¹ : ℝ)
  have hu_eq : (fun x ↦ ((spherePotential x - (4 * Real.pi)⁻¹ : ℝ) : EReal)) =
      (fun x ↦ (spherePotential x : EReal) + ((-(4 * Real.pi)⁻¹ : ℝ) : EReal)) := by
    funext x; rw [← EReal.coe_add, sub_eq_add_neg]
  rw [← hu_eq] at h2
  exact eq_add_const_of_isFullMassMASolution (by simp : 0 < Module.finrank ℂ ℂ)
    OnePoint.isKahler_fubiniStudyForm h1 h2

end NonConstantSphereWitness

end PaperLib.Geometry.Complex.Pluripotential

end
