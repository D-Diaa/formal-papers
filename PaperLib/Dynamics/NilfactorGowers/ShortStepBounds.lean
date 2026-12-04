module

public import PaperLib.Dynamics.NilfactorGowers.VariationalTransfer
public import PaperLib.Dynamics.NilfactorGowers.DyadicVariation
public import PaperLib.Dynamics.NilfactorGowers.LatticeTransference
public import PaperLib.Dynamics.NilfactorGowers.PrimePowerError
public import PaperLib.Dynamics.NilfactorGowers.MajorArcApprox
public import TauCeti.MeasureTheory.Integral.Marcinkiewicz.General

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Real Interpolation and Short-Variation Step Bounds on $\mathbb{Z}^d$

This module provides three reusable building blocks for the final variational assembly on
$\mathbb{Z}^d$:
1. **Exact geometric-mean Marcinkiewicz real interpolation** (`eLpNorm_interp_of_strong_type`,
   `eLpNorm_interp_count_finSupport`, `exists_eLpNorm_interp_two_aux`), extracting the convexity
   factor $M_0^{1-\theta} M_1^\theta$ from `TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le`.
2. **Elementary $\ell^p(\mathbb{Z}^d)$ bounds** for weighted lattice averages, `polyLatticeAvg`,
   `vonMangoldtLatticeAvg`, and finite $\ell^2$-square functions
   (`eLpNorm_sq_finset_le_of_uniform`).
3. **Rademacher–Menshov short-variation decomposition & low-scale geometric decay** for both
   `polyLatticeAvg` and `vonMangoldtLatticeAvg`, reducing `shortTwoVar` to levels $l$ whose
   low-scale portion $k < \mathrm{shortCutoff}(p, l)$ decays as $8 \cdot 2^{-(\theta_p/2) l}$.
-/

namespace MeasureTheory

namespace ShortStepBounds

open scoped BigOperators ENNReal NNReal
open MeasureTheory VariationalTransfer LatticeTransference PrimeReduction MajorArcApprox

@[expose] public section

/-! ### 1. Exact Geometric-Mean Real Interpolation -/

/-- Interpolation exponent $\theta = \frac{p_1(p - p_0)}{p(p_1 - p_0)} \in (0, 1)$ for
$0 < p_0 < p < p_1$. -/
noncomputable def interpTheta (p₀ p p₁ : ℝ) : ℝ :=
  p₁ * (p - p₀) / (p * (p₁ - p₀))

/-- Marcinkiewicz interpolation constant depending only on $0 < p_0 < p < p_1$. -/
noncomputable def interpConst (p₀ p p₁ : ℝ) : ℝ :=
  (p / (p - p₀) * (2 : ℝ) ^ p₀ + p / (p₁ - p) * (2 : ℝ) ^ p₁) ^ (1 / p)

theorem interpTheta_pos {p₀ p p₁ : ℝ} (hp₀ : 0 < p₀) (hlt₀ : p₀ < p) (hlt₁ : p < p₁) :
    0 < interpTheta p₀ p p₁ := by
  unfold interpTheta
  have hp : 0 < p := hp₀.trans hlt₀
  have hp₁ : 0 < p₁ := hp.trans hlt₁
  have h1 : 0 < p - p₀ := sub_pos.mpr hlt₀
  have h2 : 0 < p₁ - p₀ := sub_pos.mpr (hlt₀.trans hlt₁)
  positivity

theorem one_sub_interpTheta {p₀ p p₁ : ℝ} (hp₀ : 0 < p₀) (hlt₀ : p₀ < p) (hlt₁ : p < p₁) :
    1 - interpTheta p₀ p p₁ = p₀ * (p₁ - p) / (p * (p₁ - p₀)) := by
  unfold interpTheta
  have hp : p ≠ 0 := (hp₀.trans hlt₀).ne'
  have hd : p₁ - p₀ ≠ 0 := (sub_pos.mpr (hlt₀.trans hlt₁)).ne'
  field_simp [hp, hd]
  ring

theorem interpTheta_lt_one {p₀ p p₁ : ℝ} (hp₀ : 0 < p₀) (hlt₀ : p₀ < p) (hlt₁ : p < p₁) :
    interpTheta p₀ p p₁ < 1 := by
  rw [← sub_pos, one_sub_interpTheta hp₀ hlt₀ hlt₁]
  have hp : 0 < p := hp₀.trans hlt₀
  have h1 : 0 < p₁ - p := sub_pos.mpr hlt₁
  have h2 : 0 < p₁ - p₀ := sub_pos.mpr (hlt₀.trans hlt₁)
  positivity

theorem interpConst_pos {p₀ p p₁ : ℝ} (hp₀ : 0 < p₀) (hlt₀ : p₀ < p) (hlt₁ : p < p₁) :
    0 < interpConst p₀ p p₁ := by
  unfold interpConst
  have hp : 0 < p := hp₀.trans hlt₀
  have h1 : 0 < p - p₀ := sub_pos.mpr hlt₀
  have h2 : 0 < p₁ - p := sub_pos.mpr hlt₁
  positivity

private lemma weak_type_of_strong_type {α β G : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G]
    {T : (α → G) → (β → ℝ≥0∞)} {q : ℝ} (hq : 0 < q) {M : ℝ} (hM : 0 ≤ M)
    (hmeas : ∀ g, AEMeasurable g μ → AEMeasurable (T g) ν)
    (hstrong : ∀ g, AEMeasurable g μ →
      eLpNorm (T g) (ENNReal.ofReal q) ν ≤ ENNReal.ofReal M * eLpNorm g (ENNReal.ofReal q) μ) :
    ∀ g, AEMeasurable g μ → ∀ r : ℝ≥0∞,
      r ^ q * ν {y | r < T g y} ≤ ENNReal.ofReal (M ^ q) * ∫⁻ x, ‖g x‖ₑ ^ q ∂μ := by
  intro g hg r
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hqt : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hqr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  have hmark : r ^ q * ν {y | r < T g y} ≤ ∫⁻ y, (T g y) ^ q ∂ν := by
    calc r ^ q * ν {y | r < T g y}
        ≤ r ^ q * ν {y | r ^ q ≤ (T g y) ^ q} := by
          gcongr
          intro hy
          exact ENNReal.rpow_le_rpow hy.le hq.le
      _ ≤ ∫⁻ y, (T g y) ^ q ∂ν :=
          mul_meas_ge_le_lintegral₀ ((hmeas g hg).pow_const q) (r ^ q)
  refine hmark.trans ?_
  have hs := hstrong g hg
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt (hmeas g hg).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt hg.aestronglyMeasurable, hqr] at hs
  simp_rw [eNorm_eq_self] at hs
  have hpow := ENNReal.rpow_le_rpow hs hq.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hM hq.le] at hpow
  exact hpow

/-- **Exact geometric-mean Marcinkiewicz real interpolation** between finite strong-type
exponents $0 < p_0 < p < p_1$. -/
theorem eLpNorm_interp_of_strong_type {α β G : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G]
    {T : (α → G) → (β → ℝ≥0∞)} {p₀ p p₁ M₀ M₁ : ℝ}
    (hp₀ : 0 < p₀) (hlt₀ : p₀ < p) (hlt₁ : p < p₁) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (hmeas : ∀ g, AEMeasurable g μ → AEMeasurable (T g) ν)
    (hadd : ∀ g h : α → G, AEMeasurable g μ → AEMeasurable h μ → T (g + h) ≤ᵐ[ν] T g + T h)
    (hstrong₀ : ∀ g, AEMeasurable g μ →
      eLpNorm (T g) (ENNReal.ofReal p₀) ν ≤ ENNReal.ofReal M₀ * eLpNorm g (ENNReal.ofReal p₀) μ)
    (hstrong₁ : ∀ g, AEMeasurable g μ →
      eLpNorm (T g) (ENNReal.ofReal p₁) ν ≤ ENNReal.ofReal M₁ * eLpNorm g (ENNReal.ofReal p₁) μ)
    {v : α → G} (hv : AEMeasurable v μ) :
    eLpNorm (T v) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal (interpConst p₀ p p₁ *
        M₀ ^ (1 - interpTheta p₀ p p₁) * M₁ ^ interpTheta p₀ p p₁) *
        eLpNorm v (ENNReal.ofReal p) μ := by
  have hp : 0 < p := hp₀.trans hlt₀
  have hp₁ : 0 < p₁ := hp.trans hlt₁
  have hdiff : 0 < p₁ - p₀ := sub_pos.mpr (hlt₀.trans hlt₁)
  set c : ℝ := (M₀ ^ p₀ / M₁ ^ p₁) ^ (1 / (p₁ - p₀))
  have hc : 0 < c := by positivity
  have hlint := TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le hv (hmeas v hv)
    hp₀ hlt₀ hlt₁ hc (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 ≤ 1) hadd
    (weak_type_of_strong_type hp₀ hM₀.le hmeas hstrong₀)
    (weak_type_of_strong_type hp₁ hM₁.le hmeas hstrong₁)
  set θ : ℝ := interpTheta p₀ p p₁
  have h1θ : 1 - θ = p₀ * (p₁ - p) / (p * (p₁ - p₀)) := one_sub_interpTheta hp₀ hlt₀ hlt₁
  have hθ_eq : θ = p₁ * (p - p₀) / (p * (p₁ - p₀)) := rfl
  have hc₀ : c ^ (p₀ - p) * M₀ ^ p₀ = (M₀ ^ (1 - θ) * M₁ ^ θ) ^ p := by
    dsimp only [c]
    rw [← Real.rpow_mul (by positivity), Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hM₀.le, ← Real.rpow_mul hM₁.le, div_mul_eq_mul_div,
      ← Real.rpow_add hM₀, div_eq_mul_inv, ← Real.rpow_neg hM₁.le,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM₀.le,
      ← Real.rpow_mul hM₁.le]
    congr 1
    · congr 1; rw [h1θ]; field_simp [hp.ne', hdiff.ne']; ring
    · congr 1; rw [hθ_eq]; field_simp [hp.ne', hdiff.ne']; ring
  have hc₁ : c ^ (p₁ - p) * M₁ ^ p₁ = (M₀ ^ (1 - θ) * M₁ ^ θ) ^ p := by
    dsimp only [c]
    rw [← Real.rpow_mul (by positivity), Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hM₀.le, ← Real.rpow_mul hM₁.le, div_mul_eq_mul_div,
      div_eq_mul_inv, ← Real.rpow_neg hM₁.le, mul_assoc, ← Real.rpow_add hM₁,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM₀.le,
      ← Real.rpow_mul hM₁.le]
    congr 1
    · congr 1; rw [h1θ]; field_simp [hp.ne', hdiff.ne']
    · congr 1; rw [hθ_eq]; field_simp [hp.ne', hdiff.ne']; ring
  have hhalf : ∀ q : ℝ, ((1 / 2 : ℝ) ^ (-q)) = (2 : ℝ) ^ q := fun q ↦ by
    rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg]
  have hcoeff :
      ENNReal.ofReal (p * c ^ (p₀ - p) / (p - p₀)) *
          (ENNReal.ofReal (M₀ ^ p₀) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-p₀))) +
        ENNReal.ofReal (p * c ^ (p₁ - p) / (p₁ - p)) *
          (ENNReal.ofReal (M₁ ^ p₁) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-p₁))) =
      ENNReal.ofReal ((interpConst p₀ p p₁ * M₀ ^ (1 - θ) * M₁ ^ θ) ^ p) := by
    have h1 : 0 < p - p₀ := sub_pos.mpr hlt₀
    have h2 : 0 < p₁ - p := sub_pos.mpr hlt₁
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [hhalf p₀, hhalf p₁]
    have hA : p * c ^ (p₀ - p) / (p - p₀) * (M₀ ^ p₀ * (2 : ℝ) ^ p₀) =
        (p / (p - p₀) * (2 : ℝ) ^ p₀) * (c ^ (p₀ - p) * M₀ ^ p₀) := by ring
    have hB : p * c ^ (p₁ - p) / (p₁ - p) * (M₁ ^ p₁ * (2 : ℝ) ^ p₁) =
        (p / (p₁ - p) * (2 : ℝ) ^ p₁) * (c ^ (p₁ - p) * M₁ ^ p₁) := by ring
    rw [hA, hB, hc₀, hc₁, ← add_mul]
    rw [mul_assoc, Real.mul_rpow (interpConst_pos hp₀ hlt₀ hlt₁).le (by positivity)]
    congr 1
    unfold interpConst
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [hcoeff] at hlint
  have hp0' : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hpt' : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0' hpt' (hmeas v hv).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0' hpt' hv.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  simp_rw [eNorm_eq_self]
  have h1p : (0 : ℝ) ≤ 1 / p := by positivity
  calc (∫⁻ y, (T v y) ^ p ∂ν) ^ (1 / p)
      ≤ (ENNReal.ofReal ((interpConst p₀ p p₁ * M₀ ^ (1 - θ) * M₁ ^ θ) ^ p) *
          ∫⁻ x, ‖v x‖ₑ ^ p ∂μ) ^ (1 / p) := ENNReal.rpow_le_rpow hlint h1p
    _ = ENNReal.ofReal (interpConst p₀ p p₁ * M₀ ^ (1 - θ) * M₁ ^ θ) *
          (∫⁻ x, ‖v x‖ₑ ^ p ∂μ) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1p,
          ENNReal.ofReal_rpow_of_nonneg (by
            have := interpConst_pos hp₀ hlt₀ hlt₁; positivity) h1p,
          ← Real.rpow_mul (by have := interpConst_pos hp₀ hlt₀ hlt₁; positivity),
          mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Marcinkiewicz interpolation on `Measure.count` for operators defined/bounded only on
finitely supported functions, via restriction to `v.support`. -/
theorem eLpNorm_interp_count_finSupport {α β G : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {T : (α → G) → (β → ℝ≥0∞)} {p₀ p p₁ M₀ M₁ : ℝ}
    (hp₀ : 0 < p₀) (hlt₀ : p₀ < p) (hlt₁ : p < p₁) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (hadd : ∀ g h : α → G, g.support.Finite → h.support.Finite → ∀ y, T (g + h) y ≤ T g y + T h y)
    (hstrong₀ : ∀ g : α → G, g.support.Finite →
      eLpNorm (T g) (ENNReal.ofReal p₀) Measure.count ≤
        ENNReal.ofReal M₀ * eLpNorm g (ENNReal.ofReal p₀) Measure.count)
    (hstrong₁ : ∀ g : α → G, g.support.Finite →
      eLpNorm (T g) (ENNReal.ofReal p₁) Measure.count ≤
        ENNReal.ofReal M₁ * eLpNorm g (ENNReal.ofReal p₁) Measure.count)
    {v : α → G} (hv : v.support.Finite) :
    eLpNorm (T v) (ENNReal.ofReal p) Measure.count ≤
      ENNReal.ofReal (interpConst p₀ p p₁ *
        M₀ ^ (1 - interpTheta p₀ p p₁) * M₁ ^ interpTheta p₀ p p₁) *
        eLpNorm v (ENNReal.ofReal p) Measure.count := by
  classical
  let S : Set α := v.support
  let T_S : (α → G) → (β → ℝ≥0∞) := fun g ↦ T (S.indicator g)
  have hfin : ∀ g : α → G, (S.indicator g).support.Finite := fun g ↦
    hv.subset Set.support_indicator_subset
  have hind_norm : ∀ (q : ℝ≥0∞) (g : α → G),
      eLpNorm (S.indicator g) q Measure.count ≤ eLpNorm g q Measure.count := fun q g ↦
    eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun x ↦ by
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, eNorm_zero]; exact zero_le
  have hv_eq : T_S v = T v := by
    dsimp only [T_S]; congr 1
    ext x
    by_cases hx : x ∈ S
    · exact Set.indicator_of_mem hx v
    · have hvx : v x = 0 := not_not.mp (by simpa [S, Function.mem_support] using hx)
      rw [Set.indicator_of_notMem hx, hvx]
  rw [← hv_eq]
  refine eLpNorm_interp_of_strong_type hp₀ hlt₀ hlt₁ hM₀ hM₁
    (fun g _ ↦ (measurable_of_countable _).aemeasurable)
    (fun g h _ _ ↦ Filter.Eventually.of_forall fun y ↦ by
      have hind_add : S.indicator (g + h) = S.indicator g + S.indicator h := Set.indicator_add S g h
      change T (S.indicator (g + h)) y ≤ T (S.indicator g) y + T (S.indicator h) y
      rw [hind_add]
      exact hadd _ _ (hfin g) (hfin h) y)
    (fun g _ ↦ (hstrong₀ _ (hfin g)).trans (mul_le_mul_right (hind_norm _ g) _))
    (fun g _ ↦ (hstrong₁ _ (hfin g)).trans (mul_le_mul_right (hind_norm _ g) _))
    (measurable_of_countable v).aemeasurable

/-- Convenient one-call interpolation wrapper between `ℓ²` (decaying bound `M₂`) and an
auxiliary exponent `q ∈ (1, ∞)` (polynomial growth `M_q`) for any `1 < p < ∞`. -/
theorem exists_eLpNorm_interp_two_aux {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ (q : ℝ≥0∞) (C θ : ℝ),
      1 < q ∧ q ≠ ⊤ ∧ 0 < C ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∀ {α β G : Type*}
        [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
        [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
        [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
        {T : (α → G) → (β → ℝ≥0∞)} {M₂ Mq : ℝ},
        0 < M₂ → 0 < Mq →
        (∀ g h : α → G, g.support.Finite → h.support.Finite → ∀ y, T (g + h) y ≤ T g y + T h y) →
        (∀ g : α → G, g.support.Finite →
          eLpNorm (T g) 2 Measure.count ≤ ENNReal.ofReal M₂ * eLpNorm g 2 Measure.count) →
        (∀ g : α → G, g.support.Finite →
          eLpNorm (T g) q Measure.count ≤ ENNReal.ofReal Mq * eLpNorm g q Measure.count) →
        ∀ {v : α → G}, v.support.Finite →
          eLpNorm (T v) p Measure.count ≤
            ENNReal.ofReal (C * M₂ ^ θ * Mq ^ (1 - θ)) * eLpNorm v p Measure.count := by
  have hp1 : 1 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal (by simp) hpt).mpr hp
    simpa using this
  have hp_eq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hpt
  rcases lt_trichotomy p.toReal 2 with hlt | heq | hgt
  · set q₀ : ℝ := (1 + p.toReal) / 2
    have hq₀1 : 1 < q₀ := by dsimp only [q₀]; linarith
    have hq₀0 : 0 < q₀ := zero_lt_one.trans hq₀1
    have hq₀p : q₀ < p.toReal := by dsimp only [q₀]; linarith
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    refine ⟨ENNReal.ofReal q₀, interpConst q₀ p.toReal 2, interpTheta q₀ p.toReal 2,
      by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hq₀0).mpr hq₀1,
      ENNReal.ofReal_ne_top,
      interpConst_pos hq₀0 hq₀p hlt,
      interpTheta_pos hq₀0 hq₀p hlt,
      (interpTheta_lt_one hq₀0 hq₀p hlt).le, ?_⟩
    intro α β G _ _ _ _ _ _ _ _ _ _ T M₂ Mq hM₂ hMq hadd h2b hqb v hv
    rw [h2] at h2b
    have h := eLpNorm_interp_count_finSupport hq₀0 hq₀p hlt hMq hM₂ hadd hqb h2b hv
    rw [hp_eq] at h
    refine h.trans_eq ?_
    congr 2; ring
  · refine ⟨2, 1, 1, by norm_num, by norm_num, zero_lt_one, zero_lt_one, le_rfl, ?_⟩
    intro α β G _ _ _ _ _ _ _ _ _ _ T M₂ Mq _ _ _ h2b _ v hv
    have hp2 : p = 2 := by rw [← hp_eq, heq]; norm_num
    rw [hp2]
    simpa [Real.rpow_one, Real.rpow_zero] using h2b v hv
  · set q₁ : ℝ := 2 * p.toReal
    have h20 : (0 : ℝ) < 2 := by norm_num
    have hpq₁ : p.toReal < q₁ := by dsimp only [q₁]; linarith
    have hq₁1 : 1 < q₁ := by dsimp only [q₁]; linarith
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    refine ⟨ENNReal.ofReal q₁, interpConst 2 p.toReal q₁, 1 - interpTheta 2 p.toReal q₁,
      by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq₁1,
      ENNReal.ofReal_ne_top,
      interpConst_pos h20 hgt hpq₁,
      sub_pos.mpr (interpTheta_lt_one h20 hgt hpq₁),
      by linarith [interpTheta_pos h20 hgt hpq₁], ?_⟩
    intro α β G _ _ _ _ _ _ _ _ _ _ T M₂ Mq hM₂ hMq hadd h2b hqb v hv
    rw [h2] at h2b
    have h := eLpNorm_interp_count_finSupport h20 hgt hpq₁ hM₂ hMq hadd h2b hqb hv
    rw [hp_eq] at h
    simpa [sub_sub_cancel] using h

/-! ### 2. Elementary `ℓ^p` Bounds for Lattice Averages & Finite Square Functions -/

private lemma ennreal_rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑ i ∈ s, f i) ^ r ≤ ∑ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hr0]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hr0.le hr1).trans (add_le_add le_rfl ih)

/-- Finite triangle inequality for `eLpNorm` on `Measure.count` for `ℂ`-valued functions. -/
theorem eLpNorm_finset_sum_le_count {α ι : Type*} [MeasurableSpace α]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (s : Finset ι) (f : ι → α → ℂ) :
    eLpNorm (fun x ↦ ∑ i ∈ s, f i x) p Measure.count ≤
      ∑ i ∈ s, eLpNorm (f i) p Measure.count := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha]
    exact (eLpNorm_add_le hp).trans (add_le_add le_rfl ih)

/-- Finite triangle inequality for `eLpNorm` on `Measure.count` for `ℝ≥0∞`-valued functions. -/
theorem eLpNorm_finset_sum_ennreal_le_count {α ι : Type*} [MeasurableSpace α]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    eLpNorm (fun x ↦ ∑ i ∈ s, f i x) p Measure.count ≤
      ∑ i ∈ s, eLpNorm (f i) p Measure.count := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha]
    exact (eLpNorm_add_le hp).trans (add_le_add le_rfl ih)

/-- Countable triangle inequality for `eLpNorm` on `Measure.count` for `ℝ≥0∞`-valued functions. -/
theorem eLpNorm_tsum_le_count {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) (f : ℕ → α → ℝ≥0∞) :
    eLpNorm (fun x ↦ ∑' n : ℕ, f n x) p Measure.count ≤
      ∑' n : ℕ, eLpNorm (f n) p Measure.count := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  set pr : ℝ := p.toReal
  have hpr : 0 < pr := ENNReal.toReal_pos hp0 hpt
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
    (measurable_of_countable _).aestronglyMeasurable]
  have hrpow_sup : ∀ x : α, ‖∑' n : ℕ, f n x‖ₑ ^ pr =
      ⨆ K : ℕ, (∑ n ∈ Finset.range K, f n x) ^ pr := fun x ↦ by
    rw [eNorm_eq_self, ENNReal.tsum_eq_iSup_nat]
    apply le_antisymm
    · set R := ⨆ K : ℕ, (∑ n ∈ Finset.range K, f n x) ^ pr
      have h1 : (⨆ K : ℕ, ∑ n ∈ Finset.range K, f n x) ≤ R ^ (1 / pr) := by
        refine iSup_le fun K ↦ ?_
        calc ∑ n ∈ Finset.range K, f n x
            = ((∑ n ∈ Finset.range K, f n x) ^ pr) ^ (1 / pr) := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one]
          _ ≤ R ^ (1 / pr) := ENNReal.rpow_le_rpow
              (le_iSup (fun K' ↦ (∑ n ∈ Finset.range K', f n x) ^ pr) K) (by positivity)
      calc _ ≤ (R ^ (1 / pr)) ^ pr := ENNReal.rpow_le_rpow h1 hpr.le
        _ = R := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one]
    · exact iSup_le fun K ↦ ENNReal.rpow_le_rpow
        (le_iSup (fun K' ↦ ∑ n ∈ Finset.range K', f n x) K) hpr.le
  rw [lintegral_congr hrpow_sup,
    lintegral_iSup (f := fun K x ↦ (∑ n ∈ Finset.range K, f n x) ^ pr)
      (fun K ↦ measurable_of_countable _)
      (fun K₁ K₂ h x ↦ ENNReal.rpow_le_rpow
        (Finset.sum_le_sum_of_subset (Finset.range_mono h)) hpr.le)]
  suffices h : ⨆ K : ℕ, ∫⁻ x, (∑ n ∈ Finset.range K, f n x) ^ pr ∂Measure.count ≤
      (∑' n : ℕ, eLpNorm (f n) p Measure.count) ^ pr by
    calc _ ≤ ((∑' n : ℕ, eLpNorm (f n) p Measure.count) ^ pr) ^ (1 / pr) :=
          ENNReal.rpow_le_rpow h (by positivity)
      _ = _ := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one]
  refine iSup_le fun K ↦ ?_
  have hK := (eLpNorm_finset_sum_ennreal_le_count hp (Finset.range K) f).trans
    (sum_le_tsum (Finset.range K))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
    (measurable_of_countable _).aestronglyMeasurable] at hK
  simp only [eNorm_eq_self] at hK
  have hpow := ENNReal.rpow_le_rpow hK hpr.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one] at hpow
  exact hpow

/-- Triangle inequality bound for any weighted polynomial lattice average on `ℓ^p(ℤ^d)`. -/
theorem eLpNorm_weightedLatticeAvg_le {d : ℕ} (w : ℕ → ℕ → ℂ) (N : ℕ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) (g : (Fin d → ℤ) → ℂ) :
    eLpNorm (weightedLatticeAvg d w N g) p Measure.count ≤
      ENNReal.ofReal (∑ n ∈ Finset.Icc 1 N, ‖w N n‖) * eLpNorm g p Measure.count := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  calc eLpNorm (weightedLatticeAvg d w N g) p Measure.count
      ≤ ∑ n ∈ Finset.Icc 1 N, eLpNorm (fun m ↦ w N n * g (m + polyVec d n)) p Measure.count :=
        eLpNorm_finset_sum_le_count hp (Finset.Icc 1 N) fun n m ↦ w N n * g (m + polyVec d n)
    _ = ∑ n ∈ Finset.Icc 1 N, ENNReal.ofReal ‖w N n‖ * eLpNorm g p Measure.count := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hsmul : (fun m ↦ w N n * g (m + polyVec d n)) =
            w N n • fun m ↦ g (m + polyVec d n) := rfl
        rw [hsmul, eLpNorm_const_smul, eLpNorm_shift_count (polyVec d n) hp0 hpt,
          ← ofReal_norm (w N n)]
    _ = ENNReal.ofReal (∑ n ∈ Finset.Icc 1 N, ‖w N n‖) * eLpNorm g p Measure.count := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]

/-- `polyLatticeAvg d N` is a contraction on `ℓ^p(ℤ^d)` for all `1 ≤ p < ∞` and `1 ≤ N`. -/
theorem eLpNorm_polyLatticeAvg_le {d N : ℕ} (hN : 1 ≤ N) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) (g : (Fin d → ℤ) → ℂ) :
    eLpNorm (polyLatticeAvg d N g) p Measure.count ≤ eLpNorm g p Measure.count := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have heq : polyLatticeAvg d N g = weightedLatticeAvg d (fun N _ ↦ (N : ℂ)⁻¹) N g := by
    ext m; simp [polyLatticeAvg_apply, weightedLatticeAvg_apply, Finset.mul_sum]
  rw [heq]
  have hsum : ∑ n ∈ Finset.Icc 1 N, ‖((N : ℂ)⁻¹)‖ = 1 := by
    simp [Finset.sum_const, Nat.card_Icc, hNpos.ne']
  have h1 := eLpNorm_weightedLatticeAvg_le (fun N _ ↦ (N : ℂ)⁻¹) N hp hpt g
  rw [hsum, ENNReal.ofReal_one, one_mul] at h1
  exact h1

/-- Uniform `ℓ^p(ℤ^d)` operator-norm bound for `vonMangoldtLatticeAvg d N` across all `d, N, p`. -/
theorem exists_eLpNorm_vonMangoldtLatticeAvg_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (d N : ℕ) {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ →
      ∀ (g : (Fin d → ℤ) → ℂ),
        eLpNorm (vonMangoldtLatticeAvg d N g) p Measure.count ≤
          ENNReal.ofReal C * eLpNorm g p Measure.count := by
  obtain ⟨C₀, hC₀_pos, hPNT⟩ := exists_vonMangoldt_sum_pnt_error
  refine ⟨1 + C₀ / Real.log 2 ^ 2, by positivity, fun d N p hp hpt g ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases Nat.lt_or_ge N 2 with hNlt | hN2
  · have hzero : vonMangoldtLatticeAvg d N g = 0 := by
      ext m; simp only [vonMangoldtLatticeAvg_apply, Pi.zero_apply]
      have hsub : ∀ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n = 0 := fun n hn ↦ by
        simp only [Finset.mem_Icc] at hn
        have : n = 1 := by omega
        subst this; simp
      rw [Finset.sum_eq_zero fun n hn ↦ by simp [hsub n hn], mul_zero]
    rw [hzero, eLpNorm_zero]; exact zero_le
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hlogN : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
    have heq : vonMangoldtLatticeAvg d N g =
        weightedLatticeAvg d
          (fun N n ↦ (N : ℂ)⁻¹ * (ArithmeticFunction.vonMangoldt n : ℂ)) N g := by
      ext m; simp [vonMangoldtLatticeAvg_apply, weightedLatticeAvg_apply, Finset.mul_sum, mul_assoc]
    rw [heq]
    refine (eLpNorm_weightedLatticeAvg_le _ N hp hpt g).trans ?_
    gcongr
    have hsum_eq : ∑ n ∈ Finset.Icc 1 N,
        ‖((N : ℂ)⁻¹) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ =
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rw [hsum_eq]
    have herr := (abs_le.mp (hPNT N hN2)).2
    have hbd : ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n ≤
        (N : ℝ) * (1 + C₀ / Real.log 2 ^ 2) := by
      have hdiv : C₀ * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ C₀ * (N : ℝ) / Real.log 2 ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlog2)
          (sq_le_sq' (by linarith) hlogN)
      linarith [show C₀ * (N : ℝ) / Real.log 2 ^ 2 = (N : ℝ) * (C₀ / Real.log 2 ^ 2) by ring]
    calc (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (1 + C₀ / Real.log 2 ^ 2)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = 1 + C₀ / Real.log 2 ^ 2 := inv_mul_cancel_left₀ hNpos.ne' _

/-- Finite `ℓ²`-square-function bound in `ℓ^p` for any `1 < p < ∞`: if each term has
`eLpNorm (F i) p Measure.count ≤ M`, then the `ℓ²` square function over `s` is bounded by
`(|s| ^ max (1/2) (1/p)) * M`. -/
theorem eLpNorm_sq_finset_le_of_uniform {α ι : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤)
    (s : Finset ι) (F : ι → α → ℂ) {M : ℝ≥0∞}
    (hF : ∀ i ∈ s, eLpNorm (F i) p Measure.count ≤ M) :
    eLpNorm (fun m ↦ (∑ i ∈ s, ENNReal.ofReal ‖F i m‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) p Measure.count ≤
      ENNReal.ofReal ((s.card : ℝ) ^ max (1 / 2 : ℝ) (1 / p.toReal)) * M := by
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp).ne'
  set pr : ℝ := p.toReal
  have hpr1 : 1 < pr := by
    have := (ENNReal.toReal_lt_toReal (by simp) hpt).mpr hp
    simpa [pr] using this
  have hpr : 0 < pr := zero_lt_one.trans hpr1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
    (measurable_of_countable _).aestronglyMeasurable]
  simp_rw [eNorm_eq_self]
  rcases le_total pr 2 with hle2 | hge2
  · have hmax : max (1 / 2 : ℝ) (1 / pr) = 1 / pr :=
      max_eq_right (one_div_le_one_div_of_le hpr hle2)
    rw [hmax]
    have hptw : ∀ m : α,
        ((∑ i ∈ s, ENNReal.ofReal ‖F i m‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ pr ≤
          ∑ i ∈ s, ENNReal.ofReal ‖F i m‖ ^ pr := fun m ↦ by
      rw [← ENNReal.rpow_mul]
      have hexp : 0 < pr / 2 := by positivity
      have hexp1 : pr / 2 ≤ 1 := by linarith
      have hq : (1 / 2 : ℝ) * pr = pr / 2 := by ring
      rw [hq]
      calc (∑ i ∈ s, ENNReal.ofReal ‖F i m‖ ^ (2 : ℝ)) ^ (pr / 2)
          ≤ ∑ i ∈ s, (ENNReal.ofReal ‖F i m‖ ^ (2 : ℝ)) ^ (pr / 2) :=
            ennreal_rpow_sum_le_sum_rpow s _ hexp hexp1
        _ = ∑ i ∈ s, ENNReal.ofReal ‖F i m‖ ^ pr := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← ENNReal.rpow_mul]; ring_nf
    have hlint : ∫⁻ m, ((∑ i ∈ s, ENNReal.ofReal ‖F i m‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ pr
        ∂Measure.count ≤ ENNReal.ofReal (s.card : ℝ) * M ^ pr := by
      calc _ ≤ ∫⁻ m, ∑ i ∈ s, ENNReal.ofReal ‖F i m‖ ^ pr ∂Measure.count :=
            lintegral_mono hptw
        _ = ∑ i ∈ s, ∫⁻ m, ENNReal.ofReal ‖F i m‖ ^ pr ∂Measure.count :=
            lintegral_finsetSum s fun i _ ↦ measurable_of_countable _
        _ ≤ ∑ _i ∈ s, M ^ pr := Finset.sum_le_sum fun i hi ↦ by
            have hi' := hF i hi
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
              (measurable_of_countable _).aestronglyMeasurable] at hi'
            have hpow := ENNReal.rpow_le_rpow hi' hpr.le
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one] at hpow
            simpa only [ofReal_norm] using hpow
        _ = ENNReal.ofReal (s.card : ℝ) * M ^ pr := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_natCast]
    calc (∫⁻ m, ((∑ i ∈ s, ENNReal.ofReal ‖F i m‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ pr
            ∂Measure.count) ^ (1 / pr)
        ≤ (ENNReal.ofReal (s.card : ℝ) * M ^ pr) ^ (1 / pr) :=
          ENNReal.rpow_le_rpow hlint (by positivity)
      _ = ENNReal.ofReal ((s.card : ℝ) ^ (1 / pr)) * M := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity),
            ← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one]
  · have hmax : max (1 / 2 : ℝ) (1 / pr) = 1 / 2 :=
      max_eq_left (one_div_le_one_div_of_le (by norm_num) hge2)
    rw [hmax]
    set q : ℝ≥0∞ := ENNReal.ofReal (pr / 2)
    have hq1 : 1 ≤ q := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq1).ne'
    have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
    have hqr : q.toReal = pr / 2 := ENNReal.toReal_ofReal (by positivity)
    have hsq_sum :
        eLpNorm (fun m ↦ ∑ i ∈ s, ENNReal.ofReal ‖F i m‖ ^ (2 : ℝ)) q Measure.count ≤
          ∑ i ∈ s, eLpNorm (fun m ↦ ENNReal.ofReal ‖F i m‖ ^ (2 : ℝ)) q Measure.count :=
      eLpNorm_finset_sum_ennreal_le_count hq1 s _
    have hterm : ∀ i ∈ s,
        eLpNorm (fun m ↦ ENNReal.ofReal ‖F i m‖ ^ (2 : ℝ)) q Measure.count ≤ M ^ (2 : ℝ) := by
      intro i hi
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt
        (measurable_of_countable _).aestronglyMeasurable, hqr]
      simp_rw [eNorm_eq_self, ← ENNReal.rpow_mul, show (2 : ℝ) * (pr / 2) = pr by ring]
      have hi' := hF i hi
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
        (measurable_of_countable _).aestronglyMeasurable] at hi'
      have hpow := ENNReal.rpow_le_rpow hi' (by norm_num : (0 : ℝ) ≤ 2)
      rw [← ENNReal.rpow_mul, show (1 / pr) * 2 = 1 / (pr / 2) by field_simp [hpr.ne']] at hpow
      simpa only [ofReal_norm] using hpow
    have hcomb :
        eLpNorm (fun m ↦ ∑ i ∈ s, ENNReal.ofReal ‖F i m‖ ^ (2 : ℝ)) q Measure.count ≤
          ENNReal.ofReal (s.card : ℝ) * M ^ (2 : ℝ) :=
      hsq_sum.trans ((Finset.sum_le_sum hterm).trans_eq (by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_natCast]))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt
      (measurable_of_countable _).aestronglyMeasurable, hqr] at hcomb
    simp_rw [eNorm_eq_self] at hcomb
    have hcomb_sqrt := ENNReal.rpow_le_rpow hcomb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_mul, show (1 / (pr / 2)) * (1 / 2) = 1 / pr by field_simp [hpr.ne'],
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hcomb_sqrt
    refine (le_of_eq ?_).trans hcomb_sqrt
    congr 1; refine lintegral_congr fun m ↦ ?_
    rw [← ENNReal.rpow_mul]
    congr 1
    dsimp only [pr]
    ring

/-! ### 3. Rademacher–Menshov Short-Variation Reduction & Low-Scale Bounds -/

/-- Short-step geometric decay exponent $\theta_p = \min(1/2, 1 - 1/p) > 0$ for $1 < p < \infty$. -/
noncomputable def shortStepExp (p : ℝ≥0∞) : ℝ :=
  min (1 / 2 : ℝ) (1 - 1 / p.toReal)

theorem shortStepExp_pos {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) : 0 < shortStepExp p := by
  have hpr1 : 1 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal (by simp) hpt).mpr hp
    simpa using this
  have hlt : 1 / p.toReal < 1 := by
    rw [div_lt_one (zero_lt_one.trans hpr1)]; exact hpr1
  exact lt_min (by norm_num) (sub_pos.mpr hlt)

theorem one_sub_max_eq_shortStepExp (p : ℝ≥0∞) :
    1 - max (1 / 2 : ℝ) (1 / p.toReal) = shortStepExp p := by
  unfold shortStepExp
  rcases le_total (1 / 2 : ℝ) (1 / p.toReal) with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
  · rw [max_eq_left h, min_eq_left (by linarith)]; norm_num

/-- Cutoff scale $K(p, l) = \max(2, \lfloor 2^{\theta_p l / 4} \rfloor)$ separating elementary
low scales from analytic high scales in level $l$ of `shortTwoVar`. -/
noncomputable def shortCutoff (p : ℝ≥0∞) (l : ℕ) : ℕ :=
  max 2 (Nat.floor ((2 : ℝ) ^ (shortStepExp p * l / 4)))

theorem two_le_shortCutoff (p : ℝ≥0∞) (l : ℕ) : 2 ≤ shortCutoff p l :=
  le_max_left _ _

theorem shortCutoff_le_two_mul_rpow {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) (l : ℕ) :
    (shortCutoff p l : ℝ) ≤ 2 * (2 : ℝ) ^ (shortStepExp p * l / 4) := by
  have hθ : 0 ≤ shortStepExp p * l / 4 := by
    have := (shortStepExp_pos hp hpt).le; positivity
  have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (shortStepExp p * l / 4) :=
    Real.one_le_rpow (by norm_num) hθ
  unfold shortCutoff
  rw [Nat.cast_max, Nat.cast_ofNat]
  refine max_le (by linarith) ?_
  exact (Nat.floor_le (by positivity)).trans (by linarith)

theorem rpow_le_two_mul_of_shortCutoff_le {p : ℝ≥0∞} {l k : ℕ} (hk : shortCutoff p l ≤ k) :
    (2 : ℝ) ^ (shortStepExp p * l / 4) ≤ 2 * (k : ℝ) := by
  have hk2 : 2 ≤ k := (two_le_shortCutoff p l).trans hk
  have hkfl : Nat.floor ((2 : ℝ) ^ (shortStepExp p * l / 4)) ≤ k := (le_max_right _ _).trans hk
  have hlt : (2 : ℝ) ^ (shortStepExp p * l / 4) < (k : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.add_le_add_right hkfl 1)
  have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  linarith

/-- Single-scale level-$l$ Rademacher–Menshov square function at dyadic scale $2^k$. -/
noncomputable def shortScaleLevelSq {d : ℕ}
    (A : ℕ → ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ)) (k l : ℕ)
    (g : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) : ℝ≥0∞ :=
  (∑ j ∈ Finset.range (2 ^ l),
    ENNReal.ofReal ‖A (2 ^ k + (j + 1) * 2 ^ (k - l)) g m -
      A (2 ^ k + j * 2 ^ (k - l)) g m‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

@[simp]
theorem shortScaleLevelSq_zero_op {d : ℕ} (k l : ℕ) (g : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) :
    shortScaleLevelSq (fun _ _ _ ↦ (0 : ℂ)) k l g m = 0 := by
  simp [shortScaleLevelSq]

/-- Aggregated level-$l$ square function over a set of dyadic scales $S \subseteq \mathbb{N}$. -/
noncomputable def shortLevelSq {d : ℕ}
    (A : ℕ → ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ)) (S : Set ℕ) (l : ℕ)
    (g : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) : ℝ≥0∞ :=
  (∑' k : ℕ, S.indicator (fun k ↦ shortScaleLevelSq A k l g m ^ (2 : ℝ)) k) ^ (1 / 2 : ℝ)

@[simp]
theorem shortLevelSq_empty {d : ℕ} (A : ℕ → ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ)) (l : ℕ)
    (g : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) :
    shortLevelSq A ∅ l g m = 0 := by
  simp [shortLevelSq]

/-- Pointwise Rademacher–Menshov + Minkowski reduction of `shortTwoVar` into level square
functions `shortLevelSq`. -/
theorem shortTwoVar_le_two_mul_tsum_shortLevelSq {d : ℕ}
    (A : ℕ → ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ)) (k₀ : ℕ)
    (g : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) :
    shortTwoVar k₀ (fun N ↦ A N g m) ≤
      2 * ∑' l : ℕ, shortLevelSq A {k | max k₀ l ≤ k} l g m := by
  classical
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h20 : (0 : ℝ) < 2 := by norm_num
  let F : ℕ → ℕ → ℝ≥0∞ := fun k l ↦ if max k₀ l ≤ k then shortScaleLevelSq A k l g m else 0
  have hk_bd : ∀ k : ℕ,
      (if k₀ ≤ k then
        rVariationSeminorm (Set.Ico (2 ^ k) (2 ^ (k + 1))) 2 (fun N ↦ A N g m) ^ (2 : ℝ)
      else 0) ≤ (2 * ∑' l : ℕ, F k l) ^ (2 : ℝ) := fun k ↦ by
    split_ifs with hk
    · have hsub : Set.Ico (2 ^ k) (2 ^ (k + 1)) ⊆ Set.Icc (2 ^ k) (2 ^ k + 2 ^ k) := by
        intro n hn
        have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, mul_two]
        exact ⟨hn.1, by have := hn.2; rw [h2k] at this; omega⟩
      have hrm := (rVariationSeminorm_mono_idx hsub 2 (fun N ↦ A N g m)).trans
        (rVariationSeminorm_two_Icc_dyadic_le (2 ^ k) k (fun N ↦ A N g m))
      have hsum_eq :
          ∑ l ∈ Finset.range (k + 1), shortScaleLevelSq A k l g m = ∑' l : ℕ, F k l := by
        rw [tsum_eq_sum (s := Finset.range (k + 1))]
        · refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          dsimp only [F]
          simp only [max_le hk hlk, ↓reduceIte]
        · intro l hl
          have hnot : ¬ max k₀ l ≤ k := fun h ↦
            hl (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_max_le_right h)))
          dsimp only [F]
          simp only [hnot, ↓reduceIte]
      exact ENNReal.rpow_le_rpow (hrm.trans_eq (congrArg (2 * ·) hsum_eq)) h20.le
    · exact zero_le
  have hmink : (∑' k : ℕ, (∑' l : ℕ, F k l) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ∑' l : ℕ, (∑' k : ℕ, F k l ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    suffices h : ∑' k : ℕ, (∑' l : ℕ, F k l) ^ (2 : ℝ) ≤
        (∑' l : ℕ, (∑' k : ℕ, F k l ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) by
      calc _ ≤ ((∑' l : ℕ, (∑' k : ℕ, F k l ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow h h12
        _ = _ := by rw [← ENNReal.rpow_mul]; norm_num
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun K ↦ ?_
    have hK : (∑ k ∈ Finset.range K, (∑' l : ℕ, F k l) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ∑' l : ℕ, (∑' k : ℕ, F k l ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      have hpart : ∀ L : ℕ,
          (∑ k ∈ Finset.range K, (∑ l ∈ Finset.range L, F k l) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
            ∑ l ∈ Finset.range L,
              (∑ k ∈ Finset.range K, F k l ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := fun L ↦ by
        induction L with
        | zero => simp [ENNReal.zero_rpow_of_pos h20]
        | succ L ih =>
          have hadd : ∀ k ∈ Finset.range K,
              ∑ l ∈ Finset.range (L + 1), F k l = (∑ l ∈ Finset.range L, F k l) + F k L :=
            fun k _ ↦ Finset.sum_range_succ _ L
          rw [Finset.sum_congr rfl fun k hk ↦ by rw [hadd k hk], Finset.sum_range_succ]
          exact (ENNReal.Lp_add_le (Finset.range K) (fun k ↦ ∑ l ∈ Finset.range L, F k l)
            (fun k ↦ F k L) (by norm_num)).trans (add_le_add ih le_rfl)
      have hsup : ∑ k ∈ Finset.range K, (∑' l : ℕ, F k l) ^ (2 : ℝ) ≤
          (∑' l : ℕ, (∑' k : ℕ, F k l ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
        have hstep : ∀ k ∈ Finset.range K,
            (∑' l : ℕ, F k l) ^ (2 : ℝ) =
              ⨆ L : ℕ, (∑ l ∈ Finset.range L, F k l) ^ (2 : ℝ) := fun k _ ↦ by
          rw [ENNReal.tsum_eq_iSup_nat]
          apply le_antisymm
          · set R := ⨆ L : ℕ, (∑ l ∈ Finset.range L, F k l) ^ (2 : ℝ)
            have h1 : (⨆ L : ℕ, ∑ l ∈ Finset.range L, F k l) ≤ R ^ (1 / 2 : ℝ) :=
              iSup_le fun L ↦ by
                calc ∑ l ∈ Finset.range L, F k l
                    = ((∑ l ∈ Finset.range L, F k l) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
                      rw [← ENNReal.rpow_mul]; norm_num
                  _ ≤ R ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow
                      (le_iSup (fun L' ↦ (∑ l ∈ Finset.range L', F k l) ^ (2 : ℝ)) L) h12
            calc _ ≤ (R ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := ENNReal.rpow_le_rpow h1 h20.le
              _ = R := by rw [← ENNReal.rpow_mul]; norm_num
          · exact iSup_le fun L ↦ ENNReal.rpow_le_rpow
              (le_iSup (fun L' ↦ ∑ l ∈ Finset.range L', F k l) L) h20.le
        rw [Finset.sum_congr rfl hstep]
        have hmono : ∀ k : ℕ, Monotone (fun L ↦ (∑ l ∈ Finset.range L, F k l) ^ (2 : ℝ)) :=
          fun k L₁ L₂ h ↦ ENNReal.rpow_le_rpow
            (Finset.sum_le_sum_of_subset (Finset.range_mono h)) h20.le
        have hsum_iSup :
            ∑ k ∈ Finset.range K, ⨆ L : ℕ, (∑ l ∈ Finset.range L, F k l) ^ (2 : ℝ) =
              ⨆ L : ℕ, ∑ k ∈ Finset.range K, (∑ l ∈ Finset.range L, F k l) ^ (2 : ℝ) := by
          clear hstep hpart
          induction Finset.range K using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, ih]
            simp_rw [Finset.sum_insert ha]
            apply le_antisymm
            · rw [ENNReal.iSup_add]
              refine iSup_le fun L₁ ↦ ?_
              rw [ENNReal.add_iSup]
              refine iSup_le fun L₂ ↦ ?_
              exact le_iSup_of_le (max L₁ L₂) (add_le_add (hmono a (le_max_left _ _))
                (Finset.sum_le_sum fun k _ ↦ hmono k (le_max_right _ _)))
            · exact iSup_le fun L ↦ add_le_add
                (le_iSup (fun L' ↦ (∑ l ∈ Finset.range L', F a l) ^ (2 : ℝ)) L)
                (le_iSup (fun L' ↦ ∑ k ∈ s, (∑ l ∈ Finset.range L', F k l) ^ (2 : ℝ)) L)
        rw [hsum_iSup]
        refine iSup_le fun L ↦ ?_
        have hL : (∑ k ∈ Finset.range K, (∑ l ∈ Finset.range L, F k l) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
            ∑' l : ℕ, (∑' k : ℕ, F k l ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          (hpart L).trans ((Finset.sum_le_sum fun l _ ↦ ENNReal.rpow_le_rpow
            (sum_le_tsum (Finset.range K)) h12).trans
            (sum_le_tsum (Finset.range L)))
        have hL2 := ENNReal.rpow_le_rpow hL h20.le
        rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hL2
        exact hL2
      calc _ ≤ ((∑' l : ℕ, (∑' k : ℕ, F k l ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hsup h12
        _ = _ := by rw [← ENNReal.rpow_mul]; norm_num
    have hK2 := ENNReal.rpow_le_rpow hK h20.le
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hK2
    exact hK2
  have hF_eq : ∀ l : ℕ,
      (∑' k : ℕ, F k l ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = shortLevelSq A {k | max k₀ l ≤ k} l g m := by
    intro l; unfold shortLevelSq; congr 2; ext k
    by_cases hk : max k₀ l ≤ k
    · have hk' : k ∈ {k | max k₀ l ≤ k} := hk
      dsimp only [F]; simp only [hk, ↓reduceIte, Set.indicator_of_mem hk']
    · have hk' : k ∉ {k | max k₀ l ≤ k} := hk
      dsimp only [F]
      simp only [hk, ↓reduceIte, Set.indicator_of_notMem hk', ENNReal.zero_rpow_of_pos h20]
  calc shortTwoVar k₀ (fun N ↦ A N g m)
      ≤ (∑' k : ℕ, (2 * ∑' l : ℕ, F k l) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (tsum_le_tsum hk_bd) h12
    _ = 2 * (∑' k : ℕ, (∑' l : ℕ, F k l) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ h20.le, ENNReal.tsum_mul_left,
          ENNReal.mul_rpow_of_nonneg _ _ h12, ← ENNReal.rpow_mul,
          show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
    _ ≤ 2 * ∑' l : ℕ, (∑' k : ℕ, F k l ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by gcongr
    _ = 2 * ∑' l : ℕ, shortLevelSq A {k | max k₀ l ≤ k} l g m := by
        simp_rw [hF_eq]

/-- `ℓ^p` Rademacher–Menshov reduction of `shortTwoVar` into level square functions. -/
theorem eLpNorm_shortTwoVar_le_tsum_shortLevelSq {d : ℕ}
    (A : ℕ → ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ)) (k₀ : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) (g : (Fin d → ℤ) → ℂ) :
    eLpNorm (fun m ↦ shortTwoVar k₀ (fun N ↦ A N g m)) p Measure.count ≤
      2 * ∑' l : ℕ, eLpNorm (shortLevelSq A {k | max k₀ l ≤ k} l g) p Measure.count := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  calc eLpNorm (fun m ↦ shortTwoVar k₀ (fun N ↦ A N g m)) p Measure.count
      ≤ eLpNorm (fun m ↦ 2 * ∑' l : ℕ, shortLevelSq A {k | max k₀ l ≤ k} l g m) p Measure.count :=
        eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun m ↦ by
          simpa only [eNorm_eq_self] using shortTwoVar_le_two_mul_tsum_shortLevelSq A k₀ g m
    _ = 2 * eLpNorm (fun m ↦ ∑' l : ℕ, shortLevelSq A {k | max k₀ l ≤ k} l g m) p Measure.count :=
        eLpNorm_const_mul_count hp0 hpt 2 _
    _ ≤ 2 * ∑' l : ℕ, eLpNorm (shortLevelSq A {k | max k₀ l ≤ k} l g) p Measure.count := by
        gcongr; exact eLpNorm_tsum_le_count hp hpt _

/-- Splitting `shortLevelSq` at a scale cutoff `K` into low (`< K`) and high (`≥ K`) parts. -/
theorem shortLevelSq_split_le {d : ℕ}
    (A : ℕ → ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ)) (k₀ l K : ℕ)
    (g : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) :
    shortLevelSq A {k | max k₀ l ≤ k} l g m ≤
      (∑ k ∈ Finset.Ico (max k₀ l) K, shortScaleLevelSq A k l g m) +
        shortLevelSq A {k | max (max k₀ l) K ≤ k} l g m := by
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  let u : ℕ → ℝ≥0∞ := fun k ↦
    if max k₀ l ≤ k ∧ k < K then shortScaleLevelSq A k l g m ^ (2 : ℝ) else 0
  let v : ℕ → ℝ≥0∞ := fun k ↦
    if max (max k₀ l) K ≤ k then shortScaleLevelSq A k l g m ^ (2 : ℝ) else 0
  have hsum :
      ∑' k : ℕ, ({k | max k₀ l ≤ k} : Set ℕ).indicator
          (fun k ↦ shortScaleLevelSq A k l g m ^ (2 : ℝ)) k =
        (∑' k : ℕ, u k) + ∑' k : ℕ, v k := by
    rw [← tsum_add]
    congr 1; ext k; dsimp only [u, v]
    by_cases h1 : max k₀ l ≤ k
    · have h1m : k ∈ ({k | max k₀ l ≤ k} : Set ℕ) := h1
      by_cases h2 : k < K
      · have h3 : ¬ max (max k₀ l) K ≤ k := by rw [max_le_iff]; omega
        simp only [Set.indicator_of_mem h1m, h1, h2, and_self, h3, ↓reduceIte, add_zero]
      · have h3 : max (max k₀ l) K ≤ k := max_le h1 (not_lt.mp h2)
        have h4 : ¬ (max k₀ l ≤ k ∧ k < K) := fun h ↦ h2 h.2
        simp only [Set.indicator_of_mem h1m, h4, h3, ↓reduceIte, zero_add]
    · have h1m : k ∉ ({k | max k₀ l ≤ k} : Set ℕ) := h1
      have h3 : ¬ max (max k₀ l) K ≤ k := fun h ↦ h1 ((le_max_left _ _).trans h)
      have h4 : ¬ (max k₀ l ≤ k ∧ k < K) := fun h ↦ h1 h.1
      simp only [Set.indicator_of_notMem h1m, h4, h3, ↓reduceIte, add_zero]
  have hlow : (∑' k : ℕ, u k) ^ (1 / 2 : ℝ) ≤
      ∑ k ∈ Finset.Ico (max k₀ l) K, shortScaleLevelSq A k l g m := by
    rw [tsum_eq_sum (s := Finset.Ico (max k₀ l) K)]
    · have hrew : ∑ k ∈ Finset.Ico (max k₀ l) K, u k =
          ∑ k ∈ Finset.Ico (max k₀ l) K, shortScaleLevelSq A k l g m ^ (2 : ℝ) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hk' := Finset.mem_Ico.mp hk
          dsimp only [u]; simp only [hk'.1, hk'.2, and_self, ↓reduceIte]
      rw [hrew]
      refine (ennreal_rpow_sum_le_sum_rpow _ _ h12 (by norm_num)).trans_eq ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← ENNReal.rpow_mul]; norm_num
    · intro k hk
      have hk' : ¬ (max k₀ l ≤ k ∧ k < K) := by simpa only [Finset.mem_Ico] using hk
      dsimp only [u]; simp only [hk', ↓reduceIte]
  have hhigh : (∑' k : ℕ, v k) ^ (1 / 2 : ℝ) =
      shortLevelSq A {k | max (max k₀ l) K ≤ k} l g m := by
    unfold shortLevelSq; congr 2; ext k; dsimp only [v]
    by_cases h : max (max k₀ l) K ≤ k
    · have hm : k ∈ ({k | max (max k₀ l) K ≤ k} : Set ℕ) := h
      simp only [h, ↓reduceIte, Set.indicator_of_mem hm]
    · have hm : k ∉ ({k | max (max k₀ l) K ≤ k} : Set ℕ) := h
      simp only [h, ↓reduceIte, Set.indicator_of_notMem hm]
  calc shortLevelSq A {k | max k₀ l ≤ k} l g m
      = ((∑' k : ℕ, u k) + ∑' k : ℕ, v k) ^ (1 / 2 : ℝ) := by
        unfold shortLevelSq; rw [hsum]
    _ ≤ (∑' k : ℕ, u k) ^ (1 / 2 : ℝ) + (∑' k : ℕ, v k) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_add_le_add_rpow _ _ h12.le (by norm_num)
    _ ≤ (∑ k ∈ Finset.Ico (max k₀ l) K, shortScaleLevelSq A k l g m) +
          shortLevelSq A {k | max (max k₀ l) K ≤ k} l g m := by
        rw [hhigh]; exact add_le_add hlow le_rfl

/-- Difference of two averages with nonnegative real weights `a n ≤ B` has `ℓ^p` norm bounded
by `2 * B * (N₂ - N₁) / N₂`. -/
private lemma eLpNorm_weighted_diff_le {d N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hle : N₁ ≤ N₂)
    (a : ℕ → ℝ) (ha_nn : ∀ n, 0 ≤ a n) {B : ℝ}
    (ha_le : ∀ n ∈ Finset.Icc 1 N₂, a n ≤ B) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (g : (Fin d → ℤ) → ℂ) :
    eLpNorm (fun m ↦
      ((N₂ : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N₂, (a n : ℂ) * g (m + polyVec d n)) -
      ((N₁ : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N₁, (a n : ℂ) * g (m + polyVec d n))) p Measure.count ≤
      ENNReal.ofReal (2 * B * ((N₂ - N₁ : ℕ) : ℝ) / (N₂ : ℝ)) * eLpNorm g p Measure.count := by
  have hN₁pos : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁
  have hN₂pos : (0 : ℝ) < N₂ := Nat.cast_pos.mpr (hN₁.trans hle)
  let w : ℕ → ℕ → ℂ := fun _ n ↦
    (if n ≤ N₁ then ((N₂ : ℂ)⁻¹ - (N₁ : ℂ)⁻¹) else (N₂ : ℂ)⁻¹) * (a n : ℂ)
  have heq : (fun m ↦
      ((N₂ : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N₂, (a n : ℂ) * g (m + polyVec d n)) -
      ((N₁ : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N₁, (a n : ℂ) * g (m + polyVec d n))) =
      weightedLatticeAvg d w N₂ g := by
    ext m
    simp only [weightedLatticeAvg_apply, w]
    have hsplit : Finset.Icc 1 N₂ = Finset.Icc 1 N₁ ∪ Finset.Icc (N₁ + 1) N₂ := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 N₁) (Finset.Icc (N₁ + 1) N₂) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_union hdisj, mul_add]
    have hL : ∑ n ∈ Finset.Icc 1 N₁,
        (if n ≤ N₁ then (N₂ : ℂ)⁻¹ - (N₁ : ℂ)⁻¹ else (N₂ : ℂ)⁻¹) * (a n : ℂ) *
          g (m + polyVec d n) =
        ((N₂ : ℂ)⁻¹ - (N₁ : ℂ)⁻¹) *
          ∑ n ∈ Finset.Icc 1 N₁, (a n : ℂ) * g (m + polyVec d n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp only [Finset.mem_Icc] at hn; simp [hn.2, mul_assoc]
    have hR : ∑ n ∈ Finset.Icc (N₁ + 1) N₂,
        (if n ≤ N₁ then (N₂ : ℂ)⁻¹ - (N₁ : ℂ)⁻¹ else (N₂ : ℂ)⁻¹) * (a n : ℂ) *
          g (m + polyVec d n) =
        (N₂ : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (N₁ + 1) N₂, (a n : ℂ) * g (m + polyVec d n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp only [Finset.mem_Icc] at hn
      have : ¬ n ≤ N₁ := by omega
      simp [this, mul_assoc]
    rw [hL, hR]; ring
  rw [heq]
  refine (eLpNorm_weightedLatticeAvg_le w N₂ hp hpt g).trans ?_
  gcongr
  have hsplit : Finset.Icc 1 N₂ = Finset.Icc 1 N₁ ∪ Finset.Icc (N₁ + 1) N₂ := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 N₁) (Finset.Icc (N₁ + 1) N₂) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hinv_diff : ‖(N₂ : ℂ)⁻¹ - (N₁ : ℂ)⁻¹‖ = ((N₂ - N₁ : ℕ) : ℝ) / ((N₁ : ℝ) * (N₂ : ℝ)) := by
    have hcast : ((N₂ : ℂ)⁻¹ - (N₁ : ℂ)⁻¹) = ((((N₂ : ℝ)⁻¹ - (N₁ : ℝ)⁻¹ : ℝ)) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (inv_anti₀ hN₁pos (by exact_mod_cast hle))), neg_sub]
    rw [Nat.cast_sub hle]
    field_simp [hN₁pos.ne', hN₂pos.ne']
  have h1 : ∑ n ∈ Finset.Icc 1 N₁, ‖w N₂ n‖ ≤ B * ((N₂ - N₁ : ℕ) : ℝ) / (N₂ : ℝ) := by
    have hterm : ∀ n ∈ Finset.Icc 1 N₁,
        ‖w N₂ n‖ ≤ (((N₂ - N₁ : ℕ) : ℝ) / ((N₁ : ℝ) * (N₂ : ℝ))) * B := fun n hn ↦ by
      simp only [Finset.mem_Icc] at hn
      dsimp only [w]
      simp only [hn.2, ↓reduceIte]
      rw [norm_mul, hinv_diff, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (ha_nn n)]
      exact mul_le_mul_of_nonneg_left
        (ha_le n (Finset.mem_Icc.mpr ⟨hn.1, hn.2.trans hle⟩)) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have : (N₁ : ℝ) * (((N₂ - N₁ : ℕ) : ℝ) / ((N₁ : ℝ) * (N₂ : ℝ)) * B) =
        B * ((N₂ - N₁ : ℕ) : ℝ) / (N₂ : ℝ) := by
      field_simp [hN₁pos.ne', hN₂pos.ne']
    exact le_of_eq this
  have h2 : ∑ n ∈ Finset.Icc (N₁ + 1) N₂, ‖w N₂ n‖ ≤ B * ((N₂ - N₁ : ℕ) : ℝ) / (N₂ : ℝ) := by
    have hterm : ∀ n ∈ Finset.Icc (N₁ + 1) N₂, ‖w N₂ n‖ ≤ (N₂ : ℝ)⁻¹ * B := fun n hn ↦ by
      simp only [Finset.mem_Icc] at hn
      have hnot : ¬ n ≤ N₁ := by omega
      dsimp only [w]
      simp only [hnot, ↓reduceIte]
      rw [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (ha_nn n)]
      exact mul_le_mul_of_nonneg_left
        (ha_le n (Finset.mem_Icc.mpr ⟨by omega, hn.2⟩)) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, show N₂ + 1 - (N₁ + 1) = N₂ - N₁ by omega, nsmul_eq_mul]
    have : ((N₂ - N₁ : ℕ) : ℝ) * ((N₂ : ℝ)⁻¹ * B) = B * ((N₂ - N₁ : ℕ) : ℝ) / (N₂ : ℝ) := by
      ring
    exact le_of_eq this
  have h2eq :
      B * ((N₂ - N₁ : ℕ) : ℝ) / (N₂ : ℝ) + B * ((N₂ - N₁ : ℕ) : ℝ) / (N₂ : ℝ) =
        2 * B * ((N₂ - N₁ : ℕ) : ℝ) / (N₂ : ℝ) := by ring
  linarith

/-- Single-scale short-step bound for `polyLatticeAvg` at scale `k ≥ l`:
`‖shortScaleLevelSq (polyLatticeAvg d) k l g‖_p ≤ 2 · 2^{-θ_p l} ‖g‖_p`. -/
theorem eLpNorm_shortScaleLevelSq_poly_le {d k l : ℕ} (hlk : l ≤ k)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) (g : (Fin d → ℤ) → ℂ) :
    eLpNorm (shortScaleLevelSq (polyLatticeAvg d) k l g) p Measure.count ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ (-(shortStepExp p * l))) * eLpNorm g p Measure.count := by
  have hp1 : 1 ≤ p := hp.le
  set M : ℝ≥0∞ := ENNReal.ofReal (2 * (2 : ℝ) ^ (-(l : ℝ))) * eLpNorm g p Measure.count
  have hterm : ∀ j ∈ Finset.range (2 ^ l),
      eLpNorm (fun m ↦ polyLatticeAvg d (2 ^ k + (j + 1) * 2 ^ (k - l)) g m -
        polyLatticeAvg d (2 ^ k + j * 2 ^ (k - l)) g m) p Measure.count ≤ M := fun j _ ↦ by
    set N₁ := 2 ^ k + j * 2 ^ (k - l)
    set N₂ := 2 ^ k + (j + 1) * 2 ^ (k - l)
    have hN₁ : 1 ≤ N₁ := Nat.le_trans Nat.one_le_two_pow (Nat.le_add_right _ _)
    have hle : N₁ ≤ N₂ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ j)) _
    have hsub : N₂ - N₁ = 2 ^ (k - l) := by
      dsimp only [N₁, N₂]; rw [add_mul, one_mul, ← add_assoc, Nat.add_sub_cancel_left]
    have hbase := eLpNorm_weighted_diff_le hN₁ hle (fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (fun _ _ ↦ le_rfl) hp1 hpt g
    have hfn : (fun m ↦ polyLatticeAvg d N₂ g m - polyLatticeAvg d N₁ g m) =
        (fun m ↦ ((N₂ : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N₂, ((1 : ℝ) : ℂ) * g (m + polyVec d n)) -
          ((N₁ : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N₁, ((1 : ℝ) : ℂ) * g (m + polyVec d n))) := by
      ext m; simp [polyLatticeAvg_apply]
    rw [hfn]
    refine hbase.trans ?_
    dsimp only [M]; gcongr
    rw [hsub, mul_one]
    have hN₂_ge : (2 ^ k : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast Nat.le_add_right (2 ^ k) _
    have hpow : ((2 ^ (k - l) : ℕ) : ℝ) / (2 ^ k : ℝ) = (2 : ℝ) ^ (-(l : ℝ)) := by
      push_cast
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, div_eq_mul_inv]
      have h1 : (2 : ℝ) ^ (k - l) * (2 : ℝ) ^ l = (2 : ℝ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hlk]
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      have h2l : (2 : ℝ) ^ l ≠ 0 := by positivity
      field_simp [h2k, h2l]; linarith
    calc 2 * ((2 ^ (k - l) : ℕ) : ℝ) / (N₂ : ℝ)
        ≤ 2 * ((2 ^ (k - l) : ℕ) : ℝ) / (2 ^ k : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hN₂_ge
      _ = 2 * (2 : ℝ) ^ (-(l : ℝ)) := by rw [mul_div_assoc, hpow]
  have hsq := eLpNorm_sq_finset_le_of_uniform hp hpt (Finset.range (2 ^ l)) _ hterm
  refine hsq.trans_eq ?_
  dsimp only [M]
  rw [Finset.card_range, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  have hexp : (l : ℝ) * max (1 / 2 : ℝ) (1 / p.toReal) + -(l : ℝ) = -(shortStepExp p * l) := by
    rw [← one_sub_max_eq_shortStepExp p]; ring
  calc (2 : ℝ) ^ ((l : ℝ) * max (1 / 2 : ℝ) (1 / p.toReal)) * (2 * (2 : ℝ) ^ (-(l : ℝ)))
      = 2 * ((2 : ℝ) ^ ((l : ℝ) * max (1 / 2 : ℝ) (1 / p.toReal)) * (2 : ℝ) ^ (-(l : ℝ))) := by
        ring
    _ = 2 * (2 : ℝ) ^ (-(shortStepExp p * l)) := by rw [← Real.rpow_add zero_lt_two, hexp]

/-- Single-scale short-step bound for `vonMangoldtLatticeAvg` at scale `k ≥ l`:
`‖shortScaleLevelSq (vonMangoldtLatticeAvg d) k l g‖_p ≤ 2 · (k + 1) · 2^{-θ_p l} ‖g‖_p`. -/
theorem eLpNorm_shortScaleLevelSq_vonMangoldt_le {d k l : ℕ} (hlk : l ≤ k)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) (g : (Fin d → ℤ) → ℂ) :
    eLpNorm (shortScaleLevelSq (vonMangoldtLatticeAvg d) k l g) p Measure.count ≤
      ENNReal.ofReal (2 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(shortStepExp p * l))) *
        eLpNorm g p Measure.count := by
  have hp1 : 1 ≤ p := hp.le
  set B : ℝ := ((k + 1 : ℕ) : ℝ)
  set M : ℝ≥0∞ := ENNReal.ofReal (2 * B * (2 : ℝ) ^ (-(l : ℝ))) * eLpNorm g p Measure.count
  have hterm : ∀ j ∈ Finset.range (2 ^ l),
      eLpNorm (fun m ↦ vonMangoldtLatticeAvg d (2 ^ k + (j + 1) * 2 ^ (k - l)) g m -
        vonMangoldtLatticeAvg d (2 ^ k + j * 2 ^ (k - l)) g m) p Measure.count ≤ M := fun j hj ↦ by
    set N₁ := 2 ^ k + j * 2 ^ (k - l)
    set N₂ := 2 ^ k + (j + 1) * 2 ^ (k - l)
    have hj_lt : j < 2 ^ l := Finset.mem_range.mp hj
    have hN₁ : 1 ≤ N₁ := Nat.le_trans Nat.one_le_two_pow (Nat.le_add_right _ _)
    have hle : N₁ ≤ N₂ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ j)) _
    have hN₂_le : N₂ ≤ 2 ^ (k + 1) := by
      dsimp only [N₂]
      have hmul : (j + 1) * 2 ^ (k - l) ≤ 2 ^ l * 2 ^ (k - l) :=
        Nat.mul_le_mul_right _ hj_lt
      rw [← pow_add, Nat.add_sub_of_le hlk] at hmul
      rw [Nat.pow_succ, mul_two]; omega
    have hsub : N₂ - N₁ = 2 ^ (k - l) := by
      dsimp only [N₁, N₂]; rw [add_mul, one_mul, ← add_assoc, Nat.add_sub_cancel_left]
    have hlam_le : ∀ n ∈ Finset.Icc 1 N₂, ArithmeticFunction.vonMangoldt n ≤ B := fun n hn ↦ by
      simp only [Finset.mem_Icc] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.1
      have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        exact_mod_cast hn.2.trans hN₂_le
      calc ArithmeticFunction.vonMangoldt n
          ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
        _ ≤ Real.log ((2 : ℝ) ^ (k + 1)) := Real.log_le_log hn_pos hn_le
        _ = ((k + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
        _ ≤ ((k + 1 : ℕ) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left
              (by linarith [Real.log_le_sub_one_of_pos zero_lt_two])
              (Nat.cast_nonneg _)
        _ = B := mul_one _
    have hbase := eLpNorm_weighted_diff_le hN₁ hle (fun n ↦ ArithmeticFunction.vonMangoldt n)
      (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg) hlam_le hp1 hpt g
    have hfn : (fun m ↦ vonMangoldtLatticeAvg d N₂ g m - vonMangoldtLatticeAvg d N₁ g m) =
        (fun m ↦
          ((N₂ : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N₂,
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g (m + polyVec d n)) -
          ((N₁ : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N₁,
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g (m + polyVec d n))) := by
      ext m; simp [vonMangoldtLatticeAvg_apply]
    rw [hfn]
    refine hbase.trans ?_
    dsimp only [M]; gcongr
    rw [hsub]
    have hN₂_ge : (2 ^ k : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast Nat.le_add_right (2 ^ k) _
    have hpow : ((2 ^ (k - l) : ℕ) : ℝ) / (2 ^ k : ℝ) = (2 : ℝ) ^ (-(l : ℝ)) := by
      push_cast
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, div_eq_mul_inv]
      have h1 : (2 : ℝ) ^ (k - l) * (2 : ℝ) ^ l = (2 : ℝ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hlk]
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      have h2l : (2 : ℝ) ^ l ≠ 0 := by positivity
      field_simp [h2k, h2l]; linarith
    calc 2 * B * ((2 ^ (k - l) : ℕ) : ℝ) / (N₂ : ℝ)
        ≤ 2 * B * ((2 ^ (k - l) : ℕ) : ℝ) / (2 ^ k : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hN₂_ge
      _ = 2 * B * (2 : ℝ) ^ (-(l : ℝ)) := by rw [mul_div_assoc, hpow]
  have hsq := eLpNorm_sq_finset_le_of_uniform hp hpt (Finset.range (2 ^ l)) _ hterm
  refine hsq.trans_eq ?_
  dsimp only [M]
  rw [Finset.card_range, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  have hexp : (l : ℝ) * max (1 / 2 : ℝ) (1 / p.toReal) + -(l : ℝ) = -(shortStepExp p * l) := by
    rw [← one_sub_max_eq_shortStepExp p]; ring
  calc (2 : ℝ) ^ ((l : ℝ) * max (1 / 2 : ℝ) (1 / p.toReal)) * (2 * B * (2 : ℝ) ^ (-(l : ℝ)))
      = 2 * B * ((2 : ℝ) ^ ((l : ℝ) * max (1 / 2 : ℝ) (1 / p.toReal)) * (2 : ℝ) ^ (-(l : ℝ))) := by
        ring
    _ = 2 * B * (2 : ℝ) ^ (-(shortStepExp p * l)) := by rw [← Real.rpow_add zero_lt_two, hexp]

/-- Geometric decay in level `l` of the low-scale portion `k < shortCutoff p l` for
`polyLatticeAvg`. -/
theorem eLpNorm_shortLevelSq_low_poly_le {d k₀ l : ℕ}
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) (g : (Fin d → ℤ) → ℂ) :
    eLpNorm (fun m ↦ ∑ k ∈ Finset.Ico (max k₀ l) (shortCutoff p l),
        shortScaleLevelSq (polyLatticeAvg d) k l g m) p Measure.count ≤
      ENNReal.ofReal (8 * (2 : ℝ) ^ (-(shortStepExp p / 2 * l))) * eLpNorm g p Measure.count := by
  have hp1 : 1 ≤ p := hp.le
  refine (eLpNorm_finset_sum_ennreal_le_count hp1 _ _).trans ?_
  have hterm : ∑ k ∈ Finset.Ico (max k₀ l) (shortCutoff p l),
      eLpNorm (shortScaleLevelSq (polyLatticeAvg d) k l g) p Measure.count ≤
      ∑ _k ∈ Finset.Ico (max k₀ l) (shortCutoff p l),
        ENNReal.ofReal (2 * (2 : ℝ) ^ (-(shortStepExp p * l))) * eLpNorm g p Measure.count :=
    Finset.sum_le_sum fun k hk ↦
      eLpNorm_shortScaleLevelSq_poly_le ((le_max_right k₀ l).trans (Finset.mem_Ico.mp hk).1)
        hp hpt g
  refine hterm.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have hcard : ((Finset.Ico (max k₀ l) (shortCutoff p l)).card : ℝ) ≤ (shortCutoff p l : ℝ) := by
    rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le _ _
  have hK := shortCutoff_le_two_mul_rpow hp hpt l
  have hθ : 0 ≤ shortStepExp p := (shortStepExp_pos hp hpt).le
  calc ((Finset.Ico (max k₀ l) (shortCutoff p l)).card : ℝ) *
        (2 * (2 : ℝ) ^ (-(shortStepExp p * l)))
      ≤ (2 * (2 : ℝ) ^ (shortStepExp p * l / 4)) * (2 * (2 : ℝ) ^ (-(shortStepExp p * l))) :=
        mul_le_mul_of_nonneg_right (hcard.trans hK) (by positivity)
    _ = 4 * (2 : ℝ) ^ (-(3 / 4 * shortStepExp p * l)) := by
        rw [show (2 * (2 : ℝ) ^ (shortStepExp p * l / 4)) *
            (2 * (2 : ℝ) ^ (-(shortStepExp p * l))) =
            4 * ((2 : ℝ) ^ (shortStepExp p * l / 4) * (2 : ℝ) ^ (-(shortStepExp p * l))) by ring,
          ← Real.rpow_add zero_lt_two]
        congr 2; ring
    _ ≤ 8 * (2 : ℝ) ^ (-(shortStepExp p / 2 * l)) := by
        have hpow : (2 : ℝ) ^ (-(3 / 4 * shortStepExp p * l)) ≤
            (2 : ℝ) ^ (-(shortStepExp p / 2 * l)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [Nat.cast_nonneg (α := ℝ) l])
        linarith [Real.rpow_pos_of_pos zero_lt_two (-(shortStepExp p / 2 * l))]

/-- Geometric decay in level `l` of the low-scale portion `k < shortCutoff p l` for
`vonMangoldtLatticeAvg`. -/
theorem eLpNorm_shortLevelSq_low_vonMangoldt_le {d k₀ l : ℕ}
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) (g : (Fin d → ℤ) → ℂ) :
    eLpNorm (fun m ↦ ∑ k ∈ Finset.Ico (max k₀ l) (shortCutoff p l),
        shortScaleLevelSq (vonMangoldtLatticeAvg d) k l g m) p Measure.count ≤
      ENNReal.ofReal (8 * (2 : ℝ) ^ (-(shortStepExp p / 2 * l))) * eLpNorm g p Measure.count := by
  have hp1 : 1 ≤ p := hp.le
  refine (eLpNorm_finset_sum_ennreal_le_count hp1 _ _).trans ?_
  have hterm : ∑ k ∈ Finset.Ico (max k₀ l) (shortCutoff p l),
      eLpNorm (shortScaleLevelSq (vonMangoldtLatticeAvg d) k l g) p Measure.count ≤
      ∑ _k ∈ Finset.Ico (max k₀ l) (shortCutoff p l),
        ENNReal.ofReal (2 * (shortCutoff p l : ℝ) * (2 : ℝ) ^ (-(shortStepExp p * l))) *
          eLpNorm g p Measure.count :=
    Finset.sum_le_sum fun k hk ↦ by
      have hk_mem := Finset.mem_Ico.mp hk
      refine (eLpNorm_shortScaleLevelSq_vonMangoldt_le
        ((le_max_right k₀ l).trans hk_mem.1) hp hpt g).trans ?_
      gcongr
      exact_mod_cast Nat.succ_le_of_lt hk_mem.2
  refine hterm.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have hcard : ((Finset.Ico (max k₀ l) (shortCutoff p l)).card : ℝ) ≤ (shortCutoff p l : ℝ) := by
    rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le _ _
  have hK := shortCutoff_le_two_mul_rpow hp hpt l
  calc ((Finset.Ico (max k₀ l) (shortCutoff p l)).card : ℝ) *
        (2 * (shortCutoff p l : ℝ) * (2 : ℝ) ^ (-(shortStepExp p * l)))
      ≤ (2 * (2 : ℝ) ^ (shortStepExp p * l / 4)) *
          (2 * (2 * (2 : ℝ) ^ (shortStepExp p * l / 4)) * (2 : ℝ) ^ (-(shortStepExp p * l))) := by
        refine mul_le_mul (hcard.trans hK) ?_ (by positivity) (by positivity)
        gcongr
    _ = 8 * (2 : ℝ) ^ (-(shortStepExp p / 2 * l)) := by
        have h1 : (2 * (2 : ℝ) ^ (shortStepExp p * l / 4)) *
            (2 * (2 * (2 : ℝ) ^ (shortStepExp p * l / 4)) * (2 : ℝ) ^ (-(shortStepExp p * l))) =
            8 * ((2 : ℝ) ^ (shortStepExp p * l / 4) * (2 : ℝ) ^ (shortStepExp p * l / 4) *
              (2 : ℝ) ^ (-(shortStepExp p * l))) := by ring
        rw [h1, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
        congr 2; ring

end

end ShortStepBounds

end MeasureTheory
