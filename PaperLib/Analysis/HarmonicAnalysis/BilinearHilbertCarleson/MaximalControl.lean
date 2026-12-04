module

public import PaperLib.Analysis.HarmonicAnalysis.BilinearHilbertCarleson.DyadicPartition
public import PaperLib.Analysis.HarmonicAnalysis.BilinearHilbertCarleson.Operator

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Maximal Operators, Polynomial Modulation Invariance, and Oscillatory Scale Domination

The bilinear Hardy--Littlewood maximal operator, the maximally truncated bilinear Hilbert
transform, general polynomial modulation invariance of the polynomial bilinear
Hilbert--Carleson operator, and pointwise maximal domination of linearized single-scale
oscillatory bilinear Hilbert--Carleson operators on $\mathbb{R}$.

## Main declarations

* `MeasureTheory.bilinearMaximalOp`, `MeasureTheory.maxTruncatedBHT`: the bilinear maximal
  operator and maximally truncated bilinear Hilbert transform, together with homogeneity,
  monotonicity, translation/dilation/modulation invariance, and $L^\infty \times L^\infty \to
  L^\infty$ bounds.
* `MeasureTheory.bilinearHilbertCarlesonPoly_genModulateOp`: general polynomial modulation
  invariance of the degree-$d$ polynomial bilinear Hilbert--Carleson operator.
* `MeasureTheory.bhcLowOscOp`, `MeasureTheory.bhcOscScaleOp`, and
  `MeasureTheory.enorm_bhcOscScaleOp_le_bilinearMaximalOp`: linearized low- and high-oscillatory
  scale operators and pointwise maximal domination of single-scale oscillatory pieces.
-/

public section

namespace MeasureTheory

open Filter Set
open scoped Topology ENNReal NNReal

/-! ### Bilinear maximal operator and maximally truncated BHT -/

section MaximalOperators

private lemma lintegral_comp_mul_left_real (F : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x : ℝ, F (c * x) ∂volume = ENNReal.ofReal c⁻¹ * ∫⁻ y : ℝ, F y ∂volume := by
  have hmap : Measure.map (fun x : ℝ ↦ c * x) (volume : Measure ℝ) =
      ENNReal.ofReal c⁻¹ • (volume : Measure ℝ) := by
    ext s hs
    rw [Measure.map_apply (measurable_const_mul c) hs, smul_apply, smul_eq_mul]
    have hpre := Measure.addHaar_preimage_smul (volume : Measure ℝ) hc.ne' s
    simpa [smul_eq_mul, abs_of_pos hc, abs_inv] using hpre
  have hlint := (Homeomorph.mulLeft₀ c hc.ne').measurableEmbedding.lintegral_map
    (μ := (volume : Measure ℝ)) F
  change ∫⁻ y : ℝ, F y ∂(Measure.map (fun x : ℝ ↦ c * x) (volume : Measure ℝ)) =
    ∫⁻ x : ℝ, F (c * x) ∂volume at hlint
  rw [hmap, lintegral_smul_measure] at hlint
  exact hlint.symm

private lemma map_mul_nhdsWithin_Ioi_zero {α : ℝ} (hα : 0 < α) :
    Filter.map (fun ε : ℝ ↦ α * ε) (𝓝[>] (0 : ℝ)) = 𝓝[>] (0 : ℝ) := by
  have hle : ∀ {β : ℝ}, 0 < β →
      Filter.map (fun ε : ℝ ↦ β * ε) (𝓝[>] (0 : ℝ)) ≤ 𝓝[>] (0 : ℝ) := fun {β} hβ ↦ by
    have hcont : Filter.Tendsto (fun ε : ℝ ↦ β * ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hc : Continuous (fun ε : ℝ ↦ β * ε) := continuous_const.mul continuous_id
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact mul_pos hβ hε
  refine le_antisymm (hle hα) ?_
  calc 𝓝[>] (0 : ℝ)
      = Filter.map (fun ε : ℝ ↦ α * (α⁻¹ * ε)) (𝓝[>] (0 : ℝ)) := by
          simp [mul_inv_cancel_left₀ hα.ne']
    _ = Filter.map (fun ε : ℝ ↦ α * ε)
          (Filter.map (fun ε : ℝ ↦ α⁻¹ * ε) (𝓝[>] (0 : ℝ))) := by rw [Filter.map_map]; rfl
    _ ≤ Filter.map (fun ε : ℝ ↦ α * ε) (𝓝[>] (0 : ℝ)) := Filter.map_mono (hle (inv_pos.mpr hα))

private lemma enorm_limUnder_const_mul_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (F : ℝ → ℂ) :
    ‖limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ u * F ε)‖ₑ = ‖limUnder (𝓝[>] (0 : ℝ)) F‖ₑ := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; exact zero_ne_one hu
  have hu_enorm : ‖u‖ₑ = 1 := by rw [← ofReal_norm, hu, ENNReal.ofReal_one]
  by_cases h : ∃ L : ℂ, Filter.Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 L)
  · rcases h with ⟨L, hL⟩
    rw [(hL.const_mul u).limUnder_eq, hL.limUnder_eq, eNorm_mul, hu_enorm, one_mul]
  · have h' : ¬ ∃ L' : ℂ, Filter.Tendsto (fun ε ↦ u * F ε) (𝓝[>] (0 : ℝ)) (𝓝 L') := by
      rintro ⟨L', hL'⟩
      exact h ⟨u⁻¹ * L', by simpa [inv_mul_cancel_left₀ hu_ne] using hL'.const_mul u⁻¹⟩
    have hEq : limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ u * F ε) = limUnder (𝓝[>] (0 : ℝ)) F := by
      change Classical.epsilon
          (fun z : ℂ ↦ Filter.Tendsto (fun ε ↦ u * F ε) (𝓝[>] (0 : ℝ)) (𝓝 z)) =
        Classical.epsilon (fun z : ℂ ↦ Filter.Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 z))
      congr 1; ext z
      exact iff_of_false (fun hz ↦ h' ⟨z, hz⟩) (fun hz ↦ h ⟨z, hz⟩)
    rw [hEq]

/-- The bilinear Hardy--Littlewood maximal operator
$$\mathcal{M}(f, g)(x) := \sup_{r > 0} \frac{1}{2 r} \int_{-r}^r |f(x - t)|\,|g(x + t)|\,dt.$$ -/
noncomputable def bilinearMaximalOp (f g : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ // 0 < r},
    ENNReal.ofReal ((2 * r.1)⁻¹) * ∫⁻ t in Set.Icc (-r.1) r.1, ‖f (x - t)‖ₑ * ‖g (x + t)‖ₑ

lemma bilinearMaximalOp_def (f g : ℝ → ℂ) (x : ℝ) :
    bilinearMaximalOp f g x =
      ⨆ r : {r : ℝ // 0 < r},
        ENNReal.ofReal ((2 * r.1)⁻¹) *
          ∫⁻ t in Set.Icc (-r.1) r.1, ‖f (x - t)‖ₑ * ‖g (x + t)‖ₑ := by rfl

@[simp] lemma bilinearMaximalOp_zero_left (g : ℝ → ℂ) (x : ℝ) :
    bilinearMaximalOp 0 g x = 0 := by
  simp [bilinearMaximalOp_def]

@[simp] lemma bilinearMaximalOp_zero_right (f : ℝ → ℂ) (x : ℝ) :
    bilinearMaximalOp f 0 x = 0 := by
  simp [bilinearMaximalOp_def]

theorem bilinearMaximalOp_smul_left (c : ℂ) (f g : ℝ → ℂ) (x : ℝ) :
    bilinearMaximalOp (c • f) g x = ‖c‖ₑ * bilinearMaximalOp f g x := by
  rw [bilinearMaximalOp_def, bilinearMaximalOp_def, ENNReal.mul_iSup]
  refine iSup_congr fun r ↦ ?_
  have hfun : (fun t : ℝ ↦ ‖(c • f) (x - t)‖ₑ * ‖g (x + t)‖ₑ) =
      (fun t : ℝ ↦ ‖c‖ₑ * (‖f (x - t)‖ₑ * ‖g (x + t)‖ₑ)) := by
    ext t; simp [mul_assoc]
  rw [hfun, lintegral_const_mul' ‖c‖ₑ _ eNorm_ne_top]
  ring

theorem bilinearMaximalOp_smul_right (c : ℂ) (f g : ℝ → ℂ) (x : ℝ) :
    bilinearMaximalOp f (c • g) x = ‖c‖ₑ * bilinearMaximalOp f g x := by
  rw [bilinearMaximalOp_def, bilinearMaximalOp_def, ENNReal.mul_iSup]
  refine iSup_congr fun r ↦ ?_
  have hfun : (fun t : ℝ ↦ ‖f (x - t)‖ₑ * ‖(c • g) (x + t)‖ₑ) =
      (fun t : ℝ ↦ ‖c‖ₑ * (‖f (x - t)‖ₑ * ‖g (x + t)‖ₑ)) := by
    ext t; simp [mul_left_comm]
  rw [hfun, lintegral_const_mul' ‖c‖ₑ _ eNorm_ne_top]
  ring

theorem bilinearMaximalOp_mono {f₁ f₂ g₁ g₂ : ℝ → ℂ} {x : ℝ}
    (hf : ∀ y, ‖f₁ y‖ₑ ≤ ‖f₂ y‖ₑ) (hg : ∀ y, ‖g₁ y‖ₑ ≤ ‖g₂ y‖ₑ) :
    bilinearMaximalOp f₁ g₁ x ≤ bilinearMaximalOp f₂ g₂ x := by
  rw [bilinearMaximalOp_def, bilinearMaximalOp_def]
  refine iSup_mono fun r ↦ ?_
  gcongr with t
  · exact hf _
  · exact hg _

/-- Translation commutes with the bilinear maximal operator. -/
theorem bilinearMaximalOp_translateOp (b : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    bilinearMaximalOp (translateOp b f) (translateOp b g) x = bilinearMaximalOp f g (x - b) := by
  rw [bilinearMaximalOp_def, bilinearMaximalOp_def]
  refine iSup_congr fun r ↦ ?_
  congr 1
  refine setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  simp only [translateOp_apply]
  rw [show x - t - b = x - b - t by ring, show x + t - b = x - b + t by ring]

/-- Dilation commutes with the bilinear maximal operator for every $\alpha > 0$. -/
theorem bilinearMaximalOp_dilateOp {α : ℝ} (hα : 0 < α) (f g : ℝ → ℂ) (x : ℝ) :
    bilinearMaximalOp (dilateOp α f) (dilateOp α g) x = bilinearMaximalOp f g (α * x) := by
  rw [bilinearMaximalOp_def, bilinearMaximalOp_def]
  let e : {r : ℝ // 0 < r} ≃ {r : ℝ // 0 < r} :=
    { toFun := fun r ↦ ⟨α * r.1, mul_pos hα r.2⟩
      invFun := fun r ↦ ⟨α⁻¹ * r.1, mul_pos (inv_pos.mpr hα) r.2⟩
      left_inv := fun r ↦ Subtype.ext (inv_mul_cancel_left₀ hα.ne' r.1)
      right_inv := fun r ↦ Subtype.ext (mul_inv_cancel_left₀ hα.ne' r.1) }
  have hEq : (fun r : {r : ℝ // 0 < r} ↦
        ENNReal.ofReal ((2 * r.1)⁻¹) *
          ∫⁻ t in Set.Icc (-r.1) r.1, ‖dilateOp α f (x - t)‖ₑ * ‖dilateOp α g (x + t)‖ₑ) =
      (fun r : {r : ℝ // 0 < r} ↦
        ENNReal.ofReal ((2 * r.1)⁻¹) *
          ∫⁻ t in Set.Icc (-r.1) r.1, ‖f (α * x - t)‖ₑ * ‖g (α * x + t)‖ₑ) ∘ e := by
    ext r
    simp only [Function.comp_apply, e]
    let H : ℝ → ℝ≥0∞ := (Set.Icc (-(α * r.1)) (α * r.1)).indicator
      (fun u ↦ ‖f (α * x - u)‖ₑ * ‖g (α * x + u)‖ₑ)
    have hcomp : ∫⁻ t : ℝ, H (α * t) = ENNReal.ofReal α⁻¹ * ∫⁻ u : ℝ, H u :=
      lintegral_comp_mul_left_real H hα
    have hpt : (fun t : ℝ ↦ (Set.Icc (-r.1) r.1).indicator
        (fun t ↦ ‖dilateOp α f (x - t)‖ₑ * ‖dilateOp α g (x + t)‖ₑ) t) = fun t ↦ H (α * t) := by
      ext t
      have hmem : α * t ∈ Set.Icc (-(α * r.1)) (α * r.1) ↔ t ∈ Set.Icc (-r.1) r.1 := by
        simp only [Set.mem_Icc, ← mul_neg]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨le_of_mul_le_mul_left h1 hα, le_of_mul_le_mul_left h2 hα⟩,
          fun ⟨h1, h2⟩ ↦ ⟨mul_le_mul_of_nonneg_left h1 hα.le, mul_le_mul_of_nonneg_left h2 hα.le⟩⟩
      by_cases ht : t ∈ Set.Icc (-r.1) r.1
      · have ht' : α * t ∈ Set.Icc (-(α * r.1)) (α * r.1) := hmem.mpr ht
        simp only [H, Set.indicator_of_mem ht, Set.indicator_of_mem ht', dilateOp_apply]
        rw [show α * (x - t) = α * x - α * t by ring, show α * (x + t) = α * x + α * t by ring]
      · have ht' : α * t ∉ Set.Icc (-(α * r.1)) (α * r.1) := fun h ↦ ht (hmem.mp h)
        simp only [H, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht']
    rw [← lintegral_indicator measurableSet_Icc, hpt, hcomp, ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith [r.2] : (0 : ℝ) ≤ 2 * r.1)),
      ← mul_inv, show 2 * r.1 * α = 2 * (α * r.1) by ring,
      lintegral_indicator measurableSet_Icc]
    rfl
  rw [hEq]
  exact e.iSup_comp (g := fun r : {r : ℝ // 0 < r} ↦
    ENNReal.ofReal ((2 * r.1)⁻¹) *
      ∫⁻ t in Set.Icc (-r.1) r.1, ‖f (α * x - t)‖ₑ * ‖g (α * x + t)‖ₑ)

/-- Polynomial modulation invariance of the bilinear maximal operator for arbitrary degrees and
frequencies. -/
theorem bilinearMaximalOp_genModulateOp (j k : ℕ) (b c : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    bilinearMaximalOp (genModulateOp j b f) (genModulateOp k c g) x =
      bilinearMaximalOp f g x := by
  simp only [bilinearMaximalOp_def, enorm_genModulateOp]

/-- Linear modulation invariance of the bilinear maximal operator. -/
theorem bilinearMaximalOp_modulateOp (b c : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    bilinearMaximalOp (modulateOp b f) (modulateOp c g) x = bilinearMaximalOp f g x := by
  simp only [bilinearMaximalOp_def, enorm_modulateOp]

/-- Pointwise $L^\infty \times L^\infty \to L^\infty$ bound for the bilinear maximal operator. -/
theorem bilinearMaximalOp_le_mul_of_bounded {f g : ℝ → ℂ} {Cf Cg : ℝ≥0∞}
    (hf : ∀ y, ‖f y‖ₑ ≤ Cf) (hg : ∀ y, ‖g y‖ₑ ≤ Cg) (x : ℝ) :
    bilinearMaximalOp f g x ≤ Cf * Cg := by
  rw [bilinearMaximalOp_def]
  refine iSup_le fun r ↦ ?_
  have hr2 : 0 < 2 * r.1 := mul_pos two_pos r.2
  calc ENNReal.ofReal ((2 * r.1)⁻¹) *
        ∫⁻ t in Set.Icc (-r.1) r.1, ‖f (x - t)‖ₑ * ‖g (x + t)‖ₑ
      ≤ ENNReal.ofReal ((2 * r.1)⁻¹) * ∫⁻ _ in Set.Icc (-r.1) r.1, (Cf * Cg) := by
        gcongr with t
        · exact hf _
        · exact hg _
    _ = ENNReal.ofReal ((2 * r.1)⁻¹) * ((Cf * Cg) * volume (Set.Icc (-r.1) r.1)) := by
        rw [setLIntegral_const]
    _ = (ENNReal.ofReal ((2 * r.1)⁻¹) * ENNReal.ofReal (2 * r.1)) * (Cf * Cg) := by
        rw [Real.volume_Icc, sub_neg_eq_add, ← two_mul]; ring
    _ = Cf * Cg := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr2.le), inv_mul_cancel₀ hr2.ne',
          ENNReal.ofReal_one, one_mul]

/-- The maximally truncated bilinear Hilbert transform with cutoff profile
$\theta : \mathbb{R} \to \mathbb{R}$:
$$\mathcal{H}^*_\theta(f, g)(x) := \sup_{r > 0}
  \left| \mathrm{p.v.} \int_{\mathbb{R}} f(x - t)\,g(x + t)\,\theta(t / r)\,\frac{dt}{t} \right|.$$
-/
noncomputable def maxTruncatedBHT (θ : ℝ → ℝ) (f g : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ // 0 < r},
    ‖limUnder (𝓝[>] (0 : ℝ))
      (fun ε ↦ ∫ t in {t : ℝ | ε < |t|},
        f (x - t) * g (x + t) * (θ (t / r.1) : ℂ) / (t : ℂ))‖ₑ

lemma maxTruncatedBHT_def (θ : ℝ → ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    maxTruncatedBHT θ f g x =
      ⨆ r : {r : ℝ // 0 < r},
        ‖limUnder (𝓝[>] (0 : ℝ))
          (fun ε ↦ ∫ t in {t : ℝ | ε < |t|},
            f (x - t) * g (x + t) * (θ (t / r.1) : ℂ) / (t : ℂ))‖ₑ := by rfl

@[simp] lemma maxTruncatedBHT_zero_left (θ : ℝ → ℝ) (g : ℝ → ℂ) (x : ℝ) :
    maxTruncatedBHT θ 0 g x = 0 := by
  simp [maxTruncatedBHT_def, tendsto_const_nhds.limUnder_eq]

@[simp] lemma maxTruncatedBHT_zero_right (θ : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) :
    maxTruncatedBHT θ f 0 x = 0 := by
  simp [maxTruncatedBHT_def, tendsto_const_nhds.limUnder_eq]

/-- Translation commutes with the maximally truncated bilinear Hilbert transform. -/
theorem maxTruncatedBHT_translateOp (θ : ℝ → ℝ) (b : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    maxTruncatedBHT θ (translateOp b f) (translateOp b g) x =
      maxTruncatedBHT θ f g (x - b) := by
  rw [maxTruncatedBHT_def, maxTruncatedBHT_def]
  refine iSup_congr fun r ↦ ?_
  congr 2 with ε
  congr 1 with t
  simp only [translateOp_apply]
  rw [show x - t - b = x - b - t by ring, show x + t - b = x - b + t by ring]

/-- Dilation commutes with the maximally truncated bilinear Hilbert transform for every
$\alpha > 0$. -/
theorem maxTruncatedBHT_dilateOp (θ : ℝ → ℝ) {α : ℝ} (hα : 0 < α) (f g : ℝ → ℂ) (x : ℝ) :
    maxTruncatedBHT θ (dilateOp α f) (dilateOp α g) x =
      maxTruncatedBHT θ f g (α * x) := by
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  rw [maxTruncatedBHT_def, maxTruncatedBHT_def]
  let e : {r : ℝ // 0 < r} ≃ {r : ℝ // 0 < r} :=
    { toFun := fun r ↦ ⟨α * r.1, mul_pos hα r.2⟩
      invFun := fun r ↦ ⟨α⁻¹ * r.1, mul_pos (inv_pos.mpr hα) r.2⟩
      left_inv := fun r ↦ Subtype.ext (inv_mul_cancel_left₀ hα.ne' r.1)
      right_inv := fun r ↦ Subtype.ext (mul_inv_cancel_left₀ hα.ne' r.1) }
  have htrunc : ∀ (r : {r : ℝ // 0 < r}) (ε : ℝ),
      ∫ t in {t : ℝ | ε < |t|},
          dilateOp α f (x - t) * dilateOp α g (x + t) * (θ (t / r.1) : ℂ) / (t : ℂ) =
        ∫ u in {u : ℝ | α * ε < |u|},
          f (α * x - u) * g (α * x + u) * (θ (u / (α * r.1)) : ℂ) / (u : ℂ) := by
    intro r ε
    rw [← integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable),
      ← integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable)]
    let G : ℝ → ℂ := Set.indicator {u : ℝ | α * ε < |u|}
      (fun u ↦ f (α * x - u) * g (α * x + u) * (θ (u / (α * r.1)) : ℂ) / (u : ℂ))
    have hcomp : ∫ t : ℝ, G (α * t) = (α : ℂ)⁻¹ * ∫ u : ℝ, G u := by
      rw [Measure.integral_comp_mul_left G α]; simp [abs_of_pos hα, Complex.real_smul]
    have hpt : ∀ t : ℝ, G (α * t) = (α : ℂ)⁻¹ *
        Set.indicator {t : ℝ | ε < |t|}
          (fun t ↦ dilateOp α f (x - t) * dilateOp α g (x + t) *
            (θ (t / r.1) : ℂ) / (t : ℂ)) t := by
      intro t
      have hmem : α * ε < |α * t| ↔ ε < |t| := by
        rw [abs_mul, abs_of_pos hα, mul_lt_mul_iff_right₀ hα]
      by_cases ht : ε < |t|
      · have ht' : α * ε < |α * t| := hmem.mpr ht
        simp only [G, Set.indicator, Set.mem_ofPred_eq, ht', ht, ↓reduceIte, dilateOp_apply]
        rw [mul_div_mul_left t r.1 hα.ne',
          show α * x - α * t = α * (x - t) by ring,
          show α * x + α * t = α * (x + t) by ring]
        push_cast
        field_simp [hα_ne]
      · have ht' : ¬ α * ε < |α * t| := fun h ↦ ht (hmem.mp h)
        simp only [G, Set.indicator, Set.mem_ofPred_eq, ht', ht, ↓reduceIte, mul_zero]
    have hEq : (α : ℂ)⁻¹ * ∫ t : ℝ, Set.indicator {t : ℝ | ε < |t|}
        (fun t ↦ dilateOp α f (x - t) * dilateOp α g (x + t) *
          (θ (t / r.1) : ℂ) / (t : ℂ)) t =
        (α : ℂ)⁻¹ * ∫ u : ℝ, G u := by
      rw [← integral_const_mul, ← hcomp]; congr 1 with t; exact (hpt t).symm
    exact mul_left_cancel₀ (inv_ne_zero hα_ne) hEq
  have hEq : (fun r : {r : ℝ // 0 < r} ↦
        ‖limUnder (𝓝[>] (0 : ℝ))
          (fun ε ↦ ∫ t in {t : ℝ | ε < |t|},
            dilateOp α f (x - t) * dilateOp α g (x + t) * (θ (t / r.1) : ℂ) / (t : ℂ))‖ₑ) =
      (fun r : {r : ℝ // 0 < r} ↦
        ‖limUnder (𝓝[>] (0 : ℝ))
          (fun ε ↦ ∫ t in {t : ℝ | ε < |t|},
            f (α * x - t) * g (α * x + t) * (θ (t / r.1) : ℂ) / (t : ℂ))‖ₑ) ∘ e := by
    ext r
    simp only [Function.comp_apply, e]
    congr 1
    have hfun : (fun ε : ℝ ↦ ∫ t in {t : ℝ | ε < |t|},
        dilateOp α f (x - t) * dilateOp α g (x + t) * (θ (t / r.1) : ℂ) / (t : ℂ)) =
        (fun ε : ℝ ↦ ∫ u in {u : ℝ | α * ε < |u|},
          f (α * x - u) * g (α * x + u) * (θ (u / (α * r.1)) : ℂ) / (u : ℂ)) :=
      funext (htrunc r)
    rw [hfun]
    change Filter.lim (Filter.map ((fun δ ↦ ∫ u in {u : ℝ | δ < |u|},
        f (α * x - u) * g (α * x + u) * (θ (u / (α * r.1)) : ℂ) / (u : ℂ)) ∘
        (fun ε ↦ α * ε)) (𝓝[>] (0 : ℝ))) = _
    rw [← Filter.map_map, map_mul_nhdsWithin_Ioi_zero hα]; rfl
  rw [hEq]
  exact e.iSup_comp (g := fun r : {r : ℝ // 0 < r} ↦
    ‖limUnder (𝓝[>] (0 : ℝ))
      (fun ε ↦ ∫ t in {t : ℝ | ε < |t|},
        f (α * x - t) * g (α * x + t) * (θ (t / r.1) : ℂ) / (t : ℂ))‖ₑ)

/-- Equal linear modulation invariance of the maximally truncated bilinear Hilbert transform. -/
theorem maxTruncatedBHT_modulateOp (θ : ℝ → ℝ) (c : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    maxTruncatedBHT θ (modulateOp c f) (modulateOp c g) x = maxTruncatedBHT θ f g x := by
  rw [maxTruncatedBHT_def, maxTruncatedBHT_def]
  refine iSup_congr fun r ↦ ?_
  have htrunc : ∀ ε : ℝ,
      ∫ t in {t : ℝ | ε < |t|},
          modulateOp c f (x - t) * modulateOp c g (x + t) * (θ (t / r.1) : ℂ) / (t : ℂ) =
        ePhase (2 * c * x) *
          ∫ t in {t : ℝ | ε < |t|},
            f (x - t) * g (x + t) * (θ (t / r.1) : ℂ) / (t : ℂ) := by
    intro ε
    rw [← integral_const_mul]
    congr 1 with t
    simp only [modulateOp_apply]
    have hphase : ePhase (c * (x - t)) * ePhase (c * (x + t)) = ePhase (2 * c * x) := by
      rw [← ePhase_add]; congr 1; ring
    calc ePhase (c * (x - t)) * f (x - t) * (ePhase (c * (x + t)) * g (x + t)) *
          (θ (t / r.1) : ℂ) / (t : ℂ)
        = (ePhase (c * (x - t)) * ePhase (c * (x + t))) *
            (f (x - t) * g (x + t) * (θ (t / r.1) : ℂ) / (t : ℂ)) := by ring
      _ = ePhase (2 * c * x) * (f (x - t) * g (x + t) * (θ (t / r.1) : ℂ) / (t : ℂ)) := by
          rw [hphase]
  have hfun : (fun ε : ℝ ↦ ∫ t in {t : ℝ | ε < |t|},
      modulateOp c f (x - t) * modulateOp c g (x + t) * (θ (t / r.1) : ℂ) / (t : ℂ)) =
      (fun ε : ℝ ↦ ePhase (2 * c * x) *
        ∫ t in {t : ℝ | ε < |t|}, f (x - t) * g (x + t) * (θ (t / r.1) : ℂ) / (t : ℂ)) :=
    funext htrunc
  rw [hfun]
  exact enorm_limUnder_const_mul_of_norm_eq_one (norm_ePhase (2 * c * x)) _

end MaximalOperators

/-! ### Polynomial bilinear Hilbert--Carleson general modulation invariance -/

section PolynomialModulationInvariance

/-- General polynomial modulation invariance of the degree-$d$ polynomial bilinear
Hilbert--Carleson operator: for any degrees $j, k \le d$ and coefficients $b, c \in \mathbb{R}$,
applying $M_b^{(j)}$ to $f$ and $M_c^{(k)}$ to $g$ leaves
$\mathcal{B}\mathcal{C}_{\mathrm{poly}, d}$ pointwise invariant. -/
theorem bilinearHilbertCarlesonPoly_genModulateOp (d j k : ℕ) (hj : j ≤ d) (hk : k ≤ d)
    (b c : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    bilinearHilbertCarlesonPoly d (genModulateOp j b f) (genModulateOp k c g) x =
      bilinearHilbertCarlesonPoly d f g x := by
  let Q : Polynomial ℝ :=
    Polynomial.C b * (Polynomial.C x - Polynomial.X) ^ j +
      Polynomial.C c * (Polynomial.C x + Polynomial.X) ^ k
  have hdeg_sub : (Polynomial.C x - Polynomial.X).natDegree ≤ 1 := by
    calc (Polynomial.C x - Polynomial.X).natDegree
        ≤ max (Polynomial.C x).natDegree Polynomial.X.natDegree := Polynomial.natDegree_sub_le _ _
      _ ≤ 1 := by simp [Polynomial.natDegree_C, Polynomial.natDegree_X]
  have hdeg_add : (Polynomial.C x + Polynomial.X).natDegree ≤ 1 := by
    calc (Polynomial.C x + Polynomial.X).natDegree
        ≤ max (Polynomial.C x).natDegree Polynomial.X.natDegree := Polynomial.natDegree_add_le _ _
      _ ≤ 1 := by simp [Polynomial.natDegree_C, Polynomial.natDegree_X]
  have hQ : Q.natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · calc (Polynomial.C b * (Polynomial.C x - Polynomial.X) ^ j).natDegree
          ≤ ((Polynomial.C x - Polynomial.X) ^ j).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ ≤ j * (Polynomial.C x - Polynomial.X).natDegree := Polynomial.natDegree_pow_le
        _ ≤ j * 1 := Nat.mul_le_mul_left j hdeg_sub
        _ ≤ d := by simpa using hj
    · calc (Polynomial.C c * (Polynomial.C x + Polynomial.X) ^ k).natDegree
          ≤ ((Polynomial.C x + Polynomial.X) ^ k).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ ≤ k * (Polynomial.C x + Polynomial.X).natDegree := Polynomial.natDegree_pow_le
        _ ≤ k * 1 := Nat.mul_le_mul_left k hdeg_add
        _ ≤ d := by simpa using hk
  let e : {P : Polynomial ℝ // P.natDegree ≤ d} ≃ {P : Polynomial ℝ // P.natDegree ≤ d} :=
    { toFun := fun P ↦ ⟨P.1 + Q, le_trans (Polynomial.natDegree_add_le P.1 Q) (max_le P.2 hQ)⟩
      invFun := fun P ↦ ⟨P.1 - Q, le_trans (Polynomial.natDegree_sub_le P.1 Q) (max_le P.2 hQ)⟩
      left_inv := fun P ↦ Subtype.ext (add_sub_cancel_right P.1 Q)
      right_inv := fun P ↦ Subtype.ext (sub_add_cancel P.1 Q) }
  rw [bilinearHilbertCarlesonPoly_def, bilinearHilbertCarlesonPoly_def]
  have hEq : (fun P : {P : Polynomial ℝ // P.natDegree ≤ d} ↦
        ‖modBhtOp (fun t ↦ P.1.eval t) (genModulateOp j b f) (genModulateOp k c g) x‖ₑ) =
      (fun P : {P : Polynomial ℝ // P.natDegree ≤ d} ↦
        ‖modBhtOp (fun t ↦ P.1.eval t) f g x‖ₑ) ∘ e := by
    ext P
    simp only [Function.comp_apply, e]
    congr 1
    rw [modBhtOp_def, modBhtOp_def]
    congr 1 with ε
    rw [modBhtTruncated_def, modBhtTruncated_def]
    congr 1 with t
    simp only [modBhtIntegrand_def, genModulateOp_apply]
    have hphase :
        ePhase (b * (x - t) ^ j) * ePhase (c * (x + t) ^ k) * ePhase (P.1.eval t) =
          ePhase ((P.1 + Q).eval t) := by
      rw [← ePhase_add, ← ePhase_add]
      congr 1
      simp [Q]
      ring
    calc ePhase (b * (x - t) ^ j) * f (x - t) * (ePhase (c * (x + t) ^ k) * g (x + t)) *
          ePhase (P.1.eval t) / (t : ℂ)
        = f (x - t) * g (x + t) *
            (ePhase (b * (x - t) ^ j) * ePhase (c * (x + t) ^ k) * ePhase (P.1.eval t)) /
            (t : ℂ) := by ring
      _ = f (x - t) * g (x + t) * ePhase ((P.1 + Q).eval t) / (t : ℂ) := by rw [hphase]
  rw [hEq]
  exact e.iSup_comp (g := fun P : {P : Polynomial ℝ // P.natDegree ≤ d} ↦
    ‖modBhtOp (fun t ↦ P.1.eval t) f g x‖ₑ)

end PolynomialModulationInvariance

/-! ### Linearized low- and high-oscillatory scale operators and pointwise domination -/

section OscillatoryScaleOperators

/-- The linearized low-oscillation bilinear Hilbert--Carleson operator with joint cutoff
$\chi(\Lambda(x), t)$ and signed-power phase $\mathrm{signedPow}(\sigma, a, t)$. -/
noncomputable def bhcLowOscOp (sgn : Bool) (a : ℝ) (χ : ℝ → ℝ → ℝ) (Λ : ℝ → ℝ)
    (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦
    ∫ t in {t : ℝ | ε < |t|},
      f (x - t) * g (x + t) * ePhase (Λ x * signedPow sgn a t) * (χ (Λ x) t : ℂ) / (t : ℂ))

lemma bhcLowOscOp_def (sgn : Bool) (a : ℝ) (χ : ℝ → ℝ → ℝ) (Λ : ℝ → ℝ)
    (f g : ℝ → ℂ) (x : ℝ) :
    bhcLowOscOp sgn a χ Λ f g x =
      limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦
        ∫ t in {t : ℝ | ε < |t|},
          f (x - t) * g (x + t) * ePhase (Λ x * signedPow sgn a t) *
            (χ (Λ x) t : ℂ) / (t : ℂ)) := by rfl

@[simp] lemma bhcLowOscOp_zero_left (sgn : Bool) (a : ℝ) (χ : ℝ → ℝ → ℝ) (Λ : ℝ → ℝ)
    (g : ℝ → ℂ) (x : ℝ) : bhcLowOscOp sgn a χ Λ 0 g x = 0 := by
  simp [bhcLowOscOp_def, tendsto_const_nhds.limUnder_eq]

@[simp] lemma bhcLowOscOp_zero_right (sgn : Bool) (a : ℝ) (χ : ℝ → ℝ → ℝ) (Λ : ℝ → ℝ)
    (f : ℝ → ℂ) (x : ℝ) : bhcLowOscOp sgn a χ Λ f 0 x = 0 := by
  simp [bhcLowOscOp_def, tendsto_const_nhds.limUnder_eq]

/-- The linearized single-scale high-oscillatory bilinear Hilbert--Carleson operator at
oscillation level $m \in \mathbb{N}$ and spatial scale $k \in \mathbb{Z}$:
$$T_{m, k}(f, g)(x) := \tilde{\rho}\bigl(2^{-a(m - k)} \Lambda(x)\bigr)
  \int_{\mathbb{R}} f(x - t)\,g(x + t)\,e\bigl(\Lambda(x)\,\psi_{\sigma, a}(t)\bigr)\,
  \rho(2^{-k} t)\,\frac{dt}{t}.$$ -/
noncomputable def bhcOscScaleOp (sgn : Bool) (a : ℝ) (ρ ρTilde : ℝ → ℝ) (Λ : ℝ → ℝ)
    (m : ℕ) (k : ℤ) (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (ρTilde ((2 : ℝ) ^ (-(a * ((m : ℝ) - (k : ℝ)))) * Λ x) : ℂ) *
    ∫ t : ℝ,
      f (x - t) * g (x + t) * ePhase (Λ x * signedPow sgn a t) *
        (ρ ((2 : ℝ) ^ (-k) * t) : ℂ) / (t : ℂ)

lemma bhcOscScaleOp_def (sgn : Bool) (a : ℝ) (ρ ρTilde : ℝ → ℝ) (Λ : ℝ → ℝ)
    (m : ℕ) (k : ℤ) (f g : ℝ → ℂ) (x : ℝ) :
    bhcOscScaleOp sgn a ρ ρTilde Λ m k f g x =
      (ρTilde ((2 : ℝ) ^ (-(a * ((m : ℝ) - (k : ℝ)))) * Λ x) : ℂ) *
        ∫ t : ℝ,
          f (x - t) * g (x + t) * ePhase (Λ x * signedPow sgn a t) *
            (ρ ((2 : ℝ) ^ (-k) * t) : ℂ) / (t : ℂ) := by rfl

@[simp] lemma bhcOscScaleOp_zero_left (sgn : Bool) (a : ℝ) (ρ ρTilde : ℝ → ℝ) (Λ : ℝ → ℝ)
    (m : ℕ) (k : ℤ) (g : ℝ → ℂ) (x : ℝ) : bhcOscScaleOp sgn a ρ ρTilde Λ m k 0 g x = 0 := by
  simp [bhcOscScaleOp_def]

@[simp] lemma bhcOscScaleOp_zero_right (sgn : Bool) (a : ℝ) (ρ ρTilde : ℝ → ℝ) (Λ : ℝ → ℝ)
    (m : ℕ) (k : ℤ) (f : ℝ → ℂ) (x : ℝ) : bhcOscScaleOp sgn a ρ ρTilde Λ m k f 0 x = 0 := by
  simp [bhcOscScaleOp_def]

/-- Pointwise domination of each single-scale oscillatory operator `bhcOscScaleOp` by the
bilinear maximal operator `bilinearMaximalOp`. -/
theorem enorm_bhcOscScaleOp_le_bilinearMaximalOp (sgn : Bool) (a : ℝ) {ρ ρTilde : ℝ → ℝ}
    (hρ : IsAnnularBump (1 / 2) 2 ρ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u, ρ u ≤ M)
    (Λ : ℝ → ℝ) (m : ℕ) (k : ℤ) (f g : ℝ → ℂ) (x : ℝ) :
    ‖bhcOscScaleOp sgn a ρ ρTilde Λ m k f g x‖ₑ ≤
      ENNReal.ofReal
        (|ρTilde ((2 : ℝ) ^ (-(a * ((m : ℝ) - (k : ℝ)))) * Λ x)| * (8 * M)) *
        bilinearMaximalOp f g x := by
  rw [bhcOscScaleOp_def, eNorm_mul]
  let c : ℝ := ρTilde ((2 : ℝ) ^ (-(a * ((m : ℝ) - (k : ℝ)))) * Λ x)
  have hc_enorm : ‖(c : ℂ)‖ₑ = ENNReal.ofReal |c| := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
  let r : ℝ := (2 : ℝ) ^ (k + 1)
  have hr : 0 < r := zpow_pos (by norm_num) (k + 1)
  have h8M : 0 ≤ 8 * M := by positivity
  have hpt : ∀ t : ℝ,
      ‖f (x - t) * g (x + t) * ePhase (Λ x * signedPow sgn a t) *
          (ρ ((2 : ℝ) ^ (-k) * t) : ℂ) / (t : ℂ)‖ₑ ≤
        (Set.Icc (-r) r).indicator
          (fun t ↦ ENNReal.ofReal (8 * M * (2 * r)⁻¹) * (‖f (x - t)‖ₑ * ‖g (x + t)‖ₑ)) t := by
    intro t
    by_cases h0 : ρ ((2 : ℝ) ^ (-k) * t) = 0
    · rw [h0]
      simp
    · have hmem := hρ.support_subset h0
      simp only [Set.mem_ofPred_eq] at hmem
      have hpow_pos : 0 < (2 : ℝ) ^ (-k) := zpow_pos (by norm_num) (-k)
      rw [abs_mul, abs_of_pos hpow_pos] at hmem
      have ht_le : |t| ≤ r := by
        have := mul_le_mul_of_nonneg_left hmem.2 (zpow_pos (by norm_num : (0 : ℝ) < 2) k).le
        rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero,
          one_mul, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)] at this
        simpa [r, add_comm] using this
      have ht_ge : (2 : ℝ) ^ (k - 1) ≤ |t| := by
        have := mul_le_mul_of_nonneg_left hmem.1 (zpow_pos (by norm_num : (0 : ℝ) < 2) k).le
        rw [one_div, ← zpow_neg_one, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, one_mul,
          ← sub_eq_add_neg] at this
        exact this
      have hIcc : t ∈ Set.Icc (-r) r := abs_le.mp ht_le
      have hinv : |t|⁻¹ ≤ 8 * (2 * r)⁻¹ := by
        have hkm1_pos : 0 < (2 : ℝ) ^ (k - 1) := zpow_pos (by norm_num) (k - 1)
        have h1 : |t|⁻¹ ≤ ((2 : ℝ) ^ (k - 1))⁻¹ := inv_anti₀ hkm1_pos ht_ge
        have h2 : ((2 : ℝ) ^ (k - 1))⁻¹ = 8 * (2 * r)⁻¹ := by
          have hr2 : 2 * r = (2 : ℝ) ^ (k + 2) := by
            dsimp only [r]
            rw [mul_comm, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1; ring
          rw [hr2, ← zpow_neg, ← zpow_neg, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) by norm_num,
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; ring
        exact h2 ▸ h1
      have hfac : |ρ ((2 : ℝ) ^ (-k) * t) / t| ≤ 8 * M * (2 * r)⁻¹ := by
        rw [abs_div, abs_of_nonneg (hρ.nonneg _), div_eq_mul_inv]
        calc ρ ((2 : ℝ) ^ (-k) * t) * |t|⁻¹
            ≤ M * (8 * (2 * r)⁻¹) :=
              mul_le_mul (hM _) hinv (inv_nonneg.mpr (abs_nonneg t)) hM0
          _ = 8 * M * (2 * r)⁻¹ := by ring
      have hrew : f (x - t) * g (x + t) * ePhase (Λ x * signedPow sgn a t) *
            (ρ ((2 : ℝ) ^ (-k) * t) : ℂ) / (t : ℂ) =
          ((ρ ((2 : ℝ) ^ (-k) * t) / t : ℝ) : ℂ) *
            (f (x - t) * g (x + t) * ePhase (Λ x * signedPow sgn a t)) := by
        push_cast; ring
      rw [Set.indicator_of_mem hIcc, hrew, eNorm_mul, eNorm_mul, eNorm_mul, enorm_ePhase, mul_one,
        ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
      gcongr
  have hint : ‖∫ t : ℝ,
      f (x - t) * g (x + t) * ePhase (Λ x * signedPow sgn a t) *
        (ρ ((2 : ℝ) ^ (-k) * t) : ℂ) / (t : ℂ)‖ₑ ≤
      ENNReal.ofReal (8 * M) * bilinearMaximalOp f g x := by
    calc ‖∫ t : ℝ,
          f (x - t) * g (x + t) * ePhase (Λ x * signedPow sgn a t) *
            (ρ ((2 : ℝ) ^ (-k) * t) : ℂ) / (t : ℂ)‖ₑ
        ≤ ∫⁻ t : ℝ, ‖f (x - t) * g (x + t) * ePhase (Λ x * signedPow sgn a t) *
            (ρ ((2 : ℝ) ^ (-k) * t) : ℂ) / (t : ℂ)‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ t : ℝ, (Set.Icc (-r) r).indicator
            (fun t ↦ ENNReal.ofReal (8 * M * (2 * r)⁻¹) * (‖f (x - t)‖ₑ * ‖g (x + t)‖ₑ)) t :=
          lintegral_mono hpt
      _ = ∫⁻ t in Set.Icc (-r) r,
            ENNReal.ofReal (8 * M * (2 * r)⁻¹) * (‖f (x - t)‖ₑ * ‖g (x + t)‖ₑ) :=
          lintegral_indicator measurableSet_Icc _
      _ = ENNReal.ofReal (8 * M * (2 * r)⁻¹) *
            ∫⁻ t in Set.Icc (-r) r, ‖f (x - t)‖ₑ * ‖g (x + t)‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (8 * M) * (ENNReal.ofReal ((2 * r)⁻¹) *
            ∫⁻ t in Set.Icc (-r) r, ‖f (x - t)‖ₑ * ‖g (x + t)‖ₑ) := by
          rw [ENNReal.ofReal_mul h8M, mul_assoc]
      _ ≤ ENNReal.ofReal (8 * M) * bilinearMaximalOp f g x := by
          gcongr
          rw [bilinearMaximalOp_def]
          exact le_iSup (fun s : {s : ℝ // 0 < s} ↦
            ENNReal.ofReal ((2 * s.1)⁻¹) *
              ∫⁻ t in Set.Icc (-s.1) s.1, ‖f (x - t)‖ₑ * ‖g (x + t)‖ₑ) ⟨r, hr⟩
  calc ‖(c : ℂ)‖ₑ * ‖∫ t : ℝ,
        f (x - t) * g (x + t) * ePhase (Λ x * signedPow sgn a t) *
          (ρ ((2 : ℝ) ^ (-k) * t) : ℂ) / (t : ℂ)‖ₑ
      ≤ ENNReal.ofReal |c| * (ENNReal.ofReal (8 * M) * bilinearMaximalOp f g x) := by
        rw [hc_enorm]
        gcongr
    _ = ENNReal.ofReal (|c| * (8 * M)) * bilinearMaximalOp f g x := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg c)]

end OscillatoryScaleOperators

end MeasureTheory
