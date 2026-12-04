module

public import PaperLib.Analysis.Sobolev.Stratified.FractionalSpace
public import PaperLib.Analysis.Sobolev.Stratified.FractionalZero

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Fractional Rellich–Kondrachov Compactness on Stratified Carnot Groups

Establishes the fractional Rellich–Kondrachov compactness theorem, subcritical $L^r$ interpolation
compactness, and global weak-plus-local-strong-plus-almost-everywhere diagonal extraction for
bounded sequences in $W^{s,p}(G)$ on a stratified Carnot group $G$.

## Main declarations

- `PaperLib.CarnotGroup.FracSobolev.restrictToLpL`,
  `PaperLib.CarnotGroup.FracSobolev.restrictToLpL_ae`,
  `PaperLib.CarnotGroup.FracSobolev.norm_restrictToLpL_le`: continuous linear restriction
  $W^{s,p}(G) \to L^p(\Omega)$.
- `PaperLib.CarnotGroup.exists_piecewiseAvg_approx_restrictToLpL`: uniform finite-dimensional
  piecewise-average approximation in $L^p(\Omega)$ controlled by $r^s [u]_{s,p,G}$.
- `PaperLib.CarnotGroup.isTotallyBounded_restrict_toLp_of_bounded`,
  `PaperLib.CarnotGroup.exists_subseq_tendsto_eLpNorm_restrict_of_bounded`: fractional
  Rellich–Kondrachov total boundedness and sequential compactness in $L^p(\Omega)$ (and
  $L^r(\Omega)$ for $1 \le r \le p$) on bounded sets $\Omega \subseteq G$.
- `PaperLib.CarnotGroup.eLpNorm_le_rpow_mul_rpow_interpolation`,
  `PaperLib.CarnotGroup.tendsto_eLpNorm_restrict_of_tendsto_eLpNorm_p_of_bounded_q`,
  `PaperLib.CarnotGroup.exists_subseq_tendsto_eLpNorm_restrict_of_bounded_r`: Hölder interpolation
  and subcritical $L^r(\Omega)$ compactness for $1 \le r < q$ under uniform $L^q(\Omega)$ bounds.
- `PaperLib.CarnotGroup.exists_subseq_tendsto_ae_and_local_eLpNorm`: global subsequence extraction
  yielding simultaneous weak convergence in $W^{s,p}(G)$, strong convergence in $L^p(B)$ on every
  bounded set $B \subseteq G$, $\mu$-a.e. convergence on $G$, and $(\mu \times \mu)$-a.e.
  convergence of the Gagliardo difference quotient ($1 < p < \infty$, $s > 0$).
-/

public section

noncomputable section

namespace PaperLib.CarnotGroup

open _root_.CarnotGroup

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

private abbrev μG (G : Type*) [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] : Measure G :=
  HomogeneousGroup.haarMeasure G

private abbrev μR {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] (Ω : Set G) : Measure G :=
  (HomogeneousGroup.haarMeasure G).restrict Ω

/-! ### 1. Restriction Map and Bounded-Set Helpers -/

section RestrictionAndBounds

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- Continuous linear restriction `W^{s,p}(G) →L[ℝ] Lᵖ(Ω)`. -/
def FracSobolev.restrictToLpL {N : G → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} (Ω : Set G) :
    FracSobolev G N Set.univ p s →L[ℝ] Lp ℝ p ((HomogeneousGroup.haarMeasure G).restrict Ω) :=
  (Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using
      Measure.restrict_mono (μ := HomogeneousGroup.haarMeasure G) (subset_univ Ω) le_rfl)).comp
    FracSobolev.toLpL

/-- The `Lᵖ(Ω)` restriction agrees a.e. on `Ω` with `u.toLp`. -/
theorem FracSobolev.restrictToLpL_ae {N : G → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} (Ω : Set G)
    (u : FracSobolev G N Set.univ p s) :
    (FracSobolev.restrictToLpL Ω u : G → ℝ) =ᵐ[(HomogeneousGroup.haarMeasure G).restrict Ω]
      u.toLp := by
  rw [FracSobolev.restrictToLpL, ContinuousLinearMap.comp_apply, FracSobolev.toLpL_apply]
  exact Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := p) (c := 1) (by simp)
    (by simpa only [one_smul] using
      Measure.restrict_mono (μ := HomogeneousGroup.haarMeasure G) (subset_univ Ω) le_rfl)
    u.toLp

/-- Restriction to `Ω` is non-expansive from `Lᵖ(G)` to `Lᵖ(Ω)`. -/
theorem FracSobolev.norm_restrictToLpL_le {N : G → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
    (Ω : Set G) (u : FracSobolev G N Set.univ p s) :
    ‖FracSobolev.restrictToLpL Ω u‖ ≤ ‖u.toLp‖ := by
  have hle : (HomogeneousGroup.haarMeasure G).restrict Ω ≤
      (1 : ℝ≥0∞) • (HomogeneousGroup.haarMeasure G).restrict Set.univ := by
    simpa only [one_smul] using
      Measure.restrict_mono (μ := HomogeneousGroup.haarMeasure G) (subset_univ Ω) le_rfl
  rw [FracSobolev.restrictToLpL, ContinuousLinearMap.comp_apply, FracSobolev.toLpL_apply]
  have hop : ‖Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := p) (c := 1) (by simp) hle‖ ≤ 1 := by
    simpa only [ENNReal.toReal_one, Real.one_rpow] using
      Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := p) (c := 1) (by simp) hle
  simpa only [one_mul] using
    (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := p) (c := 1) (by simp) hle).le_of_opNorm_le hop u.toLp

private lemma isBounded_subset_quasiBall (N : G → ℝ) [hN : HomogeneousGroup.IsQuasiNorm N]
    {Ω : Set G} (hΩ : Bornology.IsBounded Ω) :
    ∃ R : ℝ, 0 < R ∧ Ω ⊆ HomogeneousGroup.quasiBall N 1 R := by
  obtain ⟨R₀, hR₀⟩ := hΩ.subset_closedBall (1 : G)
  obtain ⟨_, c₂, _, hc₂, hNle⟩ := exists_biLipschitz_of_isQuasiNorm (G := G) N
  refine ⟨c₂ * max R₀ 0 + 1, by positivity, fun x hx ↦ ?_⟩
  rw [HomogeneousGroup.mem_quasiBall_iff, inv_one, one_mul]
  have hx' : dist 1 x ≤ R₀ := by simpa [mem_closedBall, dist_comm] using hR₀ hx
  calc N x ≤ c₂ * homNorm x := (hNle x).2
    _ = c₂ * dist 1 x := by rw [homNorm_def]
    _ ≤ c₂ * max R₀ 0 := mul_le_mul_of_nonneg_left (hx'.trans (le_max_left _ _)) hc₂.le
    _ < c₂ * max R₀ 0 + 1 := lt_add_one _

private lemma isBounded_quasiBall (N : G → ℝ) [hN : HomogeneousGroup.IsQuasiNorm N]
    (x₀ : G) (R : ℝ) : Bornology.IsBounded (HomogeneousGroup.quasiBall N x₀ R) := by
  obtain ⟨c₁, _, hc₁, _, hNge⟩ := exists_biLipschitz_of_isQuasiNorm (G := G) N
  refine Metric.isBounded_iff_subset_closedBall x₀ |>.2 ⟨max R 0 / c₁, fun y hy ↦ ?_⟩
  rw [mem_closedBall, dist_comm, dist_eq_homNorm]
  rw [HomogeneousGroup.mem_quasiBall_iff] at hy
  have h1 : c₁ * homNorm (x₀⁻¹ * y) ≤ max R 0 :=
    ((hNge (x₀⁻¹ * y)).1.trans hy.le).trans (le_max_left _ _)
  exact (le_div_iff₀ hc₁).2 (by simpa only [mul_comm] using h1)

private lemma haarMeasure_lt_top_of_isBounded {Ω : Set G} (hΩ : Bornology.IsBounded Ω) :
    HomogeneousGroup.haarMeasure G Ω < ⊤ := by
  obtain ⟨R, _, hsub⟩ := isBounded_subset_quasiBall (G := G) homNorm hΩ
  refine (measure_mono (hsub.trans fun x hx ↦ ?_)).trans_lt
    (HomogeneousGroup.IsQuasiNorm.isCompact_closedBall (N := (homNorm : G → ℝ)) R).measure_lt_top
  rw [HomogeneousGroup.mem_quasiBall_iff, inv_one, one_mul] at hx
  exact hx.le

private lemma isFiniteMeasure_restrict_of_isBounded {Ω : Set G} (hΩ : Bornology.IsBounded Ω) :
    IsFiniteMeasure (μR Ω) :=
  ⟨by rw [μR, Measure.restrict_apply_univ]; exact haarMeasure_lt_top_of_isBounded hΩ⟩

private lemma haarMeasure_quasiBall_pos (N : G → ℝ) [hN : HomogeneousGroup.IsQuasiNorm N]
    (x : G) {r : ℝ} (hr : 0 < r) :
    0 < HomogeneousGroup.haarMeasure G (HomogeneousGroup.quasiBall N x r) := by
  rw [HomogeneousGroup.haarMeasure_quasiBall N x hr]
  exact ENNReal.mul_pos
    (ENNReal.ofReal_pos.2 (div_pos (Real.rpow_pos_of_pos hr _)
      (HomogeneousGroup.homDim_pos (G := G)))).ne'
    (HomogeneousGroup.unitSphereMeasure_pos N).ne'

private lemma haarMeasure_quasiBall_ne_top (N : G → ℝ) [hN : HomogeneousGroup.IsQuasiNorm N]
    (x : G) {r : ℝ} (hr : 0 < r) :
    HomogeneousGroup.haarMeasure G (HomogeneousGroup.quasiBall N x r) ≠ ⊤ := by
  rw [HomogeneousGroup.haarMeasure_quasiBall N x hr]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

private lemma coeFn_finset_sum_lp {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    {p : ℝ≥0∞} (s : Finset ι) (f : ι → Lp ℝ p ν) :
    ((∑ i ∈ s, f i : Lp ℝ p ν) : α → ℝ) =ᵐ[ν] fun x ↦ ∑ i ∈ s, (f i : α → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      filter_upwards [Lp.coeFn_zero ℝ p ν] with x hx
      simpa using hx
  | insert a s ha ih =>
      filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hih
      rw [Finset.sum_insert ha, hadd, Pi.add_apply, hih, Finset.sum_insert ha]

private lemma lintegral_finset_sum_aem {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) ν) :
    ∫⁻ x, (∑ i ∈ s, f i x) ∂ν = ∑ i ∈ s, ∫⁻ x, f i x ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end RestrictionAndBounds

/-! ### 2. Piecewise-Average Approximation and Fractional Rellich–Kondrachov Compactness -/

section PiecewiseAverageAndCompactness

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

private lemma enorm_sub_average_rpow_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] (hν0 : ν Set.univ ≠ 0) {p : ℝ} (hp : 1 ≤ p) {u : α → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) ν) (x : α) :
    ‖u x - ⨍ y, u y ∂ν‖ₑ ^ p ≤ (ν Set.univ)⁻¹ * ∫⁻ y, ‖u x - u y‖ₑ ^ p ∂ν := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hu_int : Integrable u ν := hu.integrable hp_one
  have hsub_int : Integrable (fun y ↦ u x - u y) ν := (integrable_const (u x)).sub hu_int
  have hsub_avg : u x - ⨍ y, u y ∂ν = ⨍ y, (u x - u y) ∂ν := by
    have h := (average_sub (integrable_const (u x)) hu_int).symm
    have hc : ⨍ _ : α, u x ∂ν = u x := by
      have : NeZero ν := ⟨fun h0 ↦ hν0 (by simp [h0])⟩
      exact average_const ν (u x)
    simpa only [Pi.sub_apply, hc] using h
  have hnorm_le : ‖u x - ⨍ y, u y ∂ν‖ ≤ (ν Set.univ).toReal⁻¹ * ∫ y, ‖u x - u y‖ ∂ν := by
    rw [hsub_avg, average_eq, smul_eq_mul, norm_mul, norm_inv, Measure.real_def,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
      (inv_nonneg.mpr ENNReal.toReal_nonneg)
  have hν_top : ν Set.univ ≠ ⊤ := measure_ne_top ν Set.univ
  have hen_le : ‖u x - ⨍ y, u y ∂ν‖ₑ ≤ (ν Set.univ)⁻¹ * ∫⁻ y, ‖u x - u y‖ₑ ∂ν := by
    calc ‖u x - ⨍ y, u y ∂ν‖ₑ
        = ENNReal.ofReal ‖u x - ⨍ y, u y ∂ν‖ := by rw [ofReal_norm]
      _ ≤ ENNReal.ofReal ((ν Set.univ).toReal⁻¹ * ∫ y, ‖u x - u y‖ ∂ν) :=
            ENNReal.ofReal_le_ofReal hnorm_le
      _ = ENNReal.ofReal (ν Set.univ).toReal⁻¹ * ENNReal.ofReal (∫ y, ‖u x - u y‖ ∂ν) :=
            ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg)
      _ = (ν Set.univ)⁻¹ * ∫⁻ y, ‖u x - u y‖ₑ ∂ν := by
            rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hν0 hν_top),
              ENNReal.ofReal_toReal hν_top,
              ofReal_integral_norm_eq_lintegral_eNorm hsub_int]
  have hholder : ∫⁻ y, ‖u x - u y‖ₑ ∂ν ≤
      eLpNorm (fun y ↦ u x - u y) (ENNReal.ofReal p) ν *
        (ν Set.univ) ^ (1 - 1 / p) := by
    rw [← eLpNorm_one_eq_lintegral_eNorm hsub_int.aestronglyMeasurable]
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := fun y ↦ u x - u y)
      (μ := ν) hp_one zero_lt_one
    simpa only [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hp0.le] using h
  have hcomb : ‖u x - ⨍ y, u y ∂ν‖ₑ ≤
      ((ν Set.univ)⁻¹ * (ν Set.univ) ^ (1 - 1 / p)) *
        eLpNorm (fun y ↦ u x - u y) (ENNReal.ofReal p) ν := by
    calc ‖u x - ⨍ y, u y ∂ν‖ₑ
        ≤ (ν Set.univ)⁻¹ * ∫⁻ y, ‖u x - u y‖ₑ ∂ν := hen_le
      _ ≤ (ν Set.univ)⁻¹ * (eLpNorm (fun y ↦ u x - u y) (ENNReal.ofReal p) ν *
            (ν Set.univ) ^ (1 - 1 / p)) := by gcongr
      _ = ((ν Set.univ)⁻¹ * (ν Set.univ) ^ (1 - 1 / p)) *
            eLpNorm (fun y ↦ u x - u y) (ENNReal.ofReal p) ν := by ring
  have hpow := ENNReal.rpow_le_rpow hcomb hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at hpow
  have hcoef : ((ν Set.univ)⁻¹ * (ν Set.univ) ^ (1 - 1 / p)) ^ p = (ν Set.univ)⁻¹ := by
    rw [← ENNReal.rpow_neg_one (ν Set.univ), ← ENNReal.rpow_add _ _ hν0 hν_top,
      ← ENNReal.rpow_mul, show (-1 + (1 - 1 / p)) * p = -1 by field_simp [hp0.ne']; ring,
      ENNReal.rpow_neg_one]
  have help : eLpNorm (fun y ↦ u x - u y) (ENNReal.ofReal p) ν ^ p =
      ∫⁻ y, ‖u x - u y‖ₑ ^ p ∂ν := by
    have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
        hsub_int.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  rwa [hcoef, help] at hpow

private lemma exists_dilated_boundedOverlap_cover
    (N : G → ℝ) [hN : HomogeneousGroup.IsQuasiNorm N] :
    ∃ (x₀ : ℕ → G) (M : ℕ),
      (∀ {r : ℝ}, 0 < r →
        (⋃ i : ℕ, HomogeneousGroup.quasiBall N (HomogeneousGroup.dilation r (x₀ i)) r = Set.univ) ∧
        (∀ y : G, ∀ F : Finset ℕ,
          (∀ i ∈ F, y ∈ HomogeneousGroup.quasiBall N (HomogeneousGroup.dilation r (x₀ i)) r) →
          F.card ≤ M) ∧
        (∀ {Ω : Set G}, Bornology.IsBounded Ω →
          {i : ℕ | (Ω ∩ HomogeneousGroup.quasiBall N
            (HomogeneousGroup.dilation r (x₀ i)) r).Nonempty}.Finite)) := by
  obtain ⟨x₀, hcov₁, hfin₁⟩ := exists_boundedOverlap_quasiBall_cover (G := G) N zero_lt_one
  obtain ⟨M, hM₁⟩ := hfin₁ zero_lt_one
  obtain ⟨C₀, hC₀1, hC₀⟩ := hN.exists_quasiTriangleConst
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀1
  refine ⟨x₀, M, fun {r} hr ↦ ?_⟩
  have hmem : ∀ (i : ℕ) (y : G),
      y ∈ HomogeneousGroup.quasiBall N (HomogeneousGroup.dilation r (x₀ i)) r ↔
        HomogeneousGroup.dilation r⁻¹ y ∈ HomogeneousGroup.quasiBall N (x₀ i) 1 := fun i y ↦ by
    have heq : (HomogeneousGroup.dilation r (x₀ i))⁻¹ * y =
        HomogeneousGroup.dilation r ((x₀ i)⁻¹ * HomogeneousGroup.dilation r⁻¹ y) := by
      rw [HomogeneousGroup.dilation_mul hr, HomogeneousGroup.dilation_inv hr,
        HomogeneousGroup.dilation_dilation_inv hr]
    rw [HomogeneousGroup.mem_quasiBall_iff, HomogeneousGroup.mem_quasiBall_iff, heq,
      hN.norm_dilation hr, mul_lt_iff_lt_one_right hr]
  refine ⟨?_, fun y F hF ↦ (hM₁ (HomogeneousGroup.dilation r⁻¹ y)).2 F
    fun i hi ↦ (hmem i y).1 (hF i hi), fun {Ω} hΩ ↦ ?_⟩
  · ext y; simp only [mem_iUnion, mem_univ, iff_true]
    have hy : HomogeneousGroup.dilation r⁻¹ y ∈ ⋃ i : ℕ, HomogeneousGroup.quasiBall N (x₀ i) 1 :=
      hcov₁ ▸ mem_univ _
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact ⟨i, (hmem i y).2 hi⟩
  · obtain ⟨R, hR, hΩsub⟩ := isBounded_subset_quasiBall (G := G) N hΩ
    let R' : ℝ := C₀ * (R + r) / r
    have hR'_pos : 0 < R' := div_pos (mul_pos hC₀_pos (add_pos hR hr)) hr
    obtain ⟨_, hfinR'⟩ := hfin₁ hR'_pos
    refine (hfinR' 1).1.subset fun i hi ↦ ?_
    obtain ⟨y, hyΩ, hyB⟩ := hi
    have hy1 : N y < R := by simpa [HomogeneousGroup.mem_quasiBall_iff] using hΩsub hyΩ
    have hy2 : N (y⁻¹ * HomogeneousGroup.dilation r (x₀ i)) < r := by
      rw [show y⁻¹ * HomogeneousGroup.dilation r (x₀ i) =
        ((HomogeneousGroup.dilation r (x₀ i))⁻¹ * y)⁻¹ by simp, hN.norm_inv]
      exact hyB
    have hx_le : N (HomogeneousGroup.dilation r (x₀ i)) < C₀ * (R + r) := calc
      N (HomogeneousGroup.dilation r (x₀ i))
          = N (y * (y⁻¹ * HomogeneousGroup.dilation r (x₀ i))) := by rw [mul_inv_cancel_left]
      _ ≤ C₀ * (N y + N (y⁻¹ * HomogeneousGroup.dilation r (x₀ i))) := hC₀ _ _
      _ < C₀ * (R + r) := mul_lt_mul_of_pos_left (add_lt_add hy1 hy2) hC₀_pos
    rw [hN.norm_dilation hr] at hx_le
    change (1 : G) ∈ HomogeneousGroup.quasiBall N (x₀ i) R'
    rw [HomogeneousGroup.mem_quasiBall_iff, mul_one, hN.norm_inv]
    exact (lt_div_iff₀' hr).2 hx_le

/-- **Uniform finite-dimensional piecewise-average approximation**: for any bounded `Ω ⊆ G`,
`1 ≤ p`, and `s > 0`, there is a constant `C > 0` (independent of `r`, `Ω`, and `u`) such that for
every scale `r > 0` there exists a finite-dimensional subspace `V` of `Lᵖ(Ω)` approximating every
`u ∈ W^{s,p}(G)` to within `C * r ^ s * [u]_{s,p,G}`. -/
theorem exists_piecewiseAvg_approx_restrictToLpL (N : G → ℝ) [hN : HomogeneousGroup.IsQuasiNorm N]
    {p s : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set G}, Bornology.IsBounded Ω → ∀ {r : ℝ}, 0 < r →
        ∃ V : Submodule ℝ (Lp ℝ (ENNReal.ofReal p) ((HomogeneousGroup.haarMeasure G).restrict Ω)),
          FiniteDimensional ℝ V ∧
          ∀ u : FracSobolev G N Set.univ (ENNReal.ofReal p) s,
            ∃ w ∈ V, ‖FracSobolev.restrictToLpL Ω u - w‖ ≤
              C * r ^ s * gagliardoSeminorm N s p Set.univ u.toLp := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  obtain ⟨x₀, M, hcov⟩ := exists_dilated_boundedOverlap_cover (G := G) N
  obtain ⟨C₀, hC₀1, hC₀⟩ := hN.exists_quasiTriangleConst
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀1
  have hQ_pos : 0 < HomogeneousGroup.homDim G := HomogeneousGroup.homDim_pos (G := G)
  let σS : ℝ≥0∞ := HomogeneousGroup.unitSphereMeasure N (HomogeneousGroup.unitSphere N)
  have hσ_pos : 0 < σS := HomogeneousGroup.unitSphereMeasure_pos N
  have hσ_top : σS ≠ ⊤ := measure_ne_top _ _
  have hσR_pos : 0 < σS.toReal := ENNReal.toReal_pos hσ_pos.ne' hσ_top
  let A : ℝ := σS.toReal⁻¹ * (HomogeneousGroup.homDim G *
      (2 * C₀) ^ (HomogeneousGroup.homDim G + p * s)) * ((M : ℝ) + 1)
  have hA_pos : 0 < A := by
    dsimp only [A]
    have h1 : 0 < (2 * C₀) ^ (HomogeneousGroup.homDim G + p * s) :=
      Real.rpow_pos_of_pos (by positivity) _
    positivity
  refine ⟨A ^ p⁻¹, Real.rpow_pos_of_pos hA_pos _, fun {Ω} hΩ {r} hr ↦ ?_⟩
  classical
  have : IsFiniteMeasure (μR Ω) := isFiniteMeasure_restrict_of_isBounded hΩ
  obtain ⟨hcov_r, hM_r, hfin_r⟩ := hcov hr
  let B : ℕ → Set G := fun i ↦ HomogeneousGroup.quasiBall N (HomogeneousGroup.dilation r (x₀ i)) r
  have hB_meas : ∀ i, MeasurableSet (B i) :=
    fun i ↦ HomogeneousGroup.measurableSet_quasiBall N _ r
  let F : Finset ℕ := (hfin_r hΩ).toFinset
  have hΩ_sub_F : Ω ⊆ ⋃ i ∈ F, B i := fun y hy ↦ by
    have hy' : y ∈ ⋃ i : ℕ, B i := hcov_r ▸ mem_univ y
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy'
    exact mem_iUnion₂.2 ⟨i, (hfin_r hΩ).mem_toFinset.2 ⟨y, hy, hi⟩, hi⟩
  let D : ℕ → Set G := fun i ↦ B i \ ⋃ j ∈ F.filter (· < i), B j
  have hD_meas : ∀ i, MeasurableSet (D i) := fun i ↦
    (hB_meas i).diff (Finset.measurableSet_biUnion _ fun j _ ↦ hB_meas j)
  have hD_sub : ∀ i, D i ⊆ B i := fun _ ↦ sdiff_subset
  have hD_disj : (F : Set ℕ).PairwiseDisjoint D := by
    intro i hi j hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro y hyi hyj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hyj.2 (mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨hi, hlt⟩, hyi.1⟩)
    · exact hyi.2 (mem_iUnion₂.2 ⟨j, Finset.mem_filter.2 ⟨hj, hgt⟩, hyj.1⟩)
  have hΩ_sub_D : Ω ⊆ ⋃ i ∈ F, D i := fun y hy ↦ by
    let S_y := F.filter (fun i ↦ y ∈ B i)
    have hne : S_y.Nonempty := by
      obtain ⟨i, hiF, hyi⟩ := mem_iUnion₂.1 (hΩ_sub_F hy)
      exact ⟨i, Finset.mem_filter.2 ⟨hiF, hyi⟩⟩
    let i₀ := S_y.min' hne
    have hi₀_mem : i₀ ∈ S_y := Finset.min'_mem S_y hne
    have hi₀F : i₀ ∈ F := (Finset.mem_filter.1 hi₀_mem).1
    have hyi₀ : y ∈ B i₀ := (Finset.mem_filter.1 hi₀_mem).2
    refine mem_iUnion₂.2 ⟨i₀, hi₀F, hyi₀, fun hlt ↦ ?_⟩
    obtain ⟨j, hjf, hyj⟩ := mem_iUnion₂.1 hlt
    have hjS : j ∈ S_y := Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hjf).1, hyj⟩
    exact not_lt.mpr (Finset.min'_le S_y j hjS) (Finset.mem_filter.1 hjf).2
  let indLp : ℕ → Lp ℝ (ENNReal.ofReal p) (μR Ω) := fun i ↦
    (memLp_indicator_const (ENNReal.ofReal p) (hD_meas i).nullMeasurableSet (1 : ℝ)
      (Or.inr (measure_ne_top (μR Ω) (D i)))).toLp ((D i).indicator (fun _ ↦ (1 : ℝ)))
  let V : Submodule ℝ (Lp ℝ (ENNReal.ofReal p) (μR Ω)) :=
    Submodule.span ℝ (F.image indLp : Set (Lp ℝ (ENNReal.ofReal p) (μR Ω)))
  have hV_fin : FiniteDimensional ℝ V :=
    FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet _)
  refine ⟨V, hV_fin, fun u ↦ ?_⟩
  let m : ℕ → ℝ := fun i ↦ ⨍ y in B i, (u.toLp : G → ℝ) y ∂HomogeneousGroup.haarMeasure G
  let w : Lp ℝ (ENNReal.ofReal p) (μR Ω) := ∑ i ∈ F, m i • indLp i
  have hwV : w ∈ V :=
    Submodule.sum_mem V fun i hi ↦
      Submodule.smul_mem V (m i) (Submodule.subset_span (Finset.mem_coe.2
        (Finset.mem_image_of_mem indLp hi)))
  refine ⟨w, hwV, ?_⟩
  have hw_ae : (w : G → ℝ) =ᵐ[μR Ω] fun x ↦ ∑ i ∈ F, (D i).indicator (fun _ ↦ m i) x := by
    have hsum := coeFn_finset_sum_lp F (fun i ↦ m i • indLp i)
    have hterm : ∀ i ∈ F, ((m i • indLp i : Lp ℝ _ (μR Ω)) : G → ℝ) =ᵐ[μR Ω]
        (D i).indicator (fun _ ↦ m i) := fun i _ ↦ by
      filter_upwards [Lp.coeFn_smul (m i) (indLp i),
        MemLp.coeFn_toLp (memLp_indicator_const (ENNReal.ofReal p) (hD_meas i).nullMeasurableSet
          (1 : ℝ) (Or.inr (measure_ne_top (μR Ω) (D i))))] with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
      by_cases hxi : x ∈ D i <;> simp [hxi]
    filter_upwards [hsum, (Finset.eventually_all F).2 hterm] with x hx1 hx2
    rw [hx1]
    exact Finset.sum_congr rfl fun i hi ↦ hx2 i hi
  have hdiff_ae : ((FracSobolev.restrictToLpL Ω u - w : Lp ℝ _ (μR Ω)) : G → ℝ) =ᵐ[μR Ω]
      fun x ↦ u.toLp x - ∑ i ∈ F, (D i).indicator (fun _ ↦ m i) x := by
    filter_upwards [Lp.coeFn_sub (FracSobolev.restrictToLpL Ω u) w,
      FracSobolev.restrictToLpL_ae Ω u, hw_ae] with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3]
  -- Estimate ∫⁻ x in Ω, ‖u x - P_r u x‖ₑ ^ p ∂μ
  let K : G × G → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (|u.toLp z.1 - u.toLp z.2| ^ p /
      N (z.2⁻¹ * z.1) ^ (HomogeneousGroup.homDim G + p * s))
  have hK_aem : AEMeasurable K ((μG G).prod (μG G)) := by
    have hu_aem : AEMeasurable (u.toLp : G → ℝ) (μG G) :=
      (Lp.aestronglyMeasurable u.toLp).aemeasurable.mono_measure
        (le_of_eq Measure.restrict_univ.symm)
    exact ((((hu_aem.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (μ := μG G) (ν := μG G))).sub
      (hu_aem.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := μG G) (ν := μG G)))).norm.pow_const p).div
      ((hN.continuous_norm.comp
        (continuous_snd.inv.mul continuous_fst)).measurable.pow_const _).aemeasurable
      ).ennreal_ofReal
  have hcell : ∀ i ∈ F,
      ∫⁻ x in D i, ‖u.toLp x - ∑ j ∈ F, (D j).indicator (fun _ ↦ m j) x‖ₑ ^ p ∂μR Ω ≤
        (μG G (B i))⁻¹ * ENNReal.ofReal ((2 * C₀ * r) ^ (HomogeneousGroup.homDim G + p * s)) *
          ∫⁻ x in B i, (∫⁻ y : G, K (x, y) ∂μG G) ∂μG G := fun i hi ↦ by
    have hEqOn : ∀ x ∈ D i, ∑ j ∈ F, (D j).indicator (fun _ ↦ m j) x = m i := fun x hx ↦ by
      rw [Finset.sum_eq_single i]
      · simp [hx]
      · intro j hj hji
        have hnot : x ∉ D j := Set.disjoint_left.1 (hD_disj hi hj hji.symm) hx
        simp [hnot]
      · intro hni; exact absurd hi hni
    have h1 : ∫⁻ x in D i, ‖u.toLp x - ∑ j ∈ F, (D j).indicator (fun _ ↦ m j) x‖ₑ ^ p ∂μR Ω =
        ∫⁻ x in D i, ‖u.toLp x - m i‖ₑ ^ p ∂μR Ω :=
      setLIntegral_congr_fun (hD_meas i) fun x hx ↦ by rw [hEqOn x hx]
    rw [h1]
    have h2 : ∫⁻ x in D i, ‖u.toLp x - m i‖ₑ ^ p ∂μR Ω ≤
        ∫⁻ x in B i, ‖u.toLp x - m i‖ₑ ^ p ∂μG G :=
      lintegral_mono'
        (Measure.restrict_mono (hD_sub i) Measure.restrict_le_self) le_rfl
    have hBi_pos : 0 < μG G (B i) := haarMeasure_quasiBall_pos N _ hr
    have hBi_top : μG G (B i) ≠ ⊤ := haarMeasure_quasiBall_ne_top N _ hr
    have : IsFiniteMeasure (μR (B i)) :=
      ⟨by rw [μR, Measure.restrict_apply_univ]; exact hBi_top.lt_top⟩
    have hu_Bi : MemLp (u.toLp : G → ℝ) (ENNReal.ofReal p) (μR (B i)) :=
      (Lp.memLp u.toLp).mono_measure (Measure.restrict_mono (subset_univ (B i)) le_rfl)
    have hjensen : ∀ x ∈ B i,
        ‖u.toLp x - m i‖ₑ ^ p ≤
          (μG G (B i))⁻¹ * ENNReal.ofReal ((2 * C₀ * r) ^ (HomogeneousGroup.homDim G + p * s)) *
            ∫⁻ y : G, K (x, y) ∂μG G := fun x hx ↦ by
      have hjen := enorm_sub_average_rpow_le (ν := μR (B i))
        (by rw [μR, Measure.restrict_apply_univ]; exact hBi_pos.ne') hp hu_Bi x
      rw [μR, Measure.restrict_apply_univ] at hjen
      refine hjen.trans ?_
      rw [mul_assoc]
      gcongr
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ∫⁻ y in B i, ‖u.toLp x - u.toLp y‖ₑ ^ p ∂μG G
          ≤ ∫⁻ y in B i, ENNReal.ofReal ((2 * C₀ * r) ^ (HomogeneousGroup.homDim G + p * s)) *
              K (x, y) ∂μG G := by
            refine setLIntegral_mono' (hB_meas i) fun y hy ↦ ?_
            by_cases hxy : x = y
            · subst hxy; simp [ENNReal.zero_rpow_of_pos hp0]
            · have hNpos : 0 < N (y⁻¹ * x) :=
                hN.pos_of_ne_one fun h ↦ hxy (inv_mul_eq_one.mp h).symm
              have hNlt : N (y⁻¹ * x) < 2 * C₀ * r := by
                have hy' : N (y⁻¹ * HomogeneousGroup.dilation r (x₀ i)) < r := by
                  rw [show y⁻¹ * HomogeneousGroup.dilation r (x₀ i) =
                    ((HomogeneousGroup.dilation r (x₀ i))⁻¹ * y)⁻¹ by simp, hN.norm_inv]
                  exact hy
                have hx' : N ((HomogeneousGroup.dilation r (x₀ i))⁻¹ * x) < r := hx
                calc N (y⁻¹ * x)
                    = N ((y⁻¹ * HomogeneousGroup.dilation r (x₀ i)) *
                        ((HomogeneousGroup.dilation r (x₀ i))⁻¹ * x)) := by
                      rw [mul_assoc, mul_inv_cancel_left]
                  _ ≤ C₀ * (N (y⁻¹ * HomogeneousGroup.dilation r (x₀ i)) +
                        N ((HomogeneousGroup.dilation r (x₀ i))⁻¹ * x)) := hC₀ _ _
                  _ < C₀ * (r + r) := mul_lt_mul_of_pos_left (add_lt_add hy' hx') hC₀_pos
                  _ = 2 * C₀ * r := by ring
              have hexp : 0 < HomogeneousGroup.homDim G + p * s := by positivity
              have hpow_le : N (y⁻¹ * x) ^ (HomogeneousGroup.homDim G + p * s) ≤
                  (2 * C₀ * r) ^ (HomogeneousGroup.homDim G + p * s) :=
                Real.rpow_le_rpow hNpos.le hNlt.le hexp.le
              have hreal : |u.toLp x - u.toLp y| ^ p ≤
                  (2 * C₀ * r) ^ (HomogeneousGroup.homDim G + p * s) *
                    (|u.toLp x - u.toLp y| ^ p /
                      N (y⁻¹ * x) ^ (HomogeneousGroup.homDim G + p * s)) := by
                have hd_pos : 0 < N (y⁻¹ * x) ^ (HomogeneousGroup.homDim G + p * s) :=
                  Real.rpow_pos_of_pos hNpos _
                rw [mul_div_assoc', le_div_iff₀ hd_pos, mul_comm]
                exact mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg (abs_nonneg _) _)
              rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
                ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
              exact ENNReal.ofReal_le_ofReal hreal
        _ ≤ ∫⁻ y : G, ENNReal.ofReal ((2 * C₀ * r) ^ (HomogeneousGroup.homDim G + p * s)) *
              K (x, y) ∂μG G :=
            lintegral_mono' Measure.restrict_le_self le_rfl
    calc ∫⁻ x in D i, ‖u.toLp x - m i‖ₑ ^ p ∂μR Ω
        ≤ ∫⁻ x in B i, ‖u.toLp x - m i‖ₑ ^ p ∂μG G := h2
      _ ≤ ∫⁻ x in B i, (μG G (B i))⁻¹ *
            ENNReal.ofReal ((2 * C₀ * r) ^ (HomogeneousGroup.homDim G + p * s)) *
            ∫⁻ y : G, K (x, y) ∂μG G ∂μG G :=
          setLIntegral_mono' (hB_meas i) hjensen
      _ = (μG G (B i))⁻¹ * ENNReal.ofReal ((2 * C₀ * r) ^ (HomogeneousGroup.homDim G + p * s)) *
            ∫⁻ x in B i, (∫⁻ y : G, K (x, y) ∂μG G) ∂μG G :=
          lintegral_const_mul' _ _
            (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hBi_pos.ne') ENNReal.ofReal_ne_top)
  let cB : ℝ≥0∞ := (ENNReal.ofReal (r ^ HomogeneousGroup.homDim G / HomogeneousGroup.homDim G) *
      σS)⁻¹ * ENNReal.ofReal ((2 * C₀ * r) ^ (HomogeneousGroup.homDim G + p * s))
  have hB_vol : ∀ i, μG G (B i) =
      ENNReal.ofReal (r ^ HomogeneousGroup.homDim G / HomogeneousGroup.homDim G) * σS :=
    fun i ↦ HomogeneousGroup.haarMeasure_quasiBall N _ hr
  let gK : G → ℝ≥0∞ := fun x ↦ ∫⁻ y : G, K (x, y) ∂μG G
  have hgK_aem : AEMeasurable gK (μG G) := hK_aem.lintegral_prod_right'
  have hrestr_eq : (μR Ω).restrict (⋃ i ∈ F, D i) = μR Ω := by
    rw [μR, Measure.restrict_restrict (Finset.measurableSet_biUnion F fun i _ ↦ hD_meas i),
      inter_eq_right.2 hΩ_sub_D]
  have hlint_bound : ∫⁻ x : G, ‖(FracSobolev.restrictToLpL Ω u - w : Lp ℝ _ (μR Ω)) x‖ₑ ^ p ∂μR Ω ≤
      cB * (M : ℝ≥0∞) * gagliardoEnergy N s p Set.univ u.toLp := by
    calc ∫⁻ x : G, ‖(FracSobolev.restrictToLpL Ω u - w : Lp ℝ _ (μR Ω)) x‖ₑ ^ p ∂μR Ω
        = ∫⁻ x : G, ‖u.toLp x - ∑ j ∈ F, (D j).indicator (fun _ ↦ m j) x‖ₑ ^ p ∂μR Ω :=
          lintegral_congr_ae (hdiff_ae.mono fun x hx ↦ by dsimp only; rw [hx])
      _ ≤ ∫⁻ x in ⋃ i ∈ F, D i,
            ‖u.toLp x - ∑ j ∈ F, (D j).indicator (fun _ ↦ m j) x‖ₑ ^ p ∂μR Ω :=
          lintegral_mono' (le_of_eq hrestr_eq.symm) le_rfl
      _ = ∑ i ∈ F, ∫⁻ x in D i,
            ‖u.toLp x - ∑ j ∈ F, (D j).indicator (fun _ ↦ m j) x‖ₑ ^ p ∂μR Ω :=
          lintegral_biUnion_finset hD_disj (fun i _ ↦ hD_meas i) _
      _ ≤ ∑ i ∈ F, cB * ∫⁻ x in B i, gK x ∂μG G :=
          Finset.sum_le_sum fun i hi ↦ by simpa only [cB, hB_vol i] using hcell i hi
      _ = cB * ∑ i ∈ F, ∫⁻ x : G, (B i).indicator gK x ∂μG G := by
          rw [← Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ (lintegral_indicator (hB_meas i) gK).symm
      _ = cB * ∫⁻ x : G, (∑ i ∈ F, (B i).indicator gK x) ∂μG G := by
          congr 1; exact (lintegral_finset_sum_aem F fun i _ ↦ hgK_aem.indicator (hB_meas i)).symm
      _ ≤ cB * ∫⁻ x : G, (M : ℝ≥0∞) * gK x ∂μG G := by
          gcongr with x
          have hind : ∑ i ∈ F, (B i).indicator gK x =
              (∑ i ∈ F, (B i).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) * gK x := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by by_cases hx : x ∈ B i <;> simp [hx]
          rw [hind]
          gcongr
          let Fx := F.filter (fun i ↦ x ∈ B i)
          have hcard : ∑ i ∈ F, (B i).indicator (fun _ ↦ (1 : ℝ≥0∞)) x = (Fx.card : ℝ≥0∞) := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
            exact Finset.sum_congr rfl fun i _ ↦ by by_cases hx : x ∈ B i <;> simp [hx]
          rw [hcard]
          exact Nat.cast_le.2 (hM_r x Fx fun i hi ↦ (Finset.mem_filter.1 hi).2)
      _ = cB * (M : ℝ≥0∞) * ∫⁻ x : G, gK x ∂μG G := by
          rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top M)]
          dsimp only [cB]; ring
      _ = cB * (M : ℝ≥0∞) * gagliardoEnergy N s p Set.univ u.toLp := by
          congr 1; simp only [gagliardoEnergy_def, Measure.restrict_univ, gK, K]
  -- Simplify cB * M ≤ ENNReal.ofReal (A * r ^ (p * s))
  have hcBM_le : cB * (M : ℝ≥0∞) ≤ ENNReal.ofReal (A * r ^ (p * s)) := by
    have hrQ_pos : 0 < r ^ HomogeneousGroup.homDim G / HomogeneousGroup.homDim G :=
      div_pos (Real.rpow_pos_of_pos hr _) hQ_pos
    have hsplit : (2 * C₀ * r) ^ (HomogeneousGroup.homDim G + p * s) =
        (2 * C₀) ^ (HomogeneousGroup.homDim G + p * s) *
          r ^ HomogeneousGroup.homDim G * r ^ (p * s) := by
      rw [Real.mul_rpow (by positivity) hr.le, Real.rpow_add hr, mul_assoc]
    have hcB_eq : cB = ENNReal.ofReal (σS.toReal⁻¹ *
        (HomogeneousGroup.homDim G * (2 * C₀) ^ (HomogeneousGroup.homDim G + p * s)) *
          r ^ (p * s)) := by
      dsimp only [cB]
      rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hrQ_pos).ne')
          (Or.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_inv_of_pos hrQ_pos,
        show σS⁻¹ = ENNReal.ofReal σS.toReal⁻¹ by
          rw [ENNReal.ofReal_inv_of_pos hσR_pos, ENNReal.ofReal_toReal hσ_top],
        ← ENNReal.ofReal_mul (inv_nonneg.2 hrQ_pos.le),
        ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 hrQ_pos.le) (inv_nonneg.2 hσR_pos.le))]
      congr 1
      rw [hsplit]
      have hrQ' : r ^ HomogeneousGroup.homDim G ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      field_simp [hrQ', hQ_pos.ne', hσR_pos.ne']
    rw [hcB_eq, show (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) by simp,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [A]
    have hpre_nn : 0 ≤ σS.toReal⁻¹ * (HomogeneousGroup.homDim G *
        (2 * C₀) ^ (HomogeneousGroup.homDim G + p * s)) * r ^ (p * s) := by positivity
    nlinarith [Real.rpow_pos_of_pos hr (p * s)]
  have hE_lt : gagliardoEnergy N s p Set.univ u.toLp < ⊤ := by
    have hmem := FracSobolev.memFracSobolev_toLp (hp := ENNReal.ofReal_ne_top) u
    rw [ENNReal.toReal_ofReal hp0.le] at hmem
    exact ((memFracSobolev_iff _ _ _ _ _).1 hmem).2
  have hnorm_p : ‖FracSobolev.restrictToLpL Ω u - w‖ ^ p ≤
      (A * r ^ (p * s)) * (gagliardoSeminorm N s p Set.univ u.toLp) ^ p := by
    have hlhs : ‖FracSobolev.restrictToLpL Ω u - w‖ ^ p =
        (∫⁻ x : G, ‖(FracSobolev.restrictToLpL Ω u - w : Lp ℝ _ (μR Ω)) x‖ₑ ^ p ∂μR Ω).toReal := by
      rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top
          (Lp.aestronglyMeasurable _),
        ENNReal.toReal_ofReal hp0.le, ← ENNReal.toReal_rpow,
        ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one]
    rw [hlhs, gagliardoSeminorm_rpow N s hp0 Set.univ u.toLp]
    have hprod_le : ∫⁻ x : G, ‖(FracSobolev.restrictToLpL Ω u - w : Lp ℝ _ (μR Ω)) x‖ₑ ^ p ∂μR Ω ≤
        ENNReal.ofReal (A * r ^ (p * s)) * gagliardoEnergy N s p Set.univ u.toLp :=
      hlint_bound.trans (by gcongr)
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE_lt.ne) hprod_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hto
  have hrhs_nn : 0 ≤ A ^ p⁻¹ * r ^ s * gagliardoSeminorm N s p Set.univ u.toLp :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hA_pos.le _) (Real.rpow_nonneg hr.le _))
      (gagliardoSeminorm_nonneg _ _ _ _ _)
  have hrhs_eq : (A * r ^ (p * s)) * (gagliardoSeminorm N s p Set.univ u.toLp) ^ p =
      (A ^ p⁻¹ * r ^ s * gagliardoSeminorm N s p Set.univ u.toLp) ^ p := by
    rw [Real.mul_rpow (by positivity) (gagliardoSeminorm_nonneg _ _ _ _ _),
      Real.mul_rpow (Real.rpow_nonneg hA_pos.le _) (Real.rpow_nonneg hr.le _),
      ← Real.rpow_mul hA_pos.le, inv_mul_cancel₀ hp0.ne', Real.rpow_one,
      ← Real.rpow_mul hr.le, mul_comm s p]
  rw [hrhs_eq] at hnorm_p
  have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hnorm_p
    (inv_nonneg.2 hp0.le)
  rwa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hrhs_nn,
    mul_inv_cancel₀ hp0.ne', Real.rpow_one, Real.rpow_one] at hfinal

/-- **Fractional Rellich–Kondrachov total boundedness**: for any bounded set `Ω ⊆ G`, `1 ≤ p`, and
`s > 0`, the restriction image of any bounded subset of `W^{s,p}(G)` is totally bounded in
`Lᵖ(Ω)`. -/
theorem isTotallyBounded_restrict_toLp_of_bounded
    {N : G → ℝ} [HomogeneousGroup.IsQuasiNorm N] {Ω : Set G} (hΩ : Bornology.IsBounded Ω)
    {p s : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (hs : 0 < s)
    {S : Set (FracSobolev G N Set.univ (ENNReal.ofReal p) s)} (hS : Bornology.IsBounded S) :
    TotallyBounded (FracSobolev.restrictToLpL Ω '' S) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨R₀, hR₀⟩ := hS.subset_closedBall 0
  set R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  have hS_norm : ∀ u ∈ S, ‖u‖ ≤ R := fun u hu ↦ by
    have h := mem_closedBall_zero_iff.1 (hR₀ hu)
    exact h.trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨C, hC_pos, happrox⟩ := exists_piecewiseAvg_approx_restrictToLpL (G := G) N hp hs
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let r : ℝ := (ε / (4 * C * R)) ^ s⁻¹
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hCrsR : C * r ^ s * R = ε / 4 := by
    dsimp only [r]
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hs.ne', Real.rpow_one]
    field_simp [hC_pos.ne', hR_pos.ne']
  obtain ⟨V, hV_fin, hVw⟩ := happrox hΩ hr_pos
  let K : Set (Lp ℝ (ENNReal.ofReal p) (μR Ω)) :=
    Subtype.val '' closedBall (0 : V) (R + ε / 4)
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : V) (R + ε / 4)).image continuous_subtype_val
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.1 hK_comp.totallyBounded (ε / 2)
    (half_pos hε)
  refine ⟨t, ht_fin, fun y hy ↦ ?_⟩
  obtain ⟨u, huS, rfl⟩ := hy
  obtain ⟨w, hwV, hwu⟩ := hVw u
  have hgag_le : gagliardoSeminorm N s p Set.univ u.toLp ≤ ‖u‖ := by
    have h := FracSobolev.norm_diffQuot_le u
    rw [FracSobolev.norm_diffQuot_eq_gagliardoSeminorm ENNReal.ofReal_ne_top u,
      ENNReal.toReal_ofReal hp0.le] at h
    exact h
  have hdist_uw : dist (FracSobolev.restrictToLpL Ω u) w ≤ ε / 4 := by
    rw [dist_eq_norm]
    calc ‖FracSobolev.restrictToLpL Ω u - w‖
        ≤ C * r ^ s * gagliardoSeminorm N s p Set.univ u.toLp := hwu
      _ ≤ C * r ^ s * R := mul_le_mul_of_nonneg_left (hgag_le.trans (hS_norm u huS))
            (by positivity)
      _ = ε / 4 := hCrsR
  have hwK : w ∈ K := by
    refine ⟨⟨w, hwV⟩, ?_, rfl⟩
    rw [mem_closedBall_zero_iff]
    change ‖w‖ ≤ R + ε / 4
    have hu_le : ‖FracSobolev.restrictToLpL Ω u‖ ≤ R :=
      ((FracSobolev.norm_restrictToLpL_le Ω u).trans (FracSobolev.norm_toLp_le u)).trans
        (hS_norm u huS)
    calc ‖w‖ = ‖FracSobolev.restrictToLpL Ω u - (FracSobolev.restrictToLpL Ω u - w)‖ := by
          abel_nf
      _ ≤ ‖FracSobolev.restrictToLpL Ω u‖ + ‖FracSobolev.restrictToLpL Ω u - w‖ :=
          norm_sub_le _ _
      _ ≤ R + ε / 4 := add_le_add hu_le (by simpa [dist_eq_norm] using hdist_uw)
  obtain ⟨z, hzt, hwz⟩ := mem_iUnion₂.1 (ht_cov hwK)
  refine mem_iUnion₂.2 ⟨z, hzt, ?_⟩
  rw [Metric.mem_ball] at hwz ⊢
  calc dist (FracSobolev.restrictToLpL Ω u) z
      ≤ dist (FracSobolev.restrictToLpL Ω u) w + dist w z := dist_triangle _ _ _
    _ < ε / 4 + ε / 2 := add_lt_add_of_le_of_lt hdist_uw hwz
    _ < ε := by linarith

/-- **Fractional Rellich–Kondrachov sequential compactness**: every bounded sequence in
`W^{s,p}(G)` (`1 ≤ p`, `s > 0`) admits a subsequence converging strongly in `Lᵖ(Ω)` (and in
`Lʳ(Ω)` for every `1 ≤ r ≤ p`) on any bounded set `Ω ⊆ G`. -/
theorem exists_subseq_tendsto_eLpNorm_restrict_of_bounded
    {N : G → ℝ} [HomogeneousGroup.IsQuasiNorm N] {Ω : Set G} (hΩ : Bornology.IsBounded Ω)
    {p s : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (hs : 0 < s)
    {u : ℕ → FracSobolev G N Set.univ (ENNReal.ofReal p) s} {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (v : Lp ℝ (ENNReal.ofReal p) ((HomogeneousGroup.haarMeasure G).restrict Ω)) (σ : ℕ → ℕ),
      StrictMono σ ∧
      Tendsto (fun n ↦ eLpNorm (((u (σ n)).toLp : G → ℝ) - (v : G → ℝ)) (ENNReal.ofReal p)
        ((HomogeneousGroup.haarMeasure G).restrict Ω)) atTop (𝓝 0) ∧
      ∀ {r : ℝ}, 1 ≤ r → r ≤ p →
        Tendsto (fun n ↦ eLpNorm (((u (σ n)).toLp : G → ℝ) - (v : G → ℝ)) (ENNReal.ofReal r)
          ((HomogeneousGroup.haarMeasure G).restrict Ω)) atTop (𝓝 0) := by
  have hS_bdd : Bornology.IsBounded (Set.range u) :=
    Metric.isBounded_iff_subset_closedBall 0 |>.2
      ⟨C, fun _ ⟨n, hn⟩ ↦ hn ▸ mem_closedBall_zero_iff.2 (hC n)⟩
  have htb := isTotallyBounded_restrict_toLp_of_bounded hΩ hp hs hS_bdd
  have hcomp : IsCompact (closure (FracSobolev.restrictToLpL Ω '' Set.range u)) :=
    isCompact_iff_totallyBounded_isComplete.2 ⟨htb.closure, isClosed_closure.isComplete⟩
  obtain ⟨v, _, σ, hσ, hv⟩ := hcomp.isSeqCompact.subseq_of_frequently_in
    (Filter.Frequently.of_forall fun n ↦
      subset_closure (mem_image_of_mem _ (mem_range_self n)))
  have hconv_p : Tendsto (fun n ↦ eLpNorm (((u (σ n)).toLp : G → ℝ) - (v : G → ℝ))
      (ENNReal.ofReal p) (μR Ω)) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n ↦ ‖FracSobolev.restrictToLpL Ω (u (σ n)) - v‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hv
    have hofReal : Tendsto (fun n ↦ ENNReal.ofReal ‖FracSobolev.restrictToLpL Ω (u (σ n)) - v‖)
        atTop (𝓝 0) := by
      have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
      rw [ENNReal.ofReal_zero] at h
      exact h
    refine hofReal.congr fun n ↦ ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (FracSobolev.restrictToLpL Ω (u (σ n))) v,
      FracSobolev.restrictToLpL_ae Ω (u (σ n))] with x hx1 hx2
    rw [hx1, Pi.sub_apply, Pi.sub_apply, hx2]
  refine ⟨v, σ, hσ, hconv_p, fun {r} hr hrp ↦ ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hr_pos : 0 < ENNReal.ofReal r := ENNReal.ofReal_pos.2 hr0
  have hμ_top : (μR Ω) Set.univ ≠ ⊤ := by
    rw [μR, Measure.restrict_apply_univ]; exact (haarMeasure_lt_top_of_isBounded hΩ).ne
  have hconst_top : (μR Ω Set.univ) ^ (1 / (ENNReal.ofReal r).toReal -
      1 / (ENNReal.ofReal p).toReal) ≠ ⊤ := by
    rw [ENNReal.toReal_ofReal hr0.le, ENNReal.toReal_ofReal hp0.le]
    exact ENNReal.rpow_ne_top_of_nonneg
      (sub_nonneg.2 (one_div_le_one_div_of_le hr0 hrp)) hμ_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul] using
      ENNReal.Tendsto.mul_const hconv_p (Or.inr hconst_top))
    (fun _ ↦ bot_le) (fun n ↦ ?_)
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (ENNReal.ofReal_le_ofReal hrp) hr_pos

end PiecewiseAverageAndCompactness

/-! ### 3. Hölder Interpolation and Subcritical `Lʳ` Compactness -/

section InterpolationCompactness

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- **Hölder interpolation for `eLpNorm`**: for `0 < p < r < q` and `AEStronglyMeasurable f ν`,
`eLpNorm f r ν ≤ (eLpNorm f p ν) ^ θ * (eLpNorm f q ν) ^ (1 - θ)` where
`θ = (1 / r - 1 / q) / (1 / p - 1 / q) ∈ (0, 1)`. -/
theorem eLpNorm_le_rpow_mul_rpow_interpolation {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {p r q : ℝ} (hp : 0 < p) (hpr : p < r) (hrq : r < q) {f : α → ℝ}
    (hf : AEStronglyMeasurable f ν) :
    let θ : ℝ := (1 / r - 1 / q) / (1 / p - 1 / q)
    eLpNorm f (ENNReal.ofReal r) ν ≤
      eLpNorm f (ENNReal.ofReal p) ν ^ θ * eLpNorm f (ENNReal.ofReal q) ν ^ (1 - θ) := by
  intro θ
  have hr : 0 < r := hp.trans hpr
  have hq : 0 < q := hr.trans hrq
  have hden : 0 < 1 / p - 1 / q := sub_pos.2 (one_div_lt_one_div_of_lt hp (hpr.trans hrq))
  have hθ_pos : 0 < θ := div_pos (sub_pos.2 (one_div_lt_one_div_of_lt hr hrq)) hden
  have h1θ_pos : 0 < 1 - θ := by
    rw [sub_pos, div_lt_one hden]
    exact sub_lt_sub_right (one_div_lt_one_div_of_lt hp hpr) _
  let a : ℝ := p / (r * θ)
  let b : ℝ := q / (r * (1 - θ))
  have hsum_inv : a⁻¹ + b⁻¹ = 1 := by
    have hθ_eq : θ * (1 / p - 1 / q) = 1 / r - 1 / q := div_mul_cancel₀ _ hden.ne'
    dsimp only [a, b]
    rw [inv_div, inv_div]
    have h1 : r * θ / p + r * (1 - θ) / q = r * (θ * (1 / p - 1 / q) + 1 / q) := by ring
    rw [h1, hθ_eq]
    field_simp [hr.ne']
    ring
  have ha1 : 1 < a := by
    have hb_pos : 0 < b := div_pos hq (mul_pos hr h1θ_pos)
    have ha_pos : 0 < a := div_pos hp (mul_pos hr hθ_pos)
    have h1a : a⁻¹ < 1 := by linarith [inv_pos.2 hb_pos]
    exact (inv_lt_one_iff₀.1 h1a).resolve_left (not_le.2 ha_pos)
  have hconj : a.HolderConjugate b :=
    (Real.holderConjugate_iff).2 ⟨ha1, hsum_inv⟩
  have hsplit : (fun x ↦ ‖f x‖ₑ ^ r) =
      (fun x ↦ ‖f x‖ₑ ^ (r * θ)) * (fun x ↦ ‖f x‖ₑ ^ (r * (1 - θ))) := by
    ext x; dsimp only [Pi.mul_apply]
    rw [← ENNReal.rpow_add_of_nonneg (x := ‖f x‖ₑ) (y := r * θ) (z := r * (1 - θ))
      (mul_nonneg hr.le hθ_pos.le) (mul_nonneg hr.le h1θ_pos.le)]
    congr 1; ring
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj
    (hf.eNorm.pow_const (r * θ)) (hf.eNorm.pow_const (r * (1 - θ)))
  rw [← hsplit] at hholder
  have h1 : (fun x ↦ (‖f x‖ₑ ^ (r * θ)) ^ a) = fun x ↦ ‖f x‖ₑ ^ p := by
    ext x; rw [← ENNReal.rpow_mul, show r * θ * a = p by
      dsimp only [a]; field_simp [hr.ne', hθ_pos.ne']]
  have h2 : (fun x ↦ (‖f x‖ₑ ^ (r * (1 - θ))) ^ b) = fun x ↦ ‖f x‖ₑ ^ q := by
    ext x; rw [← ENNReal.rpow_mul, show r * (1 - θ) * b = q by
      dsimp only [b]; field_simp [hr.ne', h1θ_pos.ne']]
  rw [h1, h2] at hholder
  have hpow := ENNReal.rpow_le_rpow hholder (one_div_pos.2 hr).le
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hr).le,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hr_ne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne ENNReal.ofReal_ne_top hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hq.le,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  have ha_exp : 1 / a * (1 / r) = 1 / p * θ := by
    dsimp only [a]; field_simp [hp.ne', hr.ne', hθ_pos.ne']
  have hb_exp : 1 / b * (1 / r) = 1 / q * (1 - θ) := by
    dsimp only [b]; field_simp [hq.ne', hr.ne', h1θ_pos.ne']
  rwa [ha_exp, hb_exp] at hpow

/-- **Upgrading `Lᵖ(Ω)` convergence to `Lʳ(Ω)` (`1 ≤ r < q`) under a uniform `L^q(Ω)` bound**:
if `Ω ⊆ G` is bounded, `f n → g` in `Lᵖ(Ω)`, and `eLpNorm (f n) q (μ|_Ω) ≤ M < ∞` uniformly, then
`f n → g` in `Lʳ(Ω)` for every `1 ≤ r < q`. -/
theorem tendsto_eLpNorm_restrict_of_tendsto_eLpNorm_p_of_bounded_q
    {Ω : Set G} (hΩ : Bornology.IsBounded Ω) {p r q : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hrq : r < q)
    {f : ℕ → G → ℝ} {g : G → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) ((HomogeneousGroup.haarMeasure G).restrict Ω))
    (hg : AEStronglyMeasurable g ((HomogeneousGroup.haarMeasure G).restrict Ω))
    (hconv : Tendsto (fun n ↦ eLpNorm (f n - g) (ENNReal.ofReal p)
      ((HomogeneousGroup.haarMeasure G).restrict Ω)) atTop (𝓝 0))
    {M : ℝ≥0∞} (hM_top : M ≠ ∞)
    (hM : ∀ n, eLpNorm (f n) (ENNReal.ofReal q)
      ((HomogeneousGroup.haarMeasure G).restrict Ω) ≤ M) :
    Tendsto (fun n ↦ eLpNorm (f n - g) (ENNReal.ofReal r)
      ((HomogeneousGroup.haarMeasure G).restrict Ω)) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hq0 : 0 < q := hr0.trans hrq
  rcases le_or_gt r p with hrp | hpr
  · have hμ_top : (μR Ω) Set.univ ≠ ⊤ := by
      rw [μR, Measure.restrict_apply_univ]; exact (haarMeasure_lt_top_of_isBounded hΩ).ne
    have hconst_top : (μR Ω Set.univ) ^ (1 / (ENNReal.ofReal r).toReal -
        1 / (ENNReal.ofReal p).toReal) ≠ ⊤ := by
      rw [ENNReal.toReal_ofReal hr0.le, ENNReal.toReal_ofReal hp0.le]
      exact ENNReal.rpow_ne_top_of_nonneg
        (sub_nonneg.2 (one_div_le_one_div_of_le hr0 hrp)) hμ_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_mul] using
        ENNReal.Tendsto.mul_const hconv (Or.inr hconst_top))
      (fun _ ↦ bot_le) (fun n ↦ ?_)
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (ENNReal.ofReal_le_ofReal hrp)
      (ENNReal.ofReal_pos.2 hr0)
  · -- Deduce eLpNorm g q ≤ M via Fatou along an a.e.-convergent subsequence
    have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
    have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
    have hmeas_conv : TendstoInMeasure (μR Ω) f atTop g :=
      tendstoInMeasure_of_tendsto_eLpNorm hp_ne hconv
    obtain ⟨ns, _, hae⟩ := hmeas_conv.exists_seq_tendsto_ae
    have hg_le : eLpNorm g (ENNReal.ofReal q) (μR Ω) ≤ M := by
      have hfatou : ∫⁻ x, ‖g x‖ₑ ^ q ∂μR Ω ≤ M ^ q := by
        have hae_lim : (fun x ↦ ‖g x‖ₑ ^ q) =ᵐ[μR Ω]
            fun x ↦ liminf (fun k ↦ ‖f (ns k) x‖ₑ ^ q) atTop := by
          filter_upwards [hae] with x hx
          have h1 : Tendsto (fun k ↦ ‖f (ns k) x‖ₑ ^ q) atTop (𝓝 (‖g x‖ₑ ^ q)) :=
            (ENNReal.continuous_rpow_const (y := q)).continuousAt.tendsto.comp
              (continuous_eNorm.continuousAt.tendsto.comp hx)
          exact h1.liminf_eq.symm
        calc ∫⁻ x, ‖g x‖ₑ ^ q ∂μR Ω
            = ∫⁻ x, liminf (fun k ↦ ‖f (ns k) x‖ₑ ^ q) atTop ∂μR Ω :=
              lintegral_congr_ae hae_lim
          _ ≤ liminf (fun k ↦ ∫⁻ x, ‖f (ns k) x‖ₑ ^ q ∂μR Ω) atTop :=
              lintegral_liminf_le' fun k ↦ (hf (ns k)).eNorm.pow_const q
          _ ≤ liminf (fun _ : ℕ ↦ M ^ q) atTop := by
              refine liminf_le_liminf (Filter.Eventually.of_forall fun k ↦ ?_)
                (by isBoundedDefault) (by isBoundedDefault)
              have hk := ENNReal.rpow_le_rpow (hM (ns k)) hq0.le
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne ENNReal.ofReal_ne_top (hf (ns k)),
                ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
                ENNReal.rpow_one] at hk
              exact hk
          _ = M ^ q := liminf_const _
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne ENNReal.ofReal_ne_top hg,
        ENNReal.toReal_ofReal hq0.le]
      calc (∫⁻ x, ‖g x‖ₑ ^ q ∂μR Ω) ^ (1 / q)
          ≤ (M ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow hfatou (one_div_pos.2 hq0).le
        _ = M := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
    -- Apply Hölder interpolation
    let θ : ℝ := (1 / r - 1 / q) / (1 / p - 1 / q)
    have hden : 0 < 1 / p - 1 / q := sub_pos.2 (one_div_lt_one_div_of_lt hp0 (hpr.trans hrq))
    have hθ_pos : 0 < θ := div_pos (sub_pos.2 (one_div_lt_one_div_of_lt hr0 hrq)) hden
    have h1θ_nn : 0 ≤ 1 - θ := sub_nonneg.2 ((div_le_one hden).2
      (sub_le_sub_right (one_div_le_one_div_of_le hp0 hpr.le) _))
    have h2M_top : (2 * M) ^ (1 - θ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg h1θ_nn (ENNReal.mul_ne_top (by simp) hM_top)
    have hq_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hr.trans hrq.le)
    have hlim_rhs : Tendsto (fun n ↦ eLpNorm (f n - g) (ENNReal.ofReal p) (μR Ω) ^ θ *
        (2 * M) ^ (1 - θ)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n ↦ eLpNorm (f n - g) (ENNReal.ofReal p) (μR Ω) ^ θ)
          atTop (𝓝 0) := by
        have h := (ENNReal.continuous_rpow_const (y := θ)).continuousAt.tendsto.comp hconv
        rw [ENNReal.zero_rpow_of_pos hθ_pos] at h
        exact h
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const hpow (Or.inr h2M_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun _ ↦ bot_le) (fun n ↦ ?_)
    have hsub_q : eLpNorm (f n - g) (ENNReal.ofReal q) (μR Ω) ≤ 2 * M := by
      calc eLpNorm (f n - g) (ENNReal.ofReal q) (μR Ω)
          ≤ eLpNorm (f n) (ENNReal.ofReal q) (μR Ω) + eLpNorm g (ENNReal.ofReal q) (μR Ω) :=
            eLpNorm_sub_le hq_ge1
        _ ≤ M + M := add_le_add (hM n) hg_le
        _ = 2 * M := (two_mul M).symm
    refine (eLpNorm_le_rpow_mul_rpow_interpolation hp0 hpr hrq ((hf n).sub hg)).trans ?_
    gcongr

/-- **Subcritical interpolation compactness**: for bounded `Ω ⊆ G`, `s > 0`, `1 ≤ p`, and
`1 ≤ r < q`, any sequence bounded in `W^{s,p}(G)` and uniformly bounded in `L^q(Ω)` admits a
subsequence converging strongly in `Lʳ(Ω)`. -/
theorem exists_subseq_tendsto_eLpNorm_restrict_of_bounded_r
    {N : G → ℝ} [HomogeneousGroup.IsQuasiNorm N] {Ω : Set G} (hΩ : Bornology.IsBounded Ω)
    {p s r q : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (hs : 0 < s)
    (hr : 1 ≤ r) (hrq : r < q)
    {u : ℕ → FracSobolev G N Set.univ (ENNReal.ofReal p) s} {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C)
    {M : ℝ≥0∞} (hM_top : M ≠ ∞)
    (hM : ∀ n, eLpNorm (u n).toLp (ENNReal.ofReal q)
      ((HomogeneousGroup.haarMeasure G).restrict Ω) ≤ M) :
    ∃ (v : Lp ℝ (ENNReal.ofReal p) ((HomogeneousGroup.haarMeasure G).restrict Ω)) (σ : ℕ → ℕ),
      StrictMono σ ∧
      Tendsto (fun n ↦ eLpNorm (((u (σ n)).toLp : G → ℝ) - (v : G → ℝ)) (ENNReal.ofReal r)
        ((HomogeneousGroup.haarMeasure G).restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨v, σ, hσ, hconv_p, _⟩ :=
    exists_subseq_tendsto_eLpNorm_restrict_of_bounded hΩ hp hs hC
  refine ⟨v, σ, hσ, tendsto_eLpNorm_restrict_of_tendsto_eLpNorm_p_of_bounded_q hΩ hp hr hrq
    (fun n ↦ (Lp.aestronglyMeasurable (u (σ n)).toLp).mono_measure
      (Measure.restrict_mono (subset_univ Ω) le_rfl))
    (Lp.aestronglyMeasurable v) hconv_p hM_top (fun n ↦ hM (σ n))⟩

end InterpolationCompactness

/-! ### 4. Global Diagonal Extraction (`1 < p < ∞`) -/

section DiagonalExtraction

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

private lemma tendsto_eval_of_tendsto_toWeakSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : ℕ → E} {φ : E}
    (h : Tendsto (fun n ↦ toWeakSpace ℝ E (v n)) atTop (𝓝 (toWeakSpace ℝ E φ)))
    (f : StrongDual ℝ E) :
    Tendsto (fun n ↦ f (v n)) atTop (𝓝 (f φ)) :=
  (WeakBilin.eval_continuous (topDualPairing ℝ E).flip f).continuousAt.tendsto.comp h

private lemma eq_of_forall_strongDual_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (h : ∀ f : StrongDual ℝ E, f x = f y) : x = y := by
  obtain ⟨g, _, hgn⟩ := exists_dual_vector'' (𝕜 := ℝ) (x - y)
  have hgn' : g (x - y) = ‖x - y‖ := by simpa using hgn
  have h0 : ‖x - y‖ = 0 := by rw [← hgn', map_sub, h g, sub_self]
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

private lemma tendsto_restrictToLpL_of_weak_tendsto
    {N : G → ℝ} [HomogeneousGroup.IsQuasiNorm N] {B : Set G} (hB : Bornology.IsBounded B)
    {p s : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (hs : 0 < s)
    {v : ℕ → FracSobolev G N Set.univ (ENNReal.ofReal p) s}
    {φ : FracSobolev G N Set.univ (ENNReal.ofReal p) s} {C : ℝ} (hC : ∀ n, ‖v n‖ ≤ C)
    (hweak : ∀ f : StrongDual ℝ (FracSobolev G N Set.univ (ENNReal.ofReal p) s),
      Tendsto (fun n ↦ f (v n)) atTop (𝓝 (f φ))) :
    Tendsto (fun n ↦ FracSobolev.restrictToLpL B (v n)) atTop
      (𝓝 (FracSobolev.restrictToLpL B φ)) := by
  have hS_bdd : Bornology.IsBounded (Set.range v) :=
    Metric.isBounded_iff_subset_closedBall 0 |>.2
      ⟨C, fun _ ⟨n, hn⟩ ↦ hn ▸ mem_closedBall_zero_iff.2 (hC n)⟩
  have hcomp : IsCompact (closure (FracSobolev.restrictToLpL B '' Set.range v)) :=
    isCompact_iff_totallyBounded_isComplete.2
      ⟨(isTotallyBounded_restrict_toLp_of_bounded hB hp hs hS_bdd).closure,
        isClosed_closure.isComplete⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hsub : ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ j, ε ≤ dist (FracSobolev.restrictToLpL B (v (τ j))) (FracSobolev.restrictToLpL B φ) := by
    have hstep : ∀ m : ℕ, ∃ n ≥ m,
        ε ≤ dist (FracSobolev.restrictToLpL B (v n)) (FracSobolev.restrictToLpL B φ) := hfreq
    choose next hnext_ge hnext_dist using hstep
    let τ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
    refine ⟨τ, strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hnext_ge (τ k + 1)), fun k ↦ ?_⟩
    cases k with
    | zero => exact hnext_dist 0
    | succ k => exact hnext_dist (τ k + 1)
  obtain ⟨τ, hτ_mono, hτ_dist⟩ := hsub
  obtain ⟨w, _, ρ, hρ_mono, hw⟩ := hcomp.isSeqCompact.subseq_of_frequently_in
    (Filter.Frequently.of_forall fun j ↦
      subset_closure (mem_image_of_mem _ (mem_range_self (τ j))))
  have hw_eq : w = FracSobolev.restrictToLpL B φ := by
    refine eq_of_forall_strongDual_eq fun ℓ ↦ ?_
    have h1 : Tendsto (fun j ↦ ℓ (FracSobolev.restrictToLpL B (v (τ (ρ j))))) atTop (𝓝 (ℓ w)) :=
      ℓ.continuous.continuousAt.tendsto.comp hw
    have h2 : Tendsto (fun j ↦ ℓ (FracSobolev.restrictToLpL B (v (τ (ρ j))))) atTop
        (𝓝 (ℓ (FracSobolev.restrictToLpL B φ))) :=
      (hweak (ℓ.comp (FracSobolev.restrictToLpL B))).comp
        (hτ_mono.comp hρ_mono).tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  rw [hw_eq] at hw
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hw) ε hε
  exact not_lt.2 (hτ_dist (ρ N₀)) (hN₀ N₀ le_rfl)

/-- **Global diagonal extraction on stratified Carnot groups**: for `s > 0` and `1 < p < ∞`, every
bounded sequence `(u n)` in `W^{s,p}(G)` admits a strictly monotone subsequence `σ` and a limit
`φ ∈ W^{s,p}(G)` such that:
1. `u (σ n) → φ` weakly in `W^{s,p}(G)`;
2. `(u (σ n)).toLp → φ.toLp` strongly in `Lᵖ(B)` for every bounded set `B ⊆ G`;
3. `(u (σ n)).toLp x → φ.toLp x` for `μ`-a.e. `x ∈ G`;
4. `(u (σ n)).diffQuot z → φ.diffQuot z` for `(μ × μ)`-a.e. `z ∈ G × G`. -/
theorem exists_subseq_tendsto_ae_and_local_eLpNorm
    {N : G → ℝ} [hN : HomogeneousGroup.IsQuasiNorm N]
    {p s : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] (hs : 0 < s)
    {u : ℕ → FracSobolev G N Set.univ (ENNReal.ofReal p) s} {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : FracSobolev G N Set.univ (ENNReal.ofReal p) s) (σ : ℕ → ℕ),
      StrictMono σ ∧
      (∀ f : StrongDual ℝ (FracSobolev G N Set.univ (ENNReal.ofReal p) s),
        Tendsto (fun n ↦ f (u (σ n))) atTop (𝓝 (f φ))) ∧
      (∀ B : Set G, Bornology.IsBounded B →
        Tendsto (fun n ↦ eLpNorm ((u (σ n)).toLp - φ.toLp) (ENNReal.ofReal p)
          ((HomogeneousGroup.haarMeasure G).restrict B)) atTop (𝓝 0)) ∧
      (∀ᵐ x ∂HomogeneousGroup.haarMeasure G,
        Tendsto (fun n ↦ (u (σ n)).toLp x) atTop (𝓝 (φ.toLp x))) ∧
      (∀ᵐ z ∂((HomogeneousGroup.haarMeasure G).prod (HomogeneousGroup.haarMeasure G)),
        Tendsto (fun n ↦ (u (σ n)).diffQuot z) atTop (𝓝 (φ.diffQuot z))) := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hp_gt1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_lt_ofReal_iff hp0 |>.2 hp
  obtain ⟨φ, σ₀, hσ₀_mono, hweak₀⟩ :=
    FracSobolev.exists_weak_tendsto_subseq hp_gt1 ENNReal.ofReal_ne_top hC
  have hweak_eval₀ : ∀ f : StrongDual ℝ (FracSobolev G N Set.univ (ENNReal.ofReal p) s),
      Tendsto (fun n ↦ f (u (σ₀ n))) atTop (𝓝 (f φ)) :=
    fun f ↦ tendsto_eval_of_tendsto_toWeakSpace hweak₀ f
  have hlocal₀ : ∀ B : Set G, Bornology.IsBounded B →
      Tendsto (fun n ↦ eLpNorm ((u (σ₀ n)).toLp - φ.toLp) (ENNReal.ofReal p) (μR B))
        atTop (𝓝 0) := fun B hB ↦ by
    have hnorm := tendsto_iff_norm_sub_tendsto_zero.1
      (tendsto_restrictToLpL_of_weak_tendsto hB hp1 hs (fun n ↦ hC (σ₀ n)) hweak_eval₀)
    have hofReal : Tendsto (fun n ↦
        ENNReal.ofReal ‖FracSobolev.restrictToLpL B (u (σ₀ n)) -
          FracSobolev.restrictToLpL B φ‖) atTop (𝓝 0) := by
      have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
      rw [ENNReal.ofReal_zero] at h
      exact h
    refine hofReal.congr fun n ↦ ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    refine eLpNorm_congr_ae ?_
    have hsub_lp : (((u (σ₀ n)).toLp - φ.toLp : Lp ℝ _ (μR Set.univ)) : G → ℝ) =ᵐ[μR B]
        fun x ↦ (u (σ₀ n)).toLp x - φ.toLp x :=
      (Lp.coeFn_sub (u (σ₀ n)).toLp φ.toLp).filter_mono
        (ae_mono (Measure.restrict_mono (subset_univ B) le_rfl))
    filter_upwards [Lp.coeFn_sub (FracSobolev.restrictToLpL B (u (σ₀ n)))
        (FracSobolev.restrictToLpL B φ),
      FracSobolev.restrictToLpL_ae B (u (σ₀ n)), FracSobolev.restrictToLpL_ae B φ,
      hsub_lp] with x hx1 hx2 hx3 hx4
    rw [hx1, Pi.sub_apply, hx2, hx3, hx4]
  -- Extract a fast subsequence along exhausting quasi-balls B_k = quasiBall N 1 (k + 1)
  let B : ℕ → Set G := fun k ↦ HomogeneousGroup.quasiBall N 1 ((k : ℝ) + 1)
  have hlint_tendsto : ∀ k : ℕ,
      Tendsto (fun n ↦ ∫⁻ x in B k, ‖(u (σ₀ n)).toLp x - φ.toLp x‖ₑ ^ p ∂μG G) atTop (𝓝 0) := by
    intro k
    have h1 := (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp
      (hlocal₀ (B k) (isBounded_quasiBall N 1 _))
    rw [ENNReal.zero_rpow_of_pos hp0] at h1
    refine h1.congr fun n ↦ ?_
    have hsub_ae : (((u (σ₀ n)).toLp - φ.toLp : Lp ℝ _ (μR Set.univ)) : G → ℝ) =ᵐ[μR (B k)]
        fun x ↦ (u (σ₀ n)).toLp x - φ.toLp x :=
      (Lp.coeFn_sub (u (σ₀ n)).toLp φ.toLp).filter_mono
        (ae_mono (Measure.restrict_mono (subset_univ (B k)) le_rfl))
    have hmeas : AEStronglyMeasurable
        (((u (σ₀ n)).toLp - φ.toLp : Lp ℝ _ (μR Set.univ)) : G → ℝ) (μR (B k)) :=
      (Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_mono (subset_univ (B k)) le_rfl)
    dsimp only [Function.comp_apply]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top hmeas,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
    exact lintegral_congr_ae (hsub_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hpick : ∀ k m : ℕ, ∃ n ≥ m,
      ∫⁻ x in B k, ‖(u (σ₀ n)).toLp x - φ.toLp x‖ₑ ^ p ∂μG G ≤ (2⁻¹ : ℝ≥0∞) ^ k := fun k m ↦ by
    have hpos : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ k := ENNReal.pow_pos (by simp) k
    have hev := ENNReal.tendsto_nhds_zero.1 (hlint_tendsto k) _ hpos
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    exact ⟨max m N₀, le_max_left _ _, hN₀ _ (le_max_right _ _)⟩
  choose pick hpick_ge hpick_le using hpick
  let τ : ℕ → ℕ := Nat.rec (pick 0 0) (fun k prev ↦ pick (k + 1) (prev + 1))
  have hτ_mono : StrictMono τ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hpick_ge (k + 1) (τ k + 1))
  have hτ_le : ∀ k : ℕ,
      ∫⁻ x in B k, ‖(u (σ₀ (τ k))).toLp x - φ.toLp x‖ₑ ^ p ∂μG G ≤ (2⁻¹ : ℝ≥0∞) ^ k := fun k ↦ by
    cases k with
    | zero => exact hpick_le 0 0
    | succ k => exact hpick_le (k + 1) (τ k + 1)
  let σ : ℕ → ℕ := σ₀ ∘ τ
  have hσ_mono : StrictMono σ := hσ₀_mono.comp hτ_mono
  have hae_u : ∀ᵐ x ∂μG G, Tendsto (fun n ↦ (u (σ n)).toLp x) atTop (𝓝 (φ.toLp x)) := by
    have hae_Bk : ∀ m : ℕ, ∀ᵐ x ∂μR (B m),
        Tendsto (fun n ↦ (u (σ n)).toLp x) atTop (𝓝 (φ.toLp x)) := fun m ↦ by
      have hae_term : ∀ k : ℕ,
          AEMeasurable (fun x : G ↦ ‖(u (σ (m + k))).toLp x - φ.toLp x‖ₑ ^ p) (μR (B m)) :=
        fun k ↦
          (((Lp.aestronglyMeasurable (u (σ (m + k))).toLp).mono_measure
              (Measure.restrict_mono (subset_univ (B m)) le_rfl)).sub
            ((Lp.aestronglyMeasurable φ.toLp).mono_measure
              (Measure.restrict_mono (subset_univ (B m)) le_rfl))).eNorm.pow_const p
      have htsum_fin : ∫⁻ x in B m,
          (∑' k : ℕ, ‖(u (σ (m + k))).toLp x - φ.toLp x‖ₑ ^ p) ∂μG G ≠ ⊤ := by
        rw [lintegral_tsum hae_term]
        have hinv_ne : (1 - (2⁻¹ : ℝ≥0∞))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by simp)
        have hgeom_ne : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (m + k) ≠ ⊤ := by
          refine ne_top_of_le_ne_top hinv_ne ?_
          calc ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (m + k)
              ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := tsum_le_tsum fun k ↦ by
                rw [pow_add]
                exact mul_le_of_le_one_left bot_le (pow_le_one₀ bot_le (by norm_num))
            _ = (1 - (2⁻¹ : ℝ≥0∞))⁻¹ := ENNReal.tsum_geometric _
        refine ne_top_of_le_ne_top hgeom_ne (tsum_le_tsum fun k ↦ ?_)
        have hsub : B m ⊆ B (m + k) := fun x hx ↦ by
          rw [HomogeneousGroup.mem_quasiBall_iff] at hx ⊢
          exact hx.trans_le (by exact_mod_cast (show m + 1 ≤ m + k + 1 by omega))
        exact (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl).trans
          (hτ_le (m + k))
      have hae_lt : ∀ᵐ x ∂μR (B m),
          ∑' k : ℕ, ‖(u (σ (m + k))).toLp x - φ.toLp x‖ₑ ^ p < ⊤ :=
        ae_lt_top' (AEMeasurable.tsum hae_term) htsum_fin
      filter_upwards [hae_lt] with x hx
      have hterm0 : Tendsto (fun k ↦ ‖(u (σ (m + k))).toLp x - φ.toLp x‖ₑ ^ p) atTop (𝓝 0) :=
        ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
      have hen0 : Tendsto (fun k ↦ ‖(u (σ (m + k))).toLp x - φ.toLp x‖ₑ) atTop (𝓝 0) := by
        have h := (ENNReal.continuous_rpow_const (y := p⁻¹)).continuousAt.tendsto.comp hterm0
        rw [ENNReal.zero_rpow_of_pos (inv_pos.2 hp0)] at h
        refine h.congr fun k ↦ ?_
        dsimp only [Function.comp_apply]
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one]
      have hsub0 : Tendsto (fun k ↦ (u (σ (k + m))).toLp x) atTop (𝓝 (φ.toLp x)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hen0
        rw [ENNReal.toReal_zero] at h
        refine h.congr fun k ↦ ?_
        dsimp only [Function.comp_apply]
        rw [toReal_eNorm, add_comm]
      exact (tendsto_add_atTop_iff_nat m).1 hsub0
    rw [ae_iff]
    let S : Set G := {x : G | ¬ Tendsto (fun n ↦ (u (σ n)).toLp x) atTop (𝓝 (φ.toLp x))}
    have hcov : S ⊆ ⋃ m : ℕ, S ∩ B m := fun x hx ↦ by
      obtain ⟨m, hm⟩ := exists_nat_gt (N x)
      refine mem_iUnion.2 ⟨m, hx, ?_⟩
      rw [HomogeneousGroup.mem_quasiBall_iff, inv_one, one_mul]
      linarith
    refine measure_mono_null hcov (measure_iUnion_null fun m ↦ ?_)
    rw [← Measure.restrict_apply' (HomogeneousGroup.measurableSet_quasiBall N 1 _)]
    exact ae_iff.1 (hae_Bk m)
  have hae_diff : ∀ᵐ z ∂((μG G).prod (μG G)),
      Tendsto (fun n ↦ (u (σ n)).diffQuot z) atTop (𝓝 (φ.diffQuot z)) := by
    have hfst := (Measure.quasiMeasurePreserving_fst (μ := μG G) (ν := μG G)).ae hae_u
    have hsnd := (Measure.quasiMeasurePreserving_snd (μ := μG G) (ν := μG G)).ae hae_u
    have hprod_le : (μG G).prod (μG G) ≤ (μR Set.univ).prod (μR Set.univ) :=
      le_of_eq (by simp only [μR, Measure.restrict_univ])
    have hq_n : ∀ n : ℕ, (u (σ n)).diffQuot =ᵐ[(μG G).prod (μG G)]
        gagliardoQuotient N s p (u (σ n)).toLp := fun n ↦ by
      have h := (u (σ n)).diffQuot_ae_eq.filter_mono (ae_mono hprod_le)
      rwa [ENNReal.toReal_ofReal hp0.le] at h
    have hq_φ : φ.diffQuot =ᵐ[(μG G).prod (μG G)] gagliardoQuotient N s p φ.toLp := by
      have h := φ.diffQuot_ae_eq.filter_mono (ae_mono hprod_le)
      rwa [ENNReal.toReal_ofReal hp0.le] at h
    filter_upwards [hfst, hsnd, ae_all_iff.2 hq_n, hq_φ] with z hz1 hz2 hzn hzφ
    have hlim : Tendsto (fun n ↦ gagliardoQuotient N s p (u (σ n)).toLp z) atTop
        (𝓝 (gagliardoQuotient N s p φ.toLp z)) := by
      simp_rw [gagliardoQuotient_def]
      exact (hz1.sub hz2).div_const _
    rw [hzφ]
    exact hlim.congr fun n ↦ (hzn n).symm
  exact ⟨φ, σ, hσ_mono,
    fun f ↦ (hweak_eval₀ f).comp hτ_mono.tendsto_atTop,
    fun B hB ↦ (hlocal₀ B hB).comp hτ_mono.tendsto_atTop,
    hae_u, hae_diff⟩

end DiagonalExtraction

end PaperLib.CarnotGroup
