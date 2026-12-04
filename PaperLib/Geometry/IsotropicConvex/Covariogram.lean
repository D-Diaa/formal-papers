module

public import PaperLib.Geometry.Convex.Homothetic
public import PaperLib.Geometry.Convex.MinkowskiNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Geometry.Convex.Soltan.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Section

/-!
# The Covariogram Function of a Convex Body

Coordinate-free theory of the covariogram $g_K(x) = \mathrm{vol}(K \cap (x + K))$ for sets in
additive measure spaces and convex bodies in finite-dimensional real inner product spaces:
basic algebraic/measure API, `L²`-translation continuity, difference-body support and `tsupport`,
total mass $\int_E g_K = |K|^2$, Brunn–Minkowski $(1/n)$-concavity, bilinear and quadratic
second-moment (inertia) identities, Rogers–Shephard / Soltan simplex characterizations, and
concrete positive and negative witnesses.

## Main declarations

- `Convex.covariogram`, `Convex.covariogram_def`, `Convex.covariogram_nonneg`,
  `Convex.covariogram_zero`, `Convex.covariogram_empty`, `Convex.covariogram_mono`,
  `Convex.covariogram_le_zero`, `Convex.covariogram_eq_zero_of_notMem_sub`,
  `Convex.support_covariogram_subset_sub`, `Convex.sSup_range_covariogram`,
  `Convex.iSup_covariogram`, `Convex.covariogram_neg`, `Convex.covariogram_even`,
  `Convex.covariogram_vadd`, `Convex.covariogram_neg_set`,
  `Convex.covariogram_eq_integral_indicator`, `Convex.covariogram_image_linearEquiv`,
  `Convex.covariogram_smul`.
- `Convex.isCenteredSymmetricConvexBody_sub_self`, `Convex.exists_homothet_subset_inter_vadd`,
  `Convex.continuous_covariogram`, `Convex.integrable_covariogram`, `Convex.integral_covariogram`,
  `Convex.volume_real_mul_one_sub_gauge_pow_le_covariogram`,
  `Convex.support_covariogram_eq_interior_sub`, `Convex.tsupport_covariogram_eq_sub`.
- `Convex.concaveOn_covariogram_rpow`.
- `Convex.integrable_inner_mul_inner_mul_covariogram`, `Convex.integrable_inner_sq_mul_covariogram`,
  `Convex.integral_inner_mul_inner_mul_covariogram`,
  `Convex.integral_inner_mul_inner_mul_covariogram_of_centered`,
  `Convex.integral_inner_sq_mul_covariogram`,
  `Convex.integral_inner_sq_mul_covariogram_of_volume_eq_one`.
- `Convex.covariogram_fullSimplex`, `Convex.isSimplex_iff_covariogram_eq`,
  `Convex.isSimplex_iff_superlevel_covariogram`.
- `Convex.covariogram_Icc`, `Convex.covariogram_Icc_zero_one`,
  `Convex.Icc_zero_one_superlevel_covariogram`, `Convex.unitSquare_covariogram_ne_simplex_formula`.
-/

@[expose] public section

open Filter MeasureTheory Module Set
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace Convex
open _root_.PaperLib.Convex

/-! ### 1. Definition and basic measure/algebraic API -/

section BasicMeasureSpace

variable {E : Type*} [AddCommGroup E] [MeasureSpace E]

/-- The **covariogram** of `K ⊆ E` at `x ∈ E` is the real-valued volume
$g_K(x) = \mathrm{vol}(K \cap (x + K))$. -/
noncomputable def covariogram (K : Set E) (x : E) : ℝ := volume.real (K ∩ (x +ᵥ K))

/-- Definitional unfolding of `Convex.covariogram`. -/
theorem covariogram_def (K : Set E) (x : E) : covariogram K x = volume.real (K ∩ (x +ᵥ K)) := rfl

/-- The covariogram is pointwise nonnegative. -/
theorem covariogram_nonneg (K : Set E) (x : E) : 0 ≤ covariogram K x := measureReal_nonneg

/-- At the origin, the covariogram equals `volume.real K`. -/
@[simp, grind =]
theorem covariogram_zero (K : Set E) : covariogram K 0 = volume.real K := by
  rw [covariogram_def, zero_vadd, inter_self]

/-- The covariogram of the empty set is identically zero. -/
@[simp, grind =]
theorem covariogram_empty (x : E) : covariogram (∅ : Set E) x = 0 := by simp [covariogram_def]

/-- Monotonicity of the covariogram in `K` when the larger set has finite measure. -/
theorem covariogram_mono {K L : Set E} (hKL : K ⊆ L) (hL : volume L ≠ ⊤) (x : E) :
    covariogram K x ≤ covariogram L x :=
  measureReal_mono (inter_subset_inter hKL (Set.vadd_set_mono hKL))
    (ne_top_of_le_ne_top hL (measure_mono inter_subset_left))

/-- For a finite-measure set `K`, the covariogram is bounded above by `volume.real K`. -/
theorem covariogram_le_zero {K : Set E} (hK : volume K ≠ ⊤) (x : E) :
    covariogram K x ≤ volume.real K := measureReal_mono inter_subset_left hK

/-- The covariogram vanishes outside the Minkowski difference `K - K`. -/
theorem covariogram_eq_zero_of_notMem_sub {K : Set E} {x : E} (hx : x ∉ K - K) :
    covariogram K x = 0 := by
  have hempty : K ∩ (x +ᵥ K) = ∅ := eq_empty_iff_forall_notMem.mpr fun y ⟨hyK, hyxK⟩ ↦ by
    rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hyxK
    exact hx ⟨y, hyK, -x + y, hyxK, by abel_nf⟩
  rw [covariogram_def, hempty, measureReal_empty]

/-- The algebraic support of the covariogram is contained in the difference set `K - K`. -/
theorem support_covariogram_subset_sub (K : Set E) :
    Function.support (covariogram K) ⊆ K - K := fun _ hx ↦ by
  by_contra hnot; exact hx (covariogram_eq_zero_of_notMem_sub hnot)

/-- For a finite-measure set `K`, `sSup (Set.range (covariogram K)) = volume.real K`. -/
theorem sSup_range_covariogram {K : Set E} (hK : volume K ≠ ⊤) :
    sSup (Set.range (covariogram K)) = volume.real K :=
  IsGreatest.csSup_eq ⟨⟨0, covariogram_zero K⟩, fun _ ⟨x, hx⟩ ↦ hx ▸ covariogram_le_zero hK x⟩

/-- For a finite-measure set `K`, `⨆ x, covariogram K x = volume.real K`. -/
theorem iSup_covariogram {K : Set E} (hK : volume K ≠ ⊤) :
    ⨆ x, covariogram K x = volume.real K := sSup_range_covariogram hK

end BasicMeasureSpace

section AddInvariant

variable {E : Type*} [AddCommGroup E] [MeasureSpace E] [MeasurableAdd E]

omit [MeasureSpace E] [MeasurableAdd E] in
private lemma mem_vadd_iff_sub_mem (x y : E) (K : Set E) : y ∈ x +ᵥ K ↔ y - x ∈ K := by
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, sub_eq_add_neg, add_comm]

private lemma measure_vadd_set_eq [(volume : Measure E).IsAddLeftInvariant] (a : E) (s : Set E) :
    volume (a +ᵥ s) = volume s := by
  have hpre : a +ᵥ s = (fun y ↦ -a + y) ⁻¹' s := by
    ext y; simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_preimage]
  rw [hpre]; exact measure_preimage_add volume (-a) s

/-- The covariogram is even under an additive left-invariant measure: $g_K(-x) = g_K(x)$. -/
@[simp, grind =]
theorem covariogram_neg [(volume : Measure E).IsAddLeftInvariant] (K : Set E) (x : E) :
    covariogram K (-x) = covariogram K x := by
  have heq : K ∩ ((-x) +ᵥ K) = (-x) +ᵥ (K ∩ (x +ᵥ K)) := by
    ext y; simp only [mem_inter_iff, mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
    exact ⟨fun ⟨hy, hxy⟩ ↦ ⟨hxy, by simpa [add_assoc] using hy⟩,
      fun ⟨hxy, hy⟩ ↦ ⟨by simpa [add_assoc] using hy, hxy⟩⟩
  rw [covariogram_def, covariogram_def, heq, measureReal_def, measureReal_def, measure_vadd_set_eq]

/-- The covariogram is an even function under an additive left-invariant measure. -/
theorem covariogram_even [(volume : Measure E).IsAddLeftInvariant] (K : Set E) :
    Function.Even (covariogram K) := covariogram_neg K

/-- The covariogram is invariant under translating the set `K`. -/
@[simp, grind =]
theorem covariogram_vadd [(volume : Measure E).IsAddLeftInvariant] (a : E) (K : Set E) (x : E) :
    covariogram (a +ᵥ K) x = covariogram K x := by
  rw [covariogram_def, covariogram_def, vadd_comm x a K, ← vadd_set_inter, measureReal_def,
    measureReal_def, measure_vadd_set_eq]

/-- Reflection invariance of the covariogram when the volume measure is negation- and
left-translation-invariant. -/
@[simp, grind =]
theorem covariogram_neg_set [MeasurableNeg E] [(volume : Measure E).IsAddLeftInvariant]
    [(volume : Measure E).IsNegInvariant] (K : Set E) (x : E) :
    covariogram (-K) x = covariogram K x := by
  have heq : (-K) ∩ (x +ᵥ (-K)) = -(K ∩ ((-x) +ᵥ K)) := by
    ext y; simp only [mem_inter_iff, Set.mem_neg, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      neg_neg]
    exact and_congr_right fun _ ↦ by rw [neg_add, neg_neg]
  rw [covariogram_def, heq, measureReal_def, Measure.measure_neg, ← measureReal_def,
    ← covariogram_def, covariogram_neg]

private lemma measurableSet_inter_vadd {K : Set E} (hK : MeasurableSet K) (x : E) :
    MeasurableSet (K ∩ (x +ᵥ K)) := by
  have hpre : x +ᵥ K = (fun y ↦ -x + y) ⁻¹' K := by
    ext y; simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  exact hK.inter (hpre ▸ (measurable_const_add (-x)) hK)

/-- Indicator-integral representation: for a measurable set `K`,
$g_K(x) = \int_E \mathbf{1}_K(y)\,\mathbf{1}_{x + K}(y)\,dy$ (by convention, both sides vanish
when `K ∩ (x +ᵥ K)` has infinite measure). -/
theorem covariogram_eq_integral_indicator {K : Set E} (hK : MeasurableSet K) (x : E) :
    covariogram K x =
      ∫ y, K.indicator (1 : E → ℝ) y * (x +ᵥ K).indicator (1 : E → ℝ) y := by
  have hprod : (fun y ↦ K.indicator (1 : E → ℝ) y * (x +ᵥ K).indicator (1 : E → ℝ) y) =
      (K ∩ (x +ᵥ K)).indicator (fun _ ↦ (1 : ℝ)) := funext fun y ↦ by
    by_cases hyK : y ∈ K <;> by_cases hyx : y ∈ x +ᵥ K <;> simp [hyK, hyx]
  rw [hprod, integral_indicator_const _ (measurableSet_inter_vadd hK x), smul_eq_mul, mul_one,
    covariogram_def]

end AddInvariant

section LinearScaling

private lemma image_linearEquiv_inter_vadd {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E ≃ₗ[ℝ] F) (K : Set E) (x : E) :
    (L '' K) ∩ (L x +ᵥ (L '' K)) = L '' (K ∩ (x +ᵥ K)) := by
  ext y; obtain ⟨z, rfl⟩ := L.surjective y
  simp only [mem_inter_iff, L.injective.mem_set_image, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  exact ⟨fun ⟨hz, w, hw, hzw⟩ ↦ ⟨hz, (show -x + z = w from
      L.injective (by rw [map_add, map_neg, hzw])) ▸ hw⟩,
    fun ⟨hz, hzx⟩ ↦ ⟨hz, -x + z, hzx, by rw [map_add, map_neg]⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Equivariance of the covariogram under a linear equivalence `T : E ≃ₗ[ℝ] E`:
$g_{T(K)}(Tx) = |\det T|\,g_K(x)$. -/
theorem covariogram_image_linearEquiv (T : E ≃ₗ[ℝ] E) (K : Set E) (x : E) :
    covariogram (T '' K) (T x) = |LinearMap.det (T : E →ₗ[ℝ] E)| * covariogram K x := by
  rw [covariogram_def, covariogram_def, image_linearEquiv_inter_vadd, measureReal_def,
    measureReal_def]
  change (volume (⇑(T : E →ₗ[ℝ] E) '' (K ∩ (x +ᵥ K)))).toReal = _
  rw [Measure.addHaar_image_linearMap, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Positive scaling law: for $c > 0$, $g_{c K}(c x) = c^{\dim E} g_K(x)$. -/
theorem covariogram_smul {c : ℝ} (hc : 0 < c) (K : Set E) (x : E) :
    covariogram (c • K) (c • x) = c ^ (Module.finrank ℝ E) * covariogram K x := by
  let T : E ≃ₗ[ℝ] E := LinearEquiv.smulOfNeZero ℝ E c hc.ne'
  change covariogram (T '' K) (T x) = _
  rw [covariogram_image_linearEquiv]
  have hdet : LinearMap.det (T : E →ₗ[ℝ] E) = c ^ (Module.finrank ℝ E) := by
    change LinearMap.det (c • (LinearMap.id : E →ₗ[ℝ] E)) = _; simp
  rw [hdet, abs_of_nonneg (pow_nonneg hc.le _)]

end LinearScaling

/-! ### 2. Difference body, continuity, support, and total integral -/

section DifferenceBody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a compact convex set `K` with nonempty interior, `K - K` is a centered symmetric
convex body. -/
theorem isCenteredSymmetricConvexBody_sub_self {K : Set E} (hK_cpt : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty) :
    IsCenteredSymmetricConvexBody (K - K) := by
  have hsub_cpt : IsCompact (K - K) := by rw [sub_eq_add_neg]; exact hK_cpt.add hK_cpt.neg
  refine ⟨hK_conv.sub hK_conv, hsub_cpt.isClosed, hsub_cpt.isBounded, ?_, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hK_int
    have hsub : (-x₀) +ᵥ interior K ⊆ K - K := fun _ ⟨y, hy, hyz⟩ ↦ hyz ▸
      ⟨y, interior_subset hy, x₀, interior_subset hx₀, by
        simp [vadd_eq_add, add_comm, sub_eq_add_neg]⟩
    exact interior_maximal hsub (isOpen_interior.vadd (-x₀)) ⟨x₀, hx₀, by simp [vadd_eq_add]⟩
  · rintro _ ⟨p, hp, q, hq, rfl⟩; exact ⟨q, hq, p, hp, by simp [neg_sub]⟩

/-- Homothety inclusion inside the self-intersection: for compact convex `K` with nonempty
interior and `x ∈ K - K` (`t = gauge (K - K) x`), there exists `p ∈ K` with
`t • p +ᵥ (1 - t) • K ⊆ K ∩ (x +ᵥ K)`. -/
theorem exists_homothet_subset_inter_vadd {K : Set E} (hK_cpt : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty) {x : E} (hx : x ∈ K - K) :
    ∃ p ∈ K, (gauge (K - K) x) • p +ᵥ (1 - gauge (K - K) x) • K ⊆ K ∩ (x +ᵥ K) := by
  have hΩ := isCenteredSymmetricConvexBody_sub_self hK_cpt hK_conv hK_int
  set t : ℝ := gauge (K - K) x
  have ht0 : 0 ≤ t := gauge_nonneg x
  have ht1 : t ≤ 1 := hΩ.mem_iff_gauge_le_one.mp hx
  rcases eq_or_lt_of_le ht0 with ht_eq | ht_pos
  · obtain ⟨p, hp⟩ := hK_int
    exact ⟨p, interior_subset hp, by rw [← ht_eq, hΩ.gauge_eq_zero_iff.mp ht_eq.symm]; simp⟩
  · have ht_mem : t⁻¹ • x ∈ K - K := by
      rw [hΩ.mem_iff_gauge_le_one, hΩ.gauge_smul, abs_of_pos (inv_pos.mpr ht_pos),
        inv_mul_cancel₀ ht_pos.ne']
    obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_sub.mp ht_mem
    have hxeq : x = t • (p - q) := by rw [show p - q = t⁻¹ • x from hpq, smul_inv_smul₀ ht_pos.ne']
    refine ⟨p, hp, ?_⟩
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [vadd_eq_add] using hK_conv hp hk ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
    · rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, hxeq]
      have halg : -(t • (p - q)) + (t • p +ᵥ (1 - t) • k) = t • q + (1 - t) • k := by
        simp only [vadd_eq_add, smul_sub]; abel
      rw [halg]; exact hK_conv hq hk ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)

end DifferenceBody

section ContinuityAndIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma volume_real_pos_of_nonempty_interior {K : Set E} (hK_fin : volume K ≠ ⊤)
    (hK_int : (interior K).Nonempty) : 0 < volume.real K :=
  measureReal_def .. ▸ ENNReal.toReal_pos
    (lt_of_lt_of_le (isOpen_interior.measure_pos volume hK_int) (measure_mono interior_subset)).ne'
    hK_fin

private lemma volume_real_vadd_smul_of_nonneg (v : E) {r : ℝ} (hr : 0 ≤ r) (K : Set E) :
    volume.real (v +ᵥ r • K) = volume.real K * r ^ (Module.finrank ℝ E) := by
  rw [measureReal_def, measure_vadd_set_eq, Measure.addHaar_smul_of_nonneg volume hr K,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _), ← measureReal_def, mul_comm]

private lemma lintegral_prod_indicator_sub {K : Set E} (hK : MeasurableSet K) :
    ∫⁻ p : E × E,
      K.indicator (1 : E → ℝ≥0∞) p.2 * K.indicator (1 : E → ℝ≥0∞) (p.2 - p.1)
      ∂(volume.prod volume) = volume K * volume K := by
  have hmeas : Measurable (fun p : E × E ↦
      K.indicator (1 : E → ℝ≥0∞) p.2 * K.indicator (1 : E → ℝ≥0∞) (p.2 - p.1)) :=
    ((measurable_const.indicator hK).comp measurable_snd).mul
      ((measurable_const.indicator hK).comp (measurable_snd.sub measurable_fst))
  rw [lintegral_prod _ hmeas.aemeasurable, lintegral_lintegral_swap hmeas.aemeasurable]
  calc ∫⁻ y, ∫⁻ x, K.indicator (1 : E → ℝ≥0∞) y * K.indicator (1 : E → ℝ≥0∞) (y - x)
      = ∫⁻ y, K.indicator (1 : E → ℝ≥0∞) y * ∫⁻ x, K.indicator (1 : E → ℝ≥0∞) (y - x) :=
        lintegral_congr fun y ↦ lintegral_const_mul _
          ((measurable_const.indicator hK).comp (measurable_const.sub measurable_id))
    _ = ∫⁻ y, K.indicator (1 : E → ℝ≥0∞) y * volume K := lintegral_congr fun y ↦ by
        rw [lintegral_sub_left_eq_self (K.indicator (1 : E → ℝ≥0∞)) y, lintegral_indicator_one hK]
    _ = (∫⁻ y, K.indicator (1 : E → ℝ≥0∞) y) * volume K :=
        lintegral_mul_const _ (measurable_const.indicator hK)
    _ = volume K * volume K := by rw [lintegral_indicator_one hK]

/-- **Continuity of the covariogram**: for any null-measurable finite-measure set `K`,
`covariogram K` is continuous. -/
theorem continuous_covariogram {K : Set E} (hK : NullMeasurableSet K volume)
    (hK_fin : volume K ≠ ⊤) : Continuous (covariogram K) := by
  have hg_mem : MemLp (K.indicator (fun _ : E ↦ (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 hK (1 : ℝ) (Or.inr hK_fin)
  let f : Lp ℝ 2 volume := hg_mem.toLp (K.indicator (fun _ : E ↦ (1 : ℝ)))
  have hcont : Continuous (fun x : E ↦ ⟪f, Measure.translateLp volume 2 (-x) f⟫) :=
    continuous_const.inner
      ((Measure.continuous_translateLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) f).comp continuous_neg)
  refine hcont.congr fun x ↦ ?_
  rw [L2.inner_def]
  have hf : ⇑f =ᵐ[volume] K.indicator (fun _ : E ↦ (1 : ℝ)) := hg_mem.coeFn_toLp
  have htr : ⇑(Measure.translateLp volume 2 (-x) f) =ᵐ[volume]
      (x +ᵥ K).indicator (fun _ : E ↦ (1 : ℝ)) := by
    filter_upwards [Measure.coeFn_translateLp (mu := (volume : Measure E)) (p := 2) (-x) f,
      (measurePreserving_add_right (volume : Measure E) (-x)).quasiMeasurePreserving.ae_eq_comp hf]
      with y hy1 hy2
    rw [hy1, Function.comp_apply]; rw [Function.comp_apply, Function.comp_apply] at hy2; rw [hy2]
    have hiff : y ∈ x +ᵥ K ↔ y + (-x) ∈ K := by
      rw [mem_vadd_iff_sub_mem, sub_eq_add_neg]
    by_cases hy : y ∈ x +ᵥ K <;> [simp [hy, hiff.mp hy]; simp [hy, mt hiff.mpr hy]]
  have hae : (fun y ↦ ⟪f y, (Measure.translateLp volume 2 (-x) f) y⟫) =ᵐ[volume]
      (K ∩ (x +ᵥ K)).indicator (fun _ : E ↦ (1 : ℝ)) := by
    filter_upwards [hf, htr] with y hyf hytr
    rw [hyf, hytr]; by_cases h1 : y ∈ K <;> by_cases h2 : y ∈ x +ᵥ K <;> simp [h1, h2]
  have hK' : NullMeasurableSet (K ∩ (x +ᵥ K)) volume :=
    hK.inter ((by ext y; simp [mem_vadd_iff_sub_mem, sub_eq_add_neg] :
        x +ᵥ K = (fun y ↦ y + (-x)) ⁻¹' K) ▸ hK.preimage
      (measurePreserving_add_right (volume : Measure E) (-x)).quasiMeasurePreserving)
  obtain ⟨S, _, hS_meas, hS_ae⟩ := hK'.exists_measurable_superset_ae_eq
  have hind : (K ∩ (x +ᵥ K)).indicator (fun _ : E ↦ (1 : ℝ)) =ᵐ[volume]
      S.indicator (fun _ : E ↦ (1 : ℝ)) := by
    filter_upwards [hS_ae] with y hy
    by_cases h : y ∈ K ∩ (x +ᵥ K) <;> simp [h, hy]
  rw [integral_congr_ae (hae.trans hind), integral_indicator_const _ hS_meas, smul_eq_mul, mul_one,
    covariogram_def, measureReal_def, measureReal_def, measure_congr hS_ae]

private lemma lintegral_covariogram {K : Set E} (hK : MeasurableSet K) (hK_fin : volume K ≠ ⊤) :
    ∫⁻ x, ENNReal.ofReal (covariogram K x) = volume K * volume K := by
  have hval (x : E) : ENNReal.ofReal (covariogram K x) =
      ∫⁻ y, K.indicator (1 : E → ℝ≥0∞) y * K.indicator (1 : E → ℝ≥0∞) (y - x) := by
    rw [covariogram_def, measureReal_def,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top hK_fin (measure_mono inter_subset_left))]
    have hEq : (fun y ↦ K.indicator (1 : E → ℝ≥0∞) y * K.indicator (1 : E → ℝ≥0∞) (y - x)) =
        (K ∩ (x +ᵥ K)).indicator (1 : E → ℝ≥0∞) := funext fun y ↦ by
      by_cases h1 : y ∈ K <;> by_cases h2 : y ∈ x +ᵥ K
      · simp [h1, h2, (mem_vadd_iff_sub_mem x y K).mp h2]
      · simp [h1, h2, mt (mem_vadd_iff_sub_mem x y K).mpr h2]
      · simp [h1]
      · simp [h1]
    rw [hEq, lintegral_indicator_one (measurableSet_inter_vadd hK x)]
  simp_rw [hval]
  have hmeas : Measurable (fun p : E × E ↦
      K.indicator (1 : E → ℝ≥0∞) p.2 * K.indicator (1 : E → ℝ≥0∞) (p.2 - p.1)) :=
    ((measurable_const.indicator hK).comp measurable_snd).mul
      ((measurable_const.indicator hK).comp (measurable_snd.sub measurable_fst))
  rw [← lintegral_prod _ hmeas.aemeasurable, lintegral_prod_indicator_sub hK]

/-- For a measurable finite-measure set `K`, `covariogram K` is integrable. -/
theorem integrable_covariogram {K : Set E} (hK : MeasurableSet K) (hK_fin : volume K ≠ ⊤) :
    Integrable (covariogram K) volume := by
  refine ⟨(continuous_covariogram hK.nullMeasurableSet hK_fin).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral,
    show (fun x ↦ ‖covariogram K x‖ₑ) = fun x ↦ ENNReal.ofReal (covariogram K x) from
      funext fun x ↦ Real.eNorm_eq_ofReal (covariogram_nonneg K x),
    lintegral_covariogram hK hK_fin]
  exact ENNReal.mul_lt_top hK_fin.lt_top hK_fin.lt_top

/-- **Total-mass identity**: for any measurable finite-measure set `K`,
$\int_E g_K(x)\,dx = |K|^2$. -/
theorem integral_covariogram {K : Set E} (hK : MeasurableSet K) (hK_fin : volume K ≠ ⊤) :
    ∫ x, covariogram K x = (volume.real K) ^ 2 := by
  have heq := ofReal_integral_eq_lintegral_ofReal (integrable_covariogram hK hK_fin)
    (Eventually.of_forall (covariogram_nonneg K))
  rw [lintegral_covariogram hK hK_fin] at heq
  have h := congrArg ENNReal.toReal heq
  rwa [ENNReal.toReal_ofReal (integral_nonneg (covariogram_nonneg K)), ENNReal.toReal_mul,
    ← measureReal_def, ← sq] at h

/-- **Universal Rogers–Shephard lower bound**: for any compact convex set `K` with nonempty
interior and every $x \in K - K$, $|K|\,(1 - \mathrm{gauge}_{K - K}(x))^{\dim E} \le g_K(x)$. -/
theorem volume_real_mul_one_sub_gauge_pow_le_covariogram {K : Set E} (hK_cpt : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty) {x : E} (hx : x ∈ K - K) :
    volume.real K * (1 - gauge (K - K) x) ^ (Module.finrank ℝ E) ≤ covariogram K x := by
  have hΩ := isCenteredSymmetricConvexBody_sub_self hK_cpt hK_conv hK_int
  set t : ℝ := gauge (K - K) x
  have ht_le : t ≤ 1 := hΩ.mem_iff_gauge_le_one.mp hx
  rcases eq_or_lt_of_le ht_le with ht1 | _
  · rcases eq_or_ne (Module.finrank ℝ E) 0 with hdim0 | hdim
    · have : Subsingleton E := Module.finrank_zero_iff.mp hdim0
      have ht0 : t = 0 := by simp [t, Subsingleton.elim x 0]
      linarith
    · rw [ht1, sub_self, zero_pow hdim, mul_zero]; exact covariogram_nonneg K x
  · obtain ⟨p, _, hsub⟩ := exists_homothet_subset_inter_vadd hK_cpt hK_conv hK_int hx
    rw [covariogram_def, ← volume_real_vadd_smul_of_nonneg (t • p) (sub_nonneg.mpr ht_le) K]
    exact measureReal_mono hsub
      (ne_top_of_le_ne_top hK_cpt.measure_lt_top.ne (measure_mono inter_subset_left))

/-- For a compact convex body `K` with nonempty interior, the algebraic support of `covariogram K`
equals the interior of the difference body `K - K`. -/
theorem support_covariogram_eq_interior_sub {K : Set E} (hK_cpt : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty) :
    Function.support (covariogram K) = interior (K - K) := by
  have hΩ := isCenteredSymmetricConvexBody_sub_self hK_cpt hK_conv hK_int
  have hvol_pos := volume_real_pos_of_nonempty_interior hK_cpt.measure_lt_top.ne hK_int
  ext x; constructor
  · intro hx
    have hx_sub : x ∈ K - K := support_covariogram_subset_sub K hx
    by_contra hx_not_int
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (hK_conv.sub hK_conv).interior
      isOpen_interior hx_not_int
    let ν : E := (InnerProductSpace.toDual ℝ E).symm f
    have hf_eq (z : E) : f z = ⟪ν, z⟫ := by simp [ν]
    have hν_ne : ν ≠ 0 := fun h0 ↦ by
      have hlt := hf 0 hΩ.zero_mem_interior; simp [hf_eq, h0] at hlt
    have hcl : closure (interior (K - K)) = K - K := by
      rw [(hK_conv.sub hK_conv).closure_interior_eq_closure_of_nonempty_interior
        ⟨0, hΩ.zero_mem_interior⟩, hΩ.isClosed.closure_eq]
    have hle : ∀ z ∈ K - K, ⟪z, ν⟫ ≤ ⟪x, ν⟫ := fun z hz ↦ by
      have hsub_cl : interior (K - K) ⊆ {w : E | ⟪w, ν⟫ ≤ ⟪x, ν⟫} := fun w hw ↦ by
        have hlt := hf w hw
        rw [hf_eq, hf_eq, real_inner_comm w ν, real_inner_comm x ν] at hlt
        exact hlt.le
      exact closure_minimal hsub_cl
        (isClosed_le (continuous_id.inner continuous_const) continuous_const) (by rwa [hcl])
    obtain ⟨p₀, hp₀, q₀, hq₀, rfl⟩ := Set.mem_sub.mp hx_sub
    have hsub_hyp : K ∩ ((p₀ - q₀) +ᵥ K) ⊆ {y : E | ⟪y, ν⟫ = ⟪p₀, ν⟫} := fun y ⟨hyK, hyx⟩ ↦ by
      rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hyx
      have hle1 := hle _ ⟨p₀, hp₀, -(p₀ - q₀) + y, hyx, rfl⟩
      have hle2 := hle _ ⟨y, hyK, q₀, hq₀, rfl⟩
      have hlin : ⟪p₀ - (-(p₀ - q₀) + y), ν⟫ = ⟪p₀, ν⟫ + ⟪p₀ - q₀, ν⟫ - ⟪y, ν⟫ := by
        rw [sub_eq_add_neg, neg_add, neg_neg, inner_add_left, inner_add_left, inner_neg_left]; ring
      rw [hlin] at hle1; rw [inner_sub_left y q₀ ν, inner_sub_left p₀ q₀ ν] at hle2
      change ⟪y, ν⟫ = ⟪p₀, ν⟫; linarith
    have hnull : volume (K ∩ ((p₀ - q₀) +ᵥ K)) = 0 :=
      measure_mono_null hsub_hyp (Measure.addHaar_setOf_inner_eq volume hν_ne ⟪p₀, ν⟫)
    exact hx (by rw [covariogram_def, measureReal_def, hnull, ENNReal.toReal_zero])
  · intro hx_int
    exact ((mul_pos hvol_pos (pow_pos (sub_pos.mpr
      (hΩ.mem_interior_iff_gauge_lt_one.mp hx_int)) _)).trans_le
      (volume_real_mul_one_sub_gauge_pow_le_covariogram hK_cpt hK_conv hK_int
        (interior_subset hx_int))).ne'

/-- For a compact convex body `K` with nonempty interior, `tsupport (covariogram K) = K - K`. -/
theorem tsupport_covariogram_eq_sub {K : Set E} (hK_cpt : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty) :
    tsupport (covariogram K) = K - K := by
  have hΩ := isCenteredSymmetricConvexBody_sub_self hK_cpt hK_conv hK_int
  rw [tsupport, support_covariogram_eq_interior_sub hK_cpt hK_conv hK_int,
    (hK_conv.sub hK_conv).closure_interior_eq_closure_of_nonempty_interior
      ⟨0, hΩ.zero_mem_interior⟩, hΩ.isClosed.closure_eq]

end ContinuityAndIntegral

/-! ### 3. `(1/n)`-concavity via Brunn–Minkowski -/

section Concavity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Brunn–Minkowski $(1/n)$-concavity**: for any finite-volume convex set `K`,
$y \mapsto g_K(y)^{1/\dim E}$ is concave on `K - K`. -/
theorem concaveOn_covariogram_rpow {K : Set E} (hK_conv : Convex ℝ K) (hK_fin : volume K ≠ ⊤) :
    ConcaveOn ℝ (K - K) (fun y : E ↦ covariogram K y ^ (Module.finrank ℝ E : ℝ)⁻¹) := by
  let S : Set (E × E) := {p : E × E | p.2 ∈ K ∧ p.2 - p.1 ∈ K}
  have hS_conv : Convex ℝ S := fun ⟨y₁, x₁⟩ ⟨hx₁, hxy₁⟩ ⟨y₂, x₂⟩ ⟨hx₂, hxy₂⟩ a b ha hb hab ↦
    ⟨hK_conv hx₁ hx₂ ha hb hab, by
      change (a • x₁ + b • x₂) - (a • y₁ + b • y₂) ∈ K
      rw [show (a • x₁ + b • x₂) - (a • y₁ + b • y₂) = a • (x₁ - y₁) + b • (x₂ - y₂) by
        rw [smul_sub, smul_sub]; abel]
      exact hK_conv hxy₁ hxy₂ ha hb hab⟩
  have hfib (y : E) : Prod.mk y ⁻¹' S = K ∩ (y +ᵥ K) := by
    ext x; simp only [S, mem_preimage, mem_ofPred_eq, mem_inter_iff, mem_vadd_iff_sub_mem]
  have hfst : Prod.fst '' S = K - K := by
    ext y
    exact ⟨fun ⟨⟨y', x⟩, ⟨hx, hxy⟩, h⟩ ↦ h ▸ ⟨x, hx, x - y', hxy, sub_sub_cancel x y'⟩,
      fun ⟨x, hx, z, hz, h⟩ ↦ h ▸ ⟨(x - z, x), ⟨hx, by simpa using hz⟩, rfl⟩⟩
  have hconc := hS_conv.concaveOn_volume_real_preimage_prodMk_rpow fun y ↦
    hfib y ▸ ne_top_of_le_ne_top hK_fin (measure_mono inter_subset_left)
  rw [hfst] at hconc
  exact hconc.congr fun y _ ↦ by dsimp only; rw [hfib y, ← covariogram_def]

end Concavity

/-! ### 4. Second-moment / inertia identities -/

section InertiaIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_inner_mul_inner_le {x u v : E} {M : ℝ} (hM : 0 ≤ M) (hx : ‖x‖ ≤ M) :
    |⟪x, u⟫ * ⟪x, v⟫| ≤ M ^ 2 * ‖u‖ * ‖v‖ := by
  rw [abs_mul]
  calc |⟪x, u⟫| * |⟪x, v⟫|
      ≤ (M * ‖u‖) * (M * ‖v‖) := mul_le_mul
        ((abs_real_inner_le_norm x u).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg u)))
        ((abs_real_inner_le_norm x v).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg v)))
        (abs_nonneg _) (by positivity)
    _ = M ^ 2 * ‖u‖ * ‖v‖ := by ring

private lemma integrableOn_inner_of_isBounded {K : Set E} (hK_meas : MeasurableSet K)
    (hK_bdd : Bornology.IsBounded K) (u : E) : IntegrableOn (fun y : E ↦ ⟪y, u⟫) K volume := by
  obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : E)
  refine (integrableOn_const (C := max R 0 * ‖u‖) hK_bdd.measure_lt_top.ne).mono'
    (continuous_id.inner continuous_const).aestronglyMeasurable
    (ae_restrict_of_forall_mem hK_meas fun y hy ↦ Real.norm_eq_abs _ ▸
      (abs_real_inner_le_norm y u).trans (mul_le_mul_of_nonneg_right
        ((mem_closedBall_zero_iff.mp (hR hy)).trans (le_max_left R 0)) (norm_nonneg u)))

/-- Integrability of `x ↦ ⟪x, u⟫ * ⟪x, v⟫ * covariogram K x` for measurable bounded `K`. -/
theorem integrable_inner_mul_inner_mul_covariogram {K : Set E} (hK_meas : MeasurableSet K)
    (hK_bdd : Bornology.IsBounded K) (u v : E) :
    Integrable (fun x : E ↦ ⟪x, u⟫ * ⟪x, v⟫ * covariogram K x) volume := by
  obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : E)
  have hfin : volume K ≠ ⊤ := hK_bdd.measure_lt_top.ne
  have hcont : Continuous (fun x : E ↦ ⟪x, u⟫ * ⟪x, v⟫ * covariogram K x) :=
    ((continuous_id.inner continuous_const).mul (continuous_id.inner continuous_const)).mul
      (continuous_covariogram hK_meas.nullMeasurableSet hfin)
  refine ((integrable_covariogram hK_meas hfin).const_mul ((2 * max R 0) ^ 2 * ‖u‖ * ‖v‖)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ K - K
  · obtain ⟨p, hp, q, hq, rfl⟩ := Set.mem_sub.mp hx
    have hnorm : ‖p - q‖ ≤ 2 * max R 0 := (norm_sub_le p q).trans <| by
      linarith [(mem_closedBall_zero_iff.mp (hR hp)).trans (le_max_left R 0),
        (mem_closedBall_zero_iff.mp (hR hq)).trans (le_max_left R 0)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (covariogram_nonneg K _)]
    exact mul_le_mul_of_nonneg_right
      (abs_inner_mul_inner_le (mul_nonneg zero_le_two (le_max_right R 0)) hnorm)
      (covariogram_nonneg K _)
  · rw [covariogram_eq_zero_of_notMem_sub hx, mul_zero, mul_zero, norm_zero]

/-- Integrability of `x ↦ ⟪x, θ⟫ ^ 2 * covariogram K x` for measurable bounded `K`. -/
theorem integrable_inner_sq_mul_covariogram {K : Set E} (hK_meas : MeasurableSet K)
    (hK_bdd : Bornology.IsBounded K) (θ : E) :
    Integrable (fun x : E ↦ ⟪x, θ⟫ ^ 2 * covariogram K x) volume := by
  simpa only [sq] using integrable_inner_mul_inner_mul_covariogram hK_meas hK_bdd θ θ

private lemma integrable_prod_inner_indicator {K : Set E} (hK_meas : MeasurableSet K)
    (hK_bdd : Bornology.IsBounded K) (u v : E) :
    Integrable (fun p : E × E ↦
      ⟪p.1, u⟫ * ⟪p.1, v⟫ * (K.indicator (1 : E → ℝ) p.2 * K.indicator (1 : E → ℝ) (p.2 - p.1)))
      (volume.prod volume) := by
  obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : E)
  have hfin : volume K ≠ ⊤ := hK_bdd.measure_lt_top.ne
  have hmeas : Measurable (fun p : E × E ↦
      ⟪p.1, u⟫ * ⟪p.1, v⟫ * (K.indicator (1 : E → ℝ) p.2 * K.indicator (1 : E → ℝ) (p.2 - p.1))) :=
    (((continuous_fst.inner continuous_const).mul
      (continuous_fst.inner continuous_const)).measurable).mul
      (((measurable_const.indicator hK_meas).comp measurable_snd).mul
        ((measurable_const.indicator hK_meas).comp (measurable_snd.sub measurable_fst)))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  let C : ℝ := (2 * max R 0) ^ 2 * ‖u‖ * ‖v‖
  have hpm : Measurable (fun p : E × E ↦
      K.indicator (1 : E → ℝ≥0∞) p.2 * K.indicator (1 : E → ℝ≥0∞) (p.2 - p.1)) :=
    ((measurable_const.indicator hK_meas).comp measurable_snd).mul
      ((measurable_const.indicator hK_meas).comp (measurable_snd.sub measurable_fst))
  have hbound : ∀ p : E × E,
      ‖⟪p.1, u⟫ * ⟪p.1, v⟫ *
        (K.indicator (1 : E → ℝ) p.2 * K.indicator (1 : E → ℝ) (p.2 - p.1))‖ₑ ≤
      ENNReal.ofReal C *
        (K.indicator (1 : E → ℝ≥0∞) p.2 * K.indicator (1 : E → ℝ≥0∞) (p.2 - p.1)) := by
    rintro ⟨x, y⟩
    by_cases hyK : y ∈ K
    · by_cases hyx : y - x ∈ K
      · have hx_norm : ‖x‖ ≤ 2 * max R 0 := by
          have := norm_sub_le y (y - x); rw [sub_sub_cancel] at this
          linarith [(mem_closedBall_zero_iff.mp (hR hyK)).trans (le_max_left R 0),
            (mem_closedBall_zero_iff.mp (hR hyx)).trans (le_max_left R 0)]
        simp only [hyK, hyx, indicator_of_mem, Pi.one_apply, mul_one, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal
          (abs_inner_mul_inner_le (mul_nonneg zero_le_two (le_max_right R 0)) hx_norm)
      · simp [hyK, hyx]
    · simp [hyK]
  calc ∫⁻ p, _ ∂(volume.prod volume)
      ≤ ∫⁻ p, ENNReal.ofReal C *
          (K.indicator (1 : E → ℝ≥0∞) p.2 * K.indicator (1 : E → ℝ≥0∞) (p.2 - p.1))
          ∂(volume.prod volume) := lintegral_mono hbound
    _ = ENNReal.ofReal C * (volume K * volume K) := by
        rw [lintegral_const_mul _ hpm, lintegral_prod_indicator_sub hK_meas]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hfin.lt_top hfin.lt_top)

/-- **General bilinear inertia identity for the covariogram**: for any measurable bounded set `K`
and any vectors `u, v ∈ E`,
$$\int_E \langle x, u \rangle \langle x, v \rangle g_K(x)\,dx
  = 2 |K| \int_K \langle y, u \rangle \langle y, v \rangle\,dy
  - 2 \left\langle \int_K y\,dy, u \right\rangle \left\langle \int_K y\,dy, v \right\rangle.$$ -/
theorem integral_inner_mul_inner_mul_covariogram {K : Set E} (hK_meas : MeasurableSet K)
    (hK_bdd : Bornology.IsBounded K) (u v : E) :
    ∫ x, ⟪x, u⟫ * ⟪x, v⟫ * covariogram K x =
      2 * volume.real K * (∫ y in K, ⟪y, u⟫ * ⟪y, v⟫) -
        2 * ⟪∫ y in K, y, u⟫ * ⟪∫ y in K, y, v⟫ := by
  obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : E)
  have hfin : volume K ≠ ⊤ := hK_bdd.measure_lt_top.ne
  let F : E × E → ℝ := fun p ↦
    ⟪p.1, u⟫ * ⟪p.1, v⟫ * (K.indicator (1 : E → ℝ) p.2 * K.indicator (1 : E → ℝ) (p.2 - p.1))
  have hlhs : ∫ x, ⟪x, u⟫ * ⟪x, v⟫ * covariogram K x = ∫ x, ∫ y, F (x, y) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [covariogram_eq_integral_indicator hK_meas x, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [F]; congr 2
    by_cases hyx : y ∈ x +ᵥ K
    · simp [hyx, (mem_vadd_iff_sub_mem x y K).mp hyx]
    · simp [hyx, mt (mem_vadd_iff_sub_mem x y K).mpr hyx]
  have hK_int_id : IntegrableOn (fun y : E ↦ y) K volume :=
    (integrableOn_const hfin).mono' continuous_id.aestronglyMeasurable
      (ae_restrict_of_forall_mem hK_meas fun y hy ↦
        (mem_closedBall_zero_iff.mp (hR hy)).trans (le_max_left R 0))
  have hK_int_u := integrableOn_inner_of_isBounded hK_meas hK_bdd u
  have hK_int_v := integrableOn_inner_of_isBounded hK_meas hK_bdd v
  have hK_int_uv : IntegrableOn (fun y : E ↦ ⟪y, u⟫ * ⟪y, v⟫) K volume :=
    (integrableOn_const (C := max R 0 ^ 2 * ‖u‖ * ‖v‖) hfin).mono'
      ((continuous_id.inner continuous_const).mul
        (continuous_id.inner continuous_const)).aestronglyMeasurable
      (ae_restrict_of_forall_mem hK_meas fun y hy ↦ Real.norm_eq_abs _ ▸
        abs_inner_mul_inner_le (le_max_right R 0)
          ((mem_closedBall_zero_iff.mp (hR hy)).trans (le_max_left R 0)))
  have hcen (w : E) : ∫ y in K, ⟪y, w⟫ = ⟪∫ y in K, y, w⟫ := by
    simpa only [innerSL_apply_apply, real_inner_comm w] using
      (innerSL ℝ w).integral_comp_comm hK_int_id
  rw [hlhs, integral_integral_swap (integrable_prod_inner_indicator hK_meas hK_bdd u v)]
  have hinner (y : E) : ∫ x, F (x, y) = K.indicator (fun y : E ↦
      volume.real K * (⟪y, u⟫ * ⟪y, v⟫) - ⟪y, u⟫ * (∫ z in K, ⟪z, v⟫) -
        (∫ z in K, ⟪z, u⟫) * ⟪y, v⟫ + ∫ z in K, ⟪z, u⟫ * ⟪z, v⟫) y := by
    by_cases hy : y ∈ K
    · simp only [hy, indicator_of_mem]
      rw [show (fun x ↦ F (x, y)) = fun x ↦
          ⟪x, u⟫ * ⟪x, v⟫ * K.indicator (1 : E → ℝ) (y - x) from funext fun x ↦ by simp [F, hy],
        ← integral_sub_left_eq_self
          (fun z ↦ ⟪z, u⟫ * ⟪z, v⟫ * K.indicator (1 : E → ℝ) (y - z)) volume y,
        show (fun z : E ↦ ⟪y - z, u⟫ * ⟪y - z, v⟫ * K.indicator (1 : E → ℝ) (y - (y - z))) =
          K.indicator (fun z : E ↦ ⟪y - z, u⟫ * ⟪y - z, v⟫) from funext fun z ↦ by
            rw [sub_sub_cancel]; by_cases hz : z ∈ K <;> simp [hz],
        integral_indicator hK_meas,
        show (fun z : E ↦ ⟪y - z, u⟫ * ⟪y - z, v⟫) = fun z ↦
            (⟪y, u⟫ * ⟪y, v⟫ - ⟪y, u⟫ * ⟪z, v⟫) - (⟪z, u⟫ * ⟪y, v⟫ - ⟪z, u⟫ * ⟪z, v⟫) from
          funext fun z ↦ by rw [inner_sub_left, inner_sub_left]; ring]
      have hsub1 := integral_sub (integrableOn_const (C := ⟪y, u⟫ * ⟪y, v⟫) hfin)
        (hK_int_v.const_mul ⟪y, u⟫)
      have hsub2 := integral_sub (hK_int_u.mul_const ⟪y, v⟫) hK_int_uv
      have hsub3 := integral_sub
        ((integrableOn_const (C := ⟪y, u⟫ * ⟪y, v⟫) hfin).sub (hK_int_v.const_mul ⟪y, u⟫))
        ((hK_int_u.mul_const ⟪y, v⟫).sub hK_int_uv)
      dsimp only [Pi.sub_apply] at hsub1 hsub2 hsub3
      rw [hsub3, hsub1, hsub2, setIntegral_const, smul_eq_mul, integral_const_mul,
        integral_mul_const]; ring
    · simp [F, hy]
  simp_rw [hinner]; rw [integral_indicator hK_meas]
  have h1 := hK_int_uv.const_mul (volume.real K)
  have h2 := hK_int_u.mul_const (∫ z in K, ⟪z, v⟫)
  have h3 := hK_int_v.const_mul (∫ z in K, ⟪z, u⟫)
  have ha := integral_add ((h1.sub h2).sub h3)
    (integrableOn_const (s := K) (C := ∫ z in K, ⟪z, u⟫ * ⟪z, v⟫) hfin)
  have hb := integral_sub (h1.sub h2) h3
  have hc := integral_sub h1 h2
  dsimp only [Pi.add_apply, Pi.sub_apply] at ha hb hc
  rw [ha, hb, hc, integral_const_mul, integral_mul_const, integral_const_mul, setIntegral_const,
    smul_eq_mul, hcen u, hcen v]; ring

/-- **Centered bilinear inertia identity**: if `∫ y in K, y = 0`, then
$\int_E \langle x, u \rangle \langle x, v \rangle g_K(x)\,dx =
2 |K| \int_K \langle y, u \rangle \langle y, v \rangle\,dy$. -/
theorem integral_inner_mul_inner_mul_covariogram_of_centered {K : Set E}
    (hK_meas : MeasurableSet K) (hK_bdd : Bornology.IsBounded K) (hcen : ∫ y in K, y = 0)
    (u v : E) :
    ∫ x, ⟪x, u⟫ * ⟪x, v⟫ * covariogram K x =
      2 * volume.real K * ∫ y in K, ⟪y, u⟫ * ⟪y, v⟫ := by
  rw [integral_inner_mul_inner_mul_covariogram hK_meas hK_bdd u v, hcen, inner_zero_left]; ring

/-- **Centered quadratic inertia identity**: if `∫ y in K, y = 0`, then
$\int_E \langle x, \theta \rangle^2 g_K(x)\,dx = 2 |K| \int_K \langle y, \theta \rangle^2\,dy$. -/
theorem integral_inner_sq_mul_covariogram {K : Set E} (hK_meas : MeasurableSet K)
    (hK_bdd : Bornology.IsBounded K) (hcen : ∫ y in K, y = 0) (θ : E) :
    ∫ x, ⟪x, θ⟫ ^ 2 * covariogram K x = 2 * volume.real K * ∫ y in K, ⟪y, θ⟫ ^ 2 := by
  simpa only [sq] using
    integral_inner_mul_inner_mul_covariogram_of_centered hK_meas hK_bdd hcen θ θ

/-- **Unit-volume centered inertia identity**: if `volume.real K = 1` and `∫ y in K, y = 0`, then
$\int_E \langle x, \theta \rangle^2 g_K(x)\,dx = 2 \int_K \langle y, \theta \rangle^2\,dy$. -/
theorem integral_inner_sq_mul_covariogram_of_volume_eq_one {K : Set E}
    (hK_meas : MeasurableSet K) (hK_bdd : Bornology.IsBounded K) (hcen : ∫ y in K, y = 0)
    (hvol : volume.real K = 1) (θ : E) :
    ∫ x, ⟪x, θ⟫ ^ 2 * covariogram K x = 2 * ∫ y in K, ⟪y, θ⟫ ^ 2 := by
  rw [integral_inner_sq_mul_covariogram hK_meas hK_bdd hcen θ, hvol, mul_one]

end InertiaIdentities

/-! ### 5. Rogers–Shephard / Soltan simplex characterization -/

section SimplexCharacterization

private def fullSimplexDiffNorm {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max (∑ i, max 0 (z i)) (∑ i, max 0 (-z i))

private lemma fullSimplexDiffNorm_nonneg {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ fullSimplexDiffNorm z :=
  le_trans (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _) (le_max_left _ _)

private lemma fullSimplexDiffNorm_smul {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (z : EuclideanSpace ℝ (Fin n)) :
    fullSimplexDiffNorm (r • z) = r * fullSimplexDiffNorm z := by
  have hpos (a : ℝ) : max 0 (r * a) = r * max 0 a := by
    rcases le_total 0 a with ha | ha
    · rw [max_eq_right ha, max_eq_right (mul_nonneg hr ha)]
    · rw [max_eq_left ha, mul_zero, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hr ha)]
  dsimp only [fullSimplexDiffNorm]
  rw [show ∑ i : Fin n, max 0 ((r • z) i) = r * ∑ i : Fin n, max 0 (z i) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ hpos (z i),
    show ∑ i : Fin n, max 0 (-(r • z) i) = r * ∑ i : Fin n, max 0 (-z i) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        change max 0 (-(r * z i)) = r * max 0 (-z i); rw [← mul_neg]; exact hpos (-z i),
    mul_max_of_nonneg _ _ hr]

private lemma max_zero_sub_max_zero_neg (a : ℝ) : max 0 a - max 0 (-a) = a := by
  rcases le_total 0 a with h | h
  · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
  · rw [max_eq_left h, max_eq_right (by linarith), zero_sub, neg_neg]

private lemma mem_sub_fullSimplex_iff {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ TauCeti.fullSimplex n - TauCeti.fullSimplex n ↔ fullSimplexDiffNorm z ≤ 1 := by
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    rw [TauCeti.mem_fullSimplex_iff] at hp hq
    exact max_le
      ((Finset.sum_le_sum fun i _ ↦ max_le (hp.1 i)
        (by change p i - q i ≤ p i; linarith [hq.1 i])).trans hp.2)
      ((Finset.sum_le_sum fun i _ ↦ max_le (hq.1 i)
        (by change -(p i - q i) ≤ q i; linarith [hp.1 i])).trans hq.2)
  · intro hz
    refine ⟨WithLp.toLp 2 (fun i ↦ max 0 (z i)),
      TauCeti.mem_fullSimplex_iff.mpr ⟨fun i ↦ le_max_left _ _, (le_max_left _ _).trans hz⟩,
      WithLp.toLp 2 (fun i ↦ max 0 (-z i)),
      TauCeti.mem_fullSimplex_iff.mpr ⟨fun i ↦ le_max_left _ _, (le_max_right _ _).trans hz⟩, ?_⟩
    ext i; exact max_zero_sub_max_zero_neg (z i)

private lemma gauge_sub_fullSimplex_eq {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    gauge (TauCeti.fullSimplex n - TauCeti.fullSimplex n) z = fullSimplexDiffNorm z := by
  have hΩ := isCenteredSymmetricConvexBody_sub_self (TauCeti.isCompact_fullSimplex n)
    (TauCeti.convex_fullSimplex n) (TauCeti.nonempty_interior_fullSimplex n)
  rcases eq_or_lt_of_le (fullSimplexDiffNorm_nonneg z) with h0 | hpos
  · have hz0 : z = 0 := by
      have hs1 : ∑ i : Fin n, max 0 (z i) = 0 := le_antisymm
        ((le_max_left _ _).trans h0.symm.le) (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
      have hs2 : ∑ i : Fin n, max 0 (-z i) = 0 := le_antisymm
        ((le_max_right _ _).trans h0.symm.le) (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
      ext i; change z i = 0
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ le_max_left _ _)).mp hs1 i
        (Finset.mem_univ i)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ le_max_left _ _)).mp hs2 i
        (Finset.mem_univ i)
      linarith [(le_max_right 0 (z i)).trans h1.le, (le_max_right 0 (-z i)).trans h2.le]
    rw [← h0, hz0, gauge_zero]
  · set r : ℝ := fullSimplexDiffNorm z
    have hg_pos : 0 < gauge (TauCeti.fullSimplex n - TauCeti.fullSimplex n) z :=
      hΩ.pos_gauge_of_ne_zero fun hz0 ↦ by
        have hr0 : r = 0 := by simp [r, fullSimplexDiffNorm, hz0]
        linarith
    refine le_antisymm ?_ ?_
    · have hle := hΩ.mem_iff_gauge_le_one.mp (mem_sub_fullSimplex_iff.mpr <| by
        rw [fullSimplexDiffNorm_smul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'])
      rw [hΩ.gauge_smul, abs_of_pos (inv_pos.mpr hpos)] at hle
      exact (inv_mul_le_one₀ hpos).mp hle
    · have hle := mem_sub_fullSimplex_iff.mp (hΩ.mem_iff_gauge_le_one.mpr <| by
        rw [hΩ.gauge_smul, abs_of_pos (inv_pos.mpr hg_pos), inv_mul_cancel₀ hg_pos.ne'])
      rw [fullSimplexDiffNorm_smul (inv_nonneg.mpr hg_pos.le)] at hle
      exact (inv_mul_le_one₀ hg_pos).mp hle

private lemma fullSimplex_inter_vadd_eq_of_lt {n : ℕ} {z : EuclideanSpace ℝ (Fin n)}
    (hρ_lt : fullSimplexDiffNorm z < 1) :
    let a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ max 0 (z i))
    TauCeti.fullSimplex n ∩ (z +ᵥ TauCeti.fullSimplex n) =
      a +ᵥ (1 - fullSimplexDiffNorm z) • TauCeti.fullSimplex n := by
  intro a
  set r : ℝ := 1 - fullSimplexDiffNorm z
  have hr : 0 < r := sub_pos.mpr hρ_lt
  have hsum_id : ∑ i : Fin n, max 0 (z i) - ∑ i : Fin n, z i = ∑ i : Fin n, max 0 (-z i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by linarith [max_zero_sub_max_zero_neg (z i)]
  ext y
  have hsum_yz : ∑ i : Fin n, (-z + y) i = ∑ i : Fin n, y i - ∑ i : Fin n, z i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by change -z i + y i = y i - z i; ring
  have hsum_lhs : ∑ i : Fin n, (r⁻¹ • (-a + y)) i =
      r⁻¹ * (∑ i : Fin n, y i - ∑ i : Fin n, max 0 (z i)) := by
    have : ∀ i : Fin n, (r⁻¹ • (-a + y)) i = r⁻¹ * (y i - max 0 (z i)) := fun i ↦ by
      change r⁻¹ * (-max 0 (z i) + y i) = r⁻¹ * (y i - max 0 (z i)); ring
    simp_rw [this, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [mem_inter_iff, mem_vadd_set_iff_neg_vadd_mem, mem_vadd_set_iff_neg_vadd_mem,
    mem_smul_set_iff_inv_smul_mem₀ hr.ne', vadd_eq_add, vadd_eq_add,
    TauCeti.mem_fullSimplex_iff, TauCeti.mem_fullSimplex_iff, TauCeti.mem_fullSimplex_iff,
    hsum_lhs, inv_mul_le_one₀ hr, hsum_yz]
  constructor
  · rintro ⟨⟨hy0, hysum⟩, ⟨hyz0, hyzsum⟩⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · change 0 ≤ r⁻¹ * (-max 0 (z i) + y i)
      have : 0 ≤ -z i + y i := hyz0 i
      exact mul_nonneg (inv_nonneg.mpr hr.le)
        (by linarith [max_le (hy0 i) (by linarith : z i ≤ y i)])
    · have hle : max (∑ i, max 0 (z i)) (∑ i, max 0 (-z i)) ≤
          1 - (∑ i, y i - ∑ i, max 0 (z i)) := max_le (by linarith) (by linarith)
      change ∑ i, y i - ∑ i, max 0 (z i) ≤ 1 - max (∑ i, max 0 (z i)) (∑ i, max 0 (-z i))
      linarith
  · rintro ⟨hw0, hwsum⟩
    have hya (i : Fin n) : max 0 (z i) ≤ y i := by
      have h : 0 ≤ r⁻¹ * (-max 0 (z i) + y i) := hw0 i
      linarith [nonneg_of_mul_nonneg_right h (inv_pos.mpr hr)]
    have hmax1 : ∑ i : Fin n, max 0 (z i) ≤ fullSimplexDiffNorm z := le_max_left _ _
    have hmax2 : ∑ i : Fin n, max 0 (-z i) ≤ fullSimplexDiffNorm z := le_max_right _ _
    refine ⟨⟨fun i ↦ (le_max_left 0 (z i)).trans (hya i), by linarith⟩,
      fun i ↦ by change 0 ≤ -z i + y i; linarith [hya i, le_max_right 0 (z i)], by linarith⟩

/-- Exact covariogram formula on the standard $n$-simplex `TauCeti.fullSimplex n`: for every
$z \in \Delta_n - \Delta_n$,
$g_{\Delta_n}(z) = |\Delta_n|\,(1 - \mathrm{gauge}_{\Delta_n - \Delta_n}(z))^n$. -/
theorem covariogram_fullSimplex (n : ℕ) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ TauCeti.fullSimplex n - TauCeti.fullSimplex n) :
    covariogram (TauCeti.fullSimplex n) z =
      volume.real (TauCeti.fullSimplex n) *
        (1 - gauge (TauCeti.fullSimplex n - TauCeti.fullSimplex n) z) ^ n := by
  have hρ_le : fullSimplexDiffNorm z ≤ 1 := mem_sub_fullSimplex_iff.mp hz
  rw [gauge_sub_fullSimplex_eq]
  rcases eq_or_lt_of_le hρ_le with hρ1 | hρ_lt
  · rcases eq_or_ne n 0 with rfl | hn
    · have : fullSimplexDiffNorm z = 0 := by simp [fullSimplexDiffNorm]
      linarith
    · rw [hρ1, sub_self, zero_pow hn, mul_zero]
      have hΩ := isCenteredSymmetricConvexBody_sub_self (TauCeti.isCompact_fullSimplex n)
        (TauCeti.convex_fullSimplex n) (TauCeti.nonempty_interior_fullSimplex n)
      have hnot : z ∉ interior (TauCeti.fullSimplex n - TauCeti.fullSimplex n) := by
        rw [hΩ.mem_interior_iff_gauge_lt_one, gauge_sub_fullSimplex_eq, hρ1]; exact lt_irrefl 1
      rw [← support_covariogram_eq_interior_sub (TauCeti.isCompact_fullSimplex n)
        (TauCeti.convex_fullSimplex n) (TauCeti.nonempty_interior_fullSimplex n)] at hnot
      exact Function.notMem_support.mp hnot
  · rw [covariogram_def, fullSimplex_inter_vadd_eq_of_lt hρ_lt,
      volume_real_vadd_smul_of_nonneg _ (sub_nonneg.mpr hρ_le), finrank_euclideanSpace_fin]

private lemma gauge_image_linearEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E ≃ₗ[ℝ] F) (S : Set E) (z : E) :
    gauge (L '' S) (L z) = gauge S z := by
  have heq : {r : ℝ | 0 < r ∧ L z ∈ r • (L '' S)} = {r : ℝ | 0 < r ∧ z ∈ r • S} := by
    ext r; simp only [mem_ofPred_eq, mem_smul_set, mem_image]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ ⟨w, hw, L.injective (by simpa [map_smul] using h)⟩,
        fun ⟨w, hw, h⟩ ↦ ⟨L w, ⟨w, hw, rfl⟩, by rw [← map_smul, h]⟩⟩
  rw [gauge, gauge, heq]

section MainSimplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma covariogram_closedSimplex (s : Affine.Simplex ℝ E (Module.finrank ℝ E)) {x : E}
    (hx : x ∈ s.closedSimplex - s.closedSimplex) :
    covariogram s.closedSimplex x =
      volume.real s.closedSimplex *
        (1 - gauge (s.closedSimplex - s.closedSimplex) x) ^ (Module.finrank ℝ E) := by
  let Δ := TauCeti.fullSimplex (Module.finrank ℝ E)
  let L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗ[ℝ] E :=
    LinearEquiv.ofBijective s.coordLinear ⟨s.coordLinear_injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank finrank_euclideanSpace_fin).mp
        s.coordLinear_injective⟩
  have hK_eq : s.closedSimplex = s.points 0 +ᵥ (L '' Δ) := by
    rw [← s.image_coordMap_fullSimplex]; ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨α, hα, h⟩ ↦ ⟨L α, ⟨α, hα, rfl⟩, h ▸ (s.coordMap_eq_add_coordLinear α).symm⟩,
      fun ⟨_, ⟨α, hα, rfl⟩, h⟩ ↦ ⟨α, hα, h ▸ s.coordMap_eq_add_coordLinear α⟩⟩
  have hsub_eq : s.closedSimplex - s.closedSimplex = L '' (Δ - Δ) := by
    rw [hK_eq]; ext y; simp only [Set.mem_sub, mem_vadd_set, mem_image, vadd_eq_add]
    exact ⟨fun ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, h⟩ ↦
        ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by rw [map_sub, ← h]; abel⟩,
      fun ⟨_, ⟨a, ha, b, hb, rfl⟩, h⟩ ↦ ⟨s.points 0 + L a, ⟨L a, ⟨a, ha, rfl⟩, rfl⟩,
        s.points 0 + L b, ⟨L b, ⟨b, hb, rfl⟩, rfl⟩, by rw [← h, map_sub]; abel⟩⟩
  let b := stdOrthonormalBasis ℝ E
  let T := L.trans b.repr.toLinearEquiv
  have hT_vol (S : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :
      volume.real (L '' S) = |LinearMap.det T.toLinearMap| * volume.real S := by
    have hrepr : volume.real (b.repr '' (L '' S)) = volume.real (L '' S) := by
      rw [measureReal_def, measureReal_def,
        ← b.measurePreserving_repr.measure_preimage_emb
          b.repr.toHomeomorph.isOpenEmbedding.measurableEmbedding (b.repr '' (L '' S)),
        b.repr.injective.preimage_image]
    rw [← hrepr, show b.repr '' (L '' S) = ⇑T.toLinearMap '' S by ext y; simp [T, mem_image],
      measureReal_def, measureReal_def, Measure.addHaar_image_linearMap,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hz_mem : L.symm x ∈ Δ - Δ := by rw [hsub_eq] at hx; obtain ⟨z, hz, rfl⟩ := hx; simpa using hz
  have hinter : (L '' Δ) ∩ (x +ᵥ (L '' Δ)) = L '' (Δ ∩ (L.symm x +ᵥ Δ)) := by
    simpa only [L.apply_symm_apply] using image_linearEquiv_inter_vadd L Δ (L.symm x)
  have hcov_L : covariogram (L '' Δ) x = |LinearMap.det T.toLinearMap| * covariogram Δ (L.symm x) :=
    by rw [covariogram_def, hinter, hT_vol, covariogram_def]
  have hvol_K : volume.real s.closedSimplex = |LinearMap.det T.toLinearMap| * volume.real Δ := by
    rw [hK_eq, measureReal_def, measure_vadd_set_eq, ← measureReal_def, hT_vol]
  have hgauge : gauge (s.closedSimplex - s.closedSimplex) x = gauge (Δ - Δ) (L.symm x) := by
    rw [hsub_eq]; simpa using gauge_image_linearEquiv L (Δ - Δ) (L.symm x)
  rw [show covariogram s.closedSimplex x = covariogram (L '' Δ) x by rw [hK_eq, covariogram_vadd],
    hcov_L, hvol_K, hgauge, covariogram_fullSimplex (Module.finrank ℝ E) hz_mem]; ring

/-- **Pointwise simplex characterization via the covariogram**: a compact convex body `K` with
nonempty interior in a finite-dimensional real inner product space is a simplex if and only if
$g_K(x) = |K|\,(1 - \mathrm{gauge}_{K - K}(x))^{\dim E}$ for every $x \in K - K$. -/
theorem isSimplex_iff_covariogram_eq {K : Set E} (hK_cpt : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty) :
    IsSimplex K ↔
      ∀ x ∈ K - K,
        covariogram K x = volume.real K * (1 - gauge (K - K) x) ^ (Module.finrank ℝ E) := by
  refine ⟨fun hK x hx ↦
    let ⟨s, hs⟩ := isSimplex_iff_of_finiteDimensional.mp hK
    hs ▸ covariogram_closedSimplex s (hs ▸ hx),
    fun hcov ↦ ?_⟩
  have hΩ := isCenteredSymmetricConvexBody_sub_self hK_cpt hK_conv hK_int
  have hhom : ∀ z : E, (interior (K ∩ (z +ᵥ K))).Nonempty →
      ∃ v : E, ∃ r : ℝ, 0 < r ∧ K ∩ (z +ᵥ K) = v +ᵥ r • (K ∩ K) := fun z hz ↦ by
    have hpos : 0 < covariogram K z := volume_real_pos_of_nonempty_interior
      (ne_top_of_le_ne_top hK_cpt.measure_lt_top.ne (measure_mono inter_subset_left)) hz
    have hz_int : z ∈ interior (K - K) :=
      support_covariogram_eq_interior_sub hK_cpt hK_conv hK_int ▸ hpos.ne'
    have hz_sub : z ∈ K - K := interior_subset hz_int
    set t : ℝ := gauge (K - K) z
    have hr : 0 < 1 - t := sub_pos.mpr (hΩ.mem_interior_iff_gauge_lt_one.mp hz_int)
    obtain ⟨p, _, hsub⟩ := exists_homothet_subset_inter_vadd hK_cpt hK_conv hK_int hz_sub
    have hvol_le : volume.real (K ∩ (z +ᵥ K)) ≤ volume.real (t • p +ᵥ (1 - t) • K) := by
      rw [← covariogram_def, hcov z hz_sub, volume_real_vadd_smul_of_nonneg _ hr.le]
    have heq := eq_of_subset_of_volume_real_le ((hK_cpt.smul (1 - t)).vadd (t • p)).isClosed
      (hK_conv.inter (hK_conv.vadd z))
      (IsHomotheticSet.nonempty_interior (A := K) ⟨t • p, 1 - t, hr, rfl⟩ hK_int) hsub
      (hK_cpt.isBounded.subset inter_subset_left) hvol_le
    exact ⟨t • p, 1 - t, hr, by rw [inter_self, heq]⟩
  exact isSimplex_iff_of_finiteDimensional.mpr
    (exists_simplex_and_homothetic_of_forall_inter_homothetic
      hK_cpt hK_conv hK_cpt hK_conv (by simpa using hK_int) hhom).1

/-- **Superlevel-set simplex characterization**: in positive finite dimension, a compact convex
body `K` with nonempty interior is a simplex if and only if for every $\theta \in [0, 1]$,
$(1 - \theta^{1/\dim E})(K - K) = \{x \in K - K \mid \theta |K| \le g_K(x)\}$. -/
theorem isSimplex_iff_superlevel_covariogram (hdim : 0 < Module.finrank ℝ E) {K : Set E}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty) :
    IsSimplex K ↔
      ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ))) • (K - K) =
          {x ∈ K - K | θ * volume.real K ≤ covariogram K x} := by
  rw [isSimplex_iff_covariogram_eq hK_cpt hK_conv hK_int]
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hdim
  have hΩ := isCenteredSymmetricConvexBody_sub_self hK_cpt hK_conv hK_int
  have hvol_pos := volume_real_pos_of_nonempty_interior hK_cpt.measure_lt_top.ne hK_int
  have hsmul_iff {c : ℝ} (hc : 0 ≤ c) (x : E) : x ∈ c • (K - K) ↔ gauge (K - K) x ≤ c := by
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · rw [zero_smul_set hΩ.nonempty]
      change x ∈ ({0} : Set E) ↔ _; rw [mem_singleton_iff]
      exact ⟨fun hx ↦ by simp [hx],
        fun h ↦ hΩ.gauge_eq_zero_iff.mp (le_antisymm h (gauge_nonneg x))⟩
    · rw [mem_smul_set_iff_inv_smul_mem₀ hc_pos.ne', hΩ.mem_iff_gauge_le_one,
        hΩ.gauge_smul, abs_of_pos (inv_pos.mpr hc_pos), inv_mul_le_one₀ hc_pos]
  have hrpow_iff {θ a : ℝ} (hθ : 0 ≤ θ) (ha : 0 ≤ a) : θ ^ (1 / (n : ℝ)) ≤ a ↔ θ ≤ a ^ n :=
    ⟨fun h ↦ by
      have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hθ _) h n
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hθ, one_div_mul_cancel hn_pos.ne',
        Real.rpow_one] at h1, fun h ↦ by
      have h1 := Real.rpow_le_rpow hθ h (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      rwa [← Real.rpow_natCast a n, ← Real.rpow_mul ha, mul_one_div_cancel hn_pos.ne',
        Real.rpow_one] at h1⟩
  constructor
  · intro hcov θ ⟨hθ0, hθ1⟩
    ext x
    rw [hsmul_iff (sub_nonneg.mpr (Real.rpow_le_one hθ0 hθ1 (by positivity)))]
    simp only [mem_ofPred_eq]
    constructor
    · intro hgx
      have hx_sub : x ∈ K - K :=
        hΩ.mem_iff_gauge_le_one.mpr (hgx.trans (sub_le_self _ (Real.rpow_nonneg hθ0 _)))
      refine ⟨hx_sub, ?_⟩
      rw [hcov x hx_sub, mul_comm (volume.real K)]
      exact mul_le_mul_of_nonneg_right
        ((hrpow_iff hθ0 (sub_nonneg.mpr (hΩ.mem_iff_gauge_le_one.mp hx_sub))).mp (by linarith))
        hvol_pos.le
    · rintro ⟨hx_sub, hle⟩
      rw [hcov x hx_sub, mul_comm (volume.real K)] at hle
      linarith [(hrpow_iff hθ0 (sub_nonneg.mpr (hΩ.mem_iff_gauge_le_one.mp hx_sub))).mpr
        (le_of_mul_le_mul_right hle hvol_pos)]
  · intro hsup x hx_sub
    refine le_antisymm ?_
      (volume_real_mul_one_sub_gauge_pow_le_covariogram hK_cpt hK_conv hK_int hx_sub)
    set θ : ℝ := covariogram K x / volume.real K
    have hθ0 : 0 ≤ θ := div_nonneg (covariogram_nonneg K x) hvol_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hvol_pos).mpr (covariogram_le_zero hK_cpt.measure_lt_top.ne x)
    have hx_mem : x ∈ {y ∈ K - K | θ * volume.real K ≤ covariogram K y} :=
      ⟨hx_sub, by simp [θ, div_mul_cancel₀ _ hvol_pos.ne']⟩
    rw [← hsup θ ⟨hθ0, hθ1⟩, hsmul_iff (sub_nonneg.mpr (Real.rpow_le_one hθ0 hθ1
      (by positivity)))] at hx_mem
    rw [mul_comm (volume.real K)]
    exact (div_le_iff₀ hvol_pos).mp
      ((hrpow_iff hθ0 (sub_nonneg.mpr (hΩ.mem_iff_gauge_le_one.mp hx_sub))).mp (by linarith))

end MainSimplex

end SimplexCharacterization

/-! ### 6. Concrete positive and negative witnesses -/

section Witnesses

/-- Explicit covariogram of any closed interval `[a, b] ⊂ ℝ`:
$g_{[a, b]}(x) = \max(0, b - a - |x|)$. -/
theorem covariogram_Icc (a b x : ℝ) : covariogram (Icc a b) x = max 0 (b - a - |x|) := by
  have hinter : Icc a b ∩ (x +ᵥ Icc a b) = Icc (max a (a + x)) (min b (b + x)) := by
    ext y; simp only [mem_inter_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    exact ⟨fun ⟨⟨ha, hb⟩, ⟨hxa, hxb⟩⟩ ↦ ⟨max_le ha (by linarith), le_min hb (by linarith)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨le_trans (le_max_left _ _) h1, le_trans h2 (min_le_left _ _)⟩,
        ⟨by linarith [le_trans (le_max_right a (a + x)) h1],
          by linarith [le_trans h2 (min_le_right b (b + x))]⟩⟩⟩
  rw [covariogram_def, hinter, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal', max_comm]
  congr 1; rcases le_total x 0 with hx | hx
  · rw [abs_of_nonpos hx, max_eq_left (by linarith), min_eq_right (by linarith)]; ring
  · rw [abs_of_nonneg hx, max_eq_right (by linarith), min_eq_left (by linarith)]; ring

/-- Explicit covariogram of the unit interval `[0, 1] ⊂ ℝ`: $g_{[0, 1]}(x) = \max(0, 1 - |x|)$. -/
theorem covariogram_Icc_zero_one (x : ℝ) :
    covariogram (Icc (0 : ℝ) 1) x = max 0 (1 - |x|) := by simpa using covariogram_Icc 0 1 x

/-- Positive witness on `ℝ`: the unit interval `[0, 1]` satisfies the superlevel-set covariogram
characterization for every $\theta \in [0, 1]$. -/
theorem Icc_zero_one_superlevel_covariogram :
    ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (1 - θ ^ (1 / (Module.finrank ℝ ℝ : ℝ))) • (Icc (0 : ℝ) 1 - Icc (0 : ℝ) 1) =
        {x ∈ Icc (0 : ℝ) 1 - Icc (0 : ℝ) 1 |
          θ * volume.real (Icc (0 : ℝ) 1) ≤ covariogram (Icc (0 : ℝ) 1) x} :=
  (isSimplex_iff_superlevel_covariogram (by simp) isCompact_Icc (convex_Icc 0 1)
    ⟨1 / 2, by rw [interior_Icc]; norm_num⟩).mp (isSimplex_Icc zero_lt_one)

private lemma volume_real_euclideanTwo_box (a b : Fin 2 → ℝ) (hab : ∀ i, a i ≤ b i) :
    volume.real {y : EuclideanSpace ℝ (Fin 2) | ∀ i, y i ∈ Icc (a i) (b i)} =
      (b 0 - a 0) * (b 1 - a 1) := by
  have hpre : {y : EuclideanSpace ℝ (Fin 2) | ∀ i, y i ∈ Icc (a i) (b i)} =
      WithLp.ofLp ⁻¹' (Set.univ.pi fun i : Fin 2 ↦ Icc (a i) (b i)) := by
    ext y; simp only [mem_ofPred_eq, mem_preimage, Set.mem_univ_pi]
  rw [measureReal_def, hpre,
    (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    volume_pi_pi, Fin.prod_univ_two, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hab 0)), ENNReal.toReal_ofReal (sub_nonneg.mpr (hab 1))]

/-- Negative quantitative witness in `ℝ²`: the unit square $Q = [0, 1]^2$ is a compact convex body
with nonempty interior that is not a simplex, and at $x = (1/2, 0) \in Q - Q$ it satisfies
$g_Q(x) = 1/2 \neq 1/4 = |Q|(1 - \mathrm{gauge}_{Q - Q}(x))^2$. -/
theorem unitSquare_covariogram_ne_simplex_formula :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    IsCompact Q ∧ Convex ℝ Q ∧ (interior Q).Nonempty ∧ ¬ IsSimplex Q ∧
      x ∈ Q - Q ∧ covariogram Q x = 1 / 2 ∧
      volume.real Q * (1 - gauge (Q - Q) x) ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) =
        1 / 4 ∧
      covariogram Q x ≠
        volume.real Q * (1 - gauge (Q - Q) x) ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := by
  intro Q x
  obtain ⟨hQ_cpt, hQ_conv, hQ_int, hQ_not_simp, _⟩ :=
    unitSquare_not_simplex_and_not_forall_inter_homothetic
  have hQ_vol : volume.real Q = 1 := by
    simpa [Q] using volume_real_euclideanTwo_box (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_le_one)
  have hx0 : x 0 = 1 / 2 := by simp [x]
  have hx1 : x 1 = 0 := by simp [x]
  have hQx_eq : Q ∩ (x +ᵥ Q) = {y : EuclideanSpace ℝ (Fin 2) |
      ∀ i, y i ∈ Icc (if i = 0 then (1 / 2 : ℝ) else 0) 1} := by
    ext y; simp only [mem_inter_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Q, mem_ofPred_eq]
    constructor
    · rintro ⟨hy, hyx⟩ i; fin_cases i <;> dsimp
      · have h2 := hyx 0; change -(x 0) + y 0 ∈ Icc 0 1 at h2; rw [hx0] at h2
        exact ⟨by linarith [h2.1], (hy 0).2⟩
      · exact hy 1
    · intro h
      have h0 : 1 / 2 ≤ y 0 ∧ y 0 ≤ 1 := by simpa using h 0
      have h1 : 0 ≤ y 1 ∧ y 1 ≤ 1 := by simpa using h 1
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i <;> dsimp
        · exact ⟨by linarith [h0.1], h0.2⟩
        · exact h1
      · fin_cases i <;> dsimp
        · change -(x 0) + y 0 ∈ Icc 0 1; rw [hx0]; exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
        · change -(x 1) + y 1 ∈ Icc 0 1; rw [hx1]; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hcov_x : covariogram Q x = 1 / 2 := by
    rw [covariogram_def, hQx_eq, volume_real_euclideanTwo_box
      (fun i ↦ if i = 0 then (1 / 2 : ℝ) else 0) (fun _ ↦ 1) (fun i ↦ by fin_cases i <;> norm_num)]
    norm_num
  have hQ_sub : Q - Q = {z : EuclideanSpace ℝ (Fin 2) | ∀ i, z i ∈ Icc (-1 : ℝ) 1} := by
    ext z; simp only [Set.mem_sub, Q, mem_ofPred_eq]
    refine ⟨fun ⟨p, hp, q, hq, h⟩ i ↦ by
        rw [← h]; change p i - q i ∈ Icc (-1 : ℝ) 1
        exact ⟨by linarith [(hp i).1, (hq i).2], by linarith [(hp i).2, (hq i).1]⟩,
      fun hz ↦ ⟨WithLp.toLp 2 (fun i ↦ max 0 (z i)),
        fun i ↦ ⟨le_max_left _ _, max_le zero_le_one (hz i).2⟩,
        WithLp.toLp 2 (fun i ↦ max 0 (-z i)),
        fun i ↦ ⟨le_max_left _ _, max_le zero_le_one (by linarith [(hz i).1])⟩, ?_⟩⟩
    ext i; exact max_zero_sub_max_zero_neg (z i)
  have hx_mem : x ∈ Q - Q := by rw [hQ_sub]; intro i; fin_cases i <;> simp [hx0, hx1]; norm_num
  have hgauge_x : gauge (Q - Q) x = 1 / 2 := by
    have hΩ := isCenteredSymmetricConvexBody_sub_self hQ_cpt hQ_conv hQ_int
    refine le_antisymm ?_ ?_
    · have h2x : (2 : ℝ) • x ∈ Q - Q := by
        rw [hQ_sub]; intro i; fin_cases i <;> dsimp
        · change 2 * x 0 ∈ Icc (-1 : ℝ) 1; rw [hx0]; norm_num
        · change 2 * x 1 ∈ Icc (-1 : ℝ) 1; rw [hx1]; norm_num
      have hle := hΩ.mem_iff_gauge_le_one.mp h2x
      rw [hΩ.gauge_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle; linarith
    · set g : ℝ := gauge (Q - Q) x
      have hg_pos : 0 < g := hΩ.pos_gauge_of_ne_zero fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
        change x 0 = 0 at h0; linarith
      have hmem : g⁻¹ • x ∈ Q - Q := by
        rw [hΩ.mem_iff_gauge_le_one, hΩ.gauge_smul, abs_of_pos (inv_pos.mpr hg_pos),
          inv_mul_cancel₀ hg_pos.ne']
      rw [hQ_sub] at hmem
      have h0 := (hmem 0).2; change g⁻¹ * x 0 ≤ 1 at h0; rw [hx0] at h0
      linarith [(inv_mul_le_iff₀ hg_pos).mp h0]
  have hval : volume.real Q *
      (1 - gauge (Q - Q) x) ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) = 1 / 4 := by
    rw [hQ_vol, hgauge_x, finrank_euclideanSpace_fin]; norm_num
  exact ⟨hQ_cpt, hQ_conv, hQ_int, fun h ↦ hQ_not_simp h.2, hx_mem, hcov_x, hval,
    by rw [hcov_x, hval]; norm_num⟩

end Witnesses

end Convex
