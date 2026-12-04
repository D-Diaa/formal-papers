module

public import PaperLib.Geometry.IsotropicConvex.Covariogram

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Section

/-!
# The Autoconvolution Function of a Convex Set

Coordinate-free theory of the autoconvolution
$\omega_\Omega(x) = m(\Omega \cap (x - \Omega)) = (\mathbf{1}_\Omega * \mathbf{1}_\Omega)(x)$
on additive measure spaces and finite-dimensional real normed/inner product spaces: algebraic and
Haar-measure API, bridge to `Convex.covariogram`, measurability, `L²`-translation continuity,
total-mass identity, boundary invariance, line-freeness and exact slice-finiteness
characterization, Brunn–Minkowski $(1/n)$-concavity, and Euclidean ball asymptotics.

## Main declarations

- **Basic API**: `Convex.autoconvolution`, `Convex.autoconvolution_def`,
  `Convex.autoconvolution_eq_volume_real_inter_sub`, `Convex.autoconvolution_nonneg`,
  `Convex.autoconvolution_empty`, `Convex.autoconvolution_mono`,
  `Convex.autoconvolution_eq_zero_of_notMem_add`, `Convex.support_autoconvolution_subset_add`,
  `Convex.autoconvolution_eq_covariogram_of_neg_eq`, `Convex.autoconvolution_vadd`,
  `Convex.autoconvolution_smul`, `Convex.autoconvolution_image_linearEquiv`,
  `Convex.autoconvolution_image_affineEquiv`, `Convex.autoconvolution_prod`,
  `Convex.autoconvolution_eq_integral_indicator`, `Convex.autoconvolution_Ioi_zero`,
  `Convex.autoconvolution_Ioo_neg_half_half`.
- **Regularity & boundary invariance**: `Convex.measurable_autoconvolution`,
  `Convex.aestronglyMeasurable_autoconvolution`, `Convex.continuous_autoconvolution`,
  `Convex.integrable_autoconvolution`, `Convex.integral_autoconvolution`,
  `Convex.autoconvolution_pos_of_mem_add`, `Convex.autoconvolution_interior_eq`,
  `Convex.autoconvolution_closure_eq`.
- **Line-freeness & finiteness**: `Convex.IsLineFree`, `Bornology.IsBounded.isLineFree`,
  `Convex.volume_inter_sub_lt_top_of_isLineFree`,
  `Convex.volume_inter_sub_eq_top_of_mem_interior_of_forall_line`,
  `Convex.isLineFree_iff_forall_volume_inter_sub_lt_top`.
- **Brunn–Minkowski $(1/n)$-concavity & ball bounds**: `Convex.concaveOn_autoconvolution_rpow`,
  `Convex.autoconvolution_le_two_pow_mul_of_mem_add`,
  `Convex.autoconvolution_le_two_pow_mul_of_mem_add_inter_sub`,
  `Convex.autoconvolution_ball_zero_one_bounds`, `Convex.autoconvolution_ball_le`.
-/

@[expose] public section

open MeasureTheory Metric Module Set
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace Convex

/-! ### 1. Definition and basic measure/algebraic API -/

section BasicMeasureSpace

variable {E : Type*} [AddCommGroup E] [MeasureSpace E]

/-- The **autoconvolution** of a set `Ω ⊆ E` at `x ∈ E` is the real-valued measure
$\omega_\Omega(x) = m(\Omega \cap (x - \Omega))$ of `{y ∈ Ω | x - y ∈ Ω}`. -/
noncomputable def autoconvolution (Ω : Set E) (x : E) : ℝ :=
  volume.real (Ω ∩ {y : E | x - y ∈ Ω})

theorem autoconvolution_def (Ω : Set E) (x : E) :
    autoconvolution Ω x = volume.real (Ω ∩ {y : E | x - y ∈ Ω}) := rfl

theorem autoconvolution_eq_volume_real_inter_sub (Ω : Set E) (x : E) :
    autoconvolution Ω x = volume.real (Ω ∩ (({x} : Set E) - Ω)) := by
  have hset : {y : E | x - y ∈ Ω} = ({x} : Set E) - Ω := by
    ext y
    simp only [mem_ofPred_eq, Set.mem_sub, mem_singleton_iff, exists_eq_left]
    exact ⟨fun hy ↦ ⟨x - y, hy, sub_sub_cancel x y⟩,
      fun ⟨z, hz, hzy⟩ ↦ by rwa [← hzy, sub_sub_cancel]⟩
  rw [autoconvolution_def, hset]

theorem autoconvolution_eq_volume_real_inter_vadd_neg (Ω : Set E) (x : E) :
    autoconvolution Ω x = volume.real (Ω ∩ (x +ᵥ (-Ω))) := by
  have hset : {y : E | x - y ∈ Ω} = x +ᵥ (-Ω) := by
    ext y; simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, sub_eq_add_neg, add_comm]
  rw [autoconvolution_def, hset]

theorem autoconvolution_nonneg (Ω : Set E) (x : E) : 0 ≤ autoconvolution Ω x := measureReal_nonneg

@[simp, grind =]
theorem autoconvolution_empty (x : E) : autoconvolution (∅ : Set E) x = 0 := by
  simp [autoconvolution_def]

theorem autoconvolution_mono {Ω L : Set E} (hΩL : Ω ⊆ L) {x : E}
    (hL : volume (L ∩ {y : E | x - y ∈ L}) ≠ ⊤) :
    autoconvolution Ω x ≤ autoconvolution L x :=
  measureReal_mono (inter_subset_inter hΩL fun _ hy ↦ hΩL hy) hL

theorem autoconvolution_le_volume_real {Ω : Set E} (hΩ : volume Ω ≠ ⊤) (x : E) :
    autoconvolution Ω x ≤ volume.real Ω :=
  measureReal_mono inter_subset_left hΩ

/-- The autoconvolution vanishes outside the Minkowski sum `Ω + Ω`. -/
theorem autoconvolution_eq_zero_of_notMem_add {Ω : Set E} {x : E} (hx : x ∉ Ω + Ω) :
    autoconvolution Ω x = 0 := by
  have hempty : Ω ∩ {y : E | x - y ∈ Ω} = ∅ := eq_empty_iff_forall_notMem.mpr fun y ⟨hyΩ, hxy⟩ ↦
    hx ⟨y, hyΩ, x - y, hxy, add_sub_cancel y x⟩
  rw [autoconvolution_def, hempty, measureReal_empty]

theorem support_autoconvolution_subset_add (Ω : Set E) :
    Function.support (autoconvolution Ω) ⊆ Ω + Ω :=
  Function.support_subset_iff'.mpr fun _ ↦ autoconvolution_eq_zero_of_notMem_add

/-- For an origin-symmetric set (`-Ω = Ω`), the autoconvolution coincides with the covariogram. -/
theorem autoconvolution_eq_covariogram_of_neg_eq {Ω : Set E} (hΩ : -Ω = Ω) (x : E) :
    autoconvolution Ω x = covariogram Ω x := by
  rw [autoconvolution_eq_volume_real_inter_vadd_neg, covariogram_def, hΩ]

@[simp, grind =]
theorem autoconvolution_neg_set [MeasurableNeg E] [(volume : Measure E).IsNegInvariant]
    (Ω : Set E) (x : E) :
    autoconvolution (-Ω) (-x) = autoconvolution Ω x := by
  have hset : (-Ω) ∩ {y : E | -x - y ∈ -Ω} = -(Ω ∩ {y : E | x - y ∈ Ω}) := by
    ext y; simp only [mem_inter_iff, Set.mem_neg, mem_ofPred_eq]
    exact and_congr_right fun _ ↦ by rw [show -(-x - y) = x - (-y) by abel]
  rw [autoconvolution_def, autoconvolution_def, hset, measureReal_def, Measure.measure_neg,
    ← measureReal_def]

end BasicMeasureSpace

section ProductAndInvariant

/-- Product multiplicativity of the autoconvolution on `E₁ × E₂`:
$\omega_{\Omega_1 \times \Omega_2}(x, y) = \omega_{\Omega_1}(x)\,\omega_{\Omega_2}(y)$. -/
@[simp, grind =]
theorem autoconvolution_prod {E₁ E₂ : Type*} [AddCommGroup E₁] [MeasureSpace E₁]
    [AddCommGroup E₂] [MeasureSpace E₂] [SFinite (volume : Measure E₂)]
    (Ω₁ : Set E₁) (Ω₂ : Set E₂) (x : E₁) (y : E₂) :
    autoconvolution (Ω₁ ×ˢ Ω₂) (x, y) = autoconvolution Ω₁ x * autoconvolution Ω₂ y := by
  have hset : (Ω₁ ×ˢ Ω₂) ∩ {p : E₁ × E₂ | (x, y) - p ∈ Ω₁ ×ˢ Ω₂} =
      (Ω₁ ∩ {a : E₁ | x - a ∈ Ω₁}) ×ˢ (Ω₂ ∩ {b : E₂ | y - b ∈ Ω₂}) := by
    ext ⟨a, b⟩; simp only [mem_inter_iff, mem_prod, mem_ofPred_eq, Prod.mk_sub_mk]; tauto
  rw [autoconvolution_def, hset, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← autoconvolution_def,
    ← autoconvolution_def]

variable {E : Type*} [AddCommGroup E] [MeasureSpace E] [MeasurableAdd E]

private lemma measure_vadd_set_eq [(volume : Measure E).IsAddLeftInvariant] (a : E) (s : Set E) :
    volume (a +ᵥ s) = volume s := by
  have hpre : a +ᵥ s = (fun y ↦ -a + y) ⁻¹' s := by
    ext y; simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  rw [hpre]; exact measure_preimage_add volume (-a) s

@[simp, grind =]
theorem autoconvolution_vadd_apply [(volume : Measure E).IsAddLeftInvariant]
    (a : E) (Ω : Set E) (y : E) :
    autoconvolution (a +ᵥ Ω) y = autoconvolution Ω (y - 2 • a) := by
  have hset : (a +ᵥ Ω) ∩ {z : E | y - z ∈ a +ᵥ Ω} =
      a +ᵥ (Ω ∩ {w : E | (y - 2 • a) - w ∈ Ω}) := by
    ext z
    simp only [mem_inter_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_ofPred_eq, two_nsmul]
    exact and_congr_right fun _ ↦ by
      rw [show -a + (y - z) = (y - (a + a)) - (-a + z) by abel]
  rw [autoconvolution_def, autoconvolution_def, hset, measureReal_def, measureReal_def,
    measure_vadd_set_eq]

/-- Translation covariance: $\omega_{a + \Omega}(2a + x) = \omega_\Omega(x)$. -/
theorem autoconvolution_vadd [(volume : Measure E).IsAddLeftInvariant]
    (a : E) (Ω : Set E) (x : E) :
    autoconvolution (a +ᵥ Ω) (2 • a + x) = autoconvolution Ω x := by
  rw [autoconvolution_vadd_apply, add_sub_cancel_left]

private lemma measurableSet_inter_sub [MeasurableNeg E] {Ω : Set E} (hΩ : MeasurableSet Ω) (x : E) :
    MeasurableSet (Ω ∩ {y : E | x - y ∈ Ω}) := by
  have hpre : {y : E | x - y ∈ Ω} = (fun y ↦ x + -y) ⁻¹' Ω := by
    ext y; simp [sub_eq_add_neg]
  exact hΩ.inter (hpre ▸ ((measurable_const_add x).comp measurable_neg) hΩ)

/-- Indicator-integral representation of the autoconvolution: for a measurable set `Ω`,
$\omega_\Omega(x) = \int_E \mathbf{1}_\Omega(y)\,\mathbf{1}_\Omega(x - y)\,dy$ (by convention,
both sides vanish when `Ω ∩ {y | x - y ∈ Ω}` has infinite measure). -/
theorem autoconvolution_eq_integral_indicator [MeasurableNeg E] {Ω : Set E}
    (hΩ : MeasurableSet Ω) (x : E) :
    autoconvolution Ω x =
      ∫ y, Ω.indicator (1 : E → ℝ) y * Ω.indicator (1 : E → ℝ) (x - y) := by
  have hprod : (fun y ↦ Ω.indicator (1 : E → ℝ) y * Ω.indicator (1 : E → ℝ) (x - y)) =
      (Ω ∩ {y : E | x - y ∈ Ω}).indicator (fun _ ↦ (1 : ℝ)) := funext fun y ↦ by
    by_cases hy : y ∈ Ω <;> by_cases hxy : x - y ∈ Ω <;> simp [hy, hxy]
  rw [hprod, integral_indicator_const _ (measurableSet_inter_sub hΩ x), smul_eq_mul, mul_one,
    autoconvolution_def]

private lemma measure_setOf_sub_mem [MeasurableNeg E] [(volume : Measure E).IsAddLeftInvariant]
    [(volume : Measure E).IsNegInvariant] (x : E) (s : Set E) :
    volume {y : E | x - y ∈ s} = volume s := by
  have hpre : {y : E | x - y ∈ s} = -((fun z ↦ x + z) ⁻¹' s) := by
    ext y; simp [sub_eq_add_neg]
  rw [hpre, Measure.measure_neg, measure_preimage_add volume x s]

/-- Almost-everywhere equal sets have identical autoconvolution functions everywhere. -/
theorem autoconvolution_congr_ae [MeasurableNeg E] [(volume : Measure E).IsAddLeftInvariant]
    [(volume : Measure E).IsNegInvariant] {Ω₁ Ω₂ : Set E} (h : Ω₁ =ᵐ[volume] Ω₂) :
    autoconvolution Ω₁ = autoconvolution Ω₂ := by
  ext x
  have hsub : ({y : E | x - y ∈ Ω₁} : Set E) =ᵐ[volume] {y : E | x - y ∈ Ω₂} := by
    rw [ae_eq_set] at h ⊢
    refine ⟨?_, ?_⟩
    · change volume {y : E | x - y ∈ Ω₁ \ Ω₂} = 0
      rw [measure_setOf_sub_mem]; exact h.1
    · change volume {y : E | x - y ∈ Ω₂ \ Ω₁} = 0
      rw [measure_setOf_sub_mem]; exact h.2
  rw [autoconvolution_def, autoconvolution_def, measureReal_def, measureReal_def,
    measure_congr (h.inter hsub)]

end ProductAndInvariant

section OpenPositivity

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [MeasureSpace E] [(volume : Measure E).IsOpenPosMeasure]

/-- Strict positivity of `autoconvolution Ω x` on `Ω + Ω` for any open set `Ω` of finite measure. -/
theorem autoconvolution_pos_of_mem_add {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {x : E} (hx : x ∈ Ω + Ω) : 0 < autoconvolution Ω x := by
  obtain ⟨u, hu, v, hv, rfl⟩ := hx
  have hopen : IsOpen (Ω ∩ {y : E | (u + v) - y ∈ Ω}) :=
    hΩ_open.inter (hΩ_open.preimage (continuous_const.sub continuous_id))
  have hne : (Ω ∩ {y : E | (u + v) - y ∈ Ω}).Nonempty := ⟨u, hu, by simpa using hv⟩
  rw [autoconvolution_def, measureReal_def]
  exact ENNReal.toReal_pos (hopen.measure_pos volume hne).ne'
    (ne_top_of_le_ne_top hΩ_fin (measure_mono inter_subset_left))

end OpenPositivity

section RealIntervals

/-- Autoconvolution of `(0, ∞)` on `ℝ`: $\omega_{(0, \infty)}(x) = \max(x, 0)$. -/
@[simp, grind =]
theorem autoconvolution_Ioi_zero (x : ℝ) :
    autoconvolution (Ioi (0 : ℝ)) x = max x 0 := by
  have hset : Ioi (0 : ℝ) ∩ {y : ℝ | x - y ∈ Ioi (0 : ℝ)} = Ioo 0 x := by
    ext y; simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, Set.mem_Ioo, sub_pos]
  rw [autoconvolution_def, hset, Real.volume_real_Ioo, sub_zero]

/-- Tent autoconvolution of `(-1/2, 1/2)` on `ℝ`: $\omega_{(-1/2, 1/2)}(x) = \max(1 - |x|, 0)$. -/
theorem autoconvolution_Ioo_neg_half_half (x : ℝ) :
    autoconvolution (Ioo (-1 / 2 : ℝ) (1 / 2)) x = max (1 - |x|) 0 := by
  have hset : Ioo (-1 / 2 : ℝ) (1 / 2) ∩ {y : ℝ | x - y ∈ Ioo (-1 / 2 : ℝ) (1 / 2)} =
      Ioo (max (-1 / 2) (x - 1 / 2)) (min (1 / 2) (x + 1 / 2)) := by
    ext y; simp only [mem_inter_iff, Set.mem_Ioo, mem_ofPred_eq, max_lt_iff, lt_min_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩,
      fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ ↦ ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩⟩
  rw [autoconvolution_def, hset, Real.volume_real_Ioo]
  congr 1
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos hx, min_eq_right (by linarith), max_eq_left (by linarith)]; ring

end RealIntervals

section LinearAndAffine

private lemma image_linearEquiv_inter_sub {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E ≃ₗ[ℝ] F) (Ω : Set E) (x : E) :
    (L '' Ω) ∩ {y : F | L x - y ∈ L '' Ω} = L '' (Ω ∩ {z : E | x - z ∈ Ω}) := by
  ext y; obtain ⟨z, rfl⟩ := L.surjective y
  simp only [mem_inter_iff, L.injective.mem_set_image, mem_ofPred_eq, ← map_sub]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Linear equivariance: $\omega_{L(\Omega)}(L x) = |\det L|\,\omega_\Omega(x)$. -/
theorem autoconvolution_image_linearEquiv (L : E ≃ₗ[ℝ] E) (Ω : Set E) (x : E) :
    autoconvolution (L '' Ω) (L x) = |LinearMap.det (L : E →ₗ[ℝ] E)| * autoconvolution Ω x := by
  rw [autoconvolution_def, autoconvolution_def, image_linearEquiv_inter_sub, measureReal_def,
    measureReal_def]
  change (volume (⇑(L : E →ₗ[ℝ] E) '' (Ω ∩ {z : E | x - z ∈ Ω}))).toReal = _
  rw [Measure.addHaar_image_linearMap, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

theorem autoconvolution_image_affineEquiv_apply (e : E ≃ᵃ[ℝ] E) (Ω : Set E) (z : E) :
    autoconvolution (e '' Ω) z =
      |LinearMap.det (e.linear : E →ₗ[ℝ] E)| *
        autoconvolution Ω (e.linear.symm (z - 2 • e 0)) := by
  have himg : e '' Ω = e 0 +ᵥ (e.linear '' Ω) := by
    ext y; simp only [mem_image, mem_vadd_set]
    refine ⟨fun ⟨w, hw, hwy⟩ ↦ ⟨e.linear w, ⟨w, hw, rfl⟩, ?_⟩,
      fun ⟨_, ⟨w, hw, rfl⟩, hwy⟩ ↦ ⟨w, hw, ?_⟩⟩
    · rw [← hwy]; simpa [vadd_eq_add, add_comm] using (e.map_vadd 0 w).symm
    · rw [← hwy]; simpa [vadd_eq_add, add_comm] using e.map_vadd 0 w
  rw [himg, autoconvolution_vadd_apply,
    show z - 2 • e 0 = e.linear (e.linear.symm (z - 2 • e 0)) from
      (e.linear.apply_symm_apply _).symm,
    autoconvolution_image_linearEquiv]
  simp

/-- Affine equivariance:
$\omega_{e(\Omega)}(2 e(0) + e_{\mathrm{lin}}(x)) = |\det e_{\mathrm{lin}}|\,\omega_\Omega(x)$. -/
theorem autoconvolution_image_affineEquiv (e : E ≃ᵃ[ℝ] E) (Ω : Set E) (x : E) :
    autoconvolution (e '' Ω) (2 • e 0 + e.linear x) =
      |LinearMap.det (e.linear : E →ₗ[ℝ] E)| * autoconvolution Ω x := by
  rw [autoconvolution_image_affineEquiv_apply, add_sub_cancel_left, LinearEquiv.symm_apply_apply]

theorem autoconvolution_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (Ω : Set E) (x : E) :
    autoconvolution (c • Ω) (c • x) = |c| ^ Module.finrank ℝ E * autoconvolution Ω x := by
  let L : E ≃ₗ[ℝ] E := LinearEquiv.smulOfNeZero ℝ E c hc
  change autoconvolution (L '' Ω) (L x) = _
  rw [autoconvolution_image_linearEquiv]
  have hdet : LinearMap.det (L : E →ₗ[ℝ] E) = c ^ Module.finrank ℝ E := by
    change LinearMap.det (c • (LinearMap.id : E →ₗ[ℝ] E)) = _; simp
  rw [hdet, abs_pow]

/-- Positive scaling law: for $c > 0$, $\omega_{c\Omega}(cx) = c^{\dim E}\,\omega_\Omega(x)$. -/
theorem autoconvolution_smul {c : ℝ} (hc : 0 < c) (Ω : Set E) (x : E) :
    autoconvolution (c • Ω) (c • x) = c ^ Module.finrank ℝ E * autoconvolution Ω x := by
  rw [autoconvolution_smul_of_ne_zero hc.ne', abs_of_pos hc]

/-- **Measurability of the autoconvolution**: for any null-measurable set `Ω`, `autoconvolution Ω`
is Borel measurable (without any finiteness assumption on `volume Ω`). -/
theorem measurable_autoconvolution {Ω : Set E} (hΩ : NullMeasurableSet Ω volume) :
    Measurable (autoconvolution Ω) := by
  rw [autoconvolution_congr_ae hΩ.toMeasurable_ae_eq.symm]
  set M : Set E := toMeasurable volume Ω
  have hM : MeasurableSet M := measurableSet_toMeasurable volume Ω
  have hS : MeasurableSet {p : E × E | p.2 ∈ M ∧ p.1 - p.2 ∈ M} :=
    (hM.preimage measurable_snd).inter
      (hM.preimage (continuous_fst.sub continuous_snd).measurable)
  exact (measurable_measure_prodMk_left (ν := (volume : Measure E)) hS).ennreal_toReal

theorem aestronglyMeasurable_autoconvolution {Ω : Set E} (hΩ : NullMeasurableSet Ω volume) :
    AEStronglyMeasurable (autoconvolution Ω) volume :=
  (measurable_autoconvolution hΩ).aestronglyMeasurable

/-- **Continuity of the autoconvolution**: for any null-measurable finite-measure set `Ω`,
`autoconvolution Ω` is continuous on `E`. -/
theorem continuous_autoconvolution {Ω : Set E} (hΩ : NullMeasurableSet Ω volume)
    (hΩ_fin : volume Ω ≠ ⊤) : Continuous (autoconvolution Ω) := by
  rw [autoconvolution_congr_ae hΩ.toMeasurable_ae_eq.symm]
  set M : Set E := toMeasurable volume Ω
  have hM : MeasurableSet M := measurableSet_toMeasurable volume Ω
  have hM_fin : volume M ≠ ⊤ := by dsimp [M]; rwa [measure_toMeasurable]
  have hf_mem : MemLp (M.indicator (fun _ : E ↦ (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 hM.nullMeasurableSet (1 : ℝ) (Or.inr hM_fin)
  have hM_neg : MeasurableSet (-M) := hM.neg
  have hM_neg_fin : volume (-M) ≠ ⊤ := by rwa [Measure.measure_neg]
  have hg_mem : MemLp ((-M).indicator (fun _ : E ↦ (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 hM_neg.nullMeasurableSet (1 : ℝ) (Or.inr hM_neg_fin)
  let f : Lp ℝ 2 volume := hf_mem.toLp (M.indicator (fun _ : E ↦ (1 : ℝ)))
  let g : Lp ℝ 2 volume := hg_mem.toLp ((-M).indicator (fun _ : E ↦ (1 : ℝ)))
  have hcont : Continuous (fun x : E ↦ ⟪f, Measure.translateLp volume 2 (-x) g⟫) :=
    continuous_const.inner
      ((Measure.continuous_translateLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) g).comp continuous_neg)
  refine hcont.congr fun x ↦ ?_
  rw [L2.inner_def]
  have htr : ⇑(Measure.translateLp volume 2 (-x) g) =ᵐ[volume]
      (x +ᵥ (-M)).indicator (fun _ : E ↦ (1 : ℝ)) := by
    filter_upwards [Measure.coeFn_translateLp (mu := (volume : Measure E)) (p := 2) (-x) g,
      (measurePreserving_add_right (volume : Measure E) (-x)).quasiMeasurePreserving.ae_eq_comp
        hg_mem.coeFn_toLp] with y hy1 hy2
    rw [hy1, Function.comp_apply]
    rw [Function.comp_apply, Function.comp_apply] at hy2
    rw [hy2]
    have hiff : y ∈ x +ᵥ (-M) ↔ y + (-x) ∈ -M := by
      rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm]
    by_cases hy : y ∈ x +ᵥ (-M) <;> [simp [hy, hiff.mp hy]; simp [hy, mt hiff.mpr hy]]
  have hae : (fun y ↦ ⟪f y, (Measure.translateLp volume 2 (-x) g) y⟫) =ᵐ[volume]
      (M ∩ (x +ᵥ (-M))).indicator (fun _ : E ↦ (1 : ℝ)) := by
    filter_upwards [hf_mem.coeFn_toLp, htr] with y hyf hytr
    rw [hyf, hytr]
    by_cases h1 : y ∈ M <;> by_cases h2 : y ∈ x +ᵥ (-M) <;> simp [h1, h2]
  have hmeas_vadd : MeasurableSet (x +ᵥ (-M)) := by
    have hpre : x +ᵥ (-M) = (fun y ↦ -x + y) ⁻¹' (-M) := by
      ext y; simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    exact hpre ▸ measurable_const_add (-x) hM_neg
  rw [integral_congr_ae hae, integral_indicator_const _ (hM.inter hmeas_vadd), smul_eq_mul, mul_one,
    autoconvolution_eq_volume_real_inter_vadd_neg]

private lemma lintegral_autoconvolution {Ω : Set E} (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤) :
    ∫⁻ x, ENNReal.ofReal (autoconvolution Ω x) = volume Ω * volume Ω := by
  have hval (x : E) : ENNReal.ofReal (autoconvolution Ω x) =
      ∫⁻ y, Ω.indicator (1 : E → ℝ≥0∞) y * Ω.indicator (1 : E → ℝ≥0∞) (x - y) := by
    rw [autoconvolution_def, measureReal_def,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top hΩ_fin (measure_mono inter_subset_left))]
    have hEq : (fun y ↦ Ω.indicator (1 : E → ℝ≥0∞) y * Ω.indicator (1 : E → ℝ≥0∞) (x - y)) =
        (Ω ∩ {y : E | x - y ∈ Ω}).indicator (1 : E → ℝ≥0∞) := funext fun y ↦ by
      by_cases h1 : y ∈ Ω <;> by_cases h2 : x - y ∈ Ω <;> simp [h1, h2]
    rw [hEq, lintegral_indicator_one (measurableSet_inter_sub hΩ x)]
  have hmeas : Measurable (fun p : E × E ↦
      Ω.indicator (1 : E → ℝ≥0∞) p.2 * Ω.indicator (1 : E → ℝ≥0∞) (p.1 - p.2)) :=
    ((measurable_const.indicator hΩ).comp measurable_snd).mul
      ((measurable_const.indicator hΩ).comp (continuous_fst.sub continuous_snd).measurable)
  simp_rw [hval]
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  calc ∫⁻ y, ∫⁻ x, Ω.indicator (1 : E → ℝ≥0∞) y * Ω.indicator (1 : E → ℝ≥0∞) (x - y)
      = ∫⁻ y, Ω.indicator (1 : E → ℝ≥0∞) y * ∫⁻ x, Ω.indicator (1 : E → ℝ≥0∞) (x - y) :=
        lintegral_congr fun y ↦ lintegral_const_mul _
          ((measurable_const.indicator hΩ).comp (continuous_id.sub continuous_const).measurable)
    _ = ∫⁻ y, Ω.indicator (1 : E → ℝ≥0∞) y * volume Ω := lintegral_congr fun y ↦ by
        rw [lintegral_sub_right_eq_self (Ω.indicator (1 : E → ℝ≥0∞)) y, lintegral_indicator_one hΩ]
    _ = (∫⁻ y, Ω.indicator (1 : E → ℝ≥0∞) y) * volume Ω :=
        lintegral_mul_const _ (measurable_const.indicator hΩ)
    _ = volume Ω * volume Ω := by rw [lintegral_indicator_one hΩ]

theorem integrable_autoconvolution {Ω : Set E} (hΩ : NullMeasurableSet Ω volume)
    (hΩ_fin : volume Ω ≠ ⊤) : Integrable (autoconvolution Ω) volume := by
  rw [autoconvolution_congr_ae hΩ.toMeasurable_ae_eq.symm]
  have hM : MeasurableSet (toMeasurable volume Ω) := measurableSet_toMeasurable volume Ω
  have hM_fin : volume (toMeasurable volume Ω) ≠ ⊤ := by rwa [measure_toMeasurable]
  refine ⟨(measurable_autoconvolution hM.nullMeasurableSet).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (fun x ↦ ‖autoconvolution (toMeasurable volume Ω) x‖ₑ) =
      fun x ↦ ENNReal.ofReal (autoconvolution (toMeasurable volume Ω) x) from
      funext fun x ↦ Real.eNorm_eq_ofReal (autoconvolution_nonneg _ x),
    lintegral_autoconvolution hM hM_fin]
  exact ENNReal.mul_lt_top hM_fin.lt_top hM_fin.lt_top

/-- **Total-mass identity**: for any null-measurable finite-measure set `Ω`,
$\int_E \omega_\Omega(x)\,dx = |\Omega|^2$. -/
theorem integral_autoconvolution {Ω : Set E} (hΩ : NullMeasurableSet Ω volume)
    (hΩ_fin : volume Ω ≠ ⊤) : ∫ x, autoconvolution Ω x = (volume.real Ω) ^ 2 := by
  rw [autoconvolution_congr_ae hΩ.toMeasurable_ae_eq.symm]
  set M : Set E := toMeasurable volume Ω
  have hM : MeasurableSet M := measurableSet_toMeasurable volume Ω
  have hM_fin : volume M ≠ ⊤ := by dsimp [M]; rwa [measure_toMeasurable]
  have heq := ofReal_integral_eq_lintegral_ofReal
    (integrable_autoconvolution hM.nullMeasurableSet hM_fin)
    (Filter.Eventually.of_forall (autoconvolution_nonneg M))
  rw [lintegral_autoconvolution hM hM_fin] at heq
  have h := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal (integral_nonneg (autoconvolution_nonneg M)), ENNReal.toReal_mul,
    ← measureReal_def, ← sq] at h
  simpa [M, measureReal_def, measure_toMeasurable] using h

/-- Replacing a convex set `Ω` by `interior Ω` preserves `autoconvolution`. -/
theorem autoconvolution_interior_eq {Ω : Set E} (hΩ : Convex ℝ Ω) (x : E) :
    autoconvolution (interior Ω) x = autoconvolution Ω x :=
  congrFun (autoconvolution_congr_ae (interior_ae_eq_of_null_frontier (hΩ.addHaar_frontier volume)))
    x

/-- Replacing a convex set `Ω` by `closure Ω` preserves `autoconvolution`. -/
theorem autoconvolution_closure_eq {Ω : Set E} (hΩ : Convex ℝ Ω) (x : E) :
    autoconvolution (closure Ω) x = autoconvolution Ω x :=
  congrFun (autoconvolution_congr_ae (closure_ae_eq_of_null_frontier (hΩ.addHaar_frontier volume)))
    x

end LinearAndAffine

/-! ### 2. Line-freeness and slice-volume finiteness -/

section LineFreeMonoid

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A subset `Ω ⊆ E` is **line-free** if it contains no affine line `t ↦ x + t • v` (`v ≠ 0`). -/
def IsLineFree (Ω : Set E) : Prop :=
  ∀ x v : E, v ≠ 0 → ¬ ∀ t : ℝ, x + t • v ∈ Ω

theorem isLineFree_def (Ω : Set E) :
    IsLineFree Ω = (∀ x v : E, v ≠ 0 → ¬ ∀ t : ℝ, x + t • v ∈ Ω) := rfl

theorem isLineFree_iff {Ω : Set E} :
    IsLineFree Ω ↔ ∀ x v : E, v ≠ 0 → ¬ ∀ t : ℝ, x + t • v ∈ Ω := Iff.rfl

theorem not_isLineFree_iff {Ω : Set E} :
    ¬ IsLineFree Ω ↔ ∃ x v : E, v ≠ 0 ∧ ∀ t : ℝ, x + t • v ∈ Ω := by
  rw [isLineFree_iff]; push Not; rfl

theorem IsLineFree.mono {Ω₁ Ω₂ : Set E} (h₂ : IsLineFree Ω₂) (hsub : Ω₁ ⊆ Ω₂) : IsLineFree Ω₁ :=
  fun x v hv h ↦ h₂ x v hv fun t ↦ hsub (h t)

@[simp]
theorem isLineFree_empty : IsLineFree (∅ : Set E) := fun _ _ _ h ↦ h 0

end LineFreeMonoid

section LineFreeGroup

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem isLineFree_singleton (a : E) : IsLineFree ({a} : Set E) := fun x v hv h ↦ by
  have h0 : x = a := by simpa using h 0
  have h1 : x + v = a := by simpa using h 1
  exact hv (add_eq_left.mp (h0.symm ▸ h1))

theorem IsLineFree.vadd {Ω : Set E} (hΩ : IsLineFree Ω) (a : E) : IsLineFree (a +ᵥ Ω) :=
  fun x v hv h ↦ hΩ (x - a) v hv fun t ↦ by
    have ht := (mem_vadd_set_iff_neg_vadd_mem.mp (h t))
    rw [vadd_eq_add] at ht; convert ht using 1; abel

@[simp, grind =]
theorem isLineFree_vadd_iff (a : E) {Ω : Set E} : IsLineFree (a +ᵥ Ω) ↔ IsLineFree Ω :=
  ⟨fun h ↦ by simpa using h.vadd (-a), fun h ↦ h.vadd a⟩

theorem IsLineFree.neg {Ω : Set E} (hΩ : IsLineFree Ω) : IsLineFree (-Ω) :=
  fun x v hv h ↦ hΩ (-x) (-v) (neg_ne_zero.mpr hv) fun t ↦ by
    have ht := Set.mem_neg.mp (h t); convert ht using 1; module

@[simp, grind =]
theorem isLineFree_neg_iff {Ω : Set E} : IsLineFree (-Ω) ↔ IsLineFree Ω :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

theorem IsLineFree.image_linearEquiv {Ω : Set E} (hΩ : IsLineFree Ω) (L : E ≃ₗ[ℝ] F) :
    IsLineFree (L '' Ω) := fun x v hv h ↦
  hΩ (L.symm x) (L.symm v) (by simpa using hv) fun t ↦ by
    obtain ⟨y, hy, hLy⟩ := h t
    exact (L.injective (by simp [hLy]) : y = L.symm x + t • L.symm v) ▸ hy

@[simp, grind =]
theorem isLineFree_image_linearEquiv_iff (L : E ≃ₗ[ℝ] F) {Ω : Set E} :
    IsLineFree (L '' Ω) ↔ IsLineFree Ω :=
  ⟨fun h ↦ by simpa [image_image] using h.image_linearEquiv L.symm, fun h ↦ h.image_linearEquiv L⟩

theorem IsLineFree.image_affineEquiv {Ω : Set E} (hΩ : IsLineFree Ω) (e : E ≃ᵃ[ℝ] F) :
    IsLineFree (e '' Ω) := fun x v hv h ↦
  hΩ (e.symm x) (e.linear.symm v) (by simpa using hv) fun t ↦ by
    obtain ⟨y, hy, hey⟩ := h t
    have he_app : e (e.symm x + t • e.linear.symm v) = x + t • v := by
      calc e (e.symm x + t • e.linear.symm v)
          = e ((t • e.linear.symm v) +ᵥ e.symm x) := by rw [vadd_eq_add, add_comm]
        _ = e.linear (t • e.linear.symm v) +ᵥ e (e.symm x) := e.map_vadd _ _
        _ = x + t • v := by simp [vadd_eq_add, add_comm]
    exact (e.injective (hey.trans he_app.symm)) ▸ hy

@[simp, grind =]
theorem isLineFree_image_affineEquiv_iff (e : E ≃ᵃ[ℝ] F) {Ω : Set E} :
    IsLineFree (e '' Ω) ↔ IsLineFree Ω :=
  ⟨fun h ↦ by simpa [image_image] using h.image_affineEquiv e.symm, fun h ↦ h.image_affineEquiv e⟩

theorem IsLineFree.smul {Ω : Set E} (hΩ : IsLineFree Ω) {c : ℝ} (hc : c ≠ 0) :
    IsLineFree (c • Ω) :=
  hΩ.image_linearEquiv (LinearEquiv.smulOfNeZero ℝ E c hc)

theorem isLineFree_smul_iff {c : ℝ} (hc : c ≠ 0) {Ω : Set E} :
    IsLineFree (c • Ω) ↔ IsLineFree Ω :=
  isLineFree_image_linearEquiv_iff (LinearEquiv.smulOfNeZero ℝ E c hc)

end LineFreeGroup

section LineFreeNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every metrically bounded subset of a real normed space is line-free. -/
theorem _root_.Bornology.IsBounded.isLineFree {Ω : Set E} (hΩ : Bornology.IsBounded Ω) :
    IsLineFree Ω := by
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall (0 : E)
  intro x v hv h
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set t : ℝ := (max R 0 + ‖x‖ + 1) / ‖v‖
  have ht_mem : ‖x + t • v‖ ≤ R := mem_closedBall_zero_iff.mp (hR (h t))
  have htv : ‖t • v‖ = max R 0 + ‖x‖ + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by positivity) hv_pos),
      div_mul_cancel₀ _ hv_pos.ne']
  have htri : ‖t • v‖ ≤ ‖x + t • v‖ + ‖x‖ := by
    simpa [add_sub_cancel_left] using norm_sub_le (x + t • v) x
  linarith [le_max_left R 0]

/-- Non-vacuity witness: the open unit ball is convex, has nonempty interior, and is line-free. -/
theorem exists_convex_nonempty_interior_isLineFree :
    ∃ Ω : Set E, Convex ℝ Ω ∧ (interior Ω).Nonempty ∧ IsLineFree Ω :=
  ⟨Metric.ball (0 : E) 1, convex_ball 0 1,
    ⟨0, by rw [isOpen_ball.interior_eq]; exact mem_ball_self zero_lt_one⟩,
    isBounded_ball.isLineFree⟩

/-- Non-tautology witness: `univ` is convex, has nonempty interior, and is not line-free. -/
theorem exists_convex_nonempty_interior_not_isLineFree [Nontrivial E] :
    ∃ Ω : Set E, Convex ℝ Ω ∧ (interior Ω).Nonempty ∧ ¬ IsLineFree Ω := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨univ, convex_univ, ⟨0, by simp⟩, not_isLineFree_iff.mpr ⟨0, v, hv, fun _ ↦ mem_univ _⟩⟩

theorem IsLineFree.closure_of_nonempty_interior {Ω : Set E} (hΩ_conv : Convex ℝ Ω)
    (hΩ_int : (interior Ω).Nonempty) (hΩ_lf : IsLineFree Ω) : IsLineFree (closure Ω) := by
  obtain ⟨p₀, hp₀⟩ := hΩ_int
  intro z v hv h
  refine hΩ_lf ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • z) v hv fun s ↦ ?_
  have hmem := hΩ_conv.combo_interior_closure_mem_interior hp₀ (h (2 * s))
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  exact interior_subset ((show (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • (z + (2 * s) • v) =
      ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • z) + s • v by module) ▸ hmem)

/-- For any line-free convex set `Ω` with nonempty interior in a finite-dimensional real normed
space, every overlap `Ω ∩ {y | x - y ∈ Ω}` is metrically bounded. -/
theorem isBounded_inter_sub_of_isLineFree [FiniteDimensional ℝ E] {Ω : Set E}
    (hΩ_conv : Convex ℝ Ω) (hΩ_int : (interior Ω).Nonempty) (hΩ_lf : IsLineFree Ω) (x : E) :
    Bornology.IsBounded (Ω ∩ {y : E | x - y ∈ Ω}) := by
  set S : Set E := Ω ∩ {y : E | x - y ∈ Ω}
  rcases S.eq_empty_or_nonempty with hS0 | ⟨y₀, hy₀, hxy₀⟩
  · rw [hS0]; exact Bornology.isBounded_empty
  have hcl_lf : IsLineFree (closure Ω) := hΩ_lf.closure_of_nonempty_interior hΩ_conv hΩ_int
  set m : E := (1 / 2 : ℝ) • x
  have hm_mem : m ∈ closure Ω := subset_closure <| by
    convert hΩ_conv hy₀ hxy₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) using 1; module
  set K : Set E := {u : E | m + u ∈ closure Ω ∧ m - u ∈ closure Ω}
  have hS_sub : S ⊆ m +ᵥ K := fun y ⟨hy, hxy⟩ ↦ ⟨y - m, ⟨by
    show m + (y - m) ∈ closure Ω; rw [add_sub_cancel]; exact subset_closure hy, by
    show m - (y - m) ∈ closure Ω
    rw [show m - (y - m) = x - y by dsimp [m]; module]; exact subset_closure hxy⟩,
    by simp [vadd_eq_add]⟩
  suffices hK_bdd : Bornology.IsBounded K from (hK_bdd.vadd m).subset hS_sub
  by_contra hK_unbdd
  have hK_closed : IsClosed K :=
    (isClosed_closure.preimage (continuous_const.add continuous_id)).inter
      (isClosed_closure.preimage (continuous_const.sub continuous_id))
  have hK_conv : Convex ℝ K := fun u₁ ⟨hu₁a, hu₁b⟩ u₂ ⟨hu₂a, hu₂b⟩ a b ha hb hab ↦
    ⟨by rw [show m + (a • u₁ + b • u₂) = a • (m + u₁) + b • (m + u₂) by
          conv_lhs => rw [← one_smul ℝ m, ← hab];
          module]; exact hΩ_conv.closure hu₁a hu₂a ha hb hab,
     by rw [show m - (a • u₁ + b • u₂) = a • (m - u₁) + b • (m - u₂) by
          conv_lhs => rw [← one_smul ℝ m, ← hab];
          module]; exact hΩ_conv.closure hu₁b hu₂b ha hb hab⟩
  have hK_zero : (0 : E) ∈ K := ⟨by simpa using hm_mem, by simpa using hm_mem⟩
  have hK_symm : ∀ {u : E}, u ∈ K → -u ∈ K := fun ⟨h1, h2⟩ ↦
    ⟨by simpa [sub_eq_add_neg] using h2, by simpa [sub_eq_add_neg] using h1⟩
  have hK_seg : ∀ {u : E}, u ∈ K → ∀ {r : ℝ}, |r| ≤ 1 → r • u ∈ K := fun {u} hu {r} hr ↦ by
    rcases le_total 0 r with hr0 | hr0
    · simpa using hK_conv hu hK_zero hr0 (sub_nonneg.mpr ((le_abs_self r).trans hr))
        (add_sub_cancel r 1)
    · simpa [neg_smul, smul_neg] using hK_conv (hK_symm hu) hK_zero (neg_nonneg.mpr hr0)
        (sub_nonneg.mpr ((neg_le_abs r).trans hr)) (add_sub_cancel (-r) 1)
  have hex (n : ℕ) : ∃ u ∈ K, (n : ℝ) + 1 < ‖u‖ := by
    by_contra hle; push Not at hle
    exact hK_unbdd ((isBounded_closedBall (x := (0 : E)) (r := (n : ℝ) + 1)).subset fun u hu ↦
      mem_closedBall_zero_iff.mpr (hle u hu))
  choose u huK hu_norm using hex
  let v : ℕ → E := fun n ↦ ‖u n‖⁻¹ • u n
  have hv_sph (n : ℕ) : v n ∈ Metric.sphere (0 : E) 1 := by
    have hpos : 0 < ‖u n‖ := (by positivity : (0 : ℝ) < (n : ℝ) + 1).trans (hu_norm n)
    simp [v, norm_smul, inv_mul_cancel₀ hpos.ne']
  obtain ⟨w, hw_sph, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq hv_sph
  have hw_ne : w ≠ 0 := by
    intro hw0; rw [hw0, mem_sphere_zero_iff_norm, norm_zero] at hw_sph; norm_num at hw_sph
  refine hcl_lf m w hw_ne fun t ↦ ?_
  suffices htw : t • w ∈ K from htw.1
  have ht_conv : Filter.Tendsto (fun k ↦ t • v (φ k)) Filter.atTop (𝓝 (t • w)) :=
    continuous_const.smul continuous_id |>.continuousAt.tendsto.comp hφ_tendsto
  refine hK_closed.mem_of_tendsto ht_conv (Filter.eventually_atTop.mpr ⟨⌈|t|⌉₊, fun k hk ↦ ?_⟩)
  have hnorm_gt : |t| ≤ ‖u (φ k)‖ :=
    (Nat.le_ceil |t|).trans <| (Nat.cast_le.mpr (hk.trans (hφ_mono.id_le k))).trans <|
      (le_add_of_nonneg_right zero_le_one).trans (hu_norm (φ k)).le
  have hpos : 0 < ‖u (φ k)‖ := (by positivity : (0 : ℝ) < (φ k : ℝ) + 1).trans (hu_norm (φ k))
  simpa [v, div_eq_mul_inv, mul_smul] using hK_seg (huK (φ k)) (r := t / ‖u (φ k)‖)
    (by rw [abs_div, abs_of_pos hpos, div_le_one hpos]; exact hnorm_gt)

end LineFreeNormed

section LineFreeMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Slice-finiteness for line-free convex sets**: for any line-free convex set `Ω ⊆ E` and `x`,
`volume (Ω ∩ {y | x - y ∈ Ω}) < ⊤`. -/
theorem volume_inter_sub_lt_top_of_isLineFree {Ω : Set E} (hΩ_conv : Convex ℝ Ω)
    (hΩ_lf : IsLineFree Ω) (x : E) :
    volume (Ω ∩ {y : E | x - y ∈ Ω}) < ⊤ := by
  rcases (interior Ω).eq_empty_or_nonempty with hint0 | hint
  · have hvol0 : volume Ω = 0 := (hΩ_conv.addHaar_eq_zero_iff_interior_eq_empty).mpr hint0
    exact (le_trans (measure_mono inter_subset_left) hvol0.le).trans_lt ENNReal.zero_lt_top
  · exact (isBounded_inter_sub_of_isLineFree hΩ_conv hint hΩ_lf x).measure_lt_top

/-- **Converse along an interior line**: if `Ω` is convex, `x₀ ∈ interior Ω`, and `Ω` contains
`t ↦ x₀ + t • v` (`v ≠ 0`), then `volume (Ω ∩ {y | (2 • x₀) - y ∈ Ω}) = ⊤`. -/
theorem volume_inter_sub_eq_top_of_mem_interior_of_forall_line {Ω : Set E} (hΩ_conv : Convex ℝ Ω)
    {x₀ v : E} (hx₀ : x₀ ∈ interior Ω) (hv : v ≠ 0) (hline : ∀ t : ℝ, x₀ + t • v ∈ Ω) :
    volume (Ω ∩ {y : E | (2 • x₀) - y ∈ Ω}) = ⊤ := by
  set S : Set E := Ω ∩ {y : E | (2 • x₀) - y ∈ Ω}
  have hS_conv : Convex ℝ S := hΩ_conv.inter fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
    change (2 • x₀) - (a • y₁ + b • y₂) ∈ Ω
    rw [show (2 • x₀) - (a • y₁ + b • y₂) = a • ((2 • x₀) - y₁) + b • ((2 • x₀) - y₂) by
      conv_lhs => rw [← one_smul ℝ (2 • x₀), ← hab]
      module]
    exact hΩ_conv hy₁ hy₂ ha hb hab
  have hU_open : IsOpen (interior Ω ∩ {y : E | (2 • x₀) - y ∈ interior Ω}) :=
    isOpen_interior.inter (isOpen_interior.preimage (continuous_const.sub continuous_id))
  have hU_sub : interior Ω ∩ {y : E | (2 • x₀) - y ∈ interior Ω} ⊆ S :=
    fun _ ⟨h1, h2⟩ ↦ ⟨interior_subset h1, interior_subset (s := Ω) h2⟩
  have hS_int : (interior S).Nonempty :=
    ⟨x₀, interior_maximal hU_sub hU_open ⟨hx₀, by simpa [two_nsmul] using hx₀⟩⟩
  have hS_not_lf : ¬ IsLineFree S := not_isLineFree_iff.mpr ⟨x₀, v, hv, fun t ↦ ⟨hline t, by
    change (2 • x₀) - (x₀ + t • v) ∈ Ω
    rw [show (2 • x₀) - (x₀ + t • v) = x₀ + (-t) • v by rw [two_nsmul, neg_smul]; abel]
    exact hline (-t)⟩⟩
  by_contra hne_top
  exact hS_not_lf ((Measure.isBounded_iff_measure_ne_top_of_convex volume hS_conv hS_int).mpr
    hne_top).isLineFree

theorem volume_inter_sub_eq_top_of_isOpen_of_forall_line {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω) {x₀ v : E} (hv : v ≠ 0) (hline : ∀ t : ℝ, x₀ + t • v ∈ Ω) :
    volume (Ω ∩ {y : E | (2 • x₀) - y ∈ Ω}) = ⊤ :=
  volume_inter_sub_eq_top_of_mem_interior_of_forall_line hΩ_conv
    (by rw [hΩ_open.interior_eq]; simpa using hline 0) hv hline

/-- If a convex set `Ω` with nonempty interior is not line-free, some `x₀ ∈ interior Ω` satisfies
`volume (Ω ∩ {y | (2 • x₀) - y ∈ Ω}) = ⊤`. -/
theorem exists_volume_inter_sub_eq_top_of_not_isLineFree {Ω : Set E} (hΩ_conv : Convex ℝ Ω)
    (hΩ_int : (interior Ω).Nonempty) (hnot : ¬ IsLineFree Ω) :
    ∃ x₀ ∈ interior Ω, volume (Ω ∩ {y : E | (2 • x₀) - y ∈ Ω}) = ⊤ := by
  obtain ⟨p₀, hp₀⟩ := hΩ_int
  obtain ⟨z, v, hv, hline⟩ := not_isLineFree_iff.mp hnot
  let x₀ : E := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • z
  have hx₀_line (t : ℝ) : x₀ + t • v ∈ interior Ω := by
    have hmem := hΩ_conv.combo_interior_closure_mem_interior hp₀ (subset_closure (hline (2 * t)))
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    exact (show (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • (z + (2 * t) • v) = x₀ + t • v by
      dsimp [x₀]; module) ▸ hmem
  exact ⟨x₀, by simpa using hx₀_line 0, volume_inter_sub_eq_top_of_mem_interior_of_forall_line
    hΩ_conv (by simpa using hx₀_line 0) hv fun t ↦ interior_subset (hx₀_line t)⟩

/-- **Exact characterization of line-freeness**: a convex set `Ω` with nonempty interior is
line-free iff `volume (Ω ∩ {y | x - y ∈ Ω}) < ⊤` for all `x`. -/
theorem isLineFree_iff_forall_volume_inter_sub_lt_top {Ω : Set E} (hΩ_conv : Convex ℝ Ω)
    (hΩ_int : (interior Ω).Nonempty) :
    IsLineFree Ω ↔ ∀ x : E, volume (Ω ∩ {y : E | x - y ∈ Ω}) < ⊤ :=
  ⟨fun hlf x ↦ volume_inter_sub_lt_top_of_isLineFree hΩ_conv hlf x, fun hfin ↦ by
    by_contra hnot
    obtain ⟨x₀, _, htop⟩ := exists_volume_inter_sub_eq_top_of_not_isLineFree hΩ_conv hΩ_int hnot
    exact (hfin (2 • x₀)).ne htop⟩

end LineFreeMeasure

/-! ### 3. Brunn–Minkowski `(1/n)`-concavity and doubling bounds -/

section Concavity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Brunn–Minkowski $(1/n)$-concavity**: for any line-free convex set `Ω ⊆ E`,
$x \mapsto \omega_\Omega(x)^{1 / \dim E}$ is concave on `Ω + Ω`. -/
theorem concaveOn_autoconvolution_rpow {Ω : Set E} (hΩ_conv : Convex ℝ Ω)
    (hΩ_lf : IsLineFree Ω) :
    ConcaveOn ℝ (Ω + Ω)
      (fun x : E ↦ (autoconvolution Ω x) ^ (1 / (Module.finrank ℝ E : ℝ))) := by
  let S : Set (E × E) := {p : E × E | p.2 ∈ Ω ∧ p.1 - p.2 ∈ Ω}
  have hS_conv : Convex ℝ S := fun ⟨x₁, y₁⟩ ⟨hy₁, hxy₁⟩ ⟨x₂, y₂⟩ ⟨hy₂, hxy₂⟩ a b ha hb hab ↦
    ⟨hΩ_conv hy₁ hy₂ ha hb hab, by
      change (a • x₁ + b • x₂) - (a • y₁ + b • y₂) ∈ Ω
      rw [show (a • x₁ + b • x₂) - (a • y₁ + b • y₂) = a • (x₁ - y₁) + b • (x₂ - y₂) by module]
      exact hΩ_conv hxy₁ hxy₂ ha hb hab⟩
  have hfib (x : E) : Prod.mk x ⁻¹' S = Ω ∩ {y : E | x - y ∈ Ω} := rfl
  have hfst : Prod.fst '' S = Ω + Ω := Set.ext fun x ↦
    ⟨fun ⟨⟨x', y⟩, ⟨hy, hxy⟩, hx'⟩ ↦ hx' ▸ ⟨y, hy, x' - y, hxy, add_sub_cancel y x'⟩,
      fun ⟨u, hu, v, hv, huv⟩ ↦ huv ▸ ⟨(u + v, u), ⟨hu, by simpa using hv⟩, rfl⟩⟩
  have hconc := hS_conv.concaveOn_volume_real_preimage_prodMk_rpow fun x ↦
    hfib x ▸ (volume_inter_sub_lt_top_of_isLineFree hΩ_conv hΩ_lf x).ne
  rw [hfst] at hconc
  exact hconc.congr fun x _ ↦ by dsimp only; rw [one_div, hfib x, ← autoconvolution_def]

/-- **Midpoint doubling inequality on `Ω + Ω`**: for line-free convex `Ω` and `u, v ∈ Ω + Ω`,
$\omega_\Omega(u) \le 2^{\dim E}\,\omega_\Omega(\tfrac{1}{2} u + \tfrac{1}{2} v)$. -/
theorem autoconvolution_le_two_pow_mul_of_mem_add {Ω : Set E} (hΩ_conv : Convex ℝ Ω)
    (hΩ_lf : IsLineFree Ω) {u v : E} (hu : u ∈ Ω + Ω) (hv : v ∈ Ω + Ω) :
    autoconvolution Ω u ≤
      2 ^ Module.finrank ℝ E * autoconvolution Ω ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [Module.finrank_zero_of_subsingleton, pow_zero, one_mul,
      Subsingleton.elim ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) u]
  · set d : ℕ := Module.finrank ℝ E
    have hd : d ≠ 0 := Module.finrank_pos.ne'
    have hconc := (concaveOn_autoconvolution_rpow hΩ_conv hΩ_lf).2 hu hv
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hnonneg_v : 0 ≤ (autoconvolution Ω v) ^ (1 / (d : ℝ)) :=
      Real.rpow_nonneg (autoconvolution_nonneg Ω v) _
    have hnonneg_u : 0 ≤ (autoconvolution Ω u) ^ (1 / (d : ℝ)) :=
      Real.rpow_nonneg (autoconvolution_nonneg Ω u) _
    have hle : (autoconvolution Ω u) ^ (d : ℝ)⁻¹ ≤
        2 * (autoconvolution Ω ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)) ^ (d : ℝ)⁻¹ := by
      rw [← one_div]; dsimp only [smul_eq_mul] at hconc; linarith
    have hpow := pow_le_pow_left₀ (by rw [← one_div]; exact hnonneg_u) hle d
    rwa [mul_pow, Real.rpow_inv_natCast_pow (autoconvolution_nonneg Ω u) hd,
      Real.rpow_inv_natCast_pow (autoconvolution_nonneg Ω _) hd] at hpow

/-- **Overlap-sum doubling bound**: for line-free convex `Ω`, `x ∈ E`, and
`w ∈ (Ω ∩ {y | x - y ∈ Ω}) + (Ω ∩ {y | x - y ∈ Ω})`,
$\omega_\Omega(w) \le 2^{\dim E}\,\omega_\Omega(x)$. -/
theorem autoconvolution_le_two_pow_mul_of_mem_add_inter_sub {Ω : Set E} (hΩ_conv : Convex ℝ Ω)
    (hΩ_lf : IsLineFree Ω) {x w : E}
    (hw : w ∈ (Ω ∩ {y : E | x - y ∈ Ω}) + (Ω ∩ {y : E | x - y ∈ Ω})) :
    autoconvolution Ω w ≤ 2 ^ Module.finrank ℝ E * autoconvolution Ω x := by
  obtain ⟨y₁, ⟨hy₁, hxy₁⟩, y₂, ⟨hy₂, hxy₂⟩, rfl⟩ := hw
  have hmid : (1 / 2 : ℝ) • (y₁ + y₂) + (1 / 2 : ℝ) • ((x - y₁) + (x - y₂)) = x := by module
  have h := autoconvolution_le_two_pow_mul_of_mem_add hΩ_conv hΩ_lf ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    ⟨x - y₁, hxy₁, x - y₂, hxy₂, rfl⟩
  rwa [hmid] at h

end Concavity

/-! ### 4. Unit-ball and general-ball autoconvolution asymptotics -/

section BallBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma volume_real_unit_ball_orthogonal {e : E} (he : ‖e‖ = 1) :
    volume.real (Metric.ball (0 : (ℝ ∙ e)ᗮ) 1) =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))) 1) := by
  have hdim : Module.finrank ℝ (ℝ ∙ e)ᗮ = Module.finrank ℝ E - 1 :=
    Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one
      (norm_ne_zero_iff.mp (he ▸ one_ne_zero))
  let U : (ℝ ∙ e)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)) :=
    ((stdOrthonormalBasis ℝ (ℝ ∙ e)ᗮ).reindex (finCongr hdim)).repr
  have hpre : U ⁻¹' Metric.ball 0 1 = Metric.ball 0 1 := by ext w; simp
  rw [measureReal_def, measureReal_def,
    ← U.measurePreserving.measure_preimage measurableSet_ball.nullMeasurableSet, hpre]

/-- **Two-sided asymptotics for the unit-ball autoconvolution**: on any nontrivial
finite-dimensional real inner product space `E`, there exist `c₁, c₂ > 0` such that
`autoconvolution (Metric.ball 0 1) x` vanishes for `2 ≤ ‖x‖` and is comparable to
`(2 - ‖x‖) ^ ((finrank ℝ E + 1) / 2)` for `‖x‖ < 2`. -/
theorem autoconvolution_ball_zero_one_bounds [Nontrivial E] :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : E,
      (‖x‖ < 2 →
        c₁ * (2 - ‖x‖) ^ (((Module.finrank ℝ E : ℝ) + 1) / 2) ≤
            autoconvolution (Metric.ball (0 : E) 1) x ∧
          autoconvolution (Metric.ball (0 : E) 1) x ≤
            c₂ * (2 - ‖x‖) ^ (((Module.finrank ℝ E : ℝ) + 1) / 2)) ∧
      (2 ≤ ‖x‖ → autoconvolution (Metric.ball (0 : E) 1) x = 0) := by
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : 1 ≤ n := Module.finrank_pos
  set ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)
  have hω_pos : 0 < ω := ENNReal.toReal_pos
    (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_ne_top
  let c₁ : ℝ := ω * (2 / 4 ^ (((n : ℝ) + 1) / 2))
  let c₂ : ℝ := ω
  refine ⟨c₁, c₂, by positivity, hω_pos, fun x ↦ ⟨fun hx2 ↦ ?_, fun hx2 ↦ ?_⟩⟩
  · obtain ⟨e, he, hm_eq⟩ : ∃ e : E, ‖e‖ = 1 ∧ (1 / 2 : ℝ) • x = (‖x‖ / 2) • e := by
      by_cases hx0 : x = 0
      · subst hx0
        exact ⟨stdOrthonormalBasis ℝ E ⟨0, Module.finrank_pos⟩,
          (stdOrthonormalBasis ℝ E).orthonormal.1 ⟨0, Module.finrank_pos⟩, by simp⟩
      · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        refine ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ hnx.ne'], ?_⟩
        rw [smul_smul, show ‖x‖ / 2 * ‖x‖⁻¹ = 1 / 2 by
          rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hnx.ne', one_mul, one_div]]
    set m : E := (1 / 2 : ℝ) • x
    set r : ℝ := ‖x‖ / 2
    set h : ℝ := (2 - ‖x‖) / 2
    have hh_pos : 0 < h := by dsimp [h]; linarith
    have hh_le_one : h ≤ 1 := by dsimp [h]; linarith [norm_nonneg x]
    have hr_eq : r = 1 - h := by dsimp [r, h]; ring
    set L : Set E := {z : E | ‖m + z‖ < 1 ∧ ‖m - z‖ < 1}
    have hvol_shift : autoconvolution (Metric.ball (0 : E) 1) x = volume.real L := by
      have hset : Metric.ball (0 : E) 1 ∩ {y : E | x - y ∈ Metric.ball (0 : E) 1} = m +ᵥ L := by
        ext y
        simp only [mem_inter_iff, mem_ball_zero_iff, mem_ofPred_eq, mem_vadd_set_iff_neg_vadd_mem,
          vadd_eq_add, L]
        exact ⟨fun ⟨hy, hxy⟩ ↦ ⟨by rwa [add_neg_cancel_left],
            by rwa [show m - (-m + y) = x - y by dsimp [m]; module]⟩,
          fun ⟨hy, hxy⟩ ↦ ⟨by simpa [add_neg_cancel_left] using hy,
            by rwa [show x - y = m - (-m + y) by dsimp [m]; module]⟩⟩
      rw [autoconvolution_def, hset, measureReal_def, measureReal_def, measure_vadd_set_eq]
    have hmp := TauCeti.measurePreserving_orthogonalLineEquiv e he
    have hL_meas : MeasurableSet L :=
      (isOpen_lt (continuous_const.add continuous_id).norm continuous_const).measurableSet.inter
        (isOpen_lt (continuous_const.sub continuous_id).norm continuous_const).measurableSet
    set S : Set ((ℝ ∙ e)ᗮ × ℝ) := TauCeti.orthogonalLineEquiv e he ⁻¹' L
    have hvol_S : volume.real L = volume.real S := by
      rw [measureReal_def, measureReal_def, Measure.volume_eq_prod]
      exact congrArg ENNReal.toReal (hmp.measure_preimage hL_meas.nullMeasurableSet).symm
    have hmem_S (w : (ℝ ∙ e)ᗮ) (t : ℝ) :
        (w, t) ∈ S ↔ ‖w‖ ^ 2 + (r + t) ^ 2 < 1 ∧ ‖w‖ ^ 2 + (r - t) ^ 2 < 1 := by
      rw [mem_preimage, TauCeti.orthogonalLineEquiv_apply]
      change ‖m + ((w : E) + t • e)‖ < 1 ∧ ‖m - ((w : E) + t • e)‖ < 1 ↔ _
      have h1 : m + ((w : E) + t • e) = (w : E) + (r + t) • e := by rw [hm_eq, add_smul]; abel
      have h2 : m - ((w : E) + t • e) = ((-w : (ℝ ∙ e)ᗮ) : E) + (r - t) • e := by
        rw [hm_eq, sub_smul, Submodule.coe_neg]; abel
      have hsq1 : ‖(w : E) + (r + t) • e‖ < 1 ↔ ‖w‖ ^ 2 + (r + t) ^ 2 < 1 := by
        rw [← sq_lt_one_iff₀ (norm_nonneg _), TauCeti.norm_add_smul_sq e he]
      have hsq2 : ‖((-w : (ℝ ∙ e)ᗮ) : E) + (r - t) • e‖ < 1 ↔ ‖w‖ ^ 2 + (r - t) ^ 2 < 1 := by
        rw [← sq_lt_one_iff₀ (norm_nonneg _), TauCeti.norm_add_smul_sq e he, norm_neg]
      rw [h1, h2, hsq1, hsq2]
    have hdim_orth : Module.finrank ℝ (ℝ ∙ e)ᗮ = n - 1 :=
      Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one
        (norm_ne_zero_iff.mp (he ▸ one_ne_zero))
    have hcyl_vol {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
        volume.real (Metric.ball (0 : (ℝ ∙ e)ᗮ) √a ×ˢ Ioo (-b) b) =
          ω * (2 * b * a ^ (((n : ℝ) - 1) / 2)) := by
      have hρ : 0 < √a := Real.sqrt_pos.mpr ha
      rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
        Measure.addHaar_ball_of_pos volume 0 hρ, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), ← measureReal_def, ← measureReal_def, hdim_orth,
        volume_real_unit_ball_orthogonal he, Real.volume_real_Ioo,
        show b - -b = 2 * b by ring, max_eq_left (by positivity), Real.sqrt_eq_rpow,
        ← Real.rpow_natCast, ← Real.rpow_mul ha.le, Nat.cast_sub hn_pos, Nat.cast_one,
        show (1 / 2 : ℝ) * ((n : ℝ) - 1) = ((n : ℝ) - 1) / 2 by ring]
      dsimp only [ω]; ring
    set B₁ : Set ((ℝ ∙ e)ᗮ × ℝ) :=
      Metric.ball (0 : (ℝ ∙ e)ᗮ) √(h / 2) ×ˢ Ioo (-(h / 2)) (h / 2)
    have hsub_low : B₁ ⊆ S := by
      rintro ⟨w, t⟩ ⟨hw, ht⟩; dsimp only at hw ht
      rw [hmem_S]; rw [mem_ball_zero_iff] at hw
      have hw_sq : ‖w‖ ^ 2 < h / 2 := by
        have hsq : ‖w‖ ^ 2 < √(h / 2) ^ 2 := sq_lt_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg w), abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
          exact hw)
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have hstep {s : ℝ} (hs1 : -(h / 2) < s) (hs2 : s < h / 2) : ‖w‖ ^ 2 + (r + s) ^ 2 < 1 := by
        have hrs : (r + s) ^ 2 < (1 - h / 2) ^ 2 := sq_lt_sq.mpr (by
          rw [abs_lt, abs_of_pos (by linarith)]; exact ⟨by linarith [hr_eq], by linarith [hr_eq]⟩)
        nlinarith
      rw [Set.mem_Ioo] at ht
      exact ⟨hstep ht.1 ht.2, by simpa [sub_eq_add_neg] using hstep (by linarith) (by linarith)⟩
    set B₂ : Set ((ℝ ∙ e)ᗮ × ℝ) := Metric.ball (0 : (ℝ ∙ e)ᗮ) √(2 * h) ×ˢ Ioo (-h) h
    have hsub_high : S ⊆ B₂ := by
      rintro ⟨w, t⟩ hwt; rw [hmem_S] at hwt
      refine ⟨mem_ball_zero_iff.mpr ?_, Set.mem_Ioo.mpr ?_⟩
      · have hw_sq : ‖w‖ ^ 2 < 2 * h := by
          rcases le_total 0 t with ht0 | ht0 <;> nlinarith [hr_eq, hwt.1, hwt.2]
        rw [← Real.sqrt_sq (norm_nonneg w)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hw_sq
      · exact ⟨by nlinarith [hr_eq, hwt.2, sq_nonneg ‖w‖, sq_nonneg (r - t - 1)],
          by nlinarith [hr_eq, hwt.1, sq_nonneg ‖w‖, sq_nonneg (r + t - 1)]⟩
    have hB₂_fin : volume B₂ ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_ball_ne_top (by simp)
    have hS_fin : volume S ≠ ⊤ := ne_top_of_le_ne_top hB₂_fin (measure_mono hsub_high)
    have hexp : 1 + ((n : ℝ) - 1) / 2 = ((n : ℝ) + 1) / 2 := by ring
    have hvol_B₁ : volume.real B₁ = c₁ * (2 - ‖x‖) ^ (((n : ℝ) + 1) / 2) := by
      have hh2 : h / 2 = (2 - ‖x‖) / 4 := by dsimp [h]; ring
      have hd_pos : 0 < (2 - ‖x‖) / 4 := by linarith
      rw [hcyl_vol (by positivity) (by positivity), hh2]
      calc ω * (2 * ((2 - ‖x‖) / 4) * ((2 - ‖x‖) / 4) ^ (((n : ℝ) - 1) / 2))
          = ω * (2 * (((2 - ‖x‖) / 4) ^ (1 : ℝ) * ((2 - ‖x‖) / 4) ^ (((n : ℝ) - 1) / 2))) := by
            rw [Real.rpow_one]; ring
        _ = c₁ * (2 - ‖x‖) ^ (((n : ℝ) + 1) / 2) := by
            rw [← Real.rpow_add hd_pos, hexp, Real.div_rpow (by linarith) (by norm_num)]
            dsimp [c₁]; ring
    have hvol_B₂ : volume.real B₂ = c₂ * (2 - ‖x‖) ^ (((n : ℝ) + 1) / 2) := by
      have h2h : 2 * h = 2 - ‖x‖ := by dsimp [h]; ring
      have hd_pos : 0 < 2 - ‖x‖ := by linarith
      rw [hcyl_vol (by positivity) hh_pos, h2h]
      calc ω * ((2 - ‖x‖) * (2 - ‖x‖) ^ (((n : ℝ) - 1) / 2))
          = c₂ * ((2 - ‖x‖) ^ (1 : ℝ) * (2 - ‖x‖) ^ (((n : ℝ) - 1) / 2)) := by
            dsimp [c₂]; rw [Real.rpow_one]
        _ = c₂ * (2 - ‖x‖) ^ (((n : ℝ) + 1) / 2) := by rw [← Real.rpow_add hd_pos, hexp]
    rw [hvol_shift, hvol_S]
    exact ⟨hvol_B₁ ▸ measureReal_mono hsub_low hS_fin,
      hvol_B₂ ▸ measureReal_mono hsub_high hB₂_fin⟩
  · refine autoconvolution_eq_zero_of_notMem_add fun ⟨u, hu, v, hv, huv⟩ ↦ ?_
    rw [mem_ball_zero_iff] at hu hv; dsimp only at huv; rw [← huv] at hx2
    linarith [norm_add_le u v]

theorem autoconvolution_ball_eq (c : E) {R : ℝ} (hR : 0 < R) (x : E) :
    autoconvolution (Metric.ball c R) x =
      R ^ Module.finrank ℝ E * autoconvolution (Metric.ball (0 : E) 1) (R⁻¹ • (x - 2 • c)) := by
  have hball : Metric.ball c R = c +ᵥ (R • Metric.ball (0 : E) 1) := Set.ext fun y ↦ by
    rw [mem_ball, dist_eq_norm, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      mem_smul_set_iff_inv_smul_mem₀ hR.ne', mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR), inv_mul_lt_iff₀ hR, mul_one, show y - c = -c + y by abel]
  rw [hball, autoconvolution_vadd_apply]
  conv_lhs => rw [show x - 2 • c = R • (R⁻¹ • (x - 2 • c)) by rw [smul_inv_smul₀ hR.ne']]
  exact autoconvolution_smul hR _ _

/-- **Scaled/translated upper bound for Euclidean balls**: there exists a dimensional constant
`C > 0` such that for all `c : E`, `R > 0`, and `x : E`,
$\omega_{B(c, R)}(x) \le C\,R^{(\dim E - 1) / 2}\,\max(2R - \|x - 2c\|, 0)^{(\dim E + 1) / 2}$. -/
theorem autoconvolution_ball_le [Nontrivial E] :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : E) {R : ℝ}, 0 < R → ∀ x : E,
      autoconvolution (Metric.ball c R) x ≤
        C * R ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) *
          (max (2 * R - ‖x - 2 • c‖) 0) ^ (((Module.finrank ℝ E : ℝ) + 1) / 2) := by
  obtain ⟨_, C, _, hC_pos, hbounds⟩ := autoconvolution_ball_zero_one_bounds (E := E)
  set n : ℕ := Module.finrank ℝ E
  refine ⟨C, hC_pos, fun c {R} hR x ↦ ?_⟩
  rw [autoconvolution_ball_eq c hR x]
  set z : E := R⁻¹ • (x - 2 • c)
  have hz_norm : ‖z‖ = R⁻¹ * ‖x - 2 • c‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  rcases lt_or_ge ‖z‖ 2 with hz2 | hz2
  · have hlt : ‖x - 2 • c‖ < 2 * R := by
      have := mul_lt_mul_of_pos_left hz2 hR
      rwa [hz_norm, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul, mul_comm R 2] at this
    have hd_pos : 0 < 2 * R - ‖x - 2 • c‖ := sub_pos.mpr hlt
    have h2z : 2 - ‖z‖ = (2 * R - ‖x - 2 • c‖) / R := by
      rw [hz_norm, sub_div, mul_div_cancel_right₀ 2 hR.ne', div_eq_inv_mul]
    calc R ^ n * autoconvolution (Metric.ball (0 : E) 1) z
        ≤ R ^ n * (C * (2 - ‖z‖) ^ (((n : ℝ) + 1) / 2)) :=
          mul_le_mul_of_nonneg_left ((hbounds z).1 hz2).2 (by positivity)
      _ = C * (R ^ (n : ℝ) / R ^ (((n : ℝ) + 1) / 2)) *
            (2 * R - ‖x - 2 • c‖) ^ (((n : ℝ) + 1) / 2) := by
          rw [h2z, Real.div_rpow hd_pos.le hR.le, Real.rpow_natCast]; ring
      _ = C * R ^ (((n : ℝ) - 1) / 2) *
            (max (2 * R - ‖x - 2 • c‖) 0) ^ (((n : ℝ) + 1) / 2) := by
          rw [← Real.rpow_sub hR, show (n : ℝ) - ((n : ℝ) + 1) / 2 = ((n : ℝ) - 1) / 2 by ring,
            max_eq_left hd_pos.le]
  · rw [(hbounds z).2 hz2, mul_zero]; positivity

end BallBounds
end Convex
