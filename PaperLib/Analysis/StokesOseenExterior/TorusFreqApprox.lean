module

public import PaperLib.Analysis.StokesOseenExterior.TorusMultiplier

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Torus-Space Dilation Invariance, Schwartz Trigonometric Polynomials, and Annular Density

This module establishes harmonic-analytic dilation and approximation results on
$G_{\mathcal{T}} = \mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$:

1. **Spatial dilation invariance of torus-space $L^q$ multipliers**
   (`TauCeti.PDE.isTorusSpaceLpMultiplier_comp_smul`): dilating the spatial frequency variable
   $\xi \mapsto \alpha \xi$ ($\alpha > 0$) preserves `IsTorusSpaceLpMultiplier` with the exact same
   operator norm bound $C_m$.
2. **Schwartz-coefficient trigonometric polynomials** (`TauCeti.PDE.torusTrigEval`): exact
   computation of `torusSpaceFourier` and `torusSpaceMultiplierOp` on finite trigonometric
   polynomials with Schwartz spatial coefficients, and Fatou-lemma extension of
   `IsTorusSpaceLpMultiplier` from compactly supported periodic test functions to Schwartz
   trigonometric polynomials
   (`TauCeti.PDE.IsTorusSpaceLpMultiplier.memLp_and_lpNorm_le_torusTrigEval`).
3. **Frequency-annular $L^q$ density** (`TauCeti.PDE.exists_annular_torusTrigEval_lpNorm_sub_lt`):
   for every $q > 1$, trigonometric polynomials whose spatial Fourier transforms are smooth,
   compactly supported, and vanish in a neighborhood of $0 \in \mathbb{R}^3$ are dense in
   $L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3; \mathbb{C}^3)$.

## Main declarations

* `TauCeti.PDE.isTorusSpaceLpMultiplier_comp_smul`: spatial dilation invariance of
  `IsTorusSpaceLpMultiplier` with exact constant preservation.
* `TauCeti.PDE.torusTrigEval`, `TauCeti.PDE.torusSpaceFourier_torusTrigEval`,
  `TauCeti.PDE.torusSpaceMultiplierOp_torusTrigEval`,
  `TauCeti.PDE.IsTorusSpaceLpMultiplier.memLp_and_lpNorm_le_torusTrigEval`: Schwartz trigonometric
  polynomials, exact Fourier action, and Fatou-lemma $L^q$ multiplier extension.
* `TauCeti.PDE.exists_annular_torusTrigEval_lpNorm_sub_lt`: $L^q$ density of frequency-annular
  Schwartz trigonometric polynomials for $1 < q < \infty$.
-/

@[expose] public section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal FourierTransform SchwartzMap

/-! ### Spatial Dilation Invariance of Torus-Space $L^q$ Multipliers -/

section SpatialDilationInvariance

private lemma isPeriodicSpaceTimeTest_comp_smul {T α : ℝ} (hα : 0 < α)
    {φ : ℝ × Euclid3 → ℝ} (hφ : IsPeriodicSpaceTimeTest T φ) :
    IsPeriodicSpaceTimeTest T (fun p : ℝ × Euclid3 ↦ φ (p.1, α • p.2)) := by
  rw [isPeriodicSpaceTimeTest_iff] at hφ ⊢
  obtain ⟨hcd, hper, R, hRpos, hR⟩ := hφ
  refine ⟨hcd.comp (contDiff_fst.prodMk (contDiff_const_smul α |>.comp contDiff_snd)),
    fun t x ↦ hper t (α • x), R / α, div_pos hRpos hα, fun t x hx ↦ hR t (α • x) ?_⟩
  rw [norm_smul, Real.norm_of_nonneg hα.le]
  exact (div_le_iff₀' hα).mp hx

private lemma isComplexPeriodicSpaceTimeTest_comp_smul {T α : ℝ} (hα : 0 < α)
    {g : ℝ × Euclid3 → ℂ} (hg : IsComplexPeriodicSpaceTimeTest T g) :
    IsComplexPeriodicSpaceTimeTest T (fun p : ℝ × Euclid3 ↦ g (p.1, α • p.2)) :=
  ⟨isPeriodicSpaceTimeTest_comp_smul hα hg.1, isPeriodicSpaceTimeTest_comp_smul hα hg.2⟩

private lemma liftComplexPeriodicSpaceTime_comp_smul (T : ℝ) {α : ℝ} (hα : 0 < α)
    {g : ℝ × Euclid3 → ℂ} (hg : IsComplexPeriodicSpaceTimeTest T g)
    (p : AddCircle T × Euclid3) :
    liftComplexPeriodicSpaceTime T (isComplexPeriodicSpaceTimeTest_comp_smul hα hg) p =
      liftComplexPeriodicSpaceTime T hg (p.1, α • p.2) := by
  rcases p with ⟨s, x⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
  simp

private lemma eLpNorm_comp_snd_smul (T : ℝ) [Fact (0 < T)] {c : ℝ} (hc : c ≠ 0)
    (p : ℝ≥0∞) (H : AddCircle T × Euclid3 → ℂ) :
    eLpNorm (fun z : AddCircle T × Euclid3 ↦ H (z.1, c • z.2)) p (torusSpaceMeasure T) =
      ENNReal.ofReal (|c⁻¹| ^ ((3 : ℝ) / p.toReal)) * eLpNorm H p (torusSpaceMeasure T) := by
  let e : AddCircle T × Euclid3 ≃ₜ AddCircle T × Euclid3 :=
    (Homeomorph.refl (AddCircle T)).prodCongr (Homeomorph.smul (Units.mk0 c hc))
  have hcomp : (fun z : AddCircle T × Euclid3 ↦ H (z.1, c • z.2)) = H ∘ e :=
    funext fun _ ↦ rfl
  have hmap : Measure.map e (torusSpaceMeasure T) =
      ENNReal.ofReal |(c ^ 3)⁻¹| • torusSpaceMeasure T := by
    rw [torusSpaceMeasure_def]
    have hprod : Measure.map (Prod.map id (fun x : Euclid3 ↦ c • x))
        ((@AddCircle.haarAddCircle T _).prod volume) =
        (Measure.map id (@AddCircle.haarAddCircle T _)).prod
          (Measure.map (fun x : Euclid3 ↦ c • x) (volume : Measure Euclid3)) := by
      exact (Measure.map_prod_map (@AddCircle.haarAddCircle T _) (volume : Measure Euclid3)
        measurable_id (measurable_const_smul c)).symm
    change Measure.map (Prod.map id (fun x : Euclid3 ↦ c • x))
        ((@AddCircle.haarAddCircle T _).prod volume) = _
    rw [hprod, Measure.map_id, Measure.map_addHaar_smul (volume : Measure Euclid3) hc,
      Measure.prod_smul_right, finrank_euclideanSpace_fin]
  have hne : ENNReal.ofReal |(c ^ 3)⁻¹| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.mpr (inv_ne_zero (pow_ne_zero 3 hc))
  rw [hcomp, ← e.measurableEmbedding.eLpNorm_map_measure, hmap,
    eLpNorm_smul_measure_of_ne_zero hne, smul_eq_mul]
  congr 1
  rw [← inv_pow, abs_pow, ENNReal.ofReal_rpow_of_pos (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat, one_div,
    ENNReal.toReal_inv, div_eq_mul_inv]

private lemma memLp_comp_snd_smul (T : ℝ) [Fact (0 < T)] {c : ℝ} (hc : c ≠ 0)
    {p : ℝ≥0∞} {H : AddCircle T × Euclid3 → ℂ}
    (hH : MemLp H p (torusSpaceMeasure T)) :
    MemLp (fun z : AddCircle T × Euclid3 ↦ H (z.1, c • z.2)) p (torusSpaceMeasure T) := by
  rw [memLp_iff, eLpNorm_comp_snd_smul T hc p H]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH

private lemma torusSpaceFourier_comp_snd_smul (T : ℝ) [Fact (0 < T)] {α : ℝ} (hα : 0 < α)
    {G : AddCircle T × Euclid3 → ℂ} (hG : Integrable G (torusSpaceMeasure T))
    (k : ℤ) (ξ : Euclid3) :
    torusSpaceFourier T (fun z ↦ G (z.1, α • z.2)) k ξ =
      ((α ^ 3)⁻¹ : ℂ) * torusSpaceFourier T G k (α⁻¹ • ξ) := by
  rw [torusSpaceFourier_def, torusSpaceFourier_def, torusSpaceMeasure_def]
  have hG_smul : Integrable (fun z : AddCircle T × Euclid3 ↦ G (z.1, α • z.2))
      ((@AddCircle.haarAddCircle T _).prod volume) := by
    rw [← memLp_one_iff_integrable] at hG ⊢
    exact memLp_comp_snd_smul T hα.ne' hG
  have hint1 : Integrable (fun p : AddCircle T × Euclid3 ↦
      (fourier (-k) p.1 : ℂ) * (Real.fourierChar (-inner ℝ p.2 ξ) : ℂ) * G (p.1, α • p.2))
      ((@AddCircle.haarAddCircle T _).prod volume) := by
    have hc : Continuous (fun p : AddCircle T × Euclid3 ↦
        (fourier (-k) p.1 : ℂ) * (Real.fourierChar (-inner ℝ p.2 ξ) : ℂ)) := by fun_prop
    exact hG_smul.norm.mono' (hc.aestronglyMeasurable.mul hG_smul.aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ by simp)
  have hint2 : Integrable (fun p : AddCircle T × Euclid3 ↦
      (fourier (-k) p.1 : ℂ) * (Real.fourierChar (-inner ℝ p.2 (α⁻¹ • ξ)) : ℂ) * G p)
      ((@AddCircle.haarAddCircle T _).prod volume) := by
    have hc : Continuous (fun p : AddCircle T × Euclid3 ↦
        (fourier (-k) p.1 : ℂ) * (Real.fourierChar (-inner ℝ p.2 (α⁻¹ • ξ)) : ℂ)) := by
      fun_prop
    exact hG.norm.mono' (hc.aestronglyMeasurable.mul hG.aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ by simp)
  rw [integral_prod _ hint1, integral_prod _ hint2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  have hinner (x : Euclid3) : inner ℝ x ξ = inner ℝ (α • x) (α⁻¹ • ξ) := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      mul_inv_cancel₀ hα.ne', one_mul]
  simp_rw [hinner]
  have hsub := Measure.integral_comp_smul (volume : Measure Euclid3)
    (fun y : Euclid3 ↦ (fourier (-k) t : ℂ) *
      (Real.fourierChar (-inner ℝ y (α⁻¹ • ξ)) : ℂ) * G (t, y)) α
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity : 0 < (α ^ 3)⁻¹),
    Complex.real_smul] at hsub
  push_cast at hsub
  exact hsub

private lemma torusSpaceMultiplierOp_comp_smul (T : ℝ) [Fact (0 < T)] {α : ℝ} (hα : 0 < α)
    (m : ℤ → Euclid3 → ℂ) {G : AddCircle T × Euclid3 → ℂ}
    (hG : Integrable G (torusSpaceMeasure T)) (p : AddCircle T × Euclid3) :
    torusSpaceMultiplierOp T (fun k ξ ↦ m k (α • ξ)) G p =
      torusSpaceMultiplierOp T m (fun z ↦ G (z.1, α • z.2)) (p.1, α⁻¹ • p.2) := by
  rw [torusSpaceMultiplierOp_def, torusSpaceMultiplierOp_def]
  congr 1; ext k; congr 1
  have hsub := Measure.integral_comp_smul (volume : Measure Euclid3)
    (fun η : Euclid3 ↦ (Real.fourierChar (inner ℝ (α⁻¹ • p.2) η) : ℂ) *
      (m k η * torusSpaceFourier T (fun z ↦ G (z.1, α • z.2)) k η)) α
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity : 0 < (α ^ 3)⁻¹),
    Complex.real_smul] at hsub
  have hscale : ∀ ξ : Euclid3,
      (Real.fourierChar (inner ℝ (α⁻¹ • p.2) (α • ξ)) : ℂ) *
        (m k (α • ξ) * torusSpaceFourier T (fun z ↦ G (z.1, α • z.2)) k (α • ξ)) =
      (((α ^ 3)⁻¹ : ℝ) : ℂ) *
        ((Real.fourierChar (inner ℝ p.2 ξ) : ℂ) *
          (m k (α • ξ) * torusSpaceFourier T G k ξ)) := by
    intro ξ
    have h1 : inner ℝ (α⁻¹ • p.2) (α • ξ) = inner ℝ p.2 ξ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
        inv_mul_cancel₀ hα.ne', one_mul]
    rw [h1, torusSpaceFourier_comp_snd_smul T hα hG k (α • ξ), inv_smul_smul₀ hα.ne']
    push_cast; ring
  simp_rw [hscale] at hsub
  rw [integral_const_mul] at hsub
  have hne : (((α ^ 3)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (inv_ne_zero (pow_ne_zero 3 hα.ne'))
  exact mul_left_cancel₀ hne hsub

/-- **Spatial dilation invariance of torus-space $L^q$ multipliers**: for any $\alpha > 0$ and
$q > 0$, composing a symbol $m(k, \xi)$ with spatial dilation $\xi \mapsto \alpha \xi$ preserves
`IsTorusSpaceLpMultiplier` with the exact same constant $C_m$. -/
theorem isTorusSpaceLpMultiplier_comp_smul {T q C_m α : ℝ} [Fact (0 < T)] (hq : 0 < q)
    (hα : 0 < α) {m : ℤ → Euclid3 → ℂ} (hm : IsTorusSpaceLpMultiplier T q C_m m) :
    IsTorusSpaceLpMultiplier T q C_m (fun k ξ ↦ m k (α • ξ)) := by
  refine ⟨hm.1, fun g hg ↦ ?_⟩
  let G := liftComplexPeriodicSpaceTime T hg
  let hgα := isComplexPeriodicSpaceTimeTest_comp_smul hα hg
  let Gα := liftComplexPeriodicSpaceTime T hgα
  have hG_int : Integrable G (torusSpaceMeasure T) :=
    (continuous_liftComplexPeriodicSpaceTime T hg).integrable_of_hasCompactSupport
      (hasCompactSupport_liftComplexPeriodicSpaceTime T hg)
  have hGα_eq : Gα = fun z ↦ G (z.1, α • z.2) :=
    funext (liftComplexPeriodicSpaceTime_comp_smul T hα hg)
  have hop_eq : torusSpaceMultiplierOp T (fun k ξ ↦ m k (α • ξ)) G =
      fun z ↦ torusSpaceMultiplierOp T m Gα (z.1, α⁻¹ • z.2) := by
    ext z; rw [hGα_eq]; exact torusSpaceMultiplierOp_comp_smul T hα m hG_int z
  obtain ⟨hmem_α, hle_α⟩ := hm.2 _ hgα
  have hmem : MemLp (torusSpaceMultiplierOp T (fun k ξ ↦ m k (α • ξ)) G)
      (ENNReal.ofReal q) (torusSpaceMeasure T) := by
    rw [hop_eq]; exact memLp_comp_snd_smul T (inv_ne_zero hα.ne') hmem_α
  refine ⟨hmem, ?_⟩
  have hnorm_op :
      lpNorm (torusSpaceMultiplierOp T (fun k ξ ↦ m k (α • ξ)) G)
        (ENNReal.ofReal q) (torusSpaceMeasure T) =
      α ^ ((3 : ℝ) / q) *
        lpNorm (torusSpaceMultiplierOp T m Gα) (ENNReal.ofReal q) (torusSpaceMeasure T) := by
    rw [hop_eq, ← toReal_eLpNorm, ← toReal_eLpNorm,
      eLpNorm_comp_snd_smul T (inv_ne_zero hα.ne'),
      ENNReal.toReal_mul, inv_inv, abs_of_pos hα, ENNReal.toReal_ofReal hq.le,
      ENNReal.toReal_ofReal (by positivity)]
  have hnorm_G :
      lpNorm Gα (ENNReal.ofReal q) (torusSpaceMeasure T) =
      α⁻¹ ^ ((3 : ℝ) / q) * lpNorm G (ENNReal.ofReal q) (torusSpaceMeasure T) := by
    rw [hGα_eq, ← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_comp_snd_smul T hα.ne',
      ENNReal.toReal_mul, abs_of_pos (inv_pos.mpr hα), ENNReal.toReal_ofReal hq.le,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hnorm_op]
  calc α ^ ((3 : ℝ) / q) *
        lpNorm (torusSpaceMultiplierOp T m Gα) (ENNReal.ofReal q) (torusSpaceMeasure T)
      ≤ α ^ ((3 : ℝ) / q) * (C_m * lpNorm Gα (ENNReal.ofReal q) (torusSpaceMeasure T)) :=
        mul_le_mul_of_nonneg_left hle_α (by positivity)
    _ = C_m * (α ^ ((3 : ℝ) / q) * α⁻¹ ^ ((3 : ℝ) / q)) *
          lpNorm G (ENNReal.ofReal q) (torusSpaceMeasure T) := by rw [hnorm_G]; ring
    _ = C_m * lpNorm G (ENNReal.ofReal q) (torusSpaceMeasure T) := by
        rw [← Real.mul_rpow hα.le (inv_nonneg.mpr hα.le),
          mul_inv_cancel₀ hα.ne', Real.one_rpow, mul_one]

end SpatialDilationInvariance

/-! ### Schwartz Trigonometric Polynomials and Fatou Multiplier Extension -/

section SchwartzTrigPolynomials

/-- Evaluation of a finite trigonometric polynomial with Schwartz spatial coefficients on
$\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$. -/
noncomputable def torusTrigEval (T : ℝ) (F : Finset ℤ) (φ : ℤ → 𝓢(Euclid3, ℂ)) :
    AddCircle T × Euclid3 → ℂ :=
  fun p ↦ ∑ k ∈ F, (fourier k p.1 : ℂ) * φ k p.2

/-- Definitional unfolding of `torusTrigEval`. -/
lemma torusTrigEval_def (T : ℝ) (F : Finset ℤ) (φ : ℤ → 𝓢(Euclid3, ℂ))
    (p : AddCircle T × Euclid3) :
    torusTrigEval T F φ p = ∑ k ∈ F, (fourier k p.1 : ℂ) * φ k p.2 := rfl

/-- Evaluation of `torusTrigEval` on the empty mode set vanishes identically. -/
@[simp]
lemma torusTrigEval_empty (T : ℝ) (φ : ℤ → 𝓢(Euclid3, ℂ)) :
    torusTrigEval T ∅ φ = 0 := by ext p; simp [torusTrigEval]

/-- Evaluation of `torusTrigEval` with zero spatial profiles vanishes identically. -/
@[simp]
lemma torusTrigEval_zero (T : ℝ) (F : Finset ℤ) :
    torusTrigEval T F 0 = 0 := by ext p; simp [torusTrigEval]

/-- Additivity of `torusTrigEval` in the spatial Schwartz coefficients. -/
lemma torusTrigEval_add (T : ℝ) (F : Finset ℤ) (φ₁ φ₂ : ℤ → 𝓢(Euclid3, ℂ)) :
    torusTrigEval T F (φ₁ + φ₂) = torusTrigEval T F φ₁ + torusTrigEval T F φ₂ := by
  ext p; simp [torusTrigEval, mul_add, Finset.sum_add_distrib]

/-- Subtraction law for `torusTrigEval` in the spatial Schwartz coefficients. -/
lemma torusTrigEval_sub (T : ℝ) (F : Finset ℤ) (φ₁ φ₂ : ℤ → 𝓢(Euclid3, ℂ)) :
    torusTrigEval T F (φ₁ - φ₂) = torusTrigEval T F φ₁ - torusTrigEval T F φ₂ := by
  ext p; simp [torusTrigEval, mul_sub, Finset.sum_sub_distrib]

/-- Continuity of `torusTrigEval T F φ` on $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$. -/
theorem continuous_torusTrigEval (T : ℝ) (F : Finset ℤ) (φ : ℤ → 𝓢(Euclid3, ℂ)) :
    Continuous (torusTrigEval T F φ) :=
  continuous_finsetSum F fun k _ ↦
    ((fourier k).continuous.comp continuous_fst).mul ((φ k).continuous.comp continuous_snd)

/-- Every `torusTrigEval T F φ` belongs to $L^p(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3)$
for every $p \in [0, \infty]$. -/
theorem memLp_torusTrigEval (T : ℝ) [Fact (0 < T)] (F : Finset ℤ)
    (φ : ℤ → 𝓢(Euclid3, ℂ)) (p : ℝ≥0∞) :
    MemLp (torusTrigEval T F φ) p (torusSpaceMeasure T) := by
  have heq : torusTrigEval T F φ =
      fun z : AddCircle T × Euclid3 ↦ ∑ k ∈ F, (fourier k z.1 : ℂ) * φ k z.2 := rfl
  rw [heq]
  refine memLp_finsetSum F fun k _ ↦ ?_
  have hmem_snd :
      MemLp (fun z : AddCircle T × Euclid3 ↦ (φ k z.2 : ℂ)) p (torusSpaceMeasure T) :=
    ((φ k).memLp p volume).comp_snd (@AddCircle.haarAddCircle T _)
  refine hmem_snd.norm.mono'
    ((((fourier k).continuous.comp continuous_fst).mul
      ((φ k).continuous.comp continuous_snd)).aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ by simp)

private lemma eLpNorm_comp_snd_torusSpace (T : ℝ) [Fact (0 < T)] {F : Type*}
    [NormedAddCommGroup F] {g : Euclid3 → F}
    (hg : AEStronglyMeasurable g volume) (p : ℝ≥0∞) :
    eLpNorm (fun z : AddCircle T × Euclid3 ↦ g z.2) p (torusSpaceMeasure T) =
      eLpNorm g p volume := by
  rw [torusSpaceMeasure_def]
  exact eLpNorm_comp_measurePreserving hg measurePreserving_snd

private lemma integral_fourier_neg_mul_fourier (T : ℝ) [Fact (0 < T)] (m k : ℤ) :
    ∫ t : AddCircle T, (fourier (-m) t : ℂ) * (fourier k t : ℂ)
      ∂(@AddCircle.haarAddCircle T _) = if m = k then 1 else 0 := by
  have hmul : (fun t : AddCircle T ↦ (fourier (-m) t : ℂ) * (fourier k t : ℂ)) =
      fun t : AddCircle T ↦ (fourier (-m + k) t : ℂ) := by
    ext t; exact (fourier_add (m := -m) (n := k) (x := t)).symm
  rw [hmul]
  split_ifs with h
  · subst h; simp
  · have hne : -m + k ≠ 0 := by omega
    exact integral_eq_zero_of_add_right_eq_neg (μ := @AddCircle.haarAddCircle T _)
      (fourier_add_half_inv_index hne (Fact.out (p := 0 < T)))

/-- Exact action of `torusSpaceFourier` on `torusTrigEval`: mode $m$ extracts the spatial Fourier
transform $\mathcal{F}(\varphi_m)(\xi)$ when $m \in F$, and vanishes when $m \notin F$. -/
theorem torusSpaceFourier_torusTrigEval (T : ℝ) [Fact (0 < T)] (F : Finset ℤ)
    (φ : ℤ → 𝓢(Euclid3, ℂ)) (m : ℤ) (ξ : Euclid3) :
    torusSpaceFourier T (torusTrigEval T F φ) m ξ =
      if m ∈ F then 𝓕 (φ m : Euclid3 → ℂ) ξ else 0 := by
  rw [torusSpaceFourier_def, torusSpaceMeasure_def]
  have hterm_int (k : ℤ) : Integrable (fun p : AddCircle T × Euclid3 ↦
      (fourier (-m) p.1 : ℂ) * (Real.fourierChar (-inner ℝ p.2 ξ) : ℂ) *
        ((fourier k p.1 : ℂ) * φ k p.2)) ((@AddCircle.haarAddCircle T _).prod volume) := by
    have hφ : Integrable (fun p : AddCircle T × Euclid3 ↦ (φ k p.2 : ℂ))
        ((@AddCircle.haarAddCircle T _).prod volume) :=
      integrable_stationary T (φ k).integrable
    have hc : Continuous (fun p : AddCircle T × Euclid3 ↦
        (fourier (-m) p.1 : ℂ) * (Real.fourierChar (-inner ℝ p.2 ξ) : ℂ) *
          (fourier k p.1 : ℂ)) := by fun_prop
    refine hφ.norm.mono' ?_ (Eventually.of_forall fun p ↦ by simp)
    have heq : (fun p : AddCircle T × Euclid3 ↦
        (fourier (-m) p.1 : ℂ) * (Real.fourierChar (-inner ℝ p.2 ξ) : ℂ) *
          ((fourier k p.1 : ℂ) * φ k p.2)) =
        fun p ↦ ((fourier (-m) p.1 : ℂ) * (Real.fourierChar (-inner ℝ p.2 ξ) : ℂ) *
          (fourier k p.1 : ℂ)) * φ k p.2 := funext fun _ ↦ by ring
    rw [heq]; exact hc.aestronglyMeasurable.mul hφ.aestronglyMeasurable
  have hsum : (fun p : AddCircle T × Euclid3 ↦
      (fourier (-m) p.1 : ℂ) * (Real.fourierChar (-inner ℝ p.2 ξ) : ℂ) *
        torusTrigEval T F φ p) =
      fun p ↦ ∑ k ∈ F, (fourier (-m) p.1 : ℂ) *
        (Real.fourierChar (-inner ℝ p.2 ξ) : ℂ) * ((fourier k p.1 : ℂ) * φ k p.2) := by
    ext p; simp [torusTrigEval, Finset.mul_sum]
  rw [hsum, integral_finsetSum F fun k _ ↦ hterm_int k]
  have hcalc (k : ℤ) :
      ∫ p : AddCircle T × Euclid3, (fourier (-m) p.1 : ℂ) *
          (Real.fourierChar (-inner ℝ p.2 ξ) : ℂ) * ((fourier k p.1 : ℂ) * φ k p.2)
        ∂((@AddCircle.haarAddCircle T _).prod volume) =
      (if m = k then 1 else 0) * 𝓕 (φ k : Euclid3 → ℂ) ξ := by
    rw [integral_prod _ (hterm_int k)]
    have hfac : ∀ t : AddCircle T,
        (∫ x : Euclid3, (fourier (-m) t : ℂ) * (Real.fourierChar (-inner ℝ x ξ) : ℂ) *
            ((fourier k t : ℂ) * φ k x)) =
        ((fourier (-m) t : ℂ) * (fourier k t : ℂ)) * 𝓕 (φ k : Euclid3 → ℂ) ξ := by
      intro t
      rw [Real.fourier_eq, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Circle.smul_def, smul_eq_mul]; ring
    simp_rw [hfac]
    rw [integral_mul_const, integral_fourier_neg_mul_fourier T m k]
  simp_rw [hcalc]
  by_cases hm : m ∈ F
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; simp [Ne.symm hkm]
    · intro h; exact absurd hm h
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne : m ≠ k := fun h ↦ hm (h ▸ hk)
    simp [hne]

/-- Exact action of `torusSpaceMultiplierOp` on `torusTrigEval`: the discrete sum over `ℤ` reduces
to the finite sum over $k \in F$. -/
theorem torusSpaceMultiplierOp_torusTrigEval (T : ℝ) [Fact (0 < T)] (m : ℤ → Euclid3 → ℂ)
    (F : Finset ℤ) (φ : ℤ → 𝓢(Euclid3, ℂ)) (p : AddCircle T × Euclid3) :
    torusSpaceMultiplierOp T m (torusTrigEval T F φ) p =
      ∑ k ∈ F, (fourier k p.1 : ℂ) *
        ∫ ξ : Euclid3, (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) *
          (m k ξ * 𝓕 (φ k : Euclid3 → ℂ) ξ) := by
  rw [torusSpaceMultiplierOp_def]
  rw [tsum_eq_sum (s := F) fun k hk ↦ by simp [torusSpaceFourier_torusTrigEval, hk]]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp [torusSpaceFourier_torusTrigEval, hk]

private lemma contDiff_fourier_coe (T : ℝ) (k : ℤ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ (fourier k (t : AddCircle T) : ℂ)) := by
  have heq : (fun t : ℝ ↦ (fourier k (t : AddCircle T) : ℂ)) =
      fun t : ℝ ↦
        Complex.exp ((2 * Real.pi * Complex.I * (k : ℂ) / (T : ℂ)) * (t : ℂ)) := by
    ext t
    rw [fourier_coe_apply]
    congr 1
    ring
  rw [heq]
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

private lemma isComplexPeriodicSpaceTimeTest_of_compact_trig (T : ℝ) (F : Finset ℤ)
    (φ : ℤ → 𝓢(Euclid3, ℂ))
    (hsupp : ∃ R : ℝ, 0 < R ∧ ∀ k ∈ F, ∀ x : Euclid3, R ≤ ‖x‖ → φ k x = 0) :
    IsComplexPeriodicSpaceTimeTest T
      (fun p : ℝ × Euclid3 ↦
        ∑ k ∈ F, (fourier k (p.1 : AddCircle T) : ℂ) * φ k p.2) := by
  obtain ⟨R, hRpos, hR⟩ := hsupp
  have hcd : ContDiff ℝ ∞
      (fun p : ℝ × Euclid3 ↦ ∑ k ∈ F, (fourier k (p.1 : AddCircle T) : ℂ) * φ k p.2) :=
    ContDiff.sum fun k _ ↦
      ((contDiff_fourier_coe T k).comp contDiff_fst).mul (((φ k).smooth ⊤).comp contDiff_snd)
  have hper : ∀ t : ℝ, ∀ x : Euclid3,
      (∑ k ∈ F, (fourier k ((t + T : ℝ) : AddCircle T) : ℂ) * φ k x) =
      ∑ k ∈ F, (fourier k (t : AddCircle T) : ℂ) * φ k x := by
    intro t x
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [AddCircle.coe_add_period]
  have hzero : ∀ t : ℝ, ∀ x : Euclid3, R ≤ ‖x‖ →
      (∑ k ∈ F, (fourier k (t : AddCircle T) : ℂ) * φ k x) = 0 := fun t x hx ↦
    Finset.sum_eq_zero fun k hk ↦ by simp [hR k hk x hx]
  exact ⟨⟨Complex.reCLM.contDiff.comp hcd, fun t x ↦ congrArg Complex.re (hper t x),
      R, hRpos, fun t x hx ↦ by dsimp only; rw [hzero t x hx]; rfl⟩,
    ⟨Complex.imCLM.contDiff.comp hcd, fun t x ↦ congrArg Complex.im (hper t x),
      R, hRpos, fun t x hx ↦ by dsimp only; rw [hzero t x hx]; rfl⟩⟩

private lemma tendsto_eLpNorm_of_tendsto_schwartz {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {φN : ℕ → 𝓢(Euclid3, ℂ)} {φ : 𝓢(Euclid3, ℂ)}
    (htend : Tendsto φN atTop (𝓝 φ)) :
    Tendsto (fun N ↦ eLpNorm (fun x ↦ (φN N x : ℂ) - φ x) p volume) atTop (𝓝 0) := by
  have hlp : Tendsto (fun N ↦ (φN N).toLp p volume) atTop (𝓝 (φ.toLp p volume)) :=
    (SchwartzMap.continuous_toLp (p := p) (μ := volume)).continuousAt.tendsto.comp htend
  have hdist :
      Tendsto (fun N ↦ ‖(φN N).toLp p volume - φ.toLp p volume‖) atTop (𝓝 0) := by
    simpa [dist_eq_norm] using (tendsto_iff_dist_tendsto_zero.mp hlp)
  have hofReal : Tendsto (fun N ↦ ENNReal.ofReal ‖(φN N).toLp p volume - φ.toLp p volume‖)
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hdist
  refine hofReal.congr fun N ↦ ?_
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub ((φN N).toLp p volume) (φ.toLp p volume),
    (φN N).coeFn_toLp p volume, φ.coeFn_toLp p volume] with x hx h1 h2
  rw [hx, Pi.sub_apply, h1, h2]

private lemma tendsto_eLpNorm_of_tendsto_schwartz_of_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    {φN : ℕ → 𝓢(Euclid3, ℂ)} {φ : 𝓢(Euclid3, ℂ)}
    (htend : Tendsto φN atTop (𝓝 φ)) :
    Tendsto (fun N ↦ eLpNorm (fun x ↦ (φN N x : ℂ) - φ x) p volume) atTop (𝓝 0) :=
  @tendsto_eLpNorm_of_tendsto_schwartz p ⟨hp⟩ φN φ htend

/-- **Fatou-lemma extension of `IsTorusSpaceLpMultiplier` to Schwartz trigonometric polynomials**:
if $m$ is an $L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3)$ multiplier with constant $C_m$
($q \ge 1$) and for each $k \in F$ the slice $m(k, \cdot)$ is continuous and bounded on
$\mathbb{R}^3$, then `torusSpaceMultiplierOp T m` maps `torusTrigEval T F φ` into $L^q$ with the
same bound $C_m$. -/
theorem IsTorusSpaceLpMultiplier.memLp_and_lpNorm_le_torusTrigEval {T q C_m : ℝ} [Fact (0 < T)]
    (hq : 1 ≤ q) {m : ℤ → Euclid3 → ℂ} (hm : IsTorusSpaceLpMultiplier T q C_m m)
    (F : Finset ℤ) (φ : ℤ → 𝓢(Euclid3, ℂ))
    (hm_cont : ∀ k ∈ F, Continuous (m k))
    (hm_bdd : ∀ k ∈ F, ∃ M : ℝ, ∀ ξ : Euclid3, ‖m k ξ‖ ≤ M) :
    MemLp (torusSpaceMultiplierOp T m (torusTrigEval T F φ))
      (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
    lpNorm (torusSpaceMultiplierOp T m (torusTrigEval T F φ))
      (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
      C_m * lpNorm (torusTrigEval T F φ) (ENNReal.ofReal q) (torusSpaceMeasure T) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  have hp_pos : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hp_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  let χ : ContDiffBump (0 : Euclid3) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φN : ℕ → ℤ → 𝓢(Euclid3, ℂ) := fun N k ↦
    SchwartzMap.smulLeftCLM ℂ (fun x : Euclid3 ↦ (χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ)) (φ k)
  let GN : ℕ → AddCircle T × Euclid3 → ℂ := fun N ↦ torusTrigEval T F (φN N)
  let G : AddCircle T × Euclid3 → ℂ := torusTrigEval T F φ
  have hφN_apply (N : ℕ) (k : ℤ) (x : Euclid3) :
      φN N k x = (χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ) * φ k x := by
    have hχt :
        (fun y : Euclid3 ↦ (χ (((2 : ℝ) ^ N)⁻¹ • y) : ℂ)).HasTemperateGrowth := by
      have h1 : (⇑χ).HasTemperateGrowth := χ.hasCompactSupport.hasTemperateGrowth χ.contDiff
      have h2 : (fun y : Euclid3 ↦ χ (((2 : ℝ) ^ N)⁻¹ • y)).HasTemperateGrowth :=
        h1.comp (((2 : ℝ) ^ N)⁻¹ • ContinuousLinearMap.id ℝ Euclid3).hasTemperateGrowth
      exact Complex.ofRealCLM.hasTemperateGrowth.comp h2
    exact SchwartzMap.smulLeftCLM_apply_apply hχt (φ k) x
  have hGN_test (N : ℕ) : IsComplexPeriodicSpaceTimeTest T
      (fun p : ℝ × Euclid3 ↦
        ∑ k ∈ F, (fourier k (p.1 : AddCircle T) : ℂ) * φN N k p.2) := by
    refine isComplexPeriodicSpaceTimeTest_of_compact_trig T F (φN N)
      ⟨2 * (2 : ℝ) ^ N, by positivity, fun k _ x hx ↦ ?_⟩
    rw [hφN_apply]
    have hout : ((2 : ℝ) ^ N)⁻¹ • x ∉ Metric.ball (0 : Euclid3) 2 := by
      rw [Metric.mem_ball, dist_zero_right, not_lt, norm_smul, norm_inv,
        Real.norm_of_nonneg (by positivity)]
      exact (le_inv_mul_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)).mpr (by linarith)
    have hχ0 : χ (((2 : ℝ) ^ N)⁻¹ • x) = 0 :=
      Function.notMem_support.mp fun hmem ↦ hout (χ.support_eq ▸ hmem)
    simp [hχ0]
  have hGN_lift (N : ℕ) : liftComplexPeriodicSpaceTime T (hGN_test N) = GN N := by
    ext ⟨s, x⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
    simp [GN, torusTrigEval]
  have hGN_bound (N : ℕ) :
      MemLp (torusSpaceMultiplierOp T m (GN N)) (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
      eLpNorm (torusSpaceMultiplierOp T m (GN N)) (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
        ENNReal.ofReal C_m * eLpNorm (GN N) (ENNReal.ofReal q) (torusSpaceMeasure T) := by
    obtain ⟨hmemN, hleN⟩ := hm.2 _ (hGN_test N)
    rw [hGN_lift N] at hmemN hleN
    refine ⟨hmemN, ?_⟩
    have hGmemN := memLp_torusTrigEval T F (φN N) (ENNReal.ofReal q)
    rw [← toReal_eLpNorm, ← toReal_eLpNorm] at hleN
    calc eLpNorm (torusSpaceMultiplierOp T m (GN N)) (ENNReal.ofReal q) (torusSpaceMeasure T)
        = ENNReal.ofReal
            (eLpNorm (torusSpaceMultiplierOp T m (GN N)) (ENNReal.ofReal q)
              (torusSpaceMeasure T)).toReal :=
          (ENNReal.ofReal_toReal hmemN.eLpNorm_ne_top).symm
      _ ≤ ENNReal.ofReal (C_m *
            (eLpNorm (GN N) (ENNReal.ofReal q) (torusSpaceMeasure T)).toReal) :=
          ENNReal.ofReal_le_ofReal hleN
      _ = ENNReal.ofReal C_m * eLpNorm (GN N) (ENNReal.ofReal q) (torusSpaceMeasure T) := by
          rw [ENNReal.ofReal_mul hm.1, ENNReal.ofReal_toReal hGmemN.eLpNorm_ne_top]
  -- Step 1: `φN N k → φ k` in `𝓢(Euclid3, ℂ)` for every `k`
  have hφ_tend (k : ℤ) : Tendsto (fun N ↦ φN N k) atTop (𝓝 (φ k)) :=
    SchwartzMap.tendsto_smulLeftCLM_contDiffBump_two_pow χ (φ k)
  -- Step 2: `eLpNorm (GN N) → eLpNorm G`
  have hGN_diff_tend :
      Tendsto (fun N ↦ eLpNorm (GN N - G) (ENNReal.ofReal q) (torusSpaceMeasure T))
        atTop (𝓝 0) := by
    have hsum_tend : Tendsto (fun N ↦
        ∑ k ∈ F, eLpNorm (fun x : Euclid3 ↦ (φN N k x : ℂ) - φ k x)
          (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum F fun k _ ↦
        tendsto_eLpNorm_of_tendsto_schwartz_of_le hp1 (hφ_tend k)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
      (fun _ ↦ bot_le) (fun N ↦ ?_)
    have heq : GN N - G = ∑ k ∈ F, fun p : AddCircle T × Euclid3 ↦
        (fourier k p.1 : ℂ) * (φN N k p.2 - φ k p.2) := by
      ext p; simp [GN, G, torusTrigEval, mul_sub, Finset.sum_sub_distrib]
    rw [heq]
    refine (eLpNorm_sum_le hp1).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hdiff_cont : Continuous (fun x : Euclid3 ↦ (φN N k x : ℂ) - φ k x) :=
      (φN N k).continuous.sub (φ k).continuous
    have hcomp_eq : eLpNorm (fun p : AddCircle T × Euclid3 ↦
          (fourier k p.1 : ℂ) * (φN N k p.2 - φ k p.2))
        (ENNReal.ofReal q) (torusSpaceMeasure T) =
      eLpNorm (fun p : AddCircle T × Euclid3 ↦ (φN N k p.2 : ℂ) - φ k p.2)
        (ENNReal.ofReal q) (torusSpaceMeasure T) :=
      eLpNorm_congr_norm_ae
        (((fourier k).continuous.comp continuous_fst).mul
          (hdiff_cont.comp continuous_snd)).aestronglyMeasurable
        (hdiff_cont.comp continuous_snd).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by simp)
    rw [hcomp_eq]
    exact (eLpNorm_comp_snd_torusSpace T hdiff_cont.aestronglyMeasurable _).le
  have hGN_eLp_tend :
      Tendsto (fun N ↦ eLpNorm (GN N) (ENNReal.ofReal q) (torusSpaceMeasure T))
        atTop (𝓝 (eLpNorm G (ENNReal.ofReal q) (torusSpaceMeasure T))) := by
    have hG_mem := memLp_torusTrigEval T F φ (ENNReal.ofReal q)
    have hlo : Tendsto (fun N ↦ eLpNorm G (ENNReal.ofReal q) (torusSpaceMeasure T) -
        eLpNorm (GN N - G) (ENNReal.ofReal q) (torusSpaceMeasure T))
        atTop (𝓝 (eLpNorm G (ENNReal.ofReal q) (torusSpaceMeasure T))) := by
      have hsub := (ENNReal.tendsto_sub (a := eLpNorm G (ENNReal.ofReal q) (torusSpaceMeasure T))
        (b := 0) (Or.inl hG_mem.eLpNorm_ne_top)).comp (tendsto_const_nhds.prodMk_nhds hGN_diff_tend)
      simpa [Function.comp_def] using hsub
    have hhi : Tendsto (fun N ↦ eLpNorm G (ENNReal.ofReal q) (torusSpaceMeasure T) +
        eLpNorm (GN N - G) (ENNReal.ofReal q) (torusSpaceMeasure T))
        atTop (𝓝 (eLpNorm G (ENNReal.ofReal q) (torusSpaceMeasure T))) := by
      simpa using tendsto_const_nhds.add hGN_diff_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun N ↦ ?_) (fun N ↦ ?_)
    · refine tsub_le_iff_right.mpr ?_
      have h1 : G = GN N + (G - GN N) := by ext p; simp
      have h2 := eLpNorm_add_le (f := GN N) (g := G - GN N) (μ := torusSpaceMeasure T) hp1
      rw [← h1] at h2
      have hneg : G - GN N = -(GN N - G) := by ext p; simp
      rwa [hneg, eLpNorm_neg] at h2
    · have h1 : GN N = G + (GN N - G) := by ext p; simp
      have h2 := eLpNorm_add_le (f := G) (g := GN N - G) (μ := torusSpaceMeasure T) hp1
      rwa [← h1] at h2
  -- Step 3: pointwise convergence `(torusSpaceMultiplierOp T m (GN N)) p → ... G p` everywhere
  have hpt_tend (p : AddCircle T × Euclid3) :
      Tendsto (fun N ↦ torusSpaceMultiplierOp T m (GN N) p) atTop
        (𝓝 (torusSpaceMultiplierOp T m G p)) := by
    dsimp only [GN, G]
    simp_rw [torusSpaceMultiplierOp_torusTrigEval]
    refine tendsto_finsetSum F fun k hk ↦ Tendsto.const_mul _ ?_
    obtain ⟨M, hM⟩ := hm_bdd k hk
    have hF_tend : Tendsto (fun N ↦ 𝓕 (φN N k)) atTop (𝓝 (𝓕 (φ k))) :=
      (FourierTransform.continuous_fourier (E := 𝓢(Euclid3, ℂ))).continuousAt.tendsto.comp
        (hφ_tend k)
    have hL1_tend : Tendsto (fun N ↦ eLpNorm (fun ξ : Euclid3 ↦
        ((𝓕 (φN N k) : 𝓢(Euclid3, ℂ)) ξ : ℂ) -
          (𝓕 (φ k) : 𝓢(Euclid3, ℂ)) ξ) 1 volume)
        atTop (𝓝 0) :=
      tendsto_eLpNorm_of_tendsto_schwartz_of_le le_rfl hF_tend
    have hint_diff_tend : Tendsto (fun N ↦
        ∫ ξ : Euclid3, ‖((𝓕 (φN N k) : 𝓢(Euclid3, ℂ)) ξ : ℂ) -
          (𝓕 (φ k) : 𝓢(Euclid3, ℂ)) ξ‖) atTop (𝓝 0) := by
      have htoReal := ENNReal.tendsto_toReal (a := (0 : ℝ≥0∞)) (by simp) |>.comp hL1_tend
      simp only [ENNReal.toReal_zero] at htoReal
      refine htoReal.congr fun N ↦ ?_
      have hint_sub : Integrable (fun ξ : Euclid3 ↦
          ((𝓕 (φN N k) : 𝓢(Euclid3, ℂ)) ξ : ℂ) -
            (𝓕 (φ k) : 𝓢(Euclid3, ℂ)) ξ) volume :=
        (𝓕 (φN N k)).integrable.sub (𝓕 (φ k)).integrable
      rw [Function.comp_apply, eLpNorm_one_eq_lintegral_eNorm hint_sub.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hint_sub,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hnorm_tend : Tendsto (fun N ↦
        ‖(∫ ξ : Euclid3, (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) *
            (m k ξ * 𝓕 (φN N k : Euclid3 → ℂ) ξ)) -
          (∫ ξ : Euclid3, (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) *
            (m k ξ * 𝓕 (φ k : Euclid3 → ℂ) ξ))‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
        (by simpa using hint_diff_tend.const_mul M)
      have hint_m (f : 𝓢(Euclid3, ℂ)) : Integrable (fun ξ : Euclid3 ↦
          (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) *
            (m k ξ * 𝓕 (f : Euclid3 → ℂ) ξ)) volume := by
        have hf_int : Integrable (fun ξ : Euclid3 ↦ 𝓕 (f : Euclid3 → ℂ) ξ) volume := by
          rw [← SchwartzMap.fourier_coe f]; exact (𝓕 f).integrable
        have hfc :
            Continuous (fun ξ : Euclid3 ↦ (Real.fourierChar (inner ℝ p.2 ξ) : ℂ)) := by
          fun_prop
        have hc : Continuous (fun ξ : Euclid3 ↦
            (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) * m k ξ) := hfc.mul (hm_cont k hk)
        refine (hf_int.norm.const_mul M).mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
        · have heq : (fun ξ : Euclid3 ↦ (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) *
              (m k ξ * 𝓕 (f : Euclid3 → ℂ) ξ)) =
            fun ξ ↦ ((Real.fourierChar (inner ℝ p.2 ξ) : ℂ) * m k ξ) *
              𝓕 (f : Euclid3 → ℂ) ξ := funext fun _ ↦ by ring
          rw [heq]; exact hc.aestronglyMeasurable.mul hf_int.aestronglyMeasurable
        · simp only [norm_mul, Circle.norm_coe, one_mul]
          exact mul_le_mul_of_nonneg_right (hM ξ) (norm_nonneg _)
      rw [← integral_sub (hint_m (φN N k)) (hint_m (φ k))]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (((𝓕 (φN N k)).integrable.sub (𝓕 (φ k)).integrable).norm.const_mul M)
        (Eventually.of_forall fun ξ ↦ ?_)
      have hfac :
          (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) *
            (m k ξ * 𝓕 (φN N k : Euclid3 → ℂ) ξ) -
          (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) *
            (m k ξ * 𝓕 (φ k : Euclid3 → ℂ) ξ) =
          (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) * m k ξ *
            (((𝓕 (φN N k) : 𝓢(Euclid3, ℂ)) ξ : ℂ) -
              (𝓕 (φ k) : 𝓢(Euclid3, ℂ)) ξ) := by
        rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]; ring
      dsimp only
      rw [hfac, norm_mul, norm_mul, Circle.norm_coe, one_mul]
      exact mul_le_mul_of_nonneg_right (hM ξ) (norm_nonneg _)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tend
  -- Step 4: Fatou's lemma gives `MemLp` and the `lpNorm` bound
  have hG_asm : AEStronglyMeasurable (torusSpaceMultiplierOp T m G) (torusSpaceMeasure T) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ (hGN_bound N).1.aestronglyMeasurable)
      (Eventually.of_forall hpt_tend)
  have hliminf_le :
      eLpNorm (torusSpaceMultiplierOp T m G) (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
        ENNReal.ofReal C_m * eLpNorm G (ENNReal.ofReal q) (torusSpaceMeasure T) := by
    have hpt_enorm (p : AddCircle T × Euclid3) :
        Tendsto (fun N ↦ ‖torusSpaceMultiplierOp T m (GN N) p‖ₑ ^ q) atTop
          (𝓝 (‖torusSpaceMultiplierOp T m G p‖ₑ ^ q)) :=
      ((ENNReal.continuous_rpow_const.tendsto _).comp
        (continuous_eNorm.tendsto _ |>.comp (hpt_tend p)))
    have hfatou :
        ∫⁻ p, ‖torusSpaceMultiplierOp T m G p‖ₑ ^ q ∂(torusSpaceMeasure T) ≤
        liminf (fun N ↦
          ∫⁻ p, ‖torusSpaceMultiplierOp T m (GN N) p‖ₑ ^ q ∂(torusSpaceMeasure T))
          atTop := by
      have heq_liminf : (fun p ↦ ‖torusSpaceMultiplierOp T m G p‖ₑ ^ q) =
          fun p ↦ liminf (fun N ↦ ‖torusSpaceMultiplierOp T m (GN N) p‖ₑ ^ q) atTop :=
        funext fun p ↦ (hpt_enorm p).liminf_eq.symm
      rw [heq_liminf]
      exact lintegral_liminf_le' fun N ↦ (hGN_bound N).1.aestronglyMeasurable.eNorm.pow_const q
    have hrhs_tend : Tendsto (fun N ↦
        (ENNReal.ofReal C_m * eLpNorm (GN N) (ENNReal.ofReal q) (torusSpaceMeasure T)) ^ q)
        atTop (𝓝 ((ENNReal.ofReal C_m *
          eLpNorm G (ENNReal.ofReal q) (torusSpaceMeasure T)) ^ q)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp (ENNReal.Tendsto.const_mul hGN_eLp_tend
        (Or.inr ENNReal.ofReal_ne_top))
    have hlint_le :
        ∫⁻ p, ‖torusSpaceMultiplierOp T m G p‖ₑ ^ q ∂(torusSpaceMeasure T) ≤
        (ENNReal.ofReal C_m * eLpNorm G (ENNReal.ofReal q) (torusSpaceMeasure T)) ^ q := by
      refine hfatou.trans ?_
      rw [← hrhs_tend.liminf_eq]
      refine liminf_le_liminf (Eventually.of_forall fun N ↦ ?_)
      have hN := (hGN_bound N).2
      have hpow := ENNReal.rpow_le_rpow hN hq_pos.le
      rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_pos hp_top
          (hGN_bound N).1.aestronglyMeasurable,
        ENNReal.toReal_ofReal hq_pos.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne',
        ENNReal.rpow_one] at hpow
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_pos hp_top hG_asm,
      ENNReal.toReal_ofReal hq_pos.le]
    calc (∫⁻ p, ‖torusSpaceMultiplierOp T m G p‖ₑ ^ q ∂(torusSpaceMeasure T)) ^ (1 / q)
        ≤ ((ENNReal.ofReal C_m * eLpNorm G (ENNReal.ofReal q) (torusSpaceMeasure T)) ^ q) ^
            (1 / q) := ENNReal.rpow_le_rpow hlint_le (by positivity)
      _ = ENNReal.ofReal C_m * eLpNorm G (ENNReal.ofReal q) (torusSpaceMeasure T) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
  have hG_mem := memLp_torusTrigEval T F φ (ENNReal.ofReal q)
  have hlt_top : eLpNorm (torusSpaceMultiplierOp T m G) (ENNReal.ofReal q) (torusSpaceMeasure T) <
      ⊤ :=
    hliminf_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG_mem.eLpNorm_lt_top)
  refine ⟨hlt_top, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  have hrhs_ne : ENNReal.ofReal C_m * eLpNorm G (ENNReal.ofReal q) (torusSpaceMeasure T) ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG_mem.eLpNorm_lt_top).ne
  calc (eLpNorm (torusSpaceMultiplierOp T m G) (ENNReal.ofReal q) (torusSpaceMeasure T)).toReal
      ≤ (ENNReal.ofReal C_m * eLpNorm G (ENNReal.ofReal q) (torusSpaceMeasure T)).toReal :=
        ENNReal.toReal_mono hrhs_ne hliminf_le
    _ = C_m * (eLpNorm G (ENNReal.ofReal q) (torusSpaceMeasure T)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm.1]

end SchwartzTrigPolynomials

/-! ### Frequency-Annular $L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3)$ Density -/

section AnnularDensity

private noncomputable def trigProdStarSubalgebra (T : ℝ) (R : ℝ) :
    StarSubalgebra ℂ C(AddCircle T × Metric.closedBall (0 : Euclid3) R, ℂ) where
  carrier := { f | ∃ (F : Finset ℤ) (c : ℤ → C(Metric.closedBall (0 : Euclid3) R, ℂ)),
    ∀ p, f p = ∑ k ∈ F, (fourier k p.1 : ℂ) * c k p.2 }
  mul_mem' := by
    rintro f₁ f₂ ⟨F₁, c₁, hf₁⟩ ⟨F₂, c₂, hf₂⟩
    let F : Finset ℤ := (F₁ ×ˢ F₂).image fun q ↦ q.1 + q.2
    let c : ℤ → C(Metric.closedBall (0 : Euclid3) R, ℂ) := fun m ↦
      ∑ q ∈ (F₁ ×ˢ F₂).filter (fun q ↦ q.1 + q.2 = m), c₁ q.1 * c₂ q.2
    refine ⟨F, c, fun p ↦ ?_⟩
    rw [ContinuousMap.mul_apply, hf₁ p, hf₂ p, Finset.sum_mul_sum, ← Finset.sum_product']
    have hsplit : (∑ q ∈ F₁ ×ˢ F₂, (fourier q.1 p.1 : ℂ) * c₁ q.1 p.2 *
        ((fourier q.2 p.1 : ℂ) * c₂ q.2 p.2)) =
        ∑ m ∈ F, ∑ q ∈ (F₁ ×ˢ F₂).filter (fun q ↦ q.1 + q.2 = m),
          (fourier q.1 p.1 : ℂ) * c₁ q.1 p.2 * ((fourier q.2 p.1 : ℂ) * c₂ q.2 p.2) :=
      (Finset.sum_fiberwise_of_maps_to (fun q hq ↦ Finset.mem_image_of_mem _ hq) _).symm
    rw [hsplit]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [c, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hm : q.1 + q.2 = m := (Finset.mem_filter.mp hq).2
    rw [← hm, fourier_add]; ring
  one_mem' := ⟨{0}, fun _ ↦ 1, fun p ↦ by simp⟩
  add_mem' := by
    rintro f₁ f₂ ⟨F₁, c₁, hf₁⟩ ⟨F₂, c₂, hf₂⟩
    refine ⟨F₁ ∪ F₂,
      fun k ↦ (if k ∈ F₁ then c₁ k else 0) + (if k ∈ F₂ then c₂ k else 0),
      fun p ↦ ?_⟩
    rw [ContinuousMap.add_apply, hf₁ p, hf₂ p]
    simp_rw [ContinuousMap.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_subset Finset.subset_union_left (fun k _ hk ↦ by simp [hk])]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    · rw [← Finset.sum_subset Finset.subset_union_right (fun k _ hk ↦ by simp [hk])]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
  zero_mem' := ⟨∅, fun _ ↦ 0, fun _ ↦ by simp⟩
  algebraMap_mem' := fun r ↦ ⟨{0}, fun _ ↦ ContinuousMap.const _ r, fun _ ↦ by simp⟩
  star_mem' := by
    rintro f ⟨F, c, hf⟩
    refine ⟨F.image Neg.neg, fun k ↦ star (c (-k)), fun p ↦ ?_⟩
    rw [ContinuousMap.star_apply, hf p, star_sum,
      Finset.sum_image (fun a _ b _ h ↦ neg_inj.mp h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp

private lemma trigProdStarSubalgebra_separatesPoints (T : ℝ) [Fact (0 < T)] (R : ℝ) :
    (trigProdStarSubalgebra T R).SeparatesPoints := by
  rintro ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ hne
  by_cases ht : t₁ = t₂
  · subst ht
    have hx : x₁ ≠ x₂ := fun h ↦ hne (Prod.ext rfl h)
    let g : C(AddCircle T × Metric.closedBall (0 : Euclid3) R, ℂ) :=
      ⟨fun p ↦ ((dist p.2 x₁ : ℝ) : ℂ), Complex.continuous_ofReal.comp
        ((continuous_id.dist continuous_const).comp continuous_snd)⟩
    refine ⟨g, ⟨g, ⟨{0}, fun _ ↦ ⟨fun x ↦ ((dist x x₁ : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (continuous_id.dist continuous_const)⟩,
      fun p ↦ by simp [g]⟩, rfl⟩, ?_⟩
    simp only [g, ContinuousMap.coe_mk, dist_self, Complex.ofReal_zero]
    exact Ne.symm (Complex.ofReal_ne_zero.mpr (dist_ne_zero.mpr hx.symm))
  · let g : C(AddCircle T × Metric.closedBall (0 : Euclid3) R, ℂ) :=
      ⟨fun p ↦ (fourier 1 p.1 : ℂ), (fourier 1).continuous.comp continuous_fst⟩
    refine ⟨g, ⟨g, ⟨{1}, fun _ ↦ 1, fun p ↦ by simp [g]⟩, rfl⟩, ?_⟩
    simp only [g, ContinuousMap.coe_mk, fourier_one]
    intro heq
    rw [Circle.coe_inj] at heq
    exact ht (AddCircle.injective_toCircle (Fact.out (p := 0 < T)).ne' heq)

private lemma exists_annular_schwartz_approx {q : ℝ} (hq : 1 < q) (φ : 𝓢(Euclid3, ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : 𝓢(Euclid3, ℂ),
      HasCompactSupport (ψ : Euclid3 → ℂ) ∧
      (∃ r : ℝ, 0 < r ∧ ∀ ξ : Euclid3, ‖ξ‖ < r → ψ ξ = 0) ∧
      eLpNorm (fun x : Euclid3 ↦ (𝓕⁻ (ψ : Euclid3 → ℂ) x) - φ x)
          (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal ε := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
  let χ : ContDiffBump (0 : Euclid3) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  -- Step 1: Compactly supported frequency cutoff `eta_N -> F phi` in `S`, so `F^- eta_N -> phi`
  let ηN : ℕ → 𝓢(Euclid3, ℂ) := fun N ↦
    SchwartzMap.smulLeftCLM ℂ
      (fun ξ : Euclid3 ↦ (χ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ)) (𝓕 φ)
  have hη_tend : Tendsto ηN atTop (𝓝 (𝓕 φ)) :=
    SchwartzMap.tendsto_smulLeftCLM_contDiffBump_two_pow χ (𝓕 φ)
  have hinv_tend : Tendsto (fun N ↦ 𝓕⁻ (ηN N)) atTop (𝓝 φ) := by
    have h := (FourierTransform.continuous_fourierInv
      (E := 𝓢(Euclid3, ℂ))).continuousAt.tendsto.comp hη_tend
    simpa [Function.comp_def, FourierTransform.fourierInv_fourier_eq] using h
  have hstep1 := tendsto_eLpNorm_of_tendsto_schwartz_of_le hp1 hinv_tend
  have hε2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) :=
    ENNReal.ofReal_pos.mpr (half_pos hε)
  obtain ⟨N, hN⟩ := (hstep1.eventually (gt_mem_nhds hε2_pos)).exists
  let η : 𝓢(Euclid3, ℂ) := ηN N
  have hη_supp : HasCompactSupport (η : Euclid3 → ℂ) := by
    have hχc :
        (fun ξ : Euclid3 ↦ (χ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ)).HasTemperateGrowth :=
      Complex.ofRealCLM.hasTemperateGrowth.comp
        ((χ.hasCompactSupport.hasTemperateGrowth χ.contDiff).comp
          (((2 : ℝ) ^ N)⁻¹ • ContinuousLinearMap.id ℝ Euclid3).hasTemperateGrowth)
    have heq : (η : Euclid3 → ℂ) =
        fun ξ ↦ (χ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ) * (𝓕 φ) ξ :=
      funext fun ξ ↦ SchwartzMap.smulLeftCLM_apply_apply hχc (𝓕 φ) ξ
    rw [heq]
    have hcomp :
        HasCompactSupport (fun ξ : Euclid3 ↦ (χ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ)) :=
      (χ.hasCompactSupport.comp_smul
        (inv_ne_zero (by positivity : ((2 : ℝ) ^ N) ≠ 0))).comp_left
        Complex.ofReal_zero
    exact hcomp.mul_right
  -- Step 2: Cut out a small neighborhood of `0` via `σ_δ(ξ) = χ(δ⁻¹ • ξ)`
  let σ1 : 𝓢(Euclid3, ℂ) :=
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp χ.contDiff)
  have hσ1_mem : MemLp (𝓕⁻ (σ1 : Euclid3 → ℂ)) (ENNReal.ofReal q) volume := by
    rw [← SchwartzMap.fourierInv_coe σ1]; exact (𝓕⁻ σ1).memLp _ volume
  have hη1_mem : MemLp (𝓕⁻ (η : Euclid3 → ℂ)) 1 volume := by
    rw [← SchwartzMap.fourierInv_coe η]; exact (𝓕⁻ η).memLp 1 volume
  have hexp_pos : 0 < (3 : ℝ) - 3 / q := by
    have : 3 / q < 3 := by rw [div_lt_iff₀ hq0]; linarith
    linarith
  have htend_zero : Tendsto (fun δ : ℝ ↦
      ENNReal.ofReal (δ ^ ((3 : ℝ) - 3 / q)) *
        (eLpNorm (𝓕⁻ (η : Euclid3 → ℂ)) 1 volume *
          eLpNorm (𝓕⁻ (σ1 : Euclid3 → ℂ)) (ENNReal.ofReal q) volume))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpow :
        Tendsto (fun δ : ℝ ↦ δ ^ ((3 : ℝ) - 3 / q)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [Real.zero_rpow hexp_pos.ne'] using
        (Real.continuousAt_rpow_const (0 : ℝ) _ (Or.inr hexp_pos.le)).tendsto.mono_left
          nhdsWithin_le_nhds
    have hmul_ne : eLpNorm (𝓕⁻ (η : Euclid3 → ℂ)) 1 volume *
        eLpNorm (𝓕⁻ (σ1 : Euclid3 → ℂ)) (ENNReal.ofReal q) volume ≠ ⊤ :=
      (ENNReal.mul_lt_top hη1_mem.eLpNorm_lt_top hσ1_mem.eLpNorm_lt_top).ne
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hpow) (Or.inr hmul_ne)
  obtain ⟨δ, hδ_lt, hδ_pos⟩ :=
    (htend_zero.eventually (gt_mem_nhds hε2_pos) |>.and self_mem_nhdsWithin).exists
  have hδ_mem : (0 : ℝ) < δ := hδ_pos
  let σδ : 𝓢(Euclid3, ℂ) :=
    ((χ.hasCompactSupport.comp_smul (inv_ne_zero hδ_mem.ne')).comp_left
      Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp (contDiff_const_smul δ⁻¹)))
  let ψ : 𝓢(Euclid3, ℂ) := η - SchwartzMap.smulLeftCLM ℂ (σδ : Euclid3 → ℂ) η
  have hψ_apply (ξ : Euclid3) : ψ ξ = (1 - (χ (δ⁻¹ • ξ) : ℂ)) * η ξ := by
    change η ξ - SchwartzMap.smulLeftCLM ℂ (σδ : Euclid3 → ℂ) η ξ = _
    rw [SchwartzMap.smulLeftCLM_apply_apply σδ.hasTemperateGrowth η ξ]
    change η ξ - (χ (δ⁻¹ • ξ) : ℂ) * η ξ = _
    ring
  have hψ_supp : HasCompactSupport (ψ : Euclid3 → ℂ) := by
    refine HasCompactSupport.of_support_subset_isCompact hη_supp.isCompact fun ξ hξ ↦ ?_
    rw [Function.mem_support, hψ_apply] at hξ
    exact subset_tsupport _ (right_ne_zero_of_mul hξ)
  have hψ_zero : ∃ r : ℝ, 0 < r ∧ ∀ ξ : Euclid3, ‖ξ‖ < r → ψ ξ = 0 := by
    refine ⟨δ, hδ_mem, fun ξ hξ ↦ ?_⟩
    rw [hψ_apply]
    have hball : δ⁻¹ • ξ ∈ Metric.closedBall (0 : Euclid3) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv,
        Real.norm_of_nonneg hδ_mem.le]
      exact (inv_mul_le_iff₀ hδ_mem).mpr (by linarith)
    have h1 : χ (δ⁻¹ • ξ) = 1 := χ.one_of_mem_closedBall hball
    simp [h1]
  -- Bound `eLpNorm (F^- psi - F^- eta) q <= eLpNorm (F^- eta) 1 * eLpNorm (F^- sigma_delta) q`
  have hconv_bound :
      eLpNorm (fun x : Euclid3 ↦ 𝓕⁻ (ψ : Euclid3 → ℂ) x -
          𝓕⁻ (η : Euclid3 → ℂ) x)
        (ENNReal.ofReal q) volume ≤ ENNReal.ofReal (ε / 2) := by
    have hcomm : SchwartzMap.smulLeftCLM ℂ (σδ : Euclid3 → ℂ) η =
        SchwartzMap.smulLeftCLM ℂ (η : Euclid3 → ℂ) σδ := by
      ext ξ
      rw [SchwartzMap.smulLeftCLM_apply_apply σδ.hasTemperateGrowth η ξ,
        SchwartzMap.smulLeftCLM_apply_apply η.hasTemperateGrowth σδ ξ,
        smul_eq_mul, smul_eq_mul, mul_comm]
    have hfm : 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (σδ : Euclid3 → ℂ) η) =
        SchwartzMap.fourierMultiplierCLM ℂ η (𝓕⁻ σδ) := by
      rw [hcomm, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
    have hdiff_eq :
        (fun x : Euclid3 ↦ 𝓕⁻ (ψ : Euclid3 → ℂ) x - 𝓕⁻ (η : Euclid3 → ℂ) x) =
        -(SchwartzMap.fourierMultiplierCLM ℂ η (𝓕⁻ σδ) : Euclid3 → ℂ) := by
      have hsub : 𝓕⁻ ψ - 𝓕⁻ η =
          -(SchwartzMap.fourierMultiplierCLM ℂ η (𝓕⁻ σδ)) := by
        rw [← hfm, ← FourierTransform.fourierInv_neg]
        have hlin : 𝓕⁻ (ψ - η) = 𝓕⁻ ψ - 𝓕⁻ η := by
          rw [sub_eq_add_neg, FourierTransform.fourierInv_add, FourierTransform.fourierInv_neg,
            ← sub_eq_add_neg]
        rw [← hlin]
        congr 1
        simp [ψ]
      ext x
      rw [← SchwartzMap.fourierInv_coe ψ, ← SchwartzMap.fourierInv_coe η]
      exact congrArg (fun f : 𝓢(Euclid3, ℂ) ↦ f x) hsub
    rw [hdiff_eq, eLpNorm_neg]
    have hscale_σ :
        eLpNorm (𝓕⁻ (σδ : Euclid3 → ℂ)) (ENNReal.ofReal q) volume =
        ENNReal.ofReal (δ ^ ((3 : ℝ) - 3 / q)) *
          eLpNorm (𝓕⁻ (σ1 : Euclid3 → ℂ)) (ENNReal.ofReal q) volume := by
      have hrew : (σδ : Euclid3 → ℂ) =
          fun ξ ↦ (σ1 : Euclid3 → ℂ) (δ⁻¹ • ξ) := rfl
      rw [hrew, TauCeti.eLpNorm_fourierInv_comp_inv_smul (σ1 : Euclid3 → ℂ) hδ_mem
        (ENNReal.ofReal q), finrank_euclideanSpace_fin, Nat.cast_ofNat,
        ENNReal.toReal_ofReal hq0.le]
    calc eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ η (𝓕⁻ σδ) : Euclid3 → ℂ)
            (ENNReal.ofReal q) volume
        ≤ eLpNorm (𝓕⁻ (η : Euclid3 → ℂ)) 1 volume *
            eLpNorm (𝓕⁻ σδ : 𝓢(Euclid3, ℂ)) (ENNReal.ofReal q) volume :=
          SchwartzMap.eLpNorm_fourierMultiplierCLM_le η (𝓕⁻ σδ) hp1
      _ = eLpNorm (𝓕⁻ (η : Euclid3 → ℂ)) 1 volume *
            (ENNReal.ofReal (δ ^ ((3 : ℝ) - 3 / q)) *
              eLpNorm (𝓕⁻ (σ1 : Euclid3 → ℂ)) (ENNReal.ofReal q) volume) := by
          rw [SchwartzMap.fourierInv_coe σδ, hscale_σ]
      _ = ENNReal.ofReal (δ ^ ((3 : ℝ) - 3 / q)) *
            (eLpNorm (𝓕⁻ (η : Euclid3 → ℂ)) 1 volume *
              eLpNorm (𝓕⁻ (σ1 : Euclid3 → ℂ)) (ENNReal.ofReal q) volume) := by ring
      _ ≤ ENNReal.ofReal (ε / 2) := hδ_lt.le
  -- Combine Step 1 and Step 2 by triangle inequality
  refine ⟨ψ, hψ_supp, hψ_zero, ?_⟩
  have hsplit : (fun x : Euclid3 ↦ 𝓕⁻ (ψ : Euclid3 → ℂ) x - φ x) =
      (fun x ↦ 𝓕⁻ (ψ : Euclid3 → ℂ) x - 𝓕⁻ (η : Euclid3 → ℂ) x) +
      (fun x ↦ 𝓕⁻ (η : Euclid3 → ℂ) x - φ x) := by ext x; simp
  have hN' :
      eLpNorm (fun x : Euclid3 ↦ 𝓕⁻ (η : Euclid3 → ℂ) x - φ x)
          (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (ε / 2) := by
    have heq : (fun x : Euclid3 ↦ 𝓕⁻ (η : Euclid3 → ℂ) x - φ x) =
        fun x ↦ ((𝓕⁻ (ηN N) : 𝓢(Euclid3, ℂ)) x : ℂ) - φ x :=
      funext fun x ↦ by rw [← SchwartzMap.fourierInv_coe]
    rw [heq]; exact hN.le
  rw [hsplit]
  calc eLpNorm ((fun x ↦ 𝓕⁻ (ψ : Euclid3 → ℂ) x - 𝓕⁻ (η : Euclid3 → ℂ) x) +
          (fun x ↦ 𝓕⁻ (η : Euclid3 → ℂ) x - φ x)) (ENNReal.ofReal q) volume
      ≤ eLpNorm (fun x ↦ 𝓕⁻ (ψ : Euclid3 → ℂ) x - 𝓕⁻ (η : Euclid3 → ℂ) x)
            (ENNReal.ofReal q) volume +
        eLpNorm (fun x ↦ 𝓕⁻ (η : Euclid3 → ℂ) x - φ x) (ENNReal.ofReal q) volume :=
        eLpNorm_add_le hp1
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hconv_bound hN'
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]; ring_nf

private lemma exists_trig_compact_approx (T : ℝ) [Fact (0 < T)] {q : ℝ} (hq : 1 < q)
    {h₁ : AddCircle T × Euclid3 → ℂ} (hh₁_cont : Continuous h₁)
    (hh₁_supp : HasCompactSupport h₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset ℤ) (d : ℤ → Euclid3 → ℂ),
      (∀ k, Continuous (d k)) ∧ (∀ k, HasCompactSupport (d k)) ∧
      eLpNorm ((fun p : AddCircle T × Euclid3 ↦
          ∑ k ∈ F, (fourier k p.1 : ℂ) * d k p.2) - h₁)
        (ENNReal.ofReal q) (torusSpaceMeasure T) ≤ ENNReal.ofReal ε := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨R₀, hR₀⟩ :=
    hh₁_supp.isCompact.isBounded.subset_closedBall ((0 : AddCircle T), (0 : Euclid3))
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hh₁_zero : ∀ t : AddCircle T, ∀ x : Euclid3, R < ‖x‖ → h₁ (t, x) = 0 := by
    intro t x hx
    refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
    have hball := hR₀ hm
    simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_zero_right] at hball
    linarith [le_max_left R₀ 1, hball.2]
  let K : Set Euclid3 := Metric.closedBall (0 : Euclid3) (R + 1)
  have hK_meas : MeasurableSet K := measurableSet_closedBall
  have hK_fin : volume K < ⊤ := measure_closedBall_lt_top
  let volFactor : ℝ := ((volume K).toReal) ^ (1 / q) + 1
  have hvol_pos : 0 < volFactor := by positivity
  let δ : ℝ := ε / volFactor
  have hδ_pos : 0 < δ := div_pos hε hvol_pos
  let h₁K : C(AddCircle T × K, ℂ) :=
    ⟨fun p ↦ h₁ (p.1, p.2.1),
      hh₁_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have hSW := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (trigProdStarSubalgebra T (R + 1)) (trigProdStarSubalgebra_separatesPoints T (R + 1))
  have hmem_cl : h₁K ∈ closure (trigProdStarSubalgebra T (R + 1) : Set _) := by
    rw [← StarSubalgebra.topologicalClosure_coe, hSW]; trivial
  rw [Metric.mem_closure_iff] at hmem_cl
  obtain ⟨gK, hgK_mem, hgK_dist⟩ := hmem_cl δ hδ_pos
  obtain ⟨F, c, hc_eq⟩ := hgK_mem
  let χR : ContDiffBump (0 : Euclid3) := ⟨R, R + 1 / 2, hR_pos, by linarith⟩
  let d : ℤ → Euclid3 → ℂ := fun k x ↦
    @dite _ (x ∈ K) (Classical.propDecidable _)
      (fun hx ↦ (χR x : ℂ) * c k ⟨x, hx⟩) (fun _ ↦ 0)
  have hd_of_mem (k : ℤ) {x : Euclid3} (hx : x ∈ K) : d k x = (χR x : ℂ) * c k ⟨x, hx⟩ :=
    dite_eq_left hx
  have hd_of_notMem (k : ℤ) {x : Euclid3} (hx : x ∉ K) : d k x = 0 := dite_eq_right hx
  have hχR_zero : ∀ x : Euclid3, R + 1 / 2 ≤ ‖x‖ → χR x = 0 := fun x hx ↦
    Function.notMem_support.mp fun hmem ↦ by
      rw [χR.support_eq, Metric.mem_ball, dist_zero_right] at hmem
      simp only [χR] at hmem
      linarith
  have hd_cont (k : ℤ) : Continuous (d k) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Metric.ball (0 : Euclid3) (R + 1)
    · have hopen : Metric.ball (0 : Euclid3) (R + 1) ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
      let proj : Euclid3 → K := fun y ↦
        @dite _ (y ∈ K) (Classical.propDecidable _) (fun hy ↦ ⟨y, hy⟩)
          (fun _ ↦ ⟨0, Metric.mem_closedBall_self (by linarith : (0 : ℝ) ≤ R + 1)⟩)
      have hproj_of_mem {y : Euclid3} (hy : y ∈ K) : proj y = ⟨y, hy⟩ := dite_eq_left hy
      have hproj_at : ContinuousAt proj x := by
        rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
        have hev : (fun y : Euclid3 ↦ (proj y : Euclid3)) =ᶠ[𝓝 x] id := by
          filter_upwards [hopen] with y hy
          rw [hproj_of_mem (Metric.ball_subset_closedBall hy)]; rfl
        exact continuousAt_id.congr hev.symm
      have hev : d k =ᶠ[𝓝 x] fun y ↦ (χR y : ℂ) * c k (proj y) := by
        filter_upwards [hopen] with y hy
        have hyK : y ∈ K := Metric.ball_subset_closedBall hy
        rw [hd_of_mem k hyK, hproj_of_mem hyK]
      have hprod : ContinuousAt (fun y : Euclid3 ↦ (χR y : ℂ) * c k (proj y)) x :=
        ((Complex.continuous_ofReal.comp χR.continuous).continuousAt).mul
          ((c k).continuous.continuousAt.comp hproj_at)
      exact hprod.congr hev.symm
    · have hx_gt : R + 1 / 2 < ‖x‖ := by
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hx; linarith
      have hopen : (Metric.closedBall (0 : Euclid3) (R + 1 / 2))ᶜ ∈ 𝓝 x :=
        isClosed_closedBall.isOpen_compl.mem_nhds fun hm ↦ by
          rw [Metric.mem_closedBall, dist_zero_right] at hm; linarith
      have hev : d k =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hopen] with y hy
        have hy_gt : R + 1 / 2 < ‖y‖ := by
          rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy; exact hy
        by_cases hyK : y ∈ K
        · simp [hd_of_mem k hyK, hχR_zero y hy_gt.le]
        · exact hd_of_notMem k hyK
      exact continuousAt_const.congr hev.symm
  have hd_supp (k : ℤ) : HasCompactSupport (d k) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euclid3) (R + 1))
      fun x hx ↦ by
        by_contra hnot; exact hx (hd_of_notMem k hnot)
  let h₂ : AddCircle T × Euclid3 → ℂ :=
    fun p ↦ ∑ k ∈ F, (fourier k p.1 : ℂ) * d k p.2
  have hh₂_cont : Continuous h₂ :=
    continuous_finsetSum F fun k _ ↦
      ((fourier k).continuous.comp continuous_fst).mul ((hd_cont k).comp continuous_snd)
  refine ⟨F, d, hd_cont, hd_supp, ?_⟩
  have hpt (p : AddCircle T × Euclid3) :
      ‖(h₂ - h₁) p‖ ≤
        ((Set.univ : Set (AddCircle T)) ×ˢ K).indicator (fun _ ↦ δ) p := by
    rcases p with ⟨t, x⟩
    by_cases hxK : x ∈ K
    · have hmem_prod : (t, x) ∈ (Set.univ : Set (AddCircle T)) ×ˢ K :=
        ⟨Set.mem_univ t, hxK⟩
      rw [Set.indicator_of_mem hmem_prod]
      have hh₁_mul : h₁ (t, x) = (χR x : ℂ) * h₁ (t, x) := by
        by_cases hxR : ‖x‖ ≤ R
        · have h1 : χR x = 1 := χR.one_of_mem_closedBall
            (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hxR))
          simp [h1]
        · rw [not_le] at hxR; simp [hh₁_zero t x hxR]
      have hh₂_eq : h₂ (t, x) = (χR x : ℂ) * gK (t, ⟨x, hxK⟩) := by
        simp only [h₂, hd_of_mem _ hxK, hc_eq (t, ⟨x, hxK⟩), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hsub : (h₂ - h₁) (t, x) =
          (χR x : ℂ) * (gK (t, ⟨x, hxK⟩) - h₁K (t, ⟨x, hxK⟩)) := by
        simp only [Pi.sub_apply, hh₂_eq, h₁K, ContinuousMap.coe_mk]
        conv_lhs => rw [hh₁_mul]
        ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg χR.nonneg]
      have hdist_pt : ‖gK (t, ⟨x, hxK⟩) - h₁K (t, ⟨x, hxK⟩)‖ ≤ δ := by
        rw [← dist_eq_norm, dist_comm]
        exact (ContinuousMap.dist_apply_le_dist (t, ⟨x, hxK⟩)).trans hgK_dist.le
      calc χR x * ‖gK (t, ⟨x, hxK⟩) - h₁K (t, ⟨x, hxK⟩)‖
          ≤ 1 * δ := mul_le_mul χR.le_one hdist_pt (norm_nonneg _) zero_le_one
        _ = δ := one_mul δ
    · have hnot : (t, x) ∉ (Set.univ : Set (AddCircle T)) ×ˢ K := fun hm ↦ hxK hm.2
      rw [Set.indicator_of_notMem hnot]
      have hxR : R < ‖x‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxK; linarith
      have h0 : (h₂ - h₁) (t, x) = 0 := by
        simp [h₂, hd_of_notMem _ hxK, hh₁_zero t x hxR]
      simp [h0]
  have hmono := eLpNorm_mono_real (hh₂_cont.sub hh₁_cont).aestronglyMeasurable hpt
    (p := ENNReal.ofReal q) (μ := torusSpaceMeasure T)
  refine hmono.trans ?_
  rw [eLpNorm_indicator_const (MeasurableSet.univ.prod hK_meas).nullMeasurableSet
    (ENNReal.ofReal_pos.mpr hq0).ne' hp_top, torusSpaceMeasure_prod, measure_univ, one_mul,
    ENNReal.toReal_ofReal hq0.le, Real.eNorm_eq_ofReal hδ_pos.le,
    ← ENNReal.ofReal_toReal hK_fin.ne,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
    ← ENNReal.ofReal_mul hδ_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc δ * (volume K).toReal ^ (1 / q)
      ≤ δ * volFactor := mul_le_mul_of_nonneg_left (by simp [volFactor]) hδ_pos.le
    _ = ε := div_mul_cancel₀ ε hvol_pos.ne'

private lemma exists_annular_of_compact_cont {q : ℝ} (hq : 1 < q)
    {d : Euclid3 → ℂ} (hd_cont : Continuous d) (hd_supp : HasCompactSupport d)
    {η : ℝ} (hη : 0 < η) :
    ∃ ψk : 𝓢(Euclid3, ℂ),
      HasCompactSupport (ψk : Euclid3 → ℂ) ∧
      (∃ r : ℝ, 0 < r ∧ ∀ ξ : Euclid3, ‖ξ‖ < r → ψk ξ = 0) ∧
      eLpNorm (fun x : Euclid3 ↦ 𝓕⁻ (ψk : Euclid3 → ℂ) x - d x)
        (ENNReal.ofReal q) volume ≤ ENNReal.ofReal (2 * η) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
  obtain ⟨g, hg_supp, hg_cd, hg_dist⟩ :=
    HasCompactSupport.exist_eLpNorm_sub_le_of_continuous (p := ENNReal.ofReal q) volume hη
      hd_supp hd_cont
  let φk : 𝓢(Euclid3, ℂ) := hg_supp.toSchwartzMap hg_cd
  obtain ⟨ψk, hψk_supp, hψk_zero, hψk_dist⟩ :=
    exists_annular_schwartz_approx hq φk hη
  refine ⟨ψk, hψk_supp, hψk_zero, ?_⟩
  have hsplit : (fun x : Euclid3 ↦ 𝓕⁻ (ψk : Euclid3 → ℂ) x - d x) =
      (fun x ↦ 𝓕⁻ (ψk : Euclid3 → ℂ) x - φk x) +
      (fun x ↦ φk x - d x) := by ext x; simp only [Pi.add_apply]; ring
  have hg_dist' : eLpNorm (fun x : Euclid3 ↦ φk x - d x) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal η := by
    have hneg : (fun x : Euclid3 ↦ φk x - d x) = -(d - g) := by
      ext x
      simp only [Pi.neg_apply, Pi.sub_apply, φk, HasCompactSupport.toSchwartzMap_toFun]
      ring
    rw [hneg, eLpNorm_neg]
    exact hg_dist
  rw [hsplit]
  calc eLpNorm ((fun x ↦ 𝓕⁻ (ψk : Euclid3 → ℂ) x - φk x) + (fun x ↦ φk x - d x))
          (ENNReal.ofReal q) volume
      ≤ eLpNorm (fun x ↦ 𝓕⁻ (ψk : Euclid3 → ℂ) x - φk x) (ENNReal.ofReal q) volume +
        eLpNorm (fun x ↦ φk x - d x) (ENNReal.ofReal q) volume :=
        eLpNorm_add_le hp1
    _ ≤ ENNReal.ofReal η + ENNReal.ofReal η := add_le_add hψk_dist hg_dist'
    _ = ENNReal.ofReal (2 * η) := by
        rw [← ENNReal.ofReal_add hη.le hη.le, two_mul]

private lemma eLpNorm_torusTrigEval_sub_trig_le (T : ℝ) [Fact (0 < T)] {q : ℝ} (hq : 1 < q)
    (F : Finset ℤ) (ψ : ℤ → 𝓢(Euclid3, ℂ)) (d : ℤ → Euclid3 → ℂ)
    (hd_cont : ∀ k, Continuous (d k)) {η : ℝ}
    (hψ_dist : ∀ k, eLpNorm (fun x : Euclid3 ↦ 𝓕⁻ (ψ k : Euclid3 → ℂ) x - d k x)
      (ENNReal.ofReal q) volume ≤ ENNReal.ofReal (2 * η)) :
    eLpNorm (torusTrigEval T F (fun k ↦ 𝓕⁻ (ψ k)) -
        fun p : AddCircle T × Euclid3 ↦ ∑ k ∈ F, (fourier k p.1 : ℂ) * d k p.2)
      (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
      ENNReal.ofReal ((F.card : ℝ) * (2 * η)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
  have hdiff : torusTrigEval T F (fun k ↦ 𝓕⁻ (ψ k)) -
      (fun p : AddCircle T × Euclid3 ↦ ∑ k ∈ F, (fourier k p.1 : ℂ) * d k p.2) =
      ∑ k ∈ F, fun p : AddCircle T × Euclid3 ↦
        (fourier k p.1 : ℂ) * (𝓕⁻ (ψ k : Euclid3 → ℂ) p.2 - d k p.2) := by
    ext p
    simp only [Pi.sub_apply, Finset.sum_apply, torusTrigEval_def, ← Finset.sum_sub_distrib,
      ← mul_sub]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [SchwartzMap.fourierInv_coe]
  rw [hdiff]
  refine (eLpNorm_sum_le hp1).trans ?_
  have hterm_le (k : ℤ) :
      eLpNorm (fun p : AddCircle T × Euclid3 ↦
          (fourier k p.1 : ℂ) * (𝓕⁻ (ψ k : Euclid3 → ℂ) p.2 - d k p.2))
        (ENNReal.ofReal q) (torusSpaceMeasure T) ≤ ENNReal.ofReal (2 * η) := by
    have hdiff_cont :
        Continuous (fun x : Euclid3 ↦ 𝓕⁻ (ψ k : Euclid3 → ℂ) x - d k x) := by
      rw [show (fun x : Euclid3 ↦ 𝓕⁻ (ψ k : Euclid3 → ℂ) x - d k x) =
          fun x ↦ (𝓕⁻ (ψ k) : 𝓢(Euclid3, ℂ)) x - d k x from
        funext fun x ↦ by rw [SchwartzMap.fourierInv_coe]]
      exact (𝓕⁻ (ψ k)).continuous.sub (hd_cont k)
    have hcongr : eLpNorm (fun p : AddCircle T × Euclid3 ↦
            (fourier k p.1 : ℂ) * (𝓕⁻ (ψ k : Euclid3 → ℂ) p.2 - d k p.2))
          (ENNReal.ofReal q) (torusSpaceMeasure T) =
        eLpNorm (fun p : AddCircle T × Euclid3 ↦
            𝓕⁻ (ψ k : Euclid3 → ℂ) p.2 - d k p.2)
          (ENNReal.ofReal q) (torusSpaceMeasure T) :=
      eLpNorm_congr_norm_ae
        (((fourier k).continuous.comp continuous_fst).mul
          (hdiff_cont.comp continuous_snd)).aestronglyMeasurable
        (hdiff_cont.comp continuous_snd).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul])
    rw [hcongr, eLpNorm_comp_snd_torusSpace T hdiff_cont.aestronglyMeasurable]
    exact hψ_dist k
  calc ∑ k ∈ F, eLpNorm (fun p : AddCircle T × Euclid3 ↦
          (fourier k p.1 : ℂ) * (𝓕⁻ (ψ k : Euclid3 → ℂ) p.2 - d k p.2))
        (ENNReal.ofReal q) (torusSpaceMeasure T)
      ≤ ∑ _k ∈ F, ENNReal.ofReal (2 * η) := Finset.sum_le_sum fun k _ ↦ hterm_le k
    _ = ENNReal.ofReal ((F.card : ℝ) * (2 * η)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

private lemma eLpNorm_triangle_three {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (f₁ f₂ f₃ f₄ : α → E)
    {a b c : ℝ≥0∞} (h12 : eLpNorm (f₁ - f₂) p μ ≤ a)
    (h23 : eLpNorm (f₂ - f₃) p μ ≤ b)
    (h34 : eLpNorm (f₃ - f₄) p μ ≤ c) :
    eLpNorm (f₁ - f₄) p μ ≤ a + (b + c) := by
  have hsplit : f₁ - f₄ = (f₁ - f₂) + ((f₂ - f₃) + (f₃ - f₄)) := by
    rw [sub_add_sub_cancel, sub_add_sub_cancel]
  rw [hsplit]
  refine (eLpNorm_add_le hp1).trans ?_
  exact add_le_add h12 ((eLpNorm_add_le hp1).trans (add_le_add h23 h34))

private lemma exists_annular_scalar_approx (T : ℝ) [Fact (0 < T)] {q : ℝ} (hq : 1 < q)
    {h : AddCircle T × Euclid3 → ℂ} (hh : MemLp h (ENNReal.ofReal q) (torusSpaceMeasure T))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset ℤ) (ψ : ℤ → 𝓢(Euclid3, ℂ)),
      (∀ k ∈ F, HasCompactSupport (ψ k : Euclid3 → ℂ)) ∧
      (∀ k ∈ F, ∃ r : ℝ, 0 < r ∧ ∀ ξ : Euclid3, ‖ξ‖ < r → ψ k ξ = 0) ∧
      eLpNorm (torusTrigEval T F (fun k ↦ 𝓕⁻ (ψ k)) - h)
        (ENNReal.ofReal q) (torusSpaceMeasure T) ≤ ENNReal.ofReal ε := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨h₁, hh₁_supp, hh₁_dist, hh₁_cont, _⟩ :=
    hh.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.mpr hε4).ne'
  obtain ⟨F, d, hd_cont, hd_supp, hh₂_h₁_le⟩ :=
    exists_trig_compact_approx T hq hh₁_cont hh₁_supp hε4
  have hηF_pos : 0 < (ε / 4) / ((F.card : ℝ) + 1) := div_pos hε4 (by positivity)
  have hex_each (k : ℤ) :=
    exists_annular_of_compact_cont hq (hd_cont k) (hd_supp k) hηF_pos
  choose ψ hψ_supp hψ_zero hψ_dist using hex_each
  refine ⟨F, ψ, fun k _ ↦ hψ_supp k, fun k _ ↦ hψ_zero k, ?_⟩
  have hg_h₂ : eLpNorm (torusTrigEval T F (fun k ↦ 𝓕⁻ (ψ k)) -
        fun p : AddCircle T × Euclid3 ↦ ∑ k ∈ F, (fourier k p.1 : ℂ) * d k p.2)
      (ENNReal.ofReal q) (torusSpaceMeasure T) ≤ ENNReal.ofReal (ε / 2) := by
    refine (eLpNorm_torusTrigEval_sub_trig_le T hq F ψ d hd_cont hψ_dist).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard_le : (F.card : ℝ) ≤ (F.card : ℝ) + 1 := by linarith
    have hpos : (0 : ℝ) < (F.card : ℝ) + 1 := by positivity
    calc (F.card : ℝ) * (2 * ((ε / 4) / ((F.card : ℝ) + 1)))
        = 2 * ((F.card : ℝ) * ((ε / 4) / ((F.card : ℝ) + 1))) := by ring
      _ ≤ 2 * (((F.card : ℝ) + 1) * ((ε / 4) / ((F.card : ℝ) + 1))) := by gcongr
      _ = ε / 2 := by rw [mul_div_cancel₀ (ε / 4) hpos.ne']; ring
  have hh₁_h : eLpNorm (h₁ - h) (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
      ENNReal.ofReal (ε / 4) := by
    rw [← neg_sub h h₁, eLpNorm_neg]; exact hh₁_dist
  refine (eLpNorm_triangle_three hp1 _ _ _ _ hg_h₂ hh₂_h₁_le hh₁_h).trans_eq ?_
  rw [← ENNReal.ofReal_add hε4.le hε4.le,
    ← ENNReal.ofReal_add (half_pos hε).le (by linarith)]
  congr 1; ring

/-- **Frequency-annular $L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3; \mathbb{C}^3)$ density**:
for every $q > 1$, every $f \in L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3; \mathbb{C}^3)$,
and every $\varepsilon > 0$, there exists a finite set $F \subset \mathbb{Z}$ and spatial frequency
profiles $\psi_{k, j} \in \mathcal{S}(\mathbb{R}^3; \mathbb{C})$, each smooth, compactly supported,
and vanishing on a ball around $0 \in \mathbb{R}^3$, such that the corresponding trigonometric
polynomial $g(t, x)_j = \sum_{k \in F} e_k(t) (\mathcal{F}^{-1}\psi_{k, j})(x)$ satisfies
$\|g - f\|_{L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3)} < \varepsilon$. -/
theorem exists_annular_torusTrigEval_lpNorm_sub_lt (T : ℝ) [Fact (0 < T)] {q : ℝ} (hq : 1 < q)
    {f : AddCircle T × Euclid3 → Vec3C}
    (hf : MemLp f (ENNReal.ofReal q) (torusSpaceMeasure T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset ℤ) (ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)),
      (∀ k ∈ F, ∀ j : Fin 3, HasCompactSupport (ψ k j : Euclid3 → ℂ)) ∧
      (∀ k ∈ F, ∀ j : Fin 3,
        ∃ r : ℝ, 0 < r ∧ ∀ ξ : Euclid3, ‖ξ‖ < r → ψ k j ξ = 0) ∧
      lpNorm (fun p : AddCircle T × Euclid3 ↦
        (WithLp.toLp 2 fun j : Fin 3 ↦ torusTrigEval T F (fun k ↦ 𝓕⁻ (ψ k j)) p) - f p)
        (ENNReal.ofReal q) (torusSpaceMeasure T) < ε := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
  have hε4 : 0 < ε / 4 := by linarith
  have hf_coord (j : Fin 3) :
      MemLp (fun p : AddCircle T × Euclid3 ↦ f p j) (ENNReal.ofReal q) (torusSpaceMeasure T) :=
    hf.norm.mono' ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) j).comp_aestronglyMeasurable
      hf.aestronglyMeasurable) (Eventually.of_forall fun p ↦ PiLp.norm_apply_le (f p) j)
  have hex_j (j : Fin 3) := exists_annular_scalar_approx T hq (hf_coord j) hε4
  choose Fj ψj hψj_supp hψj_zero hψj_dist using hex_j
  let F : Finset ℤ := Finset.univ.biUnion Fj
  let ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ) := fun k j ↦ if k ∈ Fj j then ψj j k else 0
  have hψ_supp : ∀ k ∈ F, ∀ j : Fin 3, HasCompactSupport (ψ k j : Euclid3 → ℂ) := by
    intro k _ j
    by_cases hk : k ∈ Fj j
    · simpa [ψ, hk] using hψj_supp j k hk
    · simp [ψ, hk, HasCompactSupport.zero]
  have hψ_zero : ∀ k ∈ F, ∀ j : Fin 3,
      ∃ r : ℝ, 0 < r ∧ ∀ ξ : Euclid3, ‖ξ‖ < r → ψ k j ξ = 0 := by
    intro k _ j
    by_cases hk : k ∈ Fj j
    · simpa [ψ, hk] using hψj_zero j k hk
    · exact ⟨1, zero_lt_one, fun ξ _ ↦ by simp [ψ, hk]⟩
  refine ⟨F, ψ, hψ_supp, hψ_zero, ?_⟩
  have hcoord_eq (j : Fin 3) (p : AddCircle T × Euclid3) :
      torusTrigEval T F (fun k ↦ 𝓕⁻ (ψ k j)) p =
        torusTrigEval T (Fj j) (fun k ↦ 𝓕⁻ (ψj j k)) p := by
    simp only [torusTrigEval_def]
    rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem Fj (Finset.mem_univ j))]
    · refine Finset.sum_congr rfl fun k hk ↦ by simp [ψ, hk]
    · intro k _ hk; simp [ψ, hk]
  have hpt_le (p : AddCircle T × Euclid3) :
      ‖(WithLp.toLp 2 fun j : Fin 3 ↦
          torusTrigEval T F (fun k ↦ 𝓕⁻ (ψ k j)) p) - f p‖ ≤
        ∑ j : Fin 3, ‖torusTrigEval T (Fj j) (fun k ↦ 𝓕⁻ (ψj j k)) p - f p j‖ := by
    have h1 : ‖(WithLp.toLp 2 fun j : Fin 3 ↦
          torusTrigEval T F (fun k ↦ 𝓕⁻ (ψ k j)) p) - f p‖ ≤
        ∑ j : Fin 3, ‖((WithLp.toLp 2 fun i : Fin 3 ↦
            torusTrigEval T F (fun k ↦ 𝓕⁻ (ψ k i)) p) - f p) j‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
        EuclideanSpace.norm_sq_eq]
      have hsq : ∑ j : Fin 3, ‖((WithLp.toLp 2 fun i : Fin 3 ↦
            torusTrigEval T F (fun k ↦ 𝓕⁻ (ψ k i)) p) - f p) j‖ ^ 2 ≤
          (∑ j : Fin 3, ‖((WithLp.toLp 2 fun i : Fin 3 ↦
            torusTrigEval T F (fun k ↦ 𝓕⁻ (ψ k i)) p) - f p) j‖) ^ 2 := by
        simp only [Fin.sum_univ_three]
        nlinarith [norm_nonneg (((WithLp.toLp 2 fun i : Fin 3 ↦
            torusTrigEval T F (fun k ↦ 𝓕⁻ (ψ k i)) p) - f p) 0),
          norm_nonneg (((WithLp.toLp 2 fun i : Fin 3 ↦
            torusTrigEval T F (fun k ↦ 𝓕⁻ (ψ k i)) p) - f p) 1),
          norm_nonneg (((WithLp.toLp 2 fun i : Fin 3 ↦
            torusTrigEval T F (fun k ↦ 𝓕⁻ (ψ k i)) p) - f p) 2)]
      exact hsq
    refine h1.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp [hcoord_eq j p]
  have heLp_le : eLpNorm (fun p : AddCircle T × Euclid3 ↦
        (WithLp.toLp 2 fun j : Fin 3 ↦ torusTrigEval T F (fun k ↦ 𝓕⁻ (ψ k j)) p) - f p)
      (ENNReal.ofReal q) (torusSpaceMeasure T) ≤ ENNReal.ofReal (3 * (ε / 4)) := by
    have htrig_cont : Continuous (fun p : AddCircle T × Euclid3 ↦
        WithLp.toLp 2 fun j : Fin 3 ↦ torusTrigEval T F (fun k ↦ 𝓕⁻ (ψ k j)) p) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).comp
        (continuous_pi fun j ↦ continuous_torusTrigEval T F (fun k ↦ 𝓕⁻ (ψ k j)))
    have hmono := eLpNorm_mono_real (htrig_cont.aestronglyMeasurable.sub hf.aestronglyMeasurable)
      hpt_le (p := ENNReal.ofReal q) (μ := torusSpaceMeasure T)
    refine hmono.trans ?_
    have hsum_fun : (fun p : AddCircle T × Euclid3 ↦
          ∑ j : Fin 3, ‖torusTrigEval T (Fj j) (fun k ↦ 𝓕⁻ (ψj j k)) p - f p j‖) =
        ∑ j : Fin 3, fun p : AddCircle T × Euclid3 ↦
          ‖torusTrigEval T (Fj j) (fun k ↦ 𝓕⁻ (ψj j k)) p - f p j‖ := by
      ext p; simp
    rw [hsum_fun]
    refine (eLpNorm_sum_le hp1).trans ?_
    calc ∑ j : Fin 3, eLpNorm (fun p : AddCircle T × Euclid3 ↦
            ‖torusTrigEval T (Fj j) (fun k ↦ 𝓕⁻ (ψj j k)) p - f p j‖)
          (ENNReal.ofReal q) (torusSpaceMeasure T)
        = ∑ j : Fin 3, eLpNorm
              (torusTrigEval T (Fj j) (fun k ↦ 𝓕⁻ (ψj j k)) - fun p ↦ f p j)
              (ENNReal.ofReal q) (torusSpaceMeasure T) :=
          Finset.sum_congr rfl fun j _ ↦
            eLpNorm_norm _ ((continuous_torusTrigEval T (Fj j) _).aestronglyMeasurable.sub
              (hf_coord j).aestronglyMeasurable)
      _ ≤ ∑ _j : Fin 3, ENNReal.ofReal (ε / 4) := Finset.sum_le_sum fun j _ ↦ hψj_dist j
      _ = ENNReal.ofReal (3 * (ε / 4)) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
          rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
  rw [← toReal_eLpNorm]
  calc (eLpNorm (fun p : AddCircle T × Euclid3 ↦
          (WithLp.toLp 2 fun j : Fin 3 ↦ torusTrigEval T F (fun k ↦ 𝓕⁻ (ψ k j)) p) - f p)
        (ENNReal.ofReal q) (torusSpaceMeasure T)).toReal
      ≤ (ENNReal.ofReal (3 * (ε / 4))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le
    _ = 3 * (ε / 4) := ENNReal.toReal_ofReal (by linarith)
    _ < ε := by linarith

end AnnularDensity

end TauCeti.PDE
