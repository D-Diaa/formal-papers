module

public import PaperLib.MeasureTheory.Geometric.MetricScale.MetricScales

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Quasi-Lipschitz Maps, Quasi-Lipschitz Embeddings, and Invariance of Scales

This module formalizes *quasi-Lipschitz maps* (`PaperLib.Metric.IsQuasiLipschitz`, maps that are
uniformly locally $\kappa$-Hölder with constant $1$ for every $\kappa \in (0, 1)$) and
*quasi-Lipschitz embeddings* (`PaperLib.Metric.IsQuasiLipschitzEmbedding`, injective
quasi-Lipschitz maps whose inverse on their range is also quasi-Lipschitz), together with Helfter's
monotonicity and bi-invariance theorems for Hausdorff, packing, and local scales.

We establish:
- equivalent characterizations via logarithmic distance ratios
  (`PaperLib.Metric.isQuasiLipschitz_iff_log`), inclusion of all Lipschitz and bi-Lipschitz maps
  (`PaperLib.Metric.isQuasiLipschitz_of_lipschitzWith`,
  `PaperLib.Metric.isQuasiLipschitzEmbedding_of_lipschitzWith_antilipschitzWith`), uniform
  continuity, and closure under composition;
- equivalence between `PaperLib.Metric.IsQuasiLipschitzEmbedding` and the uniform logarithmic limit
  $\lim_{x' \to x,\, x' \ne x} \frac{\log d_Y(f(x), f(x'))}{\log d_X(x, x')} = 1$ on compact
  metric spaces (`PaperLib.Metric.isQuasiLipschitzEmbedding_iff_tendsto_log_div_of_compact`);
- **Quasi-Lipschitz scale monotonicity**: for every quasi-Lipschitz map $f : X \to Y$ and scaling
  `scl`, $\mathrm{Scl}_H(f(S)) \le \mathrm{Scl}_H(S)$,
  $\mathrm{Scl}_P(f(S)) \le \mathrm{Scl}_P(S)$,
  $\underline{\mathrm{Scl}}_{\mathrm{loc}}(f_* \mu)(f(x)) \le
  \underline{\mathrm{Scl}}_{\mathrm{loc}}\,\mu(x)$, and
  $\overline{\mathrm{Scl}}_{\mathrm{loc}}(f_* \mu)(f(x)) \le
  \overline{\mathrm{Scl}}_{\mathrm{loc}}\,\mu(x)$;
- **Quasi-Lipschitz embedding invariance**: equality of global and local scales under any
  quasi-Lipschitz embedding, and coincidence of intrinsic and ambient scales on arbitrary subsets.

## Main definitions

- `PaperLib.Metric.IsQuasiLipschitz`: uniformly locally $(1 - \varepsilon)$-Hölder maps.
- `PaperLib.Metric.IsQuasiLipschitzEmbedding`: injective quasi-Lipschitz maps with quasi-Lipschitz
  range inverse.

## Main results

- `PaperLib.Metric.isQuasiLipschitz_iff_log`, `PaperLib.Metric.IsQuasiLipschitz.uniformContinuous`,
  `PaperLib.Metric.IsQuasiLipschitz.comp`, `PaperLib.Metric.isQuasiLipschitz_of_lipschitzWith`,
  `PaperLib.Metric.isQuasiLipschitz_of_isometry`
- `PaperLib.Metric.isQuasiLipschitzEmbedding_iff_invFun`,
  `PaperLib.Metric.IsQuasiLipschitzEmbedding.comp`,
  `PaperLib.Metric.isQuasiLipschitzEmbedding_of_lipschitzWith_antilipschitzWith`,
  `PaperLib.Metric.isQuasiLipschitzEmbedding_of_isometry`,
  `PaperLib.Metric.isQuasiLipschitzEmbedding_subtypeVal`,
  `PaperLib.Metric.isQuasiLipschitzEmbedding_iff_tendsto_log_div_of_compact`
- `PaperLib.Metric.IsQuasiLipschitz.hausdorffScale_image_le`,
  `PaperLib.Metric.IsQuasiLipschitz.packingScale_image_le`,
  `PaperLib.Metric.IsQuasiLipschitz.lowerLocalScale_map_le`,
  `PaperLib.Metric.IsQuasiLipschitz.upperLocalScale_map_le`
- `PaperLib.Metric.IsQuasiLipschitzEmbedding.hausdorffScale_image`,
  `PaperLib.Metric.IsQuasiLipschitzEmbedding.packingScale_image`,
  `PaperLib.Metric.IsQuasiLipschitzEmbedding.lowerLocalScale_map`,
  `PaperLib.Metric.IsQuasiLipschitzEmbedding.upperLocalScale_map`
- `PaperLib.Metric.hausdorffScale_subtype_univ`, `PaperLib.Metric.packingScale_subtype_univ`,
  `PaperLib.MeasureTheory.lowerLocalScale_map_subtypeVal`,
  `PaperLib.MeasureTheory.upperLocalScale_map_subtypeVal`

## References

- M. Helfter, *Sets with arbitrary Hausdorff and packing scales in infinite dimensional Banach
  spaces*, Journal of Fractal Geometry (2025), `doi:10.4171/jfg/177`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press,
  1995, `doi:10.1017/cbo9780511623813`.
- K. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 3rd ed., Wiley,
  2014, ISBN 978-1-119-94239-9.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace PaperLib.Metric

/-! ### Quasi-Lipschitz Maps and Embeddings -/

section QuasiLipschitzDefs

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- A map $f : X \to Y$ between pseudometric spaces is *quasi-Lipschitz* if it is locally
$\kappa$-Hölder with constant $1$ for every $\kappa \in (0, 1)$, i.e., for each $\kappa \in (0, 1)$
there exists $\varepsilon_0 > 0$ such that $d_Y(f(x), f(x')) \le d_X(x, x')^\kappa$ whenever
$d_X(x, x') < \varepsilon_0$. -/
def IsQuasiLipschitz (f : X → Y) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ x x' : X, dist x x' < ε₀ → dist (f x) (f x') ≤ dist x x' ^ κ

/-- Definitional unfolding of `PaperLib.Metric.IsQuasiLipschitz`. -/
theorem isQuasiLipschitz_def (f : X → Y) :
    IsQuasiLipschitz f =
      (∀ κ : ℝ, 0 < κ → κ < 1 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ x x' : X, dist x x' < ε₀ → dist (f x) (f x') ≤ dist x x' ^ κ) := by rfl

/-- Characterization of `PaperLib.Metric.IsQuasiLipschitz`. -/
@[grind =]
theorem isQuasiLipschitz_iff {f : X → Y} :
    IsQuasiLipschitz f ↔
      ∀ κ : ℝ, 0 < κ → κ < 1 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ x x' : X, dist x x' < ε₀ → dist (f x) (f x') ≤ dist x x' ^ κ := by rfl

/-- Strict Hölder form of `PaperLib.Metric.IsQuasiLipschitz` on positive distances. -/
theorem IsQuasiLipschitz.exists_lt {f : X → Y} (hf : IsQuasiLipschitz f) {κ : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ x x' : X, 0 < dist x x' → dist x x' < ε₀ →
      dist (f x) (f x') < dist x x' ^ κ := by
  let κ' : ℝ := (κ + 1) / 2
  have hκ'0 : 0 < κ' := by dsimp [κ']; linarith
  have hκ'1 : κ' < 1 := by dsimp [κ']; linarith
  have hκ_lt : κ < κ' := by dsimp [κ']; linarith
  obtain ⟨ε₁, hε₁, hbd⟩ := hf κ' hκ'0 hκ'1
  refine ⟨min ε₁ (1 / 2), lt_min hε₁ (by norm_num), (min_le_right _ _).trans (by norm_num),
    fun x x' hpos hlt ↦ ?_⟩
  have hlt₁ : dist x x' < ε₁ := hlt.trans_le (min_le_left _ _)
  have hlt_one : dist x x' < 1 := hlt.trans_le ((min_le_right _ _).trans (by norm_num))
  have hrpow : dist x x' ^ κ' < dist x x' ^ κ :=
    Real.rpow_lt_rpow_of_exponent_gt hpos hlt_one hκ_lt
  exact (hbd x x' hlt₁).trans_lt hrpow

/-- Logarithmic characterization of `PaperLib.Metric.IsQuasiLipschitz` on metric domains:
$\liminf_{\varepsilon \to 0^+} \inf_{0 < d_X(x, x') < \varepsilon,\, f(x) \ne f(x')}
\frac{\log d_Y(f(x), f(x'))}{\log d_X(x, x')} \ge 1$. -/
theorem isQuasiLipschitz_iff_log {X' : Type*} [MetricSpace X'] (f : X' → Y) :
    IsQuasiLipschitz f ↔
      ∀ κ : ℝ, κ < 1 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ x x' : X', 0 < dist x x' → dist x x' < ε₀ → 0 < dist (f x) (f x') →
          κ ≤ Real.log (dist (f x) (f x')) / Real.log (dist x x') := by
  constructor
  · intro hf κ hκ1
    let κ' : ℝ := max (1 / 2) κ
    have hκ'0 : 0 < κ' := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hκ'1 : κ' < 1 := max_lt (by norm_num) hκ1
    obtain ⟨ε₀, hε₀, _, hbd⟩ := hf.exists_lt hκ'0 hκ'1
    refine ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num), fun x x' hx_pos hx_lt hfx_pos ↦ ?_⟩
    have hx_lt_ε₀ : dist x x' < ε₀ := hx_lt.trans_le (min_le_left _ _)
    have hx_lt_one : dist x x' < 1 := hx_lt.trans_le ((min_le_right _ _).trans (by norm_num))
    have hlog_neg : Real.log (dist x x') < 0 := Real.log_neg hx_pos hx_lt_one
    have hpow := (hbd x x' hx_pos hx_lt_ε₀).le
    have hlog_le : Real.log (dist (f x) (f x')) ≤ κ' * Real.log (dist x x') := by
      calc Real.log (dist (f x) (f x'))
          ≤ Real.log (dist x x' ^ κ') := Real.log_le_log hfx_pos hpow
        _ = κ' * Real.log (dist x x') := Real.log_rpow hx_pos κ'
    have hκ'_le : κ' ≤ Real.log (dist (f x) (f x')) / Real.log (dist x x') :=
      (le_div_iff_of_neg hlog_neg).mpr (by linarith)
    exact (le_max_right _ _).trans hκ'_le
  · intro hlog κ _ hκ1
    obtain ⟨ε₀, hε₀, hbd⟩ := hlog κ hκ1
    refine ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num), fun x x' hlt ↦ ?_⟩
    by_cases hfx0 : dist (f x) (f x') = 0
    · rw [hfx0]
      exact Real.rpow_nonneg dist_nonneg κ
    · have hfx_pos : 0 < dist (f x) (f x') := lt_of_le_of_ne dist_nonneg (Ne.symm hfx0)
      have hne : x ≠ x' := fun h ↦ hfx0 (by rw [h, dist_self])
      have hx_pos : 0 < dist x x' := dist_pos.mpr hne
      have hx_lt_ε₀ : dist x x' < ε₀ := hlt.trans_le (min_le_left _ _)
      have hx_lt_one : dist x x' < 1 := hlt.trans_le ((min_le_right _ _).trans (by norm_num))
      have hlog_neg : Real.log (dist x x') < 0 := Real.log_neg hx_pos hx_lt_one
      have hdiv := hbd x x' hx_pos hx_lt_ε₀ hfx_pos
      have hmul : Real.log (dist (f x) (f x')) ≤ κ * Real.log (dist x x') :=
        (le_div_iff_of_neg hlog_neg).mp hdiv
      rw [← Real.log_rpow hx_pos κ] at hmul
      exact (Real.log_le_log_iff hfx_pos (Real.rpow_pos_of_pos hx_pos κ)).mp hmul

/-- Every quasi-Lipschitz map is uniformly continuous. -/
theorem IsQuasiLipschitz.uniformContinuous {f : X → Y} (hf : IsQuasiLipschitz f) :
    UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨ε₀, hε₀, hbd⟩ := hf (1 / 2) (by norm_num) (by norm_num)
  refine ⟨min ε₀ (ε ^ 2), lt_min hε₀ (sq_pos_of_pos hε), fun {x x'} hlt ↦ ?_⟩
  have h1 := hbd x x' (hlt.trans_le (min_le_left _ _))
  have h2 : dist x x' < ε ^ 2 := hlt.trans_le (min_le_right _ _)
  have hsqrt : dist x x' ^ (1 / 2 : ℝ) < ε := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_lt' hε).mpr h2
  exact h1.trans_lt hsqrt

/-- Every quasi-Lipschitz map is continuous. -/
theorem IsQuasiLipschitz.continuous {f : X → Y} (hf : IsQuasiLipschitz f) : Continuous f :=
  hf.uniformContinuous.continuous

/-- The identity map is quasi-Lipschitz. -/
theorem isQuasiLipschitz_id : IsQuasiLipschitz (id : X → X) := by
  intro _ hκ0 hκ1
  exact ⟨1, zero_lt_one, fun x x' hlt ↦ by
    dsimp only [id_eq]
    by_cases h0 : dist x x' = 0
    · simp [h0, Real.zero_rpow hκ0.ne']
    · have hpos : 0 < dist x x' := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
      exact (Real.rpow_one (dist x x')).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_ge hpos hlt.le hκ1.le)⟩

/-- Every Lipschitz map is quasi-Lipschitz. -/
theorem isQuasiLipschitz_of_lipschitzWith {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) :
    IsQuasiLipschitz f := by
  intro κ _ hκ1
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ1
  let C : ℝ := (K : ℝ) + 1
  have hC : 1 ≤ C := le_add_of_nonneg_left K.coe_nonneg
  have hC_pos : 0 < C := zero_lt_one.trans_le hC
  let ε₀ : ℝ := min 1 (C ^ (-(1 / (1 - κ))))
  have hε₀ : 0 < ε₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos hC_pos _)
  refine ⟨ε₀, hε₀, fun x x' hlt ↦ ?_⟩
  have hlip := hf.dist_le_mul x x'
  by_cases h0 : dist x x' = 0
  · have hfx0 : dist (f x) (f x') = 0 := le_antisymm (hlip.trans (by simp [h0])) dist_nonneg
    rw [hfx0]
    exact Real.rpow_nonneg dist_nonneg κ
  have hx_pos : 0 < dist x x' := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
  have hlt_pow : dist x x' ≤ C ^ (-(1 / (1 - κ))) := hlt.le.trans (min_le_right _ _)
  have hK_le : (K : ℝ) * dist x x' ^ (1 - κ) ≤ 1 := by
    have hpow_le : dist x x' ^ (1 - κ) ≤ (C ^ (-(1 / (1 - κ)))) ^ (1 - κ) :=
      Real.rpow_le_rpow dist_nonneg hlt_pow h1κ.le
    have hinv : (C ^ (-(1 / (1 - κ)))) ^ (1 - κ) = C⁻¹ := by
      rw [← Real.rpow_mul hC_pos.le, neg_mul, one_div_mul_cancel h1κ.ne', Real.rpow_neg_one]
    rw [hinv] at hpow_le
    calc (K : ℝ) * dist x x' ^ (1 - κ)
        ≤ C * C⁻¹ := mul_le_mul (by simp [C]) hpow_le (Real.rpow_nonneg dist_nonneg _) hC_pos.le
      _ = 1 := mul_inv_cancel₀ hC_pos.ne'
  calc dist (f x) (f x')
      ≤ (K : ℝ) * dist x x' := hlip
    _ = ((K : ℝ) * dist x x' ^ (1 - κ)) * dist x x' ^ κ := by
        rw [mul_assoc, ← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one]
    _ ≤ 1 * dist x x' ^ κ :=
        mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg dist_nonneg κ)
    _ = dist x x' ^ κ := one_mul _

/-- Every isometry is quasi-Lipschitz. -/
theorem isQuasiLipschitz_of_isometry {f : X → Y} (hf : Isometry f) : IsQuasiLipschitz f :=
  isQuasiLipschitz_of_lipschitzWith hf.lipschitzWith

/-- Composition of two quasi-Lipschitz maps is quasi-Lipschitz. -/
theorem IsQuasiLipschitz.comp {g : Y → Z} {f : X → Y} (hg : IsQuasiLipschitz g)
    (hf : IsQuasiLipschitz f) : IsQuasiLipschitz (g ∘ f) := by
  intro κ hκ0 hκ1
  let κ₁ : ℝ := Real.sqrt κ
  have hκ₁_pos : 0 < κ₁ := Real.sqrt_pos.mpr hκ0
  have hκ₁_lt : κ₁ < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hκ1)
  have hκ₁_sq : κ₁ * κ₁ = κ := Real.mul_self_sqrt hκ0.le
  obtain ⟨δ, hδ, hgd⟩ := hg κ₁ hκ₁_pos hκ₁_lt
  obtain ⟨ε₁, hε₁, hfd⟩ := hf κ₁ hκ₁_pos hκ₁_lt
  let ε₀ : ℝ := min ε₁ (δ ^ (1 / κ₁))
  have hε₀ : 0 < ε₀ := lt_min hε₁ (Real.rpow_pos_of_pos hδ _)
  refine ⟨ε₀, hε₀, fun x x' hlt ↦ ?_⟩
  have h1 : dist (f x) (f x') ≤ dist x x' ^ κ₁ := hfd x x' (hlt.trans_le (min_le_left _ _))
  have hlt_δ : dist (f x) (f x') < δ := by
    refine h1.trans_lt ?_
    have hpow_lt : dist x x' ^ κ₁ < (δ ^ (1 / κ₁)) ^ κ₁ :=
      Real.rpow_lt_rpow dist_nonneg (hlt.trans_le (min_le_right _ _)) hκ₁_pos
    rwa [← Real.rpow_mul hδ.le, one_div_mul_cancel hκ₁_pos.ne', Real.rpow_one] at hpow_lt
  have h2 : dist (g (f x)) (g (f x')) ≤ dist (f x) (f x') ^ κ₁ := hgd _ _ hlt_δ
  have h3 : dist (f x) (f x') ^ κ₁ ≤ (dist x x' ^ κ₁) ^ κ₁ :=
    Real.rpow_le_rpow dist_nonneg h1 hκ₁_pos.le
  have hfin := h2.trans h3
  rwa [← Real.rpow_mul dist_nonneg, hκ₁_sq] at hfin

/-- An injective map $f : X \to Y$ is a *quasi-Lipschitz embedding* if both $f$ and its inverse
$f^{-1} : f(X) \to X$ are quasi-Lipschitz. -/
def IsQuasiLipschitzEmbedding (f : X → Y) : Prop :=
  Function.Injective f ∧ IsQuasiLipschitz f ∧
    ∀ κ : ℝ, 0 < κ → κ < 1 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ x x' : X, dist (f x) (f x') < δ₀ → dist x x' ≤ dist (f x) (f x') ^ κ

/-- Definitional unfolding of `PaperLib.Metric.IsQuasiLipschitzEmbedding`. -/
theorem isQuasiLipschitzEmbedding_def (f : X → Y) :
    IsQuasiLipschitzEmbedding f =
      (Function.Injective f ∧ IsQuasiLipschitz f ∧
        ∀ κ : ℝ, 0 < κ → κ < 1 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
          ∀ x x' : X, dist (f x) (f x') < δ₀ → dist x x' ≤ dist (f x) (f x') ^ κ) := by rfl

/-- Characterization of `PaperLib.Metric.IsQuasiLipschitzEmbedding`. -/
@[grind =]
theorem isQuasiLipschitzEmbedding_iff {f : X → Y} :
    IsQuasiLipschitzEmbedding f ↔
      Function.Injective f ∧ IsQuasiLipschitz f ∧
        ∀ κ : ℝ, 0 < κ → κ < 1 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
          ∀ x x' : X, dist (f x) (f x') < δ₀ → dist x x' ≤ dist (f x) (f x') ^ κ := by rfl

/-- Characterization of `PaperLib.Metric.IsQuasiLipschitzEmbedding` directly in terms of the range
inverse `(Equiv.ofInjective f hf).symm : Set.range f → X`. -/
theorem isQuasiLipschitzEmbedding_iff_invFun (f : X → Y) :
    IsQuasiLipschitzEmbedding f ↔
      ∃ hf : Function.Injective f,
        IsQuasiLipschitz f ∧ IsQuasiLipschitz (Equiv.ofInjective f hf).symm := by
  constructor
  · rintro ⟨hf_inj, hf, hinv⟩
    refine ⟨hf_inj, hf, fun κ hκ0 hκ1 ↦ ?_⟩
    obtain ⟨δ₀, hδ₀, hbd⟩ := hinv κ hκ0 hκ1
    refine ⟨δ₀, hδ₀, fun y y' hlt ↦ ?_⟩
    obtain ⟨x, hx⟩ := y.2
    obtain ⟨x', hx'⟩ := y'.2
    have heq1 : (Equiv.ofInjective f hf_inj).symm y = x :=
      (Equiv.ofInjective f hf_inj).symm_apply_eq.mpr (Subtype.ext hx.symm)
    have heq2 : (Equiv.ofInjective f hf_inj).symm y' = x' :=
      (Equiv.ofInjective f hf_inj).symm_apply_eq.mpr (Subtype.ext hx'.symm)
    rw [heq1, heq2]
    change dist (y : Y) (y' : Y) < δ₀ at hlt
    change dist x x' ≤ dist (y : Y) (y' : Y) ^ κ
    rw [← hx, ← hx'] at hlt ⊢
    exact hbd x x' hlt
  · rintro ⟨hf_inj, hf, hinv⟩
    refine ⟨hf_inj, hf, fun κ hκ0 hκ1 ↦ ?_⟩
    obtain ⟨δ₀, hδ₀, hbd⟩ := hinv κ hκ0 hκ1
    refine ⟨δ₀, hδ₀, fun x x' hlt ↦ ?_⟩
    have h1 := hbd ⟨f x, mem_range_self x⟩ ⟨f x', mem_range_self x'⟩ hlt
    change dist ((Equiv.ofInjective f hf_inj).symm ⟨f x, mem_range_self x⟩)
      ((Equiv.ofInjective f hf_inj).symm ⟨f x', mem_range_self x'⟩) ≤ dist (f x) (f x') ^ κ at h1
    simpa using h1

/-- An embedding satisfying `PaperLib.Metric.IsQuasiLipschitzEmbedding` is injective. -/
theorem IsQuasiLipschitzEmbedding.injective {f : X → Y} (hf : IsQuasiLipschitzEmbedding f) :
    Function.Injective f := by exact hf.1

/-- An embedding satisfying `PaperLib.Metric.IsQuasiLipschitzEmbedding` is quasi-Lipschitz. -/
theorem IsQuasiLipschitzEmbedding.isQuasiLipschitz {f : X → Y}
    (hf : IsQuasiLipschitzEmbedding f) : IsQuasiLipschitz f := by exact hf.2.1

/-- The range inverse of a `PaperLib.Metric.IsQuasiLipschitzEmbedding` is quasi-Lipschitz. -/
theorem IsQuasiLipschitzEmbedding.invFun_isQuasiLipschitz {f : X → Y}
    (hf : IsQuasiLipschitzEmbedding f) :
    IsQuasiLipschitz (Equiv.ofInjective f hf.injective).symm :=
  ((isQuasiLipschitzEmbedding_iff_invFun f).mp hf).choose_spec.2

/-- The identity map is a quasi-Lipschitz embedding. -/
theorem isQuasiLipschitzEmbedding_id : IsQuasiLipschitzEmbedding (id : X → X) := by
  exact ⟨injective_id, isQuasiLipschitz_id, fun κ hκ0 hκ1 ↦ isQuasiLipschitz_id κ hκ0 hκ1⟩

/-- Every bi-Lipschitz map (Lipschitz and anti-Lipschitz) is a quasi-Lipschitz embedding. -/
theorem isQuasiLipschitzEmbedding_of_lipschitzWith_antilipschitzWith {X' : Type*} [MetricSpace X']
    {K L : ℝ≥0} {f : X' → Y} (hf_lip : LipschitzWith K f) (hf_anti : AntilipschitzWith L f) :
    IsQuasiLipschitzEmbedding f := by
  refine ⟨hf_anti.injective, isQuasiLipschitz_of_lipschitzWith hf_lip, fun κ hκ0 hκ1 ↦ ?_⟩
  let e := Equiv.ofInjective f hf_anti.injective
  have he_lip : LipschitzWith L e.symm :=
    LipschitzWith.of_dist_le_mul fun y y' ↦ by
      have hy := hf_anti.le_mul_dist (e.symm y) (e.symm y')
      have he1 : f (e.symm y) = y := congrArg Subtype.val (e.apply_symm_apply y)
      have he2 : f (e.symm y') = y' := congrArg Subtype.val (e.apply_symm_apply y')
      change dist (e.symm y) (e.symm y') ≤ (L : ℝ) * dist (y : Y) (y' : Y)
      rwa [he1, he2] at hy
  obtain ⟨δ₀, hδ₀, hbd⟩ := isQuasiLipschitz_of_lipschitzWith he_lip κ hκ0 hκ1
  refine ⟨δ₀, hδ₀, fun x x' hlt ↦ ?_⟩
  have h1 := hbd ⟨f x, mem_range_self x⟩ ⟨f x', mem_range_self x'⟩ hlt
  change dist (e.symm ⟨f x, mem_range_self x⟩) (e.symm ⟨f x', mem_range_self x'⟩) ≤
    dist (f x) (f x') ^ κ at h1
  simpa [e] using h1

/-- Every isometry on a metric space is a quasi-Lipschitz embedding. -/
theorem isQuasiLipschitzEmbedding_of_isometry {X' : Type*} [MetricSpace X'] {f : X' → Y}
    (hf : Isometry f) : IsQuasiLipschitzEmbedding f :=
  isQuasiLipschitzEmbedding_of_lipschitzWith_antilipschitzWith hf.lipschitzWith
    hf.antilipschitzWith

/-- Subtype inclusion `Subtype.val : S → Y` is a quasi-Lipschitz embedding for every subset
$S \subseteq Y$ of a metric space. -/
theorem isQuasiLipschitzEmbedding_subtypeVal {Y' : Type*} [MetricSpace Y'] (S : Set Y') :
    IsQuasiLipschitzEmbedding (Subtype.val : S → Y') :=
  isQuasiLipschitzEmbedding_of_isometry isometry_subtype_coe

/-- Composition of two quasi-Lipschitz embeddings is a quasi-Lipschitz embedding. -/
theorem IsQuasiLipschitzEmbedding.comp {g : Y → Z} {f : X → Y}
    (hg : IsQuasiLipschitzEmbedding g) (hf : IsQuasiLipschitzEmbedding f) :
    IsQuasiLipschitzEmbedding (g ∘ f) := by
  refine ⟨hg.injective.comp hf.injective, hg.isQuasiLipschitz.comp hf.isQuasiLipschitz,
    fun κ hκ0 hκ1 ↦ ?_⟩
  let κ₁ : ℝ := Real.sqrt κ
  have hκ₁_pos : 0 < κ₁ := Real.sqrt_pos.mpr hκ0
  have hκ₁_lt : κ₁ < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hκ1)
  have hκ₁_sq : κ₁ * κ₁ = κ := Real.mul_self_sqrt hκ0.le
  obtain ⟨δ₁, hδ₁, hfd⟩ := hf.2.2 κ₁ hκ₁_pos hκ₁_lt
  obtain ⟨δ₂, hδ₂, hgd⟩ := hg.2.2 κ₁ hκ₁_pos hκ₁_lt
  let δ₀ : ℝ := min δ₂ (δ₁ ^ (1 / κ₁))
  have hδ₀ : 0 < δ₀ := lt_min hδ₂ (Real.rpow_pos_of_pos hδ₁ _)
  refine ⟨δ₀, hδ₀, fun x x' hlt ↦ ?_⟩
  have h1 : dist (f x) (f x') ≤ dist (g (f x)) (g (f x')) ^ κ₁ :=
    hgd (f x) (f x') (hlt.trans_le (min_le_left _ _))
  have hlt_δ₁ : dist (f x) (f x') < δ₁ := by
    refine h1.trans_lt ?_
    have hpow_lt : dist (g (f x)) (g (f x')) ^ κ₁ < (δ₁ ^ (1 / κ₁)) ^ κ₁ :=
      Real.rpow_lt_rpow dist_nonneg (hlt.trans_le (min_le_right _ _)) hκ₁_pos
    rwa [← Real.rpow_mul hδ₁.le, one_div_mul_cancel hκ₁_pos.ne', Real.rpow_one] at hpow_lt
  have h2 : dist x x' ≤ dist (f x) (f x') ^ κ₁ := hfd x x' hlt_δ₁
  have h3 : dist (f x) (f x') ^ κ₁ ≤ (dist (g (f x)) (g (f x')) ^ κ₁) ^ κ₁ :=
    Real.rpow_le_rpow dist_nonneg h1 hκ₁_pos.le
  have hfin := h2.trans h3
  rwa [← Real.rpow_mul dist_nonneg, hκ₁_sq] at hfin

/-- On compact metric spaces, `PaperLib.Metric.IsQuasiLipschitzEmbedding` is equivalent to
injectivity together with the uniform logarithmic limit
$\lim_{d_X(x, x') \to 0^+} \frac{\log d_Y(f(x), f(x'))}{\log d_X(x, x')} = 1$. -/
theorem isQuasiLipschitzEmbedding_iff_tendsto_log_div_of_compact {X' Y' : Type*} [MetricSpace X']
    [CompactSpace X'] [MetricSpace Y'] (f : X' → Y') :
    IsQuasiLipschitzEmbedding f ↔
      Function.Injective f ∧
        ∀ α β : ℝ, α < 1 → 1 < β → ∃ ε₀ : ℝ, 0 < ε₀ ∧
          ∀ x x' : X', 0 < dist x x' → dist x x' < ε₀ →
            α ≤ Real.log (dist (f x) (f x')) / Real.log (dist x x') ∧
              Real.log (dist (f x) (f x')) / Real.log (dist x x') ≤ β := by
  constructor
  · intro hf
    refine ⟨hf.injective, fun α β hα hβ ↦ ?_⟩
    obtain ⟨ε₁, hε₁, hlog₁⟩ := (isQuasiLipschitz_iff_log f).mp hf.isQuasiLipschitz α hα
    let κ : ℝ := 1 / β
    have hκ0 : 0 < κ := one_div_pos.mpr (zero_lt_one.trans hβ)
    have hκ1 : κ < 1 := (div_lt_one (zero_lt_one.trans hβ)).mpr hβ
    obtain ⟨δ₀, hδ₀, hinv⟩ := hf.2.2 κ hκ0 hκ1
    obtain ⟨ε₂, hε₂, huc⟩ := Metric.uniformContinuous_iff.mp hf.isQuasiLipschitz.uniformContinuous
      δ₀ hδ₀
    refine ⟨min (min ε₁ ε₂) (1 / 2), lt_min (lt_min hε₁ hε₂) (by norm_num),
      fun x x' hx_pos hx_lt ↦ ?_⟩
    have hne : x ≠ x' := dist_pos.mp hx_pos
    have hfx_pos : 0 < dist (f x) (f x') := dist_pos.mpr (hf.injective.ne hne)
    have hx_ε₁ : dist x x' < ε₁ := (hx_lt.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
    have hx_ε₂ : dist x x' < ε₂ := (hx_lt.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
    have hx_one : dist x x' < 1 := hx_lt.trans_le ((min_le_right _ _).trans (by norm_num))
    have hlog_neg : Real.log (dist x x') < 0 := Real.log_neg hx_pos hx_one
    refine ⟨hlog₁ x x' hx_pos hx_ε₁ hfx_pos, ?_⟩
    have hpow := hinv x x' (huc hx_ε₂)
    have hlog_le : Real.log (dist x x') ≤ κ * Real.log (dist (f x) (f x')) := by
      calc Real.log (dist x x')
          ≤ Real.log (dist (f x) (f x') ^ κ) := Real.log_le_log hx_pos hpow
        _ = κ * Real.log (dist (f x) (f x')) := Real.log_rpow hfx_pos κ
    have hmul : β * Real.log (dist x x') ≤ Real.log (dist (f x) (f x')) := by
      calc β * Real.log (dist x x')
          ≤ β * (κ * Real.log (dist (f x) (f x'))) :=
            mul_le_mul_of_nonneg_left hlog_le (zero_lt_one.trans hβ).le
        _ = Real.log (dist (f x) (f x')) := by
            rw [← mul_assoc]; simp [κ, (zero_lt_one.trans hβ).ne']
    exact (div_le_iff_of_neg hlog_neg).mpr hmul
  · rintro ⟨hf_inj, hlog⟩
    have hf_ql : IsQuasiLipschitz f := by
      rw [isQuasiLipschitz_iff_log]
      intro κ hκ
      obtain ⟨ε₀, hε₀, hbd⟩ := hlog κ 2 hκ one_lt_two
      exact ⟨ε₀, hε₀, fun x x' hx_pos hx_lt _ ↦ (hbd x x' hx_pos hx_lt).1⟩
    refine ⟨hf_inj, hf_ql, fun κ hκ0 hκ1 ↦ ?_⟩
    let β : ℝ := 1 / κ
    have hβ : 1 < β := (one_lt_div hκ0).mpr hκ1
    obtain ⟨ε₁, hε₁, hbd⟩ := hlog 0 β zero_lt_one hβ
    let ε₀ : ℝ := min ε₁ (1 / 2)
    have hε₀ : 0 < ε₀ := lt_min hε₁ (by norm_num)
    have hlocal : ∀ x x' : X', dist x x' < ε₀ → dist x x' ≤ dist (f x) (f x') ^ κ := by
      intro x x' hx_lt
      by_cases hx0 : dist x x' = 0
      · rw [hx0]; exact Real.rpow_nonneg dist_nonneg κ
      have hx_pos : 0 < dist x x' := lt_of_le_of_ne dist_nonneg (Ne.symm hx0)
      have hne : x ≠ x' := dist_pos.mp hx_pos
      have hfx_pos : 0 < dist (f x) (f x') := dist_pos.mpr (hf_inj.ne hne)
      have hx_one : dist x x' < 1 := hx_lt.trans_le ((min_le_right _ _).trans (by norm_num))
      have hlog_neg : Real.log (dist x x') < 0 := Real.log_neg hx_pos hx_one
      have hdiv_le := (hbd x x' hx_pos (hx_lt.trans_le (min_le_left _ _))).2
      have hmul_le : β * Real.log (dist x x') ≤ Real.log (dist (f x) (f x')) :=
        (div_le_iff_of_neg hlog_neg).mp hdiv_le
      have hlog_x : Real.log (dist x x') ≤ κ * Real.log (dist (f x) (f x')) := by
        calc Real.log (dist x x') = κ * (β * Real.log (dist x x')) := by
              rw [← mul_assoc]; simp [β, hκ0.ne']
          _ ≤ κ * Real.log (dist (f x) (f x')) := mul_le_mul_of_nonneg_left hmul_le hκ0.le
      rw [← Real.log_rpow hfx_pos κ] at hlog_x
      exact (Real.log_le_log_iff hx_pos (Real.rpow_pos_of_pos hfx_pos κ)).mp hlog_x
    let K : Set (X' × X') := {p : X' × X' | ε₀ ≤ dist p.1 p.2}
    have hK_closed : IsClosed K := isClosed_le continuous_const (continuous_fst.dist continuous_snd)
    have hK_compact : IsCompact K := hK_closed.isCompact
    rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
    · refine ⟨1, zero_lt_one, fun x x' _ ↦ hlocal x x' ?_⟩
      by_contra hge
      rw [not_lt] at hge
      have hmem : (x, x') ∈ K := hge
      rw [hK_empty] at hmem
      exact hmem
    · have hcont : ContinuousOn (fun p : X' × X' ↦ dist (f p.1) (f p.2)) K :=
        ((hf_ql.continuous.comp continuous_fst).dist
          (hf_ql.continuous.comp continuous_snd)).continuousOn
      obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hK_compact.exists_isMinOn hK_ne hcont
      have hp₀_ne : p₀.1 ≠ p₀.2 := by
        intro heq
        have hmem : ε₀ ≤ dist p₀.1 p₀.2 := hp₀_mem
        rw [heq, dist_self] at hmem
        exact hε₀.not_ge hmem
      let δ₀ : ℝ := dist (f p₀.1) (f p₀.2)
      have hδ₀ : 0 < δ₀ := dist_pos.mpr (hf_inj.ne hp₀_ne)
      refine ⟨δ₀, hδ₀, fun x x' hlt ↦ hlocal x x' ?_⟩
      by_contra hge
      rw [not_lt] at hge
      have hmin := hp₀_min (show (x, x') ∈ K from hge)
      exact hlt.not_ge hmin

end QuasiLipschitzDefs

/-! ### Quasi-Lipschitz Invariance of Scales -/

section ScaleInvariance

private lemma limsup_comp_le {α β γ : Type*} [CompleteLattice γ] {f₁ : Filter α}
    {f₂ : Filter β} {g : α → β} (hg : Filter.Tendsto g f₁ f₂) (u : β → γ) :
    limsup (u ∘ g) f₁ ≤ limsup u f₂ := by
  rw [limsup_eq, limsup_eq]
  exact sInf_le_sInf fun b (hb : ∀ᶠ y in f₂, u y ≤ b) ↦ hg hb

private lemma liminf_le_liminf_comp {α β γ : Type*} [CompleteLattice γ] {f₁ : Filter α}
    {f₂ : Filter β} {g : α → β} (hg : Filter.Tendsto g f₁ f₂) (u : β → γ) :
    liminf u f₂ ≤ liminf (u ∘ g) f₁ := by
  rw [liminf_eq, liminf_eq]
  exact sSup_le_sSup fun b (hb : ∀ᶠ y in f₂, b ≤ u y) ↦ hg hb

private lemma tendsto_rpow_nhdsGT_zero {κ : ℝ} (hκ : 0 < κ) :
    Filter.Tendsto (fun ε : ℝ ↦ ε ^ κ) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h0 : Filter.Tendsto (fun ε : ℝ ↦ ε ^ κ) (𝓝 0) (𝓝 ((0 : ℝ) ^ κ)) :=
      (Real.continuous_rpow_const hκ.le).tendsto 0
    rw [Real.zero_rpow hκ.ne'] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact Real.rpow_pos_of_pos hε κ

/-- **Quasi-Lipschitz Hausdorff comparison**: if $f : X \to Y$ is quasi-Lipschitz, `scl` is a
scaling, and $0 < \alpha < \beta$, then
$\mathcal{H}^{\mathrm{scl}_\beta}(f(S)) \le \mathcal{H}^{\mathrm{scl}_\alpha}(S)$. -/
theorem IsQuasiLipschitz.ballHausdorffOuterMeasure_image_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : IsQuasiLipschitz f) {scl : ℝ → ℝ → ℝ}
    (hscl : MeasureTheory.IsScaling scl) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (S : Set X) :
    MeasureTheory.ballHausdorffOuterMeasure (scl β) (f '' S) ≤
      MeasureTheory.ballHausdorffOuterMeasure (scl α) S := by
  obtain ⟨κ, hκ0, hκ1, htend⟩ := hscl.exists_rpow_tendsto_div_zero hα hαβ
  obtain ⟨ε₁, hε₁, hbd⟩ := hf κ hκ0 hκ1
  obtain ⟨ε₂, hε₂, hrat⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  let ε₀ : ℝ := min ε₁ ε₂
  have hε₀ : 0 < ε₀ := lt_min hε₁ hε₂
  have hpre : ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      MeasureTheory.ballHausdorffPreMeasure (ε ^ κ) (scl β) (f '' S) ≤
        MeasureTheory.ballHausdorffPreMeasure ε (scl α) S := fun ε _ hε_lt ↦ by
    rw [MeasureTheory.ballHausdorffPreMeasure_def, MeasureTheory.ballHausdorffPreMeasure_def]
    refine le_iInf₂ fun cov hcov ↦ ?_
    rw [isOpenBallCover_iff] at hcov
    let cov' : ℕ → Option (Y × ℝ) := fun n ↦
      Option.map (fun p : X × ℝ ↦ (f p.1, p.2 ^ κ)) (cov n)
    have hcov' : IsOpenBallCover (ε ^ κ) (f '' S) cov' := by
      rw [isOpenBallCover_iff]
      refine ⟨fun n y ρ hn ↦ ?_, fun y hy ↦ ?_⟩
      · cases hcn : cov n with
        | none => simp [cov', hcn] at hn
        | some p =>
          simp only [cov', hcn, Option.map_some, Option.some.injEq] at hn
          rcases Prod.ext_iff.mp hn with ⟨rfl, rfl⟩
          have hp := hcov.1 n p.1 p.2 hcn
          exact ⟨Real.rpow_pos_of_pos hp.1 κ,
            Real.rpow_le_rpow hp.1.le hp.2 hκ0.le⟩
      · obtain ⟨x, hxS, rfl⟩ := hy
        obtain ⟨n, hxn⟩ := mem_iUnion.mp (hcov.2 hxS)
        cases hcn : cov n with
        | none => simp [hcn] at hxn
        | some p =>
          simp only [hcn, Option.elim_some, Metric.mem_ball] at hxn
          have hp := hcov.1 n p.1 p.2 hcn
          have hp_lt_ε₁ : p.2 < ε₁ := (hp.2.trans_lt hε_lt).trans_le (min_le_left _ _)
          have hdist_lt : dist x p.1 < ε₁ := hxn.trans hp_lt_ε₁
          have hpow_lt : dist x p.1 ^ κ < p.2 ^ κ :=
            Real.rpow_lt_rpow dist_nonneg hxn hκ0
          refine mem_iUnion.mpr ⟨n, ?_⟩
          simp only [cov', hcn, Option.map_some, Option.elim_some, Metric.mem_ball]
          exact (hbd x p.1 hdist_lt).trans_lt hpow_lt
    refine (iInf₂_le (f := fun c (_ : IsOpenBallCover (ε ^ κ) (f '' S) c) ↦
      ∑' n, Option.elim (c n) 0 fun q ↦ ENNReal.ofReal (scl β q.2)) cov' hcov').trans ?_
    refine tsum_le_tsum fun n ↦ ?_
    cases hcn : cov n with
    | none => simp [cov', hcn]
    | some p =>
      simp only [cov', hcn, Option.map_some, Option.elim_some]
      have hp := hcov.1 n p.1 p.2 hcn
      have hp_lt_ε₂ : p.2 < ε₂ := (hp.2.trans_lt hε_lt).trans_le (min_le_right _ _)
      have hdiv_lt : scl β (p.2 ^ κ) / scl α p.2 < 1 := hrat ⟨hp.1, hp_lt_ε₂⟩
      have hα_pos : 0 < scl α p.2 := (hscl.isHausdorffFunction hα).pos hp.1
      exact ENNReal.ofReal_le_ofReal (((div_lt_one hα_pos).mp hdiv_lt).le)
  have htend_lhs : Filter.Tendsto
      (fun ε : ℝ ↦ MeasureTheory.ballHausdorffPreMeasure (ε ^ κ) (scl β) (f '' S))
      (𝓝[>] 0) (𝓝 (MeasureTheory.ballHausdorffOuterMeasure (scl β) (f '' S))) :=
    (MeasureTheory.tendsto_ballHausdorffPreMeasure (scl β) (f '' S)).comp
      (tendsto_rpow_nhdsGT_zero hκ0)
  exact le_of_tendsto_of_tendsto htend_lhs (MeasureTheory.tendsto_ballHausdorffPreMeasure (scl α) S)
    (Eventually.mono (Ioo_mem_nhdsGT hε₀) fun ε hε ↦ hpre ε hε.1 hε.2)

/-- **Quasi-Lipschitz Hausdorff scale monotonicity**: if $f : X \to Y$ is quasi-Lipschitz and
`scl` is a scaling, then $\mathrm{Scl}_H(f(S)) \le \mathrm{Scl}_H(S)$. -/
theorem IsQuasiLipschitz.hausdorffScale_image_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : IsQuasiLipschitz f) {scl : ℝ → ℝ → ℝ}
    (hscl : MeasureTheory.IsScaling scl) (S : Set X) :
    hausdorffScale scl (f '' S) ≤ hausdorffScale scl S := by
  rw [hausdorffScale_eq_iInf hscl, hausdorffScale_eq_iInf hscl]
  refine le_iInf₂ fun α hα ↦ le_iInf fun hS0 ↦ ?_
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  let β : ℝ := α + (δ : ℝ)
  have hαβ : α < β := lt_add_of_pos_right α (NNReal.coe_pos.mpr hδ)
  have hβ_pos : 0 < β := hα.trans hαβ
  have hf0 : MeasureTheory.ballHausdorffOuterMeasure (scl β) (f '' S) = 0 :=
    le_antisymm ((hf.ballHausdorffOuterMeasure_image_le hscl hα hαβ S).trans_eq hS0) zero_le
  refine (iInf₂_le_of_le β hβ_pos (iInf_le_of_le hf0 le_rfl)).trans ?_
  rw [ENNReal.ofReal_add hα.le δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- **Quasi-Lipschitz packing comparison**: if $f : X \to Y$ is quasi-Lipschitz, `scl` is a
scaling, and $0 < \alpha < \beta$, then
$\mathcal{P}^{\mathrm{scl}_\beta}(f(S)) \le \mathcal{P}^{\mathrm{scl}_\alpha}(S)$. -/
theorem IsQuasiLipschitz.ballPackingOuterMeasure_image_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : IsQuasiLipschitz f) {scl : ℝ → ℝ → ℝ}
    (hscl : MeasureTheory.IsScaling scl) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (S : Set X) :
    MeasureTheory.ballPackingOuterMeasure (scl β) (f '' S) ≤
      MeasureTheory.ballPackingOuterMeasure (scl α) S := by
  classical
  obtain ⟨κ, hκ0, hκ1, htend⟩ := hscl.exists_rpow_tendsto_div_zero hα hαβ
  obtain ⟨ε₁, hε₁, hbd⟩ := hf κ hκ0 hκ1
  obtain ⟨ε₂, hε₂, hrat⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  let ε₀ : ℝ := min (min ε₁ ε₂) (1 / 2)
  have hε₀ : 0 < ε₀ := lt_min (lt_min hε₁ hε₂) (by norm_num)
  have hpre : ∀ E : Set X,
      MeasureTheory.ballPackingPreMeasure (scl β) (f '' E) ≤
        MeasureTheory.ballPackingPreMeasure (scl α) E := fun E ↦ by
    rw [MeasureTheory.ballPackingPreMeasure_def (scl α)]
    refine le_iInf₂ fun δ hδ ↦ ?_
    let rmax : ℝ := min δ ε₀
    have hrmax : 0 < rmax := lt_min hδ hε₀
    let ε_bound : ℝ := min (rmax ^ κ) 1
    have hε_bound : 0 < ε_bound := lt_min (Real.rpow_pos_of_pos hrmax κ) zero_lt_one
    have hpack_eps : ∀ ε : ℝ, 0 < ε → ε < ε_bound →
        MeasureTheory.ballPackingPreMeasureAux ε (scl β) (f '' E) ≤
          MeasureTheory.ballPackingPreMeasureAux δ (scl α) E := fun ε _ hε_lt ↦ by
      rw [MeasureTheory.ballPackingPreMeasureAux_def]
      refine iSup₂_le fun p hp ↦ ?_
      rw [isOpenBallPacking_iff] at hp
      have h_ex : ∀ n : ℕ, ∃ o : Option (X × ℝ),
          (p n = none → o = none) ∧
          ∀ q : Y × ℝ, p n = some q →
            ∃ x ∈ E, f x = q.1 ∧ o = some (x, q.2 ^ (1 / κ)) := fun n ↦ by
        cases hpn : p n with
        | none => exact ⟨none, fun _ ↦ rfl, fun q hq ↦ by simp at hq⟩
        | some q =>
          obtain ⟨x, hxE, hfx⟩ := (hp.1 n q.1 q.2 hpn).1
          refine ⟨some (x, q.2 ^ (1 / κ)), fun h ↦ by simp at h, fun q' hq' ↦ ?_⟩
          simp only [Option.some.injEq] at hq'
          subst hq'
          exact ⟨x, hxE, hfx, rfl⟩
      choose p' hp'none hp'some using h_ex
      have hp' : IsOpenBallPacking δ E p' := by
        rw [isOpenBallPacking_iff]
        refine ⟨fun n x ρ hn ↦ ?_, fun i j hij ↦ ?_⟩
        · cases hpn : p n with
          | none => simp [hp'none n hpn] at hn
          | some q =>
            obtain ⟨x₀, hx₀E, _, hp'n⟩ := hp'some n q hpn
            rw [hp'n, Option.some.injEq] at hn
            rcases Prod.ext_iff.mp hn with ⟨rfl, rfl⟩
            have hq := hp.1 n q.1 q.2 hpn
            have hq_lt_rmax : q.2 < rmax ^ κ :=
              (hq.2.2.trans_lt hε_lt).trans_le (min_le_left _ _)
            have hpow_lt : q.2 ^ (1 / κ) < (rmax ^ κ) ^ (1 / κ) :=
              Real.rpow_lt_rpow hq.2.1.le hq_lt_rmax (one_div_pos.mpr hκ0)
            rw [← Real.rpow_mul hrmax.le, mul_one_div_cancel hκ0.ne', Real.rpow_one] at hpow_lt
            exact ⟨hx₀E, Real.rpow_pos_of_pos hq.2.1 _, hpow_lt.le.trans (min_le_left _ _)⟩
        · cases hip : p i with
          | none => simp [hp'none i hip]
          | some qi =>
            cases hjp : p j with
            | none => simp [hp'none j hjp]
            | some qj =>
              obtain ⟨xi, _, hxi_eq, hp'i⟩ := hp'some i qi hip
              obtain ⟨xj, _, hxj_eq, hp'j⟩ := hp'some j qj hjp
              simp only [hp'i, hp'j, Option.elim_some]
              refine disjoint_left.mpr fun z hzi hzj ↦ ?_
              rw [Metric.mem_ball] at hzi hzj
              have hqi := hp.1 i qi.1 qi.2 hip
              have hqj := hp.1 j qj.1 qj.2 hjp
              have hri_lt : qi.2 ^ (1 / κ) < rmax := by
                have hq_lt_rmax : qi.2 < rmax ^ κ :=
                  (hqi.2.2.trans_lt hε_lt).trans_le (min_le_left _ _)
                have hp_lt := Real.rpow_lt_rpow hqi.2.1.le hq_lt_rmax (one_div_pos.mpr hκ0)
                rwa [← Real.rpow_mul hrmax.le, mul_one_div_cancel hκ0.ne', Real.rpow_one] at hp_lt
              have hrj_lt : qj.2 ^ (1 / κ) < rmax := by
                have hq_lt_rmax : qj.2 < rmax ^ κ :=
                  (hqj.2.2.trans_lt hε_lt).trans_le (min_le_left _ _)
                have hp_lt := Real.rpow_lt_rpow hqj.2.1.le hq_lt_rmax (one_div_pos.mpr hκ0)
                rwa [← Real.rpow_mul hrmax.le, mul_one_div_cancel hκ0.ne', Real.rpow_one] at hp_lt
              have hzi_ε₁ : dist z xi < ε₁ :=
                (hzi.trans hri_lt).trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans
                  (min_le_left _ _)))
              have hzj_ε₁ : dist z xj < ε₁ :=
                (hzj.trans hrj_lt).trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans
                  (min_le_left _ _)))
              have hfzi : dist (f z) qi.1 < qi.2 := by
                rw [← hxi_eq]
                have h1 := hbd z xi hzi_ε₁
                have hpow : dist z xi ^ κ < (qi.2 ^ (1 / κ)) ^ κ :=
                  Real.rpow_lt_rpow dist_nonneg hzi hκ0
                rw [← Real.rpow_mul hqi.2.1.le, one_div_mul_cancel hκ0.ne', Real.rpow_one] at hpow
                exact h1.trans_lt hpow
              have hfzj : dist (f z) qj.1 < qj.2 := by
                rw [← hxj_eq]
                have h1 := hbd z xj hzj_ε₁
                have hpow : dist z xj ^ κ < (qj.2 ^ (1 / κ)) ^ κ :=
                  Real.rpow_lt_rpow dist_nonneg hzj hκ0
                rw [← Real.rpow_mul hqj.2.1.le, one_div_mul_cancel hκ0.ne', Real.rpow_one] at hpow
                exact h1.trans_lt hpow
              have hdisj := hp.2 hij
              simp only [hip, hjp, Option.elim_some] at hdisj
              exact disjoint_left.mp hdisj hfzi hfzj
      refine (tsum_le_tsum fun n ↦ ?_).trans
        (MeasureTheory.le_ballPackingPreMeasureAux_of_isOpenBallPacking (ϕ := scl α) hp')
      cases hpn : p n with
      | none => simp [hp'none n hpn]
      | some q =>
        obtain ⟨x, _, _, hp'n⟩ := hp'some n q hpn
        simp only [hp'n, Option.elim_some]
        have hq := hp.1 n q.1 q.2 hpn
        let ρ : ℝ := q.2 ^ (1 / κ)
        have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hq.2.1 _
        have hρ_lt : ρ < ε₂ := by
          have hq_lt : q.2 < rmax ^ κ := (hq.2.2.trans_lt hε_lt).trans_le (min_le_left _ _)
          have h1 := Real.rpow_lt_rpow hq.2.1.le hq_lt (one_div_pos.mpr hκ0)
          rw [← Real.rpow_mul hrmax.le, mul_one_div_cancel hκ0.ne', Real.rpow_one] at h1
          exact h1.trans_le
            ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
        have hpow_eq : ρ ^ κ = q.2 := by
          dsimp [ρ]
          rw [← Real.rpow_mul hq.2.1.le, one_div_mul_cancel hκ0.ne', Real.rpow_one]
        have hdiv_lt : scl β (ρ ^ κ) / scl α ρ < 1 := hrat ⟨hρ_pos, hρ_lt⟩
        rw [hpow_eq] at hdiv_lt
        have hα_pos : 0 < scl α ρ := (hscl.isHausdorffFunction hα).pos hρ_pos
        exact ENNReal.ofReal_le_ofReal (((div_lt_one hα_pos).mp hdiv_lt).le)
    exact le_of_tendsto (MeasureTheory.tendsto_ballPackingPreMeasureAux (scl β) (f '' E))
      (Eventually.mono (Ioo_mem_nhdsGT hε_bound) fun ε hε ↦ hpack_eps ε hε.1 hε.2)
  rw [MeasureTheory.ballPackingOuterMeasure_apply, MeasureTheory.ballPackingOuterMeasure_apply]
  refine le_iInf₂ fun t ht ↦ ?_
  have ht_img : f '' S ⊆ ⋃ n, f '' t n := by
    rintro _ ⟨x, hxS, rfl⟩
    obtain ⟨n, hxn⟩ := mem_iUnion.mp (ht hxS)
    exact mem_iUnion.mpr ⟨n, x, hxn, rfl⟩
  exact (iInf₂_le (fun n ↦ f '' t n) ht_img).trans (tsum_le_tsum fun n ↦ hpre (t n))

/-- **Quasi-Lipschitz packing scale monotonicity**: if $f : X \to Y$ is quasi-Lipschitz and
`scl` is a scaling, then $\mathrm{Scl}_P(f(S)) \le \mathrm{Scl}_P(S)$. -/
theorem IsQuasiLipschitz.packingScale_image_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : IsQuasiLipschitz f) {scl : ℝ → ℝ → ℝ}
    (hscl : MeasureTheory.IsScaling scl) (S : Set X) :
    packingScale scl (f '' S) ≤ packingScale scl S := by
  rw [packingScale_eq_iInf hscl, packingScale_eq_iInf hscl]
  refine le_iInf₂ fun α hα ↦ le_iInf fun hS0 ↦ ?_
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  let β : ℝ := α + (δ : ℝ)
  have hαβ : α < β := lt_add_of_pos_right α (NNReal.coe_pos.mpr hδ)
  have hβ_pos : 0 < β := hα.trans hαβ
  have hf0 : MeasureTheory.ballPackingOuterMeasure (scl β) (f '' S) = 0 :=
    le_antisymm ((hf.ballPackingOuterMeasure_image_le hscl hα hαβ S).trans_eq hS0) zero_le
  refine (iInf₂_le_of_le β hβ_pos (iInf_le_of_le hf0 le_rfl)).trans ?_
  rw [ENNReal.ofReal_add hα.le δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- **Quasi-Lipschitz density comparison**: if $f : X \to Y$ is quasi-Lipschitz, `scl` is a
scaling, $0 < \alpha < \beta$, and $\mu$ is a measure on $X$, then
$\overline{D}_\mu^{\mathrm{scl}_\alpha}(x) \le \overline{D}_{f_*\mu}^{\mathrm{scl}_\beta}(f(x))$
and $\underline{D}_\mu^{\mathrm{scl}_\alpha}(x) \le
\underline{D}_{f_*\mu}^{\mathrm{scl}_\beta}(f(x))$. -/
theorem IsQuasiLipschitz.gaugeDensity_le_map {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : X → Y} (hf : IsQuasiLipschitz f) (hf_meas : Measurable f)
    {scl : ℝ → ℝ → ℝ} (hscl : MeasureTheory.IsScaling scl)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (μ : Measure X) (x : X) :
    MeasureTheory.upperGaugeDensity μ (scl α) x ≤
        MeasureTheory.upperGaugeDensity (μ.map f) (scl β) (f x) ∧
      MeasureTheory.lowerGaugeDensity μ (scl α) x ≤
        MeasureTheory.lowerGaugeDensity (μ.map f) (scl β) (f x) := by
  obtain ⟨κ, hκ0, hκ1, htend⟩ := hscl.exists_rpow_tendsto_div_zero hα hαβ
  obtain ⟨ε₁, hε₁, hbd⟩ := hf κ hκ0 hκ1
  obtain ⟨ε₂, hε₂, hrat⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  let ε₀ : ℝ := min ε₁ ε₂
  have hε₀ : 0 < ε₀ := lt_min hε₁ hε₂
  have hpt : ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      μ (Metric.ball x ε) / ENNReal.ofReal (scl α ε) ≤
        (μ.map f) (Metric.ball (f x) (ε ^ κ)) / ENNReal.ofReal (scl β (ε ^ κ)) :=
    fun ε hε hε_lt ↦ by
      have hsub : Metric.ball x ε ⊆ f ⁻¹' Metric.ball (f x) (ε ^ κ) := fun z hz ↦ by
        rw [mem_preimage, Metric.mem_ball]
        rw [Metric.mem_ball] at hz
        have hdist_lt : dist z x < ε₁ := (hz.trans hε_lt).trans_le (min_le_left _ _)
        have hpow : dist z x ^ κ < ε ^ κ := Real.rpow_lt_rpow dist_nonneg hz hκ0
        exact (hbd z x hdist_lt).trans_lt hpow
      have hμ_le : μ (Metric.ball x ε) ≤ (μ.map f) (Metric.ball (f x) (ε ^ κ)) := by
        rw [Measure.map_apply hf_meas Metric.isOpen_ball.measurableSet]
        exact measure_mono hsub
      have hscl_le : ENNReal.ofReal (scl β (ε ^ κ)) ≤ ENNReal.ofReal (scl α ε) := by
        have hdiv_lt : scl β (ε ^ κ) / scl α ε < 1 :=
          hrat ⟨hε, hε_lt.trans_le (min_le_right _ _)⟩
        exact ENNReal.ofReal_le_ofReal
          (((div_lt_one ((hscl.isHausdorffFunction hα).pos hε)).mp hdiv_lt).le)
      exact ENNReal.div_le_div hμ_le hscl_le
  have hupp : MeasureTheory.upperGaugeDensity μ (scl α) x ≤
      MeasureTheory.upperGaugeDensity (μ.map f) (scl β) (f x) := by
    rw [MeasureTheory.upperGaugeDensity_def, MeasureTheory.upperGaugeDensity_def]
    have h1 : limsup (fun ε : ℝ ↦ μ (Metric.ball x ε) / ENNReal.ofReal (scl α ε))
        (𝓝[>] 0) ≤
        limsup (fun ε : ℝ ↦
          (μ.map f) (Metric.ball (f x) (ε ^ κ)) / ENNReal.ofReal (scl β (ε ^ κ)))
          (𝓝[>] 0) :=
      limsup_le_limsup (Eventually.mono (Ioo_mem_nhdsGT hε₀) fun ε hε ↦ hpt ε hε.1 hε.2)
        (by isBoundedDefault) (by isBoundedDefault)
    exact h1.trans (limsup_comp_le (tendsto_rpow_nhdsGT_zero hκ0)
      (fun r : ℝ ↦ (μ.map f) (Metric.ball (f x) r) / ENNReal.ofReal (scl β r)))
  have hlow : MeasureTheory.lowerGaugeDensity μ (scl α) x ≤
      MeasureTheory.lowerGaugeDensity (μ.map f) (scl β) (f x) := by
    rw [MeasureTheory.lowerGaugeDensity_def, MeasureTheory.lowerGaugeDensity_def]
    let ε₀' : ℝ := ε₀ ^ κ
    have hε₀' : 0 < ε₀' := Real.rpow_pos_of_pos hε₀ κ
    have hpt' : ∀ r : ℝ, 0 < r → r < ε₀' →
        μ (Metric.ball x (r ^ (1 / κ))) / ENNReal.ofReal (scl α (r ^ (1 / κ))) ≤
          (μ.map f) (Metric.ball (f x) r) / ENNReal.ofReal (scl β r) := fun r hr hr_lt ↦ by
      have hrκ_pos : 0 < r ^ (1 / κ) := Real.rpow_pos_of_pos hr _
      have hrκ_lt : r ^ (1 / κ) < ε₀ := by
        have h1 : r ^ (1 / κ) < (ε₀ ^ κ) ^ (1 / κ) :=
          Real.rpow_lt_rpow hr.le hr_lt (one_div_pos.mpr hκ0)
        rwa [← Real.rpow_mul hε₀.le, mul_one_div_cancel hκ0.ne', Real.rpow_one] at h1
      have hpow : (r ^ (1 / κ)) ^ κ = r := by
        rw [← Real.rpow_mul hr.le, one_div_mul_cancel hκ0.ne', Real.rpow_one]
      have hpt1 := hpt (r ^ (1 / κ)) hrκ_pos hrκ_lt
      rwa [hpow] at hpt1
    have h1 := liminf_le_liminf_comp (tendsto_rpow_nhdsGT_zero (one_div_pos.mpr hκ0))
      (fun r : ℝ ↦ μ (Metric.ball x r) / ENNReal.ofReal (scl α r))
    have h2 : liminf (fun r : ℝ ↦
          μ (Metric.ball x (r ^ (1 / κ))) / ENNReal.ofReal (scl α (r ^ (1 / κ)))) (𝓝[>] 0) ≤
        liminf (fun r : ℝ ↦
          (μ.map f) (Metric.ball (f x) r) / ENNReal.ofReal (scl β r)) (𝓝[>] 0) :=
      liminf_le_liminf (Eventually.mono (Ioo_mem_nhdsGT hε₀') fun r hr ↦ hpt' r hr.1 hr.2)
        (by isBoundedDefault) (by isBoundedDefault)
    exact h1.trans h2
  exact ⟨hupp, hlow⟩

/-- **Quasi-Lipschitz lower local scale monotonicity**:
$\underline{\mathrm{Scl}}_{\mathrm{loc}}(f_*\mu)(f(x)) \le
\underline{\mathrm{Scl}}_{\mathrm{loc}}\,\mu(x)$. -/
theorem IsQuasiLipschitz.lowerLocalScale_map_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : X → Y} (hf : IsQuasiLipschitz f) (hf_meas : Measurable f)
    {scl : ℝ → ℝ → ℝ} (hscl : MeasureTheory.IsScaling scl) (μ : Measure X)
    (x : X) :
    MeasureTheory.lowerLocalScale (μ.map f) scl (f x) ≤
      MeasureTheory.lowerLocalScale μ scl x := by
  rw [MeasureTheory.lowerLocalScale_def, MeasureTheory.lowerLocalScale_def]
  refine iSup₂_le fun β _ ↦ iSup_le fun hupp ↦ ?_
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  by_cases hβδ : β ≤ (δ : ℝ)
  · have : ENNReal.ofReal β ≤ ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_le_ofReal hβδ
    simpa using this.trans le_add_self
  push Not at hβδ
  let α : ℝ := β - (δ : ℝ)
  have hα_pos : 0 < α := sub_pos.mpr hβδ
  have hαβ : α < β := sub_lt_self β (NNReal.coe_pos.mpr hδ)
  have hle := (hf.gaugeDensity_le_map hf_meas hscl hα_pos hαβ μ x).1
  have hα0 : MeasureTheory.upperGaugeDensity μ (scl α) x = 0 :=
    le_antisymm (hle.trans_eq hupp) zero_le
  have hsup_le : ENNReal.ofReal α ≤
      ⨆ (γ : ℝ) (_ : 0 < γ) (_ : MeasureTheory.upperGaugeDensity μ (scl γ) x = 0),
        ENNReal.ofReal γ := le_iSup₂_of_le α hα_pos (le_iSup_of_le hα0 le_rfl)
  calc ENNReal.ofReal β = ENNReal.ofReal α + ENNReal.ofReal (δ : ℝ) := by
        rw [← ENNReal.ofReal_add hα_pos.le δ.coe_nonneg, sub_add_cancel]
    _ ≤ (⨆ (γ : ℝ) (_ : 0 < γ) (_ : MeasureTheory.upperGaugeDensity μ (scl γ) x = 0),
          ENNReal.ofReal γ) + δ := by gcongr; simp

/-- **Quasi-Lipschitz upper local scale monotonicity**:
$\overline{\mathrm{Scl}}_{\mathrm{loc}}(f_*\mu)(f(x)) \le
\overline{\mathrm{Scl}}_{\mathrm{loc}}\,\mu(x)$. -/
theorem IsQuasiLipschitz.upperLocalScale_map_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : X → Y} (hf : IsQuasiLipschitz f) (hf_meas : Measurable f)
    {scl : ℝ → ℝ → ℝ} (hscl : MeasureTheory.IsScaling scl) (μ : Measure X)
    (x : X) :
    MeasureTheory.upperLocalScale (μ.map f) scl (f x) ≤
      MeasureTheory.upperLocalScale μ scl x := by
  rw [MeasureTheory.upperLocalScale_def, MeasureTheory.upperLocalScale_def]
  refine le_iInf₂ fun α hα ↦ le_iInf fun hlow ↦ ?_
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  let β : ℝ := α + (δ : ℝ)
  have hαβ : α < β := lt_add_of_pos_right α (NNReal.coe_pos.mpr hδ)
  have hβ_pos : 0 < β := hα.trans hαβ
  have hle := (hf.gaugeDensity_le_map hf_meas hscl hα hαβ μ x).2
  have hβ_top : MeasureTheory.lowerGaugeDensity (μ.map f) (scl β) (f x) = ⊤ :=
    top_unique (hlow ▸ hle)
  refine (iInf₂_le_of_le β hβ_pos (iInf_le_of_le hβ_top le_rfl)).trans ?_
  rw [ENNReal.ofReal_add hα.le δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]

private lemma ballHausdorffOuterMeasure_subtype_le {Y : Type*} [PseudoMetricSpace Y]
    {S : Set Y} {scl : ℝ → ℝ → ℝ} (hscl : MeasureTheory.IsScaling scl)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (A : Set S) :
    MeasureTheory.ballHausdorffOuterMeasure (scl β) A ≤
      MeasureTheory.ballHausdorffOuterMeasure (scl α) (Subtype.val '' A) := by
  classical
  obtain ⟨ε₀, hε₀, hrat⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hscl.tendsto_mul_div_zero hα hαβ zero_lt_two).eventually (gt_mem_nhds zero_lt_one))
  have hpre : ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      MeasureTheory.ballHausdorffPreMeasure (2 * ε) (scl β) A ≤
        MeasureTheory.ballHausdorffPreMeasure ε (scl α) (Subtype.val '' A) := fun ε _ hε_lt ↦ by
    rw [MeasureTheory.ballHausdorffPreMeasure_def, MeasureTheory.ballHausdorffPreMeasure_def]
    refine le_iInf₂ fun cov hcov ↦ ?_
    rw [isOpenBallCover_iff] at hcov
    have h_ex : ∀ n : ℕ, ∃ o : Option (S × ℝ),
        (cov n = none → o = none) ∧
        ∀ p : Y × ℝ, cov n = some p →
          ((Metric.ball p.1 p.2 ∩ (Subtype.val '' A)).Nonempty →
            ∃ a ∈ A, (a : Y) ∈ Metric.ball p.1 p.2 ∧ o = some (a, 2 * p.2)) ∧
          (¬ (Metric.ball p.1 p.2 ∩ (Subtype.val '' A)).Nonempty → o = none) := fun n ↦ by
      cases hcn : cov n with
      | none => exact ⟨none, fun _ ↦ rfl, fun p hp ↦ by simp at hp⟩
      | some p =>
        by_cases hne : (Metric.ball p.1 p.2 ∩ (Subtype.val '' A)).Nonempty
        · obtain ⟨_, hball, a, haA, rfl⟩ := id hne
          refine ⟨some (a, 2 * p.2), fun h ↦ by simp at h, fun p' hp' ↦ ?_⟩
          simp only [Option.some.injEq] at hp'
          subst hp'
          exact ⟨fun _ ↦ ⟨a, haA, hball, rfl⟩, fun hnot ↦ absurd hne hnot⟩
        · refine ⟨none, fun h ↦ by simp at h, fun p' hp' ↦ ?_⟩
          simp only [Option.some.injEq] at hp'
          subst hp'
          exact ⟨fun h ↦ absurd h hne, fun _ ↦ rfl⟩
    choose cov' hcov'_none hcov'_some using h_ex
    have hcov' : IsOpenBallCover (2 * ε) A cov' := by
      rw [isOpenBallCover_iff]
      refine ⟨fun n a ρ hn ↦ ?_, fun a haA ↦ ?_⟩
      · cases hcn : cov n with
        | none => simp [hcov'_none n hcn] at hn
        | some p =>
          by_cases hne : (Metric.ball p.1 p.2 ∩ (Subtype.val '' A)).Nonempty
          · obtain ⟨a₀, _, _, hco⟩ := (hcov'_some n p hcn).1 hne
            rw [hco, Option.some.injEq] at hn
            rcases Prod.ext_iff.mp hn with ⟨_, rfl⟩
            have hp := hcov.1 n p.1 p.2 hcn
            exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
          · simp [(hcov'_some n p hcn).2 hne] at hn
      · obtain ⟨n, hna⟩ := mem_iUnion.mp (hcov.2 (mem_image_of_mem Subtype.val haA))
        cases hcn : cov n with
        | none => simp [hcn] at hna
        | some p =>
          simp only [hcn, Option.elim_some] at hna
          have hne : (Metric.ball p.1 p.2 ∩ (Subtype.val '' A)).Nonempty :=
            ⟨(a : Y), hna, mem_image_of_mem Subtype.val haA⟩
          obtain ⟨a₀, _, ha₀_ball, hco⟩ := (hcov'_some n p hcn).1 hne
          refine mem_iUnion.mpr ⟨n, ?_⟩
          simp only [hco, Option.elim_some, Metric.mem_ball]
          rw [Metric.mem_ball] at hna ha₀_ball
          change dist (a : Y) (a₀ : Y) < 2 * p.2
          exact (dist_triangle (a : Y) p.1 (a₀ : Y)).trans_lt
            (by rw [dist_comm (a₀ : Y) p.1] at ha₀_ball; linarith)
    refine (iInf₂_le (f := fun c (_ : IsOpenBallCover (2 * ε) A c) ↦
      ∑' n, Option.elim (c n) 0 fun q ↦ ENNReal.ofReal (scl β q.2)) cov' hcov').trans ?_
    refine tsum_le_tsum fun n ↦ ?_
    cases hcn : cov n with
    | none => simp [hcov'_none n hcn]
    | some p =>
      by_cases hne : (Metric.ball p.1 p.2 ∩ (Subtype.val '' A)).Nonempty
      · obtain ⟨_, _, _, hco⟩ := (hcov'_some n p hcn).1 hne
        simp only [hco, Option.elim_some]
        have hp := hcov.1 n p.1 p.2 hcn
        have hdiv_lt : scl β (2 * p.2) / scl α p.2 < 1 := hrat ⟨hp.1, hp.2.trans_lt hε_lt⟩
        have hα_pos : 0 < scl α p.2 := (hscl.isHausdorffFunction hα).pos hp.1
        exact ENNReal.ofReal_le_ofReal (((div_lt_one hα_pos).mp hdiv_lt).le)
      · simp [(hcov'_some n p hcn).2 hne]
  have htwo_tend : Filter.Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Filter.Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝 0) (𝓝 (2 * 0)) :=
        continuous_const.mul continuous_id |>.tendsto 0
      rw [mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using mul_pos zero_lt_two hε
  have htend_lhs : Filter.Tendsto
      (fun ε : ℝ ↦ MeasureTheory.ballHausdorffPreMeasure (2 * ε) (scl β) A)
      (𝓝[>] 0) (𝓝 (MeasureTheory.ballHausdorffOuterMeasure (scl β) A)) :=
    (MeasureTheory.tendsto_ballHausdorffPreMeasure (scl β) A).comp htwo_tend
  exact le_of_tendsto_of_tendsto htend_lhs
    (MeasureTheory.tendsto_ballHausdorffPreMeasure (scl α) (Subtype.val '' A))
    (Eventually.mono (Ioo_mem_nhdsGT hε₀) fun ε hε ↦ hpre ε hε.1 hε.2)

private lemma ballPackingOuterMeasure_subtype_le {Y : Type*} [PseudoMetricSpace Y]
    {S : Set Y} {scl : ℝ → ℝ → ℝ} (hscl : MeasureTheory.IsScaling scl)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (A : Set S) :
    MeasureTheory.ballPackingOuterMeasure (scl β) A ≤
      MeasureTheory.ballPackingOuterMeasure (scl α) (Subtype.val '' A) := by
  classical
  obtain ⟨ε₀, hε₀, hrat⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hscl.tendsto_div_mul_zero hα hαβ (c := 1 / 2) (by norm_num)).eventually
      (gt_mem_nhds zero_lt_one))
  have hpre : ∀ E : Set S,
      MeasureTheory.ballPackingPreMeasure (scl β) E ≤
        MeasureTheory.ballPackingPreMeasure (scl α) (Subtype.val '' E) := fun E ↦ by
    rw [MeasureTheory.ballPackingPreMeasure_def (scl α)]
    refine le_iInf₂ fun δ hδ ↦ ?_
    let ε_bound : ℝ := min (2 * δ) ε₀
    have hε_bound : 0 < ε_bound := lt_min (by positivity) hε₀
    have hpack_eps : ∀ ε : ℝ, 0 < ε → ε < ε_bound →
        MeasureTheory.ballPackingPreMeasureAux ε (scl β) E ≤
          MeasureTheory.ballPackingPreMeasureAux δ (scl α) (Subtype.val '' E) :=
      fun ε _ hε_lt ↦ by
        rw [MeasureTheory.ballPackingPreMeasureAux_def]
        refine iSup₂_le fun p hp ↦ ?_
        rw [isOpenBallPacking_iff] at hp
        let p' : ℕ → Option (Y × ℝ) := fun n ↦
          Option.map (fun q : S × ℝ ↦ ((q.1 : Y), q.2 / 2)) (p n)
        have hp' : IsOpenBallPacking δ (Subtype.val '' E) p' := by
          rw [isOpenBallPacking_iff]
          refine ⟨fun n y ρ hn ↦ ?_, fun i j hij ↦ ?_⟩
          · cases hpn : p n with
            | none => simp [p', hpn] at hn
            | some q =>
              simp only [p', hpn, Option.map_some, Option.some.injEq] at hn
              rcases Prod.ext_iff.mp hn with ⟨rfl, rfl⟩
              have hq := hp.1 n q.1 q.2 hpn
              have hq_le_2δ : q.2 / 2 ≤ δ := by
                have h1 : q.2 < 2 * δ := (hq.2.2.trans_lt hε_lt).trans_le (min_le_left _ _)
                linarith
              exact ⟨mem_image_of_mem Subtype.val hq.1, half_pos hq.2.1, hq_le_2δ⟩
          · cases hip : p i with
            | none => simp [p', hip]
            | some qi =>
              cases hjp : p j with
              | none => simp [p', hjp]
              | some qj =>
                simp only [p', hip, hjp, Option.map_some, Option.elim_some]
                refine disjoint_left.mpr fun z hzi hzj ↦ ?_
                rw [Metric.mem_ball] at hzi hzj
                have hdisj := hp.2 hij
                simp only [hip, hjp, Option.elim_some] at hdisj
                have hqi_not : qi.1 ∉ Metric.ball qj.1 qj.2 :=
                  disjoint_left.mp hdisj (Metric.mem_ball_self (hp.1 i qi.1 qi.2 hip).2.1)
                have hqj_not : qj.1 ∉ Metric.ball qi.1 qi.2 :=
                  disjoint_right.mp hdisj (Metric.mem_ball_self (hp.1 j qj.1 qj.2 hjp).2.1)
                rw [Metric.mem_ball, not_lt] at hqi_not hqj_not
                change qj.2 ≤ dist (qi.1 : Y) (qj.1 : Y) at hqi_not
                change qi.2 ≤ dist (qj.1 : Y) (qi.1 : Y) at hqj_not
                have htri := dist_triangle (qi.1 : Y) z (qj.1 : Y)
                rw [dist_comm (qi.1 : Y) z] at htri
                rw [dist_comm (qj.1 : Y) (qi.1 : Y)] at hqj_not
                linarith
        refine (tsum_le_tsum fun n ↦ ?_).trans
          (MeasureTheory.le_ballPackingPreMeasureAux_of_isOpenBallPacking (ϕ := scl α) hp')
        cases hpn : p n with
        | none => simp [p', hpn]
        | some q =>
          simp only [p', hpn, Option.map_some, Option.elim_some]
          have hq := hp.1 n q.1 q.2 hpn
          have hq_lt_ε₀ : q.2 < ε₀ := (hq.2.2.trans_lt hε_lt).trans_le (min_le_right _ _)
          have hdiv_lt : scl β q.2 / scl α ((1 / 2 : ℝ) * q.2) < 1 := hrat ⟨hq.2.1, hq_lt_ε₀⟩
          rw [one_div_mul_eq_div] at hdiv_lt
          have hα_pos : 0 < scl α (q.2 / 2) := (hscl.isHausdorffFunction hα).pos (half_pos hq.2.1)
          exact ENNReal.ofReal_le_ofReal (((div_lt_one hα_pos).mp hdiv_lt).le)
    exact le_of_tendsto (MeasureTheory.tendsto_ballPackingPreMeasureAux (scl β) E)
      (Eventually.mono (Ioo_mem_nhdsGT hε_bound) fun ε hε ↦ hpack_eps ε hε.1 hε.2)
  rw [MeasureTheory.ballPackingOuterMeasure_apply, MeasureTheory.ballPackingOuterMeasure_apply]
  refine le_iInf₂ fun t ht ↦ ?_
  let t' : ℕ → Set S := fun n ↦ Subtype.val ⁻¹' t n
  have ht' : A ⊆ ⋃ n, t' n := fun a haA ↦ by
    obtain ⟨n, hna⟩ := mem_iUnion.mp (ht (mem_image_of_mem Subtype.val haA))
    exact mem_iUnion.mpr ⟨n, hna⟩
  refine (iInf₂_le t' ht').trans (tsum_le_tsum fun n ↦ ?_)
  exact (hpre (t' n)).trans (MeasureTheory.ballPackingPreMeasure_mono (scl α)
    (Set.image_preimage_subset _ _))

/-- Intrinsic and ambient Hausdorff scales agree on subsets:
$\mathrm{Scl}_H(A \subseteq S) \le \mathrm{Scl}_H(\mathrm{val}(A) \subseteq Y)$. -/
theorem hausdorffScale_subtype_le {Y : Type*} [PseudoMetricSpace Y] {S : Set Y}
    {scl : ℝ → ℝ → ℝ} (hscl : MeasureTheory.IsScaling scl) (A : Set S) :
    hausdorffScale scl A ≤ hausdorffScale scl (Subtype.val '' A) := by
  rw [hausdorffScale_eq_iInf hscl, hausdorffScale_eq_iInf hscl]
  refine le_iInf₂ fun α hα ↦ le_iInf fun hA0 ↦ ?_
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  let β : ℝ := α + (δ : ℝ)
  have hαβ : α < β := lt_add_of_pos_right α (NNReal.coe_pos.mpr hδ)
  have hβ_pos : 0 < β := hα.trans hαβ
  have hB0 : MeasureTheory.ballHausdorffOuterMeasure (scl β) A = 0 :=
    le_antisymm ((ballHausdorffOuterMeasure_subtype_le hscl hα hαβ A).trans_eq hA0) zero_le
  refine (iInf₂_le_of_le β hβ_pos (iInf_le_of_le hB0 le_rfl)).trans ?_
  rw [ENNReal.ofReal_add hα.le δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- Intrinsic and ambient packing scales agree on subsets:
$\mathrm{Scl}_P(A \subseteq S) \le \mathrm{Scl}_P(\mathrm{val}(A) \subseteq Y)$. -/
theorem packingScale_subtype_le {Y : Type*} [PseudoMetricSpace Y] {S : Set Y}
    {scl : ℝ → ℝ → ℝ} (hscl : MeasureTheory.IsScaling scl) (A : Set S) :
    packingScale scl A ≤ packingScale scl (Subtype.val '' A) := by
  rw [packingScale_eq_iInf hscl, packingScale_eq_iInf hscl]
  refine le_iInf₂ fun α hα ↦ le_iInf fun hA0 ↦ ?_
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  let β : ℝ := α + (δ : ℝ)
  have hαβ : α < β := lt_add_of_pos_right α (NNReal.coe_pos.mpr hδ)
  have hβ_pos : 0 < β := hα.trans hαβ
  have hB0 : MeasureTheory.ballPackingOuterMeasure (scl β) A = 0 :=
    le_antisymm ((ballPackingOuterMeasure_subtype_le hscl hα hαβ A).trans_eq hA0) zero_le
  refine (iInf₂_le_of_le β hβ_pos (iInf_le_of_le hB0 le_rfl)).trans ?_
  rw [ENNReal.ofReal_add hα.le δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- **Quasi-Lipschitz embedding invariance of Hausdorff scale**:
$\mathrm{Scl}_H(f(S)) = \mathrm{Scl}_H(S)$ for any quasi-Lipschitz embedding $f : X \to Y$. -/
theorem IsQuasiLipschitzEmbedding.hausdorffScale_image {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : IsQuasiLipschitzEmbedding f) {scl : ℝ → ℝ → ℝ}
    (hscl : MeasureTheory.IsScaling scl) (S : Set X) :
    hausdorffScale scl (f '' S) = hausdorffScale scl S := by
  refine le_antisymm (hf.isQuasiLipschitz.hausdorffScale_image_le hscl S) ?_
  let g := (Equiv.ofInjective f hf.injective).symm
  let S_Y : Set (Set.range f) := Subtype.val ⁻¹' (f '' S)
  have hg_img : g '' S_Y = S := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, hmem, rfl⟩
      obtain ⟨x', hx', hfx'⟩ := hmem
      have heq : g ⟨y, hy⟩ = x' :=
        (Equiv.ofInjective f hf.injective).symm_apply_eq.mpr (Subtype.ext hfx'.symm)
      rwa [heq]
    · intro hxS
      refine ⟨⟨f x, mem_range_self x⟩, ⟨x, hxS, rfl⟩, ?_⟩
      exact (Equiv.ofInjective f hf.injective).symm_apply_eq.mpr rfl
  have hsub_img : Subtype.val '' S_Y = f '' S := by
    ext y
    constructor
    · rintro ⟨_, hmem, rfl⟩; exact hmem
    · rintro ⟨x, hxS, rfl⟩; exact ⟨⟨f x, mem_range_self x⟩, ⟨x, hxS, rfl⟩, rfl⟩
  have h1 : hausdorffScale scl S ≤ hausdorffScale scl S_Y := by
    rw [← hg_img]
    exact hf.invFun_isQuasiLipschitz.hausdorffScale_image_le hscl S_Y
  have h2 : hausdorffScale scl S_Y ≤ hausdorffScale scl (f '' S) := by
    rw [← hsub_img]
    exact hausdorffScale_subtype_le hscl S_Y
  exact h1.trans h2

/-- **Quasi-Lipschitz embedding invariance of packing scale**:
$\mathrm{Scl}_P(f(S)) = \mathrm{Scl}_P(S)$ for any quasi-Lipschitz embedding $f : X \to Y$. -/
theorem IsQuasiLipschitzEmbedding.packingScale_image {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : IsQuasiLipschitzEmbedding f) {scl : ℝ → ℝ → ℝ}
    (hscl : MeasureTheory.IsScaling scl) (S : Set X) :
    packingScale scl (f '' S) = packingScale scl S := by
  refine le_antisymm (hf.isQuasiLipschitz.packingScale_image_le hscl S) ?_
  let g := (Equiv.ofInjective f hf.injective).symm
  let S_Y : Set (Set.range f) := Subtype.val ⁻¹' (f '' S)
  have hg_img : g '' S_Y = S := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, hmem, rfl⟩
      obtain ⟨x', hx', hfx'⟩ := hmem
      have heq : g ⟨y, hy⟩ = x' :=
        (Equiv.ofInjective f hf.injective).symm_apply_eq.mpr (Subtype.ext hfx'.symm)
      rwa [heq]
    · intro hxS
      refine ⟨⟨f x, mem_range_self x⟩, ⟨x, hxS, rfl⟩, ?_⟩
      exact (Equiv.ofInjective f hf.injective).symm_apply_eq.mpr rfl
  have hsub_img : Subtype.val '' S_Y = f '' S := by
    ext y
    constructor
    · rintro ⟨_, hmem, rfl⟩; exact hmem
    · rintro ⟨x, hxS, rfl⟩; exact ⟨⟨f x, mem_range_self x⟩, ⟨x, hxS, rfl⟩, rfl⟩
  have h1 : packingScale scl S ≤ packingScale scl S_Y := by
    rw [← hg_img]
    exact hf.invFun_isQuasiLipschitz.packingScale_image_le hscl S_Y
  have h2 : packingScale scl S_Y ≤ packingScale scl (f '' S) := by
    rw [← hsub_img]
    exact packingScale_subtype_le hscl S_Y
  exact h1.trans h2

/-- Reverse density comparison for quasi-Lipschitz embeddings:
$\overline{D}_{f_*\mu}^{\mathrm{scl}_\alpha}(f(x)) \le \overline{D}_\mu^{\mathrm{scl}_\beta}(x)$
and
$\underline{D}_{f_*\mu}^{\mathrm{scl}_\alpha}(f(x)) \le \underline{D}_\mu^{\mathrm{scl}_\beta}(x)$
for $0 < \alpha < \beta$. -/
theorem IsQuasiLipschitzEmbedding.map_gaugeDensity_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {f : X → Y} (hf : IsQuasiLipschitzEmbedding f)
    (hf_meas : Measurable f) {scl : ℝ → ℝ → ℝ} (hscl : MeasureTheory.IsScaling scl)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (μ : Measure X) (x : X) :
    MeasureTheory.upperGaugeDensity (μ.map f) (scl α) (f x) ≤
        MeasureTheory.upperGaugeDensity μ (scl β) x ∧
      MeasureTheory.lowerGaugeDensity (μ.map f) (scl α) (f x) ≤
        MeasureTheory.lowerGaugeDensity μ (scl β) x := by
  obtain ⟨κ, hκ0, hκ1, htend⟩ := hscl.exists_rpow_tendsto_div_zero hα hαβ
  obtain ⟨δ₁, hδ₁, hinv⟩ := hf.2.2 κ hκ0 hκ1
  obtain ⟨δ₂, hδ₂, hrat⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  let δ₀ : ℝ := min δ₁ δ₂
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ hδ₂
  have hpt : ∀ r : ℝ, 0 < r → r < δ₀ →
      (μ.map f) (Metric.ball (f x) r) / ENNReal.ofReal (scl α r) ≤
        μ (Metric.ball x (r ^ κ)) / ENNReal.ofReal (scl β (r ^ κ)) := fun r hr hr_lt ↦ by
    have hsub : f ⁻¹' Metric.ball (f x) r ⊆ Metric.ball x (r ^ κ) := fun z hz ↦ by
      rw [mem_preimage, Metric.mem_ball] at hz
      rw [Metric.mem_ball]
      have hdist_lt : dist (f z) (f x) < δ₁ := (hz.trans hr_lt).trans_le (min_le_left _ _)
      have hpow : dist (f z) (f x) ^ κ < r ^ κ := Real.rpow_lt_rpow dist_nonneg hz hκ0
      exact (hinv z x hdist_lt).trans_lt hpow
    have hμ_le : (μ.map f) (Metric.ball (f x) r) ≤ μ (Metric.ball x (r ^ κ)) := by
      rw [Measure.map_apply hf_meas Metric.isOpen_ball.measurableSet]
      exact measure_mono hsub
    have hscl_le : ENNReal.ofReal (scl β (r ^ κ)) ≤ ENNReal.ofReal (scl α r) := by
      have hdiv_lt : scl β (r ^ κ) / scl α r < 1 := hrat ⟨hr, hr_lt.trans_le (min_le_right _ _)⟩
      exact ENNReal.ofReal_le_ofReal
        (((div_lt_one ((hscl.isHausdorffFunction hα).pos hr)).mp hdiv_lt).le)
    exact ENNReal.div_le_div hμ_le hscl_le
  have hupp : MeasureTheory.upperGaugeDensity (μ.map f) (scl α) (f x) ≤
      MeasureTheory.upperGaugeDensity μ (scl β) x := by
    rw [MeasureTheory.upperGaugeDensity_def, MeasureTheory.upperGaugeDensity_def]
    have h1 : limsup (fun r : ℝ ↦ (μ.map f) (Metric.ball (f x) r) / ENNReal.ofReal (scl α r))
        (𝓝[>] 0) ≤
        limsup (fun r : ℝ ↦ μ (Metric.ball x (r ^ κ)) / ENNReal.ofReal (scl β (r ^ κ)))
          (𝓝[>] 0) :=
      limsup_le_limsup (Eventually.mono (Ioo_mem_nhdsGT hδ₀) fun r hr ↦ hpt r hr.1 hr.2)
        (by isBoundedDefault) (by isBoundedDefault)
    exact h1.trans (limsup_comp_le (tendsto_rpow_nhdsGT_zero hκ0)
      (fun ρ : ℝ ↦ μ (Metric.ball x ρ) / ENNReal.ofReal (scl β ρ)))
  have hlow : MeasureTheory.lowerGaugeDensity (μ.map f) (scl α) (f x) ≤
      MeasureTheory.lowerGaugeDensity μ (scl β) x := by
    rw [MeasureTheory.lowerGaugeDensity_def, MeasureTheory.lowerGaugeDensity_def]
    let δ₀' : ℝ := δ₀ ^ κ
    have hδ₀' : 0 < δ₀' := Real.rpow_pos_of_pos hδ₀ κ
    have hpt' : ∀ ρ : ℝ, 0 < ρ → ρ < δ₀' →
        (μ.map f) (Metric.ball (f x) (ρ ^ (1 / κ))) / ENNReal.ofReal (scl α (ρ ^ (1 / κ))) ≤
          μ (Metric.ball x ρ) / ENNReal.ofReal (scl β ρ) := fun ρ hρ hρ_lt ↦ by
      have hρκ_pos : 0 < ρ ^ (1 / κ) := Real.rpow_pos_of_pos hρ _
      have hρκ_lt : ρ ^ (1 / κ) < δ₀ := by
        have h1 : ρ ^ (1 / κ) < (δ₀ ^ κ) ^ (1 / κ) :=
          Real.rpow_lt_rpow hρ.le hρ_lt (one_div_pos.mpr hκ0)
        rwa [← Real.rpow_mul hδ₀.le, mul_one_div_cancel hκ0.ne', Real.rpow_one] at h1
      have hpow : (ρ ^ (1 / κ)) ^ κ = ρ := by
        rw [← Real.rpow_mul hρ.le, one_div_mul_cancel hκ0.ne', Real.rpow_one]
      have hpt1 := hpt (ρ ^ (1 / κ)) hρκ_pos hρκ_lt
      rwa [hpow] at hpt1
    have h1 := liminf_le_liminf_comp (tendsto_rpow_nhdsGT_zero (one_div_pos.mpr hκ0))
      (fun r : ℝ ↦ (μ.map f) (Metric.ball (f x) r) / ENNReal.ofReal (scl α r))
    have h2 : liminf (fun ρ : ℝ ↦
          (μ.map f) (Metric.ball (f x) (ρ ^ (1 / κ))) / ENNReal.ofReal (scl α (ρ ^ (1 / κ))))
          (𝓝[>] 0) ≤
        liminf (fun ρ : ℝ ↦ μ (Metric.ball x ρ) / ENNReal.ofReal (scl β ρ)) (𝓝[>] 0) :=
      liminf_le_liminf (Eventually.mono (Ioo_mem_nhdsGT hδ₀') fun ρ hρ ↦ hpt' ρ hρ.1 hρ.2)
        (by isBoundedDefault) (by isBoundedDefault)
    exact h1.trans h2
  exact ⟨hupp, hlow⟩

/-- **Quasi-Lipschitz embedding invariance of lower local scale**:
$\underline{\mathrm{Scl}}_{\mathrm{loc}}(f_*\mu)(f(x)) =
\underline{\mathrm{Scl}}_{\mathrm{loc}}\,\mu(x)$. -/
theorem IsQuasiLipschitzEmbedding.lowerLocalScale_map {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {f : X → Y} (hf : IsQuasiLipschitzEmbedding f)
    (hf_meas : Measurable f) {scl : ℝ → ℝ → ℝ} (hscl : MeasureTheory.IsScaling scl)
    (μ : Measure X) (x : X) :
    MeasureTheory.lowerLocalScale (μ.map f) scl (f x) =
      MeasureTheory.lowerLocalScale μ scl x := by
  refine le_antisymm (hf.isQuasiLipschitz.lowerLocalScale_map_le hf_meas hscl μ x) ?_
  rw [MeasureTheory.lowerLocalScale_def, MeasureTheory.lowerLocalScale_def]
  refine iSup₂_le fun β _ ↦ iSup_le fun hupp ↦ ?_
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  by_cases hβδ : β ≤ (δ : ℝ)
  · have : ENNReal.ofReal β ≤ ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_le_ofReal hβδ
    simpa using this.trans le_add_self
  push Not at hβδ
  let α : ℝ := β - (δ : ℝ)
  have hα_pos : 0 < α := sub_pos.mpr hβδ
  have hαβ : α < β := sub_lt_self β (NNReal.coe_pos.mpr hδ)
  have hle := (hf.map_gaugeDensity_le hf_meas hscl hα_pos hαβ μ x).1
  have hα0 : MeasureTheory.upperGaugeDensity (μ.map f) (scl α) (f x) = 0 :=
    le_antisymm (hle.trans_eq hupp) zero_le
  have hsup_le : ENNReal.ofReal α ≤
      ⨆ (γ : ℝ) (_ : 0 < γ) (_ : MeasureTheory.upperGaugeDensity (μ.map f) (scl γ) (f x) = 0),
        ENNReal.ofReal γ := le_iSup₂_of_le α hα_pos (le_iSup_of_le hα0 le_rfl)
  calc ENNReal.ofReal β = ENNReal.ofReal α + ENNReal.ofReal (δ : ℝ) := by
        rw [← ENNReal.ofReal_add hα_pos.le δ.coe_nonneg, sub_add_cancel]
    _ ≤ (⨆ (γ : ℝ) (_ : 0 < γ)
          (_ : MeasureTheory.upperGaugeDensity (μ.map f) (scl γ) (f x) = 0),
          ENNReal.ofReal γ) + δ := by gcongr; simp

/-- **Quasi-Lipschitz embedding invariance of upper local scale**:
$\overline{\mathrm{Scl}}_{\mathrm{loc}}(f_*\mu)(f(x)) =
\overline{\mathrm{Scl}}_{\mathrm{loc}}\,\mu(x)$. -/
theorem IsQuasiLipschitzEmbedding.upperLocalScale_map {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {f : X → Y} (hf : IsQuasiLipschitzEmbedding f)
    (hf_meas : Measurable f) {scl : ℝ → ℝ → ℝ} (hscl : MeasureTheory.IsScaling scl)
    (μ : Measure X) (x : X) :
    MeasureTheory.upperLocalScale (μ.map f) scl (f x) =
      MeasureTheory.upperLocalScale μ scl x := by
  refine le_antisymm (hf.isQuasiLipschitz.upperLocalScale_map_le hf_meas hscl μ x) ?_
  rw [MeasureTheory.upperLocalScale_def, MeasureTheory.upperLocalScale_def]
  refine le_iInf₂ fun α hα ↦ le_iInf fun hlow ↦ ?_
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  let β : ℝ := α + (δ : ℝ)
  have hαβ : α < β := lt_add_of_pos_right α (NNReal.coe_pos.mpr hδ)
  have hβ_pos : 0 < β := hα.trans hαβ
  have hle := (hf.map_gaugeDensity_le hf_meas hscl hα hαβ μ x).2
  have hβ_top : MeasureTheory.lowerGaugeDensity μ (scl β) x = ⊤ :=
    top_unique (hlow ▸ hle)
  refine (iInf₂_le_of_le β hβ_pos (iInf_le_of_le hβ_top le_rfl)).trans ?_
  rw [ENNReal.ofReal_add hα.le δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- Intrinsic and ambient Hausdorff scales coincide for every subset $S \subseteq X$ of a metric
space. -/
theorem hausdorffScale_subtype_univ {X : Type*} [MetricSpace X] {scl : ℝ → ℝ → ℝ}
    (hscl : MeasureTheory.IsScaling scl) (S : Set X) :
    hausdorffScale scl (Set.univ : Set S) = hausdorffScale scl S := by
  have h := (isQuasiLipschitzEmbedding_subtypeVal S).hausdorffScale_image hscl (Set.univ : Set S)
  simpa using h.symm

/-- Intrinsic and ambient packing scales coincide for every subset $S \subseteq X$ of a metric
space. -/
theorem packingScale_subtype_univ {X : Type*} [MetricSpace X] {scl : ℝ → ℝ → ℝ}
    (hscl : MeasureTheory.IsScaling scl) (S : Set X) :
    packingScale scl (Set.univ : Set S) = packingScale scl S := by
  have h := (isQuasiLipschitzEmbedding_subtypeVal S).packingScale_image hscl (Set.univ : Set S)
  simpa using h.symm

end ScaleInvariance

end PaperLib.Metric

namespace PaperLib.MeasureTheory

section AmbientLocalScales

/-- Pushing a measure on a subset $S \subseteq X$ forward to the ambient space preserves
`lowerLocalScale`. -/
theorem lowerLocalScale_map_subtypeVal {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {S : Set X} {scl : ℝ → ℝ → ℝ} (hscl : IsScaling scl)
    (μ : Measure S) (x : S) :
    lowerLocalScale (μ.map Subtype.val) scl (x : X) = lowerLocalScale μ scl x :=
  (PaperLib.Metric.isQuasiLipschitzEmbedding_subtypeVal S).lowerLocalScale_map
    continuous_subtype_val.measurable hscl μ x

/-- Pushing a measure on a subset $S \subseteq X$ forward to the ambient space preserves
`upperLocalScale`. -/
theorem upperLocalScale_map_subtypeVal {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {S : Set X} {scl : ℝ → ℝ → ℝ} (hscl : IsScaling scl)
    (μ : Measure S) (x : S) :
    upperLocalScale (μ.map Subtype.val) scl (x : X) = upperLocalScale μ scl x :=
  (PaperLib.Metric.isQuasiLipschitzEmbedding_subtypeVal S).upperLocalScale_map
    continuous_subtype_val.measurable hscl μ x

end AmbientLocalScales

end PaperLib.MeasureTheory
