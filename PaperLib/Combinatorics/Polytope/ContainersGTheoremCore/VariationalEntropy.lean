module

public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.SurfaceTensionConvexity
public import PaperLib.Combinatorics.Tiling.Lozenge.Lattice
public import PaperLib.Combinatorics.Tiling.Lozenge.SurfaceTension
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Variational Entropy Functional, Compactness, and Liquid-Region Gradient Uniqueness

This module develops the Cohn--Kenyon--Propp continuum variational entropy calculus for planar
lozenge tilings under standard Lean axioms, building on `SurfaceTension` and
`SurfaceTensionConvexity`:

1. **Lipschitz regularity, Rademacher a.e.-differentiability, and convexity**:
   `IsAdmissibleHeight.lipschitzOnWith`, `IsAdmissibleHeight.continuousOn_closure`, and
   `IsAdmissibleHeight.ae_differentiableAt` show that every admissible height function is
   `2`-Lipschitz on `closure R` and differentiable almost everywhere on open `R` via McShane
   extension (`LipschitzOnWith.extend_real`) and Rademacher's theorem. Linearity of `gradientPair`
   at points of differentiability (`gradientPair_add_smul`) yields `convex_isAdmissibleHeight` and
   `convex_admissibleExtensions`.
2. **Measurability, integrability, global bounds, and concavity of `lozengeEntropy`**:
   `measurable_gradientPair` and `aestronglyMeasurable_gradientPair` establish Borel measurability
   of `gradientPair H` for arbitrary `H : ℝ × ℝ → ℝ`, yielding
   `integrableOn_lozengeSurfaceTension_gradientPair`, `lozengeEntropy_nonneg`,
   `lozengeEntropy_le_barycenter_mul_volume`, and `concaveOn_lozengeEntropy` on bounded open
   regions `R`.
3. **Strict concavity and liquid-region gradient uniqueness for entropy maximizers**:
   `lozengeEntropy_maximizer_midpoint_ae_eq_or_same_edge` proves that the midpoint of two entropy
   maximizers is again a maximizer and their gradients coincide almost everywhere on `R` except
   possibly where both lie on the same boundary edge of `closedSlopeTriangle`. Consequently,
   `lozengeEntropy_maximizer_ae_gradientPair_eq_on_liquid` gives almost-everywhere gradient
   uniqueness on the liquid region of the midpoint, and
   `lozengeEntropy_strict_lt_of_not_ae_same_edge` records the strict midpoint inequality.
4. **Arzelà--Ascoli compactness of admissible extensions on `closure R`**:
   `admissibleContinuousMapSet R h` collects the continuous maps on `closure R` satisfying the
   `triangularRealNorm` `1`-Lipschitz bound and agreeing with `h` on `frontier R`;
   `continuousMap_restrict_mem_admissibleContinuousMapSet` embeds `admissibleExtensions R h`, and
   `isCompact_admissibleContinuousMapSet` (together with
   `isCompact_admissibleContinuousMapSet_of_isOpen_nonempty`) proves compactness in
   `C(closure R, ℝ)` via `ArzelaAscoli.isCompact_of_equicontinuous` and Tychonoff's theorem.
5. **Discrete-to-continuum slope bounds and non-degenerate hexagon entropy witness**:
   Proves sharp asymmetric and symmetric `triangularRealNorm` bounds for discrete height functions
   (`IsDiscreteHeightOn`) and their rescalings by `n⁻¹`, both across adjacent lattice vertices on
   arbitrary subsets `V ⊆ ℤ × ℤ` and globally on `ℤ × ℤ`. On `continuumUnitHexagon`, proves that
   both extreme obstacles `hexagonLowerWitness` and `hexagonUpperWitness` (as well as their
   midpoint) have zero entropy, while the clamped affine witness `hexagonLiquidWitness` lies in
   `admissibleExtensions continuumUnitHexagon hexagonLowerWitness` and achieves strictly positive
   entropy.

## Main declarations

- `Combinatorics.LozengeTiling.IsAdmissibleHeight.lipschitzOnWith`,
  `Combinatorics.LozengeTiling.IsAdmissibleHeight.ae_differentiableAt`,
  `Combinatorics.LozengeTiling.gradientPair_add_smul`,
  `Combinatorics.LozengeTiling.convex_isAdmissibleHeight`,
  `Combinatorics.LozengeTiling.convex_admissibleExtensions`
- `Combinatorics.LozengeTiling.measurable_gradientPair`,
  `Combinatorics.LozengeTiling.aestronglyMeasurable_gradientPair`,
  `Combinatorics.LozengeTiling.integrableOn_lozengeSurfaceTension_gradientPair`,
  `Combinatorics.LozengeTiling.lozengeEntropy_nonneg`,
  `Combinatorics.LozengeTiling.lozengeEntropy_le_barycenter_mul_volume`,
  `Combinatorics.LozengeTiling.concaveOn_lozengeEntropy`
- `Combinatorics.LozengeTiling.lozengeEntropy_maximizer_midpoint_ae_eq_or_same_edge`,
  `Combinatorics.LozengeTiling.lozengeEntropy_maximizer_ae_gradientPair_eq_on_liquid`,
  `Combinatorics.LozengeTiling.lozengeEntropy_strict_lt_of_not_ae_same_edge`
- `Combinatorics.LozengeTiling.admissibleContinuousMapSet`,
  `Combinatorics.LozengeTiling.continuousMap_restrict_mem_admissibleContinuousMapSet`,
  `Combinatorics.LozengeTiling.isCompact_admissibleContinuousMapSet`,
  `Combinatorics.LozengeTiling.isCompact_admissibleContinuousMapSet_of_isOpen_nonempty`
- `Combinatorics.LozengeTiling.IsDiscreteHeightOn.rescaled_abs_sub_le_triangularRealNorm_of_adj`,
  `Combinatorics.LozengeTiling.IsDiscreteHeightOn.rescaled_abs_sub_le_triangularRealNorm_univ`,
  `Combinatorics.LozengeTiling.hexagonLiquidWitness`,
  `Combinatorics.LozengeTiling.lozengeEntropy_hexagon_nondegenerate`
-/

public section

namespace PaperLib.Combinatorics.LozengeTiling
open PaperLib _root_.Combinatorics.LozengeTiling

open Combinatorics.Grid Filter MeasureTheory Real Set SimpleGraph Topology

/-! ### 1. Lipschitz Regularity, Rademacher Differentiability, and Convexity -/

/-- Every admissible height function is `2`-Lipschitz on `closure R` with respect to the standard
product metric on `ℝ × ℝ`. -/
theorem IsAdmissibleHeight.lipschitzOnWith {R : Set (ℝ × ℝ)} {H : (ℝ × ℝ) → ℝ}
    (hH : IsAdmissibleHeight R H) : LipschitzOnWith 2 H (closure R) := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  exact_mod_cast (hH.1 u hu v hv).trans (triangularRealNorm_le_two_mul_norm (u - v))

/-- Every admissible height function is continuous on `closure R`. -/
theorem IsAdmissibleHeight.continuousOn_closure {R : Set (ℝ × ℝ)} {H : (ℝ × ℝ) → ℝ}
    (hH : IsAdmissibleHeight R H) : ContinuousOn H (closure R) :=
  hH.lipschitzOnWith.continuousOn

/-- By McShane--Whitney Lipschitz extension and Rademacher's theorem, every admissible height
function on an open region `R` is differentiable almost everywhere on `R`. -/
theorem IsAdmissibleHeight.ae_differentiableAt {R : Set (ℝ × ℝ)} {H : (ℝ × ℝ) → ℝ}
    (hR : IsOpen R) (hH : IsAdmissibleHeight R H) :
    ∀ᵐ u ∂(volume.restrict R), DifferentiableAt ℝ H u := by
  obtain ⟨G, hG_lip, hHG⟩ := hH.lipschitzOnWith.extend_real
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hG_ae : ∀ᵐ u ∂(volume.restrict R), DifferentiableAt ℝ G u :=
    ae_restrict_of_ae (hG_lip.ae_differentiableAt_of_real (μ := volume))
  filter_upwards [hG_ae, ae_restrict_mem hR.measurableSet] with u hdiff hu
  have heq : H =ᶠ[𝓝 u] G := by
    filter_upwards [hR.mem_nhds hu] with x hx
    exact hHG (subset_closure hx)
  exact heq.differentiableAt_iff.mpr hdiff

/-- Linearity of `gradientPair` under real linear combinations at points where both height
functions are differentiable. -/
theorem gradientPair_add_smul {H₁ H₂ : (ℝ × ℝ) → ℝ} {u : ℝ × ℝ}
    (h₁ : DifferentiableAt ℝ H₁ u) (h₂ : DifferentiableAt ℝ H₂ u) (a b : ℝ) :
    gradientPair (a • H₁ + b • H₂) u = a • gradientPair H₁ u + b • gradientPair H₂ u := by
  have hfd : fderiv ℝ (a • H₁ + b • H₂) u = a • fderiv ℝ H₁ u + b • fderiv ℝ H₂ u := by
    rw [fderiv_add (h₁.const_smul a) (h₂.const_smul b), fderiv_const_smul h₁ a,
      fderiv_const_smul h₂ b]
  ext <;> simp [gradientPair_def, hfd, smul_eq_mul]

/-- The set of admissible continuum height functions on an open region `R` is convex. -/
theorem convex_isAdmissibleHeight {R : Set (ℝ × ℝ)} (hR : IsOpen R) :
    Convex ℝ {H | IsAdmissibleHeight R H} := by
  intro H₁ hH₁ H₂ hH₂ a b ha hb hab
  refine ⟨fun u hu v hv ↦ ?_, ?_⟩
  · calc |(a • H₁ + b • H₂) u - (a • H₁ + b • H₂) v|
        = |a * (H₁ u - H₁ v) + b * (H₂ u - H₂ v)| := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring_nf
      _ ≤ |a * (H₁ u - H₁ v)| + |b * (H₂ u - H₂ v)| := abs_add_le _ _
      _ = a * |H₁ u - H₁ v| + b * |H₂ u - H₂ v| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * triangularRealNorm (u - v) + b * triangularRealNorm (u - v) :=
          add_le_add (mul_le_mul_of_nonneg_left (hH₁.1 u hu v hv) ha)
            (mul_le_mul_of_nonneg_left (hH₂.1 u hu v hv) hb)
      _ = triangularRealNorm (u - v) := by
          rw [← add_mul, hab, one_mul]
  · filter_upwards [hH₁.ae_differentiableAt hR, hH₂.ae_differentiableAt hR, hH₁.2, hH₂.2]
      with u hd₁ hd₂ hg₁ hg₂
    rw [gradientPair_add_smul hd₁ hd₂ a b]
    exact convex_closedSlopeTriangle hg₁ hg₂ ha hb hab

/-- The admissible extension class `admissibleExtensions R h` on an open region `R` is convex. -/
theorem convex_admissibleExtensions {R : Set (ℝ × ℝ)} (hR : IsOpen R) (h : (ℝ × ℝ) → ℝ) :
    Convex ℝ (admissibleExtensions R h) := by
  intro H₁ hH₁ H₂ hH₂ a b ha hb hab
  refine ⟨convex_isAdmissibleHeight hR hH₁.1 hH₂.1 ha hb hab, fun w hw ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hH₁.2 w hw, hH₂.2 w hw]
  rw [← add_mul, hab, one_mul]

/-! ### 2. Measurability, Integrability, Global Bounds, and Concavity of `lozengeEntropy` -/

/-- The coordinate gradient `gradientPair H` is Borel measurable for every function
`H : (ℝ × ℝ) → ℝ`. -/
theorem measurable_gradientPair (H : (ℝ × ℝ) → ℝ) : Measurable (gradientPair H) :=
  (measurable_fderiv_apply_const (𝕜 := ℝ) (f := H) (1, 0)).prodMk
    (measurable_fderiv_apply_const (𝕜 := ℝ) (f := H) (0, 1))

/-- `gradientPair H` is a.e.-strongly measurable with respect to every measure on `ℝ × ℝ`. -/
theorem aestronglyMeasurable_gradientPair (μ : Measure (ℝ × ℝ)) (H : (ℝ × ℝ) → ℝ) :
    AEStronglyMeasurable (gradientPair H) μ :=
  (measurable_gradientPair H).aestronglyMeasurable

/-- On every bounded region `R ⊆ ℝ × ℝ` and for every `H : (ℝ × ℝ) → ℝ`, the surface-tension
integrand `z ↦ lozengeSurfaceTension (gradientPair H z)` is integrable on `R`. -/
theorem integrableOn_lozengeSurfaceTension_gradientPair {R : Set (ℝ × ℝ)}
    (hR_bdd : Bornology.IsBounded R) (H : (ℝ × ℝ) → ℝ) :
    IntegrableOn (fun z ↦ lozengeSurfaceTension (gradientPair H z)) R volume := by
  have : IsFiniteMeasure (volume.restrict R) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hR_bdd.measure_lt_top⟩
  refine Integrable.of_bound
    ((continuous_lozengeSurfaceTension.measurable.comp
      (measurable_gradientPair H)).aestronglyMeasurable)
    (lozengeSurfaceTension (2 / 3, -1 / 3))
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (lozengeSurfaceTension_nonneg _)]
  exact lozengeSurfaceTension_le_barycenter _

/-- Nonnegativity of the variational entropy functional `lozengeEntropy R H`. -/
theorem lozengeEntropy_nonneg (R : Set (ℝ × ℝ)) (H : (ℝ × ℝ) → ℝ) :
    0 ≤ lozengeEntropy R H :=
  MeasureTheory.integral_nonneg fun _ ↦ lozengeSurfaceTension_nonneg _

/-- Global upper bound on the variational entropy over any bounded set `R`:
`lozengeEntropy R H ≤ lozengeSurfaceTension (2 / 3, -1 / 3) * volume.real R`. -/
theorem lozengeEntropy_le_barycenter_mul_volume {R : Set (ℝ × ℝ)}
    (hR_bdd : Bornology.IsBounded R) (H : (ℝ × ℝ) → ℝ) :
    lozengeEntropy R H ≤ lozengeSurfaceTension (2 / 3, -1 / 3) * volume.real R := by
  have hfin : volume R < ⊤ := hR_bdd.measure_lt_top
  have hconst : IntegrableOn (fun _ : ℝ × ℝ ↦ lozengeSurfaceTension (2 / 3, -1 / 3)) R volume :=
    integrableOn_const hfin.ne
  rw [lozengeEntropy_def]
  calc ∫ z in R, lozengeSurfaceTension (gradientPair H z)
      ≤ ∫ _ in R, lozengeSurfaceTension (2 / 3, -1 / 3) :=
        MeasureTheory.integral_mono
          (integrableOn_lozengeSurfaceTension_gradientPair hR_bdd H) hconst
          fun z ↦ lozengeSurfaceTension_le_barycenter _
    _ = lozengeSurfaceTension (2 / 3, -1 / 3) * volume.real R := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]

/-- Concavity of the macroscopic entropy functional `lozengeEntropy R` on
`admissibleExtensions R h` for every bounded open region `R`. -/
theorem concaveOn_lozengeEntropy {R : Set (ℝ × ℝ)} (hR : IsOpen R)
    (hR_bdd : Bornology.IsBounded R) (h : (ℝ × ℝ) → ℝ) :
    ConcaveOn ℝ (admissibleExtensions R h) (lozengeEntropy R) := by
  refine ⟨convex_admissibleExtensions hR h, fun H₁ hH₁ H₂ hH₂ a b ha hb hab ↦ ?_⟩
  have hint₁ := integrableOn_lozengeSurfaceTension_gradientPair hR_bdd H₁
  have hint₂ := integrableOn_lozengeSurfaceTension_gradientPair hR_bdd H₂
  have hintc := integrableOn_lozengeSurfaceTension_gradientPair hR_bdd (a • H₁ + b • H₂)
  change a * lozengeEntropy R H₁ + b * lozengeEntropy R H₂ ≤ lozengeEntropy R (a • H₁ + b • H₂)
  rw [lozengeEntropy_def, lozengeEntropy_def, lozengeEntropy_def,
    ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_add (hint₁.const_mul a) (hint₂.const_mul b)]
  refine MeasureTheory.integral_mono_ae ((hint₁.const_mul a).add (hint₂.const_mul b)) hintc ?_
  filter_upwards [hH₁.1.ae_differentiableAt hR, hH₂.1.ae_differentiableAt hR, hH₁.1.2, hH₂.1.2]
    with z hd₁ hd₂ hg₁ hg₂
  rw [gradientPair_add_smul hd₁ hd₂ a b]
  exact concaveOn_lozengeSurfaceTension_closedSlopeTriangle.2 hg₁ hg₂ ha hb hab

/-! ### 3. Strict Concavity and Liquid-Region Gradient Uniqueness for Entropy Maximizers -/

private lemma midpoint_notMem_liquidSlopeTriangle_iff_same_edge {p₁ p₂ : ℝ × ℝ}
    (hp₁ : p₁ ∈ closedSlopeTriangle) (hp₂ : p₂ ∈ closedSlopeTriangle) :
    ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) ∉ liquidSlopeTriangle ↔
      (p₁.1 = 1 ∧ p₂.1 = 1) ∨ (p₁.2 = 0 ∧ p₂.2 = 0) ∨
        (p₁.1 + p₁.2 = 0 ∧ p₂.1 + p₂.2 = 0) := by
  rcases hp₁ with ⟨h10, h11, h1m, h12, h1s⟩
  rcases hp₂ with ⟨h20, h21, h2m, h22, h2s⟩
  rw [mem_liquidSlopeTriangle]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor
  · intro hnot
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨he1, he2, he3⟩
    have hm1 : (1 / 2 : ℝ) * p₁.1 + (1 / 2 : ℝ) * p₂.1 < 1 := by
      by_cases h1 : p₁.1 = 1
      · have h2 : p₂.1 < 1 := lt_of_le_of_ne h21 (he1 h1)
        linarith
      · have h1' : p₁.1 < 1 := lt_of_le_of_ne h11 h1
        linarith
    have hm2 : (1 / 2 : ℝ) * p₁.2 + (1 / 2 : ℝ) * p₂.2 < 0 := by
      by_cases h1 : p₁.2 = 0
      · have h2 : p₂.2 < 0 := lt_of_le_of_ne h22 (he2 h1)
        linarith
      · have h1' : p₁.2 < 0 := lt_of_le_of_ne h12 h1
        linarith
    have hms : 0 < ((1 / 2 : ℝ) * p₁.1 + (1 / 2 : ℝ) * p₂.1) +
        ((1 / 2 : ℝ) * p₁.2 + (1 / 2 : ℝ) * p₂.2) := by
      by_cases h1 : p₁.1 + p₁.2 = 0
      · have h2 : 0 < p₂.1 + p₂.2 := lt_of_le_of_ne h2s (Ne.symm (he3 h1))
        linarith
      · have h1' : 0 < p₁.1 + p₁.2 := lt_of_le_of_ne h1s (Ne.symm h1)
        linarith
    exact hnot ⟨by linarith, hm1, by linarith, hm2, hms⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) hmem
    · linarith [hmem.2.1]
    · linarith [hmem.2.2.2.1]
    · linarith [hmem.2.2.2.2]

/-- If `H₁, H₂ ∈ admissibleExtensions R h` both maximize `lozengeEntropy R` over
`admissibleExtensions R h` on a bounded open region `R`, then their midpoint
`M = (1 / 2) • H₁ + (1 / 2) • H₂` is also a maximizer, and for almost every `z ∈ R`, either
`gradientPair H₁ z = gradientPair H₂ z` or both gradients lie on the same boundary edge of
`closedSlopeTriangle`. -/
theorem lozengeEntropy_maximizer_midpoint_ae_eq_or_same_edge {R : Set (ℝ × ℝ)}
    (hR : IsOpen R) (hR_bdd : Bornology.IsBounded R) {h H₁ H₂ : (ℝ × ℝ) → ℝ}
    (hH₁ : H₁ ∈ admissibleExtensions R h) (hH₂ : H₂ ∈ admissibleExtensions R h)
    (hmax₁ : ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H₁)
    (hmax₂ : ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H₂) :
    ((1 / 2 : ℝ) • H₁ + (1 / 2 : ℝ) • H₂) ∈ admissibleExtensions R h ∧
      (∀ H ∈ admissibleExtensions R h,
        lozengeEntropy R H ≤ lozengeEntropy R ((1 / 2 : ℝ) • H₁ + (1 / 2 : ℝ) • H₂)) ∧
      ∀ᵐ z ∂(volume.restrict R),
        gradientPair H₁ z = gradientPair H₂ z ∨
          (((gradientPair H₁ z).1 = 1 ∧ (gradientPair H₂ z).1 = 1) ∨
            ((gradientPair H₁ z).2 = 0 ∧ (gradientPair H₂ z).2 = 0) ∨
            ((gradientPair H₁ z).1 + (gradientPair H₁ z).2 = 0 ∧
              (gradientPair H₂ z).1 + (gradientPair H₂ z).2 = 0)) := by
  let M : (ℝ × ℝ) → ℝ := (1 / 2 : ℝ) • H₁ + (1 / 2 : ℝ) • H₂
  have hM : M ∈ admissibleExtensions R h :=
    convex_admissibleExtensions hR h hH₁ hH₂ (by norm_num) (by norm_num) (by norm_num)
  have hconc := (concaveOn_lozengeEntropy hR hR_bdd h).2 hH₁ hH₂
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hEeq : lozengeEntropy R H₁ = lozengeEntropy R H₂ :=
    le_antisymm (hmax₂ H₁ hH₁) (hmax₁ H₂ hH₂)
  have hEM_le : lozengeEntropy R M ≤ lozengeEntropy R H₁ := hmax₁ M hM
  have hEM_eq : lozengeEntropy R M = lozengeEntropy R H₁ := by linarith
  have hM_max : ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R M :=
    fun H hH ↦ (hmax₁ H hH).trans_eq hEM_eq.symm
  let f : (ℝ × ℝ) → ℝ := fun z ↦
    lozengeSurfaceTension (gradientPair M z) -
      ((1 / 2 : ℝ) * lozengeSurfaceTension (gradientPair H₁ z) +
        (1 / 2 : ℝ) * lozengeSurfaceTension (gradientPair H₂ z))
  have hint₁ := integrableOn_lozengeSurfaceTension_gradientPair hR_bdd H₁
  have hint₂ := integrableOn_lozengeSurfaceTension_gradientPair hR_bdd H₂
  have hintM := integrableOn_lozengeSurfaceTension_gradientPair hR_bdd M
  have hint_f : Integrable f (volume.restrict R) :=
    hintM.sub ((hint₁.const_mul (1 / 2)).add (hint₂.const_mul (1 / 2)))
  have hf_nn : 0 ≤ᵐ[volume.restrict R] f := by
    filter_upwards [hH₁.1.ae_differentiableAt hR, hH₂.1.ae_differentiableAt hR, hH₁.1.2, hH₂.1.2]
      with z hd₁ hd₂ hg₁ hg₂
    dsimp only [f, Pi.zero_apply]
    have hgm : gradientPair M z =
        (1 / 2 : ℝ) • gradientPair H₁ z + (1 / 2 : ℝ) • gradientPair H₂ z :=
      gradientPair_add_smul hd₁ hd₂ (1 / 2) (1 / 2)
    rw [hgm]
    have hpt := concaveOn_lozengeSurfaceTension_closedSlopeTriangle.2 hg₁ hg₂
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hpt
    linarith
  have hint_zero : ∫ z in R, f z = 0 := by
    have hint12 : Integrable (fun z ↦
        (1 / 2 : ℝ) * lozengeSurfaceTension (gradientPair H₁ z) +
          (1 / 2 : ℝ) * lozengeSurfaceTension (gradientPair H₂ z)) (volume.restrict R) :=
      (hint₁.const_mul (1 / 2)).add (hint₂.const_mul (1 / 2))
    dsimp only [f]
    rw [MeasureTheory.integral_sub hintM hint12,
      MeasureTheory.integral_add (hint₁.const_mul (1 / 2)) (hint₂.const_mul (1 / 2)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    change lozengeEntropy R M - ((1 / 2 : ℝ) * lozengeEntropy R H₁ +
      (1 / 2 : ℝ) * lozengeEntropy R H₂) = 0
    linarith
  have hf_zero : f =ᵐ[volume.restrict R] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hf_nn hint_f).mp hint_zero
  refine ⟨hM, hM_max, ?_⟩
  filter_upwards [hf_zero, hH₁.1.ae_differentiableAt hR, hH₂.1.ae_differentiableAt hR,
    hH₁.1.2, hH₂.1.2] with z hfz hd₁ hd₂ hg₁ hg₂
  by_cases hEq : gradientPair H₁ z = gradientPair H₂ z
  · exact Or.inl hEq
  · right
    have hgm : gradientPair M z =
        (1 / 2 : ℝ) • gradientPair H₁ z + (1 / 2 : ℝ) • gradientPair H₂ z :=
      gradientPair_add_smul hd₁ hd₂ (1 / 2) (1 / 2)
    have hmid_eq : lozengeSurfaceTension
        ((1 / 2 : ℝ) • gradientPair H₁ z + (1 / 2 : ℝ) • gradientPair H₂ z) =
        (1 / 2 : ℝ) * lozengeSurfaceTension (gradientPair H₁ z) +
          (1 / 2 : ℝ) * lozengeSurfaceTension (gradientPair H₂ z) := by
      dsimp only [f, Pi.zero_apply] at hfz
      rw [hgm] at hfz
      linarith
    have hnot := (lozengeSurfaceTension_midpoint_strict_or_same_edge hg₁ hg₂ hmid_eq hEq).1
    exact (midpoint_notMem_liquidSlopeTriangle_iff_same_edge hg₁ hg₂).mp hnot

/-- Liquid-region gradient uniqueness: any two entropy maximizers
`H₁, H₂ ∈ admissibleExtensions R h` on a bounded open region `R` have equal gradients almost
everywhere on the liquid region where the midpoint gradient belongs to `liquidSlopeTriangle`. -/
theorem lozengeEntropy_maximizer_ae_gradientPair_eq_on_liquid {R : Set (ℝ × ℝ)}
    (hR : IsOpen R) (hR_bdd : Bornology.IsBounded R) {h H₁ H₂ : (ℝ × ℝ) → ℝ}
    (hH₁ : H₁ ∈ admissibleExtensions R h) (hH₂ : H₂ ∈ admissibleExtensions R h)
    (hmax₁ : ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H₁)
    (hmax₂ : ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H₂) :
    ∀ᵐ z ∂(volume.restrict R),
      gradientPair ((1 / 2 : ℝ) • H₁ + (1 / 2 : ℝ) • H₂) z ∈ liquidSlopeTriangle →
        gradientPair H₁ z = gradientPair H₂ z := by
  have hmain :=
    (lozengeEntropy_maximizer_midpoint_ae_eq_or_same_edge hR hR_bdd hH₁ hH₂ hmax₁ hmax₂).2.2
  filter_upwards [hmain, hH₁.1.ae_differentiableAt hR, hH₂.1.ae_differentiableAt hR,
    hH₁.1.2, hH₂.1.2] with z hdisj hd₁ hd₂ hg₁ hg₂ hliq
  rw [gradientPair_add_smul hd₁ hd₂ (1 / 2) (1 / 2)] at hliq
  rcases hdisj with hEq | hedge
  · exact hEq
  · exfalso
    exact (midpoint_notMem_liquidSlopeTriangle_iff_same_edge hg₁ hg₂).mpr hedge hliq

/-- Strict midpoint concavity of `lozengeEntropy R`: if two admissible extensions `H₁, H₂` differ
in gradient on a positive-measure subset where their midpoint gradient lies in
`liquidSlopeTriangle`, then the midpoint achieves strictly larger entropy. -/
theorem lozengeEntropy_strict_lt_of_not_ae_same_edge {R : Set (ℝ × ℝ)}
    (hR : IsOpen R) (hR_bdd : Bornology.IsBounded R) {h H₁ H₂ : (ℝ × ℝ) → ℝ}
    (hH₁ : H₁ ∈ admissibleExtensions R h) (hH₂ : H₂ ∈ admissibleExtensions R h)
    (hpos : 0 < volume.restrict R
      {z | gradientPair H₁ z ≠ gradientPair H₂ z ∧
        ((1 / 2 : ℝ) • gradientPair H₁ z + (1 / 2 : ℝ) • gradientPair H₂ z) ∈
          liquidSlopeTriangle}) :
    (1 / 2 : ℝ) * lozengeEntropy R H₁ + (1 / 2 : ℝ) * lozengeEntropy R H₂ <
      lozengeEntropy R ((1 / 2 : ℝ) • H₁ + (1 / 2 : ℝ) • H₂) := by
  let M : (ℝ × ℝ) → ℝ := (1 / 2 : ℝ) • H₁ + (1 / 2 : ℝ) • H₂
  have hle := (concaveOn_lozengeEntropy hR hR_bdd h).2 hH₁ hH₂
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hle
  refine lt_of_le_of_ne hle ?_
  intro heq
  let f : (ℝ × ℝ) → ℝ := fun z ↦
    lozengeSurfaceTension (gradientPair M z) -
      ((1 / 2 : ℝ) * lozengeSurfaceTension (gradientPair H₁ z) +
        (1 / 2 : ℝ) * lozengeSurfaceTension (gradientPair H₂ z))
  have hint₁ := integrableOn_lozengeSurfaceTension_gradientPair hR_bdd H₁
  have hint₂ := integrableOn_lozengeSurfaceTension_gradientPair hR_bdd H₂
  have hintM := integrableOn_lozengeSurfaceTension_gradientPair hR_bdd M
  have hint_f : Integrable f (volume.restrict R) :=
    hintM.sub ((hint₁.const_mul (1 / 2)).add (hint₂.const_mul (1 / 2)))
  have hf_nn : 0 ≤ᵐ[volume.restrict R] f := by
    filter_upwards [hH₁.1.ae_differentiableAt hR, hH₂.1.ae_differentiableAt hR, hH₁.1.2, hH₂.1.2]
      with z hd₁ hd₂ hg₁ hg₂
    dsimp only [f, Pi.zero_apply]
    rw [gradientPair_add_smul hd₁ hd₂ (1 / 2) (1 / 2)]
    have hpt := concaveOn_lozengeSurfaceTension_closedSlopeTriangle.2 hg₁ hg₂
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hpt
    linarith
  have hint_zero : ∫ z in R, f z = 0 := by
    have hint12 : Integrable (fun z ↦
        (1 / 2 : ℝ) * lozengeSurfaceTension (gradientPair H₁ z) +
          (1 / 2 : ℝ) * lozengeSurfaceTension (gradientPair H₂ z)) (volume.restrict R) :=
      (hint₁.const_mul (1 / 2)).add (hint₂.const_mul (1 / 2))
    dsimp only [f]
    rw [MeasureTheory.integral_sub hintM hint12,
      MeasureTheory.integral_add (hint₁.const_mul (1 / 2)) (hint₂.const_mul (1 / 2)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    change lozengeEntropy R M - ((1 / 2 : ℝ) * lozengeEntropy R H₁ +
      (1 / 2 : ℝ) * lozengeEntropy R H₂) = 0
    linarith
  have hf_zero : f =ᵐ[volume.restrict R] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hf_nn hint_f).mp hint_zero
  have hnot_ae : ∀ᵐ z ∂(volume.restrict R),
      ¬ (gradientPair H₁ z ≠ gradientPair H₂ z ∧
        ((1 / 2 : ℝ) • gradientPair H₁ z + (1 / 2 : ℝ) • gradientPair H₂ z) ∈
          liquidSlopeTriangle) := by
    filter_upwards [hf_zero, hH₁.1.ae_differentiableAt hR, hH₂.1.ae_differentiableAt hR,
      hH₁.1.2, hH₂.1.2] with z hfz hd₁ hd₂ hg₁ hg₂ ⟨hne, hliq⟩
    have hlt := lozengeSurfaceTension_strict_concave_of_comb_mem_liquidSlopeTriangle hg₁ hg₂ hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hliq
    dsimp only [f, Pi.zero_apply] at hfz
    rw [gradientPair_add_smul hd₁ hd₂ (1 / 2) (1 / 2)] at hfz
    linarith
  have hzero : volume.restrict R
      {z | gradientPair H₁ z ≠ gradientPair H₂ z ∧
        ((1 / 2 : ℝ) • gradientPair H₁ z + (1 / 2 : ℝ) • gradientPair H₂ z) ∈
          liquidSlopeTriangle} = 0 := by
    simp only [ae_iff, not_not] at hnot_ae
    exact hnot_ae
  exact hpos.ne' hzero

/-! ### 4. Arzelà--Ascoli Compactness of Admissible Extensions on `closure R` -/

/-- Set of continuous maps on `closure R` satisfying the `triangularRealNorm` `1`-Lipschitz
constraint and agreeing with `h` on `frontier R`. -/
def admissibleContinuousMapSet (R : Set (ℝ × ℝ)) (h : (ℝ × ℝ) → ℝ) : Set C(closure R, ℝ) :=
  {f | (∀ u v : closure R, |f u - f v| ≤ triangularRealNorm (u.1 - v.1)) ∧
    ∀ w : closure R, w.1 ∈ frontier R → f w = h w.1}

@[simp, grind =]
theorem mem_admissibleContinuousMapSet {R : Set (ℝ × ℝ)} {h : (ℝ × ℝ) → ℝ}
    {f : C(closure R, ℝ)} :
    f ∈ admissibleContinuousMapSet R h ↔
      (∀ u v : closure R, |f u - f v| ≤ triangularRealNorm (u.1 - v.1)) ∧
        ∀ w : closure R, w.1 ∈ frontier R → f w = h w.1 := Iff.rfl

/-- Every admissible extension `H ∈ admissibleExtensions R h` restricts to a continuous map in
`admissibleContinuousMapSet R h`. -/
theorem continuousMap_restrict_mem_admissibleContinuousMapSet {R : Set (ℝ × ℝ)}
    {h H : (ℝ × ℝ) → ℝ} (hH : H ∈ admissibleExtensions R h) :
    (⟨fun u : closure R ↦ H u.1, hH.1.continuousOn_closure.domRestrict⟩ : C(closure R, ℝ)) ∈
      admissibleContinuousMapSet R h :=
  ⟨fun u v ↦ hH.1.1 u.1 u.2 v.1 v.2, fun w hw ↦ hH.2 w.1 hw⟩

/-- Arzelà--Ascoli compactness of `admissibleContinuousMapSet R h` in `C(closure R, ℝ)` whenever
`frontier R` is nonempty. -/
theorem isCompact_admissibleContinuousMapSet {R : Set (ℝ × ℝ)} {h : (ℝ × ℝ) → ℝ}
    (hfront : (frontier R).Nonempty) :
    IsCompact (admissibleContinuousMapSet R h) := by
  obtain ⟨w₀, hw₀⟩ := hfront
  let w₀_cl : closure R := ⟨w₀, hw₀.1⟩
  let S : Set C(closure R, ℝ) := admissibleContinuousMapSet R h
  let P : Set (closure R → ℝ) :=
    {g | (∀ u v : closure R, |g u - g v| ≤ triangularRealNorm (u.1 - v.1)) ∧
      ∀ w : closure R, w.1 ∈ frontier R → g w = h w.1}
  have himg : ContinuousMap.toFun '' S = P := by
    ext g
    simp only [mem_image, S, P, mem_admissibleContinuousMapSet, mem_ofPred_eq]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact hf
    · rintro ⟨hlip_tri, hbd⟩
      have hlip : LipschitzWith 2 g := by
        refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
        rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
        exact_mod_cast (hlip_tri u v).trans (triangularRealNorm_le_two_mul_norm (u.1 - v.1))
      exact ⟨⟨g, hlip.continuous⟩, ⟨hlip_tri, hbd⟩, rfl⟩
  have hP_closed : IsClosed P := by
    have h1 : IsClosed
        {g : closure R → ℝ | ∀ u v : closure R, |g u - g v| ≤ triangularRealNorm (u.1 - v.1)} := by
      simp_rw [ofPred_forall]
      refine isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ ?_
      exact isClosed_le (((continuous_apply u).sub (continuous_apply v)).abs) continuous_const
    have h2 : IsClosed
        {g : closure R → ℝ | ∀ w : closure R, w.1 ∈ frontier R → g w = h w.1} := by
      simp_rw [ofPred_forall]
      refine isClosed_iInter fun w ↦ isClosed_iInter fun _ ↦ ?_
      exact isClosed_eq (continuous_apply w) continuous_const
    exact h1.inter h2
  have hP_sub : P ⊆ Set.pi Set.univ fun u : closure R ↦
      Icc (h w₀ - triangularRealNorm (u.1 - w₀)) (h w₀ + triangularRealNorm (u.1 - w₀)) := by
    intro g hg u _
    have hstep := abs_le.mp (hg.1 u w₀_cl)
    rw [hg.2 w₀_cl hw₀] at hstep
    exact ⟨by linarith, by linarith⟩
  have hbox_compact : IsCompact (Set.pi Set.univ fun u : closure R ↦
      Icc (h w₀ - triangularRealNorm (u.1 - w₀)) (h w₀ + triangularRealNorm (u.1 - w₀))) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hS1 : IsCompact (ContinuousMap.toFun '' S) := by
    rw [himg]
    exact hbox_compact.of_isClosed_subset hP_closed hP_sub
  have hS2 : Equicontinuous ((↑) : S → closure R → ℝ) := by
    intro u
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / 2, by positivity, fun v hv f ↦ ?_⟩
    have htri := f.2.1 v u
    have hnorm := triangularRealNorm_le_two_mul_norm (v.1 - u.1)
    rw [Real.dist_eq, abs_sub_comm]
    rw [Subtype.dist_eq, dist_eq_norm] at hv
    linarith
  exact ArzelaAscoli.isCompact_of_equicontinuous S hS1 hS2

/-- For every nonempty bounded open region `R ⊆ ℝ × ℝ`, `frontier R` is nonempty and
`admissibleContinuousMapSet R h` is compact in `C(closure R, ℝ)`. -/
theorem isCompact_admissibleContinuousMapSet_of_isOpen_nonempty {R : Set (ℝ × ℝ)}
    (hR_open : IsOpen R) (hR_ne : R.Nonempty) (hR_bdd : Bornology.IsBounded R)
    (h : (ℝ × ℝ) → ℝ) :
    IsCompact (admissibleContinuousMapSet R h) := by
  have hfront : (frontier R).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hclopen : IsClopen R := by
      refine ⟨?_, hR_open⟩
      rw [← frontier_subset_iff_isClosed, hempty]
      exact empty_subset R
    have huniv : R = Set.univ := isClopen_iff.mp hclopen |>.resolve_left hR_ne.ne_empty
    rw [huniv] at hR_bdd
    obtain ⟨C, hC⟩ := hR_bdd.subset_closedBall (0 : ℝ × ℝ)
    have hmem : ((max C 0 + 1, 0) : ℝ × ℝ) ∈ Metric.closedBall (0 : ℝ × ℝ) C :=
      hC (mem_univ _)
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hmem
    simp only [Real.norm_eq_abs, abs_zero] at hmem
    have hge : max C 0 + 1 ≤ max |max C 0 + 1| 0 :=
      (le_abs_self _).trans (le_max_left _ _)
    linarith [le_max_left C 0]
  exact isCompact_admissibleContinuousMapSet hfront

/-! ### 5. Discrete-to-Continuum Slope Bounds and Non-Degenerate Hexagon Entropy Witness -/

private lemma triangularRealNorm_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (u : ℝ × ℝ) :
    triangularRealNorm (c • u) = c * triangularRealNorm u := by
  rw [triangularRealNorm_def, triangularRealNorm_def, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc,
    mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc]

private lemma asymmetricSlopeGauge_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (u : ℝ × ℝ) :
    asymmetricSlopeGauge (c • u) = c * asymmetricSlopeGauge u := by
  rw [asymmetricSlopeGauge_def, asymmetricSlopeGauge_def, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, smul_eq_mul, ← mul_sub, mul_max_of_nonneg _ _ hc, mul_zero,
    mul_max_of_nonneg _ _ hc]

private lemma adj_diff_cases {u v : ℤ × ℤ} (hadj : triangularLatticeGraph.Adj u v) :
    u - v = (1, 0) ∨ u - v = (0, -1) ∨ u - v = (1, 1) ∨
      v - u = (1, 0) ∨ v - u = (0, -1) ∨ v - u = (1, 1) := by
  rw [triangularLatticeGraph_adj, triangularDist_def, triangularNorm_def] at hadj
  rcases u with ⟨x₁, y₁⟩
  rcases v with ⟨x₂, y₂⟩
  simp only [Prod.mk_sub_mk, Prod.mk.injEq] at hadj ⊢
  omega

/-- Sharp asymmetric slope bound for any discrete height function `H` on `V ⊆ ℤ × ℤ` across
adjacent triangular-lattice vertices `u, v ∈ V`. -/
theorem IsDiscreteHeightOn.sub_le_asymmetricSlopeGauge_of_adj {V : Set (ℤ × ℤ)}
    {H : (ℤ × ℤ) → ℤ} (hH : IsDiscreteHeightOn V H) {u v : ℤ × ℤ}
    (hu : u ∈ V) (hv : v ∈ V) (hadj : triangularLatticeGraph.Adj u v) :
    (H u : ℝ) - (H v : ℝ) ≤ asymmetricSlopeGauge (toShiftedReal u - toShiftedReal v) := by
  rw [isDiscreteHeightOn_iff] at hH
  rcases adj_diff_cases hadj with h | h | h | h | h | h
  · have hu_eq : u = v + (1, 0) := eq_add_of_sub_eq' (by rw [← h])
    have hstep := (hH v hv).1 (hu_eq ▸ hu)
    rw [← hu_eq] at hstep
    have hdiff : toShiftedReal u - toShiftedReal v = (1, 0) := by
      rw [toShiftedReal_sub]; rcases u with ⟨x₁, y₁⟩; rcases v with ⟨x₂, y₂⟩
      simp only [Prod.mk_sub_mk, Prod.mk.injEq] at h ⊢; norm_cast
    rw [hdiff, asymmetricSlopeGauge_def]; norm_num
    rcases hstep with h0 | h1 <;> exact_mod_cast (show H u ≤ 1 + H v by omega)
  · have hu_eq : u = v + (0, -1) := eq_add_of_sub_eq' (by rw [← h])
    have hstep := (hH v hv).2.1 (hu_eq ▸ hu)
    rw [← hu_eq] at hstep
    have hdiff : toShiftedReal u - toShiftedReal v = (0, -1) := by
      rw [toShiftedReal_sub]; rcases u with ⟨x₁, y₁⟩; rcases v with ⟨x₂, y₂⟩
      simp only [Prod.mk_sub_mk, Prod.mk.injEq] at h ⊢; norm_cast
    rw [hdiff, asymmetricSlopeGauge_def]; norm_num
    rcases hstep with h0 | h1 <;> exact_mod_cast (show H u ≤ 1 + H v by omega)
  · have hu_eq : u = v + (1, 1) := eq_add_of_sub_eq' (by rw [← h])
    have hstep := (hH v hv).2.2 (hu_eq ▸ hu)
    rw [← hu_eq] at hstep
    have hdiff : toShiftedReal u - toShiftedReal v = (1, 1) := by
      rw [toShiftedReal_sub]; rcases u with ⟨x₁, y₁⟩; rcases v with ⟨x₂, y₂⟩
      simp only [Prod.mk_sub_mk, Prod.mk.injEq] at h ⊢; norm_cast
    rw [hdiff, asymmetricSlopeGauge_def]; norm_num
    rcases hstep with h0 | h1 <;> exact_mod_cast (show H u ≤ 1 + H v by omega)
  · have hv_eq : v = u + (1, 0) := eq_add_of_sub_eq' (by rw [← h])
    have hstep := (hH u hu).1 (hv_eq ▸ hv)
    rw [← hv_eq] at hstep
    have hdiff : toShiftedReal u - toShiftedReal v = (-1, 0) := by
      rw [toShiftedReal_sub]; rcases u with ⟨x₁, y₁⟩; rcases v with ⟨x₂, y₂⟩
      simp only [Prod.mk_sub_mk, Prod.mk.injEq] at h ⊢
      constructor <;> [exact_mod_cast (show x₁ - x₂ = -1 by omega);
        exact_mod_cast (show y₁ - y₂ = 0 by omega)]
    rw [hdiff, asymmetricSlopeGauge_def]; norm_num
    rcases hstep with h0 | h1 <;> exact_mod_cast (show H u ≤ H v by omega)
  · have hv_eq : v = u + (0, -1) := eq_add_of_sub_eq' (by rw [← h])
    have hstep := (hH u hu).2.1 (hv_eq ▸ hv)
    rw [← hv_eq] at hstep
    have hdiff : toShiftedReal u - toShiftedReal v = (0, 1) := by
      rw [toShiftedReal_sub]; rcases u with ⟨x₁, y₁⟩; rcases v with ⟨x₂, y₂⟩
      simp only [Prod.mk_sub_mk, Prod.mk.injEq] at h ⊢
      constructor <;> [exact_mod_cast (show x₁ - x₂ = 0 by omega);
        exact_mod_cast (show y₁ - y₂ = 1 by omega)]
    rw [hdiff, asymmetricSlopeGauge_def]; norm_num
    rcases hstep with h0 | h1 <;> exact_mod_cast (show H u ≤ H v by omega)
  · have hv_eq : v = u + (1, 1) := eq_add_of_sub_eq' (by rw [← h])
    have hstep := (hH u hu).2.2 (hv_eq ▸ hv)
    rw [← hv_eq] at hstep
    have hdiff : toShiftedReal u - toShiftedReal v = (-1, -1) := by
      rw [toShiftedReal_sub]; rcases u with ⟨x₁, y₁⟩; rcases v with ⟨x₂, y₂⟩
      simp only [Prod.mk_sub_mk, Prod.mk.injEq] at h ⊢
      constructor <;> [exact_mod_cast (show x₁ - x₂ = -1 by omega);
        exact_mod_cast (show y₁ - y₂ = -1 by omega)]
    rw [hdiff, asymmetricSlopeGauge_def]; norm_num
    rcases hstep with h0 | h1 <;> exact_mod_cast (show H u ≤ H v by omega)

/-- Symmetric `triangularRealNorm` bound for a discrete height function `H` across adjacent
triangular-lattice vertices `u, v ∈ V`. -/
theorem IsDiscreteHeightOn.abs_sub_le_triangularRealNorm_of_adj {V : Set (ℤ × ℤ)}
    {H : (ℤ × ℤ) → ℤ} (hH : IsDiscreteHeightOn V H) {u v : ℤ × ℤ}
    (hu : u ∈ V) (hv : v ∈ V) (hadj : triangularLatticeGraph.Adj u v) :
    |(H u : ℝ) - (H v : ℝ)| ≤ triangularRealNorm (toShiftedReal u - toShiftedReal v) := by
  rw [abs_le]
  refine ⟨?_, (hH.sub_le_asymmetricSlopeGauge_of_adj hu hv hadj).trans
    (asymmetricSlopeGauge_le_triangularRealNorm _)⟩
  have hrev := (hH.sub_le_asymmetricSlopeGauge_of_adj hv hu hadj.symm).trans
    (asymmetricSlopeGauge_le_triangularRealNorm _)
  rw [show toShiftedReal v - toShiftedReal u = -(toShiftedReal u - toShiftedReal v) by abel,
    triangularRealNorm_neg] at hrev
  linarith

/-- Rescaling a discrete height function `H` on `V ⊆ ℤ × ℤ` by `(n : ℝ)⁻¹` preserves the
`triangularRealNorm` slope bound on adjacent lattice vertices. -/
theorem IsDiscreteHeightOn.rescaled_abs_sub_le_triangularRealNorm_of_adj {V : Set (ℤ × ℤ)}
    {H : (ℤ × ℤ) → ℤ} (hH : IsDiscreteHeightOn V H) (n : ℕ) {u v : ℤ × ℤ}
    (hu : u ∈ V) (hv : v ∈ V) (hadj : triangularLatticeGraph.Adj u v) :
    |(n : ℝ)⁻¹ * (H u : ℝ) - (n : ℝ)⁻¹ * (H v : ℝ)| ≤
      triangularRealNorm ((n : ℝ)⁻¹ • toShiftedReal u - (n : ℝ)⁻¹ • toShiftedReal v) := by
  have hc : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  rw [← mul_sub, abs_mul, abs_of_nonneg hc, ← smul_sub,
    triangularRealNorm_smul_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (hH.abs_sub_le_triangularRealNorm_of_adj hu hv hadj) hc

private lemma discreteHeight_univ_step_iterate {H : (ℤ × ℤ) → ℤ} {d : ℤ × ℤ} {c : ℤ}
    (hstep : ∀ p : ℤ × ℤ, H (p + d) - H p ≤ c) (k : ℕ) (p : ℤ × ℤ) :
    H (p + (k : ℤ) • d) - H p ≤ (k : ℤ) * c := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hsplit : p + ((m + 1 : ℕ) : ℤ) • d = (p + (m : ℤ) • d) + d := by
      push_cast
      rw [add_smul, one_smul, add_assoc]
    rw [hsplit]
    have h1 := hstep (p + (m : ℤ) • d)
    push_cast
    linarith

/-- Global asymmetric slope bound for a discrete height function on all of `ℤ × ℤ`:
`(H u : ℝ) - (H v : ℝ) ≤ asymmetricSlopeGauge (toShiftedReal u - toShiftedReal v)` for arbitrary
`u, v : ℤ × ℤ`. -/
theorem IsDiscreteHeightOn.sub_le_asymmetricSlopeGauge_univ {H : (ℤ × ℤ) → ℤ}
    (hH : IsDiscreteHeightOn Set.univ H) (u v : ℤ × ℤ) :
    (H u : ℝ) - (H v : ℝ) ≤ asymmetricSlopeGauge (toShiftedReal u - toShiftedReal v) := by
  rw [isDiscreteHeightOn_iff] at hH
  have h10 : ∀ p : ℤ × ℤ, H (p + (1, 0)) - H p ≤ 1 := fun p ↦ by
    rcases (hH p trivial).1 trivial with h | h <;> omega
  have h0m1 : ∀ p : ℤ × ℤ, H (p + (0, -1)) - H p ≤ 1 := fun p ↦ by
    rcases (hH p trivial).2.1 trivial with h | h <;> omega
  have h11 : ∀ p : ℤ × ℤ, H (p + (1, 1)) - H p ≤ 1 := fun p ↦ by
    rcases (hH p trivial).2.2 trivial with h | h <;> omega
  have hm10 : ∀ p : ℤ × ℤ, H (p + (-1, 0)) - H p ≤ 0 := fun p ↦ by
    have h := (hH (p + (-1, 0)) trivial).1 trivial
    have hadd : p + (-1, 0) + (1, 0) = p := by ext <;> simp
    rw [hadd] at h
    rcases h with h | h <;> omega
  have h01 : ∀ p : ℤ × ℤ, H (p + (0, 1)) - H p ≤ 0 := fun p ↦ by
    have h := (hH (p + (0, 1)) trivial).2.1 trivial
    have hadd : p + (0, 1) + (0, -1) = p := by ext <;> simp
    rw [hadd] at h
    rcases h with h | h <;> omega
  have hm1m1 : ∀ p : ℤ × ℤ, H (p + (-1, -1)) - H p ≤ 0 := fun p ↦ by
    have h := (hH (p + (-1, -1)) trivial).2.2 trivial
    have hadd : p + (-1, -1) + (1, 1) = p := by ext <;> simp
    rw [hadd] at h
    rcases h with h | h <;> omega
  set a : ℤ := u.1 - v.1
  set b : ℤ := u.2 - v.2
  have hgauge : asymmetricSlopeGauge (toShiftedReal u - toShiftedReal v) =
      max 0 (max (a : ℝ) ((a : ℝ) - (b : ℝ))) := by
    rw [toShiftedReal_sub, asymmetricSlopeGauge_def]
  rw [hgauge]
  have hint_bound : H u - H v ≤ max 0 (max a (a - b)) := by
    by_cases ha : 0 ≤ a
    · by_cases hb : 0 ≤ b
      · by_cases hab : b ≤ a
        · obtain ⟨k₁, hk₁⟩ := Int.eq_ofNat_of_zero_le hb
          obtain ⟨k₂, hk₂⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
          have hu_eq : u = (v + (k₁ : ℤ) • (1, 1)) + (k₂ : ℤ) • (1, 0) := by
            ext <;> (simp [a, b] at hk₁ hk₂ ⊢; omega)
          have s1 := discreteHeight_univ_step_iterate h11 k₁ v
          have s2 := discreteHeight_univ_step_iterate h10 k₂ (v + (k₁ : ℤ) • (1, 1))
          rw [← hu_eq] at s2
          have hle : H u - H v ≤ a := by omega
          exact hle.trans ((le_max_left _ _).trans (le_max_right 0 _))
        · obtain ⟨k₁, hk₁⟩ := Int.eq_ofNat_of_zero_le ha
          obtain ⟨k₂, hk₂⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - a by omega)
          have hu_eq : u = (v + (k₁ : ℤ) • (1, 1)) + (k₂ : ℤ) • (0, 1) := by
            ext <;> (simp [a, b] at hk₁ hk₂ ⊢; omega)
          have s1 := discreteHeight_univ_step_iterate h11 k₁ v
          have s2 := discreteHeight_univ_step_iterate h01 k₂ (v + (k₁ : ℤ) • (1, 1))
          rw [← hu_eq] at s2
          have hle : H u - H v ≤ a := by omega
          exact hle.trans ((le_max_left _ _).trans (le_max_right 0 _))
      · obtain ⟨k₁, hk₁⟩ := Int.eq_ofNat_of_zero_le ha
        obtain ⟨k₂, hk₂⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -b by omega)
        have hu_eq : u = (v + (k₁ : ℤ) • (1, 0)) + (k₂ : ℤ) • (0, -1) := by
          ext <;> (simp [a, b] at hk₁ hk₂ ⊢; omega)
        have s1 := discreteHeight_univ_step_iterate h10 k₁ v
        have s2 := discreteHeight_univ_step_iterate h0m1 k₂ (v + (k₁ : ℤ) • (1, 0))
        rw [← hu_eq] at s2
        have hle : H u - H v ≤ a - b := by omega
        exact hle.trans ((le_max_right _ _).trans (le_max_right 0 _))
    · by_cases hb : 0 ≤ b
      · obtain ⟨k₁, hk₁⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -a by omega)
        obtain ⟨k₂, hk₂⟩ := Int.eq_ofNat_of_zero_le hb
        have hu_eq : u = (v + (k₁ : ℤ) • (-1, 0)) + (k₂ : ℤ) • (0, 1) := by
          ext <;> (simp [a, b] at hk₁ hk₂ ⊢; omega)
        have s1 := discreteHeight_univ_step_iterate hm10 k₁ v
        have s2 := discreteHeight_univ_step_iterate h01 k₂ (v + (k₁ : ℤ) • (-1, 0))
        rw [← hu_eq] at s2
        have hle : H u - H v ≤ 0 := by omega
        exact hle.trans (le_max_left 0 _)
      · by_cases hab : b ≤ a
        · obtain ⟨k₁, hk₁⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -a by omega)
          obtain ⟨k₂, hk₂⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
          have hu_eq : u = (v + (k₁ : ℤ) • (-1, -1)) + (k₂ : ℤ) • (0, -1) := by
            ext <;> (simp [a, b] at hk₁ hk₂ ⊢; omega)
          have s1 := discreteHeight_univ_step_iterate hm1m1 k₁ v
          have s2 := discreteHeight_univ_step_iterate h0m1 k₂ (v + (k₁ : ℤ) • (-1, -1))
          rw [← hu_eq] at s2
          have hle : H u - H v ≤ a - b := by omega
          exact hle.trans ((le_max_right _ _).trans (le_max_right 0 _))
        · obtain ⟨k₁, hk₁⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -b by omega)
          obtain ⟨k₂, hk₂⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - a by omega)
          have hu_eq : u = (v + (k₁ : ℤ) • (-1, -1)) + (k₂ : ℤ) • (-1, 0) := by
            ext <;> (simp [a, b] at hk₁ hk₂ ⊢; omega)
          have s1 := discreteHeight_univ_step_iterate hm1m1 k₁ v
          have s2 := discreteHeight_univ_step_iterate hm10 k₂ (v + (k₁ : ℤ) • (-1, -1))
          rw [← hu_eq] at s2
          have hle : H u - H v ≤ 0 := by omega
          exact hle.trans (le_max_left 0 _)
  have hcast : ((H u - H v : ℤ) : ℝ) ≤ ((max 0 (max a (a - b)) : ℤ) : ℝ) := by
    exact_mod_cast hint_bound
  simpa only [Int.cast_sub, Int.cast_max, Int.cast_zero] using hcast

/-- Global rescaled `triangularRealNorm` slope bound for a discrete height function on all of
`ℤ × ℤ`. -/
theorem IsDiscreteHeightOn.rescaled_abs_sub_le_triangularRealNorm_univ {H : (ℤ × ℤ) → ℤ}
    (hH : IsDiscreteHeightOn Set.univ H) (n : ℕ) (u v : ℤ × ℤ) :
    |(n : ℝ)⁻¹ * (H u : ℝ) - (n : ℝ)⁻¹ * (H v : ℝ)| ≤
      triangularRealNorm ((n : ℝ)⁻¹ • toShiftedReal u - (n : ℝ)⁻¹ • toShiftedReal v) := by
  have hc : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have habs : |(H u : ℝ) - (H v : ℝ)| ≤ triangularRealNorm (toShiftedReal u - toShiftedReal v) := by
    rw [abs_le]
    refine ⟨?_, (hH.sub_le_asymmetricSlopeGauge_univ u v).trans
      (asymmetricSlopeGauge_le_triangularRealNorm _)⟩
    have hrev := (hH.sub_le_asymmetricSlopeGauge_univ v u).trans
      (asymmetricSlopeGauge_le_triangularRealNorm _)
    rw [show toShiftedReal v - toShiftedReal u = -(toShiftedReal u - toShiftedReal v) by abel,
      triangularRealNorm_neg] at hrev
    linarith
  rw [← mul_sub, abs_mul, abs_of_nonneg hc, ← smul_sub,
    triangularRealNorm_smul_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left habs hc

/-- Concrete liquid-slope admissible witness on `continuumUnitHexagon`, obtained by clamping the
barycenter-slope plane `u ↦ (2 / 3) * u.1 - (1 / 3) * u.2 + 1 / 2` between `hexagonLowerWitness`
and `hexagonUpperWitness`. -/
noncomputable def hexagonLiquidWitness (u : ℝ × ℝ) : ℝ :=
  max (hexagonLowerWitness u)
    (min (hexagonUpperWitness u) ((2 / 3 : ℝ) * u.1 - (1 / 3 : ℝ) * u.2 + 1 / 2))

theorem hexagonLiquidWitness_def (u : ℝ × ℝ) :
    hexagonLiquidWitness u =
      max (hexagonLowerWitness u)
        (min (hexagonUpperWitness u) ((2 / 3 : ℝ) * u.1 - (1 / 3 : ℝ) * u.2 + 1 / 2)) := by
  rfl

private lemma volume_zero_lines :
    volume ({u : ℝ × ℝ | u.1 = 0} ∪ {u : ℝ × ℝ | u.2 = 0} ∪ {u : ℝ × ℝ | u.1 - u.2 = 0}) = 0 := by
  let L₁ : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)
  let L₂ : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)
  let L₃ : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ)
  have h1 : (L₁ : Set (ℝ × ℝ)) = {u : ℝ × ℝ | u.1 = 0} := rfl
  have h2 : (L₂ : Set (ℝ × ℝ)) = {u : ℝ × ℝ | u.2 = 0} := rfl
  have h3 : (L₃ : Set (ℝ × ℝ)) = {u : ℝ × ℝ | u.1 - u.2 = 0} := rfl
  have hne1 : L₁ ≠ ⊤ := fun h ↦ by
    have hmem : ((1 : ℝ), (0 : ℝ)) ∈ L₁ := h.symm ▸ Submodule.mem_top
    simp [L₁] at hmem
  have hne2 : L₂ ≠ ⊤ := fun h ↦ by
    have hmem : ((0 : ℝ), (1 : ℝ)) ∈ L₂ := h.symm ▸ Submodule.mem_top
    simp [L₂] at hmem
  have hne3 : L₃ ≠ ⊤ := fun h ↦ by
    have hmem : ((1 : ℝ), (0 : ℝ)) ∈ L₃ := h.symm ▸ Submodule.mem_top
    simp [L₃] at hmem
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hm1 : volume {u : ℝ × ℝ | u.1 = 0} = 0 := h1 ▸ Measure.addHaar_submodule volume L₁ hne1
  have hm2 : volume {u : ℝ × ℝ | u.2 = 0} = 0 := h2 ▸ Measure.addHaar_submodule volume L₂ hne2
  have hm3 : volume {u : ℝ × ℝ | u.1 - u.2 = 0} = 0 :=
    h3 ▸ Measure.addHaar_submodule volume L₃ hne3
  exact measure_union_null (measure_union_null hm1 hm2) hm3

private lemma gradientPair_linear_const (a b c : ℝ) (u : ℝ × ℝ) :
    gradientPair (fun x : ℝ × ℝ ↦ a * x.1 + b * x.2 + c) u = (a, b) := by
  let L : (ℝ × ℝ) →L[ℝ] ℝ :=
    a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfd : HasFDerivAt (fun x : ℝ × ℝ ↦ a * x.1 + b * x.2 + c) L u := by
    have h1 : HasFDerivAt (fun x : ℝ × ℝ ↦ L x + c) L u :=
      (L.hasFDerivAt (x := u)).add_const c
    convert h1 using 1
    ext x
    simp [L]
  rw [gradientPair_def, hfd.fderiv]
  ext <;> simp [L]

private lemma hexagonLowerWitness_eq (u : ℝ × ℝ) :
    hexagonLowerWitness u = max 0 (max u.1 (u.1 - u.2)) := rfl

private lemma hexagonUpperWitness_eq (u : ℝ × ℝ) :
    hexagonUpperWitness u = min 1 (min (u.1 + 1) (u.1 - u.2 + 1)) := rfl

private lemma hexagonLowerWitness_gradientPair_ae_frozen :
    ∀ᵐ u ∂volume, gradientPair hexagonLowerWitness u ∉ liquidSlopeTriangle := by
  filter_upwards [compl_mem_ae_iff.mpr volume_zero_lines] with u hu
  simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or] at hu
  rcases hu with ⟨⟨hu1, hu2⟩, hu12⟩
  by_cases h1 : 0 < u.1
  · by_cases h2 : 0 < u.2
    · have hopen : IsOpen {x : ℝ × ℝ | 0 < x.1 ∧ 0 < x.2} :=
        (isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_const continuous_snd)
      have heq : hexagonLowerWitness =ᶠ[𝓝 u] (fun x : ℝ × ℝ ↦ 1 * x.1 + 0 * x.2 + 0) := by
        filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with x ⟨hx1, hx2⟩
        rw [hexagonLowerWitness_eq, max_eq_right (le_max_of_le_left hx1.le),
          max_eq_left (by linarith)]
        ring
      have hgp : gradientPair hexagonLowerWitness u = (1, 0) := by
        rw [gradientPair_def, heq.fderiv_eq]
        simpa [gradientPair_def] using gradientPair_linear_const 1 0 0 u
      rw [hgp, mem_liquidSlopeTriangle]
      norm_num
    · have h2' : u.2 < 0 := lt_of_le_of_ne (le_of_not_gt h2) hu2
      have hopen : IsOpen {x : ℝ × ℝ | 0 < x.1 ∧ x.2 < 0} :=
        (isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_snd continuous_const)
      have heq : hexagonLowerWitness =ᶠ[𝓝 u] (fun x : ℝ × ℝ ↦ 1 * x.1 + (-1) * x.2 + 0) := by
        filter_upwards [hopen.mem_nhds ⟨h1, h2'⟩] with x ⟨hx1, hx2⟩
        rw [hexagonLowerWitness_eq, max_eq_right (le_max_of_le_right (by linarith)),
          max_eq_right (by linarith)]
        ring
      have hgp : gradientPair hexagonLowerWitness u = (1, -1) := by
        rw [gradientPair_def, heq.fderiv_eq]
        simpa [gradientPair_def] using gradientPair_linear_const 1 (-1) 0 u
      rw [hgp, mem_liquidSlopeTriangle]
      norm_num
  · have h1' : u.1 < 0 := lt_of_le_of_ne (le_of_not_gt h1) hu1
    by_cases h12 : 0 < u.1 - u.2
    · have hopen : IsOpen {x : ℝ × ℝ | x.1 < 0 ∧ 0 < x.1 - x.2} :=
        (isOpen_lt continuous_fst continuous_const).inter
          (isOpen_lt continuous_const (continuous_fst.sub continuous_snd))
      have heq : hexagonLowerWitness =ᶠ[𝓝 u] (fun x : ℝ × ℝ ↦ 1 * x.1 + (-1) * x.2 + 0) := by
        filter_upwards [hopen.mem_nhds ⟨h1', h12⟩] with x ⟨hx1, hx12⟩
        rw [hexagonLowerWitness_eq, max_eq_right (le_max_of_le_right hx12.le),
          max_eq_right (by linarith)]
        ring
      have hgp : gradientPair hexagonLowerWitness u = (1, -1) := by
        rw [gradientPair_def, heq.fderiv_eq]
        simpa [gradientPair_def] using gradientPair_linear_const 1 (-1) 0 u
      rw [hgp, mem_liquidSlopeTriangle]
      norm_num
    · have h12' : u.1 - u.2 < 0 := lt_of_le_of_ne (le_of_not_gt h12) hu12
      have hopen : IsOpen {x : ℝ × ℝ | x.1 < 0 ∧ x.1 - x.2 < 0} :=
        (isOpen_lt continuous_fst continuous_const).inter
          (isOpen_lt (continuous_fst.sub continuous_snd) continuous_const)
      have heq : hexagonLowerWitness =ᶠ[𝓝 u] (fun x : ℝ × ℝ ↦ 0 * x.1 + 0 * x.2 + 0) := by
        filter_upwards [hopen.mem_nhds ⟨h1', h12'⟩] with x ⟨hx1, hx12⟩
        rw [hexagonLowerWitness_eq, max_eq_left (max_le hx1.le hx12.le)]
        ring
      have hgp : gradientPair hexagonLowerWitness u = (0, 0) := by
        rw [gradientPair_def, heq.fderiv_eq]
        simp
      rw [hgp, mem_liquidSlopeTriangle]
      norm_num

private lemma hexagonUpperWitness_gradientPair_ae_frozen :
    ∀ᵐ u ∂volume, gradientPair hexagonUpperWitness u ∉ liquidSlopeTriangle := by
  filter_upwards [compl_mem_ae_iff.mpr volume_zero_lines] with u hu
  simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or] at hu
  rcases hu with ⟨⟨hu1, hu2⟩, hu12⟩
  by_cases h1 : 0 < u.1
  · by_cases h12 : 0 < u.1 - u.2
    · have hopen : IsOpen {x : ℝ × ℝ | 0 < x.1 ∧ 0 < x.1 - x.2} :=
        (isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_const (continuous_fst.sub continuous_snd))
      have heq : hexagonUpperWitness =ᶠ[𝓝 u] (fun x : ℝ × ℝ ↦ 0 * x.1 + 0 * x.2 + 1) := by
        filter_upwards [hopen.mem_nhds ⟨h1, h12⟩] with x ⟨hx1, hx12⟩
        rw [hexagonUpperWitness_eq, min_eq_left (le_min (by linarith) (by linarith))]
        ring
      have hgp : gradientPair hexagonUpperWitness u = (0, 0) := by
        rw [gradientPair_def, heq.fderiv_eq]
        simp
      rw [hgp, mem_liquidSlopeTriangle]
      norm_num
    · have h12' : u.1 - u.2 < 0 := lt_of_le_of_ne (le_of_not_gt h12) hu12
      have hopen : IsOpen {x : ℝ × ℝ | 0 < x.1 ∧ x.1 - x.2 < 0} :=
        (isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt (continuous_fst.sub continuous_snd) continuous_const)
      have heq : hexagonUpperWitness =ᶠ[𝓝 u] (fun x : ℝ × ℝ ↦ 1 * x.1 + (-1) * x.2 + 1) := by
        filter_upwards [hopen.mem_nhds ⟨h1, h12'⟩] with x ⟨hx1, hx12⟩
        rw [hexagonUpperWitness_eq, min_eq_right (le_trans (min_le_right _ _) (by linarith)),
          min_eq_right (by linarith)]
        ring
      have hgp : gradientPair hexagonUpperWitness u = (1, -1) := by
        rw [gradientPair_def, heq.fderiv_eq]
        simpa [gradientPair_def] using gradientPair_linear_const 1 (-1) 1 u
      rw [hgp, mem_liquidSlopeTriangle]
      norm_num
  · have h1' : u.1 < 0 := lt_of_le_of_ne (le_of_not_gt h1) hu1
    by_cases h2 : 0 < u.2
    · have hopen : IsOpen {x : ℝ × ℝ | x.1 < 0 ∧ 0 < x.2} :=
        (isOpen_lt continuous_fst continuous_const).inter
          (isOpen_lt continuous_const continuous_snd)
      have heq : hexagonUpperWitness =ᶠ[𝓝 u] (fun x : ℝ × ℝ ↦ 1 * x.1 + (-1) * x.2 + 1) := by
        filter_upwards [hopen.mem_nhds ⟨h1', h2⟩] with x ⟨hx1, hx2⟩
        rw [hexagonUpperWitness_eq, min_eq_right (le_trans (min_le_right _ _) (by linarith)),
          min_eq_right (by linarith)]
        ring
      have hgp : gradientPair hexagonUpperWitness u = (1, -1) := by
        rw [gradientPair_def, heq.fderiv_eq]
        simpa [gradientPair_def] using gradientPair_linear_const 1 (-1) 1 u
      rw [hgp, mem_liquidSlopeTriangle]
      norm_num
    · have h2' : u.2 < 0 := lt_of_le_of_ne (le_of_not_gt h2) hu2
      have hopen : IsOpen {x : ℝ × ℝ | x.1 < 0 ∧ x.2 < 0} :=
        (isOpen_lt continuous_fst continuous_const).inter
          (isOpen_lt continuous_snd continuous_const)
      have heq : hexagonUpperWitness =ᶠ[𝓝 u] (fun x : ℝ × ℝ ↦ 1 * x.1 + 0 * x.2 + 1) := by
        filter_upwards [hopen.mem_nhds ⟨h1', h2'⟩] with x ⟨hx1, hx2⟩
        rw [hexagonUpperWitness_eq, min_eq_right (le_trans (min_le_left _ _) (by linarith)),
          min_eq_left (by linarith)]
        ring
      have hgp : gradientPair hexagonUpperWitness u = (1, 0) := by
        rw [gradientPair_def, heq.fderiv_eq]
        simpa [gradientPair_def] using gradientPair_linear_const 1 0 1 u
      rw [hgp, mem_liquidSlopeTriangle]
      norm_num

/-- The lower extreme obstacle `hexagonLowerWitness` is frozen a.e. and has zero entropy on
`continuumUnitHexagon`. -/
theorem lozengeEntropy_hexagonLowerWitness_eq_zero :
    lozengeEntropy continuumUnitHexagon hexagonLowerWitness = 0 := by
  rw [lozengeEntropy_def]
  refine MeasureTheory.integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae hexagonLowerWitness_gradientPair_ae_frozen] with u hu
  exact lozengeSurfaceTension_eq_zero_of_notMem_liquidSlopeTriangle hu

/-- The upper extreme obstacle `hexagonUpperWitness` is frozen a.e. and has zero entropy on
`continuumUnitHexagon`. -/
theorem lozengeEntropy_hexagonUpperWitness_eq_zero :
    lozengeEntropy continuumUnitHexagon hexagonUpperWitness = 0 := by
  rw [lozengeEntropy_def]
  refine MeasureTheory.integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae hexagonUpperWitness_gradientPair_ae_frozen] with u hu
  exact lozengeSurfaceTension_eq_zero_of_notMem_liquidSlopeTriangle hu

/-- `hexagonLiquidWitness` belongs to `admissibleExtensions continuumUnitHexagon
hexagonLowerWitness`. -/
theorem hexagonLiquidWitness_mem_admissibleExtensions :
    hexagonLiquidWitness ∈ admissibleExtensions continuumUnitHexagon hexagonLowerWitness := by
  have hAdm : IsAdmissibleHeight continuumUnitHexagon hexagonLiquidWitness := by
    refine isAdmissibleHeight_of_asymmetricSlopeGauge _ fun u v ↦ ?_
    have hL : hexagonLowerWitness u - hexagonLowerWitness v ≤ asymmetricSlopeGauge (u - v) := by
      rw [hexagonLowerWitness_eq, hexagonLowerWitness_eq, asymmetricSlopeGauge_def]
      simp only [max_def, Prod.fst_sub, Prod.snd_sub]
      split_ifs <;> linarith
    have hU : hexagonUpperWitness u - hexagonUpperWitness v ≤ asymmetricSlopeGauge (u - v) := by
      rw [hexagonUpperWitness_eq, hexagonUpperWitness_eq, asymmetricSlopeGauge_def]
      simp only [min_def, max_def, Prod.fst_sub, Prod.snd_sub]
      split_ifs <;> linarith
    have hA : ((2 / 3 : ℝ) * u.1 - (1 / 3 : ℝ) * u.2 + 1 / 2) -
        ((2 / 3 : ℝ) * v.1 - (1 / 3 : ℝ) * v.2 + 1 / 2) ≤ asymmetricSlopeGauge (u - v) := by
      have hp : ((2 / 3 : ℝ), (-1 / 3 : ℝ)) ∈ closedSlopeTriangle := by
        rw [mem_closedSlopeTriangle]; norm_num
      have hinner := inner_le_asymmetricSlopeGauge hp (u - v)
      simp only [Prod.fst_sub, Prod.snd_sub] at hinner
      linarith
    have hmin : min (hexagonUpperWitness u) ((2 / 3 : ℝ) * u.1 - (1 / 3 : ℝ) * u.2 + 1 / 2) -
        min (hexagonUpperWitness v) ((2 / 3 : ℝ) * v.1 - (1 / 3 : ℝ) * v.2 + 1 / 2) ≤
        asymmetricSlopeGauge (u - v) := by
      simp only [min_def]
      split_ifs <;> linarith
    rw [hexagonLiquidWitness_def, hexagonLiquidWitness_def]
    simp only [max_def]
    split_ifs <;> linarith
  refine ⟨hAdm, fun w hw ↦ ?_⟩
  have hU_eq : hexagonUpperWitness w = hexagonLowerWitness w :=
    obstacleTrivialSet_continuumUnitHexagon_eq_empty.2.1.2 w hw
  rw [hexagonLiquidWitness_def, hU_eq]
  exact max_eq_left (min_le_left _ _)

/-- `hexagonLiquidWitness` has strictly positive entropy on `continuumUnitHexagon` (bounded below
by `(1 / 16) * lozengeSurfaceTension (2 / 3, -1 / 3)`). -/
theorem lozengeEntropy_hexagonLiquidWitness_pos :
    0 < lozengeEntropy continuumUnitHexagon hexagonLiquidWitness := by
  let Q : Set (ℝ × ℝ) := Ioo (-1 / 8 : ℝ) (1 / 8) ×ˢ Ioo (-1 / 8 : ℝ) (1 / 8)
  have hQ_open : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
  have hQ_sub : Q ⊆ continuumUnitHexagon := by
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    change triangularRealNorm (x, y) < 1
    rw [triangularRealNorm_mk]
    refine max_lt (max_lt ?_ ?_) ?_ <;> rw [abs_lt] <;> constructor <;> linarith
  have hHex_bdd : Bornology.IsBounded continuumUnitHexagon := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
    refine ⟨1, fun u hu ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    have hlt : triangularRealNorm u < 1 := hu
    rw [triangularRealNorm_def] at hlt
    have h1 : |u.1| ≤ 1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hlt.le
    have h2 : |u.2| ≤ 1 := ((le_max_right _ _).trans (le_max_left _ _)).trans hlt.le
    simpa [Real.norm_eq_abs] using max_le h1 h2
  have hQ_eq : ∀ u ∈ Q, gradientPair hexagonLiquidWitness u = (2 / 3, -1 / 3) := by
    intro u hu
    have heq : hexagonLiquidWitness =ᶠ[𝓝 u]
        (fun x : ℝ × ℝ ↦ (2 / 3 : ℝ) * x.1 + (-1 / 3 : ℝ) * x.2 + 1 / 2) := by
      filter_upwards [hQ_open.mem_nhds hu] with x ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      rw [hexagonLiquidWitness_def]
      have hL_lt : hexagonLowerWitness x ≤ 1 / 4 := by
        rw [hexagonLowerWitness_eq]
        exact max_le (by norm_num) (max_le (by linarith) (by linarith))
      have hU_gt : 3 / 4 ≤ hexagonUpperWitness x := by
        rw [hexagonUpperWitness_eq]
        exact le_min (by norm_num) (le_min (by linarith) (by linarith))
      have hA_lo : 1 / 4 ≤ (2 / 3 : ℝ) * x.1 - (1 / 3 : ℝ) * x.2 + 1 / 2 := by linarith
      have hA_hi : (2 / 3 : ℝ) * x.1 - (1 / 3 : ℝ) * x.2 + 1 / 2 ≤ 3 / 4 := by linarith
      rw [min_eq_right (hA_hi.trans hU_gt), max_eq_right (hL_lt.trans hA_lo)]
      ring
    rw [gradientPair_def, heq.fderiv_eq]
    simpa [gradientPair_def] using gradientPair_linear_const (2 / 3) (-1 / 3) (1 / 2) u
  have hint_hex := integrableOn_lozengeSurfaceTension_gradientPair hHex_bdd hexagonLiquidWitness
  have hmono : ∫ z in Q, lozengeSurfaceTension (gradientPair hexagonLiquidWitness z) ≤
      ∫ z in continuumUnitHexagon, lozengeSurfaceTension (gradientPair hexagonLiquidWitness z) :=
    MeasureTheory.setIntegral_mono_set hint_hex
      (Eventually.of_forall fun _ ↦ lozengeSurfaceTension_nonneg _)
      (Eventually.of_forall hQ_sub)
  have hQ_int : ∫ z in Q, lozengeSurfaceTension (gradientPair hexagonLiquidWitness z) =
      lozengeSurfaceTension (2 / 3, -1 / 3) * volume.real Q := by
    rw [MeasureTheory.setIntegral_congr_fun hQ_open.measurableSet fun z hz ↦ by rw [hQ_eq z hz],
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
  have hQ_vol : volume.real Q = 1 / 16 := by
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    norm_num [ENNReal.toReal_mul]
  have hpos_bary : 0 < lozengeSurfaceTension (2 / 3, -1 / 3) :=
    lozengeSurfaceTension_pos_of_mem_liquidSlopeTriangle (by rw [mem_liquidSlopeTriangle]; norm_num)
  rw [lozengeEntropy_def]
  have hpos_Q : 0 < lozengeSurfaceTension (2 / 3, -1 / 3) * volume.real Q := by
    rw [hQ_vol]
    positivity
  linarith

/-- Concrete non-degenerate variational entropy witness on `continuumUnitHexagon`:
both extreme obstacles `hexagonLowerWitness` and `hexagonUpperWitness` are admissible with zero
entropy, whereas `hexagonLiquidWitness` is admissible with strictly positive entropy (showing in
particular that neither extreme obstacle maximizes `lozengeEntropy continuumUnitHexagon`). -/
theorem lozengeEntropy_hexagon_nondegenerate :
    hexagonLowerWitness ∈ admissibleExtensions continuumUnitHexagon hexagonLowerWitness ∧
      hexagonUpperWitness ∈ admissibleExtensions continuumUnitHexagon hexagonLowerWitness ∧
      hexagonLiquidWitness ∈ admissibleExtensions continuumUnitHexagon hexagonLowerWitness ∧
      lozengeEntropy continuumUnitHexagon hexagonLowerWitness = 0 ∧
      lozengeEntropy continuumUnitHexagon hexagonUpperWitness = 0 ∧
      0 < lozengeEntropy continuumUnitHexagon hexagonLiquidWitness :=
  ⟨obstacleTrivialSet_continuumUnitHexagon_eq_empty.1,
    obstacleTrivialSet_continuumUnitHexagon_eq_empty.2.1,
    hexagonLiquidWitness_mem_admissibleExtensions,
    lozengeEntropy_hexagonLowerWitness_eq_zero,
    lozengeEntropy_hexagonUpperWitness_eq_zero,
    lozengeEntropy_hexagonLiquidWitness_pos⟩

end PaperLib.Combinatorics.LozengeTiling
