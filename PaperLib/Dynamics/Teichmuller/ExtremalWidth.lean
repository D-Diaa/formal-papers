module

public import PaperLib.Analysis.Quasiconformal.CurveFamily
public import PaperLib.Analysis.Quasiconformal.Modulus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Calculus.DensityLength

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Ahlfors–Beurling Extremal Width and Extremal Length

This module develops the Ahlfors–Beurling theory of extremal width (conformal modulus) and
extremal length for $C^1$ path families on subsets of $\mathbb{C}$ under standard Lean axioms,
bridged to `PaperLib.Analysis.Quasiconformal.CurveFamily`,
`PaperLib.Analysis.Quasiconformal.Modulus`, and `TauCeti.Analysis.Calculus.DensityLength`.

## Main Definitions

- `Dynamics.IsC1PathIn`: $C^1$ paths on $[0, 1]$ mapping into $\Omega \subseteq \mathbb{C}$.
- `Dynamics.pathMetricLength`: the $\rho$-length $\int_0^1 \rho(\gamma(t)) \|\gamma'(t)\| \, dt$.
- `Dynamics.IsAdmissiblePathDensity`: Borel measurable densities supported on $\Omega$
  giving every path in $\Gamma$ length at least $1$.
- `Dynamics.densityArea`: the $L^2$-area $\int_\Omega \rho(z)^2 \, d\lambda(z)$.
- `Dynamics.pathFamilyWidth`: the extremal width (conformal modulus) $\mathcal{W}(\Omega, \Gamma)$.
- `Dynamics.pathFamilyExtremalLength`: extremal length
  $\mathcal{L}(\Omega, \Gamma) = \mathcal{W}(\Omega, \Gamma)^{-1}$.
- `Dynamics.PathFamilyOverflows`: the Ahlfors–Beurling overflow (minorization) relation via
  orientation-preserving `Metric.affineSubcurve` reparametrizations.
- `Dynamics.horizSegment`, `Dynamics.horizSegmentFamily`: horizontal segment families in planar
  rectangles for non-vacuity and exact modulus witnesses.

## Main Results

- `Dynamics.pathFamilyWidth_empty`, `Dynamics.pathFamilyExtremalLength_empty`,
  `Dynamics.pathFamilyWidth_le_of_overflow`, `Dynamics.pathFamilyExtremalLength_ge_of_overflow`,
  `Dynamics.pathFamilyWidth_iUnion_le` (monotonicity, overflow/minorization, and countable
  subadditivity).
- `Dynamics.sum_pathFamilyWidth_le_of_disjoint` (Parallel Law).
- `Dynamics.sum_pathFamilyExtremalLength_le_of_series` (Series Law / Grötzsch inequality).
- Canonical bridges: `Dynamics.PathFamilyOverflows.curveFamilyMinorized`,
  `Dynamics.pathMetricLength_eq_curveELIntegral`,
  `Dynamics.pathMetricLength_ofReal_eq_ofReal_densityLength`,
  `Dynamics.pathFamilyWidth_eq_curvePModulus`.
- Rectangle modulus evaluation (`Dynamics.pathFamilyWidth_horizSegmentFamily`) and concrete
  positive/negative witnesses on planar rectangles.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

public section

namespace Dynamics

/-! ### Core Definitions and Basic API -/

/-- A $C^1$ path in a subset `Ω ⊆ ℂ` parametrized on `[0, 1]`. -/
def IsC1PathIn (Ω : Set ℂ) (γ : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧ Set.MapsTo γ (Set.Icc 0 1) Ω

theorem isC1PathIn_def (Ω : Set ℂ) (γ : ℝ → ℂ) :
    IsC1PathIn Ω γ = (ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧ Set.MapsTo γ (Set.Icc 0 1) Ω) := by
  unfold IsC1PathIn; rfl

@[simp, grind =]
theorem isC1PathIn_iff {Ω : Set ℂ} {γ : ℝ → ℂ} :
    IsC1PathIn Ω γ ↔ ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧ Set.MapsTo γ (Set.Icc 0 1) Ω := by
  rw [isC1PathIn_def]

theorem IsC1PathIn.mapsTo_Ioo {Ω : Set ℂ} {γ : ℝ → ℂ} (h : IsC1PathIn Ω γ) :
    Set.MapsTo γ (Set.Ioo 0 1) Ω :=
  (isC1PathIn_iff.mp h).2.mono_left Set.Ioo_subset_Icc_self

theorem IsC1PathIn.differentiableAt_of_mem_Ioo {Ω : Set ℂ} {γ : ℝ → ℂ}
    (h : IsC1PathIn Ω γ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ γ t := by
  have hd : DifferentiableWithinAt ℝ γ (Set.Icc 0 1) t :=
    (isC1PathIn_iff.mp h).1.differentiableOn (by simp) t (Set.Ioo_subset_Icc_self ht)
  exact hd.differentiableAt (Icc_mem_nhds ht.1 ht.2)

/-- Expressing `Metric.affineSubcurve` explicitly in terms of `a + (b - a) * t`. -/
theorem affineSubcurve_eq {X : Type*} (γ : ℝ → X) (a b : ℝ) :
    Metric.affineSubcurve γ a b = fun t ↦ γ (a + (b - a) * t) := by
  ext t
  rw [Metric.affineSubcurve_apply, AffineMap.lineMap_apply_ring']
  congr 1
  ring

theorem IsC1PathIn.affineSubcurve {Ω : Set ℂ} {γ : ℝ → ℂ} (h : IsC1PathIn Ω γ)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IsC1PathIn Ω (Metric.affineSubcurve γ a b) := by
  rw [isC1PathIn_iff] at h ⊢
  rw [affineSubcurve_eq]
  have hmaps : Set.MapsTo (fun t : ℝ ↦ a + (b - a) * t) (Set.Icc 0 1) (Set.Icc 0 1) := by
    intro t ht
    constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2, ht.1, ht.2]
  have haff : ContDiffOn ℝ 1 (fun t : ℝ ↦ a + (b - a) * t) (Set.Icc 0 1) :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
  exact ⟨h.1.comp haff hmaps, h.2.comp hmaps⟩

theorem IsC1PathIn.subcurve {Ω : Set ℂ} {γ : ℝ → ℂ} (h : IsC1PathIn Ω γ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IsC1PathIn Ω (fun t ↦ γ (a + (b - a) * t)) := by
  rw [← affineSubcurve_eq]
  exact h.affineSubcurve ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩

/-- The `ρ`-length of a path `γ : ℝ → ℂ` on `[0, 1]`. -/
noncomputable def pathMetricLength (ρ : ℂ → ℝ≥0∞) (γ : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Icc (0 : ℝ) 1, ρ (γ t) * ‖deriv γ t‖ₑ

theorem pathMetricLength_def (ρ : ℂ → ℝ≥0∞) (γ : ℝ → ℂ) :
    pathMetricLength ρ γ = ∫⁻ t in Set.Icc (0 : ℝ) 1, ρ (γ t) * ‖deriv γ t‖ₑ := by
  unfold pathMetricLength; rfl

theorem pathMetricLength_eq_Ioo (ρ : ℂ → ℝ≥0∞) (γ : ℝ → ℂ) :
    pathMetricLength ρ γ = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ρ (γ t) * ‖deriv γ t‖ₑ := by
  rw [pathMetricLength_def]
  exact setLIntegral_congr Ioo_ae_eq_Icc.symm

theorem pathMetricLength_mono {ρ₁ ρ₂ : ℂ → ℝ≥0∞} (h : ∀ z, ρ₁ z ≤ ρ₂ z) (γ : ℝ → ℂ) :
    pathMetricLength ρ₁ γ ≤ pathMetricLength ρ₂ γ := by
  rw [pathMetricLength_def, pathMetricLength_def]
  exact lintegral_mono fun t ↦ mul_le_mul_left (h (γ t)) _

theorem pathMetricLength_const_mul {c : ℝ≥0∞} (hc : c ≠ ⊤) (ρ : ℂ → ℝ≥0∞) (γ : ℝ → ℂ) :
    pathMetricLength (fun z ↦ c * ρ z) γ = c * pathMetricLength ρ γ := by
  rw [pathMetricLength_def, pathMetricLength_def, ← lintegral_const_mul' c _ hc]
  congr 1; ext t; ring

/-- A Borel measurable density `ρ : ℂ → ℝ≥0∞` supported on `Ω` is admissible for `Γ` if every
path `γ ∈ Γ` has `ρ`-length at least `1`. -/
def IsAdmissiblePathDensity (Ω : Set ℂ) (Γ : Set (ℝ → ℂ)) (ρ : ℂ → ℝ≥0∞) : Prop :=
  Measurable ρ ∧ (∀ z, z ∉ Ω → ρ z = 0) ∧ ∀ γ ∈ Γ, 1 ≤ pathMetricLength ρ γ

theorem isAdmissiblePathDensity_def (Ω : Set ℂ) (Γ : Set (ℝ → ℂ)) (ρ : ℂ → ℝ≥0∞) :
    IsAdmissiblePathDensity Ω Γ ρ =
      (Measurable ρ ∧ (∀ z, z ∉ Ω → ρ z = 0) ∧ ∀ γ ∈ Γ, 1 ≤ pathMetricLength ρ γ) := by
  unfold IsAdmissiblePathDensity; rfl

@[simp, grind =]
theorem isAdmissiblePathDensity_iff {Ω : Set ℂ} {Γ : Set (ℝ → ℂ)} {ρ : ℂ → ℝ≥0∞} :
    IsAdmissiblePathDensity Ω Γ ρ ↔
      Measurable ρ ∧ (∀ z, z ∉ Ω → ρ z = 0) ∧ ∀ γ ∈ Γ, 1 ≤ pathMetricLength ρ γ := by
  rw [isAdmissiblePathDensity_def]

/-- The `L²`-area of a density `ρ : ℂ → ℝ≥0∞` on a subset `Ω ⊆ ℂ`. -/
noncomputable def densityArea (Ω : Set ℂ) (ρ : ℂ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z in Ω, (ρ z) ^ 2

theorem densityArea_def (Ω : Set ℂ) (ρ : ℂ → ℝ≥0∞) :
    densityArea Ω ρ = ∫⁻ z in Ω, (ρ z) ^ 2 := by
  unfold densityArea; rfl

@[simp, grind =]
theorem densityArea_zero (Ω : Set ℂ) : densityArea Ω 0 = 0 := by
  simp [densityArea_def]

theorem densityArea_mono {Ω₁ Ω₂ : Set ℂ} (hΩ : Ω₁ ⊆ Ω₂) (ρ : ℂ → ℝ≥0∞) :
    densityArea Ω₁ ρ ≤ densityArea Ω₂ ρ := by
  rw [densityArea_def, densityArea_def]
  exact lintegral_mono_set hΩ

theorem densityArea_const_mul {c : ℝ≥0∞} (hc : c ≠ ⊤) (Ω : Set ℂ) (ρ : ℂ → ℝ≥0∞) :
    densityArea Ω (fun z ↦ c * ρ z) = c ^ 2 * densityArea Ω ρ := by
  rw [densityArea_def, densityArea_def, ← lintegral_const_mul' (c ^ 2) _ (ENNReal.pow_ne_top hc)]
  congr 1; ext z; ring

/-- The Ahlfors–Beurling extremal width (conformal modulus) of a path family `Γ` on `Ω`. -/
noncomputable def pathFamilyWidth (Ω : Set ℂ) (Γ : Set (ℝ → ℂ)) : ℝ≥0∞ :=
  ⨅ (ρ : ℂ → ℝ≥0∞) (_ : IsAdmissiblePathDensity Ω Γ ρ), densityArea Ω ρ

theorem pathFamilyWidth_def (Ω : Set ℂ) (Γ : Set (ℝ → ℂ)) :
    pathFamilyWidth Ω Γ =
      ⨅ (ρ : ℂ → ℝ≥0∞) (_ : IsAdmissiblePathDensity Ω Γ ρ), densityArea Ω ρ := by
  unfold pathFamilyWidth; rfl

theorem pathFamilyWidth_le_of_admissible {Ω : Set ℂ} {Γ : Set (ℝ → ℂ)} {ρ : ℂ → ℝ≥0∞}
    (hρ : IsAdmissiblePathDensity Ω Γ ρ) :
    pathFamilyWidth Ω Γ ≤ densityArea Ω ρ := by
  rw [pathFamilyWidth_def]
  exact iInf₂_le ρ hρ

theorem le_pathFamilyWidth_iff {Ω : Set ℂ} {Γ : Set (ℝ → ℂ)} {c : ℝ≥0∞} :
    c ≤ pathFamilyWidth Ω Γ ↔ ∀ ρ, IsAdmissiblePathDensity Ω Γ ρ → c ≤ densityArea Ω ρ := by
  rw [pathFamilyWidth_def, le_iInf₂_iff]

/-- The Ahlfors–Beurling extremal length of a path family `Γ` on `Ω`, reciprocal to width. -/
noncomputable def pathFamilyExtremalLength (Ω : Set ℂ) (Γ : Set (ℝ → ℂ)) : ℝ≥0∞ :=
  (pathFamilyWidth Ω Γ)⁻¹

theorem pathFamilyExtremalLength_def (Ω : Set ℂ) (Γ : Set (ℝ → ℂ)) :
    pathFamilyExtremalLength Ω Γ = (pathFamilyWidth Ω Γ)⁻¹ := by
  unfold pathFamilyExtremalLength; rfl

/-- Width-length duality: extremal width is the reciprocal of extremal length. -/
theorem pathFamilyWidth_eq_inv_extremalLength (Ω : Set ℂ) (Γ : Set (ℝ → ℂ)) :
    pathFamilyWidth Ω Γ = (pathFamilyExtremalLength Ω Γ)⁻¹ := by
  rw [pathFamilyExtremalLength_def, inv_inv]

/-- Width-length duality in product form when width is positive and finite. -/
theorem pathFamilyWidth_mul_extremalLength_eq_one {Ω : Set ℂ} {Γ : Set (ℝ → ℂ)}
    (h0 : pathFamilyWidth Ω Γ ≠ 0) (htop : pathFamilyWidth Ω Γ ≠ ⊤) :
    pathFamilyWidth Ω Γ * pathFamilyExtremalLength Ω Γ = 1 := by
  rw [pathFamilyExtremalLength_def]
  exact ENNReal.mul_inv_cancel h0 htop

/-- Extremal length lower bound from any admissible density:
`(densityArea Ω ρ)⁻¹ ≤ pathFamilyExtremalLength Ω Γ`. -/
theorem inv_densityArea_le_pathFamilyExtremalLength {Ω : Set ℂ} {Γ : Set (ℝ → ℂ)}
    {ρ : ℂ → ℝ≥0∞} (hρ : IsAdmissiblePathDensity Ω Γ ρ) :
    (densityArea Ω ρ)⁻¹ ≤ pathFamilyExtremalLength Ω Γ := by
  rw [pathFamilyExtremalLength_def, ENNReal.inv_le_inv]
  exact pathFamilyWidth_le_of_admissible hρ

/-- `Γ₁` overflows (is minorized by) `Γ₂` if every `γ₁ ∈ Γ₁` contains an orientation-preserving
`Metric.affineSubcurve` belonging to `Γ₂`. -/
def PathFamilyOverflows (Γ₁ Γ₂ : Set (ℝ → ℂ)) : Prop :=
  ∀ γ₁ ∈ Γ₁, ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ Metric.affineSubcurve γ₁ a b ∈ Γ₂

theorem pathFamilyOverflows_def (Γ₁ Γ₂ : Set (ℝ → ℂ)) :
    PathFamilyOverflows Γ₁ Γ₂ =
      (∀ γ₁ ∈ Γ₁, ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ Metric.affineSubcurve γ₁ a b ∈ Γ₂) := by
  unfold PathFamilyOverflows; rfl

@[simp, grind =]
theorem pathFamilyOverflows_iff {Γ₁ Γ₂ : Set (ℝ → ℂ)} :
    PathFamilyOverflows Γ₁ Γ₂ ↔
      ∀ γ₁ ∈ Γ₁, ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ Metric.affineSubcurve γ₁ a b ∈ Γ₂ := by
  rw [pathFamilyOverflows_def]

theorem pathFamilyOverflows_iff_subcurve {Γ₁ Γ₂ : Set (ℝ → ℂ)} :
    PathFamilyOverflows Γ₁ Γ₂ ↔
      ∀ γ₁ ∈ Γ₁, ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
        (fun t ↦ γ₁ (a + (b - a) * t)) ∈ Γ₂ := by
  simp only [pathFamilyOverflows_iff, affineSubcurve_eq]

theorem pathFamilyOverflows_of_subset {Γ₁ Γ₂ : Set (ℝ → ℂ)} (h : Γ₁ ⊆ Γ₂) :
    PathFamilyOverflows Γ₁ Γ₂ := by
  intro γ₁ hγ₁
  refine ⟨0, 1, le_rfl, zero_le_one, le_rfl, ?_⟩
  simpa using h hγ₁

theorem PathFamilyOverflows.refl (Γ : Set (ℝ → ℂ)) : PathFamilyOverflows Γ Γ :=
  pathFamilyOverflows_of_subset Subset.rfl

theorem PathFamilyOverflows.trans {Γ₁ Γ₂ Γ₃ : Set (ℝ → ℂ)}
    (h₁₂ : PathFamilyOverflows Γ₁ Γ₂) (h₂₃ : PathFamilyOverflows Γ₂ Γ₃) :
    PathFamilyOverflows Γ₁ Γ₃ := by
  intro γ₁ hγ₁
  rcases h₁₂ γ₁ hγ₁ with ⟨a₁, b₁, ha₁, hab₁, hb₁, hγ₂⟩
  rcases h₂₃ _ hγ₂ with ⟨a₂, b₂, ha₂, hab₂, hb₂, hγ₃⟩
  rw [Metric.affineSubcurve_affineSubcurve] at hγ₃
  refine ⟨AffineMap.lineMap a₁ b₁ a₂, AffineMap.lineMap a₁ b₁ b₂, ?_, ?_, ?_, hγ₃⟩
  · exact ((convex_Icc (0 : ℝ) 1).lineMap_mem ⟨ha₁, hab₁.trans hb₁⟩ ⟨ha₁.trans hab₁, hb₁⟩
      ⟨ha₂, hab₂.trans hb₂⟩).1
  · simp only [AffineMap.lineMap_apply_ring']
    nlinarith [hab₁, hab₂]
  · exact ((convex_Icc (0 : ℝ) 1).lineMap_mem ⟨ha₁, hab₁.trans hb₁⟩ ⟨ha₁.trans hab₁, hb₁⟩
      ⟨ha₂.trans hab₂, hb₂⟩).2

/-! ### Change of Variables on Subcurves and Overflow / Monotonicity Laws -/

private lemma deriv_comp_affine (γ : ℝ → ℂ) (a c t : ℝ) (hc : c ≠ 0) :
    deriv (fun s : ℝ ↦ γ (a + c * s)) t = c • deriv γ (a + c * t) := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a + c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c |>.const_add a
  by_cases hd : DifferentiableAt ℝ γ (a + c * t)
  · have hcomp := HasDerivAt.scomp t hd.hasDerivAt hlin
    exact hcomp.deriv
  · have hnot : ¬ DifferentiableAt ℝ (fun s : ℝ ↦ γ (a + c * s)) t := by
      intro hds
      have hlin' : HasDerivAt (fun u : ℝ ↦ (u - a) / c) c⁻¹ (a + c * t) := by
        simpa [sub_eq_add_neg, div_eq_mul_inv] using
          ((hasDerivAt_id (a + c * t)).sub_const a).div_const c
      have ht_eq : (a + c * t - a) / c = t := by field_simp [hc]; ring
      have hds' : DifferentiableAt ℝ (fun s : ℝ ↦ γ (a + c * s)) ((a + c * t - a) / c) :=
        ht_eq.symm ▸ hds
      have hcomp' := hds'.comp (a + c * t) hlin'.differentiableAt
      have hback : ((fun s : ℝ ↦ γ (a + c * s)) ∘ fun u : ℝ ↦ (u - a) / c) = γ := by
        ext u
        dsimp
        field_simp [hc]
        ring_nf
      rw [hback] at hcomp'
      exact hd hcomp'
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hd, smul_zero]

private lemma pathMetricLength_affineSubcurve_le (ρ : ℂ → ℝ≥0∞) (γ : ℝ → ℂ)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    pathMetricLength ρ (Metric.affineSubcurve γ a b) ≤ pathMetricLength ρ γ := by
  rw [affineSubcurve_eq]
  rcases eq_or_ne b a with rfl | hab_ne
  · simp [pathMetricLength_def]
  · set c : ℝ := b - a
    have hc : c ≠ 0 := sub_ne_zero.mpr hab_ne
    rw [pathMetricLength_eq_Ioo, pathMetricLength_eq_Ioo]
    set φ : ℝ → ℝ := fun t ↦ a + c * t
    have hφ_inj : InjOn φ (Set.Ioo 0 1) := fun t₁ _ t₂ _ ht ↦
      mul_left_cancel₀ hc (add_left_cancel ht)
    have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt φ c (Set.Ioo 0 1) t := fun t _ ↦
      (by simpa [φ] using (hasDerivAt_id t).const_mul c |>.const_add a :
        HasDerivAt φ c t).hasDerivWithinAt
    have himg : φ '' Set.Ioo 0 1 ⊆ Set.Ioo 0 1 := by
      rintro u ⟨t, ht, rfl⟩
      dsimp [φ]
      rcases lt_or_gt_of_ne hab_ne with hlt | hgt
      · have hcneg : c < 0 := sub_neg.mpr hlt
        constructor <;> nlinarith [ha.2, hb.1, ht.1, ht.2, hcneg]
      · have hcpos : 0 < c := sub_pos.mpr hgt
        constructor <;> nlinarith [ha.1, hb.2, ht.1, ht.2, hcpos]
    calc ∫⁻ t in Set.Ioo (0 : ℝ) 1, ρ (γ (φ t)) * ‖deriv (fun s ↦ γ (φ s)) t‖ₑ
      _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal |c| * (ρ (γ (φ t)) * ‖deriv γ (φ t)‖ₑ) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
          rw [deriv_comp_affine γ a c t hc, eNorm_smul, Real.eNorm_eq_ofReal_abs]
          ring
      _ = ∫⁻ u in φ '' Set.Ioo (0 : ℝ) 1, ρ (γ u) * ‖deriv γ u‖ₑ := by
          rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hφ_deriv hφ_inj
            (fun u ↦ ρ (γ u) * ‖deriv γ u‖ₑ)]
      _ ≤ ∫⁻ u in Set.Ioo (0 : ℝ) 1, ρ (γ u) * ‖deriv γ u‖ₑ :=
          lintegral_mono_set himg

@[simp, grind =]
theorem pathFamilyWidth_empty (Ω : Set ℂ) : pathFamilyWidth Ω ∅ = 0 := by
  apply le_antisymm _ bot_le
  calc pathFamilyWidth Ω ∅
    _ ≤ densityArea Ω 0 := by
        apply pathFamilyWidth_le_of_admissible
        refine ⟨measurable_const, fun z _ ↦ rfl, fun γ hγ ↦ False.elim hγ⟩
    _ = 0 := densityArea_zero Ω

@[simp, grind =]
theorem pathFamilyExtremalLength_empty (Ω : Set ℂ) : pathFamilyExtremalLength Ω ∅ = ⊤ := by
  rw [pathFamilyExtremalLength_def, pathFamilyWidth_empty, ENNReal.inv_zero]

theorem pathFamilyWidth_le_of_overflow {Ω : Set ℂ} {Γ₁ Γ₂ : Set (ℝ → ℂ)}
    (h : PathFamilyOverflows Γ₁ Γ₂) :
    pathFamilyWidth Ω Γ₁ ≤ pathFamilyWidth Ω Γ₂ := by
  rw [le_pathFamilyWidth_iff]
  intro ρ hρ
  apply pathFamilyWidth_le_of_admissible
  refine ⟨hρ.1, hρ.2.1, fun γ₁ hγ₁ ↦ ?_⟩
  rcases (pathFamilyOverflows_iff.mp h) γ₁ hγ₁ with ⟨a, b, ha, hab, hb, hγ₂⟩
  exact (hρ.2.2 _ hγ₂).trans
    (pathMetricLength_affineSubcurve_le ρ γ₁ ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩)

theorem pathFamilyExtremalLength_ge_of_overflow {Ω : Set ℂ} {Γ₁ Γ₂ : Set (ℝ → ℂ)}
    (h : PathFamilyOverflows Γ₁ Γ₂) :
    pathFamilyExtremalLength Ω Γ₂ ≤ pathFamilyExtremalLength Ω Γ₁ := by
  rw [pathFamilyExtremalLength_def, pathFamilyExtremalLength_def, ENNReal.inv_le_inv]
  exact pathFamilyWidth_le_of_overflow h

theorem pathFamilyWidth_mono {Ω : Set ℂ} {Γ₁ Γ₂ : Set (ℝ → ℂ)} (h : Γ₁ ⊆ Γ₂) :
    pathFamilyWidth Ω Γ₁ ≤ pathFamilyWidth Ω Γ₂ :=
  pathFamilyWidth_le_of_overflow (pathFamilyOverflows_of_subset h)

theorem pathFamilyExtremalLength_anti {Ω : Set ℂ} {Γ₁ Γ₂ : Set (ℝ → ℂ)} (h : Γ₁ ⊆ Γ₂) :
    pathFamilyExtremalLength Ω Γ₂ ≤ pathFamilyExtremalLength Ω Γ₁ :=
  pathFamilyExtremalLength_ge_of_overflow (pathFamilyOverflows_of_subset h)

/-! ### Countable Subadditivity -/

private lemma ennreal_sq_rpow_half (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have h1 : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  rw [h1, ← ENNReal.rpow_ofNat, ENNReal.rpow_inv_rpow h2]

private lemma ennreal_le_rpow_half_sq {a b : ℝ≥0∞} (h : a ^ 2 ≤ b) : a ≤ b ^ (1 / 2 : ℝ) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have h1 : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  calc a = (a ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := (ENNReal.rpow_rpow_inv h2 a).symm
    _ = (a ^ 2) ^ (2 : ℝ)⁻¹ := by rw [ENNReal.rpow_ofNat]
    _ ≤ b ^ (2 : ℝ)⁻¹ := ENNReal.rpow_le_rpow h (by norm_num)
    _ = b ^ (1 / 2 : ℝ) := by rw [h1]

private lemma measurable_ennreal_rpow_const {α : Type*} [MeasurableSpace α]
    {f : α → ℝ≥0∞} (hf : Measurable f) (p : ℝ) :
    Measurable (fun x ↦ f x ^ p) :=
  (ENNReal.continuous_rpow_const (y := p)).measurable.comp hf

/-- Countable subadditivity of extremal width:
`W(Ω, ⋃ n, Γ n) ≤ ∑' n, W(Ω, Γ n)`. -/
theorem pathFamilyWidth_iUnion_le (Ω : Set ℂ) (Γ : ℕ → Set (ℝ → ℂ)) :
    pathFamilyWidth Ω (⋃ n, Γ n) ≤ ∑' n, pathFamilyWidth Ω (Γ n) := by
  by_cases htop : (∑' n, pathFamilyWidth Ω (Γ n)) = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε' : (ε : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hε.ne'
  obtain ⟨δ, hδ_pos, hδ_sum⟩ := ENNReal.exists_pos_sum_of_countable hε' ℕ
  have hex : ∀ n, ∃ ρ : ℂ → ℝ≥0∞, IsAdmissiblePathDensity Ω (Γ n) ρ ∧
      densityArea Ω ρ ≤ pathFamilyWidth Ω (Γ n) + δ n := by
    intro n
    have hwn : pathFamilyWidth Ω (Γ n) ≠ ⊤ :=
      ne_top_of_le_ne_top htop (le_tsum (fun k ↦ pathFamilyWidth Ω (Γ k)) n)
    have hlt : pathFamilyWidth Ω (Γ n) < pathFamilyWidth Ω (Γ n) + δ n :=
      ENNReal.lt_add_right hwn (ENNReal.coe_ne_zero.mpr (hδ_pos n).ne')
    rw [pathFamilyWidth_def] at hlt
    obtain ⟨ρ, hlt'⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hρ, hlt''⟩ := iInf_lt_iff.mp hlt'
    exact ⟨ρ, hρ, le_of_lt hlt''⟩
  choose ρ hρ_adm hρ_area using hex
  set ρ_sum : ℂ → ℝ≥0∞ := fun z ↦ (∑' n, (ρ n z) ^ 2) ^ (1 / 2 : ℝ)
  have hadm_sum : IsAdmissiblePathDensity Ω (⋃ n, Γ n) ρ_sum := by
    refine ⟨?_, ?_, ?_⟩
    · refine measurable_ennreal_rpow_const ?_ _
      exact Measurable.tsum fun n ↦ (hρ_adm n).1.pow_const 2
    · intro z hz
      have h0 : ∀ n, ρ n z = 0 := fun n ↦ (hρ_adm n).2.1 z hz
      simp [ρ_sum, h0]
    · intro γ hγ
      rw [Set.mem_iUnion] at hγ
      rcases hγ with ⟨n, hn⟩
      refine (hρ_adm n).2.2 γ hn |>.trans (pathMetricLength_mono (fun z ↦ ?_) γ)
      exact ennreal_le_rpow_half_sq (le_tsum (fun k ↦ (ρ k z) ^ 2) n)
  calc pathFamilyWidth Ω (⋃ n, Γ n)
    _ ≤ densityArea Ω ρ_sum := pathFamilyWidth_le_of_admissible hadm_sum
    _ = ∫⁻ z in Ω, ∑' n, (ρ n z) ^ 2 := by
        rw [densityArea_def]
        refine lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        exact ennreal_sq_rpow_half _
    _ = ∑' n, densityArea Ω (ρ n) := by
        rw [lintegral_tsum fun n ↦ ((hρ_adm n).1.pow_const 2).aemeasurable]
        rfl
    _ ≤ ∑' n, (pathFamilyWidth Ω (Γ n) + δ n) := tsum_le_tsum hρ_area
    _ = (∑' n, pathFamilyWidth Ω (Γ n)) + ∑' n, (δ n : ℝ≥0∞) := tsum_add
    _ ≤ (∑' n, pathFamilyWidth Ω (Γ n)) + ε := add_le_add_right (le_of_lt hδ_sum) _

/-! ### Parallel Law and Series Law (Grötzsch Inequality) -/

/-- Parallel Law: for finitely many pairwise disjoint Borel measurable subdomains `Ω i ⊆ Ω`
such that every `γ ∈ Γ i` stays inside `Ω i`,
`∑ i, W(Ω i, Γ i) ≤ W(Ω, ⋃ i, Γ i)`. -/
theorem sum_pathFamilyWidth_le_of_disjoint {ι : Type*} [Fintype ι]
    (Ω : Set ℂ) (Ω_sub : ι → Set ℂ) (Γ : ι → Set (ℝ → ℂ))
    (hsub : ∀ i, Ω_sub i ⊆ Ω)
    (hmeas : ∀ i, MeasurableSet (Ω_sub i))
    (hdisj : Pairwise (Function.onFun Disjoint Ω_sub))
    (hsupp : ∀ i, ∀ γ ∈ Γ i, IsC1PathIn (Ω_sub i) γ) :
    ∑ i, pathFamilyWidth (Ω_sub i) (Γ i) ≤ pathFamilyWidth Ω (⋃ i, Γ i) := by
  rw [le_pathFamilyWidth_iff]
  intro ρ hρ
  have hadm_i : ∀ i, IsAdmissiblePathDensity (Ω_sub i) (Γ i) ((Ω_sub i).indicator ρ) := fun i ↦ by
    refine ⟨hρ.1.indicator (hmeas i), fun z hz ↦ Set.indicator_of_notMem hz ρ, fun γ hγ ↦ ?_⟩
    have hlen_eq : pathMetricLength ((Ω_sub i).indicator ρ) γ = pathMetricLength ρ γ := by
      rw [pathMetricLength_def, pathMetricLength_def]
      refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
      rw [Set.indicator_of_mem ((isC1PathIn_iff.mp (hsupp i γ hγ)).2 ht)]
    exact hlen_eq.symm ▸ hρ.2.2 γ (Set.mem_iUnion.mpr ⟨i, hγ⟩)
  have hsum_le : ∑ i, pathFamilyWidth (Ω_sub i) (Γ i) ≤ ∑ i, densityArea (Ω_sub i) ρ := by
    refine Finset.sum_le_sum fun i _ ↦ (pathFamilyWidth_le_of_admissible (hadm_i i)).trans_eq ?_
    rw [densityArea_def, densityArea_def]
    exact setLIntegral_congr_fun (hmeas i) fun z hz ↦ by rw [Set.indicator_of_mem hz]
  have hunion_eq : ∑ i, densityArea (Ω_sub i) ρ = ∫⁻ z in (⋃ i, Ω_sub i), (ρ z) ^ 2 := by
    have hunion_bi : (⋃ i, Ω_sub i) = ⋃ i ∈ (Finset.univ : Finset ι), Ω_sub i := by simp
    rw [hunion_bi, lintegral_biUnion_finset (hdisj.set_pairwise _) (fun i _ ↦ hmeas i)]
    simp [densityArea_def]
  calc ∑ i, pathFamilyWidth (Ω_sub i) (Γ i)
    _ ≤ ∫⁻ z in (⋃ i, Ω_sub i), (ρ z) ^ 2 := hsum_le.trans_eq hunion_eq
    _ ≤ densityArea Ω ρ := by
        rw [densityArea_def]; exact lintegral_mono_set (Set.iUnion_subset hsub)

private lemma lintegral_finset_sum_aemeasurable {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : Measure α) (f : ι → α → ℝ≥0∞)
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma pathMetricLength_finset_sum {ι : Type*} [Fintype ι]
    (ρ : ι → ℂ → ℝ≥0∞) (hmeas : ∀ i, Measurable (ρ i))
    {γ : ℝ → ℂ} (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1)) :
    pathMetricLength (fun z ↦ ∑ i, ρ i z) γ = ∑ i, pathMetricLength (ρ i) γ := by
  rw [pathMetricLength_def]
  have hfun : (fun t ↦ (∑ i, ρ i (γ t)) * ‖deriv γ t‖ₑ) =
      fun t ↦ ∑ i, ρ i (γ t) * ‖deriv γ t‖ₑ := by ext t; rw [Finset.sum_mul]
  have hγ_ae : AEMeasurable γ (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    hγ.continuousOn.aemeasurable measurableSet_Icc
  have hderiv_ae : AEMeasurable (fun t ↦ ‖deriv γ t‖ₑ) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (measurable_eNorm.comp (measurable_deriv γ)).aemeasurable
  rw [hfun, lintegral_finset_sum_aemeasurable Finset.univ (volume.restrict (Set.Icc (0 : ℝ) 1))
    (fun i t ↦ ρ i (γ t) * ‖deriv γ t‖ₑ) fun i _ ↦
      ((hmeas i).comp_aemeasurable hγ_ae).mul hderiv_ae]
  rfl

private lemma densityArea_finset_sum_of_disjoint {ι : Type*} [Fintype ι]
    (Ω : Set ℂ) (Ω_sub : ι → Set ℂ) (hsub : ∀ i, Ω_sub i ⊆ Ω)
    (_hmeas_sub : ∀ i, MeasurableSet (Ω_sub i))
    (hdisj : Pairwise (Function.onFun Disjoint Ω_sub))
    (ρ : ι → ℂ → ℝ≥0∞) (hmeas : ∀ i, Measurable (ρ i))
    (hsupp : ∀ i, ∀ z, z ∉ Ω_sub i → ρ i z = 0) :
    densityArea Ω (fun z ↦ ∑ i, ρ i z) = ∑ i, densityArea (Ω_sub i) (ρ i) := by
  classical
  have hsq : (fun z ↦ (∑ i, ρ i z) ^ 2) = fun z ↦ ∑ i, (ρ i z) ^ 2 := funext fun z ↦ by
    by_cases hex : ∃ i₀, z ∈ Ω_sub i₀
    · rcases hex with ⟨i₀, hi₀⟩
      have hzero : ∀ j, j ≠ i₀ → ρ j z = 0 := fun j hj ↦ hsupp j z fun hzj ↦
        (hdisj hj).le_bot ⟨hzj, hi₀⟩
      rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ hzero j hj) (by simp),
        Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hzero j hj]) (by simp)]
    · push Not at hex
      simp [fun i ↦ hsupp i z (hex i)]
  rw [densityArea_def, hsq, lintegral_finset_sum_aemeasurable Finset.univ _ _
    (fun i _ ↦ ((hmeas i).pow_const 2).aemeasurable)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsupp_sq : Function.support (fun z ↦ (ρ i z) ^ 2) ⊆ Ω_sub i := fun z hz ↦
    by_contra fun hnz ↦ hz (by simp [hsupp i z hnz])
  rw [densityArea_def, setLIntegral_eq_of_support_subset (hsupp_sq.trans (hsub i)),
    setLIntegral_eq_of_support_subset hsupp_sq]

private lemma finset_sum_div_const {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) (c : ℝ≥0∞) :
    (∑ i ∈ s, f i / c) = (∑ i ∈ s, f i) / c := by
  simp_rw [ENNReal.div_eq_inv_mul, ← Finset.mul_sum]

private lemma pathFamilyWidth_le_of_series_aux {ι : Type*} [Fintype ι]
    (Ω : Set ℂ) (Ω_sub : ι → Set ℂ) (Γ : Set (ℝ → ℂ)) (Γ_sub : ι → Set (ℝ → ℂ))
    (hsub : ∀ i, Ω_sub i ⊆ Ω)
    (hmeas_sub : ∀ i, MeasurableSet (Ω_sub i))
    (hdisj : Pairwise (Function.onFun Disjoint Ω_sub))
    (hpath : ∀ γ ∈ Γ, ContDiffOn ℝ 1 γ (Set.Icc 0 1))
    (hcross : ∀ i, PathFamilyOverflows Γ (Γ_sub i)) :
    pathFamilyWidth Ω Γ ≤ (∑ i, (pathFamilyWidth (Ω_sub i) (Γ_sub i))⁻¹)⁻¹ := by
  classical
  by_cases hex0 : ∃ i₀, pathFamilyWidth (Ω_sub i₀) (Γ_sub i₀) = 0
  · rcases hex0 with ⟨i₀, hi₀⟩
    have hsum_top : (∑ i, (pathFamilyWidth (Ω_sub i) (Γ_sub i))⁻¹) = ⊤ := top_le_iff.mp <|
      calc (⊤ : ℝ≥0∞) = (pathFamilyWidth (Ω_sub i₀) (Γ_sub i₀))⁻¹ := by rw [hi₀, ENNReal.inv_zero]
        _ ≤ ∑ i, (pathFamilyWidth (Ω_sub i) (Γ_sub i))⁻¹ :=
            Finset.single_le_sum (f := fun i ↦ (pathFamilyWidth (Ω_sub i) (Γ_sub i))⁻¹)
              (fun _ _ ↦ bot_le) (Finset.mem_univ i₀)
    rw [hsum_top, ENNReal.inv_top]
    have hle0 : pathFamilyWidth Ω Γ ≤ pathFamilyWidth (Ω_sub i₀) (Γ_sub i₀) := by
      rw [le_pathFamilyWidth_iff]
      intro ρ hρ
      have hadm : IsAdmissiblePathDensity Ω Γ ρ := by
        refine ⟨hρ.1, fun z hz ↦ hρ.2.1 z fun hzi ↦ hz (hsub i₀ hzi), fun γ hγ ↦ ?_⟩
        rcases (pathFamilyOverflows_iff.mp (hcross i₀)) γ hγ with ⟨a, b, ha, hab, hb, hγi⟩
        exact (hρ.2.2 _ hγi).trans
          (pathMetricLength_affineSubcurve_le ρ γ ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩)
      have hsupp_sq : Function.support (fun z ↦ (ρ z) ^ 2) ⊆ Ω_sub i₀ := fun z hz ↦
        by_contra fun hnz ↦ hz (by simp [hρ.2.1 z hnz])
      refine (pathFamilyWidth_le_of_admissible hadm).trans_eq ?_
      rw [densityArea_def, densityArea_def,
        setLIntegral_eq_of_support_subset (hsupp_sq.trans (hsub i₀)),
        setLIntegral_eq_of_support_subset hsupp_sq]
    simpa [hi₀] using hle0
  push Not at hex0
  set S : Finset ι := Finset.univ.filter fun i ↦ pathFamilyWidth (Ω_sub i) (Γ_sub i) ≠ ⊤
  have hsum_eq : (∑ i, (pathFamilyWidth (Ω_sub i) (Γ_sub i))⁻¹) =
      ∑ i ∈ S, (pathFamilyWidth (Ω_sub i) (Γ_sub i))⁻¹ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiS ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hiS
    rw [hiS, ENNReal.inv_top]
  rw [hsum_eq]
  by_cases hS_empty : S = ∅
  · simp [hS_empty]
  have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
  have hpos : ∀ i ∈ S, 0 < pathFamilyWidth (Ω_sub i) (Γ_sub i) :=
    fun i _ ↦ pos_iff_ne_zero.mpr (hex0 i)
  have hfin : ∀ i ∈ S, pathFamilyWidth (Ω_sub i) (Γ_sub i) ≠ ⊤ :=
    fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hbound : ∀ (A : ι → ℝ≥0∞), (∀ i ∈ S, 0 < A i) → (∀ i ∈ S, A i ≠ ⊤) →
      (∀ i ∈ S, ∃ ρ, IsAdmissiblePathDensity (Ω_sub i) (Γ_sub i) ρ ∧
        densityArea (Ω_sub i) ρ ≤ A i) →
      pathFamilyWidth Ω Γ ≤ (∑ i ∈ S, (A i)⁻¹)⁻¹ := by
    intro A hA_pos hA_top hA_ex
    choose ρ_raw hρ_raw using fun (i : S) ↦ hA_ex i.1 i.2
    set ρ : ι → ℂ → ℝ≥0∞ := fun i ↦ if hi : i ∈ S then ρ_raw ⟨i, hi⟩ else 0
    have hρ_adm : ∀ i ∈ S, IsAdmissiblePathDensity (Ω_sub i) (Γ_sub i) (ρ i) := fun i hi ↦ by
      simp only [ρ, dite_eq_left hi]; exact (hρ_raw ⟨i, hi⟩).1
    have hρ_area : ∀ i ∈ S, densityArea (Ω_sub i) (ρ i) ≤ A i := fun i hi ↦ by
      simp only [ρ, dite_eq_left hi]; exact (hρ_raw ⟨i, hi⟩).2
    have hρ_meas : ∀ i, Measurable (ρ i) := fun i ↦ by
      by_cases hi : i ∈ S
      · exact (hρ_adm i hi).1
      · simp only [ρ, dite_eq_right hi]; exact measurable_const
    have hρ_supp : ∀ i, ∀ z, z ∉ Ω_sub i → ρ i z = 0 := fun i z hz ↦ by
      by_cases hi : i ∈ S
      · exact (hρ_adm i hi).2.1 z hz
      · simp [ρ, dite_eq_right hi]
    set M : ℝ≥0∞ := ∑ i ∈ S, (A i)⁻¹
    have hM_pos : 0 < M := by
      rcases hS_ne with ⟨i₀, hi₀⟩
      exact lt_of_lt_of_le (ENNReal.inv_pos.mpr (hA_top i₀ hi₀))
        (Finset.single_le_sum (f := fun i ↦ (A i)⁻¹) (fun _ _ ↦ bot_le) hi₀)
    have hM_top : M ≠ ⊤ := by
      rw [← lt_top_iff_ne_top, ENNReal.sum_lt_top]
      exact fun i hi ↦ ENNReal.inv_lt_top.mpr (hA_pos i hi)
    have hM0 : M ≠ 0 := hM_pos.ne'
    set w : ι → ℝ≥0∞ := fun i ↦ if i ∈ S then (A i)⁻¹ / M else 0
    have hw_top : ∀ i, w i ≠ ⊤ := fun i ↦ by
      by_cases hi : i ∈ S
      · simp only [w, ite_eq_left hi, ENNReal.div_eq_inv_mul]
        exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hM0)
          (ENNReal.inv_ne_top.mpr (hA_pos i hi).ne')
      · simp [w, ite_eq_right hi]
    have hw_sum : ∑ i ∈ S, w i = 1 := by
      calc ∑ i ∈ S, w i
        _ = ∑ i ∈ S, (A i)⁻¹ / M := Finset.sum_congr rfl fun i hi ↦ by simp [w, ite_eq_left hi]
        _ = M / M := finset_sum_div_const S _ M
        _ = 1 := ENNReal.div_self hM0 hM_top
    set ρ_comb : ℂ → ℝ≥0∞ := fun z ↦ ∑ i, w i * ρ i z
    have hadm_comb : IsAdmissiblePathDensity Ω Γ ρ_comb := by
      refine ⟨Finset.measurable_sum Finset.univ fun i _ ↦ (hρ_meas i).const_mul (w i),
        fun z hz ↦ Finset.sum_eq_zero fun i _ ↦ ?_, fun γ hγ ↦ ?_⟩
      · simp [hρ_supp i z (fun hmem ↦ hz (hsub i hmem))]
      · rw [pathMetricLength_finset_sum (fun i z ↦ w i * ρ i z)
          (fun i ↦ (hρ_meas i).const_mul (w i)) (hpath γ hγ)]
        have hlen_i : ∀ i ∈ S, 1 ≤ pathMetricLength (ρ i) γ := fun i hi ↦ by
          rcases (pathFamilyOverflows_iff.mp (hcross i)) γ hγ with ⟨a, b, ha, hab, hb, hγi⟩
          exact ((hρ_adm i hi).2.2 _ hγi).trans
            (pathMetricLength_affineSubcurve_le (ρ i) γ ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩)
        calc (1 : ℝ≥0∞)
          _ = ∑ i ∈ S, w i * 1 := by simp [hw_sum]
          _ ≤ ∑ i ∈ S, w i * pathMetricLength (ρ i) γ :=
              Finset.sum_le_sum fun i hi ↦ mul_le_mul_right (hlen_i i hi) (w i)
          _ = ∑ i ∈ S, pathMetricLength (fun z ↦ w i * ρ i z) γ :=
              Finset.sum_congr rfl fun i _ ↦ (pathMetricLength_const_mul (hw_top i) (ρ i) γ).symm
          _ ≤ ∑ i, pathMetricLength (fun z ↦ w i * ρ i z) γ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ bot_le
    calc pathFamilyWidth Ω Γ
      _ ≤ densityArea Ω ρ_comb := pathFamilyWidth_le_of_admissible hadm_comb
      _ = ∑ i, densityArea (Ω_sub i) (fun z ↦ w i * ρ i z) :=
          densityArea_finset_sum_of_disjoint Ω Ω_sub hsub hmeas_sub hdisj
            (fun i z ↦ w i * ρ i z) (fun i ↦ (hρ_meas i).const_mul (w i))
            (fun i z hz ↦ by simp [hρ_supp i z hz])
      _ = ∑ i ∈ S, densityArea (Ω_sub i) (fun z ↦ w i * ρ i z) := by
          symm
          exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiS ↦ by
            simp [w, hiS, densityArea_def]
      _ = ∑ i ∈ S, w i ^ 2 * densityArea (Ω_sub i) (ρ i) :=
          Finset.sum_congr rfl fun i _ ↦ densityArea_const_mul (hw_top i) (Ω_sub i) (ρ i)
      _ ≤ ∑ i ∈ S, w i ^ 2 * A i :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_right (hρ_area i hi) (w i ^ 2)
      _ = ∑ i ∈ S, (A i)⁻¹ / M ^ 2 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [w, hi, ↓reduceIte, ENNReal.div_eq_inv_mul, sq]
          have hAi0 : A i ≠ 0 := (hA_pos i hi).ne'; have hAitop : A i ≠ ∞ := hA_top i hi
          calc (M⁻¹ * (A i)⁻¹) * (M⁻¹ * (A i)⁻¹) * A i
            _ = (M⁻¹ * M⁻¹) * ((A i)⁻¹ * ((A i)⁻¹ * A i)) := by ring
            _ = (M * M)⁻¹ * (A i)⁻¹ := by
                rw [ENNReal.inv_mul_cancel hAi0 hAitop, mul_one,
                  ENNReal.mul_inv (Or.inl hM0) (Or.inl hM_top)]
      _ = M / M ^ 2 := finset_sum_div_const S _ (M ^ 2)
      _ = M⁻¹ := by
          rw [sq, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hM0) (Or.inl hM_top),
            mul_assoc, ENNReal.inv_mul_cancel hM0 hM_top, mul_one]
  rw [ENNReal.le_inv_iff_le_inv]
  by_cases hw0 : pathFamilyWidth Ω Γ = 0
  · rw [hw0, ENNReal.inv_zero]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨δ, hδ_pos, hδ_sum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.mpr hε.ne') ι
  have hex_A : ∀ i : ι, ∃ A_i : ℝ≥0∞, (i ∈ S → 0 < A_i ∧ A_i ≠ ⊤ ∧
      (pathFamilyWidth (Ω_sub i) (Γ_sub i))⁻¹ ≤ (A_i)⁻¹ + δ i ∧
      ∃ ρ, IsAdmissiblePathDensity (Ω_sub i) (Γ_sub i) ρ ∧ densityArea (Ω_sub i) ρ ≤ A_i) := by
    intro i; by_cases hi : i ∈ S
    · set w_i := pathFamilyWidth (Ω_sub i) (Γ_sub i)
      have hw_pos : 0 < w_i := hpos i hi; have hw_top : w_i ≠ ⊤ := hfin i hi
      set r : ℝ := w_i.toReal; have hr_pos : 0 < r := ENNReal.toReal_pos hw_pos.ne' hw_top
      set d : ℝ := (δ i : ℝ); have hd_pos : 0 < d := hδ_pos i
      have hex_η : ∃ η : NNReal, 0 < η ∧ w_i⁻¹ ≤ (w_i + η)⁻¹ + δ i := by
        by_cases hrd : r⁻¹ ≤ d
        · refine ⟨1, zero_lt_one, ?_⟩
          calc w_i⁻¹ = ENNReal.ofReal r⁻¹ := by
                rw [← ENNReal.ofReal_toReal hw_top, ENNReal.ofReal_inv_of_pos hr_pos]
            _ ≤ ENNReal.ofReal d := ENNReal.ofReal_le_ofReal hrd
            _ = δ i := ENNReal.ofReal_coe_nnreal
            _ ≤ (w_i + 1)⁻¹ + δ i := le_add_self
        · push Not at hrd
          have hsub_pos : 0 < r⁻¹ - d := sub_pos.mpr hrd
          set η_real : ℝ := (r⁻¹ - d)⁻¹ - r
          have hη_pos : 0 < η_real :=
            sub_pos.mpr ((lt_inv_comm₀ hr_pos hsub_pos).mpr (by linarith))
          let η : NNReal := ⟨η_real, hη_pos.le⟩
          have hr_eq : w_i = ENNReal.ofReal r := (ENNReal.ofReal_toReal hw_top).symm
          have hη_eq : (η : ℝ≥0∞) = ENNReal.ofReal η_real := ENNReal.ofReal_coe_nnreal.symm
          have hd_eq : (δ i : ℝ≥0∞) = ENNReal.ofReal d := ENNReal.ofReal_coe_nnreal.symm
          refine ⟨η, hη_pos, ?_⟩
          have hadd_eq : w_i + (η : ℝ≥0∞) = ENNReal.ofReal (r⁻¹ - d)⁻¹ := by
            rw [hr_eq, hη_eq, ← ENNReal.ofReal_add hr_pos.le hη_pos.le]; congr 1; simp [η_real]
          rw [hadd_eq, ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hsub_pos), inv_inv, hr_eq,
            ← ENNReal.ofReal_inv_of_pos hr_pos, hd_eq, ← ENNReal.ofReal_add hsub_pos.le hd_pos.le]
          simp
      rcases hex_η with ⟨η, hη_pos, hη_le⟩
      have hlt' : (⨅ (ρ : ℂ → ℝ≥0∞) (_ : IsAdmissiblePathDensity (Ω_sub i) (Γ_sub i) ρ),
          densityArea (Ω_sub i) ρ) < w_i + η := by
        simpa [w_i, pathFamilyWidth_def] using
          ENNReal.lt_add_right hw_top (ENNReal.coe_ne_zero.mpr hη_pos.ne')
      obtain ⟨ρ_i, hlt''⟩ := iInf_lt_iff.mp hlt'; obtain ⟨hρ_i, harea_i⟩ := iInf_lt_iff.mp hlt''
      exact ⟨w_i + η, fun _ ↦ ⟨lt_of_lt_of_le hw_pos le_self_add,
        ENNReal.add_ne_top.mpr ⟨hw_top, ENNReal.coe_ne_top⟩, hη_le, ρ_i, hρ_i, le_of_lt harea_i⟩⟩
    · exact ⟨1, fun hmem ↦ absurd hmem hi⟩
  choose A hA_spec using hex_A
  have hmain_inv : ∑ i ∈ S, (A i)⁻¹ ≤ (pathFamilyWidth Ω Γ)⁻¹ := ENNReal.le_inv_iff_le_inv.mp
    (hbound A (fun i hi ↦ (hA_spec i hi).1) (fun i hi ↦ (hA_spec i hi).2.1)
      (fun i hi ↦ (hA_spec i hi).2.2.2))
  calc ∑ i ∈ S, (pathFamilyWidth (Ω_sub i) (Γ_sub i))⁻¹
    _ ≤ ∑ i ∈ S, ((A i)⁻¹ + δ i) := Finset.sum_le_sum fun i hi ↦ (hA_spec i hi).2.2.1
    _ = (∑ i ∈ S, (A i)⁻¹) + ∑ i ∈ S, (δ i : ℝ≥0∞) := Finset.sum_add_distrib
    _ ≤ (pathFamilyWidth Ω Γ)⁻¹ + ∑ i, (δ i : ℝ≥0∞) :=
        add_le_add hmain_inv (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun _ _ _ ↦ bot_le)
    _ ≤ (pathFamilyWidth Ω Γ)⁻¹ + ε := by
        rw [tsum_fintype] at hδ_sum; exact add_le_add_right (le_of_lt hδ_sum) _

/-- Series Law (Grötzsch Inequality): for finitely many pairwise disjoint Borel measurable
subdomains `Ω i ⊆ Ω` such that every `γ ∈ Γ` contains affine increasing subcurves in each
`Γ i` supported in `Ω i`,
`∑ i, L(Ω i, Γ i) ≤ L(Ω, Γ)`. -/
theorem sum_pathFamilyExtremalLength_le_of_series {ι : Type*} [Fintype ι]
    (Ω : Set ℂ) (Ω_sub : ι → Set ℂ) (Γ : Set (ℝ → ℂ)) (Γ_sub : ι → Set (ℝ → ℂ))
    (hsub : ∀ i, Ω_sub i ⊆ Ω)
    (hmeas_sub : ∀ i, MeasurableSet (Ω_sub i))
    (hdisj : Pairwise (Function.onFun Disjoint Ω_sub))
    (hpath : ∀ γ ∈ Γ, ContDiffOn ℝ 1 γ (Set.Icc 0 1))
    (hcross : ∀ i, PathFamilyOverflows Γ (Γ_sub i)) :
    ∑ i, pathFamilyExtremalLength (Ω_sub i) (Γ_sub i) ≤ pathFamilyExtremalLength Ω Γ := by
  by_cases hne : Nonempty ι
  · simp_rw [pathFamilyExtremalLength_def]
    exact ENNReal.le_inv_iff_le_inv.mp
      (pathFamilyWidth_le_of_series_aux Ω Ω_sub Γ Γ_sub hsub hmeas_sub hdisj hpath hcross)
  · rw [not_nonempty_iff] at hne
    simp

/-! ### Bridges to Quasiconformal Curve Families, Modulus, and Density Length -/

/-- Orientation-preserving overflow implies `Metric.CurveFamilyMinorized`. -/
theorem PathFamilyOverflows.curveFamilyMinorized {Γ₁ Γ₂ : Set (ℝ → ℂ)}
    (h : PathFamilyOverflows Γ₁ Γ₂) :
    Metric.CurveFamilyMinorized Γ₁ Γ₂ := by
  intro γ₁ hγ₁
  rcases (pathFamilyOverflows_iff.mp h) γ₁ hγ₁ with ⟨a, b, ha, hab, hb, hsub⟩
  exact ⟨a, ⟨ha, hab.trans hb⟩, b, ⟨ha.trans hab, hb⟩, hsub⟩

/-- When `Γ₂` is closed under orientation reversal, `Metric.CurveFamilyMinorized Γ₁ Γ₂` is
equivalent to `PathFamilyOverflows Γ₁ Γ₂`. -/
theorem curveFamilyMinorized_iff_pathFamilyOverflows_of_symm {Γ₁ Γ₂ : Set (ℝ → ℂ)}
    (hsym : ∀ γ ∈ Γ₂, Metric.affineSubcurve γ 1 0 ∈ Γ₂) :
    Metric.CurveFamilyMinorized Γ₁ Γ₂ ↔ PathFamilyOverflows Γ₁ Γ₂ := by
  refine ⟨fun h γ₁ hγ₁ ↦ ?_, PathFamilyOverflows.curveFamilyMinorized⟩
  rcases h γ₁ hγ₁ with ⟨a, ha, b, hb, hsub⟩
  rcases le_total a b with hab | hba
  · exact ⟨a, b, ha.1, hab, hb.2, hsub⟩
  · refine ⟨b, a, hb.1, hba, ha.2, ?_⟩
    have hrev := hsym _ hsub
    rw [Metric.affineSubcurve_affineSubcurve, AffineMap.lineMap_apply_one,
      AffineMap.lineMap_apply_zero] at hrev
    exact hrev

private lemma lintegral_enorm_deriv_lt_top_of_contDiffOn {γ : ℝ → ℂ}
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1)) :
    (∫⁻ t in Set.Icc (0 : ℝ) 1, ‖deriv γ t‖ₑ) < ⊤ := by
  have hf_cont : ContinuousOn (fun t : ℝ ↦ ‖fderivWithin ℝ γ (Set.Icc 0 1) t 1‖) (Set.Icc 0 1) :=
    ((ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).continuous.norm).comp_continuousOn
      (hγ.continuousOn_fderivWithin (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)) le_rfl)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hf_cont
  have hle_M : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖deriv γ t‖ₑ ≤ ENNReal.ofReal (max M 0) := fun t ht ↦ by
    have hder : deriv γ t = fderivWithin ℝ γ (Set.Icc 0 1) t 1 := by
      rw [fderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), fderiv_apply_one_eq_deriv]
    rw [hder, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      ((hM (Set.mem_image_of_mem _ (Set.Ioo_subset_Icc_self ht))).trans (le_max_left M 0))
  calc ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖deriv γ t‖ₑ
    _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖deriv γ t‖ₑ := setLIntegral_congr Ioo_ae_eq_Icc.symm
    _ ≤ ∫⁻ _ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (max M 0) :=
        setLIntegral_mono' measurableSet_Ioo hle_M
    _ = ENNReal.ofReal (max M 0) := by simp [Real.volume_Ioo]
    _ < ⊤ := ENNReal.ofReal_lt_top

private lemma norm_deriv_comp_complexToEuc (γ : ℝ → ℂ) (t : ℝ) :
    ‖deriv (Complex.orthonormalBasisOneI.repr ∘ γ) t‖ = ‖deriv γ t‖ := by
  let L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  by_cases hdt : DifferentiableAt ℝ γ t
  · have hder : HasDerivAt (Complex.orthonormalBasisOneI.repr ∘ γ) (L (deriv γ t)) t :=
      L.hasFDerivAt.comp_hasDerivAt t hdt.hasDerivAt
    rw [hder.deriv]
    exact Complex.orthonormalBasisOneI.repr.norm_map _
  · have hdt' : ¬ DifferentiableAt ℝ (Complex.orthonormalBasisOneI.repr ∘ γ) t := fun h ↦ hdt <| by
      simpa [Function.comp_def] using ((Complex.orthonormalBasisOneI.repr.symm :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).differentiableAt).comp t h
    rw [deriv_zero_of_not_differentiableAt hdt, deriv_zero_of_not_differentiableAt hdt',
      norm_zero, norm_zero]

/-- Any `C¹` path on `[0, 1]` into `ℂ` is absolutely continuous on `[0, 1]`. -/
theorem contDiffOn_Icc_absolutelyContinuousOnInterval {γ : ℝ → ℂ}
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1)) :
    AbsolutelyContinuousOnInterval γ 0 1 := by
  let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hcont : ContinuousOn (ι ∘ γ) (Set.Icc 0 1) := ι.continuous.comp_continuousOn hγ.continuousOn
  have hdiff : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (ι ∘ γ) t := fun t ht ↦
    (ι : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).differentiableAt.comp t
      ((hγ.differentiableOn one_ne_zero t (Set.Ioo_subset_Icc_self ht)).differentiableAt
        (Icc_mem_nhds ht.1 ht.2))
  have hnorm : ∀ t, ‖deriv (ι ∘ γ) t‖ = ‖deriv γ t‖ := norm_deriv_comp_complexToEuc γ
  have hlen : (∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ‖deriv (ι ∘ γ) t‖) < ⊤ := by
    simp_rw [hnorm, ofReal_norm]; exact lintegral_enorm_deriv_lt_top_of_contDiffOn hγ
  have hback : γ = ι.symm ∘ (ι ∘ γ) := by ext t; simp [ι]
  rw [hback]
  exact ι.symm.lipschitzWith.comp_absolutelyContinuousOnInterval
    (MeasureTheory.absolutelyContinuousOnInterval_of_differentiableOn hcont hdiff hlen)

/-- Any `C¹` path on `[0, 1]` into `ℂ` is rectifiable on `[0, 1]`. -/
theorem contDiffOn_Icc_isRectifiableCurve {γ : ℝ → ℂ} (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1)) :
    Metric.IsRectifiableCurve γ :=
  ⟨hγ.continuousOn, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
    (contDiffOn_Icc_absolutelyContinuousOnInterval hγ).boundedVariationOn⟩

theorem IsC1PathIn.absolutelyContinuousOnInterval {Ω : Set ℂ} {γ : ℝ → ℂ} (h : IsC1PathIn Ω γ) :
    AbsolutelyContinuousOnInterval γ 0 1 :=
  contDiffOn_Icc_absolutelyContinuousOnInterval (isC1PathIn_iff.mp h).1

theorem IsC1PathIn.isRectifiableCurve {Ω : Set ℂ} {γ : ℝ → ℂ} (h : IsC1PathIn Ω γ) :
    Metric.IsRectifiableCurve γ :=
  contDiffOn_Icc_isRectifiableCurve (isC1PathIn_iff.mp h).1

/-- Parametric line-integral bridge to `MeasureTheory.curveELIntegral` under interior
differentiability and finite total speed, via
`MeasureTheory.curveELIntegral_eq_of_differentiableOn`. -/
theorem pathMetricLength_eq_curveELIntegral_of_differentiableOn (ρ : ℂ → ℝ≥0∞) {γ : ℝ → ℂ}
    (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hdiff : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ γ t)
    (hlen : (∫⁻ t in Set.Icc (0 : ℝ) 1, ‖deriv γ t‖ₑ) < ⊤) :
    pathMetricLength ρ γ = MeasureTheory.curveELIntegral ρ γ := by
  let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hcont' : ContinuousOn (ι ∘ γ) (Set.Icc 0 1) := ι.continuous.comp_continuousOn hcont
  have hdiff' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (ι ∘ γ) t := fun t ht ↦
    (ι : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).differentiableAt.comp t (hdiff t ht)
  have hnorm : ∀ t, ‖deriv (ι ∘ γ) t‖ = ‖deriv γ t‖ := norm_deriv_comp_complexToEuc γ
  have hlen' : (∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ‖deriv (ι ∘ γ) t‖) < ⊤ := by
    simpa [hnorm, ofReal_norm] using hlen
  have hrect' := MeasureTheory.isRectifiableCurve_of_differentiableOn hcont' hdiff' hlen'
  have hev : ∀ s : Set ℝ, eVariationOn (ι ∘ γ) s = eVariationOn γ s := fun s ↦ by
    simp only [eVariationOn, Function.comp_apply, ι.isometry.edist_eq]
  have hrect : Metric.IsRectifiableCurve γ :=
    ⟨hcont, by rw [BoundedVariationOn, ← hev (Set.Icc 0 1)]; exact hrect'.2⟩
  have hnp : Set.EqOn (ι ∘ naturalParameterization γ (Set.Icc 0 1) 0)
      (naturalParameterization (ι ∘ γ) (Set.Icc 0 1) 0)
      (Set.Icc 0 (eVariationOn (ι ∘ γ) (Set.Icc 0 1)).toReal) :=
    hrect'.eqOn_naturalParameterization fun t ht ↦ by
      have hv : variationOnFromTo (ι ∘ γ) (Set.Icc 0 1) 0 t =
          variationOnFromTo γ (Set.Icc 0 1) 0 t := by
        rw [variationOnFromTo.eq_of_le _ _ ht.1, variationOnFromTo.eq_of_le _ _ ht.1, hev]
      rw [Function.comp_apply, hv, Function.comp_apply,
        hrect.naturalParameterization_variationOnFromTo ht, Function.comp_apply]
  have hcel : MeasureTheory.curveELIntegral ρ γ =
      MeasureTheory.curveELIntegral (ρ ∘ ι.symm) (ι ∘ γ) := by
    rw [hrect.curveELIntegral_eq, hrect'.curveELIntegral_eq, ← hev (Set.Icc 0 1)]
    exact setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
      rw [Function.comp_apply, ← hnp hs, Function.comp_apply, ι.symm_apply_apply]
  rw [hcel, MeasureTheory.curveELIntegral_eq_of_differentiableOn hcont' hdiff' hlen' (ρ ∘ ι.symm),
    pathMetricLength_def]
  refine setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  simp only [Function.comp_apply, ι.symm_apply_apply, hnorm, ofReal_norm]

/-- Exact equality `pathMetricLength ρ γ = MeasureTheory.curveELIntegral ρ γ` on `C¹` paths. -/
theorem pathMetricLength_eq_curveELIntegral (ρ : ℂ → ℝ≥0∞) {γ : ℝ → ℂ}
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1)) :
    pathMetricLength ρ γ = MeasureTheory.curveELIntegral ρ γ :=
  pathMetricLength_eq_curveELIntegral_of_differentiableOn ρ hγ.continuousOn (fun t ht ↦
    (hγ.differentiableOn one_ne_zero t (Set.Ioo_subset_Icc_self ht)).differentiableAt
      (Icc_mem_nhds ht.1 ht.2))
    (lintegral_enorm_deriv_lt_top_of_contDiffOn hγ)

theorem IsC1PathIn.pathMetricLength_eq_curveELIntegral {Ω : Set ℂ} {γ : ℝ → ℂ}
    (h : IsC1PathIn Ω γ) (ρ : ℂ → ℝ≥0∞) :
    pathMetricLength ρ γ = MeasureTheory.curveELIntegral ρ γ :=
  Dynamics.pathMetricLength_eq_curveELIntegral ρ (isC1PathIn_iff.mp h).1

/-- Exact bridge from `Dynamics.pathMetricLength` to `TauCeti.densityLength`. -/
theorem pathMetricLength_ofReal_eq_ofReal_densityLength {ρ : ℂ → ℝ} {γ : ℝ → ℂ}
    (hρ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ρ (γ t))
    (hint : IntegrableOn (fun t ↦ ρ (γ t) * ‖deriv γ t‖) (Set.Icc 0 1)) :
    pathMetricLength (fun z ↦ ENNReal.ofReal (ρ z)) γ =
      ENNReal.ofReal (TauCeti.densityLength ρ γ 0 1) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun t ↦ ρ (γ t) * ‖deriv γ t‖ :=
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ mul_nonneg (hρ t ht) (norm_nonneg _)
  rw [TauCeti.densityLength_def, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    ofReal_integral_eq_lintegral_ofReal hint hnn, pathMetricLength_def]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (hρ t ht)]

/-- Exact bridge from `MeasureTheory.curveLIntegral` to `TauCeti.densityLength` on `C¹` paths. -/
theorem curveLIntegral_eq_ofReal_densityLength {ρ : ℂ → ℝ} {γ : ℝ → ℂ}
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1))
    (hρ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ρ (γ t))
    (hint : IntegrableOn (fun t ↦ ρ (γ t) * ‖deriv γ t‖) (Set.Icc 0 1)) :
    MeasureTheory.curveLIntegral ρ γ = ENNReal.ofReal (TauCeti.densityLength ρ γ 0 1) := by
  rw [MeasureTheory.curveLIntegral_apply, ← pathMetricLength_eq_curveELIntegral _ hγ]
  exact pathMetricLength_ofReal_eq_ofReal_densityLength hρ hint

/-- Bridge between `IsAdmissiblePathDensity` and `PaperLib.MeasureTheory.admissibleDensities`
on `C¹` path families. -/
theorem isAdmissiblePathDensity_iff_mem_admissibleDensities {Ω : Set ℂ} {Γ : Set (ℝ → ℂ)}
    {ρ : ℂ → ℝ≥0∞} (hpath : ∀ γ ∈ Γ, ContDiffOn ℝ 1 γ (Set.Icc 0 1)) :
    IsAdmissiblePathDensity Ω Γ ρ ↔
      (∀ z, z ∉ Ω → ρ z = 0) ∧ ρ ∈ PaperLib.MeasureTheory.admissibleDensities Γ := by
  rw [isAdmissiblePathDensity_iff, PaperLib.MeasureTheory.mem_admissibleDensities_iff]
  refine ⟨fun ⟨hm, hsupp, hlen⟩ ↦ ⟨hsupp, hm, fun γ hγ _ ↦ ?_⟩,
      fun ⟨hsupp, hm, hlen⟩ ↦ ⟨hm, hsupp, fun γ hγ ↦ ?_⟩⟩
  · rw [← pathMetricLength_eq_curveELIntegral ρ (hpath γ hγ)]; exact hlen γ hγ
  · rw [pathMetricLength_eq_curveELIntegral ρ (hpath γ hγ)]
    exact hlen γ hγ (contDiffOn_Icc_isRectifiableCurve (hpath γ hγ))

theorem IsAdmissiblePathDensity.mem_admissibleDensities {Ω : Set ℂ} {Γ : Set (ℝ → ℂ)}
    {ρ : ℂ → ℝ≥0∞} (hpath : ∀ γ ∈ Γ, ContDiffOn ℝ 1 γ (Set.Icc 0 1))
    (hρ : IsAdmissiblePathDensity Ω Γ ρ) :
    ρ ∈ PaperLib.MeasureTheory.admissibleDensities Γ :=
  ((isAdmissiblePathDensity_iff_mem_admissibleDensities hpath).mp hρ).2

/-- Lower bound on `pathFamilyWidth` by
`PaperLib.MeasureTheory.curvePModulus (volume.restrict Ω) 2 Γ`. -/
theorem curvePModulus_le_pathFamilyWidth {Ω : Set ℂ} {Γ : Set (ℝ → ℂ)}
    (hpath : ∀ γ ∈ Γ, ContDiffOn ℝ 1 γ (Set.Icc 0 1)) :
    PaperLib.MeasureTheory.curvePModulus (volume.restrict Ω) 2 Γ ≤ pathFamilyWidth Ω Γ := by
  rw [le_pathFamilyWidth_iff]
  intro ρ hρ
  rw [PaperLib.MeasureTheory.curvePModulus_def]
  refine sInf_le ⟨ρ, hρ.mem_admissibleDensities hpath, ?_⟩
  rw [densityArea_def]; simp_rw [ENNReal.rpow_two]

/-- Exact equivalence
`pathFamilyWidth Ω Γ = PaperLib.MeasureTheory.curvePModulus (volume.restrict Ω) 2 Γ`
for measurable `Ω` and families of `C¹` paths in `Ω`. -/
theorem pathFamilyWidth_eq_curvePModulus {Ω : Set ℂ} {Γ : Set (ℝ → ℂ)}
    (hΩ : MeasurableSet Ω) (hpath : ∀ γ ∈ Γ, IsC1PathIn Ω γ) :
    pathFamilyWidth Ω Γ = PaperLib.MeasureTheory.curvePModulus (volume.restrict Ω) 2 Γ := by
  refine le_antisymm ?_ (curvePModulus_le_pathFamilyWidth fun γ hγ ↦ (hpath γ hγ).1)
  rw [PaperLib.MeasureTheory.curvePModulus_def]
  refine le_sInf ?_
  rintro _ ⟨ρ, hρ_adm, rfl⟩
  let ρ' : ℂ → ℝ≥0∞ := Ω.indicator ρ
  have hρ'_adm : IsAdmissiblePathDensity Ω Γ ρ' := by
    refine ⟨hρ_adm.1.indicator hΩ, fun z hz ↦ Set.indicator_of_notMem hz ρ, fun γ hγ ↦ ?_⟩
    have hc1 : IsC1PathIn Ω γ := hpath γ hγ
    have hlen_eq : pathMetricLength ρ' γ = pathMetricLength ρ γ := by
      rw [pathMetricLength_def, pathMetricLength_def]
      refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
      dsimp only [ρ']; rw [Set.indicator_of_mem ((isC1PathIn_iff.mp hc1).2 ht)]
    rw [hlen_eq, hc1.pathMetricLength_eq_curveELIntegral]
    exact hρ_adm.2 γ hγ hc1.isRectifiableCurve
  refine (pathFamilyWidth_le_of_admissible hρ'_adm).trans_eq ?_
  rw [densityArea_def]; simp_rw [ENNReal.rpow_two]
  exact setLIntegral_congr_fun hΩ fun z hz ↦ by dsimp only [ρ']; rw [Set.indicator_of_mem hz]

/-- Exact bridge for `pathFamilyExtremalLength` in terms of
`PaperLib.MeasureTheory.curvePModulus`. -/
theorem pathFamilyExtremalLength_eq_inv_curvePModulus {Ω : Set ℂ} {Γ : Set (ℝ → ℂ)}
    (hΩ : MeasurableSet Ω) (hpath : ∀ γ ∈ Γ, IsC1PathIn Ω γ) :
    pathFamilyExtremalLength Ω Γ =
      (PaperLib.MeasureTheory.curvePModulus (volume.restrict Ω) 2 Γ)⁻¹ := by
  rw [pathFamilyExtremalLength_def, pathFamilyWidth_eq_curvePModulus hΩ hpath]

/-- On `Set.univ`, `pathFamilyWidth Set.univ Γ` equals
`PaperLib.MeasureTheory.curvePModulus volume 2 Γ`. -/
theorem pathFamilyWidth_univ_eq_curvePModulus {Γ : Set (ℝ → ℂ)}
    (hpath : ∀ γ ∈ Γ, ContDiffOn ℝ 1 γ (Set.Icc 0 1)) :
    pathFamilyWidth Set.univ Γ = PaperLib.MeasureTheory.curvePModulus volume 2 Γ := by
  rw [← Measure.restrict_univ (μ := (volume : Measure ℂ))]
  exact pathFamilyWidth_eq_curvePModulus MeasurableSet.univ fun γ hγ ↦
    ⟨hpath γ hγ, fun _ _ ↦ Set.mem_univ _⟩

/-! ### Planar Rectangles and Non-Vacuity Witnesses -/

/-- Horizontal affine segment from `x₁ + y * I` to `x₂ + y * I` parametrized on `[0, 1]`. -/
noncomputable def horizSegment (x₁ x₂ y t : ℝ) : ℂ :=
  ((x₁ + (x₂ - x₁) * t : ℝ) : ℂ) + (y : ℂ) * Complex.I

theorem horizSegment_def (x₁ x₂ y : ℝ) :
    horizSegment x₁ x₂ y = fun t ↦ ((x₁ + (x₂ - x₁) * t : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
  ext t; unfold horizSegment; rfl

@[simp, grind =]
theorem horizSegment_apply (x₁ x₂ y t : ℝ) :
    horizSegment x₁ x₂ y t = ((x₁ + (x₂ - x₁) * t : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
  unfold horizSegment; rfl

/-- Family of horizontal segments spanning `[x₁, x₂]` at heights `y ∈ (y₁, y₂)`. -/
def horizSegmentFamily (x₁ x₂ y₁ y₂ : ℝ) : Set (ℝ → ℂ) :=
  {γ : ℝ → ℂ | ∃ y ∈ Set.Ioo y₁ y₂, γ = horizSegment x₁ x₂ y}

theorem horizSegmentFamily_def (x₁ x₂ y₁ y₂ : ℝ) :
    horizSegmentFamily x₁ x₂ y₁ y₂ =
      {γ : ℝ → ℂ | ∃ y ∈ Set.Ioo y₁ y₂, γ = horizSegment x₁ x₂ y} := by
  unfold horizSegmentFamily; rfl

@[simp, grind =]
theorem mem_horizSegmentFamily_iff {x₁ x₂ y₁ y₂ : ℝ} {γ : ℝ → ℂ} :
    γ ∈ horizSegmentFamily x₁ x₂ y₁ y₂ ↔ ∃ y ∈ Set.Ioo y₁ y₂, γ = horizSegment x₁ x₂ y := by
  rw [horizSegmentFamily_def, Set.mem_ofPred_eq]

private lemma hasDerivAt_horizSegment (x₁ x₂ y t : ℝ) :
    HasDerivAt (horizSegment x₁ x₂ y) ((x₂ - x₁ : ℝ) : ℂ) t := by
  have hre : HasDerivAt (fun s : ℝ ↦ x₁ + (x₂ - x₁) * s) (x₂ - x₁) t := by
    simpa using (hasDerivAt_id t).const_mul (x₂ - x₁) |>.const_add x₁
  simpa [horizSegment_def] using
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hre).add_const ((y : ℂ) * Complex.I)

/-- A horizontal segment `horizSegment x₁ x₂ y` (`x₁ ≤ x₂`, `y ∈ (y₁, y₂)`) is `IsC1PathIn Ω`
whenever `[x₁, x₂] ×ℂ (y₁, y₂) ⊆ Ω`. -/
theorem isC1PathIn_horizSegment {Ω : Set ℂ} {x₁ x₂ y₁ y₂ y : ℝ}
    (hx : x₁ ≤ x₂) (hy : y ∈ Set.Ioo y₁ y₂)
    (hsub : Set.Icc x₁ x₂ ×ℂ Set.Ioo y₁ y₂ ⊆ Ω) :
    IsC1PathIn Ω (horizSegment x₁ x₂ y) := by
  rw [isC1PathIn_iff]
  refine ⟨?_, fun t ht ↦ hsub ?_⟩
  · have hre : ContDiff ℝ 1 (fun s : ℝ ↦ ((x₁ + (x₂ - x₁) * s : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    simpa [horizSegment_def] using (hre.add contDiff_const).contDiffOn
  · simp only [Complex.mem_reProdIm, horizSegment_apply, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
      add_zero, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, mul_one, mul_zero,
      add_zero, Set.mem_Icc]
    exact ⟨⟨by nlinarith [hx, ht.1], by nlinarith [hx, ht.2]⟩, hy⟩

/-- Along `horizSegment x₁ x₂ y` (`x₁ < x₂`), `pathMetricLength` equals
`∫⁻ x in Icc x₁ x₂, ρ (x + y * I)`. -/
theorem pathMetricLength_horizSegment (ρ : ℂ → ℝ≥0∞) {x₁ x₂ : ℝ} (hx : x₁ < x₂) (y : ℝ) :
    pathMetricLength ρ (horizSegment x₁ x₂ y) =
      ∫⁻ x in Set.Icc x₁ x₂, ρ ((x : ℂ) + (y : ℂ) * Complex.I) := by
  set c : ℝ := x₂ - x₁; have hc : 0 < c := sub_pos.mpr hx
  have hderiv : ∀ t : ℝ, ‖deriv (horizSegment x₁ x₂ y) t‖ₑ = ENNReal.ofReal c := fun t ↦ by
    rw [(hasDerivAt_horizSegment x₁ x₂ y t).deriv, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg hc.le]
  set φ : ℝ → ℝ := fun t ↦ x₁ + c * t
  have hφ_inj : InjOn φ (Set.Ioo 0 1) := fun t₁ _ t₂ _ ht ↦
    mul_left_cancel₀ hc.ne' (add_left_cancel ht)
  have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt φ c (Set.Ioo 0 1) t := fun t _ ↦
    (by simpa [φ] using (hasDerivAt_id t).const_mul c |>.const_add x₁ :
      HasDerivAt φ c t).hasDerivWithinAt
  have himg : φ '' Set.Ioo 0 1 = Set.Ioo x₁ x₂ := by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by dsimp [φ]; nlinarith [ht.1, hc], by dsimp [φ]; nlinarith [ht.2, hc]⟩
    · intro hx_mem
      refine ⟨(x - x₁) / c, ⟨div_pos (sub_pos.mpr hx_mem.1) hc,
        (div_lt_one hc).mpr (by linarith [hx_mem.2])⟩, ?_⟩
      dsimp [φ]; field_simp [hc.ne']; ring
  rw [pathMetricLength_eq_Ioo, ← setLIntegral_congr Ioo_ae_eq_Icc]
  calc ∫⁻ t in Set.Ioo (0 : ℝ) 1, ρ (horizSegment x₁ x₂ y t) * ‖deriv (horizSegment x₁ x₂ y) t‖ₑ
    _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal |c| * ρ ((φ t : ℂ) + (y : ℂ) * Complex.I) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        rw [hderiv t, abs_of_pos hc, mul_comm]; rfl
    _ = ∫⁻ x in φ '' Set.Ioo 0 1, ρ ((x : ℂ) + (y : ℂ) * Complex.I) :=
        (lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hφ_deriv hφ_inj
          (fun x ↦ ρ ((x : ℂ) + (y : ℂ) * Complex.I))).symm
    _ = ∫⁻ x in Set.Ioo x₁ x₂, ρ ((x : ℂ) + (y : ℂ) * Complex.I) := by rw [himg]

/-- The density `(x₂ - x₁)⁻¹` supported on `[x₁, x₂] ×ℂ (y₁, y₂)` is admissible for
`horizSegmentFamily x₁ x₂ y₁ y₂` in any superset `Ω`. -/
theorem isAdmissiblePathDensity_rectIndicator {Ω : Set ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ < x₂) (hsub : Set.Icc x₁ x₂ ×ℂ Set.Ioo y₁ y₂ ⊆ Ω) :
    IsAdmissiblePathDensity Ω (horizSegmentFamily x₁ x₂ y₁ y₂)
      ((Set.Icc x₁ x₂ ×ℂ Set.Ioo y₁ y₂).indicator (fun _ ↦ ENNReal.ofReal (x₂ - x₁)⁻¹)) := by
  refine ⟨measurable_const.indicator (measurableSet_Icc.reProdIm measurableSet_Ioo),
    fun z hz ↦ Set.indicator_of_notMem (fun hzR ↦ hz (hsub hzR)) _, fun γ hγ ↦ ?_⟩
  rcases mem_horizSegmentFamily_iff.mp hγ with ⟨y, hy, rfl⟩
  rw [pathMetricLength_horizSegment _ hx y]
  have hind : ∀ x ∈ Set.Icc x₁ x₂,
      ((Set.Icc x₁ x₂ ×ℂ Set.Ioo y₁ y₂).indicator (fun _ ↦ ENNReal.ofReal (x₂ - x₁)⁻¹))
        ((x : ℂ) + (y : ℂ) * Complex.I) = ENNReal.ofReal (x₂ - x₁)⁻¹ := fun x hx_mem ↦
    Set.indicator_of_mem (by simp [Complex.mem_reProdIm, hx_mem, hy]) _
  rw [setLIntegral_congr_fun measurableSet_Icc hind, setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr hx).le),
    inv_mul_cancel₀ (sub_pos.mpr hx).ne', ENNReal.ofReal_one]

/-- The `L²`-area of `(x₂ - x₁)⁻¹` on `[x₁, x₂] ×ℂ (y₁, y₂)` is `(y₂ - y₁) / (x₂ - x₁)`. -/
theorem densityArea_rectIndicator {Ω : Set ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ < x₂) (hy : y₁ < y₂) (hsub : Set.Icc x₁ x₂ ×ℂ Set.Ioo y₁ y₂ ⊆ Ω) :
    densityArea Ω
      ((Set.Icc x₁ x₂ ×ℂ Set.Ioo y₁ y₂).indicator (fun _ ↦ ENNReal.ofReal (x₂ - x₁)⁻¹)) =
      ENNReal.ofReal ((y₂ - y₁) / (x₂ - x₁)) := by
  let R := Set.Icc x₁ x₂ ×ℂ Set.Ioo y₁ y₂
  have hR_meas : MeasurableSet R := measurableSet_Icc.reProdIm measurableSet_Ioo
  rw [densityArea_def]
  have hind_sq : (fun z ↦ (R.indicator (fun _ ↦ ENNReal.ofReal (x₂ - x₁)⁻¹) z) ^ 2) =
      R.indicator (fun _ ↦ ENNReal.ofReal ((x₂ - x₁)⁻¹ ^ 2)) := by
    ext z; by_cases hz : z ∈ R
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz,
        ← ENNReal.ofReal_pow (inv_nonneg.mpr (sub_pos.mpr hx).le)]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]; simp
  have hvol := Complex.setLIntegral_reProdIm_comp_re (Set.Icc x₁ x₂) (Set.Ioo y₁ y₂)
    (F := fun _ : ℝ ↦ ENNReal.ofReal ((x₂ - x₁)⁻¹ ^ 2)) measurable_const
  rw [hind_sq, setLIntegral_indicator hR_meas, Set.inter_eq_left.mpr hsub, hvol,
    setLIntegral_const, Real.volume_Ioo, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sub_pos.mpr hy).le]
  congr 1; field_simp [(sub_pos.mpr hx).ne']

/-- Exact conformal width of `horizSegmentFamily x₁ x₂ y₁ y₂` in `Ω ⊇ [x₁, x₂] ×ℂ (y₁, y₂)`:
`W(Ω, Γ) = (y₂ - y₁) / (x₂ - x₁)`. -/
theorem pathFamilyWidth_horizSegmentFamily {Ω : Set ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ < x₂) (hy : y₁ < y₂) (hsub : Set.Icc x₁ x₂ ×ℂ Set.Ioo y₁ y₂ ⊆ Ω) :
    pathFamilyWidth Ω (horizSegmentFamily x₁ x₂ y₁ y₂) =
      ENNReal.ofReal ((y₂ - y₁) / (x₂ - x₁)) := by
  refine le_antisymm ((pathFamilyWidth_le_of_admissible
    (isAdmissiblePathDensity_rectIndicator hx hsub)).trans_eq
    (densityArea_rectIndicator hx hy hsub)) ?_
  rw [le_pathFamilyWidth_iff]
  intro ρ hρ
  have hcx : 0 < x₂ - x₁ := sub_pos.mpr hx; have hcy : 0 < y₂ - y₁ := sub_pos.mpr hy
  have hconj : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
  have hrow : ∀ y ∈ Set.Ioo y₁ y₂, (ENNReal.ofReal (x₂ - x₁))⁻¹ ≤
      ∫⁻ x in Set.Icc x₁ x₂, (ρ ((x : ℂ) + (y : ℂ) * Complex.I)) ^ 2 := fun y hy_mem ↦ by
    have hlen : 1 ≤ ∫⁻ x in Set.Icc x₁ x₂, ρ ((x : ℂ) + (y : ℂ) * Complex.I) := by
      rw [← pathMetricLength_horizSegment ρ hx y]
      exact hρ.2.2 _ (mem_horizSegmentFamily_iff.mpr ⟨y, hy_mem, rfl⟩)
    have hmeas_row : Measurable (fun x : ℝ ↦ ρ ((x : ℂ) + (y : ℂ) * Complex.I)) :=
      hρ.1.comp (Complex.continuous_ofReal.add continuous_const).measurable
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Icc x₁ x₂))
      hconj hmeas_row.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, one_pow, one_mul, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.rpow_two] at hholder
    have hsq := pow_le_pow_left' (hlen.trans hholder) 2
    rw [one_pow, mul_pow, ennreal_sq_rpow_half, ennreal_sq_rpow_half] at hsq
    rw [← one_div, ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hcx).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
    exact hsq
  have hprod_ge : ENNReal.ofReal ((y₂ - y₁) / (x₂ - x₁)) ≤ ∫⁻ y in Set.Ioo y₁ y₂,
      ∫⁻ x in Set.Icc x₁ x₂, (ρ ((x : ℂ) + (y : ℂ) * Complex.I)) ^ 2 := by
    calc ENNReal.ofReal ((y₂ - y₁) / (x₂ - x₁))
      _ = ENNReal.ofReal (y₂ - y₁) * (ENNReal.ofReal (x₂ - x₁))⁻¹ := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul hcy.le, ENNReal.ofReal_inv_of_pos hcx]
      _ = ∫⁻ _ in Set.Ioo y₁ y₂, (ENNReal.ofReal (x₂ - x₁))⁻¹ := by
          rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo hrow
  have hmp := Complex.measurePreserving_measurableEquivRealProd_reProdIm
    (measurableSet_Icc (a := x₁) (b := x₂)) (measurableSet_Ioo (a := y₁) (b := y₂))
  have hf_meas : Measurable (fun p : ℝ × ℝ ↦ (ρ (Complex.measurableEquivRealProd.symm p)) ^ 2) :=
    (hρ.1.comp Complex.measurableEquivRealProd.symm.measurable).pow_const 2
  have htonelli : ∫⁻ y in Set.Ioo y₁ y₂,
        ∫⁻ x in Set.Icc x₁ x₂, (ρ ((x : ℂ) + (y : ℂ) * Complex.I)) ^ 2 =
      ∫⁻ z in Set.Icc x₁ x₂ ×ℂ Set.Ioo y₁ y₂, (ρ z) ^ 2 := by
    rw [show (∫⁻ z in Set.Icc x₁ x₂ ×ℂ Set.Ioo y₁ y₂, (ρ z) ^ 2) =
        ∫⁻ p, (ρ (Complex.measurableEquivRealProd.symm p)) ^ 2
          ∂((volume.restrict (Set.Icc x₁ x₂)).prod (volume.restrict (Set.Ioo y₁ y₂))) from by
        rw [← hmp.symm.lintegral_comp (hρ.1.pow_const 2)],
      lintegral_prod_symm _ hf_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun y _ ↦
      setLIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    rw [show Complex.measurableEquivRealProd.symm (x, y) = (x : ℂ) + (y : ℂ) * Complex.I from
      Complex.ext (by simp) (by simp)]
  calc ENNReal.ofReal ((y₂ - y₁) / (x₂ - x₁))
    _ ≤ ∫⁻ z in Set.Icc x₁ x₂ ×ℂ Set.Ioo y₁ y₂, (ρ z) ^ 2 := hprod_ge.trans_eq htonelli
    _ ≤ densityArea Ω ρ := by rw [densityArea_def]; exact lintegral_mono_set hsub

/-- Exact extremal length of `horizSegmentFamily x₁ x₂ y₁ y₂` in `Ω ⊇ [x₁, x₂] ×ℂ (y₁, y₂)`:
`L(Ω, Γ) = (x₂ - x₁) / (y₂ - y₁)`. -/
theorem pathFamilyExtremalLength_horizSegmentFamily {Ω : Set ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ < x₂) (hy : y₁ < y₂) (hsub : Set.Icc x₁ x₂ ×ℂ Set.Ioo y₁ y₂ ⊆ Ω) :
    pathFamilyExtremalLength Ω (horizSegmentFamily x₁ x₂ y₁ y₂) =
      ENNReal.ofReal ((x₂ - x₁) / (y₂ - y₁)) := by
  rw [pathFamilyExtremalLength_def, pathFamilyWidth_horizSegmentFamily hx hy hsub,
    ← ENNReal.ofReal_inv_of_pos (div_pos (sub_pos.mpr hy) (sub_pos.mpr hx)), inv_div]

private lemma reProdIm_Icc_Ioo_subset {x₁ x₂ y₁ y₂ a b c d : ℝ}
    (hx₁ : a < x₁) (hx₂ : x₂ < b) (hy₁ : c ≤ y₁) (hy₂ : y₂ ≤ d) :
    Set.Icc x₁ x₂ ×ℂ Set.Ioo y₁ y₂ ⊆ Set.Ioo a b ×ℂ Set.Ioo c d := fun _ hz ↦
  ⟨⟨hx₁.trans_le hz.1.1, hz.1.2.trans_lt hx₂⟩, ⟨hy₁.trans_lt hz.2.1, hz.2.2.trans_le hy₂⟩⟩

/-- Positive witness for `IsC1PathIn` on the open planar rectangle `(0, a) × (0, b)`. -/
theorem isC1PathIn_openRect_witness {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsC1PathIn (Set.Ioo 0 a ×ℂ Set.Ioo 0 b) (horizSegment (a / 4) (3 * a / 4) (b / 2)) :=
  isC1PathIn_horizSegment (by linarith) ⟨by linarith, by linarith⟩
    (reProdIm_Icc_Ioo_subset (by linarith) (by linarith) le_rfl le_rfl)

/-- Positive witness for `IsC1PathIn` on `[0, a] × (0, b)` using `t ↦ ↑(a * t) + ↑y * I`. -/
theorem isC1PathIn_halfClosedRect_witness {a b y : ℝ} (ha : 0 < a) (hy : y ∈ Set.Ioo 0 b) :
    IsC1PathIn (Set.Icc 0 a ×ℂ Set.Ioo 0 b)
      (fun t : ℝ ↦ ((a * t : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
  simpa [horizSegment_def] using
    isC1PathIn_horizSegment (x₁ := 0) (x₂ := a) (y₁ := 0) (y₂ := b) ha.le hy Subset.rfl

/-- Negative witness for `IsC1PathIn`: constant path `0` is not in `(0, a) × (0, b)`. -/
theorem const_zero_not_isC1PathIn_openRect (a b : ℝ) :
    ¬ IsC1PathIn (Set.Ioo 0 a ×ℂ Set.Ioo 0 b) (fun _ : ℝ ↦ (0 : ℂ)) := fun h ↦ by
  have hmem : (0 : ℂ) ∈ Set.Ioo 0 a ×ℂ Set.Ioo 0 b :=
    (isC1PathIn_iff.mp h).2 ⟨le_rfl, zero_le_one⟩
  simp [Complex.mem_reProdIm] at hmem

/-- Positive witness for `IsAdmissiblePathDensity` on `(0, a) × (0, b)`. -/
theorem isAdmissiblePathDensity_openRect_witness {a b : ℝ} (ha : 0 < a) :
    ∃ ρ : ℂ → ℝ≥0∞, IsAdmissiblePathDensity (Set.Ioo 0 a ×ℂ Set.Ioo 0 b)
      (horizSegmentFamily (a / 4) (3 * a / 4) 0 b) ρ :=
  ⟨_, isAdmissiblePathDensity_rectIndicator (by linarith)
    (reProdIm_Icc_Ioo_subset (by linarith) (by linarith) le_rfl le_rfl)⟩

/-- Positive witness for `IsAdmissiblePathDensity` on `[0, a] × (0, b)` using density `a⁻¹`. -/
theorem isAdmissiblePathDensity_halfClosedRect_witness {a b : ℝ} (ha : 0 < a) :
    IsAdmissiblePathDensity (Set.Icc 0 a ×ℂ Set.Ioo 0 b) (horizSegmentFamily 0 a 0 b)
      ((Set.Icc 0 a ×ℂ Set.Ioo 0 b).indicator (fun _ ↦ ENNReal.ofReal a⁻¹)) := by
  simpa using isAdmissiblePathDensity_rectIndicator (x₁ := 0) (x₂ := a) (y₁ := 0) (y₂ := b) ha
    Subset.rfl

/-- Negative witness for `IsAdmissiblePathDensity`: zero density is inadmissible for nonempty
`Γ`. -/
theorem zero_not_isAdmissiblePathDensity_of_nonempty (Ω : Set ℂ) {Γ : Set (ℝ → ℂ)}
    (hΓ : Γ.Nonempty) : ¬ IsAdmissiblePathDensity Ω Γ 0 := by
  rintro ⟨_, _, hlen⟩; rcases hΓ with ⟨γ, hγ⟩; have h1 := hlen γ hγ
  simp [pathMetricLength_def] at h1

/-- Concrete negative witness for `IsAdmissiblePathDensity` on `(0, a) × (0, b)`. -/
theorem zero_not_isAdmissiblePathDensity_openRect_witness {a b : ℝ} (hb : 0 < b) :
    ¬ IsAdmissiblePathDensity (Set.Ioo 0 a ×ℂ Set.Ioo 0 b)
      (horizSegmentFamily (a / 4) (3 * a / 4) 0 b) 0 :=
  zero_not_isAdmissiblePathDensity_of_nonempty _
    ⟨horizSegment (a / 4) (3 * a / 4) (b / 2), b / 2, ⟨by linarith, by linarith⟩, rfl⟩

/-- Concrete width evaluation on `[0, a] × (0, b)`: `W = b / a` with `0 < W < ⊤`. -/
theorem pathFamilyWidth_halfClosedRect_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    pathFamilyWidth (Set.Icc 0 a ×ℂ Set.Ioo 0 b) (horizSegmentFamily 0 a 0 b) =
        ENNReal.ofReal (b / a) ∧
      0 < pathFamilyWidth (Set.Icc 0 a ×ℂ Set.Ioo 0 b) (horizSegmentFamily 0 a 0 b) ∧
      pathFamilyWidth (Set.Icc 0 a ×ℂ Set.Ioo 0 b) (horizSegmentFamily 0 a 0 b) < ⊤ := by
  have heq : pathFamilyWidth (Set.Icc 0 a ×ℂ Set.Ioo 0 b) (horizSegmentFamily 0 a 0 b) =
      ENNReal.ofReal (b / a) := by
    simpa using pathFamilyWidth_horizSegmentFamily (x₁ := 0) (x₂ := a) (y₁ := 0) (y₂ := b)
      ha hb Subset.rfl
  rw [heq]; exact ⟨rfl, ENNReal.ofReal_pos.mpr (div_pos hb ha), ENNReal.ofReal_lt_top⟩

/-- Concrete finite positive width evaluation on the open planar rectangle `(0, a) × (0, b)`. -/
theorem pathFamilyWidth_openRect_witness {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    pathFamilyWidth (Set.Ioo 0 a ×ℂ Set.Ioo 0 b)
        (horizSegmentFamily (a / 4) (3 * a / 4) 0 b) = ENNReal.ofReal (2 * b / a) ∧
      0 < pathFamilyWidth (Set.Ioo 0 a ×ℂ Set.Ioo 0 b)
        (horizSegmentFamily (a / 4) (3 * a / 4) 0 b) ∧
      pathFamilyWidth (Set.Ioo 0 a ×ℂ Set.Ioo 0 b)
        (horizSegmentFamily (a / 4) (3 * a / 4) 0 b) < ⊤ := by
  have heq : pathFamilyWidth (Set.Ioo 0 a ×ℂ Set.Ioo 0 b)
      (horizSegmentFamily (a / 4) (3 * a / 4) 0 b) = ENNReal.ofReal (2 * b / a) := by
    rw [pathFamilyWidth_horizSegmentFamily (by linarith) hb
      (reProdIm_Icc_Ioo_subset (by linarith) (by linarith) le_rfl le_rfl)]
    congr 1; field_simp [ha.ne']; ring
  rw [heq]
  exact ⟨rfl, ENNReal.ofReal_pos.mpr (div_pos (mul_pos zero_lt_two hb) ha), ENNReal.ofReal_lt_top⟩

/-- Concrete finite positive width and extremal length evaluation on `(0, 1) × (0, 1)`. -/
theorem pathFamilyWidth_unitSquare_witness :
    pathFamilyWidth (Set.Ioo 0 1 ×ℂ Set.Ioo 0 1) (horizSegmentFamily (1 / 4) (3 / 4) 0 1) = 2 ∧
      pathFamilyExtremalLength (Set.Ioo 0 1 ×ℂ Set.Ioo 0 1)
        (horizSegmentFamily (1 / 4) (3 / 4) 0 1) = ENNReal.ofReal (1 / 2) := by
  have hw := (pathFamilyWidth_openRect_witness zero_lt_one zero_lt_one).1
  norm_num at hw
  refine ⟨hw, ?_⟩
  rw [pathFamilyExtremalLength_def, hw, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_inv_of_pos zero_lt_two, one_div]

/-- Positive overflow witness: horizontal segments on `[0, a]` overflow `[a / 4, 3 * a / 4]`. -/
theorem pathFamilyOverflows_rect_witness {a b : ℝ} :
    PathFamilyOverflows (horizSegmentFamily 0 a 0 b)
      (horizSegmentFamily (a / 4) (3 * a / 4) 0 b) := fun _ hγ ↦ by
  rcases mem_horizSegmentFamily_iff.mp hγ with ⟨y, hy, rfl⟩
  refine ⟨1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num,
    mem_horizSegmentFamily_iff.mpr ⟨y, hy, ?_⟩⟩
  rw [affineSubcurve_eq]; ext t; simp only [horizSegment_apply]; congr 2; ring

/-- Negative overflow witness: segments on `[a / 4, 3 * a / 4]` do not overflow `[0, a]`. -/
theorem not_pathFamilyOverflows_rect_witness {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ¬ PathFamilyOverflows (horizSegmentFamily (a / 4) (3 * a / 4) 0 b)
      (horizSegmentFamily 0 a 0 b) := fun h ↦ by
  rcases (pathFamilyOverflows_iff.mp h) _ (mem_horizSegmentFamily_iff.mpr
    ⟨b / 2, ⟨by linarith, by linarith⟩, rfl⟩) with ⟨c, d, hc, _, _, hsub⟩
  rcases mem_horizSegmentFamily_iff.mp hsub with ⟨y', _, hy'⟩
  have h0 := congrArg (fun f : ℝ → ℂ ↦ (f 0).re) hy'
  simp [Metric.affineSubcurve_apply] at h0; nlinarith

/-- Orientation separation witness: reversed segments satisfy `Metric.CurveFamilyMinorized`
without satisfying `PathFamilyOverflows`. -/
theorem curveFamilyMinorized_not_pathFamilyOverflows_witness :
    Metric.CurveFamilyMinorized {fun t : ℝ ↦ (t : ℂ)} {fun t : ℝ ↦ ((1 - t : ℝ) : ℂ)} ∧
      ¬ PathFamilyOverflows {fun t : ℝ ↦ (t : ℂ)} {fun t : ℝ ↦ ((1 - t : ℝ) : ℂ)} := by
  refine ⟨fun γ hγ ↦ ?_, fun h ↦ ?_⟩
  · rw [Set.mem_singleton_iff] at hγ; subst hγ
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩,
      Set.mem_singleton_iff.mpr (funext (Metric.affineSubcurve_one_zero _))⟩
  · rcases (pathFamilyOverflows_iff.mp h) _ rfl with ⟨a, b, _, hab, _, hsub⟩
    rw [Set.mem_singleton_iff, affineSubcurve_eq] at hsub
    have h0 := congrArg (fun f : ℝ → ℂ ↦ (f 0).re) hsub
    have h1 := congrArg (fun f : ℝ → ℂ ↦ (f 1).re) hsub
    simp only [Complex.ofReal_re, mul_zero, add_zero, mul_one, sub_zero] at h0 h1; linarith

/-- Concrete witness instantiating `sum_pathFamilyWidth_le_of_disjoint` (Parallel Law) by
splitting `(0, 1) × (0, 1)` horizontally into two disjoint subrectangles. -/
theorem parallelLaw_unitSquare_witness :
    let Ω : Set ℂ := Set.Ioo 0 1 ×ℂ Set.Ioo 0 1
    let Ω_sub : Fin 2 → Set ℂ := fun i ↦
      if i = 0 then Set.Ioo 0 1 ×ℂ Set.Ioo 0 (1 / 2) else Set.Ioo 0 1 ×ℂ Set.Ioo (1 / 2) 1
    let Γ_sub : Fin 2 → Set (ℝ → ℂ) := fun i ↦
      if i = 0 then horizSegmentFamily (1 / 4) (3 / 4) 0 (1 / 2)
      else horizSegmentFamily (1 / 4) (3 / 4) (1 / 2) 1
    (∑ i, pathFamilyWidth (Ω_sub i) (Γ_sub i) ≤ pathFamilyWidth Ω (⋃ i, Γ_sub i)) ∧
      ∑ i, pathFamilyWidth (Ω_sub i) (Γ_sub i) = 2 ∧
      pathFamilyWidth Ω (⋃ i, Γ_sub i) = 2 := by
  intro Ω Ω_sub Γ_sub
  have hsub : ∀ i : Fin 2, Ω_sub i ⊆ Ω := fun i z hz ↦ by
    dsimp only [Ω, Ω_sub] at hz ⊢; split_ifs at hz <;>
      simp only [Complex.mem_reProdIm, Set.mem_Ioo] at hz ⊢ <;>
      exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hmeas : ∀ i : Fin 2, MeasurableSet (Ω_sub i) := fun i ↦ by
    dsimp only [Ω_sub]; split_ifs <;> exact measurableSet_Ioo.reProdIm measurableSet_Ioo
  have hdisj : Pairwise (Function.onFun Disjoint Ω_sub) := fun i j hij ↦
    Set.disjoint_left.mpr fun z hzi hzj ↦ by
      dsimp only [Ω_sub] at hzi hzj; split_ifs at hzi hzj with hi hj
      · exact hij (hi.trans hj.symm)
      · simp only [Complex.mem_reProdIm, Set.mem_Ioo] at hzi hzj; linarith
      · simp only [Complex.mem_reProdIm, Set.mem_Ioo] at hzi hzj; linarith
      · exact absurd (by fin_cases i <;> fin_cases j <;> simp_all) hij
  have hsupp : ∀ i : Fin 2, ∀ γ ∈ Γ_sub i, IsC1PathIn (Ω_sub i) γ := fun i γ hγ ↦ by
    dsimp only [Ω_sub, Γ_sub] at hγ ⊢
    split_ifs at hγ ⊢
    · rcases mem_horizSegmentFamily_iff.mp hγ with ⟨y, hy, rfl⟩
      exact isC1PathIn_horizSegment (by norm_num) hy
        (reProdIm_Icc_Ioo_subset (by norm_num) (by norm_num) le_rfl le_rfl)
    · rcases mem_horizSegmentFamily_iff.mp hγ with ⟨y, hy, rfl⟩
      exact isC1PathIn_horizSegment (by norm_num) hy
        (reProdIm_Icc_Ioo_subset (by norm_num) (by norm_num) le_rfl le_rfl)
  have hpar := sum_pathFamilyWidth_le_of_disjoint Ω Ω_sub Γ_sub hsub hmeas hdisj hsupp
  have hw0 : pathFamilyWidth (Ω_sub 0) (Γ_sub 0) = 1 := by
    dsimp only [Ω_sub, Γ_sub]
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl),
      pathFamilyWidth_horizSegmentFamily (by norm_num) (by norm_num)
        (reProdIm_Icc_Ioo_subset (by norm_num) (by norm_num) le_rfl le_rfl)]; norm_num
  have hw1 : pathFamilyWidth (Ω_sub 1) (Γ_sub 1) = 1 := by
    dsimp only [Ω_sub, Γ_sub]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
      ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
      pathFamilyWidth_horizSegmentFamily (by norm_num) (by norm_num)
        (reProdIm_Icc_Ioo_subset (by norm_num) (by norm_num) le_rfl le_rfl)]; norm_num
  have hsum_eq : ∑ i, pathFamilyWidth (Ω_sub i) (Γ_sub i) = 2 := by
    rw [Fin.sum_univ_two, hw0, hw1]; norm_num
  have hunion_sub : (⋃ i, Γ_sub i) ⊆ horizSegmentFamily (1 / 4) (3 / 4) 0 1 := fun γ hγ ↦ by
    rcases Set.mem_iUnion.mp hγ with ⟨i, hi'⟩
    dsimp only [Γ_sub] at hi'
    split_ifs at hi'
    · rcases mem_horizSegmentFamily_iff.mp hi' with ⟨y, hy, rfl⟩
      exact mem_horizSegmentFamily_iff.mpr ⟨y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩
    · rcases mem_horizSegmentFamily_iff.mp hi' with ⟨y, hy, rfl⟩
      exact mem_horizSegmentFamily_iff.mpr ⟨y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩
  have hup := (pathFamilyWidth_mono hunion_sub).trans_eq pathFamilyWidth_unitSquare_witness.1
  exact ⟨hpar, hsum_eq, le_antisymm hup (hsum_eq.symm.le.trans hpar)⟩

/-- Concrete witness instantiating `sum_pathFamilyExtremalLength_le_of_series` (Series Law /
Grötzsch inequality) by splitting `(0, 1) × (0, 1)` vertically into two disjoint subrectangles. -/
theorem seriesLaw_unitSquare_witness :
    let Ω : Set ℂ := Set.Ioo 0 1 ×ℂ Set.Ioo 0 1
    let Ω_sub : Fin 2 → Set ℂ := fun i ↦
      if i = 0 then Set.Ioo 0 (1 / 2) ×ℂ Set.Ioo 0 1 else Set.Ioo (1 / 2) 1 ×ℂ Set.Ioo 0 1
    let Γ : Set (ℝ → ℂ) := horizSegmentFamily (1 / 8) (7 / 8) 0 1
    let Γ_sub : Fin 2 → Set (ℝ → ℂ) := fun i ↦
      if i = 0 then horizSegmentFamily (1 / 8) (3 / 8) 0 1
      else horizSegmentFamily (5 / 8) (7 / 8) 0 1
    (∑ i, pathFamilyExtremalLength (Ω_sub i) (Γ_sub i) ≤ pathFamilyExtremalLength Ω Γ) ∧
      ∑ i, pathFamilyExtremalLength (Ω_sub i) (Γ_sub i) = ENNReal.ofReal (1 / 2) ∧
      pathFamilyExtremalLength Ω Γ = ENNReal.ofReal (3 / 4) := by
  intro Ω Ω_sub Γ Γ_sub
  have hsub : ∀ i : Fin 2, Ω_sub i ⊆ Ω := fun i z hz ↦ by
    dsimp only [Ω, Ω_sub] at hz ⊢; split_ifs at hz <;>
      simp only [Complex.mem_reProdIm, Set.mem_Ioo] at hz ⊢ <;>
      exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  have hmeas : ∀ i : Fin 2, MeasurableSet (Ω_sub i) := fun i ↦ by
    dsimp only [Ω_sub]; split_ifs <;> exact measurableSet_Ioo.reProdIm measurableSet_Ioo
  have hdisj : Pairwise (Function.onFun Disjoint Ω_sub) := fun i j hij ↦
    Set.disjoint_left.mpr fun z hzi hzj ↦ by
      dsimp only [Ω_sub] at hzi hzj; split_ifs at hzi hzj with hi hj
      · exact hij (hi.trans hj.symm)
      · simp only [Complex.mem_reProdIm, Set.mem_Ioo] at hzi hzj; linarith
      · simp only [Complex.mem_reProdIm, Set.mem_Ioo] at hzi hzj; linarith
      · exact absurd (by fin_cases i <;> fin_cases j <;> simp_all) hij
  have hpath : ∀ γ ∈ Γ, ContDiffOn ℝ 1 γ (Set.Icc 0 1) := fun γ hγ ↦ by
    rcases mem_horizSegmentFamily_iff.mp hγ with ⟨y, hy, rfl⟩
    exact (isC1PathIn_horizSegment (Ω := Ω) (by norm_num) hy
      (reProdIm_Icc_Ioo_subset (by norm_num) (by norm_num) le_rfl le_rfl)).1
  have hcross : ∀ i : Fin 2, PathFamilyOverflows Γ (Γ_sub i) := fun i γ hγ ↦ by
    rcases mem_horizSegmentFamily_iff.mp hγ with ⟨y, hy, rfl⟩; dsimp only [Γ_sub]; split_ifs
    · refine ⟨0, 1 / 3, le_rfl, by norm_num, by norm_num, mem_horizSegmentFamily_iff.mpr
        ⟨y, hy, by rw [affineSubcurve_eq]; ext t; simp only [horizSegment_apply]; congr 2; ring⟩⟩
    · refine ⟨2 / 3, 1, by norm_num, by norm_num, le_rfl, mem_horizSegmentFamily_iff.mpr
        ⟨y, hy, by rw [affineSubcurve_eq]; ext t; simp only [horizSegment_apply]; congr 2; ring⟩⟩
  have hser := sum_pathFamilyExtremalLength_le_of_series Ω Ω_sub Γ Γ_sub hsub hmeas hdisj hpath
    hcross
  have hl0 : pathFamilyExtremalLength (Ω_sub 0) (Γ_sub 0) = ENNReal.ofReal (1 / 4) := by
    dsimp only [Ω_sub, Γ_sub]
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl),
      pathFamilyExtremalLength_horizSegmentFamily (by norm_num) zero_lt_one
        (reProdIm_Icc_Ioo_subset (by norm_num) (by norm_num) le_rfl le_rfl)]; norm_num
  have hl1 : pathFamilyExtremalLength (Ω_sub 1) (Γ_sub 1) = ENNReal.ofReal (1 / 4) := by
    dsimp only [Ω_sub, Γ_sub]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
      ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
      pathFamilyExtremalLength_horizSegmentFamily (by norm_num) zero_lt_one
        (reProdIm_Icc_Ioo_subset (by norm_num) (by norm_num) le_rfl le_rfl)]; norm_num
  have hsum_eq : ∑ i, pathFamilyExtremalLength (Ω_sub i) (Γ_sub i) = ENNReal.ofReal (1 / 2) := by
    rw [Fin.sum_univ_two, hl0, hl1, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hl_eq : pathFamilyExtremalLength Ω Γ = ENNReal.ofReal (3 / 4) := by
    dsimp only [Ω, Γ]
    rw [pathFamilyExtremalLength_horizSegmentFamily (by norm_num) zero_lt_one
      (reProdIm_Icc_Ioo_subset (by norm_num) (by norm_num) le_rfl le_rfl)]
    congr 1; norm_num
  exact ⟨hser, hsum_eq, hl_eq⟩

end Dynamics
