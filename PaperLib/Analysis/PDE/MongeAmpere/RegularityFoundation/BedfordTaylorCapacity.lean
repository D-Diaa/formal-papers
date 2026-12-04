/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ComplexHessian.BedfordTaylor
public import PaperLib.Geometry.Complex.KahlerRicci.Models
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejMeasure

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejPositivity
import PaperLib.Geometry.Symplectic.Cohomology
import TauCeti.Geometry.Manifold.DeRham.Wedge
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

/-!
# Bedford–Taylor and Kähler Monge–Ampère Capacity Foundations

This module defines and develops both the local Bedford–Taylor Monge–Ampère capacity on open
subsets of $\mathbb{C}^n$ and the global Kähler Monge–Ampère capacity $\mathrm{cap}_\sigma$ on
compact Kähler manifolds $(M, \sigma)$, and proves the Guedj–Zeriahi sublevel capacity decay
estimate unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.MongeAmpere.Regularity.localBedfordTaylorCap`: local Bedford–Taylor Monge–Ampère
  capacity on `EuclideanSpace ℂ (Fin n)`.
- `PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap`: global Kähler Monge–Ampère capacity on a
  complex manifold `(M, σ)`.

## Main results

- Local capacity API (`localBedfordTaylorCap_def`, `localBedfordTaylorCap_empty`,
  `bedfordTaylorMeasure_le_localBedfordTaylorCap`, `localBedfordTaylorCap_mono`,
  `localBedfordTaylorCap_union_le`, `localBedfordTaylorCap_iUnion_le`) and Euclidean ball volume
  domination (`volume_le_localBedfordTaylorCap_ball`).
- Global Kähler capacity API (`kahlerMongeAmpereCap_def`, `kahlerMongeAmpereCap_congr`,
  `kahlerMongeAmpereCap_empty`, `kahlerMongeAmpereCap_mono`, `kahlerMongeAmpereCap_union_le`,
  `kahlerMongeAmpereCap_iUnion_le`, `kahlerVolMeasure_le_kahlerMongeAmpereCap`,
  `kahlerMongeAmpereCap_le_univ`, `kahlerMongeAmpereCap_univ`).
- `PaperLib.MongeAmpere.Regularity.integral_neg_perturbed_le_add_finrank_mul_vol`: Stokes
  potential-integral comparison inequality comparing `∫ (-φ) d(ω_ψ^n / n!)` with
  `∫ (-φ) d(σ^n / n!) + n Vol(M, σ)`.
- `PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap_sublevel_le`: Guedj–Zeriahi sublevel
  capacity decay bound on `{x | φ x ≤ -t}` for `t > 0`.
- `PaperLib.MongeAmpere.Regularity.tendsto_kahlerMongeAmpereCap_sublevel_zero`: vanishing of the
  Kähler Monge–Ampère capacity of sublevel sets `{x | φ x ≤ -t}` as `t → ∞`.

## References

- E. Bedford and B. A. Taylor, *A new capacity for plurisubharmonic functions*, Acta Math. 149
  (1982), 1–40.
- V. Guedj and A. Zeriahi, *Intrinsic capacities on compact Kähler manifolds*, J. Geom. Anal. 15
  (2005), 607–639, Proposition 2.6.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold

namespace PaperLib.MongeAmpere.Regularity

/-! ### Local Bedford–Taylor Monge–Ampère capacity -/

section LocalCapacity

/-- The **local Bedford–Taylor Monge–Ampère capacity** of a subset `E` relative to `Ω ⊆ ℂⁿ`:
`sup { ∫_E (dd^c u)^n : u ∈ C(Ω) ∩ PSH(Ω), -1 ≤ u ≤ 0 on Ω }`. -/
def localBedfordTaylorCap {n : ℕ} (Ω E : Set (EuclideanSpace ℂ (Fin n))) : ℝ≥0∞ :=
  ⨆ (u : EuclideanSpace ℂ (Fin n) → ℝ)
    (_ : ContinuousOn u Ω)
    (_ : Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω)
    (_ : ∀ z ∈ Ω, -1 ≤ u z ∧ u z ≤ 0),
    Complex.bedfordTaylorMeasure Ω u E

/-- Definitional formula for `localBedfordTaylorCap`. -/
theorem localBedfordTaylorCap_def {n : ℕ} (Ω E : Set (EuclideanSpace ℂ (Fin n))) :
    localBedfordTaylorCap Ω E =
      ⨆ (u : EuclideanSpace ℂ (Fin n) → ℝ)
        (_ : ContinuousOn u Ω)
        (_ : Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω)
        (_ : ∀ z ∈ Ω, -1 ≤ u z ∧ u z ≤ 0),
        Complex.bedfordTaylorMeasure Ω u E := by
  rw [localBedfordTaylorCap]

/-- The local Bedford–Taylor capacity of the empty set is zero. -/
@[simp, grind =]
theorem localBedfordTaylorCap_empty {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    localBedfordTaylorCap Ω ∅ = 0 := by
  refine le_antisymm ?_ bot_le
  exact iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ by simp

/-- Every admissible continuous plurisubharmonic potential with `-1 ≤ u ≤ 0` on `Ω` bounds the
local Bedford–Taylor capacity from below. -/
theorem bedfordTaylorMeasure_le_localBedfordTaylorCap {n : ℕ}
    {Ω E : Set (EuclideanSpace ℂ (Fin n))} {u : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u Ω)
    (hu_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω)
    (hu_bdd : ∀ z ∈ Ω, -1 ≤ u z ∧ u z ≤ 0) :
    Complex.bedfordTaylorMeasure Ω u E ≤ localBedfordTaylorCap Ω E :=
  le_iSup_of_le u <| le_iSup_of_le hu_cont <| le_iSup_of_le hu_psh <| le_iSup_of_le hu_bdd le_rfl

/-- Monotonicity of `localBedfordTaylorCap` in the measured subset. -/
theorem localBedfordTaylorCap_mono {n : ℕ} {Ω E₁ E₂ : Set (EuclideanSpace ℂ (Fin n))}
    (h : E₁ ⊆ E₂) :
    localBedfordTaylorCap Ω E₁ ≤ localBedfordTaylorCap Ω E₂ := by
  refine iSup_le fun u ↦ iSup_le fun hu_cont ↦ iSup_le fun hu_psh ↦ iSup_le fun hu_bdd ↦ ?_
  exact (measure_mono h).trans
    (bedfordTaylorMeasure_le_localBedfordTaylorCap hu_cont hu_psh hu_bdd)

/-- Finite subadditivity of `localBedfordTaylorCap`. -/
theorem localBedfordTaylorCap_union_le {n : ℕ} (Ω E₁ E₂ : Set (EuclideanSpace ℂ (Fin n))) :
    localBedfordTaylorCap Ω (E₁ ∪ E₂) ≤
      localBedfordTaylorCap Ω E₁ + localBedfordTaylorCap Ω E₂ := by
  refine iSup_le fun u ↦ iSup_le fun hu_cont ↦ iSup_le fun hu_psh ↦ iSup_le fun hu_bdd ↦ ?_
  exact (measure_union_le E₁ E₂).trans <| add_le_add
    (bedfordTaylorMeasure_le_localBedfordTaylorCap hu_cont hu_psh hu_bdd)
    (bedfordTaylorMeasure_le_localBedfordTaylorCap hu_cont hu_psh hu_bdd)

/-- Countable subadditivity of `localBedfordTaylorCap`. -/
theorem localBedfordTaylorCap_iUnion_le {n : ℕ} {ι : Type*} [Countable ι]
    (Ω : Set (EuclideanSpace ℂ (Fin n))) (E : ι → Set (EuclideanSpace ℂ (Fin n))) :
    localBedfordTaylorCap Ω (⋃ i, E i) ≤ ∑' i, localBedfordTaylorCap Ω (E i) := by
  refine iSup_le fun u ↦ iSup_le fun hu_cont ↦ iSup_le fun hu_psh ↦ iSup_le fun hu_bdd ↦ ?_
  exact (measure_iUnion_le E).trans <| tsum_le_tsum fun i ↦
    bedfordTaylorMeasure_le_localBedfordTaylorCap hu_cont hu_psh hu_bdd

/-- **Euclidean ball volume domination**: on `ball z₀ r ⊆ ℂⁿ` (`r > 0`), the local
Bedford–Taylor capacity dominates `(2 / r^2)^n` times Lebesgue measure on `E ∩ ball z₀ r`. -/
theorem volume_le_localBedfordTaylorCap_ball {n : ℕ}
    (z₀ : EuclideanSpace ℂ (Fin n)) {r : ℝ} (hr : 0 < r)
    (E : Set (EuclideanSpace ℂ (Fin n))) :
    ENNReal.ofReal ((2 / r ^ 2) ^ n) * volume (E ∩ Metric.ball z₀ r) ≤
      localBedfordTaylorCap (Metric.ball z₀ r) E := by
  let α : ℝ := (r ^ 2)⁻¹
  have hα_nn : 0 ≤ α := inv_nonneg.mpr (sq_nonneg r)
  let u : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ α * ‖z - z₀‖ ^ 2 - 1
  have hu_cd : ContDiff ℝ 2 u :=
    (contDiff_const.mul
      ((contDiff_norm_sq ℂ).comp (contDiff_id.sub contDiff_const))).sub contDiff_const
  have hu_eq : u = α • (fun w ↦ (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖y‖ ^ 2) (w + (-z₀)) +
      (-(r ^ 2))) := by
    ext w
    simp only [u, α, Pi.smul_apply, smul_eq_mul, ← sub_eq_add_neg, mul_sub]
    rw [inv_mul_cancel₀ (sq_pos_of_pos hr).ne']
  have hlevi : ∀ z, Complex.leviMatrix u z = (α : ℂ) • 1 := fun z ↦ by
    rw [hu_eq, Complex.leviMatrix_smul, Complex.leviMatrix_add_const,
      Complex.leviMatrix_comp_add_right (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖y‖ ^ 2) (-z₀) z,
      Complex.leviMatrix_norm_sq]
  have hu_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) (Metric.ball z₀ r) := by
    rw [Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_ball hu_cd.contDiffOn]
    intro z _ v
    have h := Complex.dotProduct_leviMatrix_mulVec u z v.ofLp v.ofLp
    rw [hlevi z, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      show (WithLp.toLp 2 v.ofLp : EuclideanSpace ℂ (Fin n)) = v from rfl] at h
    rw [← h]
    simp only [smul_eq_mul, Complex.re_ofReal_mul, dotProduct, Pi.star_apply, RCLike.star_def,
      Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact mul_nonneg hα_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hu_bdd : ∀ z ∈ Metric.ball z₀ r, -1 ≤ u z ∧ u z ≤ 0 := by
    intro z hz
    have hnorm : ‖z - z₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    have hsq : ‖z - z₀‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (z - z₀)]
    have hmul_nn : 0 ≤ α * ‖z - z₀‖ ^ 2 := mul_nonneg hα_nn (sq_nonneg _)
    have hmul_le : α * ‖z - z₀‖ ^ 2 ≤ 1 := by
      dsimp only [α]
      rw [inv_mul_le_iff₀ (sq_pos_of_pos hr), mul_one]
      exact hsq
    exact ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
  have hmeas : Complex.bedfordTaylorMeasure (Metric.ball z₀ r) u =
      (ENNReal.ofReal ((2 / r ^ 2) ^ n) •
        (volume : Measure (EuclideanSpace ℂ (Fin n)))).restrict (Metric.ball z₀ r) := by
    rw [Complex.bedfordTaylorMeasure_eq_withDensity_of_contDiffOn isOpen_ball hu_cd.contDiffOn
      hu_psh]
    have hdens : (fun z : EuclideanSpace ℂ (Fin n) ↦
        ENNReal.ofReal ((2 : ℝ) ^ n * Complex.complexHessianOp n u z)) =
        fun _ ↦ ENNReal.ofReal ((2 / r ^ 2) ^ n) := by
      ext z
      congr 1
      rw [Complex.complexHessianOp_def, hlevi z, Complex.hermitianElemSymm_smul,
        Complex.hermitianElemSymm_one_matrix, Nat.choose_self, Nat.cast_one, mul_one,
        ← mul_pow, show (2 : ℝ) * α = 2 / r ^ 2 by dsimp only [α]; ring]
    rw [hdens, withDensity_const]
  calc ENNReal.ofReal ((2 / r ^ 2) ^ n) * volume (E ∩ Metric.ball z₀ r)
      = ((ENNReal.ofReal ((2 / r ^ 2) ^ n) •
          (volume : Measure (EuclideanSpace ℂ (Fin n)))).restrict (Metric.ball z₀ r)) E := by
        rw [Measure.restrict_apply' isOpen_ball.measurableSet, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul]
    _ = Complex.bedfordTaylorMeasure (Metric.ball z₀ r) u E := by rw [hmeas]
    _ ≤ localBedfordTaylorCap (Metric.ball z₀ r) E :=
        bedfordTaylorMeasure_le_localBedfordTaylorCap hu_cd.continuous.continuousOn hu_psh hu_bdd

end LocalCapacity

/-! ### Global Kähler Monge–Ampère capacity -/

section GlobalCapacity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- The **global Kähler Monge–Ampère capacity** `cap_σ(S)` of a subset `S ⊆ M` on a complex
manifold `(M, σ)` with Kähler form `σ`:
`sup { ∫_S (σ + dd^c φ)^n / n! : φ ∈ ℋ(M, σ), -1 ≤ φ ≤ 0 }`. -/
def kahlerMongeAmpereCap [LindelofSpace M] (hσ : σ.IsKahler E) (S : Set M) : ℝ≥0∞ :=
  ⨆ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hφ : φ ∈ σ.kahlerPotentials)
    (_ : ∀ x, -1 ≤ φ x ∧ φ x ≤ 0),
    ((hσ.isKahler_perturbedForm_iff φ).mpr hφ).kahlerVolMeasure S

/-- Definitional formula for `kahlerMongeAmpereCap`. -/
theorem kahlerMongeAmpereCap_def [LindelofSpace M] (hσ : σ.IsKahler E) (S : Set M) :
    kahlerMongeAmpereCap hσ S =
      ⨆ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
        (hφ : φ ∈ σ.kahlerPotentials)
        (_ : ∀ x, -1 ≤ φ x ∧ φ x ≤ 0),
        ((hσ.isKahler_perturbedForm_iff φ).mpr hφ).kahlerVolMeasure S := by
  rw [kahlerMongeAmpereCap]

/-- Equal Kähler forms induce the same global Kähler Monge–Ampère capacity. -/
theorem kahlerMongeAmpereCap_congr [LindelofSpace M] {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M}
    (h : σ₁ = σ₂) (h₁ : σ₁.IsKahler E) (h₂ : σ₂.IsKahler E) (S : Set M) :
    kahlerMongeAmpereCap h₁ S = kahlerMongeAmpereCap h₂ S := by
  subst h; rfl

/-- The global Kähler Monge–Ampère capacity of the empty set is zero. -/
@[simp, grind =]
theorem kahlerMongeAmpereCap_empty [LindelofSpace M] (hσ : σ.IsKahler E) :
    kahlerMongeAmpereCap hσ ∅ = 0 := by
  refine le_antisymm ?_ bot_le
  exact iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ by simp

/-- Every admissible Kähler potential `φ ∈ ℋ(M, σ)` with `-1 ≤ φ ≤ 0` bounds
`kahlerMongeAmpereCap hσ S` from below. -/
theorem kahlerVolMeasure_perturbed_le_kahlerMongeAmpereCap [LindelofSpace M]
    (hσ : σ.IsKahler E) {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : φ ∈ σ.kahlerPotentials) (hφ_bdd : ∀ x, -1 ≤ φ x ∧ φ x ≤ 0) (S : Set M) :
    ((hσ.isKahler_perturbedForm_iff φ).mpr hφ).kahlerVolMeasure S ≤
      kahlerMongeAmpereCap hσ S :=
  le_iSup_of_le φ <| le_iSup_of_le hφ <| le_iSup_of_le hφ_bdd le_rfl

/-- Monotonicity of `kahlerMongeAmpereCap` in the measured subset. -/
theorem kahlerMongeAmpereCap_mono [LindelofSpace M] (hσ : σ.IsKahler E) {S₁ S₂ : Set M}
    (h : S₁ ⊆ S₂) :
    kahlerMongeAmpereCap hσ S₁ ≤ kahlerMongeAmpereCap hσ S₂ := by
  refine iSup_le fun φ ↦ iSup_le fun hφ ↦ iSup_le fun hφ_bdd ↦ ?_
  exact (measure_mono h).trans
    (kahlerVolMeasure_perturbed_le_kahlerMongeAmpereCap hσ hφ hφ_bdd S₂)

/-- Finite subadditivity of `kahlerMongeAmpereCap`. -/
theorem kahlerMongeAmpereCap_union_le [LindelofSpace M] (hσ : σ.IsKahler E) (S₁ S₂ : Set M) :
    kahlerMongeAmpereCap hσ (S₁ ∪ S₂) ≤
      kahlerMongeAmpereCap hσ S₁ + kahlerMongeAmpereCap hσ S₂ := by
  refine iSup_le fun φ ↦ iSup_le fun hφ ↦ iSup_le fun hφ_bdd ↦ ?_
  exact (measure_union_le S₁ S₂).trans <| add_le_add
    (kahlerVolMeasure_perturbed_le_kahlerMongeAmpereCap hσ hφ hφ_bdd S₁)
    (kahlerVolMeasure_perturbed_le_kahlerMongeAmpereCap hσ hφ hφ_bdd S₂)

/-- Countable subadditivity of `kahlerMongeAmpereCap`. -/
theorem kahlerMongeAmpereCap_iUnion_le [LindelofSpace M] {ι : Type*} [Countable ι]
    (hσ : σ.IsKahler E) (S : ι → Set M) :
    kahlerMongeAmpereCap hσ (⋃ i, S i) ≤ ∑' i, kahlerMongeAmpereCap hσ (S i) := by
  refine iSup_le fun φ ↦ iSup_le fun hφ ↦ iSup_le fun hφ_bdd ↦ ?_
  exact (measure_iUnion_le S).trans <| tsum_le_tsum fun i ↦
    kahlerVolMeasure_perturbed_le_kahlerMongeAmpereCap hσ hφ hφ_bdd (S i)

/-- The background Kähler volume measure is bounded above by the Kähler Monge–Ampère capacity
(taking the zero potential `φ = 0`). -/
theorem kahlerVolMeasure_le_kahlerMongeAmpereCap [LindelofSpace M]
    (hσ : σ.IsKahler E) (S : Set M) :
    hσ.kahlerVolMeasure S ≤ kahlerMongeAmpereCap hσ S := by
  have h0 : (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) ∈ σ.kahlerPotentials :=
    hσ.zero_mem_kahlerPotentials
  have h0_bdd : ∀ x : M, -1 ≤ (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) x ∧
      (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) x ≤ 0 := fun _ ↦ ⟨by norm_num, le_rfl⟩
  have hEq : ((hσ.isKahler_perturbedForm_iff 0).mpr h0).kahlerVolMeasure = hσ.kahlerVolMeasure :=
    SmoothTwoForm.IsKahler.kahlerVolMeasure_congr (SmoothTwoForm.perturbedForm_zero σ) _ _
  calc hσ.kahlerVolMeasure S
      = ((hσ.isKahler_perturbedForm_iff 0).mpr h0).kahlerVolMeasure S := by rw [hEq]
    _ ≤ kahlerMongeAmpereCap hσ S :=
        kahlerVolMeasure_perturbed_le_kahlerMongeAmpereCap hσ h0 h0_bdd S

/-- On a compact Hausdorff complex manifold of positive complex dimension, `kahlerMongeAmpereCap`
is bounded above by the total Kähler volume `hσ.kahlerVolMeasure Set.univ`. -/
theorem kahlerMongeAmpereCap_le_univ [BorelSpace M] [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) (hn0 : 0 < Module.finrank ℂ E) (S : Set M) :
    kahlerMongeAmpereCap hσ S ≤ hσ.kahlerVolMeasure Set.univ := by
  refine iSup_le fun φ ↦ iSup_le fun hφ ↦ iSup_le fun _ ↦ ?_
  calc ((hσ.isKahler_perturbedForm_iff φ).mpr hφ).kahlerVolMeasure S
      ≤ ((hσ.isKahler_perturbedForm_iff φ).mpr hφ).kahlerVolMeasure Set.univ :=
        measure_mono (subset_univ S)
    _ = hσ.kahlerVolMeasure Set.univ :=
        hσ.kahlerVolMeasure_perturbed_univ rfl hn0 hφ

/-- On a compact Hausdorff complex manifold of positive complex dimension, the Kähler Monge–Ampère
capacity of the whole manifold equals its total Kähler volume. -/
@[simp, grind =]
theorem kahlerMongeAmpereCap_univ [BorelSpace M] [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) (hn0 : 0 < Module.finrank ℂ E) :
    kahlerMongeAmpereCap hσ Set.univ = hσ.kahlerVolMeasure Set.univ :=
  le_antisymm (kahlerMongeAmpereCap_le_univ hσ hn0 Set.univ)
    (kahlerVolMeasure_le_kahlerMongeAmpereCap hσ Set.univ)

end GlobalCapacity

/-! ### Guedj–Zeriahi Sublevel Capacity Decay Theorem -/

section SublevelFormHelpers

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Private helper: `integralTopForm` of a difference of smooth top forms on a compact manifold. -/
private theorem integralTopForm_sub_smooth [FiniteDimensional ℂ E] [CompactSpace M] {k : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin k))
    (α β : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    integralTopForm o (α - β).1 = integralTopForm o α.1 - integralTopForm o β.1 := by
  have h : α.1 = β.1 + (α - β).1 := by
    rw [Submodule.coe_sub, add_sub_cancel]
  have hadd := integralTopForm_add_of_compactSpace o (β.isSmoothForm.of_le bot_le)
    ((α - β).isSmoothForm.of_le bot_le)
  rw [← h] at hadd
  linarith

/-- Private helper: `integralTopForm` of a finite sum of smooth top forms on a compact manifold. -/
private theorem integralTopForm_sum_smooth [FiniteDimensional ℂ E] [CompactSpace M] {k : ℕ}
    {ι : Type*} (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin k))
    (s : Finset ι) (f : ι → SmoothForm 𝓘(ℝ, E) M ℝ k) :
    integralTopForm o (∑ i ∈ s, f i).1 = ∑ i ∈ s, integralTopForm o (f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Submodule.coe_zero]
    have h0 : (0 : RoughForm 𝓘(ℝ, E) M ℝ k) = (0 : ℝ) • 0 := by simp
    conv_lhs => rw [h0]
    rw [integralTopForm_smul, zero_mul]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add,
      integralTopForm_add_of_compactSpace o ((f a).isSmoothForm.of_le bot_le)
        ((∑ i ∈ s, f i).isSmoothForm.of_le bot_le), ih]

/-- Private helper: moving `k`-th updated slot to slot `0` via `Equiv.swap 0 k`. -/
private theorem wedgeProd_update_eq_cast_wedge {m : ℕ}
    (τ : Fin (m + 1) → SmoothTwoForm 𝓘(ℝ, E) M) (k : Fin (m + 1))
    (δ : SmoothTwoForm 𝓘(ℝ, E) M) :
    SmoothTwoForm.wedgeProd (Function.update τ k δ) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) (by omega : 2 + 2 * m = 2 * (m + 1))
        (SmoothForm.wedge δ
          (SmoothTwoForm.wedgeProd (fun j : Fin m ↦ τ (Equiv.swap 0 k j.succ)))) := by
  rw [← SmoothTwoForm.wedgeProd_comp_perm (Function.update τ k δ) (Equiv.swap 0 k)]
  have hcomp : Function.update τ k δ ∘ Equiv.swap 0 k =
      Fin.cons δ (fun j : Fin m ↦ τ (Equiv.swap 0 k j.succ)) := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp only [Function.comp_apply, Equiv.swap_apply_left, Function.update_self, Fin.cons_zero]
    · intro j
      have hne : Equiv.swap (0 : Fin (m + 1)) k j.succ ≠ k := by
        intro h
        have h0 : j.succ = 0 := (Equiv.swap (0 : Fin (m + 1)) k).injective
          (by rw [h, Equiv.swap_apply_left])
        exact Fin.succ_ne_zero j h0
      simp only [Function.comp_apply, Function.update_of_ne hne, Fin.cons_succ]
  rw [hcomp, SmoothTwoForm.wedgeProd_cons]

/-- Private helper: telescoping difference of two `wedgeProd`s of `(m + 1)` two-forms. -/
private theorem wedgeProd_sub_eq_sum {m : ℕ}
    (τ₁ τ₂ : Fin (m + 1) → SmoothTwoForm 𝓘(ℝ, E) M) :
    SmoothTwoForm.wedgeProd τ₁ - SmoothTwoForm.wedgeProd τ₂ =
      ∑ k : Fin (m + 1),
        SmoothTwoForm.wedgeProd
          (Function.update
            (fun j : Fin (m + 1) ↦ if j.val < k.val then τ₁ j else τ₂ j)
            k (τ₁ k - τ₂ k)) := by
  let A : ℕ → Fin (m + 1) → SmoothTwoForm 𝓘(ℝ, E) M :=
    fun r j ↦ if j.val < r then τ₁ j else τ₂ j
  have hA0 : A 0 = τ₂ := by ext j; simp [A]
  have hAn : A (m + 1) = τ₁ := by ext j; simp [A, j.isLt]
  have hstep : ∀ k : Fin (m + 1),
      SmoothTwoForm.wedgeProd (A (k.val + 1)) - SmoothTwoForm.wedgeProd (A k.val) =
        SmoothTwoForm.wedgeProd (Function.update (A k.val) k (τ₁ k - τ₂ k)) := by
    intro k
    have h1 : A (k.val + 1) = Function.update (A k.val) k (τ₂ k + (τ₁ k - τ₂ k)) := by
      ext j
      by_cases hjk : j = k
      · subst hjk; simp [A]
      · rw [Function.update_of_ne hjk]
        have hval : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
        dsimp only [A]
        have hiff : j.val < k.val + 1 ↔ j.val < k.val := by omega
        simp [hiff]
    have h0 : A k.val = Function.update (A k.val) k (τ₂ k) := by
      ext j
      by_cases hjk : j = k
      · subst hjk; simp [A]
      · rw [Function.update_of_ne hjk]
    conv_lhs => rw [h1, SmoothTwoForm.wedgeProd_update_add, ← h0]
    abel
  have htele : ∀ r : ℕ, r ≤ m + 1 →
      SmoothTwoForm.wedgeProd (A r) - SmoothTwoForm.wedgeProd (A 0) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val < r),
          (SmoothTwoForm.wedgeProd (A (k.val + 1)) - SmoothTwoForm.wedgeProd (A k.val)) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      let kr : Fin (m + 1) := ⟨r, hr⟩
      have hfilt : Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val < r + 1) =
          insert kr (Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val < r)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
          kr]
        omega
      have hnotmem : kr ∉ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val < r) := by
        simp [kr]
      rw [hfilt, Finset.sum_insert hnotmem, ← ih (Nat.le_of_succ_le hr)]
      change SmoothTwoForm.wedgeProd (A (r + 1)) - SmoothTwoForm.wedgeProd (A 0) =
        (SmoothTwoForm.wedgeProd (A (r + 1)) - SmoothTwoForm.wedgeProd (A r)) +
          (SmoothTwoForm.wedgeProd (A r) - SmoothTwoForm.wedgeProd (A 0))
      abel
  have hfull := htele (m + 1) le_rfl
  rw [hAn, hA0, Finset.filter_true_of_mem (fun k _ ↦ k.isLt)] at hfull
  rw [hfull]
  refine Finset.sum_congr rfl fun k _ ↦ hstep k

/-- Private helper: two `(m + 1)`-tuples of closed smooth two-forms that differ pairwise by exact
two-forms have cohomologous wedge products. -/
private theorem wedgeProd_sub_mem_exactForms {m : ℕ}
    {τ₁ τ₂ : Fin (m + 1) → SmoothTwoForm 𝓘(ℝ, E) M}
    (h₁ : ∀ i, (τ₁ i).IsClosed) (h₂ : ∀ i, (τ₂ i).IsClosed)
    (hex : ∀ i, τ₁ i - τ₂ i ∈ exactForms 𝓘(ℝ, E) M 2) :
    SmoothTwoForm.wedgeProd τ₁ - SmoothTwoForm.wedgeProd τ₂ ∈
      exactForms 𝓘(ℝ, E) M (2 * (m + 1)) := by
  rw [wedgeProd_sub_eq_sum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [wedgeProd_update_eq_cast_wedge]
  refine cast_mem_exactForms (by omega : 2 + 2 * m = 2 * (m + 1)) ?_
  refine SmoothForm.wedge_mem_exactForms_of_left_mem (hex k) ?_
  rw [mem_closedForms]
  exact (SmoothTwoForm.wedgeProd _).isClosed_def.mp <|
    SmoothTwoForm.wedgeProd_isClosed fun j ↦ by
      split_ifs
      · exact h₁ _
      · exact h₂ _

/-- Private helper: `funSMulₗ` commutes with `LinearEquiv.cast` and left-factors through `wedge`. -/
private theorem funSMulₗ_cast_wedge {a b c : ℕ} (h : a + b = c)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ a) (β : SmoothForm 𝓘(ℝ, E) M ℝ b) :
    SmoothForm.funSMulₗ u (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) h
        (SmoothForm.wedge α β)) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) h
        (SmoothForm.wedge (SmoothForm.funSMulₗ u α) β) := by
  subst h
  ext x v
  change (SmoothForm.funSMulₗ u (SmoothForm.wedge α β)).1 x v =
    (SmoothForm.wedge (SmoothForm.funSMulₗ u α) β).1 x v
  simp only [SmoothForm.coe_funSMulₗ, SmoothForm.coe_wedge, ContinuousAlternatingMap.smul_apply,
    RoughForm.wedge_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  ring

/-- Private helper: pointwise inequality for `integralTopForm` of smooth forms on a compact
manifold. -/
private theorem integralTopForm_le_of_pointwise [FiniteDimensional ℂ E] [CompactSpace M]
    {k : ℕ} [NeZero k] (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin k))
    {α β : SmoothForm 𝓘(ℝ, E) M ℝ k}
    (hle : ∀ x (c : Module.Basis (Fin k) ℝ (TangentSpace 𝓘(ℝ, E) x)),
      c.orientation = o.orientationAt x → α.1 x c ≤ β.1 x c) :
    integralTopForm o α.1 ≤ integralTopForm o β.1 := by
  have hnn : 0 ≤ integralTopForm o (β - α).1 := by
    refine integralTopForm_nonneg o fun x c hc ↦ ?_
    change 0 ≤ β.1 x c - α.1 x c
    linarith [hle x c hc]
  rw [integralTopForm_sub_smooth] at hnn
  linarith

end SublevelFormHelpers

section SublevelDecay

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- **Stokes potential-integral comparison lemma**: on a compact Hausdorff Kähler manifold
`(M, σ)` of complex dimension `n ≥ 1`, for all smooth Kähler potentials `φ, ψ ∈ ℋ(M, σ)` with
`-1 ≤ ψ ≤ 0`,
`∫ (-φ) d(ω_ψ^n / n!) ≤ ∫ (-φ) d(σ^n / n!) + n * Vol(M, σ)`. -/
theorem integral_neg_perturbed_le_add_finrank_mul_vol [BorelSpace M] [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : φ ∈ σ.kahlerPotentials) (hψ : ψ ∈ σ.kahlerPotentials)
    (hψ_bdd : ∀ x, -1 ≤ ψ x ∧ ψ x ≤ 0) :
    ∫ x, (-φ x) ∂((hσ.isKahler_perturbedForm_iff ψ).mpr hψ).kahlerVolMeasure ≤
      ∫ x, (-φ x) ∂hσ.kahlerVolMeasure + (n : ℝ) * (hσ.kahlerVolMeasure Set.univ).toReal := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn0
  have _ : NeZero (2 * (m + 1)) := ⟨by omega⟩
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  set ωφ := σ.perturbedForm φ
  set ωψ := σ.perturbedForm ψ
  have hωφ : ωφ.IsKahler E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  have hωψ : ωψ.IsKahler E := (hσ.isKahler_perturbedForm_iff ψ).mpr hψ
  -- Step 1: Express Bochner integrals via `integralTopForm`.
  have hint_ψ : ∫ x, (-φ x) ∂hωψ.kahlerVolMeasure =
      (((m + 1).factorial : ℝ)⁻¹) *
        integralTopForm o (SmoothForm.funSMulₗ (-φ) (ωψ.wedgePow (m + 1))).1 := by
    rw [hωψ.integral_kahlerVolMeasure_eq_integralTopForm hn hn0 (f := fun x ↦ -φ x)
      φ.contMDiff.continuous.neg]
    have hfun : (fun x ↦ (-φ x) • (ωψ.volumeForm (m + 1)).1 x) =
        (((m + 1).factorial : ℝ)⁻¹) • (SmoothForm.funSMulₗ (-φ) (ωψ.wedgePow (m + 1))).1 := by
      funext x
      rw [SmoothTwoForm.volumeForm_apply, Pi.smul_apply, SmoothForm.coe_funSMulₗ]
      dsimp only
      rw [SmoothForm.wedgePow_apply, smul_comm]
      rfl
    rw [hfun, integralTopForm_smul]
  have hint_σ : ∫ x, (-φ x) ∂hσ.kahlerVolMeasure =
      (((m + 1).factorial : ℝ)⁻¹) *
        integralTopForm o (SmoothForm.funSMulₗ (-φ) (σ.wedgePow (m + 1))).1 := by
    rw [hσ.integral_kahlerVolMeasure_eq_integralTopForm hn hn0 (f := fun x ↦ -φ x)
      φ.contMDiff.continuous.neg]
    have hfun : (fun x ↦ (-φ x) • (σ.volumeForm (m + 1)).1 x) =
        (((m + 1).factorial : ℝ)⁻¹) • (SmoothForm.funSMulₗ (-φ) (σ.wedgePow (m + 1))).1 := by
      funext x
      rw [SmoothTwoForm.volumeForm_apply, Pi.smul_apply, SmoothForm.coe_funSMulₗ]
      dsimp only
      rw [SmoothForm.wedgePow_apply, smul_comm]
      rfl
    rw [hfun, integralTopForm_smul]
  have hvol_σ : (hσ.kahlerVolMeasure Set.univ).toReal =
      (((m + 1).factorial : ℝ)⁻¹) * integralTopForm o (σ.wedgePow (m + 1)).1 := by
    have h1 := hσ.integral_kahlerVolMeasure_eq_integralTopForm hn hn0
      (f := fun _ ↦ (1 : ℝ)) continuous_const
    simp only [integral_const, Measure.real, smul_eq_mul, mul_one, one_smul] at h1
    have hfun : (σ.volumeForm (m + 1)).1 =
        (((m + 1).factorial : ℝ)⁻¹) • (σ.wedgePow (m + 1)).1 := by
      funext x
      rw [SmoothTwoForm.volumeForm_apply, Pi.smul_apply, SmoothForm.wedgePow_apply]
    rw [h1, hfun, integralTopForm_smul]
  -- Step 2: Reduce to comparing `∫ (-φ) (ω_ψ^{m+1} - σ^{m+1})` with `(m + 1) * ∫ σ^{m+1}`.
  suffices hmain :
      integralTopForm o (SmoothForm.funSMulₗ (-φ) (ωψ.wedgePow (m + 1) - σ.wedgePow (m + 1))).1 ≤
        ((m + 1 : ℕ) : ℝ) * integralTopForm o (σ.wedgePow (m + 1)).1 by
    have hfac_pos : (0 : ℝ) < (((m + 1).factorial : ℝ)⁻¹) := by positivity
    have hsub : ∫ x, (-φ x) ∂hωψ.kahlerVolMeasure - ∫ x, (-φ x) ∂hσ.kahlerVolMeasure =
        (((m + 1).factorial : ℝ)⁻¹) *
          integralTopForm o (SmoothForm.funSMulₗ (-φ)
            (ωψ.wedgePow (m + 1) - σ.wedgePow (m + 1))).1 := by
      rw [hint_ψ, hint_σ, ← mul_sub, map_sub, integralTopForm_sub_smooth]
    have hmul : (((m + 1).factorial : ℝ)⁻¹) *
        integralTopForm o (SmoothForm.funSMulₗ (-φ)
          (ωψ.wedgePow (m + 1) - σ.wedgePow (m + 1))).1 ≤
        ((m + 1 : ℕ) : ℝ) * (hσ.kahlerVolMeasure Set.univ).toReal := by
      rw [hvol_σ, ← mul_assoc, mul_comm ((m + 1 : ℕ) : ℝ) (((m + 1).factorial : ℝ)⁻¹), mul_assoc]
      exact mul_le_mul_of_nonneg_left hmain hfac_pos.le
    linarith
  -- Step 3: Telescope `ω_ψ^{m+1} - σ^{m+1}` and bound each summand via `DDbarStokes`.
  conv_lhs => rw [← SmoothTwoForm.wedgeProd_const ωψ (m + 1),
    ← SmoothTwoForm.wedgeProd_const σ (m + 1), wedgeProd_sub_eq_sum, map_sum,
    integralTopForm_sum_smooth]
  have hsum_bound : ∀ k : Fin (m + 1),
      integralTopForm o
        (SmoothForm.funSMulₗ (-φ)
          (SmoothTwoForm.wedgeProd
            (Function.update
              (fun j : Fin (m + 1) ↦ if j.val < k.val then ωψ else σ)
              k (ωψ - σ)))).1 ≤
        integralTopForm o (σ.wedgePow (m + 1)).1 := by
    intro k
    let Bk : Fin m → SmoothTwoForm 𝓘(ℝ, E) M :=
      fun j ↦ if (Equiv.swap (0 : Fin (m + 1)) k j.succ).val < k.val then ωψ else σ
    have hBk_kahler : ∀ j, (Bk j).IsKahler E := fun j ↦ by
      dsimp only [Bk]; split_ifs <;> assumption
    have hBk_closed : (SmoothTwoForm.wedgeProd Bk).IsClosed :=
      SmoothTwoForm.wedgeProd_isClosed fun j ↦ (hBk_kahler j).isClosed
    have hBk_type : (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothTwoForm.wedgeProd Bk)).IsOfType
        (SmoothAlmostComplexStructure.ofComplexManifold E M) m m :=
      SmoothTwoForm.wedgeProd_isOfType fun j ↦ (hBk_kahler j).invariant
    have hωψ_sub : ωψ - σ = realIDelDelBar E ψ := SmoothTwoForm.perturbedForm_sub_self σ ψ
    have hωφ_sub : ωφ - σ = realIDelDelBar E φ := SmoothTwoForm.perturbedForm_sub_self σ φ
    -- Rewrite the `k`-th summand via `wedgeProd_update_eq_cast_wedge` and apply `DDbarStokes`.
    rw [wedgeProd_update_eq_cast_wedge, hωψ_sub, funSMulₗ_cast_wedge]
    have hstokes := integralTopForm_funSMul_realIDelDelBar_wedge_eq_succ hn (-φ) ψ
      hBk_closed hBk_type
    rw [hstokes]
    -- Convert `ψ • i∂∂̄(-φ)` to `(-ψ) • (ω_φ - σ)`.
    have hswap_neg : SmoothForm.funSMulₗ ψ (realIDelDelBar E (-φ)) =
        SmoothForm.funSMulₗ (-ψ) (ωφ - σ) := by
      rw [hωφ_sub, map_neg, map_neg]
      ext x v
      simp only [Submodule.coe_neg, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
        SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, ContMDiffMap.coe_neg,
        smul_eq_mul]
      ring
    rw [hswap_neg]
    -- Expand `(-ψ) • (ω_φ - σ) ∧ Θ = (-ψ) • η₁ - (-ψ) • η₂`.
    set η₁ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (m + 1)) :=
      SmoothTwoForm.wedgeProd (Fin.cons ωφ Bk)
    set η₂ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (m + 1)) :=
      SmoothTwoForm.wedgeProd (Fin.cons σ Bk)
    have hexpand : LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * m = 2 * (m + 1))
        (SmoothForm.wedge (SmoothForm.funSMulₗ (-ψ) (ωφ - σ)) (SmoothTwoForm.wedgeProd Bk)) =
        SmoothForm.funSMulₗ (-ψ) η₁ - SmoothForm.funSMulₗ (-ψ) η₂ := by
      rw [← funSMulₗ_cast_wedge, ← map_sub, LinearMap.map_sub₂, map_sub]
      congr 1
      rw [show η₁ = _ from SmoothTwoForm.wedgeProd_cons ωφ Bk,
        show η₂ = _ from SmoothTwoForm.wedgeProd_cons σ Bk]
    rw [hexpand]
    -- Pointwise positivity bound `(-ψ) • η₁ - (-ψ) • η₂ ≤ η₁`.
    have hle_η₁ : integralTopForm o (SmoothForm.funSMulₗ (-ψ) η₁ - SmoothForm.funSMulₗ (-ψ) η₂).1 ≤
        integralTopForm o η₁.1 := by
      refine integralTopForm_le_of_pointwise o fun x c hc ↦ ?_
      have hη₁_nn : 0 ≤ η₁.1 x c := wedgeProd_apply_nonneg_of_isNonneg hσ hn (Fin.cons ωφ Bk)
        (Fin.cases hωφ.isNonneg fun j ↦ (hBk_kahler j).isNonneg) x c hc
      have hη₂_nn : 0 ≤ η₂.1 x c := wedgeProd_apply_nonneg_of_isNonneg hσ hn (Fin.cons σ Bk)
        (Fin.cases hσ.isNonneg fun j ↦ (hBk_kahler j).isNonneg) x c hc
      have hψ_nn : 0 ≤ -ψ x := neg_nonneg.mpr (hψ_bdd x).2
      have hψ_le1 : -ψ x ≤ 1 := by linarith [(hψ_bdd x).1]
      simp only [Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
        SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, ContMDiffMap.coe_neg,
        Pi.neg_apply, smul_eq_mul]
      nlinarith
    -- Stokes cohomology invariance: `∫ η₁ = ∫ σ^{m+1}`.
    have hη₁_eq : integralTopForm o η₁.1 = integralTopForm o (σ.wedgePow (m + 1)).1 := by
      have hex : η₁ - SmoothTwoForm.wedgeProd (fun _ : Fin (m + 1) ↦ σ) ∈
          exactForms 𝓘(ℝ, E) M (2 * (m + 1)) := by
        refine wedgeProd_sub_mem_exactForms
          (Fin.cases hωφ.isClosed fun j ↦ (hBk_kahler j).isClosed)
          (fun _ ↦ hσ.isClosed)
          (Fin.cases (σ.perturbedForm_sub_mem_exactForms φ) fun j ↦ ?_)
        simp only [Fin.cons_succ]
        dsimp only [Bk]
        split_ifs
        · exact σ.perturbedForm_sub_mem_exactForms ψ
        · rw [sub_self]; exact Submodule.zero_mem _
      have hzero := TauCeti.integralTopForm_eq_zero_of_mem_exactForms (by omega) o hex
      rw [integralTopForm_sub_smooth, SmoothTwoForm.wedgeProd_const] at hzero
      linarith
    linarith
  calc ∑ k : Fin (m + 1), integralTopForm o
        (SmoothForm.funSMulₗ (-φ)
          (SmoothTwoForm.wedgeProd
            (Function.update
              (fun j : Fin (m + 1) ↦ if j.val < k.val then ωψ else σ)
              k (ωψ - σ)))).1
      ≤ ∑ _k : Fin (m + 1), integralTopForm o (σ.wedgePow (m + 1)).1 :=
        Finset.sum_le_sum fun k _ ↦ hsum_bound k
    _ = ((m + 1 : ℕ) : ℝ) * integralTopForm o (σ.wedgePow (m + 1)).1 := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- **Guedj–Zeriahi Sublevel Capacity Decay Theorem (Guedj–Zeriahi 2005, Proposition 2.6)**:
on a compact Hausdorff Kähler manifold `(M, σ)` of complex dimension `n ≥ 1`, for every smooth
Kähler potential `φ ∈ ℋ(M, σ)` with `φ ≤ 0` and every `t > 0`,
`cap_σ({x | φ x ≤ -t}) ≤ (∫ (-φ) d(σ^n / n!) + n Vol(M, σ)) / t`. -/
theorem kahlerMongeAmpereCap_sublevel_le [BorelSpace M] [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : φ ∈ σ.kahlerPotentials) (hφ_le : ∀ x, φ x ≤ 0) {t : ℝ} (ht : 0 < t) :
    kahlerMongeAmpereCap hσ {x | φ x ≤ -t} ≤
      ENNReal.ofReal
        ((∫ x, (-φ x) ∂hσ.kahlerVolMeasure + (n : ℝ) * (hσ.kahlerVolMeasure Set.univ).toReal) /
          t) := by
  refine iSup_le fun ψ ↦ iSup_le fun hψ ↦ iSup_le fun hψ_bdd ↦ ?_
  set μ := ((hσ.isKahler_perturbedForm_iff ψ).mpr hψ).kahlerVolMeasure
  have hInt : Integrable (fun x ↦ -φ x) μ :=
    φ.contMDiff.continuous.neg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmarkov : t * (μ {x | φ x ≤ -t}).toReal ≤ ∫ x, (-φ x) ∂μ := by
    have hset : {x | φ x ≤ -t} = {x | t ≤ -φ x} := by
      ext x
      simp only [mem_ofPred_eq]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hset]
    simpa [Measure.real] using
      mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun x ↦ neg_nonneg.mpr (hφ_le x)) hInt t
  have hstokes := integral_neg_perturbed_le_add_finrank_mul_vol hσ hn hn0 hφ hψ hψ_bdd
  have hreal_le : (μ {x | φ x ≤ -t}).toReal ≤
      (∫ x, (-φ x) ∂hσ.kahlerVolMeasure + (n : ℝ) * (hσ.kahlerVolMeasure Set.univ).toReal) / t := by
    rw [le_div_iff₀ ht, mul_comm]
    exact hmarkov.trans hstokes
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x | φ x ≤ -t})]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- **Vanishing of sublevel capacity at infinity**: for every nonpositive smooth Kähler potential
`φ ∈ ℋ(M, σ)` on a compact Hausdorff Kähler manifold of positive complex dimension,
`cap_σ({x | φ x ≤ -t}) → 0` as `t → ∞`. -/
theorem tendsto_kahlerMongeAmpereCap_sublevel_zero [BorelSpace M] [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) (hn0 : 0 < Module.finrank ℂ E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : φ ∈ σ.kahlerPotentials) (hφ_le : ∀ x, φ x ≤ 0) :
    Tendsto (fun t : ℝ ↦ kahlerMongeAmpereCap hσ {x | φ x ≤ -t}) atTop (𝓝 0) := by
  let C : ℝ := ∫ x, (-φ x) ∂hσ.kahlerVolMeasure +
    (Module.finrank ℂ E : ℝ) * (hσ.kahlerVolMeasure Set.univ).toReal
  have hlim : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (C / t)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto).comp
      (tendsto_const_nhds.div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact kahlerMongeAmpereCap_sublevel_le hσ rfl hn0 hφ hφ_le ht

end SublevelDecay

/-! ### Non-degenerate witnesses -/

section Witnesses

/-- Non-degenerate witness for `localBedfordTaylorCap` on the unit ball in `ℂ`: the unit ball has
strictly positive capacity while the empty set has zero capacity. -/
private theorem localBedfordTaylorCap_unitBall_witness :
    0 < localBedfordTaylorCap (Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1)
          (Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1) ∧
      localBedfordTaylorCap (Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1) ∅ = 0 := by
  refine ⟨?_, localBedfordTaylorCap_empty _⟩
  have hle := volume_le_localBedfordTaylorCap_ball (n := 1) 0 zero_lt_one
    (Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1)
  rw [inter_self] at hle
  have hpos_coeff : (0 : ℝ≥0∞) < ENNReal.ofReal ((2 / (1 : ℝ) ^ 2) ^ 1) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hpos_vol : (0 : ℝ≥0∞) < volume (Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1) :=
    isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩
  exact (ENNReal.mul_pos hpos_coeff.ne' hpos_vol.ne').trans_le hle

/-- Non-degenerate witness for `kahlerMongeAmpereCap` on the Gaussian complex torus
`ℂ / (ℤ + ℤ i)`: the full torus has strictly positive finite capacity while the empty set has zero
capacity. -/
private theorem kahlerMongeAmpereCap_gaussianTorus_witness :
    let _ : MeasurableSpace PaperLib.Geometry.Complex.GaussianComplexTorus :=
      borel PaperLib.Geometry.Complex.GaussianComplexTorus
    0 < kahlerMongeAmpereCap
        PaperLib.Geometry.Complex.isKahler_gaussianTorusKahlerForm Set.univ ∧
      kahlerMongeAmpereCap
        PaperLib.Geometry.Complex.isKahler_gaussianTorusKahlerForm Set.univ < ⊤ ∧
      kahlerMongeAmpereCap
        PaperLib.Geometry.Complex.isKahler_gaussianTorusKahlerForm ∅ = 0 := by
  let _ : MeasurableSpace PaperLib.Geometry.Complex.GaussianComplexTorus :=
    borel PaperLib.Geometry.Complex.GaussianComplexTorus
  have _ : BorelSpace PaperLib.Geometry.Complex.GaussianComplexTorus := ⟨rfl⟩
  have _ : Nonempty PaperLib.Geometry.Complex.GaussianComplexTorus := ⟨Quotient.mk _ 0⟩
  have hn0 : 0 < Module.finrank ℂ ℂ := by simp
  refine ⟨?_, ?_, kahlerMongeAmpereCap_empty _⟩
  · rw [kahlerMongeAmpereCap_univ
        PaperLib.Geometry.Complex.isKahler_gaussianTorusKahlerForm hn0]
    exact PaperLib.Geometry.Complex.isKahler_gaussianTorusKahlerForm.kahlerVolMeasure_univ_pos
  · rw [kahlerMongeAmpereCap_univ
        PaperLib.Geometry.Complex.isKahler_gaussianTorusKahlerForm hn0]
    exact measure_lt_top _ _

end Witnesses

end PaperLib.MongeAmpere.Regularity
