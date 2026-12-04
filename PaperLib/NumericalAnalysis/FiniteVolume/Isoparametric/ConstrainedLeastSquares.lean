module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Constrained Linear Least Squares and Cell-Average Polynomial Reconstruction

Equality-constrained linear least-squares approximation on arbitrary real vector spaces,
its specialization to Lebesgue cell-integral reconstruction on planar polynomial spaces
`MvPolynomial.restrictTotalDegree (Fin 2) ℝ k`, and concrete `P_1` uniqueness and
non-uniqueness sharpness witnesses on planar cells `Fin 2 → ℝ`.

## Main declarations

- General constrained linear least squares:
  * `PaperLib.NumericalAnalysis.Isoparametric.lsObjective`, `lsObjective_def`,
    `lsObjective_empty`, `lsObjective_singleton`, `lsObjective_nonneg`,
    `lsObjective_eq_zero_iff`, `lsObjective_add`
  * `PaperLib.NumericalAnalysis.Isoparametric.IsConstrainedLS`, `isConstrainedLS_def`,
    `isConstrainedLS_iff`, `isConstrainedLS_iff_normal`
  * `PaperLib.NumericalAnalysis.Isoparametric.exists_isConstrainedLS`,
    `exists_isConstrainedLS_of_ne_zero`, `unique_isConstrainedLS_of_injOn_ker`,
    `existsUnique_isConstrainedLS`, `unique_isConstrainedLS_of_injective`,
    `existsUnique_isConstrainedLS_of_injective`, `isConstrainedLS_exact`,
    `eq_of_isConstrainedLS_exact`, `apply_sum_smul_eq`
- Cell-average functionals on `MvPolynomial.restrictTotalDegree (Fin 2) ℝ k`:
  * `PaperLib.NumericalAnalysis.Isoparametric.mem_restrictTotalDegree_C`,
    `constRestrictTotalDegree`, `constRestrictTotalDegree_def`,
    `coe_constRestrictTotalDegree`, `integrableOn_mvPolynomial_of_isBounded`
  * `PaperLib.NumericalAnalysis.Isoparametric.cellIntegralLM`, `cellIntegralLM_def`,
    `cellIntegralLM_apply`, `cellIntegralLM_C`, `cellIntegralLM_const`
  * `PaperLib.NumericalAnalysis.Isoparametric.exists_isConstrainedLS_cellAvg`,
    `exists_isConstrainedLS_cellAvg_of_measure`, `existsUnique_isConstrainedLS_cellAvg`,
    `isConstrainedLS_cellAvg_exact`, `eq_of_isConstrainedLS_cellAvg_exact`,
    `isConstrainedLS_cellAvg_const`, `eq_const_of_isConstrainedLS_cellAvg`
- Planar `P_1` non-vacuity and sharpness witnesses:
  * `PaperLib.NumericalAnalysis.Isoparametric.rectCell`, `rectCell_def`,
    `isBounded_rectCell`, `volume_real_rectCell`, `affinePoly`, `coe_affinePoly`,
    `exists_eq_affinePoly`, `cellIntegralLM_rectCell_affinePoly`
  * `PaperLib.NumericalAnalysis.Isoparametric.fourSquareCell`, `fourSquareCell_def`,
    `existsUnique_isConstrainedLS_planarP1_fourSquare`, `collinearSquareCell`,
    `collinearSquareCell_def`, `exists_not_unique_isConstrainedLS_planarP1_collinear`,
    `not_exists_isConstrainedLS_of_zero_functional`,
    `not_exists_isConstrainedLS_cellAvg_of_empty`

## References

* Å. Björck, *Numerical Methods for Least Squares Problems*, Society for Industrial and Applied
  Mathematics, Philadelphia, PA, 1996, doi:10.1137/1.9781611971484.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 2nd ed.,
  Springer-Verlag, New York, 2002, doi:10.1007/978-1-4757-3658-8.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace PaperLib.NumericalAnalysis.Isoparametric

/-! ### 1. General Constrained Linear Least Squares -/

section ConstrainedLS

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Linear least-squares objective `∑ j ∈ S, (μ j q - b j) ^ 2` for a family of linear
functionals `μ : ι → V →ₗ[ℝ] ℝ`, finite stencil `S : Finset ι`, target vector `b : ι → ℝ`,
and candidate `q : V`. -/
def lsObjective (μ : ι → V →ₗ[ℝ] ℝ) (S : Finset ι) (b : ι → ℝ) (q : V) : ℝ :=
  ∑ j ∈ S, (μ j q - b j) ^ 2

/-- Definitional expansion of `lsObjective`. -/
theorem lsObjective_def (μ : ι → V →ₗ[ℝ] ℝ) (S : Finset ι) (b : ι → ℝ) (q : V) :
    lsObjective μ S b q = ∑ j ∈ S, (μ j q - b j) ^ 2 := by rfl

@[simp, grind =]
theorem lsObjective_empty (μ : ι → V →ₗ[ℝ] ℝ) (b : ι → ℝ) (q : V) :
    lsObjective μ ∅ b q = 0 := by
  simp [lsObjective]

@[simp, grind =]
theorem lsObjective_singleton (μ : ι → V →ₗ[ℝ] ℝ) (i : ι) (b : ι → ℝ) (q : V) :
    lsObjective μ {i} b q = (μ i q - b i) ^ 2 := by
  simp [lsObjective]

/-- The least-squares objective `lsObjective` is always nonnegative. -/
theorem lsObjective_nonneg (μ : ι → V →ₗ[ℝ] ℝ) (S : Finset ι) (b : ι → ℝ) (q : V) :
    0 ≤ lsObjective μ S b q :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The least-squares objective vanishes on `S` if and only if `μ j q = b j` for every
`j ∈ S`. -/
@[grind =]
theorem lsObjective_eq_zero_iff (μ : ι → V →ₗ[ℝ] ℝ) (S : Finset ι) (b : ι → ℝ) (q : V) :
    lsObjective μ S b q = 0 ↔ ∀ j ∈ S, μ j q = b j := by
  rw [lsObjective_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ by rw [h j hj, sub_self, sq_eq_zero_iff]⟩
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h j hj))

/-- Quadratic expansion of `lsObjective μ S b (q + w)` around `q`. -/
theorem lsObjective_add (μ : ι → V →ₗ[ℝ] ℝ) (S : Finset ι) (b : ι → ℝ) (q w : V) :
    lsObjective μ S b (q + w) =
      lsObjective μ S b q + 2 * ∑ j ∈ S, (μ j q - b j) * μ j w + ∑ j ∈ S, (μ j w) ^ 2 := by
  simp only [lsObjective_def, map_add]
  have hterm : ∀ j ∈ S, (μ j q + μ j w - b j) ^ 2 =
      (μ j q - b j) ^ 2 + 2 * ((μ j q - b j) * μ j w) + (μ j w) ^ 2 := fun j _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]

/-- Predicate asserting that `q : V` solves the equality-constrained linear least-squares
problem: `μ i₀ q = b i₀` and `lsObjective μ S b q ≤ lsObjective μ S b q'` for every
`q' : V` satisfying `μ i₀ q' = b i₀`. -/
def IsConstrainedLS (μ : ι → V →ₗ[ℝ] ℝ) (S : Finset ι) (b : ι → ℝ) (i₀ : ι) (q : V) :
    Prop :=
  μ i₀ q = b i₀ ∧ ∀ q' : V, μ i₀ q' = b i₀ → lsObjective μ S b q ≤ lsObjective μ S b q'

/-- Definitional unfolding of `IsConstrainedLS`. -/
theorem isConstrainedLS_def (μ : ι → V →ₗ[ℝ] ℝ) (S : Finset ι) (b : ι → ℝ) (i₀ : ι)
    (q : V) :
    IsConstrainedLS μ S b i₀ q ↔
      μ i₀ q = b i₀ ∧ ∀ q' : V, μ i₀ q' = b i₀ → lsObjective μ S b q ≤ lsObjective μ S b q' := by
  rfl

/-- Simplification characterization of `IsConstrainedLS`. -/
@[grind =]
theorem isConstrainedLS_iff {μ : ι → V →ₗ[ℝ] ℝ} {S : Finset ι} {b : ι → ℝ} {i₀ : ι}
    {q : V} :
    IsConstrainedLS μ S b i₀ q ↔
      μ i₀ q = b i₀ ∧ ∀ q' : V, μ i₀ q' = b i₀ → lsObjective μ S b q ≤ lsObjective μ S b q' := by
  rfl

/-- **Normal-equation characterization**: `q` is a constrained least-squares minimizer for
`(μ, S, b, i₀)` if and only if `μ i₀ q = b i₀` and the residual `(μ j q - b j)_{j ∈ S}` is
orthogonal to `ker (μ i₀)`, i.e., `∑ j ∈ S, (μ j q - b j) * μ j w = 0` for all `w` with
`μ i₀ w = 0`. -/
theorem isConstrainedLS_iff_normal (μ : ι → V →ₗ[ℝ] ℝ) (S : Finset ι) (b : ι → ℝ) (i₀ : ι)
    (q : V) :
    IsConstrainedLS μ S b i₀ q ↔
      μ i₀ q = b i₀ ∧ ∀ w : V, μ i₀ w = 0 → ∑ j ∈ S, (μ j q - b j) * μ j w = 0 := by
  rw [isConstrainedLS_iff]
  refine ⟨fun ⟨hq₀, hmin⟩ ↦ ⟨hq₀, fun w hw ↦ ?_⟩, fun ⟨hq₀, hnorm⟩ ↦ ⟨hq₀, fun q' hq' ↦ ?_⟩⟩
  · set α : ℝ := ∑ j ∈ S, (μ j q - b j) * μ j w
    set β : ℝ := ∑ j ∈ S, (μ j w) ^ 2
    have hβ : 0 ≤ β := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    let t : ℝ := -α / (β + 1)
    have ht_feas : μ i₀ (q + t • w) = b i₀ := by
      rw [map_add, map_smul, smul_eq_mul, hq₀, hw, mul_zero, add_zero]
    have hle := hmin (q + t • w) ht_feas
    rw [lsObjective_add] at hle
    have hquad : 0 ≤ 2 * t * α + t ^ 2 * β := by
      have hsum_smul : ∑ j ∈ S, (μ j q - b j) * μ j (t • w) = t * α := by
        simp only [map_smul, smul_eq_mul, α, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hsq_smul : ∑ j ∈ S, (μ j (t • w)) ^ 2 = t ^ 2 * β := by
        simp only [map_smul, smul_eq_mul, β, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_smul, hsq_smul] at hle
      linarith
    have hden : 0 < β + 1 := by linarith
    have hval : 2 * t * α + t ^ 2 * β = -(α ^ 2 * (β + 2) / (β + 1) ^ 2) := by
      simp only [t]
      field_simp [hden.ne']
      ring
    rw [hval] at hquad
    have hnonneg : 0 ≤ α ^ 2 * (β + 2) / (β + 1) ^ 2 :=
      div_nonneg (mul_nonneg (sq_nonneg α) (by linarith)) (sq_nonneg (β + 1))
    have hnonpos : α ^ 2 * (β + 2) / (β + 1) ^ 2 ≤ 0 := by linarith
    have hzero : α ^ 2 * (β + 2) / (β + 1) ^ 2 = 0 := le_antisymm hnonpos hnonneg
    have hmul_zero : α ^ 2 * (β + 2) = 0 := (div_eq_zero_iff.mp hzero).resolve_right
      (sq_pos_of_pos hden).ne'
    have hαsq : α ^ 2 = 0 := (mul_eq_zero.mp hmul_zero).resolve_right (by linarith)
    exact sq_eq_zero_iff.mp hαsq
  · have hw : μ i₀ (q' - q) = 0 := by rw [map_sub, hq', hq₀, sub_self]
    have hq'_eq : q' = q + (q' - q) := (add_sub_cancel q q').symm
    rw [hq'_eq, lsObjective_add, hnorm (q' - q) hw, mul_zero, add_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Existence of constrained least-squares minimizers**: whenever the constraint
`μ i₀ q₀ = b i₀` is feasible, a minimizer `q : V` of `lsObjective μ S b` over the affine
feasible subspace `{q' : V | μ i₀ q' = b i₀}` exists (in particular whenever
`[FiniteDimensional ℝ V]`). -/
theorem exists_isConstrainedLS (μ : ι → V →ₗ[ℝ] ℝ) (S : Finset ι) (b : ι → ℝ) (i₀ : ι)
    (hfeas : ∃ q₀ : V, μ i₀ q₀ = b i₀) :
    ∃ q : V, IsConstrainedLS μ S b i₀ q := by
  classical
  obtain ⟨q₀, hq₀⟩ := hfeas
  let W : Submodule ℝ V := LinearMap.ker (μ i₀)
  let Φ : W →ₗ[ℝ] EuclideanSpace ℝ ↥S :=
    { toFun := fun w ↦ WithLp.toLp 2 fun j : ↥S ↦ μ j.1 w.1
      map_add' := fun u v ↦ by
        ext j
        simp only [Submodule.coe_add, map_add, PiLp.add_apply]
      map_smul' := fun r u ↦ by
        ext j
        simp only [SetLike.val_smul, map_smul, smul_eq_mul, RingHom.id_apply, PiLp.smul_apply] }
  let K : Submodule ℝ (EuclideanSpace ℝ ↥S) := LinearMap.range Φ
  have hK_complete : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  let y₀ : EuclideanSpace ℝ ↥S := WithLp.toLp 2 fun j : ↥S ↦ b j.1 - μ j.1 q₀
  let z : EuclideanSpace ℝ ↥S := K.starProjection y₀
  have hzK : z ∈ K := K.starProjection_apply_mem y₀
  obtain ⟨w, hw⟩ := hzK
  refine ⟨q₀ + w.1, ?_, ?_⟩
  · have hw0 : μ i₀ w.1 = 0 := w.2
    rw [map_add, hq₀, hw0, add_zero]
  · intro q' hq'
    let w' : W := ⟨q' - q₀, by rw [LinearMap.mem_ker, map_sub, hq', hq₀, sub_self]⟩
    have hobj : ∀ u : W, lsObjective μ S b (q₀ + u.1) = ‖y₀ - Φ u‖ ^ 2 := by
      intro u
      rw [lsObjective_def, EuclideanSpace.norm_sq_eq]
      have hsum : ∑ j ∈ S, (μ j (q₀ + u.1) - b j) ^ 2 =
          ∑ j : ↥S, (μ j.1 (q₀ + u.1) - b j.1) ^ 2 :=
        (Finset.sum_attach S fun j ↦ (μ j (q₀ + u.1) - b j) ^ 2).symm
      rw [hsum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      simp only [Φ, y₀, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, map_add]
      ring
    have hq'_eq : q' = q₀ + w'.1 := (add_sub_cancel q₀ q').symm
    rw [hobj w, hq'_eq, hobj w']
    have hmem : Φ w' - z ∈ K := K.sub_mem ⟨w', rfl⟩ (K.starProjection_apply_mem y₀)
    have horth : ⟪y₀ - z, Φ w' - z⟫_ℝ = 0 := K.starProjection_inner_eq_zero y₀ _ hmem
    have hsplit : y₀ - Φ w' = (y₀ - z) - (Φ w' - z) := by abel
    rw [hw]
    conv_rhs => rw [hsplit, norm_sub_sq_real, horth, mul_zero, sub_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- For any nonzero linear functional `ℓ : V →ₗ[ℝ] ℝ` and scalar `c : ℝ`, the equation
`ℓ q₀ = c` is feasible. -/
theorem exists_apply_eq_of_ne_zero {ℓ : V →ₗ[ℝ] ℝ} (hℓ : ℓ ≠ 0) (c : ℝ) :
    ∃ q₀ : V, ℓ q₀ = c := by
  have hex : ∃ v : V, ℓ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hℓ (LinearMap.ext h)
  obtain ⟨v, hv⟩ := hex
  refine ⟨(c / ℓ v) • v, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]

/-- Whenever the constraint functional `μ i₀` is nonzero, a constrained least-squares
minimizer exists for every right-hand side `b : ι → ℝ`. -/
theorem exists_isConstrainedLS_of_ne_zero (μ : ι → V →ₗ[ℝ] ℝ) (S : Finset ι) (b : ι → ℝ)
    {i₀ : ι} (hμ : μ i₀ ≠ 0) :
    ∃ q : V, IsConstrainedLS μ S b i₀ q :=
  exists_isConstrainedLS μ S b i₀ (exists_apply_eq_of_ne_zero hμ (b i₀))

/-- **Uniqueness under kernel injectivity**: if `w = 0` is the only vector in `ker (μ i₀)` on
which all stencil functionals `μ j` (`j ∈ S`) vanish, then `IsConstrainedLS μ S b i₀` has at
most one solution. -/
theorem unique_isConstrainedLS_of_injOn_ker {μ : ι → V →ₗ[ℝ] ℝ} {S : Finset ι} {b : ι → ℝ}
    {i₀ : ι} (hinj : ∀ w : V, μ i₀ w = 0 → (∀ j ∈ S, μ j w = 0) → w = 0)
    {q₁ q₂ : V} (hq₁ : IsConstrainedLS μ S b i₀ q₁) (hq₂ : IsConstrainedLS μ S b i₀ q₂) :
    q₁ = q₂ := by
  rw [isConstrainedLS_iff_normal] at hq₁ hq₂
  have hw₀ : μ i₀ (q₁ - q₂) = 0 := by rw [map_sub, hq₁.1, hq₂.1, sub_self]
  have h1 := hq₁.2 (q₁ - q₂) hw₀
  have h2 := hq₂.2 (q₁ - q₂) hw₀
  have hsq : ∑ j ∈ S, (μ j (q₁ - q₂)) ^ 2 = 0 := by
    calc ∑ j ∈ S, (μ j (q₁ - q₂)) ^ 2
        = ∑ j ∈ S, ((μ j q₁ - b j) - (μ j q₂ - b j)) * μ j (q₁ - q₂) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_sub]
          ring
      _ = ∑ j ∈ S, ((μ j q₁ - b j) * μ j (q₁ - q₂) - (μ j q₂ - b j) * μ j (q₁ - q₂)) := by
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j ∈ S, (μ j q₁ - b j) * μ j (q₁ - q₂)) -
            ∑ j ∈ S, (μ j q₂ - b j) * μ j (q₁ - q₂) := by rw [Finset.sum_sub_distrib]
      _ = 0 := by rw [h1, h2, sub_self]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsq
  have hwS : ∀ j ∈ S, μ j (q₁ - q₂) = 0 := fun j hj ↦ sq_eq_zero_iff.mp (hsq j hj)
  exact sub_eq_zero.mp (hinj (q₁ - q₂) hw₀ hwS)

/-- **Existence and uniqueness** of the constrained least-squares minimizer under
feasibility and kernel injectivity on `ker (μ i₀)`. -/
theorem existsUnique_isConstrainedLS (μ : ι → V →ₗ[ℝ] ℝ) (S : Finset ι) (b : ι → ℝ)
    (i₀ : ι) (hfeas : ∃ q₀ : V, μ i₀ q₀ = b i₀)
    (hinj : ∀ w : V, μ i₀ w = 0 → (∀ j ∈ S, μ j w = 0) → w = 0) :
    ∃! q : V, IsConstrainedLS μ S b i₀ q := by
  obtain ⟨q, hq⟩ := exists_isConstrainedLS μ S b i₀ hfeas
  exact ⟨q, hq, fun q' hq' ↦ unique_isConstrainedLS_of_injOn_ker hinj hq' hq⟩

/-- Uniqueness corollary when the restricted stencil evaluation map
`q ↦ (fun j : S ↦ μ j q)` is injective on `V`. -/
theorem unique_isConstrainedLS_of_injective {μ : ι → V →ₗ[ℝ] ℝ} {S : Finset ι} {b : ι → ℝ}
    {i₀ : ι} (hinj : Function.Injective fun q : V ↦ fun j : ↥S ↦ μ j.1 q)
    {q₁ q₂ : V} (hq₁ : IsConstrainedLS μ S b i₀ q₁) (hq₂ : IsConstrainedLS μ S b i₀ q₂) :
    q₁ = q₂ := by
  refine unique_isConstrainedLS_of_injOn_ker (fun w _ hwS ↦ ?_) hq₁ hq₂
  apply hinj
  ext j
  dsimp only
  rw [map_zero]
  exact hwS j.1 j.2

/-- Existence-and-uniqueness corollary when the constraint is feasible and the restricted
stencil evaluation map `q ↦ (fun j : S ↦ μ j q)` is injective on `V`. -/
theorem existsUnique_isConstrainedLS_of_injective (μ : ι → V →ₗ[ℝ] ℝ) (S : Finset ι)
    (b : ι → ℝ) (i₀ : ι) (hfeas : ∃ q₀ : V, μ i₀ q₀ = b i₀)
    (hinj : Function.Injective fun q : V ↦ fun j : ↥S ↦ μ j.1 q) :
    ∃! q : V, IsConstrainedLS μ S b i₀ q := by
  obtain ⟨q, hq⟩ := exists_isConstrainedLS μ S b i₀ hfeas
  exact ⟨q, hq, fun q' hq' ↦ unique_isConstrainedLS_of_injective hinj hq' hq⟩

/-- **Exact reproduction**: if `f : V` satisfies `μ i₀ f = b i₀` and `μ j f = b j` for all
`j ∈ S`, then `f` is a constrained least-squares minimizer (achieving objective `0`). -/
theorem isConstrainedLS_exact (μ : ι → V →ₗ[ℝ] ℝ) (S : Finset ι) (b : ι → ℝ) (i₀ : ι)
    (f : V) (hb₀ : μ i₀ f = b i₀) (hbS : ∀ j ∈ S, μ j f = b j) :
    IsConstrainedLS μ S b i₀ f := by
  refine ⟨hb₀, fun q' _ ↦ ?_⟩
  rw [(lsObjective_eq_zero_iff μ S b f).mpr hbS]
  exact lsObjective_nonneg μ S b q'

/-- Under kernel injectivity, any constrained least-squares minimizer for data generated by
`f : V` (`μ i₀ f = b i₀` and `∀ j ∈ S, μ j f = b j`) recovers `f` identically. -/
theorem eq_of_isConstrainedLS_exact {μ : ι → V →ₗ[ℝ] ℝ} {S : Finset ι} {b : ι → ℝ}
    {i₀ : ι} {f q : V} (hb₀ : μ i₀ f = b i₀) (hbS : ∀ j ∈ S, μ j f = b j)
    (hinj : ∀ w : V, μ i₀ w = 0 → (∀ j ∈ S, μ j w = 0) → w = 0)
    (hq : IsConstrainedLS μ S b i₀ q) :
    q = f :=
  unique_isConstrainedLS_of_injOn_ker hinj hq (isConstrainedLS_exact μ S b i₀ f hb₀ hbS)

/-- **Affine blending conservation**: if `∑ l ∈ L, ω l = 1` and each stencil candidate
`p l : V` satisfies the linear constraint `ℓ (p l) = c`, then the blended combination
`∑ l ∈ L, ω l • p l` also satisfies `ℓ (∑ l ∈ L, ω l • p l) = c`. -/
theorem apply_sum_smul_eq {κ : Type*} (L : Finset κ) (ω : κ → ℝ) (p : κ → V)
    (ℓ : V →ₗ[ℝ] ℝ) (c : ℝ) (hω : ∑ l ∈ L, ω l = 1) (hp : ∀ l ∈ L, ℓ (p l) = c) :
    ℓ (∑ l ∈ L, ω l • p l) = c := by
  rw [map_sum]
  calc ∑ l ∈ L, ℓ (ω l • p l)
      = ∑ l ∈ L, ω l * c := Finset.sum_congr rfl fun l hl ↦ by
        rw [map_smul, smul_eq_mul, hp l hl]
    _ = (∑ l ∈ L, ω l) * c := (Finset.sum_mul L ω c).symm
    _ = c := by rw [hω, one_mul]

end ConstrainedLS

/-! ### 2. Cell-Integral Functionals on Planar Polynomials -/

section CellAverage

/-- Every constant polynomial `MvPolynomial.C c` belongs to
`MvPolynomial.restrictTotalDegree (Fin 2) ℝ k` for every `k : ℕ`. -/
theorem mem_restrictTotalDegree_C (k : ℕ) (c : ℝ) :
    MvPolynomial.C c ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ k :=
  (MvPolynomial.mem_restrictTotalDegree (Fin 2) k (MvPolynomial.C c)).mpr <| by
    rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le k

/-- Constant polynomial `c` regarded as an element of
`MvPolynomial.restrictTotalDegree (Fin 2) ℝ k`. -/
noncomputable def constRestrictTotalDegree (k : ℕ) (c : ℝ) :
    MvPolynomial.restrictTotalDegree (Fin 2) ℝ k :=
  ⟨MvPolynomial.C c, mem_restrictTotalDegree_C k c⟩

/-- Definitional formula for `constRestrictTotalDegree`. -/
theorem constRestrictTotalDegree_def (k : ℕ) (c : ℝ) :
    constRestrictTotalDegree k c = ⟨MvPolynomial.C c, mem_restrictTotalDegree_C k c⟩ := by rfl

@[simp, grind =]
theorem coe_constRestrictTotalDegree (k : ℕ) (c : ℝ) :
    (constRestrictTotalDegree k c : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C c := by rfl

/-- Every bivariate polynomial `p : MvPolynomial (Fin 2) ℝ` is Lebesgue integrable on any
bounded planar set `K : Set (Fin 2 → ℝ)`. -/
theorem integrableOn_mvPolynomial_of_isBounded {K : Set (Fin 2 → ℝ)}
    (hK : Bornology.IsBounded K) (p : MvPolynomial (Fin 2) ℝ) :
    IntegrableOn (fun x : Fin 2 → ℝ ↦ MvPolynomial.eval x p) K volume := by
  obtain ⟨r, hr⟩ := hK.subset_closedBall (0 : Fin 2 → ℝ)
  have hint_ball : IntegrableOn (fun x : Fin 2 → ℝ ↦ MvPolynomial.eval x p)
      (Metric.closedBall (0 : Fin 2 → ℝ) r) volume :=
    (MvPolynomial.continuous_eval p).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)
  exact hint_ball.mono_set hr

/-- Cell-integral linear functional `q ↦ ∫ x in K, MvPolynomial.eval x q` on the planar
degree-`k` polynomial space `MvPolynomial.restrictTotalDegree (Fin 2) ℝ k` for a bounded
planar cell `K : Set (Fin 2 → ℝ)`. -/
noncomputable def cellIntegralLM (k : ℕ) (K : Set (Fin 2 → ℝ))
    (hK : Bornology.IsBounded K) :
    MvPolynomial.restrictTotalDegree (Fin 2) ℝ k →ₗ[ℝ] ℝ where
  toFun q := ∫ x in K, MvPolynomial.eval x (q : MvPolynomial (Fin 2) ℝ)
  map_add' p q := by
    have heval : (fun x : Fin 2 → ℝ ↦ MvPolynomial.eval x ((p + q : _) : MvPolynomial (Fin 2) ℝ)) =
        fun x ↦ MvPolynomial.eval x (p : MvPolynomial (Fin 2) ℝ) +
          MvPolynomial.eval x (q : MvPolynomial (Fin 2) ℝ) := by
      ext x
      simp only [Submodule.coe_add, map_add]
    rw [heval]
    exact integral_add (integrableOn_mvPolynomial_of_isBounded hK p.1)
      (integrableOn_mvPolynomial_of_isBounded hK q.1)
  map_smul' r p := by
    have heval : (fun x : Fin 2 → ℝ ↦ MvPolynomial.eval x ((r • p : _) : MvPolynomial (Fin 2) ℝ)) =
        fun x ↦ r • MvPolynomial.eval x (p : MvPolynomial (Fin 2) ℝ) := by
      ext x
      simp only [SetLike.val_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
        smul_eq_mul]
    rw [heval, integral_smul, RingHom.id_apply]

/-- Definitional expansion of `cellIntegralLM`. -/
theorem cellIntegralLM_def (k : ℕ) (K : Set (Fin 2 → ℝ)) (hK : Bornology.IsBounded K)
    (q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ k) :
    cellIntegralLM k K hK q = ∫ x in K, MvPolynomial.eval x (q : MvPolynomial (Fin 2) ℝ) := by
  rfl

/-- Application formula for `cellIntegralLM`. -/
theorem cellIntegralLM_apply (k : ℕ) (K : Set (Fin 2 → ℝ)) (hK : Bornology.IsBounded K)
    (q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ k) :
    cellIntegralLM k K hK q = ∫ x in K, MvPolynomial.eval x (q : MvPolynomial (Fin 2) ℝ) := by
  rfl

/-- Evaluating `cellIntegralLM` on any constant polynomial `MvPolynomial.C c` equals
`c * volume.real K`. -/
@[simp, grind =]
theorem cellIntegralLM_C (k : ℕ) (K : Set (Fin 2 → ℝ)) (hK : Bornology.IsBounded K) (c : ℝ)
    (hc : MvPolynomial.C c ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ k) :
    cellIntegralLM k K hK ⟨MvPolynomial.C c, hc⟩ = c * volume.real K := by
  rw [cellIntegralLM_apply]
  simp only [MvPolynomial.eval_C, setIntegral_const, smul_eq_mul, mul_comm]

/-- Evaluating `cellIntegralLM` on `constRestrictTotalDegree k c` equals
`c * volume.real K`. -/
@[simp, grind =]
theorem cellIntegralLM_const (k : ℕ) (K : Set (Fin 2 → ℝ)) (hK : Bornology.IsBounded K)
    (c : ℝ) :
    cellIntegralLM k K hK (constRestrictTotalDegree k c) = c * volume.real K :=
  cellIntegralLM_C k K hK c (mem_restrictTotalDegree_C k c)

/-- **Existence of constrained cell-average polynomial reconstruction**: given bounded planar
cells `cell : ι → Set (Fin 2 → ℝ)` such that `0 < volume.real (cell i₀)` (which automatically
forces `volume (cell i₀) ≠ ⊤` and `volume (cell i₀) ≠ 0`), any constrained least-squares
cell-integral problem on `MvPolynomial.restrictTotalDegree (Fin 2) ℝ k` admits a minimizer
matching `b i₀` on `cell i₀`. -/
theorem exists_isConstrainedLS_cellAvg {ι : Type*} (k : ℕ)
    (cell : ι → Set (Fin 2 → ℝ)) (hcell : ∀ i, Bornology.IsBounded (cell i))
    (S : Finset ι) (b : ι → ℝ) (i₀ : ι) (hvol : 0 < volume.real (cell i₀)) :
    ∃ q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ k,
      IsConstrainedLS (fun j ↦ cellIntegralLM k (cell j) (hcell j)) S b i₀ q := by
  refine exists_isConstrainedLS _ S b i₀ ⟨constRestrictTotalDegree k (b i₀ / volume.real (cell i₀)),
    ?_⟩
  rw [cellIntegralLM_const, div_mul_cancel₀ _ hvol.ne']

/-- Variant of `exists_isConstrainedLS_cellAvg` phrased directly in terms of
`volume (cell i₀) ≠ 0` and `volume (cell i₀) ≠ ⊤`. -/
theorem exists_isConstrainedLS_cellAvg_of_measure {ι : Type*} (k : ℕ)
    (cell : ι → Set (Fin 2 → ℝ)) (hcell : ∀ i, Bornology.IsBounded (cell i))
    (S : Finset ι) (b : ι → ℝ) (i₀ : ι)
    (hvol_ne_zero : volume (cell i₀) ≠ 0) (hvol_ne_top : volume (cell i₀) ≠ ⊤) :
    ∃ q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ k,
      IsConstrainedLS (fun j ↦ cellIntegralLM k (cell j) (hcell j)) S b i₀ q :=
  exists_isConstrainedLS_cellAvg k cell hcell S b i₀
    (ENNReal.toReal_pos hvol_ne_zero hvol_ne_top)

/-- **Existence and uniqueness of constrained cell-average polynomial reconstruction** under
`0 < volume.real (cell i₀)` and trivial joint kernel on `ker (cellIntegralLM k (cell i₀))`. -/
theorem existsUnique_isConstrainedLS_cellAvg {ι : Type*} (k : ℕ)
    (cell : ι → Set (Fin 2 → ℝ)) (hcell : ∀ i, Bornology.IsBounded (cell i))
    (S : Finset ι) (b : ι → ℝ) (i₀ : ι) (hvol : 0 < volume.real (cell i₀))
    (hinj : ∀ w : MvPolynomial.restrictTotalDegree (Fin 2) ℝ k,
      cellIntegralLM k (cell i₀) (hcell i₀) w = 0 →
      (∀ j ∈ S, cellIntegralLM k (cell j) (hcell j) w = 0) → w = 0) :
    ∃! q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ k,
      IsConstrainedLS (fun j ↦ cellIntegralLM k (cell j) (hcell j)) S b i₀ q := by
  obtain ⟨q, hq⟩ := exists_isConstrainedLS_cellAvg k cell hcell S b i₀ hvol
  exact ⟨q, hq, fun q' hq' ↦ unique_isConstrainedLS_of_injOn_ker hinj hq' hq⟩

/-- **Exact polynomial reproduction**: if the target cell integrals `b` arise from a
degree-`k` polynomial `f`, then `f` solves the constrained least-squares problem. -/
theorem isConstrainedLS_cellAvg_exact {ι : Type*} (k : ℕ)
    (cell : ι → Set (Fin 2 → ℝ)) (hcell : ∀ i, Bornology.IsBounded (cell i))
    (S : Finset ι) (b : ι → ℝ) (i₀ : ι)
    (f : MvPolynomial.restrictTotalDegree (Fin 2) ℝ k)
    (hb₀ : cellIntegralLM k (cell i₀) (hcell i₀) f = b i₀)
    (hbS : ∀ j ∈ S, cellIntegralLM k (cell j) (hcell j) f = b j) :
    IsConstrainedLS (fun j ↦ cellIntegralLM k (cell j) (hcell j)) S b i₀ f :=
  isConstrainedLS_exact _ S b i₀ f hb₀ hbS

/-- Under kernel injectivity, any constrained least-squares minimizer for cell integrals
generated by a degree-`k` polynomial `f` equals `f`. -/
theorem eq_of_isConstrainedLS_cellAvg_exact {ι : Type*} (k : ℕ)
    (cell : ι → Set (Fin 2 → ℝ)) (hcell : ∀ i, Bornology.IsBounded (cell i))
    (S : Finset ι) (b : ι → ℝ) (i₀ : ι)
    {f q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ k}
    (hb₀ : cellIntegralLM k (cell i₀) (hcell i₀) f = b i₀)
    (hbS : ∀ j ∈ S, cellIntegralLM k (cell j) (hcell j) f = b j)
    (hinj : ∀ w : MvPolynomial.restrictTotalDegree (Fin 2) ℝ k,
      cellIntegralLM k (cell i₀) (hcell i₀) w = 0 →
      (∀ j ∈ S, cellIntegralLM k (cell j) (hcell j) w = 0) → w = 0)
    (hq : IsConstrainedLS (fun j ↦ cellIntegralLM k (cell j) (hcell j)) S b i₀ q) :
    q = f :=
  eq_of_isConstrainedLS_exact hb₀ hbS hinj hq

/-- **Constant-state preservation**: for constant cell average `c : ℝ` (target cell integrals
`j ↦ c * volume.real (cell j)`), the constant polynomial `constRestrictTotalDegree k c` is a
constrained least-squares minimizer. -/
theorem isConstrainedLS_cellAvg_const {ι : Type*} (k : ℕ)
    (cell : ι → Set (Fin 2 → ℝ)) (hcell : ∀ i, Bornology.IsBounded (cell i))
    (S : Finset ι) (i₀ : ι) (c : ℝ) :
    IsConstrainedLS (fun j ↦ cellIntegralLM k (cell j) (hcell j)) S
      (fun j ↦ c * volume.real (cell j)) i₀ (constRestrictTotalDegree k c) :=
  isConstrainedLS_cellAvg_exact k cell hcell S (fun j ↦ c * volume.real (cell j)) i₀
    (constRestrictTotalDegree k c) (cellIntegralLM_const k (cell i₀) (hcell i₀) c)
    (fun j _ ↦ cellIntegralLM_const k (cell j) (hcell j) c)

/-- Under kernel injectivity, any constrained least-squares minimizer for constant cell average
`c` recovers `constRestrictTotalDegree k c` identically. -/
theorem eq_const_of_isConstrainedLS_cellAvg {ι : Type*} (k : ℕ)
    (cell : ι → Set (Fin 2 → ℝ)) (hcell : ∀ i, Bornology.IsBounded (cell i))
    (S : Finset ι) (i₀ : ι) (c : ℝ)
    {q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ k}
    (hinj : ∀ w : MvPolynomial.restrictTotalDegree (Fin 2) ℝ k,
      cellIntegralLM k (cell i₀) (hcell i₀) w = 0 →
      (∀ j ∈ S, cellIntegralLM k (cell j) (hcell j) w = 0) → w = 0)
    (hq : IsConstrainedLS (fun j ↦ cellIntegralLM k (cell j) (hcell j)) S
      (fun j ↦ c * volume.real (cell j)) i₀ q) :
    q = constRestrictTotalDegree k c :=
  unique_isConstrainedLS_of_injOn_ker hinj hq
    (isConstrainedLS_cellAvg_const k cell hcell S i₀ c)

end CellAverage

/-! ### 3. Planar `P_1` Cell Geometry and Sharpness Witnesses -/

section PlanarP1Witnesses

/-- Axis-aligned closed planar rectangle `[u₀, u₁] × [v₀, v₁]` in `Fin 2 → ℝ`. -/
def rectCell (u₀ u₁ v₀ v₁ : ℝ) : Set (Fin 2 → ℝ) :=
  Set.Icc ![u₀, v₀] ![u₁, v₁]

/-- Definitional formula for `rectCell`. -/
theorem rectCell_def (u₀ u₁ v₀ v₁ : ℝ) :
    rectCell u₀ u₁ v₀ v₁ = Set.Icc ![u₀, v₀] ![u₁, v₁] := by rfl

/-- Every axis-aligned rectangle `rectCell u₀ u₁ v₀ v₁` is bounded. -/
theorem isBounded_rectCell (u₀ u₁ v₀ v₁ : ℝ) :
    Bornology.IsBounded (rectCell u₀ u₁ v₀ v₁) :=
  isCompact_Icc.isBounded

/-- Real Lebesgue area of `rectCell u₀ u₁ v₀ v₁` when `u₀ ≤ u₁` and `v₀ ≤ v₁`. -/
theorem volume_real_rectCell {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ ≤ u₁) (hv : v₀ ≤ v₁) :
    volume.real (rectCell u₀ u₁ v₀ v₁) = (u₁ - u₀) * (v₁ - v₀) := by
  have hle : ![u₀, v₀] ≤ ![u₁, v₁] := Fin.forall_fin_two.mpr ⟨hu, hv⟩
  rw [rectCell_def, Measure.real, Real.volume_Icc_pi_toReal hle, Fin.prod_univ_two]
  rfl

/-- Bivariate affine polynomial `a₀ + a₁ * X 0 + a₂ * X 1` in
`MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1`. -/
noncomputable def affinePoly (a₀ a₁ a₂ : ℝ) :
    MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 :=
  ⟨MvPolynomial.C a₀ + MvPolynomial.C a₁ * MvPolynomial.X 0 +
      MvPolynomial.C a₂ * MvPolynomial.X 1, by
    rw [MvPolynomial.mem_restrictTotalDegree]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · simp
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        simp [MvPolynomial.totalDegree_X]
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp [MvPolynomial.totalDegree_X]⟩

/-- Definitional coercion of `affinePoly a₀ a₁ a₂` to `MvPolynomial (Fin 2) ℝ`. -/
@[simp, grind =]
theorem coe_affinePoly (a₀ a₁ a₂ : ℝ) :
    (affinePoly a₀ a₁ a₂ : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.C a₀ + MvPolynomial.C a₁ * MvPolynomial.X 0 +
        MvPolynomial.C a₂ * MvPolynomial.X 1 := by rfl

private lemma coeff_affinePoly_zero (a₀ a₁ a₂ : ℝ) :
    (affinePoly a₀ a₁ a₂ : MvPolynomial (Fin 2) ℝ).coeff 0 = a₀ := by
  simp [coe_affinePoly, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]

private lemma coeff_affinePoly_single_zero (a₀ a₁ a₂ : ℝ) :
    (affinePoly a₀ a₁ a₂ : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 0 1) = a₁ := by
  have h0z : Finsupp.single (0 : Fin 2) 1 ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have h10 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
    intro h
    have heq := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    simp at heq
  simp [coe_affinePoly, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_C,
    h0z.symm, h10]

private lemma coeff_affinePoly_single_one (a₀ a₁ a₂ : ℝ) :
    (affinePoly a₀ a₁ a₂ : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 1 1) = a₂ := by
  have h1z : Finsupp.single (1 : Fin 2) 1 ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have h01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
    intro h
    have heq := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
    simp at heq
  simp [coe_affinePoly, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_C,
    h1z.symm, h01]

/-- Every element of `MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1` has a unique affine
representation `affinePoly a₀ a₁ a₂`. -/
theorem exists_eq_affinePoly (p : MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1) :
    ∃ a₀ a₁ a₂ : ℝ, p = affinePoly a₀ a₁ a₂ := by
  refine ⟨(p : MvPolynomial (Fin 2) ℝ).coeff 0,
    (p : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 0 1),
    (p : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 1 1), ?_⟩
  ext m
  have hp_deg : (p : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 p.1).mp p.2
  have hq_deg : (affinePoly ((p : MvPolynomial (Fin 2) ℝ).coeff 0)
      ((p : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 0 1))
      ((p : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 1 1)) :
      MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 _).mp (affinePoly _ _ _).2
  have hm_sum : m.sum (fun _ e ↦ e) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  by_cases hdeg : m.sum (fun _ e ↦ e) ≤ 1
  · have hcases : m = 0 ∨ m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 := by
      rw [hm_sum] at hdeg
      by_cases hm0 : m 0 = 0
      · by_cases hm1 : m 1 = 0
        · left
          exact Finsupp.ext (Fin.forall_fin_two.mpr ⟨hm0, hm1⟩)
        · right; right
          have hm1_eq : m 1 = 1 := by omega
          exact Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp [hm0], by simp [hm1_eq]⟩)
      · right; left
        have hm0_eq : m 0 = 1 := by omega
        have hm1_eq : m 1 = 0 := by omega
        exact Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp [hm0_eq], by simp [hm1_eq]⟩)
    rcases hcases with rfl | rfl | rfl
    · rw [coeff_affinePoly_zero]
    · rw [coeff_affinePoly_single_zero]
    · rw [coeff_affinePoly_single_one]
  · have hlt : 1 < m.sum (fun _ e ↦ e) := Nat.lt_of_not_le hdeg
    rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hp_deg hlt),
      MvPolynomial.coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hq_deg hlt)]

private lemma preimage_piFinTwo_Icc (u₀ u₁ v₀ v₁ : ℝ) :
    MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ) ⁻¹' (Set.Icc u₀ u₁ ×ˢ Set.Icc v₀ v₁) =
      rectCell u₀ u₁ v₀ v₁ := by
  ext x
  simp only [Set.mem_preimage, MeasurableEquiv.piFinTwo_apply, Set.mem_prod, Set.mem_Icc,
    rectCell_def, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  tauto

private lemma rectCell_integral_mul (u₀ u₁ v₀ v₁ : ℝ) (f g : ℝ → ℝ) :
    ∫ x in rectCell u₀ u₁ v₀ v₁, f (x 0) * g (x 1) =
      (∫ s in Set.Icc u₀ u₁, f s) * (∫ t in Set.Icc v₀ v₁, g t) := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hmp := volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hpre := hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun z : ℝ × ℝ ↦ f z.1 * g z.2) (Set.Icc u₀ u₁ ×ˢ Set.Icc v₀ v₁)
  rw [preimage_piFinTwo_Icc] at hpre
  change ∫ x in rectCell u₀ u₁ v₀ v₁, f (x 0) * g (x 1) =
    ∫ z in Set.Icc u₀ u₁ ×ˢ Set.Icc v₀ v₁, f z.1 * g z.2 at hpre
  rw [hpre, Measure.volume_eq_prod, setIntegral_prod_mul]

private lemma integral_Icc_id_eq {a b : ℝ} (hab : a ≤ b) :
    ∫ s in Set.Icc a b, s = (b ^ 2 - a ^ 2) / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, integral_id]

private lemma integral_Icc_one_eq {a b : ℝ} (hab : a ≤ b) :
    ∫ _ in Set.Icc a b, (1 : ℝ) = b - a := by
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Exact closed-form evaluation of `cellIntegralLM` for an affine polynomial
`affinePoly a₀ a₁ a₂` over an axis-aligned rectangle `rectCell u₀ u₁ v₀ v₁` (`u₀ ≤ u₁`,
`v₀ ≤ v₁`): `area * p(centroid)`. -/
theorem cellIntegralLM_rectCell_affinePoly {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ ≤ u₁) (hv : v₀ ≤ v₁)
    (a₀ a₁ a₂ : ℝ) :
    cellIntegralLM 1 (rectCell u₀ u₁ v₀ v₁) (isBounded_rectCell u₀ u₁ v₀ v₁)
        (affinePoly a₀ a₁ a₂) =
      (u₁ - u₀) * (v₁ - v₀) * (a₀ + a₁ * ((u₀ + u₁) / 2) + a₂ * ((v₀ + v₁) / 2)) := by
  rw [cellIntegralLM_apply]
  have heval : (fun x : Fin 2 → ℝ ↦
      MvPolynomial.eval x (affinePoly a₀ a₁ a₂ : MvPolynomial (Fin 2) ℝ)) =
      fun x ↦ a₀ * 1 + a₁ * (x 0 * 1) + a₂ * (1 * x 1) := by
    ext x
    simp only [coe_affinePoly, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    ring
  have hK := isBounded_rectCell u₀ u₁ v₀ v₁
  have hint0 : IntegrableOn (fun x : Fin 2 → ℝ ↦ MvPolynomial.eval x (MvPolynomial.C a₀))
      (rectCell u₀ u₁ v₀ v₁) volume :=
    integrableOn_mvPolynomial_of_isBounded hK _
  have hint1 : IntegrableOn
      (fun x : Fin 2 → ℝ ↦ MvPolynomial.eval x (MvPolynomial.C a₁ * MvPolynomial.X 0))
      (rectCell u₀ u₁ v₀ v₁) volume :=
    integrableOn_mvPolynomial_of_isBounded hK _
  have hint2 : IntegrableOn
      (fun x : Fin 2 → ℝ ↦ MvPolynomial.eval x (MvPolynomial.C a₂ * MvPolynomial.X 1))
      (rectCell u₀ u₁ v₀ v₁) volume :=
    integrableOn_mvPolynomial_of_isBounded hK _
  have h0' : IntegrableOn (fun _ : Fin 2 → ℝ ↦ a₀ * 1) (rectCell u₀ u₁ v₀ v₁) volume := by
    simpa using hint0
  have h1' : IntegrableOn (fun x : Fin 2 → ℝ ↦ a₁ * (x 0 * 1)) (rectCell u₀ u₁ v₀ v₁) volume := by
    simpa using hint1
  have h12 : IntegrableOn (fun x : Fin 2 → ℝ ↦ a₀ * 1 + a₁ * (x 0 * 1))
      (rectCell u₀ u₁ v₀ v₁) volume :=
    h0'.add h1'
  have h2' : IntegrableOn (fun x : Fin 2 → ℝ ↦ a₂ * (1 * x 1)) (rectCell u₀ u₁ v₀ v₁) volume := by
    simpa [one_mul] using hint2
  have hone : ∫ _ in rectCell u₀ u₁ v₀ v₁, (1 : ℝ) = (u₁ - u₀) * (v₁ - v₀) := by
    rw [setIntegral_const, smul_eq_mul, mul_one, volume_real_rectCell hu hv]
  rw [heval, integral_add h12 h2', integral_add h0' h1',
    integral_const_mul, integral_const_mul, integral_const_mul,
    hone,
    rectCell_integral_mul u₀ u₁ v₀ v₁ (fun s ↦ s) (fun _ ↦ (1 : ℝ)),
    rectCell_integral_mul u₀ u₁ v₀ v₁ (fun _ ↦ (1 : ℝ)) (fun t ↦ t),
    integral_Icc_one_eq hu, integral_Icc_one_eq hv,
    integral_Icc_id_eq hu, integral_Icc_id_eq hv]
  ring

/-- Four unit squares forming a `2 × 2` planar stencil on `[0, 2] × [0, 2]`:
`[0, 1]^2`, `[1, 2] × [0, 1]`, `[0, 1] × [1, 2]`, and `[1, 2]^2`. -/
def fourSquareCell : Fin 4 → Set (Fin 2 → ℝ)
  | 0 => rectCell 0 1 0 1
  | 1 => rectCell 1 2 0 1
  | 2 => rectCell 0 1 1 2
  | 3 => rectCell 1 2 1 2

/-- Definitional characterization of `fourSquareCell`. -/
theorem fourSquareCell_def (i : Fin 4) :
    fourSquareCell i =
      match i with
      | 0 => rectCell 0 1 0 1
      | 1 => rectCell 1 2 0 1
      | 2 => rectCell 0 1 1 2
      | 3 => rectCell 1 2 1 2 := by
  fin_cases i <;> rfl

/-- Every cell in `fourSquareCell` is bounded. -/
theorem isBounded_fourSquareCell (i : Fin 4) : Bornology.IsBounded (fourSquareCell i) := by
  fin_cases i <;> exact isBounded_rectCell _ _ _ _

private lemma cellIntegralLM_fourSquareCell (i : Fin 4) (a₀ a₁ a₂ : ℝ) :
    cellIntegralLM 1 (fourSquareCell i) (isBounded_fourSquareCell i) (affinePoly a₀ a₁ a₂) =
      match i with
      | 0 => a₀ + a₁ * (1 / 2) + a₂ * (1 / 2)
      | 1 => a₀ + a₁ * (3 / 2) + a₂ * (1 / 2)
      | 2 => a₀ + a₁ * (1 / 2) + a₂ * (3 / 2)
      | 3 => a₀ + a₁ * (3 / 2) + a₂ * (3 / 2) := by
  fin_cases i <;>
    · dsimp only [fourSquareCell]
      rw [cellIntegralLM_rectCell_affinePoly (by norm_num) (by norm_num)]
      ring

/-- **Planar `P_1` overdetermined uniqueness witness**: on the `2 × 2` unit-square stencil
`fourSquareCell` with inconsistent cell-integral target `(0, 0, 0, 1)` and constraint cell
`0`, there exists a unique constrained least-squares `P_1` minimizer
`q = affinePoly (-1 / 3) (1 / 3) (1 / 3)`, achieving strictly positive optimal objective
`1 / 3`. -/
theorem existsUnique_isConstrainedLS_planarP1_fourSquare :
    let μ : Fin 4 → MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 →ₗ[ℝ] ℝ :=
      fun j ↦ cellIntegralLM 1 (fourSquareCell j) (isBounded_fourSquareCell j)
    let b : Fin 4 → ℝ := fun j ↦ if j = 3 then 1 else 0
    (∃! q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1,
        IsConstrainedLS μ Finset.univ b 0 q) ∧
      IsConstrainedLS μ Finset.univ b 0 (affinePoly (-1 / 3) (1 / 3) (1 / 3)) ∧
      0 < lsObjective μ Finset.univ b (affinePoly (-1 / 3) (1 / 3) (1 / 3)) := by
  intro μ b
  let qStar : MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 := affinePoly (-1 / 3) (1 / 3) (1 / 3)
  have hμ0 : μ 0 qStar = 0 := by
    change cellIntegralLM 1 (fourSquareCell 0) (isBounded_fourSquareCell 0)
      (affinePoly (-1 / 3) (1 / 3) (1 / 3)) = 0
    rw [cellIntegralLM_fourSquareCell 0]
    norm_num
  have hμ1 : μ 1 qStar = 1 / 3 := by
    change cellIntegralLM 1 (fourSquareCell 1) (isBounded_fourSquareCell 1)
      (affinePoly (-1 / 3) (1 / 3) (1 / 3)) = 1 / 3
    rw [cellIntegralLM_fourSquareCell 1]
    norm_num
  have hμ2 : μ 2 qStar = 1 / 3 := by
    change cellIntegralLM 1 (fourSquareCell 2) (isBounded_fourSquareCell 2)
      (affinePoly (-1 / 3) (1 / 3) (1 / 3)) = 1 / 3
    rw [cellIntegralLM_fourSquareCell 2]
    norm_num
  have hμ3 : μ 3 qStar = 2 / 3 := by
    change cellIntegralLM 1 (fourSquareCell 3) (isBounded_fourSquareCell 3)
      (affinePoly (-1 / 3) (1 / 3) (1 / 3)) = 2 / 3
    rw [cellIntegralLM_fourSquareCell 3]
    norm_num
  have hb0 : b 0 = 0 := by simp [b]
  have hb1 : b 1 = 0 := by simp [b]
  have hb2 : b 2 = 0 := by simp [b]
  have hb3 : b 3 = 1 := by simp [b]
  have hqStar : IsConstrainedLS μ Finset.univ b 0 qStar := by
    rw [isConstrainedLS_iff_normal]
    refine ⟨by rw [hμ0, hb0], fun w hw ↦ ?_⟩
    obtain ⟨a₀, a₁, a₂, rfl⟩ := exists_eq_affinePoly w
    have hw0 : a₀ + a₁ * (1 / 2) + a₂ * (1 / 2) = 0 := by
      simpa [μ, cellIntegralLM_fourSquareCell 0] using hw
    rw [Fin.sum_univ_four]
    have hm0 : μ 0 (affinePoly a₀ a₁ a₂) = a₀ + a₁ * (1 / 2) + a₂ * (1 / 2) :=
      cellIntegralLM_fourSquareCell 0 a₀ a₁ a₂
    have hm1 : μ 1 (affinePoly a₀ a₁ a₂) = a₀ + a₁ * (3 / 2) + a₂ * (1 / 2) :=
      cellIntegralLM_fourSquareCell 1 a₀ a₁ a₂
    have hm2 : μ 2 (affinePoly a₀ a₁ a₂) = a₀ + a₁ * (1 / 2) + a₂ * (3 / 2) :=
      cellIntegralLM_fourSquareCell 2 a₀ a₁ a₂
    have hm3 : μ 3 (affinePoly a₀ a₁ a₂) = a₀ + a₁ * (3 / 2) + a₂ * (3 / 2) :=
      cellIntegralLM_fourSquareCell 3 a₀ a₁ a₂
    rw [hμ0, hμ1, hμ2, hμ3, hb0, hb1, hb2, hb3, hm0, hm1, hm2, hm3]
    linarith
  have hinj : ∀ w : MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1,
      μ 0 w = 0 → (∀ j ∈ (Finset.univ : Finset (Fin 4)), μ j w = 0) → w = 0 := by
    intro w _ hwS
    obtain ⟨a₀, a₁, a₂, rfl⟩ := exists_eq_affinePoly w
    have h0 : a₀ + a₁ * (1 / 2) + a₂ * (1 / 2) = 0 := by
      simpa [μ, cellIntegralLM_fourSquareCell 0] using hwS 0 (Finset.mem_univ _)
    have h1 : a₀ + a₁ * (3 / 2) + a₂ * (1 / 2) = 0 := by
      simpa [μ, cellIntegralLM_fourSquareCell 1] using hwS 1 (Finset.mem_univ _)
    have h2 : a₀ + a₁ * (1 / 2) + a₂ * (3 / 2) = 0 := by
      simpa [μ, cellIntegralLM_fourSquareCell 2] using hwS 2 (Finset.mem_univ _)
    have ha1 : a₁ = 0 := by linarith
    have ha2 : a₂ = 0 := by linarith
    have ha0 : a₀ = 0 := by linarith
    subst ha0; subst ha1; subst ha2
    ext m
    simp [coe_affinePoly]
  have hobj_pos : 0 < lsObjective μ Finset.univ b qStar := by
    rw [lsObjective_def, Fin.sum_univ_four, hμ0, hμ1, hμ2, hμ3, hb0, hb1, hb2, hb3]
    norm_num
  refine ⟨⟨qStar, hqStar, fun q' hq' ↦ unique_isConstrainedLS_of_injOn_ker hinj hq' hqStar⟩,
    hqStar, hobj_pos⟩

/-- Three collinear unit squares `[j, j + 1] × [0, 1]` (`j = 0, 1, 2`) in `Fin 2 → ℝ`. -/
def collinearSquareCell (j : Fin 3) : Set (Fin 2 → ℝ) :=
  rectCell (j : ℝ) ((j : ℝ) + 1) 0 1

/-- Definitional formula for `collinearSquareCell`. -/
theorem collinearSquareCell_def (j : Fin 3) :
    collinearSquareCell j = rectCell (j : ℝ) ((j : ℝ) + 1) 0 1 := by rfl

/-- Every cell in `collinearSquareCell` is bounded. -/
theorem isBounded_collinearSquareCell (j : Fin 3) :
    Bornology.IsBounded (collinearSquareCell j) :=
  isBounded_rectCell _ _ _ _

/-- **Non-uniqueness sharpness witness on collinear `P_1` cells**: even when the stencil
`Finset.univ : Finset (Fin 3)` has cardinality `3 = dim P_1` and every cell has area `1 > 0`,
collinear alignment causes `affinePoly (-1 / 2) 0 1 ≠ 0` to lie in the joint kernel of all
three cell-integral functionals, so constrained least-squares minimizers are not unique. -/
theorem exists_not_unique_isConstrainedLS_planarP1_collinear :
    let μ : Fin 3 → MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 →ₗ[ℝ] ℝ :=
      fun j ↦ cellIntegralLM 1 (collinearSquareCell j) (isBounded_collinearSquareCell j)
    ∃ q₁ q₂ : MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1,
      q₁ ≠ q₂ ∧ IsConstrainedLS μ Finset.univ 0 0 q₁ ∧ IsConstrainedLS μ Finset.univ 0 0 q₂ := by
  intro μ
  let w : MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 := affinePoly (-1 / 2) 0 1
  have hw_ne : (0 : MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1) ≠ w := by
    intro h
    have hcoeff := congrArg
      (fun p : MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 ↦
        (p : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 1 1)) h
    rw [Submodule.coe_zero, AddMonoidAlgebra.coeff_zero, coeff_affinePoly_single_one] at hcoeff
    norm_num at hcoeff
  have hker : ∀ j : Fin 3, μ j w = 0 := fun j ↦ by
    dsimp [μ, collinearSquareCell, w]
    rw [cellIntegralLM_rectCell_affinePoly (by linarith) zero_le_one]
    norm_num
  have h0 : IsConstrainedLS μ Finset.univ 0 0 0 :=
    isConstrainedLS_exact μ Finset.univ 0 0 0 (map_zero _) fun j _ ↦ map_zero _
  have hw : IsConstrainedLS μ Finset.univ 0 0 w :=
    isConstrainedLS_exact μ Finset.univ 0 0 w (hker 0) fun j _ ↦ hker j
  exact ⟨0, w, hw_ne, h0, hw⟩

/-- **Infeasibility sharpness witness (abstract)**: when `μ i₀ = 0` and `b i₀ ≠ 0`, no
constrained least-squares minimizer exists. -/
theorem not_exists_isConstrainedLS_of_zero_functional :
    ¬ ∃ q : ℝ, IsConstrainedLS (fun _ : Fin 1 ↦ (0 : ℝ →ₗ[ℝ] ℝ)) Finset.univ (fun _ ↦ 1) 0 q := by
  rintro ⟨q, hq⟩
  have h0 : (0 : ℝ) = 1 := by simpa [isConstrainedLS_iff] using hq.1
  norm_num at h0

/-- **Zero-measure cell sharpness witness**: when `cell i₀ = ∅` (so `volume.real (cell i₀) = 0`)
and `b i₀ = 1 ≠ 0`, no constrained least-squares minimizer exists in
`MvPolynomial.restrictTotalDegree (Fin 2) ℝ k`, showing positivity of `volume.real (cell i₀)`
in `exists_isConstrainedLS_cellAvg` is essential. -/
theorem not_exists_isConstrainedLS_cellAvg_of_empty (k : ℕ) :
    let cell : Fin 1 → Set (Fin 2 → ℝ) := fun _ ↦ ∅
    let hcell : ∀ i, Bornology.IsBounded (cell i) := fun _ ↦ Bornology.isBounded_empty
    ¬ ∃ q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ k,
      IsConstrainedLS (fun j ↦ cellIntegralLM k (cell j) (hcell j)) Finset.univ
        (fun _ ↦ 1) 0 q := by
  intro cell hcell ⟨q, hq⟩
  have h0 : (0 : ℝ) = 1 := by
    simpa [cell, cellIntegralLM_apply] using hq.1
  norm_num at h0

end PlanarP1Witnesses

end PaperLib.NumericalAnalysis.Isoparametric
