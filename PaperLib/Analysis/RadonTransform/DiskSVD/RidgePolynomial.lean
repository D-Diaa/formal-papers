module

public import PaperLib.Analysis.RadonTransform.DiskSVD.CircularHarmonics
public import PaperLib.Analysis.RadonTransform.DiskSVD.Transform

import PaperLib.Analysis.RadonTransform.DiskSVD.ChebyshevRidge
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Polynomial Ridge Projections and Unit-Disk Radon Eigenfunctions

This module constructs the explicit bivariate polynomial ridge projection
`MeasureTheory.zernikeRidgePoly` of total degree at most $k$, proves its integral representation,
establishes vanishing on inadmissible harmonic degrees and parities, computes its exact unit-disk
Radon image `MeasureTheory.radonDiskFun_eval_zernikeRidgePoly`, and provides concrete non-vacuity
witnesses.

## Main declarations

- `MeasureTheory.zernikeRidgePoly`, `MeasureTheory.zernikeRidgePoly_def`,
  `MeasureTheory.totalDegree_zernikeRidgePoly_le`,
  `MeasureTheory.eval_zernikeRidgePoly_eq_integral`,
  `MeasureTheory.zernikeRidgePoly_zero`, `MeasureTheory.zernikeRidgePoly_add`,
  `MeasureTheory.zernikeRidgePoly_smul`,
  `MeasureTheory.eval_zernikeRidgePoly_eq_zero_of_not_admissible`,
  `MeasureTheory.zernikeRidgePoly_eq_zero_of_not_admissible`,
  `MeasureTheory.radonDiskFun_eval_zernikeRidgePoly`,
  `MeasureTheory.circleHarmonic_witness`,
  `MeasureTheory.zernikeRidgePoly_one_circleHarmonic_one_witness`.
-/

@[expose] public section

namespace MeasureTheory

open InnerProductSpace Real
open scoped ENNReal NNReal InnerProductSpace InnerProduct

section ZernikeRidgeProjection

/-- Explicit bivariate polynomial ridge projection of $Y \in C(\mathbb{S}^1, \mathbb{R})$ at degree
$k$, obtained by expanding $x \mapsto \int_{\mathbb{S}^1} U_k(\langle x, \xi \rangle)
Y(\xi)\,d\sigma(\xi)$ in the monomial basis of $\mathbb{R}[X_0, X_1]$. -/
noncomputable def zernikeRidgePoly (k : ℕ)
    (Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ)) : MvPolynomial (Fin 2) ℝ :=
  ∑ r ∈ Finset.range (k + 1),
    MvPolynomial.C ((Polynomial.Chebyshev.U ℝ (k : ℤ)).coeff r) *
      ∑ a ∈ Finset.range (r + 1),
        MvPolynomial.C ((r.choose a : ℝ) *
          ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            (ξ.1 0) ^ a * (ξ.1 1) ^ (r - a) * Y ξ
            ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) *
          MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (r - a)

/-- Definitional unfolding of `MeasureTheory.zernikeRidgePoly`. -/
lemma zernikeRidgePoly_def (k : ℕ)
    (Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ)) :
    zernikeRidgePoly k Y =
      ∑ r ∈ Finset.range (k + 1),
        MvPolynomial.C ((Polynomial.Chebyshev.U ℝ (k : ℤ)).coeff r) *
          ∑ a ∈ Finset.range (r + 1),
            MvPolynomial.C ((r.choose a : ℝ) *
              ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
                (ξ.1 0) ^ a * (ξ.1 1) ^ (r - a) * Y ξ
                ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) *
              MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (r - a) := rfl

/-- Total-degree bound for `MeasureTheory.zernikeRidgePoly`:
`totalDegree (zernikeRidgePoly k Y) ≤ k`. -/
theorem totalDegree_zernikeRidgePoly_le (k : ℕ)
    (Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ)) :
    (zernikeRidgePoly k Y).totalDegree ≤ k := by
  rw [zernikeRidgePoly_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun r hr ↦ ?_
  have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine MvPolynomial.totalDegree_finsetSum_le fun a ha ↦ ?_
  have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  let c : ℝ := (r.choose a : ℝ) *
    ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (ξ.1 0) ^ a * (ξ.1 1) ^ (r - a) * Y ξ
      ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  change (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ a *
      MvPolynomial.X (1 : Fin 2) ^ (r - a)).totalDegree ≤ k
  calc (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ a *
          MvPolynomial.X (1 : Fin 2) ^ (r - a)).totalDegree
    _ ≤ (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ a).totalDegree +
          (MvPolynomial.X (R := ℝ) (1 : Fin 2) ^ (r - a)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ ((MvPolynomial.C c).totalDegree + (MvPolynomial.X (R := ℝ) (0 : Fin 2) ^ a).totalDegree) +
          (MvPolynomial.X (R := ℝ) (1 : Fin 2) ^ (r - a)).totalDegree :=
        add_le_add (MvPolynomial.totalDegree_mul _ _) le_rfl
    _ ≤ (0 + a) + (r - a) := by
        gcongr
        · simp
        · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp)
        · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp)
    _ = r := by omega
    _ ≤ k := hrk

private lemma integrable_sphere_continuous
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ} (hf : Continuous f) :
    Integrable f (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Integral ridge representation of `MeasureTheory.zernikeRidgePoly`:
for every $x \in \mathbb{R}^2$,
$\mathrm{eval}(x, \mathrm{zernikeRidgePoly}(k, Y)) =
\int_{\mathbb{S}^1} U_k(\langle x, \xi \rangle) Y(\xi)\,d\sigma(\xi)$. -/
theorem eval_zernikeRidgePoly_eq_integral (k : ℕ)
    (Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ))
    (x : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval x.ofLp (zernikeRidgePoly k Y) =
      ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪x, ξ.1⟫_ℝ * Y ξ
        ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  rw [zernikeRidgePoly_def, map_sum]
  have hinner_pow (r : ℕ) :
      ((∑ a ∈ Finset.range (r + 1),
          (r.choose a : ℝ) * (∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            (ξ.1 0) ^ a * (ξ.1 1) ^ (r - a) * Y ξ
            ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) *
            (x.ofLp 0 ^ a * x.ofLp 1 ^ (r - a)))) =
        ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ⟪x, ξ.1⟫_ℝ ^ r * Y ξ
          ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    have hterm : ∀ a ∈ Finset.range (r + 1),
        (r.choose a : ℝ) * (∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (ξ.1 0) ^ a * (ξ.1 1) ^ (r - a) * Y ξ
          ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) *
          (x.ofLp 0 ^ a * x.ofLp 1 ^ (r - a)) =
        ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ((r.choose a : ℝ) * (x.ofLp 0 ^ a * x.ofLp 1 ^ (r - a)) *
            ((ξ.1 0) ^ a * (ξ.1 1) ^ (r - a))) * Y ξ
          ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) := fun a _ ↦ by
      rw [mul_right_comm, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      ring
    have hint : ∀ a ∈ Finset.range (r + 1), Integrable
        (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          ((r.choose a : ℝ) * (x.ofLp 0 ^ a * x.ofLp 1 ^ (r - a)) *
            ((ξ.1 0) ^ a * (ξ.1 1) ^ (r - a))) * Y ξ)
        (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := fun a _ ↦
      integrable_sphere_continuous (by fun_prop)
    rw [Finset.sum_congr rfl hterm, ← integral_finsetSum _ hint]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    have hxy : ⟪x, ξ.1⟫_ℝ = x.ofLp 0 * ξ.1 0 + x.ofLp 1 * ξ.1 1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    rw [← Finset.sum_mul, hxy, add_pow]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hstep1 : ∀ r ∈ Finset.range (k + 1),
      MvPolynomial.eval x.ofLp (MvPolynomial.C ((Polynomial.Chebyshev.U ℝ (k : ℤ)).coeff r) *
        ∑ a ∈ Finset.range (r + 1),
          MvPolynomial.C ((r.choose a : ℝ) *
            ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
              (ξ.1 0) ^ a * (ξ.1 1) ^ (r - a) * Y ξ
              ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) *
            MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (r - a)) =
      ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ((Polynomial.Chebyshev.U ℝ (k : ℤ)).coeff r * ⟪x, ξ.1⟫_ℝ ^ r) * Y ξ
        ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) := fun r _ ↦ by
    simp only [map_mul, MvPolynomial.eval_C, map_sum, map_pow, MvPolynomial.eval_X]
    have hmul : (∑ a ∈ Finset.range (r + 1),
        (r.choose a : ℝ) * (∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (ξ.1 0) ^ a * (ξ.1 1) ^ (r - a) * Y ξ
          ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) *
          x.ofLp 0 ^ a * x.ofLp 1 ^ (r - a)) =
        ∑ a ∈ Finset.range (r + 1),
          (r.choose a : ℝ) * (∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            (ξ.1 0) ^ a * (ξ.1 1) ^ (r - a) * Y ξ
            ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) *
            (x.ofLp 0 ^ a * x.ofLp 1 ^ (r - a)) :=
      Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hmul, hinner_pow, ← integral_const_mul ((Polynomial.Chebyshev.U ℝ (k : ℤ)).coeff r)]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    ring
  have hint2 : ∀ r ∈ Finset.range (k + 1), Integrable
      (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        ((Polynomial.Chebyshev.U ℝ (k : ℤ)).coeff r * ⟪x, ξ.1⟫_ℝ ^ r) * Y ξ)
      (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := fun r _ ↦
    integrable_sphere_continuous (by fun_prop)
  rw [Finset.sum_congr rfl hstep1, ← integral_finsetSum _ hint2]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  have hdeg : (Polynomial.Chebyshev.U ℝ (k : ℤ)).natDegree = k :=
    Polynomial.Chebyshev.natDegree_U_natCast ℝ k
  rw [← Finset.sum_mul]
  conv_rhs => rw [Polynomial.eval_eq_sum_range, hdeg]

/-- Zero linearity of `MeasureTheory.zernikeRidgePoly`. -/
@[simp]
theorem zernikeRidgePoly_zero (k : ℕ) : zernikeRidgePoly k 0 = 0 := by
  apply MvPolynomial.funext
  intro v
  have hv : v = (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 2)).ofLp := rfl
  rw [hv, eval_zernikeRidgePoly_eq_integral]
  simp

/-- Additivity of `MeasureTheory.zernikeRidgePoly` in the harmonic argument. -/
@[simp]
theorem zernikeRidgePoly_add (k : ℕ)
    (Y₁ Y₂ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ)) :
    zernikeRidgePoly k (Y₁ + Y₂) = zernikeRidgePoly k Y₁ + zernikeRidgePoly k Y₂ := by
  apply MvPolynomial.funext
  intro v
  have hv : v = (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 2)).ofLp := rfl
  rw [map_add, hv, eval_zernikeRidgePoly_eq_integral,
    eval_zernikeRidgePoly_eq_integral, eval_zernikeRidgePoly_eq_integral]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 v
  have h1 : Integrable (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪x, ξ.1⟫_ℝ * Y₁ ξ)
      (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :=
    integrable_sphere_continuous (by fun_prop)
  have h2 : Integrable (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪x, ξ.1⟫_ℝ * Y₂ ξ)
      (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :=
    integrable_sphere_continuous (by fun_prop)
  have heq : (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪x, ξ.1⟫_ℝ * (Y₁ + Y₂) ξ) =
      fun ξ ↦ (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪x, ξ.1⟫_ℝ * Y₁ ξ +
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪x, ξ.1⟫_ℝ * Y₂ ξ := by
    ext ξ; simp [mul_add]
  change (∫ ξ, (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪x, ξ.1⟫_ℝ * (Y₁ + Y₂) ξ
      ∂Measure.toSphere volume) = _
  rw [heq, integral_add h1 h2]

/-- Scalar homogeneity of `MeasureTheory.zernikeRidgePoly` in the harmonic argument. -/
@[simp]
theorem zernikeRidgePoly_smul (k : ℕ) (c : ℝ)
    (Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ)) :
    zernikeRidgePoly k (c • Y) = c • zernikeRidgePoly k Y := by
  apply MvPolynomial.funext
  intro v
  have hv : v = (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 2)).ofLp := rfl
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, hv,
    eval_zernikeRidgePoly_eq_integral, eval_zernikeRidgePoly_eq_integral]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 v
  have heq : (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪x, ξ.1⟫_ℝ * (c • Y) ξ) =
      fun ξ ↦ c * ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪x, ξ.1⟫_ℝ * Y ξ) := by
    ext ξ; simp [mul_left_comm]
  change (∫ ξ, (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪x, ξ.1⟫_ℝ * (c • Y) ξ
      ∂Measure.toSphere volume) = _
  rw [heq, integral_const_mul]

/-- Pointwise vanishing of `MeasureTheory.zernikeRidgePoly` for degree-$d$ planar spherical
harmonics whenever $d > k$ or $k - d$ is odd. -/
theorem eval_zernikeRidgePoly_eq_zero_of_not_admissible (k d : ℕ)
    {Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 2) d)
    (hnot : ¬ (d ≤ k ∧ Even (k - d)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval x.ofLp (zernikeRidgePoly k Y) = 0 := by
  rw [eval_zernikeRidgePoly_eq_integral]
  by_cases hdk : k < d
  · let Lx : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.C (x.ofLp 0) * MvPolynomial.X 0 +
        MvPolynomial.C (x.ofLp 1) * MvPolynomial.X 1
    let Px : MvPolynomial (Fin 2) ℝ :=
      ∑ r ∈ Finset.range (k + 1),
        MvPolynomial.C ((Polynomial.Chebyshev.U ℝ (k : ℤ)).coeff r) * Lx ^ r
    have hLx_deg : Lx.totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        simp
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        simp
    have hPx_deg : Px.totalDegree ≤ k := by
      refine MvPolynomial.totalDegree_finsetSum_le fun r hr ↦ ?_
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      calc (MvPolynomial.C ((Polynomial.Chebyshev.U ℝ (k : ℤ)).coeff r) * Lx ^ r).totalDegree
        _ ≤ (MvPolynomial.C _).totalDegree + (Lx ^ r).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ = (Lx ^ r).totalDegree := by rw [MvPolynomial.totalDegree_C, zero_add]
        _ ≤ r * Lx.totalDegree := (MvPolynomial.totalDegree_pow _ _).trans (by simp)
        _ ≤ r * 1 := by gcongr
        _ = r := mul_one r
        _ ≤ k := hrk
    have hPx_eval (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
        MvPolynomial.sphereEval Px ξ =
          (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪x, ξ.1⟫_ℝ := by
      rw [MvPolynomial.sphereEval_apply]
      dsimp only [Px]
      simp only [map_sum, map_mul, MvPolynomial.eval_C, map_pow]
      have hLx_ev : MvPolynomial.eval (fun i ↦ ξ.1 i) Lx = ⟪x, ξ.1⟫_ℝ := by
        simp [Lx, PiLp.inner_apply, Fin.sum_univ_two]; ring
      simp_rw [hLx_ev]
      have hdeg : (Polynomial.Chebyshev.U ℝ (k : ℤ)).natDegree = k :=
        Polynomial.Chebyshev.natDegree_U_natCast ℝ k
      conv_rhs => rw [Polynomial.eval_eq_sum_range, hdeg]
    have hPx_mem := MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule hPx_deg
    let K : Submodule ℝ C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ) :=
      { carrier := {f | ∫ ξ, f ξ * Y ξ
          ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) = 0}
        zero_mem' := by simp
        add_mem' := fun {f g} hf hg ↦ by
          change ∫ ξ, (f ξ + g ξ) * Y ξ ∂Measure.toSphere volume = 0
          simp_rw [add_mul]
          rw [integral_add
            (integrable_sphere_continuous (by fun_prop))
            (integrable_sphere_continuous (by fun_prop))]
          change (∫ ξ, f ξ * Y ξ ∂Measure.toSphere volume) +
            (∫ ξ, g ξ * Y ξ ∂Measure.toSphere volume) = 0
          rw [hf, hg, add_zero]
        smul_mem' := fun c {f} hf ↦ by
          change ∫ ξ, (c * f ξ) * Y ξ ∂Measure.toSphere volume = 0
          simp_rw [mul_assoc]
          rw [integral_const_mul]
          change c * (∫ ξ, f ξ * Y ξ ∂Measure.toSphere volume) = 0
          rw [hf, mul_zero] }
    have hsub : (⨆ (m : ℕ) (_ : m ≤ k), MvPolynomial.sphericalHarmonicSubmodule (Fin 2) m) ≤ K := by
      refine iSup_le fun m ↦ iSup_le fun hmk f hf ↦ ?_
      obtain ⟨P, hP, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hf
      obtain ⟨Q, hQ, hYQ⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
      change ∫ ξ, MvPolynomial.sphereEval P ξ * Y ξ ∂Measure.toSphere volume = 0
      rw [← hYQ]
      exact MvPolynomial.integral_sphereEval_mul_toSphere_eq_zero_of_ne hP hQ (by omega)
    have hmemK : MvPolynomial.sphereEval Px ∈ K := hsub hPx_mem
    change ∫ ξ, MvPolynomial.sphereEval Px ξ * Y ξ ∂Measure.toSphere volume = 0 at hmemK
    simpa [hPx_eval] using hmemK
  · have hd_le : d ≤ k := Nat.le_of_not_lt hdk
    have hodd : ¬ Even (k - d) := fun hev ↦ hnot ⟨hd_le, hev⟩
    let negE : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun v ↦ -v
        map_add' := fun u v ↦ neg_add u v
        map_smul' := fun c v ↦ by simp
        invFun := fun v ↦ -v
        left_inv := neg_neg
        right_inv := neg_neg }
    let negO : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toLinearEquiv := negE
        norm_map' := fun v ↦ norm_neg v }
    have hmp := measurePreserving_toSphere_linearIsometryEquiv negO
    have hemb : MeasurableEmbedding (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (⟨negO ξ.1, by simp⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
      let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ᵐ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        { toFun := fun ξ ↦ ⟨negO ξ.1, by simp⟩
          invFun := fun ξ ↦ ⟨negO ξ.1, by simp⟩
          left_inv := fun ξ ↦ Subtype.ext (neg_neg ξ.1)
          right_inv := fun ξ ↦ Subtype.ext (neg_neg ξ.1)
          measurable_toFun :=
            ((negO.continuous.comp continuous_subtype_val).subtype_mk
              (fun ξ ↦ by simp)).measurable
          measurable_invFun :=
            ((negO.continuous.comp continuous_subtype_val).subtype_mk
              (fun ξ ↦ by simp)).measurable }
      exact e.measurableEmbedding
    let I : ℝ := ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪x, ξ.1⟫_ℝ * Y ξ
      ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    obtain ⟨Q, hQ, hYQ⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
    have hQ_hom : Q.IsHomogeneous d := (MvPolynomial.mem_harmonicSubmodule_iff.mp hQ).1
    have hneg_eval (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪x, negO ξ.1⟫_ℝ *
          Y ⟨negO ξ.1, by simp⟩ =
        - ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪x, ξ.1⟫_ℝ * Y ξ) := by
      have hsub : (⟨negO ξ.1, by simp⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =
          ⟨-ξ.1, by simp⟩ := Subtype.ext rfl
      have hU_neg : (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪x, -ξ.1⟫_ℝ =
          (-1 : ℝ) ^ k * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪x, ξ.1⟫_ℝ := by
        rw [inner_neg_right, Polynomial.Chebyshev.U_eval_neg]
        simp [Int.coe_negOnePow]
      have hY_neg : Y ⟨-ξ.1, by simp⟩ = (-1 : ℝ) ^ d * Y ξ := by
        rw [← hYQ, MvPolynomial.sphereEval_apply, MvPolynomial.sphereEval_apply]
        have hcoord : (fun i ↦ (-ξ.1 : EuclideanSpace ℝ (Fin 2)) i) =
            (-1 : ℝ) • fun i ↦ ξ.1 i := by ext i; simp
        rw [hcoord, MvPolynomial.IsHomogeneous.eval_smul hQ_hom]
      have hodd_kd : Odd (k + d) := by
        rw [show k + d = (k - d) + 2 * d by omega]
        exact (Nat.not_even_iff_odd.mp hodd).add_even (even_two_mul d)
      have hpow_neg : (-1 : ℝ) ^ k * (-1 : ℝ) ^ d = -1 := by
        rw [← pow_add, hodd_kd.neg_one_pow]
      rw [hsub, show negO ξ.1 = -ξ.1 from rfl, hU_neg, hY_neg]
      linear_combination
        ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪x, ξ.1⟫_ℝ * Y ξ) * hpow_neg
    have hI : I = -I := by
      calc
        I = ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
              (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪x, negO ξ.1⟫_ℝ *
                Y ⟨negO ξ.1, by simp⟩
              ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
            simpa [I] using (hmp.integral_comp hemb (fun ξ ↦
              (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪x, ξ.1⟫_ℝ * Y ξ)).symm
        _ = ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
              - ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪x, ξ.1⟫_ℝ * Y ξ)
              ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
            integral_congr_ae (.of_forall hneg_eval)
        _ = -I := by rw [integral_neg]
    linarith

/-- Polynomial vanishing of `MeasureTheory.zernikeRidgePoly` for degree-$d$ planar spherical
harmonics whenever $d > k$ or $k - d$ is odd. -/
theorem zernikeRidgePoly_eq_zero_of_not_admissible (k d : ℕ)
    {Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 2) d)
    (hnot : ¬ (d ≤ k ∧ Even (k - d))) :
    zernikeRidgePoly k Y = 0 := by
  apply MvPolynomial.funext
  intro v
  rw [map_zero]
  exact eval_zernikeRidgePoly_eq_zero_of_not_admissible k d hY hnot (WithLp.toLp 2 v)

/-- Unit-disk Radon image of the polynomial ridge projection `MeasureTheory.zernikeRidgePoly`:
for every $Y \in \mathcal{Y}_d(\mathbb{S}^1)$, $\omega \in \mathbb{S}^1$, and $s \in (-1, 1)$,
$(R_{\mathbb{D}} \mathrm{zernikeRidgePoly}(k, Y))(\omega, s) =
\frac{4\pi}{k + 1} \sqrt{1 - s^2}\,U_k(s)\,Y(\omega)$ if $d \le k$ and $2 \mid (k - d)$,
and $0$ otherwise. -/
theorem radonDiskFun_eval_zernikeRidgePoly (k d : ℕ)
    {Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 2) d)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    radonDiskFun (fun x ↦ MvPolynomial.eval x.ofLp (zernikeRidgePoly k Y)) ω s =
      if d ≤ k ∧ Even (k - d) then
        (4 * Real.pi / ((k : ℝ) + 1)) * radonDiskWeight s *
          (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval s * Y ω
      else 0 := by
  rw [radonDiskFun_eq_intervalIntegral _ ω hs]
  simp_rw [eval_zernikeRidgePoly_eq_integral]
  let L : ℝ := Real.sqrt (1 - s ^ 2)
  have hleL : -L ≤ L := by linarith [Real.sqrt_nonneg (1 - s ^ 2)]
  rw [intervalIntegral.integral_of_le hleL]
  let F : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := fun t ξ ↦
    (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪s • ω.1 + t • perpUnit2 ω.1, ξ.1⟫_ℝ * Y ξ
  have hF_cont : Continuous (Function.uncurry F) := by
    have hmap : Continuous (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        s • ω.1 + p.1 • perpUnit2 ω.1) :=
      continuous_const.add (continuous_fst.smul continuous_const)
    have hsub : Continuous (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        p.2.1) := continuous_subtype_val.comp continuous_snd
    exact (((Polynomial.Chebyshev.U ℝ (k : ℤ)).continuous.comp (hmap.inner hsub))).mul
      (Y.continuous.comp continuous_snd)
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (-L) L)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hK : IsCompact (Set.Icc (-L) L ×ˢ
      (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF_cont.continuousOn
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc (-L) L)).prod
        (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))))) := by
    refine Integrable.of_bound hF_cont.aestronglyMeasurable C ?_
    have hae : ∀ᵐ p ∂((volume.restrict (Set.Ioc (-L) L)).prod
        (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))))),
        p ∈ Set.Icc (-L) L ×ˢ Set.univ := by
      rw [ae_iff]
      have hcompl : (Set.Icc (-L) L ×ˢ
          (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)))ᶜ =
          (Set.Icc (-L) L)ᶜ ×ˢ Set.univ := by ext p; simp
      have hnull : (volume.restrict (Set.Ioc (-L) L)) (Set.Icc (-L) L)ᶜ = 0 := by
        rw [Measure.restrict_apply measurableSet_Icc.compl,
          show (Set.Icc (-L) L)ᶜ ∩ Set.Ioc (-L) L = ∅ by
            ext t; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, Set.mem_Ioc,
              Set.mem_empty_iff_false, iff_false, not_and]
            intro h1 h2 h3; exact h1 h2.le h3,
          measure_empty]
      rw [show {p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          p ∉ Set.Icc (-L) L ×ˢ Set.univ} = (Set.Icc (-L) L ×ˢ Set.univ)ᶜ from rfl,
        hcompl, Measure.prod_prod, hnull, zero_mul]
    exact hae.mono fun p hp ↦ hC p hp
  change ∫ t in Set.Ioc (-L) L, ∫ ξ, F t ξ ∂Measure.toSphere volume = _
  rw [integral_integral_swap hF_int]
  have h_inner : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∫ t in Set.Ioc (-L) L, F t ξ) =
        ((2 / ((k : ℝ) + 1)) * radonDiskWeight s *
          (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval s) *
          ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪ω.1, ξ.1⟫_ℝ * Y ξ) := fun ξ ↦ by
    dsimp only [F, L]
    rw [← intervalIntegral.integral_of_le (by linarith [Real.sqrt_nonneg (1 - s ^ 2)]),
      intervalIntegral.integral_mul_const,
      ← radonDiskFun_eq_intervalIntegral
        (fun x ↦ (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪x, ξ.1⟫_ℝ) ω hs,
      radonDiskFun_eval_chebyshevU_inner k ξ ω hs]
    ring
  simp_rw [h_inner]
  rw [integral_const_mul, integral_eval_chebyshevU_inner_mul_harmonic_toSphere k d hY ω]
  split_ifs with hadm
  · ring
  · rw [mul_zero]

/-- Concrete non-vacuity witness for `MeasureTheory.circleHarmonic` at indices `-1, 0, 1`. -/
theorem circleHarmonic_witness :
    circleHarmonic 0 TauCeti.Sphere1.east = (Real.sqrt (2 * Real.pi))⁻¹ ∧
      circleHarmonic 1 TauCeti.Sphere1.east = (Real.sqrt Real.pi)⁻¹ ∧
      circleHarmonic (-1) (unitCircleMap (Real.pi / 2)) = (Real.sqrt Real.pi)⁻¹ ∧
      circleHarmonic 0 ≠ 0 ∧ circleHarmonic 1 ≠ 0 ∧ circleHarmonic (-1) ≠ 0 := by
  have h0 : circleHarmonic 0 TauCeti.Sphere1.east = (Real.sqrt (2 * Real.pi))⁻¹ := by
    simp [circleHarmonic_apply]
  have h1 : circleHarmonic 1 TauCeti.Sphere1.east = (Real.sqrt Real.pi)⁻¹ := by
    simp [circleHarmonic_apply, MvPolynomial.circularCosHarmonic_apply,
      TauCeti.Sphere1.coe_east]
  have hm1 : circleHarmonic (-1) (unitCircleMap (Real.pi / 2)) = (Real.sqrt Real.pi)⁻¹ := by
    rw [circleHarmonic_unitCircleMap]
    simp [Real.sin_pi_div_two]
  have hn0 : circleHarmonic 0 ≠ 0 := fun h ↦ by
    have hev := congrArg (fun f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ) ↦
      f TauCeti.Sphere1.east) h
    rw [h0, ContinuousMap.zero_apply] at hev
    exact (inv_pos.mpr (Real.sqrt_pos.mpr Real.two_pi_pos)).ne' hev
  have hn1 : circleHarmonic 1 ≠ 0 := fun h ↦ by
    have hev := congrArg (fun f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ) ↦
      f TauCeti.Sphere1.east) h
    rw [h1, ContinuousMap.zero_apply] at hev
    exact (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne' hev
  have hnm1 : circleHarmonic (-1) ≠ 0 := fun h ↦ by
    have hev := congrArg (fun f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ) ↦
      f (unitCircleMap (Real.pi / 2))) h
    rw [hm1, ContinuousMap.zero_apply] at hev
    exact (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne' hev
  exact ⟨h0, h1, hm1, hn0, hn1, hnm1⟩

/-- Concrete non-vacuity and admissibility-sharpness witness for `MeasureTheory.zernikeRidgePoly`
and its unit-disk Radon transform at $(k, m) = (1, 1)$ versus $(0, 1)$ and $(1, 0)$. -/
theorem zernikeRidgePoly_one_circleHarmonic_one_witness :
    MvPolynomial.eval (TauCeti.Sphere1.east : EuclideanSpace ℝ (Fin 2)).ofLp
        (zernikeRidgePoly 1 (circleHarmonic 1)) = 2 * Real.sqrt Real.pi ∧
      zernikeRidgePoly 1 (circleHarmonic 1) ≠ 0 ∧
      zernikeRidgePoly 0 (circleHarmonic 1) = 0 ∧
      zernikeRidgePoly 1 (circleHarmonic 0) = 0 ∧
      radonDiskFun
        (fun x ↦ MvPolynomial.eval x.ofLp (zernikeRidgePoly 1 (circleHarmonic 1)))
        TauCeti.Sphere1.east (1 / 2) = Real.sqrt (3 * Real.pi) := by
  have heval : MvPolynomial.eval (TauCeti.Sphere1.east : EuclideanSpace ℝ (Fin 2)).ofLp
      (zernikeRidgePoly 1 (circleHarmonic 1)) = 2 * Real.sqrt Real.pi := by
    rw [eval_zernikeRidgePoly_eq_integral]
    have hmem : circleHarmonic 1 ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 2) 1 := by
      simpa using circleHarmonic_mem_sphericalHarmonicSubmodule 1
    have hfh := integral_eval_chebyshevU_inner_mul_harmonic_toSphere 1 1 hmem
      TauCeti.Sphere1.east
    simp only [le_refl, tsub_self, Even.zero, and_self, ↓reduceIte] at hfh
    rw [hfh, circleHarmonic_witness.2.1]
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    calc (2 * Real.pi) * (Real.sqrt Real.pi)⁻¹
      _ = 2 * (Real.pi * (Real.sqrt Real.pi)⁻¹) := by ring
      _ = 2 * Real.sqrt Real.pi := by
          congr 1
          calc Real.pi * (Real.sqrt Real.pi)⁻¹
            _ = (Real.sqrt Real.pi * Real.sqrt Real.pi) * (Real.sqrt Real.pi)⁻¹ := by
                rw [Real.mul_self_sqrt hpi.le]
            _ = Real.sqrt Real.pi := by
                rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpi).ne', mul_one]
  have hne : zernikeRidgePoly 1 (circleHarmonic 1) ≠ 0 := fun h ↦ by
    have := congrArg (MvPolynomial.eval
      (TauCeti.Sphere1.east : EuclideanSpace ℝ (Fin 2)).ofLp) h
    rw [heval, map_zero] at this
    have hpos : (0 : ℝ) < 2 * Real.sqrt Real.pi := by positivity
    exact hpos.ne' this
  have hvan01 : zernikeRidgePoly 0 (circleHarmonic 1) = 0 := by
    have hmem : circleHarmonic 1 ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 2) 1 := by
      simpa using circleHarmonic_mem_sphericalHarmonicSubmodule 1
    exact zernikeRidgePoly_eq_zero_of_not_admissible 0 1 hmem (by decide)
  have hvan10 : zernikeRidgePoly 1 (circleHarmonic 0) = 0 := by
    have hmem : circleHarmonic 0 ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 2) 0 := by
      simpa using circleHarmonic_mem_sphericalHarmonicSubmodule 0
    exact zernikeRidgePoly_eq_zero_of_not_admissible 1 0 hmem (by decide)
  have hrad : radonDiskFun
      (fun x ↦ MvPolynomial.eval x.ofLp (zernikeRidgePoly 1 (circleHarmonic 1)))
      TauCeti.Sphere1.east (1 / 2) = Real.sqrt (3 * Real.pi) := by
    have hmem : circleHarmonic 1 ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 2) 1 := by
      simpa using circleHarmonic_mem_sphericalHarmonicSubmodule 1
    rw [radonDiskFun_eval_zernikeRidgePoly 1 1 hmem TauCeti.Sphere1.east
      (by constructor <;> norm_num)]
    simp only [le_refl, tsub_self, Even.zero, circleHarmonic_witness.2.1,
      radonDiskWeight_apply]
    norm_num
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    calc 4 * Real.pi / 2 * (Real.sqrt 3 / 2) * (Real.sqrt Real.pi)⁻¹
      _ = Real.sqrt 3 * (Real.pi * (Real.sqrt Real.pi)⁻¹) := by ring
      _ = Real.sqrt 3 * Real.sqrt Real.pi := by
          congr 1
          calc Real.pi * (Real.sqrt Real.pi)⁻¹
            _ = (Real.sqrt Real.pi * Real.sqrt Real.pi) * (Real.sqrt Real.pi)⁻¹ := by
                rw [Real.mul_self_sqrt hpi.le]
            _ = Real.sqrt Real.pi := by
                rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpi).ne', mul_one]
  exact ⟨heval, hne, hvan01, hvan10, hrad⟩

end ZernikeRidgeProjection

end MeasureTheory
